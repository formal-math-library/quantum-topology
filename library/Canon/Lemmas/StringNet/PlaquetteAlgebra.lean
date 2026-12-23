/-
The plaquette operators of the string-net model are commuting idempotents, and their common
fixed space is the quotient of the string-net space by the relations that remove loops around
the vertices.
-/
import Canon.Lemmas.StringNet.LoopRelations
import Canon.StringNet.Plaquette
import Canon.Lemmas.StringNet.LoopAdditive
import Canon.Lemmas.StringNet.LoopAlgebra
import Canon.Lemmas.StringNet.LoopCompose
import Canon.Lemmas.StringNet.Projector
import Canon.Lemmas.StringNet.Space

/-!
# The algebra of the plaquette operators

Let `loops a` be the operator on the string-net space of a surface without the vertices of a
cell decomposition that adds a loop coloured `a v` around every vertex `v`.  This file derives
the properties of the plaquette operators `B_p = (∑ i, d_i ^ 2)⁻¹ • ∑ i, d_i • loops (loopAt p i)`
of a spherical fusion category from three properties of the loop operators:

* adding loops twice adds the loops coloured by the tensor products,
  `loops a ∘ loops b = loops (b ⊗ a)` (`StringNet.loops_comp`);
* the operator depends on the colours of the loops up to isomorphism only
  (`StringNet.loops_congr_iso`);
* a loop coloured by a direct sum of simple objects is the sum of the loops coloured by the
  summands (`StringNet.loops_loopAt_decomposition`).

## Main statements

* `StringNet.isIdempotentElem_plaquette`, `StringNet.commute_plaquette`: the operators `B_p` are
  commuting idempotents.
* `StringNet.plaquette_mul_loops`: `B_p` absorbs a loop around `p`, at the price of the
  dimension of its colour.
* `StringNet.sub_plaquette_apply_mem`: a vector and its image under `B_p` differ by relations
  that remove a loop around a vertex.
* `StringNet.range_noncommProd_plaquette`: the vectors fixed by every `B_p` are the range of the
  product of the `B_p`.
* `StringNet.bijective_mkQ_comp_subtype_plaquette`: the space of the vectors fixed by every
  `B_p` maps isomorphically onto the quotient of the string-net space by the relations that
  remove a loop around a vertex.
* `StringNet.noncommProd_plaquette`, `StringNet.list_prod_plaquette`: the product of the `B_p`
  over all vertices `p` is the sum over the colourings `κ` of the vertices by simple objects of
  the operators that add a loop coloured `κ v` around every vertex `v`, weighted by the
  dimensions.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple TensorCat

section LoopAt

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {V : Type t}

/-- The colours of a loop coloured `Y` and a loop coloured `X` around the same vertex are the
colours of one loop coloured `Y ⊗ X`, up to isomorphism. -/
theorem nonempty_loopAt_tensor_iso (p : V) (X Y : C) (v : V) :
    Nonempty (loopAt p Y v ⊗ loopAt p X v ≅ loopAt p (Y ⊗ X) v) := by
  unfold loopAt
  split_ifs
  · exact ⟨Iso.refl _⟩
  · exact ⟨λ_ _⟩

/-- The colours of loops around two different vertices do not depend on the order in which the
loops are added, up to isomorphism. -/
theorem nonempty_loopAt_tensor_comm_iso {p q : V} (hpq : p ≠ q) (X Y : C) (v : V) :
    Nonempty (loopAt q Y v ⊗ loopAt p X v ≅ loopAt p X v ⊗ loopAt q Y v) := by
  unfold loopAt
  by_cases hp : v = p
  · have hq : v ≠ q := fun h => hpq (hp.symm.trans h)
    rw [if_pos hp, if_neg hq]
    exact ⟨λ_ X ≪≫ (ρ_ X).symm⟩
  · by_cases hq : v = q
    · rw [if_neg hp, if_pos hq]
      exact ⟨ρ_ Y ≪≫ (λ_ Y).symm⟩
    · rw [if_neg hp, if_neg hq]
      exact ⟨Iso.refl _⟩

end LoopAt

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D)

omit [IsAlgClosed k] [IsSpherical C] [IsFusion k C] in
/-- The operator that adds loops takes the class of a coloured graph to the class of the graph
with the loops added. -/
theorem loops_mk (a : V → C) (G : Graph C M o base) :
    loops k M o base a (mk k M o base G.1 G.2) =
      mk k M o base (graphWithLoops C o base a G).1 (graphWithLoops C o base a G).2 := by
  unfold loops cornerLoops
  rw [lift_mk]
  rfl

omit [IsAlgClosed k] [IsSpherical C] [IsFusion k C] in
/-- A loop around a vertex `p` acts on the string-net space as the dimension of its colour,
up to the relations that remove a loop around a vertex. -/
theorem loops_apply_sub_smul_mem (p : V) (A : C) (x : space k C M o base) :
    loops k M o base (loopAt p A) x - PivotalCategoryB.scalarDim k A • x ∈
      loopRelations k C M o base := by
  have hle : Submodule.span k (Set.range fun G : Graph C M o base => mk k M o base G.1 G.2) ≤
      (loopRelations k C M o base).comap
        (loops k M o base (loopAt p A) - PivotalCategoryB.scalarDim k A • LinearMap.id) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨G, rfl⟩
    refine Submodule.subset_span ⟨p, A, G, ?_⟩
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, loops_mk]
  rw [span_range_mk] at hle
  exact hle (Submodule.mem_top (x := x))

section Algebra

variable (hbase : ∀ f, M.face (base f) = f)

omit [IsAlgClosed k] [IsSpherical C] [IsFusion k C] in
/-- Adding a loop coloured `Y` around a vertex and then a loop coloured `X` around the same
vertex adds a loop coloured `Y ⊗ X`. -/
theorem loops_loopAt_mul (p : V) (X Y : C) :
    loops k M o base (loopAt p X) * loops k M o base (loopAt p Y) =
      loops k M o base (loopAt p (Y ⊗ X)) := by
  rw [Module.End.mul_eq_comp, loops_comp]
  exact loops_congr_iso o base _ _ (nonempty_loopAt_tensor_iso p X Y)

omit [IsAlgClosed k] [IsSpherical C] [IsFusion k C] in
/-- The operators that add a loop around two different vertices commute. -/
theorem commute_loops_loopAt {p q : V} (hpq : p ≠ q) (X Y : C) :
    Commute (loops k M o base (loopAt p X)) (loops k M o base (loopAt q Y)) := by
  unfold Commute SemiconjBy
  rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, loops_comp, loops_comp]
  exact loops_congr_iso o base _ _ (nonempty_loopAt_tensor_comm_iso hpq X Y)

include hbase in
omit [IsSpherical C] in
/-- The operator of a loop around a vertex coloured by an object is the sum, over the classes
of simple objects, of the multiplicity of the class in the object times the operator of the
loop coloured by the class. -/
theorem loops_loopAt_eq_finsum (p : V) (X : C) :
    loops k M o base (loopAt p X) = ∑ᶠ b : SimpleClass C,
      Module.finrank k (b.out ⟶ X) • loops k M o base (loopAt p b.out) := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  exact eq_sum_finrank_smul_of_additive k (fun X : C => loops k M o base (loopAt p X))
    (fun _ dec => loops_loopAt_decomposition o base hbase p dec) X

include hbase in
/-- **The plaquette operators are idempotent.** -/
theorem isIdempotentElem_plaquette [CharZero k] (p : V) :
    IsIdempotentElem (plaquette k (C := C) M o base p) :=
  isIdempotentElem_loopProjector' k (fun X : C => loops k M o base (loopAt p X))
    (loops_loopAt_eq_finsum k M o base hbase p) (loops_loopAt_mul k M o base p)

include hbase in
/-- The plaquette operator of a vertex `p` absorbs a loop around `p` added before it, at the
price of the dimension of the colour of the loop. -/
theorem plaquette_mul_loops (p : V) (A : C) :
    plaquette k M o base p * loops k M o base (loopAt p A) =
      PivotalCategoryB.scalarDim k A • plaquette k M o base p :=
  loopProjector_mul' k (fun X : C => loops k M o base (loopAt p X))
    (loops_loopAt_eq_finsum k M o base hbase p) (loops_loopAt_mul k M o base p) A

omit [IsAlgClosed k] [IsSpherical C] in
/-- **The plaquette operators commute.** -/
theorem commute_plaquette (p q : V) :
    Commute (plaquette k (C := C) M o base p) (plaquette k M o base q) := by
  classical
  by_cases hpq : p = q
  · rw [hpq]
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  unfold plaquette
  simp only [finsum_eq_sum_of_fintype]
  refine (Commute.smul_right ?_ _).smul_left _
  refine Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => ?_
  exact ((commute_loops_loopAt k M o base hpq _ _).smul_right _).smul_left _

include hbase in
/-- The plaquette operator of a vertex `p` kills the difference between a graph with a loop
around `p` and the dimension of the colour of the loop times the graph. -/
theorem plaquette_apply_loops_sub_smul (p : V) (A : C) (x : space k C M o base) :
    plaquette k M o base p
      (loops k M o base (loopAt p A) x - PivotalCategoryB.scalarDim k A • x) = 0 := by
  rw [map_sub, map_smul, ← Module.End.mul_apply,
    plaquette_mul_loops k M o base hbase, LinearMap.smul_apply, sub_self]

/-- **A vector of the string-net space and its image under a plaquette operator differ by
relations that remove a loop around a vertex.** -/
theorem sub_plaquette_apply_mem [CharZero k] (p : V) (x : space k C M o base) :
    x - plaquette k M o base p x ∈ loopRelations k C M o base := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hD := PivotalCategoryB.categoryDim_out_ne_zero k (C := C)
  have hsum : ∑ a : SimpleClass C, PivotalCategoryB.scalarDim k a.out ^ 2 =
      PivotalCategoryB.categoryDim k fun a : SimpleClass C => a.out := by
    rw [PivotalCategoryB.categoryDim, finsum_eq_sum_of_fintype]
  have hP : plaquette k M o base p =
      (PivotalCategoryB.categoryDim k fun a : SimpleClass C => a.out)⁻¹ •
        ∑ a : SimpleClass C, PivotalCategoryB.scalarDim k a.out •
          loops k M o base (loopAt p a.out) := by
    rw [plaquette, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, hsum]
  have h : x - plaquette k M o base p x =
      -((PivotalCategoryB.categoryDim k fun a : SimpleClass C => a.out)⁻¹ •
        ∑ a : SimpleClass C, PivotalCategoryB.scalarDim k a.out •
          (loops k M o base (loopAt p a.out) x - PivotalCategoryB.scalarDim k a.out • x)) := by
    simp_rw [smul_sub, smul_smul, Finset.sum_sub_distrib, ← Finset.sum_smul, ← sq]
    rw [hsum, smul_sub, smul_smul, inv_mul_cancel₀ hD, one_smul, neg_sub, hP,
      LinearMap.smul_apply, LinearMap.sum_apply]
    rfl
  rw [h]
  exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ =>
    Submodule.smul_mem _ _ (loops_apply_sub_smul_mem k M o base p a.out x)))

include hbase in
/-- **The space of ground states is the range of the product of the plaquette operators**: a
vector is fixed by every plaquette operator if and only if it is in the range of their
product. -/
theorem range_noncommProd_plaquette [CharZero k] [Fintype V] [DecidableEq V] :
    LinearMap.range (Finset.univ.noncommProd (plaquette k (C := C) M o base)
        (fun p _ q _ _ => commute_plaquette k M o base p q)) =
      ⨅ p, LinearMap.ker (plaquette k (C := C) M o base p - 1) :=
  range_noncommProd (plaquette k M o base)
    (isIdempotentElem_plaquette k M o base hbase)
    fun p q _ => commute_plaquette k M o base p q

include hbase in
/-- **The product of the plaquette operators kills exactly the relations of the closed
surface**: its kernel is the submodule of the relations that fill the vertices in. -/
theorem ker_noncommProd_plaquette [CharZero k] [Fintype V] [DecidableEq V] :
    LinearMap.ker (Finset.univ.noncommProd (plaquette k (C := C) M o base)
        (fun p _ q _ _ => commute_plaquette k M o base p q)) =
      loopRelations k C M o base := by
  refine le_antisymm (fun x hx => ?_) ?_
  · have h := sub_noncommProd_apply_mem (plaquette k (C := C) M o base)
      (loopRelations k C M o base) Finset.univ
      (fun p _ q _ _ => commute_plaquette k M o base p q)
      (fun p _ y => sub_plaquette_apply_mem k M o base p y) x
    rwa [LinearMap.mem_ker.1 hx, sub_zero] at h
  · refine span_le_ker_noncommProd (plaquette k (C := C) M o base)
      (fun p q _ => commute_plaquette k M o base p q) _ ?_
    rintro _ ⟨p, A, G, rfl⟩
    refine ⟨p, ?_⟩
    rw [← loops_mk]
    exact plaquette_apply_loops_sub_smul k M o base hbase p A _

include hbase in
/-- **The space of ground states is the quotient by the loop relations**: the map from the
string-net space of the surface without the vertices to its quotient by the relations that
remove a loop around a vertex restricts to a bijection from the space of the vectors fixed by
every plaquette operator. -/
theorem bijective_mkQ_comp_subtype_plaquette [CharZero k] :
    Function.Bijective ((loopRelations k C M o base).mkQ ∘ₗ
      (⨅ p, LinearMap.ker (plaquette k (C := C) M o base p - 1)).subtype) := by
  classical
  have hfinV : Finite V := Finite.of_surjective M.vert M.vert_surjective
  let _ : Fintype V := Fintype.ofFinite V
  refine bijective_mkQ_comp_subtype (plaquette k M o base)
    (isIdempotentElem_plaquette k M o base hbase)
    (fun p q _ => commute_plaquette k M o base p q) _ ?_
    (sub_plaquette_apply_mem k M o base)
  rintro _ ⟨p, A, G, rfl⟩
  refine ⟨p, ?_⟩
  rw [← loops_mk]
  exact plaquette_apply_loops_sub_smul k M o base hbase p A _

/-! ### The product of the plaquette operators -/

omit [IsAlgClosed k] [IsSpherical C] [IsFusion k C] in
/-- On a surface without vertices, adding loops around the vertices does nothing. -/
theorem loops_eq_id_of_isEmpty [IsEmpty V] (a : V → C) :
    loops k M o base a = LinearMap.id := by
  have hE : IsEmpty E := ⟨fun e => isEmptyElim (M.vert (M.edge_surjective e).choose)⟩
  have hF : IsEmpty F := ⟨fun f => isEmptyElim (M.vert (M.face_surjective f).choose)⟩
  have hmk : ∀ (X X' : E → C) (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f)
      (ψ' : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X' f),
      mk k M o base X ψ = mk k M o base X' ψ' := by
    intro X X' ψ ψ'
    obtain rfl : X = X' := funext fun e => isEmptyElim e
    congr 1
    exact funext fun f => isEmptyElim f
  refine hom_ext fun X ψ => ?_
  rw [loops_mk k M o base a ⟨X, ψ⟩, LinearMap.id_apply]
  exact hmk _ _ _ _

omit [IsAlgClosed k] [IsSpherical C] [IsFusion k C] in
/-- Adding loops coloured by the unit object after a loop around a vertex adds the loop. -/
theorem loops_unit_mul_loops_loopAt (p : V) (X : C) :
    loops k M o base (fun _ => 𝟙_ C) * loops k M o base (loopAt p X) =
      loops k M o base (loopAt p X) := by
  rw [Module.End.mul_eq_comp, loops_comp]
  exact loops_congr_iso o base _ _ fun v => ⟨ρ_ _⟩

omit [IsAlgClosed k] [IsSpherical C] [IsFusion k C] in
/-- Adding a loop around a vertex after loops coloured by the unit object adds the loop. -/
theorem loops_loopAt_mul_loops_unit (p : V) (X : C) :
    loops k M o base (loopAt p X) * loops k M o base (fun _ => 𝟙_ C) =
      loops k M o base (loopAt p X) := by
  rw [Module.End.mul_eq_comp, loops_comp]
  exact loops_congr_iso o base _ _ fun v => ⟨λ_ _⟩

omit [IsAlgClosed k] [IsSpherical C] in
/-- The operator that adds loops coloured by the unit object commutes with the plaquette
operators. -/
theorem commute_loops_unit_plaquette (p : V) :
    Commute (loops k M o base (fun _ => 𝟙_ C)) (plaquette k M o base p) := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  unfold plaquette
  simp only [finsum_eq_sum_of_fintype]
  refine Commute.smul_right (Commute.sum_right _ _ _ fun i _ => Commute.smul_right ?_ _) _
  unfold Commute SemiconjBy
  rw [loops_unit_mul_loops_loopAt k M o base,
    loops_loopAt_mul_loops_unit k M o base]

omit [IsAlgClosed k] [IsSpherical C] in
/-- Adding loops coloured by the unit object after a plaquette operator is the plaquette
operator. -/
theorem loops_unit_mul_plaquette (p : V) :
    loops k M o base (fun _ => 𝟙_ C) * plaquette k M o base p = plaquette k M o base p := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  unfold plaquette
  simp only [finsum_eq_sum_of_fintype, mul_smul_comm, Finset.mul_sum,
    loops_unit_mul_loops_loopAt k M o base]

omit [IsAlgClosed k] [IsSpherical C] [IsFusion k C] in
/-- Adding a loop around a vertex `p`, after loops around the vertices of a set `s` that does
not contain `p`, adds loops around the vertices of `s` and around `p`. -/
theorem loops_loopAt_mul_loops_ite [DecidableEq V] {s : Finset V} {p : V} (hp : p ∉ s)
    (j : SimpleClass C) (κ : V → SimpleClass C) :
    loops k M o base (loopAt p j.out) *
        loops k M o base (fun v => if v ∈ s then (κ v).out else 𝟙_ C) =
      loops k M o base
        (fun v => if v ∈ insert p s then (Function.update κ p j v).out else 𝟙_ C) := by
  rw [Module.End.mul_eq_comp, loops_comp]
  refine loops_congr_iso o base _ _ fun v => ?_
  unfold loopAt
  by_cases hv : v = p
  · subst hv
    rw [if_neg hp, if_pos rfl, if_pos (Finset.mem_insert_self _ _), Function.update_self]
    exact ⟨λ_ _⟩
  · rw [if_neg hv, Function.update_of_ne hv]
    by_cases hvs : v ∈ s
    · rw [if_pos hvs, if_pos (Finset.mem_insert_of_mem hvs)]
      exact ⟨ρ_ _⟩
    · rw [if_neg hvs, if_neg (fun h => hvs ((Finset.mem_insert.1 h).resolve_left hv))]
      exact ⟨ρ_ _⟩

/-- The product of the plaquette operators of the vertices of a set `s`, followed by the
operator that adds loops coloured by the unit object, as a sum over the colourings `κ` of the
vertices by classes of simple objects: the loops around the vertices `v` of `s` coloured by
`κ v`, weighted by the dimensions of these colours. The colours of the vertices outside `s` do
not matter, and each of them is summed with total weight one. -/
theorem loops_unit_mul_noncommProd_plaquette [CharZero k] [Fintype V] [DecidableEq V]
    [Fintype (SimpleClass C)] (s : Finset V)
    (hs : (s : Set V).Pairwise fun p q =>
      Commute (plaquette k (C := C) M o base p) (plaquette k M o base q)) :
    loops k M o base (fun _ => 𝟙_ C) * s.noncommProd (plaquette k (C := C) M o base) hs =
      ∑ κ : V → SimpleClass C,
        ((∏ v ∈ s, (∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ *
            PivotalCategoryB.scalarDim k (κ v).out) *
          ∏ v ∈ sᶜ, (∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ *
            PivotalCategoryB.scalarDim k (κ v).out ^ 2) •
          loops k M o base (fun v => if v ∈ s then (κ v).out else 𝟙_ C) := by
  have hD : (∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2) ≠ 0 := by
    have h := PivotalCategoryB.categoryDim_out_ne_zero k (C := C)
    rwa [PivotalCategoryB.categoryDim, finsum_eq_sum_of_fintype] at h
  have hone : ∑ j : SimpleClass C,
      (∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ *
        PivotalCategoryB.scalarDim k j.out ^ 2 = 1 := by
    rw [← Finset.mul_sum, inv_mul_cancel₀ hD]
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.noncommProd_empty, mul_one]
    simp only [Finset.prod_empty, one_mul, Finset.compl_empty, Finset.notMem_empty, if_false]
    rw [← Finset.sum_smul, ← Fintype.prod_sum (fun (_ : V) (j : SimpleClass C) =>
      (∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ *
        PivotalCategoryB.scalarDim k j.out ^ 2)]
    simp only [hone, Finset.prod_const_one, one_smul]
  | insert p s hp ih =>
    have hs' : (s : Set V).Pairwise fun p q =>
        Commute (plaquette k (C := C) M o base p) (plaquette k M o base q) :=
      hs.mono fun _ => Finset.mem_insert_of_mem
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hp, ← mul_assoc,
      (commute_loops_unit_plaquette k M o base p).eq, mul_assoc, ih hs']
    -- the plaquette operator of `p` as a sum over the colours of the loop
    have hB : plaquette k (C := C) M o base p =
        ∑ j : SimpleClass C, ((∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ *
          PivotalCategoryB.scalarDim k j.out) • loops k M o base (loopAt p j.out) := by
      unfold plaquette
      simp only [finsum_eq_sum_of_fintype, Finset.smul_sum, smul_smul]
    rw [hB, Finset.sum_mul]
    simp only [Finset.mul_sum, smul_mul_smul_comm,
      loops_loopAt_mul_loops_ite k M o base hp]
    -- both sides as sums over a colour and a colouring
    have hR : ∀ κ : V → SimpleClass C,
        ((∏ v ∈ insert p s, (∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ *
            PivotalCategoryB.scalarDim k (κ v).out) *
          ∏ v ∈ (insert p s)ᶜ, (∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ *
            PivotalCategoryB.scalarDim k (κ v).out ^ 2) •
          loops k M o base (fun v => if v ∈ insert p s then (κ v).out else 𝟙_ C) =
        ∑ j : SimpleClass C,
          (((∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ *
            PivotalCategoryB.scalarDim k j.out ^ 2) *
          ((∏ v ∈ insert p s, (∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ *
            PivotalCategoryB.scalarDim k (κ v).out) *
          ∏ v ∈ (insert p s)ᶜ, (∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ *
            PivotalCategoryB.scalarDim k (κ v).out ^ 2)) •
          loops k M o base (fun v => if v ∈ insert p s then (κ v).out else 𝟙_ C) := by
      intro κ
      rw [← Finset.sum_smul, ← Finset.sum_mul, hone, one_mul]
    simp only [hR]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (V → SimpleClass C))),
      ← Finset.sum_product', ← Finset.sum_product']
    -- exchange the colour of the loop around `p` with the colour of `p` in the colouring
    refine Finset.sum_bij' (fun x _ => (x.2 p, Function.update x.2 p x.1))
      (fun x _ => (x.2 p, Function.update x.2 p x.1)) (fun _ _ => Finset.mem_univ _)
      (fun _ _ => Finset.mem_univ _) (fun x _ => ?_) (fun x _ => ?_) (fun x _ => ?_)
    · simp only [Function.update_self, Function.update_idem, Function.update_eq_self]
    · simp only [Function.update_self, Function.update_idem, Function.update_eq_self]
    · obtain ⟨j, κ⟩ := x
      dsimp only
      congr 1
      have h1 : ∏ v ∈ insert p s, (∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ *
            PivotalCategoryB.scalarDim k (Function.update κ p j v).out =
          ((∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ *
            PivotalCategoryB.scalarDim k j.out) *
          ∏ v ∈ s, (∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ *
            PivotalCategoryB.scalarDim k (κ v).out := by
        rw [Finset.prod_insert hp, Function.update_self]
        congr 1
        exact Finset.prod_congr rfl fun v hv => by
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hv hp)]
      have h2 : ∏ v ∈ (insert p s)ᶜ,
            (∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ *
            PivotalCategoryB.scalarDim k (Function.update κ p j v).out ^ 2 =
          ∏ v ∈ (insert p s)ᶜ, (∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ *
            PivotalCategoryB.scalarDim k (κ v).out ^ 2 :=
        Finset.prod_congr rfl fun v hv => by
          rw [Function.update_of_ne (by
            rintro rfl
            exact Finset.mem_compl.1 hv (Finset.mem_insert_self _ _))]
      have h3 : ∏ v ∈ sᶜ, (∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ *
            PivotalCategoryB.scalarDim k (κ v).out ^ 2 =
          ((∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ *
            PivotalCategoryB.scalarDim k (κ p).out ^ 2) *
          ∏ v ∈ (insert p s)ᶜ, (∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ *
            PivotalCategoryB.scalarDim k (κ v).out ^ 2 := by
        rw [Finset.compl_insert]
        exact (Finset.mul_prod_erase _ _ (Finset.mem_compl.2 hp)).symm
      rw [h1, h2, h3]
      ring

/-- **The product of the plaquette operators of all vertices** is the sum, over the colourings
`κ` of the vertices by classes of simple objects, of the operators that add a loop coloured
`κ v` around every vertex `v`, weighted by the product of the dimensions of the colours and by
the inverse of the sum of the squares of the dimensions of the simple objects for every
vertex. -/
theorem noncommProd_plaquette [CharZero k] [Fintype V] [DecidableEq V] :
    Finset.univ.noncommProd (plaquette k (C := C) M o base)
        (fun p _ q _ _ => commute_plaquette k M o base p q) =
      (∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ ^ Nat.card V •
        ∑ᶠ κ : V → SimpleClass C, (∏ᶠ v, PivotalCategoryB.scalarDim k (κ v).out) •
          loops k M o base (fun v => (κ v).out) := by
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hmain := loops_unit_mul_noncommProd_plaquette k (C := C) M o base Finset.univ
    (fun p _ q _ _ => commute_plaquette k M o base p q)
  have hunit : loops k M o base (fun _ => 𝟙_ C) *
      Finset.univ.noncommProd (plaquette k (C := C) M o base)
        (fun p _ q _ _ => commute_plaquette k M o base p q) =
      Finset.univ.noncommProd (plaquette k (C := C) M o base)
        (fun p _ q _ _ => commute_plaquette k M o base p q) := by
    cases isEmpty_or_nonempty V with
    | inl hV =>
      rw [loops_eq_id_of_isEmpty]
      exact one_mul _
    | inr hV =>
      obtain ⟨p⟩ := hV
      have h := Finset.mul_noncommProd_erase Finset.univ (Finset.mem_univ p)
        (plaquette k (C := C) M o base)
        (fun p _ q _ _ => commute_plaquette k M o base p q)
      rw [← h, ← mul_assoc, loops_unit_mul_plaquette k M o base]
  rw [← hunit, hmain]
  simp only [finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype, Finset.compl_univ,
    Finset.prod_empty, mul_one, Finset.mem_univ, if_true, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Finset.smul_sum, smul_smul, Nat.card_eq_fintype_card,
    Finset.card_empty, pow_zero]

/-- **The product of the plaquette operators along a list of all vertices** without
repetitions is the sum, over the colourings `κ` of the vertices by classes of simple objects, of
the operators that add a loop coloured `κ v` around every vertex `v`, weighted by the product
of the dimensions of the colours and by the inverse of the sum of the squares of the dimensions
of the simple objects for every vertex. -/
theorem list_prod_plaquette [CharZero k] (L : List V) (hL : L.Nodup) (hmem : ∀ p, p ∈ L) :
    (L.map (plaquette k (C := C) M o base)).prod =
      (∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ ^ Nat.card V •
        ∑ᶠ κ : V → SimpleClass C, (∏ᶠ v, PivotalCategoryB.scalarDim k (κ v).out) •
          loops k M o base (fun v => (κ v).out) := by
  classical
  have hfinV : Finite V := Finite.of_surjective M.vert M.vert_surjective
  let _ : Fintype V := Fintype.ofFinite V
  rw [← noncommProd_plaquette k M o base,
    ← Finset.noncommProd_toFinset L (plaquette k (C := C) M o base)
      (fun p _ q _ _ => commute_plaquette k M o base p q) hL]
  exact Finset.noncommProd_congr
    (Finset.eq_univ_iff_forall.2 fun p => List.mem_toFinset.2 (hmem p)) (fun _ _ => rfl) _

end Algebra

end StringNet
