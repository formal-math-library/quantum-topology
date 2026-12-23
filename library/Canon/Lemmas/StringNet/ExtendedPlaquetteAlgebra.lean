/-
The plaquette operators of the string-net model on an extended surface are commuting
idempotents.
-/
import Canon.Lemmas.StringNet.ExtendedLoopAdditive
import Canon.Lemmas.StringNet.ExtendedLoopCompose
import Canon.Lemmas.StringNet.PlaquetteAlgebra

/-!
# The algebra of the plaquette operators on an extended surface

Let `extendedLoops a` be the operator on the string-net space of an extended surface without
the vertices of a cell decomposition that adds a loop coloured `a v` around every vertex `v`;
the loop around the marked point of an embedded disc crosses the strand from the marked point
by the half-braiding.  As on a closed surface (`Canon.Lemmas.StringNet.PlaquetteAlgebra`), the
properties of the operators
`B_p = (∑ i, d_i ^ 2)⁻¹ • ∑ i, d_i • extendedLoops (loopAt p i)` of a spherical fusion category
follow from three properties of the loop operators:

* adding loops twice adds the loops coloured by the tensor products
  (`StringNet.extendedLoops_comp`);
* the operator depends on the colours of the loops up to isomorphism only
  (`StringNet.extendedLoops_congr_iso`);
* a loop coloured by a direct sum of simple objects is the sum of the loops coloured by the
  summands (`StringNet.extendedLoops_loopAt_decomposition`).

## Main statements

* `StringNet.isIdempotentElem_extendedPlaquette`, `StringNet.commute_extendedPlaquette`: the
  operators `B_p` are commuting idempotents.
* `StringNet.extendedPlaquette_mul_extendedLoops_loopAt`: `B_p` absorbs a loop around `p`, at
  the price of the dimension of its colour.
* `StringNet.range_noncommProd_extendedPlaquette`: the vectors fixed by every `B_p` are the
  range of the product of the `B_p`.
* `StringNet.noncommProd_extendedPlaquette`, `StringNet.list_prod_extendedPlaquette`: the
  product of the `B_p` over all vertices `p` is the sum over the colourings `κ` of the vertices
  by simple objects of the operators that add a loop coloured `κ v` around every vertex `v`,
  weighted by the dimensions.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D) (Y : F → Option (Center C))

section Algebra

variable (hbase : ∀ f, M.face (base f) = f)

omit [IsAlgClosed k] [IsSpherical C] [IsFusion k C] in
/-- On an extended surface, adding a loop coloured `B` around a vertex and then a loop coloured
`A` around the same vertex adds a loop coloured `B ⊗ A`. -/
theorem extendedLoops_loopAt_mul (p : V) (A B : C) :
    extendedLoops k M o base Y (loopAt p A) * extendedLoops k M o base Y (loopAt p B) =
      extendedLoops k M o base Y (loopAt p (B ⊗ A)) := by
  rw [Module.End.mul_eq_comp, extendedLoops_comp]
  exact extendedLoops_congr_iso o base Y _ _ (nonempty_loopAt_tensor_iso p A B)

omit [IsAlgClosed k] [IsSpherical C] [IsFusion k C] in
/-- On an extended surface the operators that add a loop around two different vertices
commute. -/
theorem commute_extendedLoops_loopAt {p q : V} (hpq : p ≠ q) (A B : C) :
    Commute (extendedLoops k M o base Y (loopAt p A))
      (extendedLoops k M o base Y (loopAt q B)) := by
  unfold Commute SemiconjBy
  rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, extendedLoops_comp, extendedLoops_comp]
  exact extendedLoops_congr_iso o base Y _ _ (nonempty_loopAt_tensor_comm_iso hpq A B)

include hbase in
omit [IsSpherical C] in
/-- On an extended surface the operator of a loop around a vertex coloured by an object is the
sum, over the classes of simple objects, of the multiplicity of the class in the object times
the operator of the loop coloured by the class. -/
theorem extendedLoops_loopAt_eq_finsum (p : V) (A : C) :
    extendedLoops k M o base Y (loopAt p A) = ∑ᶠ b : SimpleClass C,
      Module.finrank k (b.out ⟶ A) • extendedLoops k M o base Y (loopAt p b.out) := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  exact eq_sum_finrank_smul_of_additive k
    (fun A : C => extendedLoops k M o base Y (loopAt p A))
    (fun _ dec => extendedLoops_loopAt_decomposition o base Y hbase p dec) A

include hbase in
/-- **The plaquette operators of an extended surface are idempotent.** -/
theorem isIdempotentElem_extendedPlaquette [CharZero k] (p : V) :
    IsIdempotentElem (extendedPlaquette k (C := C) M o base Y p) :=
  isIdempotentElem_loopProjector' k (fun A : C => extendedLoops k M o base Y (loopAt p A))
    (extendedLoops_loopAt_eq_finsum k M o base Y hbase p)
    (extendedLoops_loopAt_mul k M o base Y p)

include hbase in
/-- On an extended surface the plaquette operator of a vertex `p` absorbs a loop around `p`
added before it, at the price of the dimension of the colour of the loop. -/
theorem extendedPlaquette_mul_extendedLoops_loopAt (p : V) (A : C) :
    extendedPlaquette k M o base Y p * extendedLoops k M o base Y (loopAt p A) =
      PivotalCategoryB.scalarDim k A • extendedPlaquette k M o base Y p :=
  loopProjector_mul' k (fun A : C => extendedLoops k M o base Y (loopAt p A))
    (extendedLoops_loopAt_eq_finsum k M o base Y hbase p)
    (extendedLoops_loopAt_mul k M o base Y p) A

include hbase in
/-- On an extended surface the plaquette operator of a vertex `p` absorbs a loop around `p`
added after it, at the price of the dimension of the colour of the loop. -/
theorem extendedLoops_loopAt_mul_extendedPlaquette (p : V) (A : C) :
    extendedLoops k M o base Y (loopAt p A) * extendedPlaquette k M o base Y p =
      PivotalCategoryB.scalarDim k A • extendedPlaquette k M o base Y p :=
  mul_loopProjector' k (fun A : C => extendedLoops k M o base Y (loopAt p A))
    (extendedLoops_loopAt_eq_finsum k M o base Y hbase p)
    (extendedLoops_loopAt_mul k M o base Y p) A

omit [IsAlgClosed k] [IsSpherical C] in
/-- **The plaquette operators of an extended surface commute.** -/
theorem commute_extendedPlaquette (p q : V) :
    Commute (extendedPlaquette k (C := C) M o base Y p) (extendedPlaquette k M o base Y q) := by
  classical
  by_cases hpq : p = q
  · rw [hpq]
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  unfold extendedPlaquette
  simp only [finsum_eq_sum_of_fintype]
  refine (Commute.smul_right ?_ _).smul_left _
  refine Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => ?_
  exact ((commute_extendedLoops_loopAt k M o base Y hpq _ _).smul_right _).smul_left _

include hbase in
/-- On an extended surface a vector is fixed by every plaquette operator if and only if it is
in the range of their product. -/
theorem range_noncommProd_extendedPlaquette [CharZero k] [Fintype V] [DecidableEq V] :
    LinearMap.range (Finset.univ.noncommProd (extendedPlaquette k (C := C) M o base Y)
        (fun p _ q _ _ => commute_extendedPlaquette k M o base Y p q)) =
      ⨅ p, LinearMap.ker (extendedPlaquette k (C := C) M o base Y p - 1) :=
  range_noncommProd (extendedPlaquette k M o base Y)
    (isIdempotentElem_extendedPlaquette k M o base Y hbase)
    fun p q _ => commute_extendedPlaquette k M o base Y p q

/-! ### The product of the plaquette operators -/

omit [IsAlgClosed k] [IsSpherical C] [IsFusion k C] in
/-- On an extended surface without vertices, adding loops around the vertices does nothing. -/
theorem extendedLoops_eq_id_of_isEmpty [IsEmpty V] (a : V → C) :
    extendedLoops k M o base Y a = LinearMap.id := by
  have hE : IsEmpty E := ⟨fun e => isEmptyElim (M.vert (M.edge_surjective e).choose)⟩
  have hF : IsEmpty F := ⟨fun f => isEmptyElim (M.vert (M.face_surjective f).choose)⟩
  have hmk : ∀ (X X' : E → C) (ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f)
      (ψ' : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X' f),
      extendedMk k M o base Y X ψ = extendedMk k M o base Y X' ψ' := by
    intro X X' ψ ψ'
    obtain rfl : X = X' := funext fun e => isEmptyElim e
    congr 1
    exact funext fun f => isEmptyElim f
  refine extendedHom_ext fun X ψ => ?_
  rw [extendedLoops_mk, LinearMap.id_apply]
  exact hmk _ _ _ _

omit [IsAlgClosed k] [IsSpherical C] [IsFusion k C] in
/-- On an extended surface, adding loops coloured by the unit object after a loop around a
vertex adds the loop. -/
theorem extendedLoops_unit_mul_extendedLoops_loopAt (p : V) (A : C) :
    extendedLoops k M o base Y (fun _ => 𝟙_ C) * extendedLoops k M o base Y (loopAt p A) =
      extendedLoops k M o base Y (loopAt p A) := by
  rw [Module.End.mul_eq_comp, extendedLoops_comp]
  exact extendedLoops_congr_iso o base Y _ _ fun v => ⟨ρ_ _⟩

omit [IsAlgClosed k] [IsSpherical C] [IsFusion k C] in
/-- On an extended surface, adding a loop around a vertex after loops coloured by the unit
object adds the loop. -/
theorem extendedLoops_loopAt_mul_extendedLoops_unit (p : V) (A : C) :
    extendedLoops k M o base Y (loopAt p A) * extendedLoops k M o base Y (fun _ => 𝟙_ C) =
      extendedLoops k M o base Y (loopAt p A) := by
  rw [Module.End.mul_eq_comp, extendedLoops_comp]
  exact extendedLoops_congr_iso o base Y _ _ fun v => ⟨λ_ _⟩

omit [IsAlgClosed k] [IsSpherical C] in
/-- On an extended surface the operator that adds loops coloured by the unit object commutes
with the plaquette operators. -/
theorem commute_extendedLoops_unit_extendedPlaquette (p : V) :
    Commute (extendedLoops k M o base Y (fun _ => 𝟙_ C))
      (extendedPlaquette k M o base Y p) := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  unfold extendedPlaquette
  simp only [finsum_eq_sum_of_fintype]
  refine Commute.smul_right (Commute.sum_right _ _ _ fun i _ => Commute.smul_right ?_ _) _
  unfold Commute SemiconjBy
  rw [extendedLoops_unit_mul_extendedLoops_loopAt k M o base Y,
    extendedLoops_loopAt_mul_extendedLoops_unit k M o base Y]

omit [IsAlgClosed k] [IsSpherical C] in
/-- On an extended surface, adding loops coloured by the unit object after a plaquette
operator is the plaquette operator. -/
theorem extendedLoops_unit_mul_extendedPlaquette (p : V) :
    extendedLoops k M o base Y (fun _ => 𝟙_ C) * extendedPlaquette k M o base Y p =
      extendedPlaquette k M o base Y p := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  unfold extendedPlaquette
  simp only [finsum_eq_sum_of_fintype, mul_smul_comm, Finset.mul_sum,
    extendedLoops_unit_mul_extendedLoops_loopAt k M o base Y]

omit [IsAlgClosed k] [IsSpherical C] [IsFusion k C] in
/-- On an extended surface, adding a loop around a vertex `p`, after loops around the vertices
of a set `s` that does not contain `p`, adds loops around the vertices of `s` and around `p`. -/
theorem extendedLoops_loopAt_mul_extendedLoops_ite [DecidableEq V] {s : Finset V} {p : V}
    (hp : p ∉ s) (j : SimpleClass C) (κ : V → SimpleClass C) :
    extendedLoops k M o base Y (loopAt p j.out) *
        extendedLoops k M o base Y (fun v => if v ∈ s then (κ v).out else 𝟙_ C) =
      extendedLoops k M o base Y
        (fun v => if v ∈ insert p s then (Function.update κ p j v).out else 𝟙_ C) := by
  rw [Module.End.mul_eq_comp, extendedLoops_comp]
  refine extendedLoops_congr_iso o base Y _ _ fun v => ?_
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

/-- On an extended surface, the product of the plaquette operators of the vertices of a set
`s`, followed by the operator that adds loops coloured by the unit object, as a sum over the
colourings `κ` of the vertices by classes of simple objects: the loops around the vertices `v`
of `s` coloured by `κ v`, weighted by the dimensions of these colours. The colours of the
vertices outside `s` do not matter, and each of them is summed with total weight one. -/
theorem extendedLoops_unit_mul_noncommProd_extendedPlaquette [CharZero k] [Fintype V]
    [DecidableEq V] [Fintype (SimpleClass C)] (s : Finset V)
    (hs : (s : Set V).Pairwise fun p q =>
      Commute (extendedPlaquette k (C := C) M o base Y p) (extendedPlaquette k M o base Y q)) :
    extendedLoops k M o base Y (fun _ => 𝟙_ C) *
        s.noncommProd (extendedPlaquette k (C := C) M o base Y) hs =
      ∑ κ : V → SimpleClass C,
        ((∏ v ∈ s, (∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ *
            PivotalCategoryB.scalarDim k (κ v).out) *
          ∏ v ∈ sᶜ, (∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ *
            PivotalCategoryB.scalarDim k (κ v).out ^ 2) •
          extendedLoops k M o base Y (fun v => if v ∈ s then (κ v).out else 𝟙_ C) := by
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
        Commute (extendedPlaquette k (C := C) M o base Y p) (extendedPlaquette k M o base Y q) :=
      hs.mono fun _ => Finset.mem_insert_of_mem
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hp, ← mul_assoc,
      (commute_extendedLoops_unit_extendedPlaquette k M o base Y p).eq, mul_assoc, ih hs']
    -- the plaquette operator of `p` as a sum over the colours of the loop
    have hB : extendedPlaquette k (C := C) M o base Y p =
        ∑ j : SimpleClass C, ((∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ *
          PivotalCategoryB.scalarDim k j.out) • extendedLoops k M o base Y (loopAt p j.out) := by
      unfold extendedPlaquette
      simp only [finsum_eq_sum_of_fintype, Finset.smul_sum, smul_smul]
    rw [hB, Finset.sum_mul]
    simp only [Finset.mul_sum, smul_mul_smul_comm,
      extendedLoops_loopAt_mul_extendedLoops_ite k M o base Y hp]
    -- both sides as sums over a colour and a colouring
    have hR : ∀ κ : V → SimpleClass C,
        ((∏ v ∈ insert p s, (∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ *
            PivotalCategoryB.scalarDim k (κ v).out) *
          ∏ v ∈ (insert p s)ᶜ, (∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ *
            PivotalCategoryB.scalarDim k (κ v).out ^ 2) •
          extendedLoops k M o base Y (fun v => if v ∈ insert p s then (κ v).out else 𝟙_ C) =
        ∑ j : SimpleClass C,
          (((∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ *
            PivotalCategoryB.scalarDim k j.out ^ 2) *
          ((∏ v ∈ insert p s, (∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ *
            PivotalCategoryB.scalarDim k (κ v).out) *
          ∏ v ∈ (insert p s)ᶜ, (∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ *
            PivotalCategoryB.scalarDim k (κ v).out ^ 2)) •
          extendedLoops k M o base Y (fun v => if v ∈ insert p s then (κ v).out else 𝟙_ C) := by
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

/-- **The product of the plaquette operators of all vertices of an extended surface** is the
sum, over the colourings `κ` of the vertices by classes of simple objects, of the operators
that add a loop coloured `κ v` around every vertex `v`, weighted by the product of the
dimensions of the colours and by the inverse of the sum of the squares of the dimensions of the
simple objects for every vertex. -/
theorem noncommProd_extendedPlaquette [CharZero k] [Fintype V] [DecidableEq V] :
    Finset.univ.noncommProd (extendedPlaquette k (C := C) M o base Y)
        (fun p _ q _ _ => commute_extendedPlaquette k M o base Y p q) =
      (∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ ^ Nat.card V •
        ∑ᶠ κ : V → SimpleClass C, (∏ᶠ v, PivotalCategoryB.scalarDim k (κ v).out) •
          extendedLoops k M o base Y (fun v => (κ v).out) := by
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hmain := extendedLoops_unit_mul_noncommProd_extendedPlaquette k (C := C) M o base Y
    Finset.univ (fun p _ q _ _ => commute_extendedPlaquette k M o base Y p q)
  have hunit : extendedLoops k M o base Y (fun _ => 𝟙_ C) *
      Finset.univ.noncommProd (extendedPlaquette k (C := C) M o base Y)
        (fun p _ q _ _ => commute_extendedPlaquette k M o base Y p q) =
      Finset.univ.noncommProd (extendedPlaquette k (C := C) M o base Y)
        (fun p _ q _ _ => commute_extendedPlaquette k M o base Y p q) := by
    cases isEmpty_or_nonempty V with
    | inl hV =>
      rw [extendedLoops_eq_id_of_isEmpty]
      exact one_mul _
    | inr hV =>
      obtain ⟨p⟩ := hV
      have h := Finset.mul_noncommProd_erase Finset.univ (Finset.mem_univ p)
        (extendedPlaquette k (C := C) M o base Y)
        (fun p _ q _ _ => commute_extendedPlaquette k M o base Y p q)
      rw [← h, ← mul_assoc, extendedLoops_unit_mul_extendedPlaquette k M o base Y]
  rw [← hunit, hmain]
  simp only [finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype, Finset.compl_univ,
    Finset.prod_empty, mul_one, Finset.mem_univ, if_true, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Finset.smul_sum, smul_smul, Nat.card_eq_fintype_card,
    Finset.card_empty, pow_zero]

/-- **The product of the plaquette operators of an extended surface along a list of all
vertices** without repetitions is the sum, over the colourings `κ` of the vertices by classes
of simple objects, of the operators that add a loop coloured `κ v` around every vertex `v`,
weighted by the product of the dimensions of the colours and by the inverse of the sum of the
squares of the dimensions of the simple objects for every vertex. -/
theorem list_prod_extendedPlaquette [CharZero k] (L : List V) (hL : L.Nodup)
    (hmem : ∀ p, p ∈ L) :
    (L.map (extendedPlaquette k (C := C) M o base Y)).prod =
      (∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ ^ Nat.card V •
        ∑ᶠ κ : V → SimpleClass C, (∏ᶠ v, PivotalCategoryB.scalarDim k (κ v).out) •
          extendedLoops k M o base Y (fun v => (κ v).out) := by
  classical
  have hfinV : Finite V := Finite.of_surjective M.vert M.vert_surjective
  let _ : Fintype V := Fintype.ofFinite V
  rw [← noncommProd_extendedPlaquette k M o base Y,
    ← Finset.noncommProd_toFinset L (extendedPlaquette k (C := C) M o base Y)
      (fun p _ q _ _ => commute_extendedPlaquette k M o base Y p q) hL]
  exact Finset.noncommProd_congr
    (Finset.eq_univ_iff_forall.2 fun p => List.mem_toFinset.2 (hmem p)) (fun _ _ => rfl) _

end Algebra

end StringNet

