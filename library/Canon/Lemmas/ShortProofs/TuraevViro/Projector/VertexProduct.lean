/-
The projectors against the map of a relative complex, from one vertex at a time.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.LoopOperator
import Canon.TuraevViro.Extended.RelativeComplex

/-!
# The projectors against the map of a relative complex

The projector of a surface is the product of the operators of its vertices.  When the operator
of a common vertex of the two surfaces intertwines with the map of a relative complex between
them and that of a vertex of one surface alone is absorbed by it, the two projectors intertwine
with the map.

## Main results

* `ShortProofs.TuraevViroExtended.comp_vertexOperator_eq_self`,
  `vertexOperator_comp_eq_self`, `vertexOperator_comp_eq_comp`: from loops to vertices.
* `ShortProofs.TuraevViroExtended.projector_comp_map_of_vertexOperator`: from vertices to the
  projectors.
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory TensorCat StringNet TuraevViro

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {v : ι → Fin n} (S : DiscClosure K P v) (Y : ι → Center C)
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

section Loops

variable {A : Type*} [AddCommGroup A] [Module k A]

omit [IsSpherical C] in
/-- A map after which every loop at a vertex is its dimension absorbs the operator of the
vertex. -/
theorem comp_vertexOperator_eq_self
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0) (q : Fin n)
    (g : S.space k Y →ₗ[k] A)
    (h : ∀ i : SimpleClass C,
      g ∘ₗ loopOperator k S.toMap S.orientation S.base (S.colours Y) r (loopAt q i.out) =
        PivotalCategoryB.scalarDim k i.out • g) :
    g ∘ₗ vertexOperator k S.toMap S.orientation S.base (S.colours Y) r q = g := by
  have hfinS : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  rw [PivotalCategoryB.categoryDim, finsum_eq_sum_of_fintype] at hdim
  refine LinearMap.ext fun x => ?_
  have h' := fun i => LinearMap.congr_fun (h i) x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h'
  simp only [vertexOperator, finsum_eq_sum_of_fintype, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, map_smul, map_sum, h', smul_smul, ← pow_two, ← Finset.sum_smul]
  rw [inv_mul_cancel₀ hdim, one_smul]

omit [IsSpherical C] in
/-- A map before which every loop at a vertex is its dimension absorbs the operator of the
vertex. -/
theorem vertexOperator_comp_eq_self
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0) (q : Fin n)
    (g : A →ₗ[k] S.space k Y)
    (h : ∀ i : SimpleClass C,
      loopOperator k S.toMap S.orientation S.base (S.colours Y) r (loopAt q i.out) ∘ₗ g =
        PivotalCategoryB.scalarDim k i.out • g) :
    vertexOperator k S.toMap S.orientation S.base (S.colours Y) r q ∘ₗ g = g := by
  have hfinS : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  rw [PivotalCategoryB.categoryDim, finsum_eq_sum_of_fintype] at hdim
  refine LinearMap.ext fun x => ?_
  have h' := fun i => LinearMap.congr_fun (h i) x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h'
  simp only [vertexOperator, finsum_eq_sum_of_fintype, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, h', smul_smul, ← pow_two, ← Finset.sum_smul]
  rw [inv_mul_cancel₀ hdim, one_smul]

omit [IsSpherical C] in
/-- A map that intertwines the loops at two vertices intertwines their operators. -/
theorem vertexOperator_comp_eq_comp {n' : ℕ} {K' : PreAbstractSimplicialComplex (Fin n')}
    {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'} (S' : DiscClosure K' P' v') (q : Fin n)
    (q' : Fin n') (g : S.space k Y →ₗ[k] S'.space k Y)
    (h : ∀ i : SimpleClass C,
      loopOperator k S'.toMap S'.orientation S'.base (S'.colours Y) r (loopAt q' i.out) ∘ₗ g =
        g ∘ₗ loopOperator k S.toMap S.orientation S.base (S.colours Y) r (loopAt q i.out)) :
    vertexOperator k S'.toMap S'.orientation S'.base (S'.colours Y) r q' ∘ₗ g =
      g ∘ₗ vertexOperator k S.toMap S.orientation S.base (S.colours Y) r q := by
  have hfinS : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  refine LinearMap.ext fun x => ?_
  have h' := fun i => LinearMap.congr_fun (h i) x
  simp only [LinearMap.comp_apply] at h'
  simp only [vertexOperator, finsum_eq_sum_of_fintype, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, map_smul, map_sum, h']

end Loops

variable {n' m : ℕ} {K' : PreAbstractSimplicialComplex (Fin n')} {P' : Set (Fin 3 → Fin n')}
  {v' : ι → Fin n'} {S} {S' : DiscClosure K' P' v'} {L : PreAbstractSimplicialComplex (Fin m)}
  {Q : Set (Fin 4 → Fin m)}

open Classical in
/-- **Projectors and map, from one vertex at a time.**  When the operator of a common vertex
intertwines with a map and that of a vertex of one surface alone is absorbed, the projectors
intertwine with the map. -/
theorem projector_comp_map_of_vertexOperator (W : RelativeComplex S S' L Q) [Finite ι]
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (g : S.space k Y →ₗ[k] S'.space k Y)
    (hcommon : ∀ q q', W.source q = W.target q' →
      vertexOperator k S'.toMap S'.orientation S'.base (S'.colours Y) r q' ∘ₗ g =
        g ∘ₗ vertexOperator k S.toMap S.orientation S.base (S.colours Y) r q)
    (hsource : ∀ q, W.source q ∉ Set.range W.target →
      g ∘ₗ vertexOperator k S.toMap S.orientation S.base (S.colours Y) r q = g)
    (htarget : ∀ q', W.target q' ∉ Set.range W.source →
      vertexOperator k S'.toMap S'.orientation S'.base (S'.colours Y) r q' ∘ₗ g = g) :
    S'.projector k Y r ∘ₗ g = g ∘ₗ S.projector k Y r := by
  let f : Fin n → Module.End k (S.space k Y) :=
    vertexOperator k S.toMap S.orientation S.base (S.colours Y) r
  let f' : Fin n' → Module.End k (S'.space k Y) :=
    vertexOperator k S'.toMap S'.orientation S'.base (S'.colours Y) r
  -- the vertices of one surface alone are absorbed
  have habs : ∀ l : List (Fin n), (∀ q ∈ l, W.source q ∉ Set.range W.target) →
      g ∘ₗ (l.map f).prod = g := by
    intro l hl
    induction l with
    | nil => rfl
    | cons q l ih =>
      rw [List.map_cons, List.prod_cons, Module.End.mul_eq_comp, ← LinearMap.comp_assoc,
        hsource q (hl q List.mem_cons_self), ih fun x hx => hl x (List.mem_cons_of_mem q hx)]
  have habs' : ∀ l : List (Fin n'), (∀ q ∈ l, W.target q ∉ Set.range W.source) →
      (l.map f').prod ∘ₗ g = g := by
    intro l hl
    induction l with
    | nil => rfl
    | cons q l ih =>
      rw [List.map_cons, List.prod_cons, Module.End.mul_eq_comp, LinearMap.comp_assoc,
        ih fun x hx => hl x (List.mem_cons_of_mem q hx), htarget q (hl q List.mem_cons_self)]
  -- the common vertices, in one order
  let pr : Fin n → Bool := fun q => decide (W.source q ∈ Set.range W.target)
  let pr' : Fin n' → Bool := fun q => decide (W.target q ∈ Set.range W.source)
  let c := (List.finRange n).filter pr
  let o := (List.finRange n).filter fun q => !pr q
  have hc : ∀ q ∈ c, ∃ q', W.target q' = W.source q := fun q hq =>
    by simpa [pr] using (List.mem_filter.1 hq).2
  let match' : {q // q ∈ c} → Fin n' := fun q => (hc q.1 q.2).choose
  have hmatch : ∀ q, W.target (match' q) = W.source q.1 := fun q => (hc q.1 q.2).choose_spec
  let c' := c.attach.map match'
  let o' := (List.finRange n').filter fun q => !pr' q
  have hnd : (o ++ c).Nodup := List.nodup_append.2 ⟨(List.nodup_finRange n).filter _,
    (List.nodup_finRange n).filter _, fun a ha b hb e => by
      have h1 := (List.mem_filter.1 ha).2
      have h2 := (List.mem_filter.1 hb).2
      rw [e, h2] at h1
      exact absurd h1 (by decide)⟩
  have hnd' : (o' ++ c').Nodup := by
    refine List.nodup_append.2 ⟨(List.nodup_finRange n').filter _,
      ((List.nodup_finRange n).filter _).attach.map fun a b e => ?_, fun a ha b hb e => ?_⟩
    · exact Subtype.ext (W.source_strictMono.injective
        ((hmatch a).symm.trans ((congrArg W.target e).trans (hmatch b))))
    · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hb
      have h1 := (List.mem_filter.1 ha).2
      simp only [pr', e, hmatch, Set.mem_range_self, decide_true, Bool.not_true,
        Bool.false_eq_true] at h1
  have hmem : ∀ q, q ∈ o ++ c := fun q => by
    cases h : pr q <;> simp [o, c, h]
  have hmem' : ∀ q, q ∈ o' ++ c' := fun q => by
    cases h : pr' q
    · simp [o', h]
    · obtain ⟨p, hp⟩ := of_decide_eq_true h
      have hpc : p ∈ c := List.mem_filter.2 ⟨List.mem_finRange p, decide_eq_true ⟨q, hp.symm⟩⟩
      exact List.mem_append_right _ (List.mem_map.2 ⟨⟨p, hpc⟩, List.mem_attach _ _,
        W.target_strictMono.injective ((hmatch _).trans hp)⟩)
  have hint : g ∘ₗ (c.map f).prod = (c'.map f').prod ∘ₗ g := by
    have h := comp_list_prod g (fun q : {q // q ∈ c} => f q.1) (fun q => f' (match' q))
      (fun q => (hcommon q.1 (match' q) (hmatch q).symm).symm) c.attach
    rwa [show c.attach.map (fun q => f q.1) = c.map f from c.attach_map_val (f := f),
      show c.attach.map (fun q => f' (match' q)) = c'.map f' by
        simp only [c', List.map_map]; rfl] at h
  have hP := list_prod_vertexOperator k S.toMap S.orientation S.base r hdim (S.colours Y)
    (o ++ c) hnd hmem
  have hP' := list_prod_vertexOperator k S'.toMap S'.orientation S'.base r hdim (S'.colours Y)
    (o' ++ c') hnd' hmem'
  rw [DiscClosure.projector, DiscClosure.projector, ← hP, ← hP', List.map_append,
    List.map_append, List.prod_append, List.prod_append]
  rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.comp_assoc, ← hint,
    ← LinearMap.comp_assoc, habs' o' fun q hq => by simpa [pr'] using (List.mem_filter.1 hq).2,
    ← LinearMap.comp_assoc, habs o fun q hq => by simpa [pr] using (List.mem_filter.1 hq).2]

end ShortProofs.TuraevViroExtended
