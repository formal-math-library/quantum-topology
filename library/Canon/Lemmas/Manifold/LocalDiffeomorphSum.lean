/-
Local diffeomorphisms and disjoint unions.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Local diffeomorphisms and disjoint unions

* `isLocalDiffeomorphAt_inl`, `isLocalDiffeomorphAt_inr`: the inclusions of the summands of a
  disjoint union of manifolds are local diffeomorphisms.
* `isLocalDiffeomorphAt_comp_inl_iff`, `isLocalDiffeomorphAt_inl_comp_iff` and the `inr` versions:
  a map out of (into a summand of) a disjoint union is a local diffeomorphism at a point of a
  summand exactly when its restriction (corestriction) is.
* `IsLocalDiffeomorph.sum_map`: the disjoint union of two local diffeomorphisms, with the
  pointwise versions `isLocalDiffeomorphAt_sumMap_inl_iff` and `isLocalDiffeomorphAt_sumMap_inr_iff`.
-/

open scoped Manifold Topology ContDiff
open Set

noncomputable section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {G : Type*} [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace G N']
  {n : WithTop ℕ∞}

/-- The inclusion of the left summand of a disjoint union as a partial diffeomorphism; the
inverse retracts the right summand to the point `x₀`. -/
def PartialDiffeomorph.sumInl (x₀ : M) : PartialDiffeomorph I I M (M ⊕ M') n where
  toFun := Sum.inl
  invFun := Sum.elim id (fun _ ↦ x₀)
  source := univ
  target := range Sum.inl
  map_source' x _ := mem_range_self x
  map_target' _ _ := mem_univ _
  left_inv' _ _ := rfl
  right_inv' := by rintro _ ⟨y, rfl⟩; rfl
  open_source := isOpen_univ
  open_target := isOpen_range_inl
  contMDiffOn_toFun := ContMDiff.inl.contMDiffOn
  contMDiffOn_invFun := (contMDiff_id.sumElim contMDiff_const).contMDiffOn

/-- The inclusion of the right summand of a disjoint union as a partial diffeomorphism; the
inverse retracts the left summand to the point `x₀`. -/
def PartialDiffeomorph.sumInr (x₀ : M') : PartialDiffeomorph I I M' (M ⊕ M') n where
  toFun := Sum.inr
  invFun := Sum.elim (fun _ ↦ x₀) id
  source := univ
  target := range Sum.inr
  map_source' x _ := mem_range_self x
  map_target' _ _ := mem_univ _
  left_inv' _ _ := rfl
  right_inv' := by rintro _ ⟨y, rfl⟩; rfl
  open_source := isOpen_univ
  open_target := isOpen_range_inr
  contMDiffOn_toFun := ContMDiff.inr.contMDiffOn
  contMDiffOn_invFun := (contMDiff_const.sumElim contMDiff_id).contMDiffOn

/-- The inclusion of the left summand of a disjoint union is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_inl (x : M) :
    IsLocalDiffeomorphAt I I n (Sum.inl : M → M ⊕ M') x :=
  ⟨PartialDiffeomorph.sumInl x, mem_univ x, eqOn_refl _ _⟩

/-- The inclusion of the right summand of a disjoint union is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_inr (x : M') :
    IsLocalDiffeomorphAt I I n (Sum.inr : M' → M ⊕ M') x :=
  ⟨PartialDiffeomorph.sumInr x, mem_univ x, eqOn_refl _ _⟩

/-- The retraction of a disjoint union onto its left summand (sending the right summand to
`x`) is a local diffeomorphism at the points of the left summand. -/
theorem isLocalDiffeomorphAt_sumElim_id_const (x y : M) :
    IsLocalDiffeomorphAt I I n (Sum.elim id (fun _ ↦ x) : M ⊕ M' → M) (Sum.inl y) :=
  ⟨(PartialDiffeomorph.sumInl (I := I) (M' := M') (n := n) x).symm, mem_range_self y,
    eqOn_refl _ _⟩

/-- The retraction of a disjoint union onto its right summand (sending the left summand to
`x`) is a local diffeomorphism at the points of the right summand. -/
theorem isLocalDiffeomorphAt_sumElim_const_id (x y : M') :
    IsLocalDiffeomorphAt I I n (Sum.elim (fun _ ↦ x) id : M ⊕ M' → M') (Sum.inr y) :=
  ⟨(PartialDiffeomorph.sumInr (I := I) (M := M) (n := n) x).symm, mem_range_self y,
    eqOn_refl _ _⟩

/-- A map out of a disjoint union is a local diffeomorphism at a point of the left summand
exactly when its restriction to that summand is. -/
theorem isLocalDiffeomorphAt_comp_inl_iff {f : M ⊕ M' → N} {x : M} :
    IsLocalDiffeomorphAt I J n (f ∘ Sum.inl) x ↔ IsLocalDiffeomorphAt I J n f (Sum.inl x) := by
  constructor
  · intro h
    have h1 : IsLocalDiffeomorphAt I J n ((f ∘ Sum.inl) ∘ (Sum.elim id (fun _ ↦ x) : M ⊕ M' → M))
        (Sum.inl x) := (isLocalDiffeomorphAt_sumElim_id_const x x).comp J N h
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq h1 ?_
    filter_upwards [isOpen_range_inl.mem_nhds (mem_range_self x)] with p hp
    obtain ⟨y, rfl⟩ := hp
    rfl
  · intro h
    exact (isLocalDiffeomorphAt_inl x).comp J N h

/-- A map out of a disjoint union is a local diffeomorphism at a point of the right summand
exactly when its restriction to that summand is. -/
theorem isLocalDiffeomorphAt_comp_inr_iff {f : M ⊕ M' → N} {x : M'} :
    IsLocalDiffeomorphAt I J n (f ∘ Sum.inr) x ↔ IsLocalDiffeomorphAt I J n f (Sum.inr x) := by
  constructor
  · intro h
    have h1 : IsLocalDiffeomorphAt I J n ((f ∘ Sum.inr) ∘ (Sum.elim (fun _ ↦ x) id : M ⊕ M' → M'))
        (Sum.inr x) := (isLocalDiffeomorphAt_sumElim_const_id x x).comp J N h
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq h1 ?_
    filter_upwards [isOpen_range_inr.mem_nhds (mem_range_self x)] with p hp
    obtain ⟨y, rfl⟩ := hp
    rfl
  · intro h
    exact (isLocalDiffeomorphAt_inr x).comp J N h

/-- A map into the left summand of a disjoint union, followed by the inclusion, is a local
diffeomorphism at a point exactly when the map is. -/
theorem isLocalDiffeomorphAt_inl_comp_iff {f : N → M} {x : N} :
    IsLocalDiffeomorphAt J I n ((Sum.inl : M → M ⊕ M') ∘ f) x ↔ IsLocalDiffeomorphAt J I n f x := by
  constructor
  · intro h
    exact h.comp I M (isLocalDiffeomorphAt_sumElim_id_const (f x) (f x))
  · intro h
    exact h.comp I (M ⊕ M') (isLocalDiffeomorphAt_inl (f x))

/-- A map into the right summand of a disjoint union, followed by the inclusion, is a local
diffeomorphism at a point exactly when the map is. -/
theorem isLocalDiffeomorphAt_inr_comp_iff {f : N → M'} {x : N} :
    IsLocalDiffeomorphAt J I n ((Sum.inr : M' → M ⊕ M') ∘ f) x ↔ IsLocalDiffeomorphAt J I n f x := by
  constructor
  · intro h
    exact h.comp I M' (isLocalDiffeomorphAt_sumElim_const_id (f x) (f x))
  · intro h
    exact h.comp I (M ⊕ M') (isLocalDiffeomorphAt_inr (f x))

/-- A map out of a disjoint union is a local diffeomorphism exactly when its restrictions to the
two summands are. -/
theorem isLocalDiffeomorph_sum_iff {f : M ⊕ M' → N} :
    IsLocalDiffeomorph I J n f ↔
      IsLocalDiffeomorph I J n (f ∘ Sum.inl) ∧ IsLocalDiffeomorph I J n (f ∘ Sum.inr) := by
  constructor
  · intro h
    exact ⟨fun x ↦ isLocalDiffeomorphAt_comp_inl_iff.2 (h (Sum.inl x)),
      fun x ↦ isLocalDiffeomorphAt_comp_inr_iff.2 (h (Sum.inr x))⟩
  · rintro ⟨h1, h2⟩ (x | x)
    · exact isLocalDiffeomorphAt_comp_inl_iff.1 (h1 x)
    · exact isLocalDiffeomorphAt_comp_inr_iff.1 (h2 x)

/-- The disjoint union of two local diffeomorphisms is a local diffeomorphism. -/
theorem IsLocalDiffeomorph.sum_map {f : M → N} {g : M' → N'}
    (hf : IsLocalDiffeomorph I J n f) (hg : IsLocalDiffeomorph I J n g) :
    IsLocalDiffeomorph I J n (Sum.map f g) := by
  refine isLocalDiffeomorph_sum_iff.2 ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · exact isLocalDiffeomorphAt_inl_comp_iff.2 (hf x)
  · exact isLocalDiffeomorphAt_inr_comp_iff.2 (hg x)

/-- The disjoint union of two maps is a local diffeomorphism at a point of the left summand
exactly when the left map is a local diffeomorphism there. -/
theorem isLocalDiffeomorphAt_sumMap_inl_iff {f : M → N} {g : M' → N'} {x : M} :
    IsLocalDiffeomorphAt I J n (Sum.map f g) (Sum.inl x) ↔ IsLocalDiffeomorphAt I J n f x := by
  rw [← isLocalDiffeomorphAt_comp_inl_iff]
  exact isLocalDiffeomorphAt_inl_comp_iff

/-- The disjoint union of two maps is a local diffeomorphism at a point of the right summand
exactly when the right map is a local diffeomorphism there. -/
theorem isLocalDiffeomorphAt_sumMap_inr_iff {f : M → N} {g : M' → N'} {x : M'} :
    IsLocalDiffeomorphAt I J n (Sum.map f g) (Sum.inr x) ↔ IsLocalDiffeomorphAt I J n g x := by
  rw [← isLocalDiffeomorphAt_comp_inr_iff]
  exact isLocalDiffeomorphAt_inr_comp_iff
