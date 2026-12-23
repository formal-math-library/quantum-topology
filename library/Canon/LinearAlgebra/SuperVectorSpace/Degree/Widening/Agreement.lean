import Canon.LinearAlgebra.SuperVectorSpace.Degree

noncomputable section

universe u

namespace CategoryTheory.SuperVect

open DirectSum

variable {k : Type u} [Field k]

/-- The printed form of a super vector space structure on a vector space `V`: `V` is decomposed as
the direct sum `V = V₀ ⊕ V₁` of the two subspaces `A 0` and `A 1`, that is, they meet in `0` and
together span `V`. This follows the definition as stated in the source.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev knot invariants, §A.1.8, unnumbered. -/
def IsPrintedSplitting {V : Type*} [AddCommGroup V] [Module k V] (A : ZMod 2 → Submodule k V) :
    Prop :=
  A 0 ⊓ A 1 = ⊥ ∧ A 0 ⊔ A 1 = ⊤

/-- The printed form of the degree of an element `x`, for a vector space decomposed as
`V = V₀ ⊕ V₁`: `x` lies in the part `Vᵢ`, whose index `i ∈ Z2` is its degree. This follows the
definition as stated in the source.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev knot invariants, §A.1.8, unnumbered. -/
def HasPrintedDegree {V : Type*} [AddCommGroup V] [Module k V] (A : ZMod 2 → Submodule k V)
    (x : V) (i : ZMod 2) : Prop :=
  x ∈ A i

/-- For a family of two subspaces indexed by `ZMod 2`, the printed decomposition `V = V₀ ⊕ V₁` is
Mathlib's internal direct sum `DirectSum.IsInternal`. -/
theorem isPrintedSplitting_iff_isInternal {V : Type*} [AddCommGroup V] [Module k V]
    (A : ZMod 2 → Submodule k V) : IsPrintedSplitting A ↔ DirectSum.IsInternal A := by
  rw [DirectSum.isInternal_submodule_iff_isCompl A (i := 0) (j := 1) (by decide)
    (Set.eq_univ_of_forall fun j => by
      rcases (by decide : ∀ j : ZMod 2, j = 0 ∨ j = 1) j with rfl | rfl <;> simp).symm,
    isCompl_iff, disjoint_iff, codisjoint_iff]
  rfl

/-- The inclusion `DirectSum.lof` of the summand `X i` into the model `⨁ j, X j` is injective. -/
theorem lof_injective_superVect (X : SuperVect k) (i : ZMod 2) :
    Function.Injective
      (DirectSum.lof k (ZMod 2) (fun j => (id X : ZMod 2 → ModuleCat.{u} k) j) i) := by
  intro a b h
  have h' := congrArg (fun x => x i) h
  simpa only [DirectSum.lof_eq_of, DirectSum.of_eq_same] using h'

/-- Every vector of the model `⨁ j, X j` is the sum of its even and its odd component, placed back
in their summands. -/
theorem lof_zero_add_lof_one (X : SuperVect k)
    (x : ⨁ j : ZMod 2, (id X : ZMod 2 → ModuleCat.{u} k) j) :
    DirectSum.lof k (ZMod 2) (fun j => (id X : ZMod 2 → ModuleCat.{u} k) j) 0 (x 0) +
      DirectSum.lof k (ZMod 2) (fun j => (id X : ZMod 2 → ModuleCat.{u} k) j) 1 (x 1) = x := by
  ext j
  rcases (by decide : ∀ j : ZMod 2, j = 0 ∨ j = 1) j with rfl | rfl
  · rw [DirectSum.add_apply, DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.of_eq_same,
      DirectSum.of_eq_of_ne _ _ _ (by decide), add_zero]
  · rw [DirectSum.add_apply, DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.of_eq_same,
      DirectSum.of_eq_of_ne _ _ _ (by decide), zero_add]

/-- A vector of the part `Vᵢ` of the model has zero component in every other degree. -/
theorem apply_eq_zero_of_mem_homogeneousPart_of_ne {X : SuperVect k} {i j : ZMod 2}
    {x : ⨁ j : ZMod 2, (id X : ZMod 2 → ModuleCat.{u} k) j}
    (hx : x ∈ homogeneousPart X i) (hj : j ≠ i) : x j = 0 := by
  obtain ⟨v, rfl⟩ := LinearMap.mem_range.1 hx
  rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hj]

/-- The homogeneous parts of the model meet in `0`: `V₀ ⊓ V₁ = ⊥`. -/
theorem homogeneousPart_zero_inf_one (X : SuperVect k) :
    homogeneousPart X 0 ⊓ homogeneousPart X 1 = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨h0, h1⟩
  obtain ⟨v, rfl⟩ := LinearMap.mem_range.1 h0
  have hv := apply_eq_zero_of_mem_homogeneousPart_of_ne h1 (i := 1) (j := 0) (by decide)
  rw [DirectSum.lof_eq_of, DirectSum.of_eq_same] at hv
  rw [hv, map_zero]
  exact Submodule.zero_mem _

/-- The homogeneous parts of the model span it: `V₀ ⊔ V₁ = ⊤`. -/
theorem homogeneousPart_zero_sup_one (X : SuperVect k) :
    homogeneousPart X 0 ⊔ homogeneousPart X 1 = ⊤ := by
  rw [eq_top_iff]
  intro x _
  exact Submodule.mem_sup.2
    ⟨_, LinearMap.mem_range.2 ⟨x 0, rfl⟩, _, LinearMap.mem_range.2 ⟨x 1, rfl⟩,
      lof_zero_add_lof_one X x⟩

/-- The homogeneous parts of the model form a decomposition `V = V₀ ⊕ V₁` in the printed sense. -/
theorem isPrintedSplitting_homogeneousPart (X : SuperVect k) :
    IsPrintedSplitting (homogeneousPart X) :=
  ⟨homogeneousPart_zero_inf_one X, homogeneousPart_zero_sup_one X⟩

/-- The homogeneous parts of the model form an internal direct sum decomposition of `⨁ j, X j`. -/
theorem isInternal_homogeneousPart (X : SuperVect k) :
    DirectSum.IsInternal (homogeneousPart X) :=
  (isPrintedSplitting_iff_isInternal _).1 (isPrintedSplitting_homogeneousPart X)

/-- The linear isomorphism `X i ≃ Vᵢ` of the summand `X i` with the homogeneous part of degree `i`
of the model, given by the inclusion of the summand. -/
def homogeneousPartEquiv (X : SuperVect k) (i : ZMod 2) :
    (id X : ZMod 2 → ModuleCat.{u} k) i ≃ₗ[k] homogeneousPart X i :=
  LinearEquiv.ofInjective _ (lof_injective_superVect X i)

/-- The isomorphism `X i ≃ Vᵢ` sends a vector of `X i` to its image under the inclusion of the
`i`-th summand. -/
theorem homogeneousPartEquiv_apply (X : SuperVect k) (i : ZMod 2)
    (v : (id X : ZMod 2 → ModuleCat.{u} k) i) :
    (homogeneousPartEquiv X i v : ⨁ j : ZMod 2, (id X : ZMod 2 → ModuleCat.{u} k) j) =
      DirectSum.lof k (ZMod 2) (fun j => (id X : ZMod 2 → ModuleCat.{u} k) j) i v :=
  rfl

/-- The super vector space `(V₀, V₁)` of a vector space with a decomposition given by the family
`A` of two subspaces. -/
def ofSplitting {V : Type u} [AddCommGroup V] [Module k V] (A : ZMod 2 → Submodule k V) :
    SuperVect k :=
  fun i => ModuleCat.of k (A i)

/-- For a decomposition `V = V₀ ⊕ V₁` (an internal direct sum), `DirectSum.coeLinearMap` as a
linear isomorphism from the model of `(V₀, V₁)` to `V`. -/
def splittingEquiv {V : Type u} [AddCommGroup V] [Module k V] (A : ZMod 2 → Submodule k V)
    (hA : DirectSum.IsInternal A) :
    (⨁ j : ZMod 2, (id (ofSplitting A) : ZMod 2 → ModuleCat.{u} k) j) ≃ₗ[k] V :=
  LinearEquiv.ofBijective (DirectSum.coeLinearMap A) hA

/-- For a decomposition `V = V₀ ⊕ V₁`, the isomorphism `DirectSum.coeLinearMap` carries the
homogeneous part of degree `i` of the model of `(V₀, V₁)` (the range of `DirectSum.lof` at `i`)
onto `Vᵢ`. -/
theorem map_homogeneousPart_splittingEquiv {V : Type u} [AddCommGroup V] [Module k V]
    (A : ZMod 2 → Submodule k V) (hA : DirectSum.IsInternal A) (i : ZMod 2) :
    (homogeneousPart (ofSplitting A) i).map (splittingEquiv A hA).toLinearMap = A i := by
  ext v
  constructor
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    exact (DirectSum.coeLinearMap_lof A i w).symm ▸ (w : A i).2
  · intro hv
    exact ⟨_, ⟨(⟨v, hv⟩ : A i), rfl⟩, DirectSum.coeLinearMap_lof A i ⟨v, hv⟩⟩

/-- The degree of a nonzero vector of the part `Vᵢ` is `i`. -/
theorem degree_eq_of_mem_homogeneousPart {X : SuperVect k}
    {x : ⨁ j : ZMod 2, (id X : ZMod 2 → ModuleCat.{u} k) j} (hx : IsHomogeneous X x)
    (hx0 : x ≠ 0) {i : ZMod 2} (hi : x ∈ homogeneousPart X i) : degree x hx hx0 = i := by
  have hc : x ∈ homogeneousPart X (degree x hx hx0) :=
    Classical.choose_spec (p := fun i => x ∈ homogeneousPart X i) hx
  by_contra hne
  apply hx0
  obtain ⟨v, rfl⟩ := LinearMap.mem_range.1 hi
  have hv := apply_eq_zero_of_mem_homogeneousPart_of_ne hc (Ne.symm hne)
  rw [DirectSum.lof_eq_of, DirectSum.of_eq_same] at hv
  rw [hv, map_zero]

/-- A nonzero homogeneous vector lies in the part `Vᵢ` exactly when its degree is `i`. -/
theorem mem_homogeneousPart_iff_degree_eq {X : SuperVect k}
    {x : ⨁ j : ZMod 2, (id X : ZMod 2 → ModuleCat.{u} k) j} (hx : IsHomogeneous X x)
    (hx0 : x ≠ 0) (i : ZMod 2) : x ∈ homogeneousPart X i ↔ degree x hx hx0 = i := by
  constructor
  · exact degree_eq_of_mem_homogeneousPart hx hx0
  · rintro rfl
    exact Classical.choose_spec (p := fun i => x ∈ homogeneousPart X i) hx

/-- The degree of a nonzero homogeneous vector is `i` exactly when the vector has degree `i` in the
printed sense for the decomposition `V = V₀ ⊕ V₁` of the model. -/
theorem degree_eq_iff_hasPrintedDegree {X : SuperVect k}
    {x : ⨁ j : ZMod 2, (id X : ZMod 2 → ModuleCat.{u} k) j} (hx : IsHomogeneous X x)
    (hx0 : x ≠ 0) (i : ZMod 2) :
    degree x hx hx0 = i ↔ HasPrintedDegree (homogeneousPart X) x i :=
  (mem_homogeneousPart_iff_degree_eq hx hx0 i).symm

end CategoryTheory.SuperVect
