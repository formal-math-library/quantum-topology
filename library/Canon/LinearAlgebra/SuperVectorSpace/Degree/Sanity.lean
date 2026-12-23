import Canon.LinearAlgebra.SuperVectorSpace.Degree

noncomputable section

universe u

open CategoryTheory DirectSum

namespace CategoryTheory.SuperVect

/-- The graded object `ℚ^{m|n}` (`ℚ^m` in degree `0`, `ℚ^n` in degree `1`). -/
def degreeSuperSpaceG (m n : ℕ) : GradedObject (ZMod 2) (ModuleCat.{0} ℚ) :=
  fun i => ModuleCat.of ℚ (Fin (if i = 0 then m else n) → ℚ)

/-- `ℚ^{m|n}` as a super vector space. -/
def degreeSuperSpace (m n : ℕ) : SuperVect ℚ := degreeSuperSpaceG m n

/-- The underlying vector space `ℚ^m ⊕ ℚ^n` of `ℚ^{m|n}`. -/
abbrev Total (m n : ℕ) : Type := ⨁ j : ZMod 2, (id (degreeSuperSpace m n) : ZMod 2 → ModuleCat ℚ) j

/-- The vector `(1, …, 1)` of `ℚ^1` placed in degree `i` of `ℚ^{1|1}`. -/
def basisVec (i : ZMod 2) : Total 1 1 :=
  DirectSum.lof ℚ (ZMod 2) (fun j => (id (degreeSuperSpace 1 1) : ZMod 2 → ModuleCat ℚ) j) i
    (fun _ => (1 : ℚ) : Fin (if i = 0 then 1 else 1) → ℚ)

/-- `1 ≠ 0` in `ZMod 2`. -/
theorem one_ne_zero_zmod_two : (1 : ZMod 2) ≠ 0 := by decide

/-- In `ZMod 2`, an element different from `0` is `1`. -/
theorem eq_one_of_ne_zero_zmod_two (i : ZMod 2) (h : i ≠ 0) : i = 1 := by
  revert i h
  decide

/-- A vector of the homogeneous part `Vᵢ` has zero component in every other degree. -/
theorem apply_eq_zero_of_mem_homogeneousPart {k : Type u} [Field k] {X : SuperVect k}
    {i j : ZMod 2} {x : ⨁ j : ZMod 2, (id X : ZMod 2 → ModuleCat.{u} k) j}
    (hx : x ∈ homogeneousPart X i) (hj : j ≠ i) : x j = 0 := by
  obtain ⟨v, rfl⟩ := LinearMap.mem_range.1 hx
  rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hj]

/-- The basis vector of the component `i` of `ℚ^{1|1}` is nonzero in degree `i`. -/
theorem basisVec_apply_self (i : ZMod 2) : basisVec i i ≠ 0 := by
  intro h
  have h2 : basisVec i i = (fun _ => (1 : ℚ) : Fin (if i = 0 then 1 else 1) → ℚ) :=
    DirectSum.lof_apply ℚ i _
  exact one_ne_zero (congrFun (h2.symm.trans h) 0)

/-- The basis vector of degree `i` of `ℚ^{1|1}` has zero component in every other degree. -/
theorem basisVec_apply_ne (i j : ZMod 2) (h : j ≠ i) : basisVec i j = 0 :=
  DirectSum.of_eq_of_ne _ _ _ h

/-- The basis vector of degree `i` of `ℚ^{1|1}` lies in the homogeneous part `Vᵢ`. -/
theorem basisVec_mem_homogeneousPart (i : ZMod 2) :
    basisVec i ∈ homogeneousPart (degreeSuperSpace 1 1) i :=
  LinearMap.mem_range.2 ⟨_, rfl⟩

/-- The odd basis vector of `ℚ^{1|1}` lies in the homogeneous part `Vᵢ` exactly for `i = 1`. -/
theorem basisVec_one_mem_homogeneousPart_iff (i : ZMod 2) :
    basisVec 1 ∈ homogeneousPart (degreeSuperSpace 1 1) i ↔ i = 1 := by
  constructor
  · intro h
    by_contra hi
    exact basisVec_apply_self 1 (apply_eq_zero_of_mem_homogeneousPart h (Ne.symm hi))
  · rintro rfl
    exact basisVec_mem_homogeneousPart 1

/-- The odd part of `ℚ^{1|1}` is not the image of the even summand (Mathlib's `LinearMap.range` of
`DirectSum.lof` at `0`). -/
theorem homogeneousPart_one_ne_range_lof_zero :
    homogeneousPart (degreeSuperSpace 1 1) 1 ≠ LinearMap.range
      (DirectSum.lof ℚ (ZMod 2) (fun j => (id (degreeSuperSpace 1 1) : ZMod 2 → ModuleCat ℚ) j) 0) := by
  intro h
  have h1 : basisVec 1 ∈ homogeneousPart (degreeSuperSpace 1 1) 0 := by
    have h2 := basisVec_mem_homogeneousPart 1
    rw [h] at h2
    exact h2
  exact one_ne_zero_zmod_two ((basisVec_one_mem_homogeneousPart_iff 0).1 h1).symm

/-- The zero vector of any super vector space is homogeneous. -/
theorem isHomogeneous_zero {k : Type u} [Field k] (X : SuperVect k) :
    IsHomogeneous X 0 :=
  Exists.intro 0 (Submodule.zero_mem _)

/-- The sum of the nonzero even and the nonzero odd basis vector of `ℚ^{1|1}` is not homogeneous
(it lies in `V₀ + V₁` but in neither `V₀` nor `V₁`). -/
theorem not_isHomogeneous_basisVec_add :
    ¬ IsHomogeneous (degreeSuperSpace 1 1) (basisVec 0 + basisVec 1) := by
  rintro ⟨i, hi⟩
  by_cases h0 : i = 0
  · subst h0
    apply basisVec_apply_self 1
    have h := apply_eq_zero_of_mem_homogeneousPart hi one_ne_zero_zmod_two
    rwa [DirectSum.add_apply, basisVec_apply_ne 0 1 one_ne_zero_zmod_two, zero_add] at h
  · have h1 := eq_one_of_ne_zero_zmod_two i h0
    subst h1
    apply basisVec_apply_self 0
    have h := apply_eq_zero_of_mem_homogeneousPart hi (Ne.symm one_ne_zero_zmod_two)
    rwa [DirectSum.add_apply, basisVec_apply_ne 1 0 (Ne.symm one_ne_zero_zmod_two), add_zero] at h

/-- On the mixed vector of `ℚ^{1|1}`, homogeneity is Mathlib's `SetLike.IsHomogeneousElem` for the
family of homogeneous parts (both fail there). -/
theorem isHomogeneous_basisVec_add_iff :
    IsHomogeneous (degreeSuperSpace 1 1) (basisVec 0 + basisVec 1) ↔
      SetLike.IsHomogeneousElem (homogeneousPart (degreeSuperSpace 1 1)) (basisVec 0 + basisVec 1) :=
  Iff.rfl

/-- The basis vectors of `ℚ^{1|1}` are homogeneous. -/
theorem isHomogeneous_basisVec (i : ZMod 2) : IsHomogeneous (degreeSuperSpace 1 1) (basisVec i) :=
  Exists.intro i (basisVec_mem_homogeneousPart i)

/-- A nonzero homogeneous vector lies in exactly one homogeneous part: the choice made by
`degree` is determined. -/
theorem degree_existsUnique {k : Type u} [Field k] {X : SuperVect k}
    (x : ⨁ j : ZMod 2, (id X : ZMod 2 → ModuleCat.{u} k) j) (hx : IsHomogeneous X x)
    (hx0 : x ≠ 0) : ∃! i, x ∈ homogeneousPart X i := by
  obtain ⟨i, hi⟩ : ∃ i, x ∈ homogeneousPart X i := hx
  refine ⟨i, hi, fun j hj => ?_⟩
  by_contra hne
  obtain ⟨v, rfl⟩ := LinearMap.mem_range.1 hi
  apply hx0
  have hv : v = 0 := by
    have h := apply_eq_zero_of_mem_homogeneousPart hj (Ne.symm hne)
    rwa [DirectSum.lof_eq_of, DirectSum.of_eq_same] at h
  rw [hv, map_zero]

/-- The degree of a nonzero vector of `Vᵢ` is `i`. -/
theorem degree_eq_of_mem {k : Type u} [Field k] {X : SuperVect k}
    {x : ⨁ j : ZMod 2, (id X : ZMod 2 → ModuleCat.{u} k) j} (hx : IsHomogeneous X x)
    (hx0 : x ≠ 0) {i : ZMod 2} (hi : x ∈ homogeneousPart X i) : degree x hx hx0 = i :=
  (degree_existsUnique x hx hx0).unique
    (Classical.choose_spec (p := fun i => x ∈ homogeneousPart X i) hx) hi

/-- The basis vector of degree `i` of `ℚ^{1|1}` is a nonzero homogeneous vector. -/
theorem basisVec_ne_zero (i : ZMod 2) : basisVec i ≠ 0 := fun h =>
  basisVec_apply_self i (by rw [h, DirectSum.zero_apply])

/-- The odd basis vector of `ℚ^{1|1}` has degree `1`. -/
theorem degree_basisVec_one :
    degree (basisVec 1) (isHomogeneous_basisVec 1) (basisVec_ne_zero 1) = 1 :=
  degree_eq_of_mem _ _ (basisVec_mem_homogeneousPart 1)

/-- The degree of the odd basis vector of `ℚ^{1|1}` is the part `Classical.choose` picks for it,
and that part is `1`. -/
theorem degree_basisVec_one_eq_choose :
    degree (basisVec 1) (isHomogeneous_basisVec 1) (basisVec_ne_zero 1) =
        Classical.choose (isHomogeneous_basisVec 1) ∧
      Classical.choose (isHomogeneous_basisVec 1) = 1 :=
  ⟨rfl, degree_basisVec_one⟩

/-- The even basis vector of `ℚ^{1|1}` has degree `0`. -/
theorem degree_basisVec_zero :
    degree (basisVec 0) (isHomogeneous_basisVec 0) (basisVec_ne_zero 0) = 0 :=
  degree_eq_of_mem _ _ (basisVec_mem_homogeneousPart 0)

/-- `ℚ^{3|0}`, a vector space `ℚ³` with odd part `0`, has superdimension
`(3 | 0)`. -/
theorem superdim_superSpace_three_zero : superdim (degreeSuperSpace 3 0) = (3, 0) := by
  show (Module.rank ℚ (Fin (if (0 : ZMod 2) = 0 then 3 else 0) → ℚ),
    Module.rank ℚ (Fin (if (1 : ZMod 2) = 0 then 3 else 0) → ℚ)) = (3, 0)
  rw [if_pos rfl, if_neg one_ne_zero_zmod_two, rank_fin_fun, rank_fin_fun, Nat.cast_ofNat,
    Nat.cast_zero]

/-- The superdimension of `ℚ^{2|3}` is the pair of Mathlib ranks of `ℚ²` and `ℚ³`, in that
order. -/
theorem superdim_superSpace_two_three :
    superdim (degreeSuperSpace 2 3) = (Module.rank ℚ (Fin 2 → ℚ), Module.rank ℚ (Fin 3 → ℚ)) := by
  show (Module.rank ℚ (Fin (if (0 : ZMod 2) = 0 then 2 else 3) → ℚ),
    Module.rank ℚ (Fin (if (1 : ZMod 2) = 0 then 2 else 3) → ℚ)) = _
  rw [if_pos rfl, if_neg one_ne_zero_zmod_two]

/-- On `ℚ^{1|1}` written out (`ℚ` in both degrees), the odd vector `1 ∈ V₁` does not lie in the
even part `V₀`; a homogeneous part indexing the wrong summand would contain it.
Catalogue: qt-def-homogeneous-element-degree-and-superdimension. -/
theorem lof_one_not_mem_homogeneousPart_zero_rat :
    DirectSum.lof ℚ (ZMod 2)
        (fun j => (id ((fun _ => ModuleCat.of ℚ ℚ) : SuperVect ℚ) : ZMod 2 → ModuleCat ℚ) j) 1
        (1 : ℚ) ∉ homogeneousPart ((fun _ => ModuleCat.of ℚ ℚ) : SuperVect ℚ) 0 := by
  rintro ⟨v, hv⟩
  have h := congrArg (fun x => x 1) hv
  simp only [DirectSum.lof_eq_of, DirectSum.of_eq_same] at h
  rw [DirectSum.of_eq_of_ne _ _ _ (by decide)] at h
  have h' : (0 : ℚ) = 1 := h
  norm_num at h'

/-- On `ℚ^{1|1}` written out, the sum of the even and the odd vector `1` is not homogeneous; a
literal reading of the source's definition of homogeneous elements would call it homogeneous.
Catalogue: qt-def-homogeneous-element-degree-and-superdimension. -/
theorem not_isHomogeneous_lof_add_lof_rat :
    ¬ IsHomogeneous ((fun _ => ModuleCat.of ℚ ℚ) : SuperVect ℚ)
      (DirectSum.lof ℚ (ZMod 2)
          (fun j => (id ((fun _ => ModuleCat.of ℚ ℚ) : SuperVect ℚ) : ZMod 2 → ModuleCat ℚ) j) 0
          (1 : ℚ) +
        DirectSum.lof ℚ (ZMod 2)
          (fun j => (id ((fun _ => ModuleCat.of ℚ ℚ) : SuperVect ℚ) : ZMod 2 → ModuleCat ℚ) j) 1
          (1 : ℚ)) := by
  rintro ⟨i, v, hv⟩
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases (by decide : ∀ j : ZMod 2, j = 0 ∨ j = 1) i with rfl | rfl
  · have h := congrArg (fun x => x 1) hv
    simp only at h
    rw [DirectSum.add_apply, DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.lof_eq_of,
      DirectSum.of_eq_of_ne _ _ _ h10, DirectSum.of_eq_of_ne _ _ _ h10,
      DirectSum.of_eq_same, zero_add] at h
    have h' : (0 : ℚ) = 1 := h
    norm_num at h'
  · have h := congrArg (fun x => x 0) hv
    simp only at h
    rw [DirectSum.add_apply, DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.lof_eq_of,
      DirectSum.of_eq_of_ne _ _ _ h01, DirectSum.of_eq_of_ne _ _ _ h01,
      DirectSum.of_eq_same, add_zero] at h
    have h' : (0 : ℚ) = 1 := h
    norm_num at h'

/-- On `ℚ^{1|1}` written out, the zero vector is homogeneous; a definition demanding `x ≠ 0`
would exclude it.
Catalogue: qt-def-homogeneous-element-degree-and-superdimension. -/
theorem isHomogeneous_zero_rat :
    IsHomogeneous ((fun _ => ModuleCat.of ℚ ℚ) : SuperVect ℚ) 0 :=
  ⟨0, Submodule.zero_mem _⟩

/-- On `ℚ^{1|1}` written out, the degree of the odd vector `1` is every `i` whose part `Vᵢ`
contains it; a degree shifted by one would disagree.
Catalogue: qt-def-homogeneous-element-degree-and-superdimension. -/
theorem degree_lof_one_eq_of_mem_rat :
    ∀ (hx : IsHomogeneous ((fun _ => ModuleCat.of ℚ ℚ) : SuperVect ℚ)
        (DirectSum.lof ℚ (ZMod 2)
          (fun j => (id ((fun _ => ModuleCat.of ℚ ℚ) : SuperVect ℚ) : ZMod 2 → ModuleCat ℚ) j) 1
          (1 : ℚ)))
      (hx0 : DirectSum.lof ℚ (ZMod 2)
          (fun j => (id ((fun _ => ModuleCat.of ℚ ℚ) : SuperVect ℚ) : ZMod 2 → ModuleCat ℚ) j) 1
          (1 : ℚ) ≠ 0) (i : ZMod 2)
      (_hi : DirectSum.lof ℚ (ZMod 2)
          (fun j => (id ((fun _ => ModuleCat.of ℚ ℚ) : SuperVect ℚ) : ZMod 2 → ModuleCat ℚ) j) 1
          (1 : ℚ) ∈ homogeneousPart ((fun _ => ModuleCat.of ℚ ℚ) : SuperVect ℚ) i),
      degree _ hx hx0 = i :=
  fun hx hx0 _ hi => degree_eq_of_mem hx hx0 hi

/-- `ℚ^{1|0}` written out (`ℚ¹` even, `ℚ⁰` odd) has superdimension `(1 | 0)`; the odd-first
order would give `(0 | 1)`, and recording the even dimension twice would give `(1 | 1)`.
Catalogue: qt-def-homogeneous-element-degree-and-superdimension. -/
theorem superdim_rat_one_zero :
    superdim ((fun i : ZMod 2 => ModuleCat.of ℚ (Fin (if i = 0 then 1 else 0) → ℚ)) :
      SuperVect ℚ) = (1, 0) := by
  show (Module.rank ℚ (Fin (if (0 : ZMod 2) = 0 then 1 else 0) → ℚ),
    Module.rank ℚ (Fin (if (1 : ZMod 2) = 0 then 1 else 0) → ℚ)) = (1, 0)
  rw [if_pos rfl, if_neg (by decide), rank_fin_fun, rank_fin_fun, Nat.cast_one, Nat.cast_zero]

end CategoryTheory.SuperVect
