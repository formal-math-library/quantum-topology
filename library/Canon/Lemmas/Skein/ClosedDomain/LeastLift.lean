/-
Lemmas for the skein algebra of a closed surface without zero divisors: lifts of least weight of
the multicurves to normal curves for a pants pattern.
-/
import Canon.Lemmas.Skein.ClosedDomain.LeastWeight
import Canon.Lemmas.Surface.NormalCurve.FilledExists
import Canon.Lemmas.Surface.NormalRealisation.CornerNumbers
import Canon.Lemmas.Surface.PantsPattern.SlideDescent

/-!
# Normal lifts of least weight for a pants pattern

Let a closed oriented surface `S` be triangulated by a pants pattern `Q`, and let `lam` be the
ideal triangulation of the complement `U` of the vertices.  Every smooth multicurve of `S` is
isotopic to the image of a subset of `U` in normal position with the least total number of
points on the pants curves.  The corner numbers of the lifts of least weight of one multicurve
with given numbers of points on the pants curves form a set which is closed under the slides
across the vertices that keep these numbers; every five corners at a port contain an empty one
for the lifts of least weight, so slides empty the first corners of the pairs of pants of one
colour.

## Main statements

* `Surface.IsSmoothClosedTriangulation.exists_isNormalCurve_smoothIsotopic_forall_le`: a normal
  lift of least weight of a smooth multicurve, for any weight of the edge numbers.
* `Surface.IdealTriangulation.IsNormalCurve.exists_slideClosed_of_forall_le`: the corner
  numbers of the lifts of least weight form a set to which the descent by slides applies.
* `Surface.IsSmoothClosedTriangulation.exists_isNormalCurve_forall_hole_eq_zero`: a normal lift
  of least weight in which the first corners of the pairs of pants of the colour `false` are
  empty.
-/

open scoped Manifold ContDiff
open TopologicalSpace Set Sum

namespace Surface

open IdealRealization Skein

section General

variable {F E : Type*} {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [BoundarylessManifold (𝓡∂ 2) S] {U : Opens S}
  {lam : IdealTriangulation U F E} {V : Set S}

/-- **A normal lift of least weight.**  Let `T` be a triangulation of the oriented surface `S`
without boundary by closed triangles and `lam` its restriction to the complement `U` of the
vertices, a smooth ideal triangulation, and let `w` be a weight of the edge numbers.  Every
smooth multicurve `C` of `S` is isotopic to the image of a subset of `U` in normal position,
again a smooth multicurve of `S`, whose edge numbers have the least weight among the subsets in
normal position which are isotopic to it in `S`. -/
theorem IsSmoothClosedTriangulation.exists_isNormalCurve_smoothIsotopic_forall_le
    {o : Manifold.Orientation (𝓡∂ 2) S} {T : PuncturedIdealTriangulation S V F E}
    (hT : IsSmoothClosedTriangulation o T lam) (w : (E → ℤ) → ℕ) {C : Set S}
    (hC : IsSmoothMulticurve C) :
    ∃ (C₁ : Set U) (k₁ : E → ℤ), lam.IsNormalCurve C₁ k₁ ∧
      IsSmoothMulticurve (Subtype.val '' C₁ : Set S) ∧
      SmoothIsotopic C (Subtype.val '' C₁ : Set S) ∧
      ∀ (C' : Set U) (k' : E → ℤ), lam.IsNormalCurve C' k' →
        SmoothIsotopic (Subtype.val '' C₁ : Set S) (Subtype.val '' C') → w k₁ ≤ w k' := by
  classical
  have hex : ∃ n : ℕ, ∃ (C' : Set U) (k' : E → ℤ), lam.IsNormalCurve C' k' ∧
      SmoothIsotopic C (Subtype.val '' C' : Set S) ∧ w k' = n := by
    obtain ⟨C₁, k₁, hC₁, -, hiso⟩ := hT.exists_isNormalCurve_smoothIsotopic hC
    exact ⟨_, C₁, k₁, hC₁, hiso, rfl⟩
  obtain ⟨C₁, k₁, hC₁, hiso, hw⟩ := Nat.find_spec hex
  refine ⟨C₁, k₁, hC₁, hiso.isSmoothMulticurve hC, hiso, fun C' k' hC' hiso' => ?_⟩
  rw [hw]
  exact Nat.find_min' hex ⟨C', k', hC', hiso.trans hiso', rfl⟩

end General

section Pants

variable {P Γ : Type*} [Fintype Γ] {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  [BoundarylessManifold (𝓡∂ 2) S] [T2Space S] {U : Opens S}
  {lam : IdealTriangulation U (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)} {Q : PantsPattern P Γ}
  {V : Set S}

/-- **The lifts of least weight are closed under the slides which keep the loops.**  Let `T`
be a triangulation of the oriented surface `S` without boundary by a pants pattern `Q` and
`lam` its restriction to the complement `U` of the vertices, a smooth ideal triangulation.  Let
`C₀` be a subset of `U` in normal position with the corner numbers `x₀` which is a smooth
multicurve of `S` and has the least total number of points on the pants curves among the
subsets in normal position which are isotopic to it in `S`.  Then the corner numbers of the
subsets in normal position which are isotopic to `C₀` in `S` with as many points on every pants
curve as `C₀` form a set which contains `x₀`, whose members give the same number of points on
the two sides of every edge and leave a corner empty among the five corners at every port, and
which is closed under the slides that keep the number of points on every loop. -/
theorem IdealTriangulation.IsNormalCurve.exists_slideClosed_of_forall_le
    {o : Manifold.Orientation (𝓡∂ 2) S}
    {T : PuncturedIdealTriangulation S V (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)}
    (hST : IsSmoothClosedTriangulation o T lam) (hQ : T.side = Q.side)
    {C₀ : Set U} {k₀ : Γ ⊕ P × Fin 3 × Bool → ℤ} {x₀ : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ}
    (hC₀ : lam.IsNormalCurve C₀ k₀) (hx₀ : ∀ f l, k₀ (lam.side f l) = x₀ f l + x₀ f (l + 1))
    (hmc₀ : IsSmoothMulticurve (Subtype.val '' C₀ : Set S))
    (hmin₀ : ∀ (C' : Set U) (k' : Γ ⊕ P × Fin 3 × Bool → ℤ), lam.IsNormalCurve C' k' →
      SmoothIsotopic (Subtype.val '' C₀ : Set S) (Subtype.val '' C') →
      ∑ c, k₀ (inl c) ≤ ∑ c, k' (inl c)) :
    ∃ X : Set (P × (Bool ⊕ Fin 3) → Fin 3 → ℕ), x₀ ∈ X ∧
      (∀ y ∈ X, ∀ f l, y f l + y f (l + 1) =
        y (partner Q.side f l).1 (partner Q.side f l).2 +
          y (partner Q.side f l).1 ((partner Q.side f l).2 + 1)) ∧
      (∀ y ∈ X, ∀ q l, ∃ i : Fin 5, y (Q.portCorner q l i).1 (Q.portCorner q l i).2 = 0) ∧
      (∀ y ∈ X, ∀ y',
        IsSlideStep Q.side (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side) y y' →
        (∀ q l, y' (q, inr l) 1 + y' (q, inr l) 2 = y (q, inr l) 1 + y (q, inr l) 2) →
        y' ∈ X) ∧
      ∀ y ∈ X, ∃ (C : Set U) (k : Γ ⊕ P × Fin 3 × Bool → ℤ), lam.IsNormalCurve C k ∧
        (∀ f l, k (lam.side f l) = y f l + y f (l + 1)) ∧
        SmoothIsotopic (Subtype.val '' C₀ : Set S) (Subtype.val '' C) ∧
        ∀ c, k (inl c) = k₀ (inl c) := by
  have hside : lam.side = Q.side := hST.side_eq.trans hQ
  have hb : ∀ f l, ¬ IsBoundarySide lam.side f l := fun f l => by
    rw [hside]
    exact Q.not_isBoundarySide_side f l
  have hσ : cornerPerm lam.sideLeTwo hb =
      cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side :=
    cornerPerm_congr hside _ _ _ _
  refine ⟨{y | ∃ (C : Set U) (k : Γ ⊕ P × Fin 3 × Bool → ℤ), lam.IsNormalCurve C k ∧
      (∀ f l, k (lam.side f l) = y f l + y f (l + 1)) ∧
      SmoothIsotopic (Subtype.val '' C₀ : Set S) (Subtype.val '' C) ∧
      ∀ c, k (inl c) = k₀ (inl c)},
    ⟨C₀, k₀, hC₀, hx₀, SmoothIsotopic.refl _, fun _ => rfl⟩, ?_, ?_, ?_, fun y hy => hy⟩
  · rintro y ⟨C, k, hC, hx, -, -⟩ f l
    have h1 := hx f l
    have h2 := hx (partner lam.side f l).1 (partner lam.side f l).2
    rw [(partner_spec (hb f l)).2] at h2
    rw [← hside]
    exact_mod_cast h1.symm.trans h2
  · rintro y ⟨C, k, hC, hx, hiso, hk⟩ q l
    refine hC.exists_portCorner_eq_zero_of_forall_le hST hQ hx (hiso.isSmoothMulticurve hmc₀)
      (fun C' k' hC' hiso' => ?_) q l
    rw [Finset.sum_congr rfl fun c _ => hk c]
    exact hmin₀ C' k' hC' (hiso.trans hiso')
  · rintro y ⟨C, k, hC, hx, hiso, hk⟩ y' hstep hloop
    rw [← hσ, ← hside] at hstep
    obtain ⟨C', k', hC', hx', -, hiso'⟩ :=
      hC.exists_smoothIsotopic_of_isSlideStep hST hb hx (hiso.isSmoothMulticurve hmc₀) hstep
    refine ⟨C', k', hC', hx', hiso.trans hiso', fun c => ?_⟩
    obtain ⟨q, i, -, hqi⟩ := Q.exists_curve_eq c false
    have hsq : lam.side (q, inr i) 1 = inl c := by
      rw [hside]
      simp [PantsPattern.side, hqi]
    have h1 := hx' (q, inr i) 1
    have h2 := hx (q, inr i) 1
    have h3 := hloop q i
    rw [hsq] at h1 h2
    rw [← hk c, h1, h2]
    exact_mod_cast h3

/-- **A lift of least weight whose first corners of one colour are empty.**  Let `T` be a
triangulation of the oriented surface `S` without boundary by a pants pattern `Q` and `lam` its
restriction to the complement `U` of the vertices, a smooth ideal triangulation.  Every smooth
multicurve `C` of `S` is isotopic to the image of a subset `C₁` of `U` in normal position, a
smooth multicurve of `S`, which has the least total number of points on the pants curves among
the subsets in normal position isotopic to it in `S`, and in which no arc cuts off the corner
of a hole triangle at the start of the loop in the pairs of pants of the colour `false`. -/
theorem IsSmoothClosedTriangulation.exists_isNormalCurve_forall_hole_eq_zero
    [Fintype P] {o : Manifold.Orientation (𝓡∂ 2) S}
    {T : PuncturedIdealTriangulation S V (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)}
    (hST : IsSmoothClosedTriangulation o T lam) (hQ : T.side = Q.side)
    {C : Set S} (hC : IsSmoothMulticurve C) :
    ∃ (C₁ : Set U) (k₁ : Γ ⊕ P × Fin 3 × Bool → ℤ) (x₁ : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ),
      lam.IsNormalCurve C₁ k₁ ∧ (∀ f l, k₁ (lam.side f l) = x₁ f l + x₁ f (l + 1)) ∧
      (∀ p j, Q.colour p = false → x₁ (p, inr j) 1 = 0) ∧
      IsSmoothMulticurve (Subtype.val '' C₁ : Set S) ∧
      SmoothIsotopic C (Subtype.val '' C₁ : Set S) ∧
      ∀ (C' : Set U) (k' : Γ ⊕ P × Fin 3 × Bool → ℤ), lam.IsNormalCurve C' k' →
        SmoothIsotopic (Subtype.val '' C₁ : Set S) (Subtype.val '' C') →
        ∑ c, k₁ (inl c) ≤ ∑ c, k' (inl c) := by
  -- the numbers of points are not negative
  have hnn : ∀ (C' : Set U) (k' : Γ ⊕ P × Fin 3 × Bool → ℤ), lam.IsNormalCurve C' k' →
      0 ≤ ∑ c, k' (inl c) := fun C' k' hC' => by
    obtain ⟨n, γ, -, -, hk⟩ := hC'
    exact Finset.sum_nonneg fun c _ => by rw [hk]; exact Int.natCast_nonneg _
  -- a lift of least weight
  obtain ⟨C₂, k₂, hC₂, hmc₂, hiso₂, hmin⟩ :=
    hST.exists_isNormalCurve_smoothIsotopic_forall_le (fun k => (∑ c, k (inl c)).toNat) hC
  have hmin₂ : ∀ (C' : Set U) (k' : Γ ⊕ P × Fin 3 × Bool → ℤ), lam.IsNormalCurve C' k' →
      SmoothIsotopic (Subtype.val '' C₂ : Set S) (Subtype.val '' C') →
      ∑ c, k₂ (inl c) ≤ ∑ c, k' (inl c) := fun C' k' hC' hiso' => by
    have h1 := hmin C' k' hC' hiso'
    have h2 := hnn C₂ k₂ hC₂
    have h3 := hnn C' k' hC'
    omega
  obtain ⟨x₂, hx₂⟩ := hC₂.exists_cornerNumbers hST.isSmooth
  -- slides empty the first corners
  obtain ⟨X, hx₂X, hcons, hzero, hstep, hreal⟩ :=
    hC₂.exists_slideClosed_of_forall_le hST hQ hx₂ hmc₂ hmin₂
  obtain ⟨x₁, hx₁X, -, hfalse⟩ :=
    PantsPattern.exists_reflTransGen_forall_hole_eq_zero false X hcons hzero hstep hx₂X
  obtain ⟨C₁, k₁, hC₁, hx₁, hiso₁, hk₁⟩ := hreal x₁ hx₁X
  have hiso : SmoothIsotopic C (Subtype.val '' C₁ : Set S) := hiso₂.trans hiso₁
  refine ⟨C₁, k₁, x₁, hC₁, hx₁, hfalse, hiso.isSmoothMulticurve hC, hiso,
    fun C' k' hC' hiso' => ?_⟩
  rw [Finset.sum_congr rfl fun c _ => hk₁ c]
  exact hmin₂ C' k' hC' (hiso₁.trans hiso')

end Pants

end Surface
