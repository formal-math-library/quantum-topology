import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Isometry
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Topology
import Canon.Other.Proofs.Manifold.Hyperbolic.Basic

/-!
# Groups of matrices with discrete entries

Let `φ : R →+* ℂ` be a ring map with finitely many elements over each ball. Then only
finitely many matrices in `SL(2, R)` move a point of a compact set into it, every subgroup of the
image of `SL(2, R)` acts properly discontinuously on hyperbolic three-space, and each orbit has a
highest point.
-/

noncomputable section

open Set Topology
open scoped MatrixGroups

namespace Canon.UpperHalfSpace3

variable {R : Type*} [CommRing R] {φ : R →+* ℂ}

/-- A bound on the height factor bounds the bottom row. -/
theorem normSq_bottom_row_le {p : UpperHalfSpace3} {g : SL(2, ℂ)} {m B : ℝ}
    (hm : 0 < m) (hmp : m ≤ p.height) (hN : p.heightFactor g ≤ B) :
    Complex.normSq (g 1 0) ≤ B / m ^ 2 ∧
      Complex.normSq (g 1 1) ≤ 2 * B + 2 * (B / m ^ 2) * Complex.normSq p.base := by
  have hc : Complex.normSq (g 1 0) * m ^ 2 ≤ B := by
    refine le_trans ?_ hN
    have := Complex.normSq_nonneg (g 1 0 * p.base + g 1 1)
    have : m ^ 2 ≤ p.height ^ 2 := by gcongr
    rw [heightFactor]
    nlinarith [Complex.normSq_nonneg (g 1 0)]
  have hc' : Complex.normSq (g 1 0) ≤ B / m ^ 2 := by rwa [le_div_iff₀ (by positivity)]
  refine ⟨hc', ?_⟩
  have hs : Complex.normSq (g 1 0 * p.base + g 1 1) ≤ B := by
    refine le_trans ?_ hN
    rw [heightFactor]
    nlinarith [Complex.normSq_nonneg (g 1 0), sq_nonneg p.height]
  have hz : Complex.normSq (g 1 0 * p.base) ≤ B / m ^ 2 * Complex.normSq p.base := by
    rw [map_mul]
    exact mul_le_mul_of_nonneg_right hc' (Complex.normSq_nonneg _)
  generalize g 1 0 * p.base = u at hs hz
  generalize g 1 1 = v at hs
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im] at *
  nlinarith [mul_self_nonneg (2 * u.re + v.re), mul_self_nonneg (2 * u.im + v.im)]

variable (hfin : ∀ B : ℝ, {x : R | Complex.normSq (φ x) ≤ B}.Finite)

include hfin in
/-- Only finitely many bottom rows give a height factor below a bound. -/
theorem finite_bottom_row (p : UpperHalfSpace3) (B : ℝ) :
    ((fun g : SL(2, R) => (g 1 0, g 1 1)) '' {g | p.heightFactor
      (Matrix.SpecialLinearGroup.map φ g) ≤ B}).Finite := by
  refine ((hfin (B / p.height ^ 2)).prod
    (hfin (2 * B + 2 * (B / p.height ^ 2) * Complex.normSq p.base))).subset ?_
  rintro _ ⟨g, hg, rfl⟩
  exact normSq_bottom_row_le p.height_pos le_rfl hg

include hfin in
/-- The height factor attains its minimum on each set of matrices over `R`. -/
theorem exists_min_heightFactor (p : UpperHalfSpace3) {S : Set SL(2, R)} (hS : S.Nonempty) :
    ∃ g ∈ S, ∀ g' ∈ S, p.heightFactor (Matrix.SpecialLinearGroup.map φ g) ≤
      p.heightFactor (Matrix.SpecialLinearGroup.map φ g') := by
  obtain ⟨g₁, hg₁⟩ := hS
  set B := p.heightFactor (Matrix.SpecialLinearGroup.map φ g₁)
  set F : R × R → ℝ := fun x =>
    Complex.normSq (φ x.1 * p.base + φ x.2) + Complex.normSq (φ x.1) * p.height ^ 2
  set r : SL(2, R) → R × R := fun g => (g 1 0, g 1 1)
  have hF : ∀ g, F (r g) = p.heightFactor (Matrix.SpecialLinearGroup.map φ g) := fun g => rfl
  set A := {g | g ∈ S ∧ p.heightFactor (Matrix.SpecialLinearGroup.map φ g) ≤ B}
  have hA : (r '' A).Finite := (finite_bottom_row hfin p B).subset (image_mono fun g hg => hg.2)
  obtain ⟨_, ⟨g₀, hg₀, rfl⟩, hmin⟩ := Set.exists_min_image (r '' A) F hA
    ⟨r g₁, g₁, ⟨hg₁, le_rfl⟩, rfl⟩
  refine ⟨g₀, hg₀.1, fun g hg => ?_⟩
  by_cases h : p.heightFactor (Matrix.SpecialLinearGroup.map φ g) ≤ B
  · rw [← hF, ← hF]
    exact hmin _ ⟨g, ⟨hg, h⟩, rfl⟩
  · exact hg₀.2.trans (not_le.1 h).le

include hfin in
/-- Only finitely many matrices over `R` move a point of a compact set into it. -/
theorem finite_meet_of_finite_balls {K : Set UpperHalfSpace3} (hK : IsCompact K) :
    {g : SL(2, R) | ∃ p ∈ K, Matrix.SpecialLinearGroup.map φ g • p ∈ K}.Finite := by
  set L := K ∪ (fun p => inversionMatrix • p) '' K with hL
  have hLc : IsCompact L := hK.union (hK.image (continuous_const_smul _))
  rcases L.eq_empty_or_nonempty with hLe | hLn
  · refine Set.finite_empty.subset fun g ⟨p, hp, _⟩ => ?_
    have hmem : p ∈ L := Or.inl hp
    rw [hLe] at hmem
    exact hmem
  obtain ⟨a, ha, hmin⟩ := hLc.exists_isMinOn hLn continuous_height.continuousOn
  obtain ⟨b, hb, hmax⟩ := hLc.exists_isMaxOn hLn continuous_height.continuousOn
  set m := a.height
  have hm : 0 < m := a.height_pos
  set B := b.height / m with hB
  obtain ⟨z, hz⟩ := (hLc.image (f := fun p : UpperHalfSpace3 => Complex.normSq p.base) (by
    have h0 : Continuous fun p : UpperHalfSpace3 => p.toEuclidean 0 :=
      (EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_toEuclidean
    have h1 : Continuous fun p : UpperHalfSpace3 => p.toEuclidean 1 :=
      (EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_toEuclidean
    simp only [Complex.normSq_apply]
    exact (h0.mul h0).add (h1.mul h1))).bddAbove
  set C := max (B / m ^ 2) (2 * B + 2 * (B / m ^ 2) * z) with hC
  have hrow : ∀ (g : SL(2, R)) p, p ∈ L → Matrix.SpecialLinearGroup.map φ g • p ∈ L →
      Complex.normSq (φ (g 1 0)) ≤ C ∧ Complex.normSq (φ (g 1 1)) ≤ C := by
    intro g p hp hgp
    have hmp : m ≤ p.height := hmin hp
    have hN : p.heightFactor (Matrix.SpecialLinearGroup.map φ g) ≤ B := by
      have h1 : m ≤ p.height / p.heightFactor (Matrix.SpecialLinearGroup.map φ g) := hmin hgp
      have h2 : p.height ≤ b.height := hmax hp
      rw [le_div_iff₀ (p.heightFactor_pos _)] at h1
      rw [hB, le_div_iff₀ hm]
      linarith
    obtain ⟨h10, h11⟩ := normSq_bottom_row_le hm hmp hN
    refine ⟨h10.trans (le_max_left _ _), h11.trans (le_trans ?_ (le_max_right _ _))⟩
    have hBnn : 0 ≤ B / m ^ 2 := by
      have := b.height_pos
      positivity
    gcongr
    exact hz ⟨p, hp, rfl⟩
  refine (((hfin C).prod (hfin C)).prod ((hfin C).prod (hfin C))).of_injOn
    (f := fun g : SL(2, R) => ((g 0 0, g 0 1), (g 1 0, g 1 1))) ?_ ?_
  · intro g ⟨p, hp, hgp⟩
    set S : SL(2, R) := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩ with hS
    have hSS : Matrix.SpecialLinearGroup.map φ S = inversionMatrix := by
      ext i j
      change φ (S i j) = _
      fin_cases i <;> fin_cases j <;> simp [hS, inversionMatrix]
    have h1 := hrow g p (Or.inl hp) (Or.inl hgp)
    have h0 := hrow (S * g) p (Or.inl hp) (by
      rw [map_mul, mul_smul, hSS]
      exact Or.inr ⟨_, hgp, rfl⟩)
    have hrow0 : ∀ j, (S * g) 1 j = g 0 j := fun j => by
      rw [Matrix.SpecialLinearGroup.coe_mul]
      simp [hS, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hrow0, hrow0] at h0
    exact ⟨h0, h1⟩
  · intro g _ g' _ h
    simp only [Prod.mk.injEq] at h
    refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
    fin_cases i <;> fin_cases j
    exacts [h.1.1, h.1.2, h.2.1, h.2.2]

include hfin in
/-- A group of isometries given by matrices over `R` acts properly discontinuously. -/
theorem properlyDiscontinuous_of_finite_balls {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
    (hΓ : (Γ : Set (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)) ⊆
      range (toIsometryEquiv.comp (Matrix.SpecialLinearGroup.map φ))) :
    ProperlyDiscontinuousSMul Γ UpperHalfSpace3 := by
  refine ⟨fun {K L} hK hL => ?_⟩
  refine Set.Finite.of_finite_image (((finite_meet_of_finite_balls hfin (hK.union hL)).image
    (toIsometryEquiv.comp (Matrix.SpecialLinearGroup.map φ))).subset ?_)
    Subtype.val_injective.injOn
  rintro _ ⟨γ, ⟨_, ⟨p, hp, rfl⟩, hpL⟩, rfl⟩
  obtain ⟨g, hg⟩ := hΓ γ.2
  refine ⟨g, ⟨p, Or.inl hp, Or.inr ?_⟩, hg⟩
  have : γ • p = Matrix.SpecialLinearGroup.map φ g • p :=
    congrArg (fun e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3 => e p) hg.symm
  rwa [← this]

end Canon.UpperHalfSpace3
