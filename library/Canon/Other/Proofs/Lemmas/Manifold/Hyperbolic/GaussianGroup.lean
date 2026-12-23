import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Isometry
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Topology
import Canon.Other.Proofs.Manifold.Hyperbolic.Basic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# A congruence subgroup of `SL(2, ℤ[i])`

The kernel of `SL(2, ℤ[i]) → SL(2, 𝔽₅)`, reduction at the prime `2 - i`, acts freely and properly
discontinuously on hyperbolic three-space.
-/

noncomputable section

open Set Topology
open scoped MatrixGroups Matrix ComplexConjugate

namespace Canon.UpperHalfSpace3.Gaussian

/-- The inclusion `SL(2, ℤ[i]) → SL(2, ℂ)`. -/
def toSL : SL(2, GaussianInt) →* SL(2, ℂ) := Matrix.SpecialLinearGroup.map GaussianInt.toComplex

theorem toSL_apply (g : SL(2, GaussianInt)) (i j : Fin 2) :
    toSL g i j = (g i j : GaussianInt).toComplex := rfl

/-- Reduction modulo `25` with `i ↦ 7`. -/
def residue : GaussianInt →+* ZMod 25 := Zsqrtd.lift ⟨7, by decide⟩

/-- Reduction at the prime `2 - i`. -/
def residue₅ : GaussianInt →+* ZMod 5 :=
  (ZMod.castHom (by norm_num : 5 ∣ 25) (ZMod 5)).comp residue

/-- The congruence subgroup: matrices congruent to `1` at `2 - i`. -/
def congruenceKernel : Subgroup SL(2, GaussianInt) :=
  (Matrix.SpecialLinearGroup.map (n := Fin 2) residue₅).ker

/-- The group of isometries given by the congruence subgroup. -/
def congruenceGroup : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) :=
  congruenceKernel.map (toIsometryEquiv.comp toSL)

theorem residue_trace {g : SL(2, GaussianInt)} (hg : g ∈ congruenceKernel) :
    residue (g 0 0 + g 1 1) = 2 := by
  have h : ∀ i j, residue₅ (g i j) = (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) i j := fun i j =>
    congrArg (fun M : SL(2, ZMod 5) => M i j) (MonoidHom.mem_ker.1 hg)
  have key : ∀ x y : ZMod 25, ZMod.castHom (by norm_num : 5 ∣ 25) (ZMod 5) x = 0 →
      ZMod.castHom (by norm_num : 5 ∣ 25) (ZMod 5) y = 0 → x * y = 0 := by decide +kernel
  have hdet := congrArg residue g.det_coe
  rw [Matrix.det_fin_two, map_sub, map_mul, map_mul, map_one] at hdet
  have h₁ := key (residue (g 0 0) - 1) (residue (g 1 1) - 1)
    (by rw [map_sub, map_one, sub_eq_zero]; exact h 0 0)
    (by rw [map_sub, map_one, sub_eq_zero]; exact h 1 1)
  have h₂ := key (residue (g 0 1)) (residue (g 1 0)) (h 0 1) (h 1 0)
  rw [map_add]
  linear_combination hdet - h₁ + h₂

/-- A special linear matrix of trace two with a fixed point is the identity. -/
theorem eq_one_of_smul_eq_of_trace {g : SL(2, ℂ)} {p : UpperHalfSpace3} (hp : g • p = p)
    (htr : g 0 0 + g 1 1 = 2) : g = 1 := by
  obtain ⟨k, hk⟩ := exists_smul_eq_default p
  set g' := k * g * k⁻¹ with hg'
  have hfix : g' • (default : UpperHalfSpace3) = default := by
    rw [hg', mul_smul, mul_smul, ← hk, inv_smul_smul, hp]
  rw [smul_default_iff] at hfix
  set G : Matrix (Fin 2) (Fin 2) ℂ := (g' : Matrix (Fin 2) (Fin 2) ℂ)
  have hadj : Gᴴ = G.adjugate := by
    calc Gᴴ = (G.adjugate * G) * Gᴴ := by rw [Matrix.adjugate_mul, g'.det_coe, one_smul, one_mul]
      _ = G.adjugate := by rw [mul_assoc, hfix, mul_one]
  have h00 : conj (G 0 0) = G 1 1 := by
    simpa [Matrix.adjugate_fin_two] using congrFun₂ hadj 0 0
  have h10 : conj (G 0 1) = -G 1 0 := by
    simpa [Matrix.adjugate_fin_two] using congrFun₂ hadj 1 0
  have htr' : G 0 0 + G 1 1 = 2 := by
    have h : G.trace = (g : Matrix (Fin 2) (Fin 2) ℂ).trace := by
      simp only [G, hg', Matrix.SpecialLinearGroup.coe_mul]
      rw [Matrix.trace_mul_cycle, ← Matrix.SpecialLinearGroup.coe_mul,
        ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, one_mul]
    rw [Matrix.trace_fin_two, Matrix.trace_fin_two, htr] at h
    exact h
  have hdet := g'.det_coe
  rw [Matrix.det_fin_two] at hdet
  change G 0 0 * G 1 1 - G 0 1 * G 1 0 = 1 at hdet
  have hre : (G 0 0).re = 1 := by
    have h := congrArg Complex.re htr'
    rw [← h00] at h
    simp at h
    linarith
  have hns : Complex.normSq (G 0 0) + Complex.normSq (G 0 1) = 1 := by
    have h : G 0 0 * conj (G 0 0) + G 0 1 * conj (G 0 1) = 1 := by
      rw [h00, h10]; linear_combination hdet
    rw [Complex.mul_conj, Complex.mul_conj] at h
    exact_mod_cast h
  rw [Complex.normSq_apply, Complex.normSq_apply, hre] at hns
  have hone : G = 1 := by
    have i0 : (G 0 0).im = 0 := by
      nlinarith [mul_self_nonneg (G 0 1).re, mul_self_nonneg (G 0 1).im]
    have i1 : (G 0 1).re = 0 := by nlinarith [mul_self_nonneg (G 0 1).im]
    have i2 : (G 0 1).im = 0 := by nlinarith
    have e00 : G 0 0 = 1 := Complex.ext (by simpa using hre) (by simpa using i0)
    have e01 : G 0 1 = 0 := Complex.ext (by simpa using i1) (by simpa using i2)
    have e11 : G 1 1 = 1 := by linear_combination htr' - e00
    have e10 : G 1 0 = 0 := by simpa [e01] using h10.symm
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e00, e01, e10, e11]
  have : g' = 1 := Subtype.ext hone
  rwa [hg', conj_eq_one_iff] at this

theorem eq_one_of_fixed {g : SL(2, GaussianInt)} (hg : g ∈ congruenceKernel)
    {p : UpperHalfSpace3} (hp : toSL g • p = p) : toSL g = 1 := by
  refine eq_one_of_smul_eq_of_trace hp ?_
  obtain ⟨k, hk⟩ := exists_smul_eq_default p
  set g' := k * toSL g * k⁻¹ with hg'
  have hfix : g' • (default : UpperHalfSpace3) = default := by
    rw [hg', mul_smul, mul_smul, ← hk, inv_smul_smul, hp]
  rw [smul_default_iff] at hfix
  have htr : (g' : Matrix (Fin 2) (Fin 2) ℂ).trace = (g 0 0 + g 1 1 : GaussianInt).toComplex := by
    simp only [hg', Matrix.SpecialLinearGroup.coe_mul]
    rw [Matrix.trace_mul_cycle, ← Matrix.SpecialLinearGroup.coe_mul,
      ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, one_mul, map_add]
    exact Matrix.trace_fin_two _
  set G : Matrix (Fin 2) (Fin 2) ℂ := (g' : Matrix (Fin 2) (Fin 2) ℂ)
  have hadj : Gᴴ = G.adjugate := by
    calc Gᴴ = (G.adjugate * G) * Gᴴ := by rw [Matrix.adjugate_mul, g'.det_coe, one_smul, one_mul]
      _ = G.adjugate := by rw [mul_assoc, hfix, mul_one]
  have h00 : conj (G 0 0) = G 1 1 := by
    simpa [Matrix.adjugate_fin_two] using congrFun₂ hadj 0 0
  rw [Matrix.trace_fin_two, ← h00, Complex.add_conj] at htr
  have hle : (G 0 0).re ^ 2 ≤ 1 := by
    have h := congrFun₂ hfix 0 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_conj] at h
    have h' : Complex.normSq (G 0 0) + Complex.normSq (G 0 1) = 1 := by exact_mod_cast h
    nlinarith [Complex.normSq_nonneg (G 0 1), Complex.normSq_apply (G 0 0),
      mul_self_nonneg (G 0 0).im]
  have him : (g 0 0 + g 1 1 : GaussianInt).im = 0 := by
    have h := congrArg Complex.im htr
    simp [← GaussianInt.intCast_im] at h
    exact_mod_cast h.symm
  have hre : ((g 0 0 + g 1 1 : GaussianInt).re : ℝ) = 2 * (G 0 0).re := by
    rw [GaussianInt.intCast_re, ← htr, Complex.ofReal_re]
  set n := (g 0 0 + g 1 1 : GaussianInt).re with hn
  have hlow : (-2 : ℤ) ≤ n := by exact_mod_cast (show (-2 : ℝ) ≤ n by rw [hre]; nlinarith)
  have hhigh : n ≤ 2 := by exact_mod_cast (show (n : ℝ) ≤ 2 by rw [hre]; nlinarith)
  have heq : (g 0 0 + g 1 1 : GaussianInt) = ⟨n, 0⟩ := Zsqrtd.ext hn.symm him
  have hres : (n : ZMod 25) = 2 := by
    have h := residue_trace hg
    rw [heq] at h
    simpa [residue, Zsqrtd.lift] using h
  have hn2 : n = 2 := by
    interval_cases n <;> first | rfl | (exact absurd hres (by decide))
  rw [toSL_apply, toSL_apply, ← map_add, heq, hn2]
  simp [GaussianInt.toComplex_def']

theorem finite_norm_le (B : ℝ) : {x : GaussianInt | Complex.normSq x.toComplex ≤ B}.Finite := by
  have hC : ∀ x : GaussianInt, Complex.normSq x.toComplex ≤ B →
      x.re ∈ Icc (-(⌈B⌉₊ : ℤ)) ⌈B⌉₊ ∧ x.im ∈ Icc (-(⌈B⌉₊ : ℤ)) ⌈B⌉₊ := fun x hx => by
    have h : ((x.re * x.re + x.im * x.im : ℤ) : ℝ) ≤ (⌈B⌉₊ : ℤ) := by
      push_cast
      rw [GaussianInt.intCast_re, GaussianInt.intCast_im, ← Complex.normSq_apply]
      exact hx.trans (Nat.le_ceil B)
    rw [Int.cast_le] at h
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [mul_self_nonneg (x.re - 1),
      mul_self_nonneg (x.re + 1), mul_self_nonneg (x.im - 1), mul_self_nonneg (x.im + 1)]
  refine (((Set.finite_Icc (-(⌈B⌉₊ : ℤ)) ⌈B⌉₊).prod
    (Set.finite_Icc (-(⌈B⌉₊ : ℤ)) ⌈B⌉₊)).image
      fun q : ℤ × ℤ => (⟨q.1, q.2⟩ : GaussianInt)).subset fun x hx => ?_
  exact ⟨(x.re, x.im), hC x hx, rfl⟩

theorem exists_bound_normSq_of_heightFactor {p : UpperHalfSpace3} {g : SL(2, GaussianInt)}
    {m B : ℝ} (hm : 0 < m) (hmp : m ≤ p.height) (hN : p.heightFactor (toSL g) ≤ B) :
    Complex.normSq (toSL g 1 0) ≤ B / m ^ 2 ∧
      Complex.normSq (toSL g 1 1) ≤ 2 * B + 2 * (B / m ^ 2) * Complex.normSq p.base := by
  have hc : Complex.normSq (toSL g 1 0) * m ^ 2 ≤ B := by
    refine le_trans ?_ hN
    have := Complex.normSq_nonneg (toSL g 1 0 * p.base + toSL g 1 1)
    have : m ^ 2 ≤ p.height ^ 2 := by gcongr
    rw [heightFactor]
    nlinarith [Complex.normSq_nonneg (toSL g 1 0)]
  have hc' : Complex.normSq (toSL g 1 0) ≤ B / m ^ 2 := by rwa [le_div_iff₀ (by positivity)]
  refine ⟨hc', ?_⟩
  have hs : Complex.normSq (toSL g 1 0 * p.base + toSL g 1 1) ≤ B := by
    refine le_trans ?_ hN
    rw [heightFactor]
    nlinarith [Complex.normSq_nonneg (toSL g 1 0), sq_nonneg p.height]
  have hz : Complex.normSq (toSL g 1 0 * p.base) ≤ B / m ^ 2 * Complex.normSq p.base := by
    rw [map_mul]
    exact mul_le_mul_of_nonneg_right hc' (Complex.normSq_nonneg _)
  have key : Complex.normSq (toSL g 1 1) ≤ 2 * Complex.normSq (toSL g 1 0 * p.base + toSL g 1 1) +
      2 * Complex.normSq (toSL g 1 0 * p.base) := by
    generalize toSL g 1 0 * p.base = u
    generalize toSL g 1 1 = v
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]
    nlinarith [mul_self_nonneg (2 * u.re + v.re), mul_self_nonneg (2 * u.im + v.im)]
  linarith

theorem finite_meet {K : Set UpperHalfSpace3} (hK : IsCompact K) :
    {g : SL(2, GaussianInt) | ∃ p ∈ K, toSL g • p ∈ K}.Finite := by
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
  set F := {x : GaussianInt | Complex.normSq x.toComplex ≤ C}
  have hrow : ∀ (g : SL(2, GaussianInt)) p, p ∈ L → toSL g • p ∈ L →
      g 1 0 ∈ F ∧ g 1 1 ∈ F := by
    intro g p hp hgp
    have hh : p.height / p.heightFactor (toSL g) = (toSL g • p).height := rfl
    have hmp : m ≤ p.height := hmin hp
    have hN : p.heightFactor (toSL g) ≤ B := by
      have h1 : m ≤ (toSL g • p).height := hmin hgp
      have h2 : p.height ≤ b.height := hmax hp
      rw [← hh, le_div_iff₀ (p.heightFactor_pos _)] at h1
      rw [hB, le_div_iff₀ hm]
      linarith
    obtain ⟨h10, h11⟩ := exists_bound_normSq_of_heightFactor hm hmp hN
    refine ⟨h10.trans (le_max_left _ _), h11.trans (le_trans ?_ (le_max_right _ _))⟩
    have hBnn : 0 ≤ B / m ^ 2 := by
      have := b.height_pos
      positivity
    gcongr
    exact hz ⟨p, hp, rfl⟩
  refine (((finite_norm_le C).prod (finite_norm_le C)).prod
    ((finite_norm_le C).prod (finite_norm_le C))).of_injOn
    (f := fun g : SL(2, GaussianInt) => ((g 0 0, g 0 1), (g 1 0, g 1 1))) ?_ ?_
  · intro g ⟨p, hp, hgp⟩
    set S : SL(2, GaussianInt) := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩ with hS
    have hSS : toSL S = inversionMatrix := by
      ext i j
      rw [toSL_apply]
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

theorem congruenceGroup_properlyDiscontinuous :
    ProperlyDiscontinuousSMul congruenceGroup UpperHalfSpace3 := by
  refine ⟨fun {K L} hK hL => ?_⟩
  refine Set.Finite.of_finite_image
    (((finite_meet (hK.union hL)).image (toIsometryEquiv.comp toSL)).subset ?_)
    Subtype.val_injective.injOn
  rintro _ ⟨⟨_, g, hg, rfl⟩, ⟨_, ⟨p, hp, rfl⟩, hpL⟩, rfl⟩
  exact ⟨g, ⟨p, Or.inl hp, Or.inr hpL⟩, rfl⟩

theorem congruenceGroup_free (γ : congruenceGroup) (p : UpperHalfSpace3) (h : γ • p = p) :
    γ = 1 := by
  obtain ⟨_, g, hg, rfl⟩ := γ
  have : toSL g = 1 := eq_one_of_fixed hg h
  exact Subtype.ext ((congrArg toIsometryEquiv this).trans (map_one _))

theorem isUniformizingGroup_congruenceGroup :
    IsUniformizingGroup congruenceGroup
      (MulAction.orbitRel.Quotient congruenceGroup UpperHalfSpace3) :=
  ⟨congruenceGroup_properlyDiscontinuous, congruenceGroup_free, ⟨Homeomorph.refl _⟩⟩

end Canon.UpperHalfSpace3.Gaussian

end
