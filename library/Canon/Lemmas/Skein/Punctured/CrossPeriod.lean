/-
Links of the once-punctured torus with one component are covered by lifted curves, and curves
which cross once advance by vectors of determinant one.
-/
import Canon.Lemmas.Skein.Punctured.ClassifyIsotopy
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Jordan.CurveTheorem
import Canon.Lemmas.Surface.CrossOnce

/-!
# Curves of the once-punctured torus which cross once

A simple closed curve of the once-punctured torus lifts to a curve of the plane which advances by
an integer vector in one turn.  If two such curves cross transversally in exactly one point,
their advances have determinant `±1`.  When one of the lifts advances, an isotopy of the surface
straightens that curve (`Skein.Punctured.IsPLoop.exists_family_slopeLoop`); the straight line of
slope `u` is a level set of a character of the torus, and the other curve passes this level
exactly once in a turn, from one side to the other.  When both lifts close up, the Jordan curve
theorem shows that the curves cannot cross once.

## Main results

* `Skein.Punctured.exists_isPLoop_of_link`: every link of the punctured torus with one component
  is covered by a lifted simple closed curve.
* `Skein.Punctured.mem_pSet_slopeLoop_iff`: the line of slope `u` as a level set of a character.
* `Skein.Punctured.det_eq_one_or_neg_one_of_crossOnce_slopeLoop`: a curve which crosses the line
  of slope `u` once.
* `Skein.Punctured.exists_mem_of_crossOnce_of_sides`: a curve which crosses another one once has
  points on both local sides of the other one near the crossing point.
* `Skein.Punctured.not_crossOnce_of_closed`: two curves with closed lifts do not cross once.
* `Skein.Punctured.det_eq_one_or_neg_one_of_crossOnce`: curves which cross once have advances of
  determinant `±1`.
* `Skein.Punctured.exists_coincidence_of_crossOnce`: the lifts of two curves which cross once
  coincide modulo the lattice at the integer translates of one pair of parameters.
-/

open scoped Manifold ContDiff Pointwise

noncomputable section

namespace Skein.Punctured

open Skein.TorusProductToSum Set

/-- **Every smooth simple closed curve of the punctured torus lifts.**  A link of the
once-punctured torus with one component is covered by a lifted simple closed curve of the
plane. -/
theorem exists_isPLoop_of_link (K : Knot.Link ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus 1) :
    ∃ (c : ℝ → ℝ × ℝ) (w : ℤ × ℤ), IsPLoop c w ∧ pSet ![c] = K.carrier := by
  obtain ⟨c, w, hc, hoff, hproj, hshift⟩ :=
    exists_lift (contMDiff_unitCurve K 0) (periodic_unitCurve K 0)
  have hfun : (fun s => proj (c s)) = unitCurve K 0 := funext hproj
  refine ⟨c, w, ⟨hc, hshift, fun s => ?_, hoff, fun s s' h => ?_⟩, ?_⟩
  · refine (injective_mfderiv_proj_comp_iff hc hoff s).1 ?_
    rw [hfun]
    let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
      mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (unitCurve K 0) s
    have hL : L ≠ 0 := mfderiv_unitCurve_ne_zero K 0 s
    exact Manifold.injective_of_ne_zero_of_finrank_eq_one (by simp) hL
  · exact (unitCurve_eq_imp K (by
      rw [← hproj s, ← hproj s']
      exact (proj_eq_proj_iff (hoff s) (hoff s')).2 h)).2
  · rw [pSet_single, hfun]
    ext x
    simp only [Knot.Link.carrier, mem_iUnion, ← range_unitCurve K]
    exact ⟨fun h => ⟨0, h⟩, fun ⟨i, h⟩ => by rwa [Subsingleton.elim i 0] at h⟩

/-! ### The covering and the characters -/

/-- Every point of the punctured torus lies under a point of the plane off the lattice. -/
theorem exists_proj_eq (x : Surface.puncturedTorus) : ∃ q : ℝ × ℝ, q ∉ lattice ∧ proj q = x := by
  obtain ⟨a, ha⟩ := Circle.exp_surjective (x : Circle × Circle).1
  obtain ⟨b, hb⟩ := Circle.exp_surjective (x : Circle × Circle).2
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have h1 : pexp (a / (2 * Real.pi), b / (2 * Real.pi)) = (x : Circle × Circle) := by
    rw [Cover.pexp_apply]
    simp only [mul_div_cancel₀ _ hpi, ha, hb]
  have h2 : (a / (2 * Real.pi), b / (2 * Real.pi)) ∉ lattice :=
    Cover.pexp_mem_iff.1 (by rw [h1]; exact x.2)
  exact ⟨_, h2, Subtype.ext (by rw [coe_proj_of_notMem h2, h1])⟩

/-- The covering `proj` is continuous off the lattice. -/
theorem continuous_proj_compl :
    Continuous fun q : ((lattice : Set (ℝ × ℝ))ᶜ : Set (ℝ × ℝ)) => proj q := by
  refine continuous_induced_rng.2 ?_
  have h : (Subtype.val ∘ fun q : ((lattice : Set (ℝ × ℝ))ᶜ : Set (ℝ × ℝ)) => proj q) =
      fun q : ((lattice : Set (ℝ × ℝ))ᶜ : Set (ℝ × ℝ)) => pexp q :=
    funext fun q => coe_proj_of_notMem q.2
  rw [h]
  exact Cover.contMDiff_pexp.continuous.comp continuous_subtype_val

/-- The points of the plane off the lattice which lie over an open subset of the punctured torus
form an open set. -/
theorem isOpen_setOf_proj_mem {S : Set Surface.puncturedTorus} (hS : IsOpen S) :
    IsOpen {q : ℝ × ℝ | q ∉ lattice ∧ proj q ∈ S} := by
  have h1 : {q : ℝ × ℝ | q ∉ lattice ∧ proj q ∈ S} = Subtype.val ''
      ((fun q : ((lattice : Set (ℝ × ℝ))ᶜ : Set (ℝ × ℝ)) => proj q) ⁻¹' S) := by
    ext q
    constructor
    · rintro ⟨hq, hqS⟩
      exact ⟨⟨q, hq⟩, hqS, rfl⟩
    · rintro ⟨⟨q', hq'⟩, hqS, rfl⟩
      exact ⟨hq', hqS⟩
  rw [h1]
  exact StraightMove.isClosed_lattice.isOpen_compl.isOpenMap_subtype_val _
    (hS.preimage continuous_proj_compl)

/-- The covering `proj` maps open sets off the lattice to open sets. -/
theorem isOpen_image_proj {W : Set (ℝ × ℝ)} (hW : IsOpen W) (hoff : ∀ q ∈ W, q ∉ lattice) :
    IsOpen (proj '' W) := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hpexp : IsOpenMap pexp :=
    (Circle.isCoveringMap_exp.isOpenMap.prodMap Circle.isCoveringMap_exp.isOpenMap).comp
      (Homeomorph.smulOfNeZero (2 * Real.pi) hpi).isOpenMap
  have h1 : proj '' W = Subtype.val ⁻¹' (pexp '' W) := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q, hq, (coe_proj_of_notMem (hoff q hq)).symm⟩
    · rintro ⟨q, hq, hqx⟩
      exact ⟨q, hq, Subtype.ext ((coe_proj_of_notMem (hoff q hq)).trans hqx)⟩
  rw [h1]
  exact (hpexp W hW).preimage continuous_subtype_val

/-- Two points of the lattice at distance less than one are equal. -/
theorem eq_of_mem_lattice_of_dist_lt_one {x y : ℝ × ℝ} (hx : x ∈ lattice) (hy : y ∈ lattice)
    (h : dist x y < 1) : x = y := by
  obtain ⟨a, b, rfl⟩ := mem_lattice_iff_exists_eq_mk.1 hx
  obtain ⟨a', b', rfl⟩ := mem_lattice_iff_exists_eq_mk.1 hy
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at h
  have h1 : |a - a'| < 1 := by
    have h5 : |(a : ℝ) - a'| < 1 := h.1
    exact_mod_cast h5
  have h2 : |b - b'| < 1 := by
    have h5 : |(b : ℝ) - b'| < 1 := h.2
    exact_mod_cast h5
  rw [Int.abs_lt_one_iff] at h1 h2
  have h3 : a = a' := by omega
  have h4 : b = b' := by omega
  rw [h3, h4]

/-- A character of the punctured torus whose exponents do not both vanish is an open map. -/
theorem isOpenMap_pchar {v : ℤ × ℤ} (hv : v ≠ 0) : IsOpenMap (pchar v) := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  let ℓ : ℝ × ℝ →L[ℝ] ℝ := (2 * Real.pi * v.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (2 * Real.pi * v.2) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hℓ : ∀ q : ℝ × ℝ, ℓ q = 2 * Real.pi * (v.1 * q.1 + v.2 * q.2) := fun q => by
    simp only [ℓ, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    ring
  have hsurj : Function.Surjective ℓ := by
    intro y
    by_cases h1 : v.1 = 0
    · have h2 : (v.2 : ℝ) ≠ 0 := by
        have : v.2 ≠ 0 := fun h2 => hv (Prod.ext h1 h2)
        exact_mod_cast this
      refine ⟨(0, y / (2 * Real.pi * v.2)), ?_⟩
      rw [hℓ]
      field_simp
      ring
    · have h2 : (v.1 : ℝ) ≠ 0 := by exact_mod_cast h1
      refine ⟨(y / (2 * Real.pi * v.1), 0), ?_⟩
      rw [hℓ]
      field_simp
      ring
  have hopen : IsOpenMap fun q : ℝ × ℝ => Circle.exp (ℓ q) :=
    Circle.isCoveringMap_exp.isOpenMap.comp (ℓ.isOpenMap hsurj)
  intro V hV
  have hW : IsOpen {q : ℝ × ℝ | q ∉ lattice ∧ proj q ∈ V} := isOpen_setOf_proj_mem hV
  have himg : pchar v '' V =
      (fun q : ℝ × ℝ => Circle.exp (ℓ q)) '' {q : ℝ × ℝ | q ∉ lattice ∧ proj q ∈ V} := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨q, hq, rfl⟩ := exists_proj_eq x
      exact ⟨q, ⟨hq, hx⟩, by simp only [hℓ, pchar_proj v hq]⟩
    · rintro ⟨q, ⟨hq, hqV⟩, rfl⟩
      exact ⟨proj q, hqV, by simp only [hℓ, pchar_proj v hq]⟩
  rw [himg]
  exact hopen _ hW

/-- **The curve of slope `u` is a level set of a character.**  A point of the punctured torus
lies on the straight line of slope `u` exactly when the character with exponents `(-u₂, u₁)`
takes the value `-1` there. -/
theorem mem_pSet_slopeLoop_iff {u : ℤ × ℤ} (hu : IsCoprime u.1 u.2)
    (x : Surface.puncturedTorus) :
    x ∈ pSet ![slopeLoop u] ↔ pchar (-u.2, u.1) x = Circle.exp Real.pi := by
  have hN : (0 : ℝ) < (u.1 : ℝ) ^ 2 + (u.2 : ℝ) ^ 2 := sq_add_sq_pos_of_isCoprime hu
  have hloop := isPLoop_slopeLoop hu
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  rw [pSet_single]
  constructor
  · rintro ⟨s, rfl⟩
    rw [pchar_proj _ (hloop.2.2.2.1 s), Circle.exp_eq_exp]
    refine ⟨0, ?_⟩
    simp only [slopeLoop, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Int.cast_neg, Int.cast_zero, zero_mul, add_zero]
    field_simp
    ring
  · intro hx
    obtain ⟨q, hq, rfl⟩ := exists_proj_eq x
    rw [pchar_proj _ hq, Circle.exp_eq_exp] at hx
    obtain ⟨k, hk⟩ := hx
    obtain ⟨a, e, hae⟩ := hu
    have hδ : -(u.2 : ℝ) * q.1 + u.1 * q.2 = 1 / 2 + k := by
      have h1 : 2 * Real.pi * (-(u.2 : ℝ) * q.1 + u.1 * q.2 - (1 / 2 + k)) = 0 := by
        push_cast at hk
        linarith
      have := (mul_eq_zero.1 h1).resolve_left hpi
      linarith
    have haeR : (a : ℝ) * u.1 + e * u.2 = 1 := by exact_mod_cast hae
    obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = (u.1 : ℝ) ^ 2 + (u.2 : ℝ) ^ 2 := ⟨_, rfl⟩
    have hN' : 0 < N := hNdef ▸ hN
    obtain ⟨v₁, hv₁⟩ : ∃ v₁ : ℝ, v₁ = q.1 + (u.2 : ℝ) / (2 * N) + k * e := ⟨_, rfl⟩
    obtain ⟨v₂, hv₂⟩ : ∃ v₂ : ℝ, v₂ = q.2 - (u.1 : ℝ) / (2 * N) - k * a := ⟨_, rfl⟩
    have hdet : (u.1 : ℝ) * v₂ - u.2 * v₁ = 0 := by
      have h1 : ((u.1 : ℝ) * u.1 + u.2 * u.2) / (2 * N) = 1 / 2 := by
        rw [hNdef]
        field_simp
      have h2 : (u.1 : ℝ) * v₂ - u.2 * v₁ = (-(u.2 : ℝ) * q.1 + u.1 * q.2) -
          ((u.1 : ℝ) * u.1 + u.2 * u.2) / (2 * N) - k * (a * u.1 + e * u.2) := by
        rw [hv₁, hv₂]
        ring
      rw [h2, h1, hδ, haeR]
      ring
    have hs₁ : (v₁ * u.1 + v₂ * u.2) / N * u.1 = v₁ := by
      rw [div_mul_eq_mul_div, div_eq_iff hN'.ne', hNdef]
      linear_combination (u.2 : ℝ) * hdet
    have hs₂ : (v₁ * u.1 + v₂ * u.2) / N * u.2 = v₂ := by
      rw [div_mul_eq_mul_div, div_eq_iff hN'.ne', hNdef]
      linear_combination (-(u.1 : ℝ)) * hdet
    refine ⟨(v₁ * u.1 + v₂ * u.2) / N, ?_⟩
    rw [proj_eq_proj_iff (hloop.2.2.2.1 _) hq]
    rw [mem_lattice_iff_exists_eq_mk]
    refine ⟨k * e, -(k * a), Prod.ext ?_ ?_⟩
    · simp only [slopeLoop, Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul, hs₁,
        ← hNdef]
      rw [hv₁]
      push_cast
      ring
    · simp only [slopeLoop, Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul, hs₂,
        ← hNdef]
      rw [hv₂]
      push_cast
      ring

/-! ### A curve which touches a level set from one side does not cross it -/

/-- An open map from the plane to the circle is not of the form `exp (z₀ ± 2π τ)` with `τ`
continuous, non-negative, and zero at the origin: its image would lie on one side of the
value at the origin. -/
theorem false_of_isOpenMap_of_nonneg {ψ : ℝ × ℝ → Circle} (hψ : IsOpenMap ψ) {τ : ℝ × ℝ → ℝ}
    (hτ : Continuous τ) (h0 : τ (0, 0) = 0) (hnn : ∀ p, 0 ≤ τ p) {z₀ σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hψτ : ∀ p, ψ p = Circle.exp (z₀ + σ * (2 * Real.pi * τ p))) :
    False := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hU : IsOpen (τ ⁻¹' Iio (1 / 2)) := isOpen_Iio.preimage hτ
  have hf : Continuous fun t : ℝ => Circle.exp (z₀ - σ * (2 * Real.pi * t)) :=
    Circle.exp.continuous.comp (continuous_const.sub (continuous_const.mul
      (continuous_const.mul continuous_id)))
  have hopen : IsOpen ((fun t : ℝ => Circle.exp (z₀ - σ * (2 * Real.pi * t))) ⁻¹'
      (ψ '' (τ ⁻¹' Iio (1 / 2)))) := (hψ _ hU).preimage hf
  have hmem : (0 : ℝ) ∈ (fun t : ℝ => Circle.exp (z₀ - σ * (2 * Real.pi * t))) ⁻¹'
      (ψ '' (τ ⁻¹' Iio (1 / 2))) := by
    refine ⟨(0, 0), ?_, ?_⟩
    · change τ (0, 0) < 1 / 2
      rw [h0]
      norm_num
    · simp only [hψτ, h0, mul_zero, add_zero, sub_zero]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen 0 hmem
  obtain ⟨t, ht0, ht1, ht2⟩ : ∃ t : ℝ, 0 < t ∧ t < 1 / 2 ∧ t < ε :=
    ⟨min (ε / 2) (1 / 4), lt_min (by linarith) (by norm_num),
      lt_of_le_of_lt (min_le_right _ _) (by norm_num),
      lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
  obtain ⟨p, hp, hpt⟩ := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]
    exact ht2 : t ∈ Metric.ball (0 : ℝ) ε)
  have hp' : τ p < 1 / 2 := hp
  rw [hψτ, Circle.exp_eq_exp] at hpt
  obtain ⟨k, hk⟩ := hpt
  have h1 : σ * (τ p + t) = k := by
    have h2 : 2 * Real.pi * (σ * (τ p + t) - k) = 0 := by linarith
    have := (mul_eq_zero.1 h2).resolve_left hpi
    linarith
  have h3 : ∃ j : ℤ, τ p + t = j := by
    rcases hσ with rfl | rfl
    · exact ⟨k, by linarith⟩
    · exact ⟨-k, by push_cast; linarith⟩
  obtain ⟨j, hj⟩ := h3
  have h4 : (0 : ℝ) < j := by rw [← hj]; linarith [hnn p]
  have h5 : (j : ℝ) < 1 := by rw [← hj]; linarith
  have h6 : (0 : ℤ) < j := by exact_mod_cast h4
  have h7 : j < 1 := by exact_mod_cast h5
  omega

/-- A continuous real function on the plane which takes integer values exactly on the horizontal
axis, vanishes at the origin, and whose values on the vertical axis lie in the intervals
`[k, k + M]` with `M < 1`, is non-negative. -/
theorem nonneg_of_integer_iff_axis {τ : ℝ × ℝ → ℝ} (hτ : Continuous τ)
    (hint : ∀ p, (∃ k : ℤ, τ p = k) ↔ p.2 = 0) (h0 : τ (0, 0) = 0) {M : ℝ} (hM : M < 1)
    (haxis : ∀ y : ℝ, ∃ k : ℤ, (k : ℝ) ≤ τ (0, y) ∧ τ (0, y) ≤ k + M) (p : ℝ × ℝ) :
    0 ≤ τ p := by
  -- on the vertical axis
  have hy : ∀ y : ℝ, 0 ≤ τ (0, y) := by
    intro y
    by_contra hneg
    rw [not_le] at hneg
    have hc : ContinuousOn (fun t : ℝ => τ (0, t)) (uIcc y 0) :=
      (hτ.comp (continuous_const.prodMk continuous_id)).continuousOn
    have hmem : (M - 1) / 2 ∈ uIcc (τ (0, y)) (τ (0, 0)) := by
      obtain ⟨k, hk1, hk2⟩ := haxis y
      have hk : k ≤ -1 := by
        have : (k : ℝ) < 0 := lt_of_le_of_lt hk1 hneg
        have : k < 0 := by exact_mod_cast this
        omega
      have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast hk
      rw [h0, uIcc_of_le hneg.le]
      constructor <;> linarith
    obtain ⟨t, -, ht⟩ := intermediate_value_uIcc hc hmem
    obtain ⟨k, hk1, hk2⟩ := haxis t
    have ht' : τ (0, t) = (M - 1) / 2 := ht
    rw [ht'] at hk1 hk2
    have hk : k ≤ -1 := by
      have : (k : ℝ) < 0 := by linarith
      have : k < 0 := by exact_mod_cast this
      omega
    have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast hk
    linarith
  have hne : ∀ q : ℝ × ℝ, q.2 ≠ 0 → τ q ≠ 0 := fun q hq h =>
    hq ((hint q).1 ⟨0, by rw [h]; norm_num⟩)
  -- a point off the horizontal axis is joined to the vertical axis off the horizontal axis
  have hoff : ∀ q : ℝ × ℝ, q.2 ≠ 0 → 0 < τ q := by
    intro q hq
    by_contra hneg
    rw [not_lt] at hneg
    have hc : ContinuousOn (fun t : ℝ => τ (t * q.1, q.2)) (uIcc 0 1) :=
      (hτ.comp ((continuous_id.mul continuous_const).prodMk continuous_const)).continuousOn
    have hpos : 0 < τ (0, q.2) := lt_of_le_of_ne (hy q.2) (Ne.symm (hne (0, q.2) hq))
    have hmem : (0 : ℝ) ∈ uIcc (τ (0 * q.1, q.2)) (τ (1 * q.1, q.2)) := by
      rw [zero_mul, one_mul, uIcc_of_ge (hneg.trans hpos.le)]
      exact ⟨hneg, hpos.le⟩
    obtain ⟨t, -, ht⟩ := intermediate_value_uIcc hc hmem
    exact hne (t * q.1, q.2) hq ht
  by_cases hp : p.2 = 0
  · -- on the horizontal axis the function is an integer, and it is a limit of positive values
    by_contra hneg
    rw [not_le] at hneg
    obtain ⟨k, hk⟩ := (hint p).2 hp
    have hc : ContinuousOn (fun t : ℝ => τ (t * p.1, 0)) (uIcc 0 1) :=
      (hτ.comp ((continuous_id.mul continuous_const).prodMk continuous_const)).continuousOn
    have hk' : (k : ℝ) ≤ -1 := by
      have : (k : ℝ) < 0 := hk ▸ hneg
      have : k < 0 := by exact_mod_cast this
      have : k ≤ -1 := by omega
      exact_mod_cast this
    have hp1 : τ (1 * p.1, 0) = k := by
      rw [one_mul, ← hk]
      exact congrArg τ (Prod.ext rfl hp.symm)
    have hmem : (-(1 / 2) : ℝ) ∈ uIcc (τ (0 * p.1, 0)) (τ (1 * p.1, 0)) := by
      rw [zero_mul, h0, hp1, uIcc_of_ge (by linarith)]
      constructor <;> linarith
    obtain ⟨t, -, ht⟩ := intermediate_value_uIcc hc hmem
    obtain ⟨j, hj⟩ := (hint (t * p.1, 0)).2 rfl
    have ht' : τ (t * p.1, 0) = -(1 / 2) := ht
    rw [ht'] at hj
    have h1 : (-1 : ℝ) < j := by rw [← hj]; norm_num
    have h2 : (j : ℝ) < 0 := by rw [← hj]; norm_num
    have h3 : (-1 : ℤ) < j := by exact_mod_cast h1
    have h4 : j < 0 := by exact_mod_cast h2
    omega
  · exact (hoff p hp).le

/-! ### Crossing a straight line once -/

/-- **A curve which crosses the line of slope `u` once.**  If a simple closed curve of the
punctured torus whose lift advances by `w` crosses the straight line of slope `u` transversally
in exactly one point, then `det (u, w) = ±1`. -/
theorem det_eq_one_or_neg_one_of_crossOnce_slopeLoop {u : ℤ × ℤ} (hu : IsCoprime u.1 u.2)
    {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (hc : IsPLoop c w)
    (h : Surface.CrossOnce (pSet ![slopeLoop u]) (pSet ![c])) :
    u.1 * w.2 - u.2 * w.1 = 1 ∨ u.1 * w.2 - u.2 * w.1 = -1 := by
  obtain ⟨φ, hφ, hinter, hL, hC⟩ := h
  obtain ⟨hsm, hstep, -, hoff, hinj⟩ := hc
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  -- the height of the curve over the lines of slope `u`
  obtain ⟨H, hH⟩ : ∃ H : ℝ → ℝ, ∀ s, H s = -(u.2 : ℝ) * (c s).1 + u.1 * (c s).2 :=
    ⟨_, fun s => rfl⟩
  have hHc : Continuous H := by
    have h1 : H = fun s => -(u.2 : ℝ) * (c s).1 + u.1 * (c s).2 := funext hH
    rw [h1]
    exact (continuous_const.mul (continuous_fst.comp hsm.continuous)).add
      (continuous_const.mul (continuous_snd.comp hsm.continuous))
  have hχ : ∀ s, pchar (-u.2, u.1) (proj (c s)) = Circle.exp (2 * Real.pi * H s) := fun s => by
    rw [pchar_proj _ (hoff s), hH]
    push_cast
    rfl
  have hmem : ∀ s, proj (c s) ∈ pSet ![slopeLoop u] ↔ ∃ k : ℤ, H s = 1 / 2 + k := fun s => by
    rw [mem_pSet_slopeLoop_iff hu, hχ, Circle.exp_eq_exp]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have h1 : 2 * Real.pi * (H s - (1 / 2 + k)) = 0 := by linarith
      have := (mul_eq_zero.1 h1).resolve_left hpi
      linarith
    · rintro ⟨k, hk⟩
      exact ⟨k, by rw [hk]; ring⟩
  obtain ⟨d, hd⟩ : ∃ d : ℤ, d = u.1 * w.2 - u.2 * w.1 := ⟨_, rfl⟩
  have hHstep : ∀ s, H (s + 1) = H s + d := fun s => by
    rw [hH, hH, hstep s, hd]
    simp only [Prod.fst_add, Prod.snd_add]
    push_cast
    ring
  -- the crossing point
  have hx₀ : φ (0, 0) ∈ pSet ![slopeLoop u] ∩ pSet ![c] := by
    rw [hinter]
    exact mem_singleton _
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, proj (c s₀) = φ (0, 0) := by
    have h1 := hx₀.2
    rw [pSet_single] at h1
    exact h1
  obtain ⟨m, hm⟩ := (hmem s₀).1 (hs₀ ▸ hx₀.1)
  -- the curve meets the lines only at the parameters `s₀ + k`
  have honly : ∀ s, (∃ k : ℤ, H s = 1 / 2 + k) → ∃ k : ℤ, s = s₀ + k := fun s hs => by
    have h1 : proj (c s) ∈ pSet ![slopeLoop u] ∩ pSet ![c] :=
      ⟨(hmem s).2 hs, by rw [pSet_single]; exact ⟨s, rfl⟩⟩
    rw [hinter, mem_singleton_iff, ← hs₀, proj_eq_proj_iff (hoff s) (hoff s₀)] at h1
    obtain ⟨k, hk⟩ := hinj s s₀ h1
    exact ⟨-k, by push_cast; linarith⟩
  have hIoo : ∀ s ∈ Ioo s₀ (s₀ + 1), ∀ k : ℤ, H s ≠ 1 / 2 + k := fun s hs k hk => by
    obtain ⟨j, hj⟩ := honly s ⟨k, hk⟩
    have h1 : (0 : ℝ) < j := by linarith [hs.1]
    have h2 : (j : ℝ) < 1 := by linarith [hs.2]
    have h3 : (0 : ℤ) < j := by exact_mod_cast h1
    have h4 : j < 1 := by exact_mod_cast h2
    omega
  have hH1 : H (s₀ + 1) = 1 / 2 + m + d := by rw [hHstep, hm]
  -- in one turn the height changes by at most one
  have hd1 : d ≤ 1 := by
    by_contra hlt
    rw [not_le] at hlt
    have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hlt
    have hmemI : (1 / 2 + ((m + 1 : ℤ) : ℝ)) ∈ Icc (H s₀) (H (s₀ + 1)) := by
      rw [hm, hH1]
      push_cast
      constructor <;> linarith
    obtain ⟨s, hs, hsv⟩ := intermediate_value_Icc (by linarith : s₀ ≤ s₀ + 1)
      hHc.continuousOn hmemI
    have hs0 : s ≠ s₀ := by
      rintro rfl
      rw [hm] at hsv
      push_cast at hsv
      linarith
    have hs1 : s ≠ s₀ + 1 := by
      rintro rfl
      rw [hH1] at hsv
      push_cast at hsv
      linarith
    exact hIoo s ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), lt_of_le_of_ne hs.2 hs1⟩ (m + 1) hsv
  have hd2 : -1 ≤ d := by
    by_contra hlt
    rw [not_le] at hlt
    have h2 : (d : ℝ) ≤ -2 := by
      have : d ≤ -2 := by omega
      exact_mod_cast this
    have hmemI : (1 / 2 + ((m - 1 : ℤ) : ℝ)) ∈ Icc (H (s₀ + 1)) (H s₀) := by
      rw [hm, hH1]
      push_cast
      constructor <;> linarith
    obtain ⟨s, hs, hsv⟩ := intermediate_value_Icc' (by linarith : s₀ ≤ s₀ + 1)
      hHc.continuousOn hmemI
    have hs0 : s ≠ s₀ := by
      rintro rfl
      rw [hm] at hsv
      push_cast at hsv
      linarith
    have hs1 : s ≠ s₀ + 1 := by
      rintro rfl
      rw [hH1] at hsv
      push_cast at hsv
      linarith
    exact hIoo s ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), lt_of_le_of_ne hs.2 hs1⟩ (m - 1) hsv
  -- the height changes: otherwise the curve would touch the line from one side
  have hd0 : d ≠ 0 := by
    intro hd0
    obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, ∀ s, g s = H s - 1 / 2 - m := ⟨_, fun s => rfl⟩
    have hgc : Continuous g := by
      have h1 : g = fun s => H s - 1 / 2 - m := funext hg
      rw [h1]
      exact (hHc.sub continuous_const).sub continuous_const
    have hgper : Function.Periodic g 1 := fun s => by
      rw [hg, hg, hHstep, hd0]
      push_cast
      ring
    have hg0 : g s₀ = 0 := by
      rw [hg, hm]
      ring
    have hgzero : ∀ s, (∃ k : ℤ, g s = k) → g s = 0 := fun s ⟨k, hk⟩ => by
      obtain ⟨j, rfl⟩ := honly s ⟨k + m, by rw [hg] at hk; push_cast; linarith⟩
      have h1 := (hgper.int_mul j) s₀
      rw [mul_one] at h1
      rw [h1, hg0]
    -- the extreme values of `g`
    obtain ⟨sM, -, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.2 (by linarith : s₀ ≤ s₀ + 1)) hgc.continuousOn
    obtain ⟨sm, -, hmin⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.2 (by linarith : s₀ ≤ s₀ + 1)) hgc.continuousOn
    have hle : ∀ s, g s ≤ g sM := fun s => by
      obtain ⟨y, hy, hys⟩ := hgper.exists_mem_Ico zero_lt_one s s₀
      rw [hys]
      exact hmax ⟨hy.1, hy.2.le⟩
    have hge : ∀ s, g sm ≤ g s := fun s => by
      obtain ⟨y, hy, hys⟩ := hgper.exists_mem_Ico zero_lt_one s s₀
      rw [hys]
      exact hmin ⟨hy.1, hy.2.le⟩
    have hlt1 : g sM < 1 := by
      by_contra hge1
      rw [not_lt] at hge1
      have hmemI : (1 : ℝ) ∈ uIcc (g s₀) (g sM) := by
        rw [hg0, uIcc_of_le (by linarith)]
        exact ⟨zero_le_one, hge1⟩
      obtain ⟨s, -, hs⟩ := intermediate_value_uIcc (a := s₀) (b := sM) hgc.continuousOn hmemI
      have := hgzero s ⟨1, by rw [hs]; norm_num⟩
      rw [hs] at this
      exact one_ne_zero this
    have hgt1 : -1 < g sm := by
      by_contra hle1
      rw [not_lt] at hle1
      have hmemI : (-1 : ℝ) ∈ uIcc (g s₀) (g sm) := by
        rw [hg0, uIcc_of_ge (by linarith)]
        exact ⟨hle1, by norm_num⟩
      obtain ⟨s, -, hs⟩ := intermediate_value_uIcc (a := s₀) (b := sm) hgc.continuousOn hmemI
      have := hgzero s ⟨-1, by rw [hs]; norm_num⟩
      rw [hs] at this
      norm_num at this
    -- the curve stays on one side
    have hside : 0 ≤ g sm ∨ g sM ≤ 0 := by
      by_contra hboth
      rw [not_or, not_le, not_le] at hboth
      obtain ⟨ym, hym, hysm⟩ := hgper.exists_mem_Ico zero_lt_one sm s₀
      obtain ⟨yM, hyM, hysM⟩ := hgper.exists_mem_Ico zero_lt_one sM s₀
      have hnem : ym ≠ s₀ := by
        rintro rfl
        rw [hysm, hg0] at hboth
        exact lt_irrefl _ hboth.1
      have hneM : yM ≠ s₀ := by
        rintro rfl
        rw [hysM, hg0] at hboth
        exact lt_irrefl _ hboth.2
      have hmemI : (0 : ℝ) ∈ uIcc (g ym) (g yM) := by
        rw [← hysm, ← hysM, uIcc_of_le (by linarith)]
        exact ⟨hboth.1.le, hboth.2.le⟩
      obtain ⟨s, hs, hsv⟩ := intermediate_value_uIcc (a := ym) (b := yM) hgc.continuousOn hmemI
      have hsIoo : s ∈ Ioo s₀ (s₀ + 1) := by
        have h1 : min ym yM ≤ s := hs.1
        have h2 : s ≤ max ym yM := hs.2
        have h3 : s₀ < min ym yM :=
          lt_min (lt_of_le_of_ne hym.1 (Ne.symm hnem)) (lt_of_le_of_ne hyM.1 (Ne.symm hneM))
        have h4 : max ym yM < s₀ + 1 := max_lt hym.2 hyM.2
        exact ⟨lt_of_lt_of_le h3 h1, lt_of_le_of_lt h2 h4⟩
      refine hIoo s hsIoo m ?_
      have h5 : g s = 0 := hsv
      rw [hg] at h5
      linarith
    obtain ⟨σ, M, hσ, hM, hσg⟩ : ∃ σ M : ℝ, (σ = 1 ∨ σ = -1) ∧ M < 1 ∧
        ∀ s, 0 ≤ σ * g s ∧ σ * g s ≤ M := by
      rcases hside with h1 | h1
      · exact ⟨1, g sM, Or.inl rfl, hlt1, fun s => by
          rw [one_mul]
          exact ⟨h1.trans (hge s), hle s⟩⟩
      · exact ⟨-1, -g sm, Or.inr rfl, by linarith, fun s => by
          constructor
          · linarith [hle s]
          · linarith [hge s]⟩
    -- the character in the chart, lifted to the line
    have hψc : Continuous fun p : ℝ × ℝ => pchar (-u.2, u.1) (φ p) :=
      (pchar (-u.2, u.1)).continuous.comp hφ.continuous
    obtain ⟨θ, ⟨hθ0, hθ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
      (⟨_, hψc⟩ : C(ℝ × ℝ, Circle)) ((0 : ℝ), (0 : ℝ)) (2 * Real.pi * H s₀) (by
        change Circle.exp (2 * Real.pi * H s₀) = pchar (-u.2, u.1) (φ (0, 0))
        rw [← hs₀, hχ])
    have hθ' : ∀ p, Circle.exp (θ p) = pchar (-u.2, u.1) (φ p) := fun p => congrFun hθ p
    obtain ⟨z₀, hz₀⟩ : ∃ z₀ : ℝ, z₀ = 2 * Real.pi * H s₀ := ⟨_, rfl⟩
    obtain ⟨τ, hτ⟩ : ∃ τ : ℝ × ℝ → ℝ, ∀ p, τ p = σ * ((θ p - z₀) / (2 * Real.pi)) :=
      ⟨_, fun p => rfl⟩
    have hτc : Continuous τ := by
      have h1 : τ = fun p => σ * ((θ p - z₀) / (2 * Real.pi)) := funext hτ
      rw [h1]
      exact continuous_const.mul ((θ.continuous.sub continuous_const).div_const _)
    have hτ0 : τ (0, 0) = 0 := by
      rw [hτ, hθ0, hz₀, sub_self, zero_div, mul_zero]
    have hσσ : σ * σ = 1 := by
      rcases hσ with rfl | rfl <;> norm_num
    have hψτ : ∀ p, pchar (-u.2, u.1) (φ p) = Circle.exp (z₀ + σ * (2 * Real.pi * τ p)) :=
      fun p => by
        rw [← hθ' p, hτ]
        congr 1
        have h1 : σ * (2 * Real.pi * (σ * ((θ p - z₀) / (2 * Real.pi)))) =
            (σ * σ) * (2 * Real.pi * ((θ p - z₀) / (2 * Real.pi))) := by ring
        rw [h1, hσσ, mul_div_cancel₀ _ hpi]
        ring
    have hτint : ∀ p : ℝ × ℝ, (∃ k : ℤ, τ p = k) ↔ p.2 = 0 := fun p => by
      have h1 : p.2 = 0 ↔ φ p ∈ pSet ![slopeLoop u] := by
        have h2 : p ∈ φ ⁻¹' pSet ![slopeLoop u] ↔ p ∈ {p : ℝ × ℝ | p.2 = 0} := by rw [hL]
        exact h2.symm
      rw [h1, mem_pSet_slopeLoop_iff hu, hψτ, Circle.exp_eq_exp, hz₀, hm]
      constructor
      · rintro ⟨k, hk⟩
        rcases hσ with rfl | rfl
        · exact ⟨k + m, by rw [hk]; push_cast; ring⟩
        · exact ⟨-k + m, by rw [hk]; push_cast; ring⟩
      · rintro ⟨j, hj⟩
        have h3 : σ * τ p = j - m := by
          have h4 : 2 * Real.pi * (σ * τ p - (j - m)) = 0 := by linarith
          have := (mul_eq_zero.1 h4).resolve_left hpi
          linarith
        have h5 : τ p = σ * (j - m) := by
          have h6 : τ p = (σ * σ) * τ p := by rw [hσσ, one_mul]
          rw [h6, mul_assoc, h3]
        rcases hσ with rfl | rfl
        · exact ⟨j - m, by rw [h5]; push_cast; ring⟩
        · exact ⟨m - j, by rw [h5]; push_cast; ring⟩
    have hτaxis : ∀ y : ℝ, ∃ k : ℤ, (k : ℝ) ≤ τ (0, y) ∧ τ (0, y) ≤ k + M := fun y => by
      have h1 : φ (0, y) ∈ pSet ![c] := by
        have h2 : ((0 : ℝ), y) ∈ φ ⁻¹' pSet ![c] := by
          rw [hC]
          rfl
        exact h2
      rw [pSet_single] at h1
      obtain ⟨s, hs⟩ := h1
      have h2 := hψτ (0, y)
      rw [← hs, hχ, Circle.exp_eq_exp, hz₀] at h2
      obtain ⟨k, hk⟩ := h2
      have h3 : g s = σ * τ (0, y) + k := by
        have h4 : 2 * Real.pi * (H s - H s₀ - σ * τ (0, y) - k) = 0 := by linarith
        have := (mul_eq_zero.1 h4).resolve_left hpi
        rw [hg]
        linarith
      have h5 : τ (0, y) = σ * g s - σ * k := by
        have h6 : τ (0, y) = (σ * σ) * τ (0, y) := by rw [hσσ, one_mul]
        rw [h6, h3]
        ring
      obtain ⟨hg1, hg2⟩ := hσg s
      rcases hσ with rfl | rfl
      · exact ⟨-k, by rw [h5]; push_cast; linarith, by rw [h5]; push_cast; linarith⟩
      · exact ⟨k, by rw [h5]; linarith, by rw [h5]; linarith⟩
    have hv : ((-u.2, u.1) : ℤ × ℤ) ≠ 0 := by
      intro h0
      have h1 : u.2 = 0 := by simpa using congrArg Prod.fst h0
      have h2 : u.1 = 0 := by simpa using congrArg Prod.snd h0
      rw [h1, h2] at hu
      exact not_isCoprime_zero_zero hu
    exact false_of_isOpenMap_of_nonneg ((isOpenMap_pchar hv).comp hφ.isOpenMap) hτc hτ0
      (nonneg_of_integer_iff_axis hτc hτint hτ0 hM hτaxis) hσ hψτ
  rw [← hd]
  omega

/-! ### The two local sides at a crossing point -/

/-- The translate of a lifted simple closed curve by a lattice vector is a lifted simple closed
curve with the same advance. -/
theorem IsPLoop.add_lattice {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (hc : IsPLoop c w) {m : ℝ × ℝ}
    (hm : m ∈ lattice) : IsPLoop (fun s => c s + m) w := by
  obtain ⟨hsm, hstep, hder, hoff, hinj⟩ := hc
  refine ⟨hsm.add contDiff_const, fun s => ?_, fun s => ?_, fun s h => ?_, fun s s' h => ?_⟩
  · change c (s + 1) + m = c s + m + _
    rw [hstep s]
    abel
  · rw [deriv_add_const]
    exact hder s
  · exact hoff s (by simpa using sub_mem h hm)
  · exact hinj s s' (by simpa using h)

/-- The translate of a curve off the lattice by a lattice vector covers the same subset of the
punctured torus. -/
theorem pSet_add_lattice {c : ℝ → ℝ × ℝ} (hc : ∀ s, c s ∉ lattice) {m : ℝ × ℝ}
    (hm : m ∈ lattice) : pSet ![fun s => c s + m] = pSet ![c] := by
  rw [pSet_single, pSet_single]
  congr 1
  funext s
  exact (proj_eq_proj_iff (fun h => hc s (by simpa using sub_mem h hm)) (hc s)).2
    (by simpa using hm)

/-- **A curve which crosses another one once passes from one local side to the other.**  Let two
simple closed curves of the punctured torus cross transversally in exactly one point, and let
their lifts `c₁`, `c₂` meet at `c₁ s₁ = c₂ s₂`.  If near this point the complement of the lift
`c₁` is covered by two disjoint open sets `U`, `V`, each with the point in its closure, then
`c₂` has points in `U` and points in `V` at parameters arbitrarily close to `s₂`. -/
theorem exists_mem_of_crossOnce_of_sides {c₁ c₂ : ℝ → ℝ × ℝ} {w₁ w₂ : ℤ × ℤ}
    (hc₁ : IsPLoop c₁ w₁) (hc₂ : IsPLoop c₂ w₂)
    (h : Surface.CrossOnce (pSet ![c₁]) (pSet ![c₂])) {s₁ s₂ : ℝ} (hq : c₁ s₁ = c₂ s₂)
    {U V : Set (ℝ × ℝ)} (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V) {ρ : ℝ}
    (hρ : 0 < ρ) (hcov : ∀ q ∈ Metric.ball (c₁ s₁) ρ, q ∉ range c₁ → q ∈ U ∪ V)
    (hclU : c₁ s₁ ∈ closure U) (hclV : c₁ s₁ ∈ closure V) {δ : ℝ} (hδ : 0 < δ) :
    (∃ t, |t - s₂| < δ ∧ c₂ t ∈ U) ∧ ∃ t, |t - s₂| < δ ∧ c₂ t ∈ V := by
  obtain ⟨φ, hφ, hinter, hL, hC⟩ := h
  have hoff₁ := hc₁.2.2.2.1
  have hoff₂ := hc₂.2.2.2.1
  -- the crossing point
  have hs₁ : proj (c₁ s₁) = φ (0, 0) := by
    have h1 : proj (c₁ s₁) ∈ pSet ![c₁] ∩ pSet ![c₂] :=
      ⟨by rw [pSet_single]; exact ⟨s₁, rfl⟩, by rw [hq, pSet_single]; exact ⟨s₂, rfl⟩⟩
    rw [hinter] at h1
    exact h1
  -- the second lift near the parameter `s₂`
  obtain ⟨δ₁, hδ₁, hδ₁δ, hδ₁half, hcont⟩ : ∃ δ₁ > 0, δ₁ ≤ δ ∧ δ₁ ≤ 1 / 2 ∧
      ∀ t, |t - s₂| < δ₁ → dist (c₂ t) (c₁ s₁) < 1 / 2 := by
    obtain ⟨δ₀, hδ₀, hδ₀c⟩ := Metric.continuous_iff.1 hc₂.1.continuous s₂ (1 / 2) (by norm_num)
    refine ⟨min δ₀ (min δ (1 / 2)), lt_min hδ₀ (lt_min hδ (by norm_num)),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _),
      fun t ht => ?_⟩
    rw [hq]
    exact hδ₀c t (by rw [Real.dist_eq]; exact lt_of_lt_of_le ht (min_le_left _ _))
  -- the rest of one turn of the second lift, with its translates, stays away from the point
  have hT : IsClosed (c₂ '' (Icc (s₂ - 1 / 2) (s₂ + 1 / 2) \ Ioo (s₂ - δ₁) (s₂ + δ₁)) +
      (lattice : Set (ℝ × ℝ))) :=
    StraightMove.isClosed_lattice.add_left_of_isCompact
      ((isCompact_Icc.diff isOpen_Ioo).image hc₂.1.continuous)
  have hq₀T : c₁ s₁ ∉ c₂ '' (Icc (s₂ - 1 / 2) (s₂ + 1 / 2) \ Ioo (s₂ - δ₁) (s₂ + δ₁)) +
      (lattice : Set (ℝ × ℝ)) := by
    rintro ⟨_, ⟨t, ⟨htI, htn⟩, rfl⟩, v, hv, hsum⟩
    have hsum' : c₂ t + v = c₁ s₁ := hsum
    have h1 : c₂ s₂ - c₂ t ∈ lattice := by
      have h2 : c₂ s₂ - c₂ t = v := by
        rw [← hq, ← hsum']
        abel
      rw [h2]
      exact hv
    obtain ⟨k, hk⟩ := hc₂.2.2.2.2 s₂ t h1
    have hk0 : k = 0 := by
      have h3 : |(k : ℝ)| < 1 := by
        rw [abs_lt]
        constructor <;> linarith [htI.1, htI.2]
      have h4 : |k| < 1 := by exact_mod_cast h3
      exact Int.abs_lt_one_iff.1 h4
    apply htn
    rw [hk, hk0, Int.cast_zero, add_zero]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.1
    (StraightMove.isClosed_lattice.isOpen_compl.inter hT.isOpen_compl) (c₁ s₁) ⟨hoff₁ s₁, hq₀T⟩
  obtain ⟨r, hr, hr2, hrρ, hball⟩ : ∃ r > 0, r ≤ 1 / 2 ∧ r ≤ ρ ∧ Metric.ball (c₁ s₁) r ⊆
      (lattice : Set (ℝ × ℝ))ᶜ ∩
        (c₂ '' (Icc (s₂ - 1 / 2) (s₂ + 1 / 2) \ Ioo (s₂ - δ₁) (s₂ + δ₁)) +
          (lattice : Set (ℝ × ℝ)))ᶜ :=
    ⟨min r₀ (min (1 / 2) ρ), lt_min hr₀ (lt_min (by norm_num) hρ),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _),
      (Metric.ball_subset_ball (min_le_left _ _)).trans hball₀⟩
  have hballoff : ∀ q ∈ Metric.ball (c₁ s₁) r, q ∉ lattice := fun q hq => (hball hq).1
  -- the covering is injective on the ball
  have hballinj : ∀ q ∈ Metric.ball (c₁ s₁) r, ∀ q' ∈ Metric.ball (c₁ s₁) r,
      proj q = proj q' → q = q' := fun q hq q' hq' h => by
    have h1 := (proj_eq_proj_iff (hballoff q hq) (hballoff q' hq')).1 h
    have h2 : dist (q - q') 0 < 1 := by
      rw [dist_zero_right, ← dist_eq_norm]
      calc dist q q' ≤ dist q (c₁ s₁) + dist q' (c₁ s₁) := dist_triangle_right _ _ _
        _ < r + r := add_lt_add (Metric.mem_ball.1 hq) (Metric.mem_ball.1 hq')
        _ ≤ 1 := by linarith
    exact sub_eq_zero.1 (eq_of_mem_lattice_of_dist_lt_one h1 (zero_mem _) h2)
  -- the parts of the chart over the two sides
  have hOopen : ∀ X : Set (ℝ × ℝ), IsOpen X →
      IsOpen (φ ⁻¹' (proj '' (Metric.ball (c₁ s₁) r ∩ X))) := fun X hX =>
    (isOpen_image_proj (Metric.isOpen_ball.inter hX) fun q hq => hballoff q hq.1).preimage
      hφ.continuous
  have hOdisj : Disjoint (φ ⁻¹' (proj '' (Metric.ball (c₁ s₁) r ∩ U)))
      (φ ⁻¹' (proj '' (Metric.ball (c₁ s₁) r ∩ V))) := by
    rw [Set.disjoint_left]
    rintro p ⟨q, hq, hqp⟩ ⟨q', hq', hqp'⟩
    have h1 := hballinj q hq.1 q' hq'.1 (hqp.trans hqp'.symm)
    exact Set.disjoint_left.1 hUV hq.2 (h1 ▸ hq'.2)
  -- a small square of the chart over the ball
  have hNopen : IsOpen (φ ⁻¹' (proj '' Metric.ball (c₁ s₁) r)) :=
    (isOpen_image_proj Metric.isOpen_ball hballoff).preimage hφ.continuous
  obtain ⟨η, hη, hηN⟩ := Metric.isOpen_iff.1 hNopen (0, 0)
    ⟨c₁ s₁, Metric.mem_ball_self hr, hs₁⟩
  have hsq : ∀ p : ℝ × ℝ, |p.1| < η → |p.2| < η → p ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) η :=
    fun p h1 h2 => by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
      exact max_lt h1 h2
  have hoffaxis : ∀ p ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) η, p.2 ≠ 0 →
      p ∈ φ ⁻¹' (proj '' (Metric.ball (c₁ s₁) r ∩ U)) ∪
        φ ⁻¹' (proj '' (Metric.ball (c₁ s₁) r ∩ V)) := fun p hp hp2 => by
    obtain ⟨q, hq, hqp⟩ := hηN hp
    have hqc : q ∉ range c₁ := by
      rintro ⟨s, rfl⟩
      have h1 : p ∈ φ ⁻¹' pSet ![c₁] := by
        change φ p ∈ pSet ![c₁]
        rw [← hqp, pSet_single]
        exact ⟨s, rfl⟩
      rw [hL] at h1
      exact hp2 h1
    rcases hcov q (Metric.ball_subset_ball hrρ hq) hqc with h1 | h1
    · exact Or.inl ⟨q, ⟨hq, h1⟩, hqp⟩
    · exact Or.inr ⟨q, ⟨hq, h1⟩, hqp⟩
  -- each half of the square lies over one side
  have hup : IsPreconnected (Ioo (-η) η ×ˢ Ioo (0 : ℝ) η) :=
    isPreconnected_Ioo.prod isPreconnected_Ioo
  have hdown : IsPreconnected (Ioo (-η) η ×ˢ Ioo (-η) (0 : ℝ)) :=
    isPreconnected_Ioo.prod isPreconnected_Ioo
  have hupsub : Ioo (-η) η ×ˢ Ioo (0 : ℝ) η ⊆ Metric.ball ((0 : ℝ), (0 : ℝ)) η := fun p hp =>
    hsq p (abs_lt.2 hp.1) (abs_lt.2 ⟨by linarith [hp.2.1], hp.2.2⟩)
  have hdownsub : Ioo (-η) η ×ˢ Ioo (-η) (0 : ℝ) ⊆ Metric.ball ((0 : ℝ), (0 : ℝ)) η :=
    fun p hp => hsq p (abs_lt.2 hp.1) (abs_lt.2 ⟨hp.2.1, by linarith [hp.2.2]⟩)
  have hupside := hup.subset_or_subset (hOopen U hU) (hOopen V hV) hOdisj fun p hp =>
    hoffaxis p (hupsub hp) hp.2.1.ne'
  have hdownside := hdown.subset_or_subset (hOopen U hU) (hOopen V hV) hOdisj fun p hp =>
    hoffaxis p (hdownsub hp) hp.2.2.ne
  -- near the crossing point there are points of the chart off the axis over each side
  have hnear : ∀ X : Set (ℝ × ℝ), IsOpen X → c₁ s₁ ∈ closure X →
      ∃ p ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) η, p.2 ≠ 0 ∧
        p ∈ φ ⁻¹' (proj '' (Metric.ball (c₁ s₁) r ∩ X)) := fun X hX hcl => by
    have hW : IsOpen (Metric.ball (c₁ s₁) r ∩ {q : ℝ × ℝ | q ∉ lattice ∧
        proj q ∈ φ '' Metric.ball ((0 : ℝ), (0 : ℝ)) η}) :=
      Metric.isOpen_ball.inter (isOpen_setOf_proj_mem (hφ.isOpenMap _ Metric.isOpen_ball))
    obtain ⟨q, hqW, hqX⟩ := mem_closure_iff.1 hcl _ hW ⟨Metric.mem_ball_self hr, hoff₁ s₁,
      ⟨(0, 0), Metric.mem_ball_self hη, hs₁.symm⟩⟩
    obtain ⟨hqb, -, p, hp, hpq⟩ := hqW
    have hpO : p ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) η ∩
        φ ⁻¹' (proj '' (Metric.ball (c₁ s₁) r ∩ X)) := ⟨hp, q, ⟨hqb, hqX⟩, hpq.symm⟩
    by_cases hp2 : p.2 = 0
    · obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 (Metric.isOpen_ball.inter (hOopen X hX)) p hpO
      have hp' : (p.1, ε / 2) ∈ Metric.ball p ε := by
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero, hp2,
          sub_zero, abs_of_pos (by linarith)]
        exact max_lt hε (by linarith)
      exact ⟨(p.1, ε / 2), (hεO hp').1, by simp only [ne_eq]; linarith, (hεO hp').2⟩
    · exact ⟨p, hpO.1, hp2, hpO.2⟩
  -- a point of the vertical axis over a side gives a point of the second lift on that side
  have haxis : ∀ X : Set (ℝ × ℝ), ∀ y : ℝ,
      ((0 : ℝ), y) ∈ φ ⁻¹' (proj '' (Metric.ball (c₁ s₁) r ∩ X)) →
      ∃ t, |t - s₂| < δ ∧ c₂ t ∈ X := fun X y hmem => by
    obtain ⟨q, ⟨hqb, hqX⟩, hqp⟩ := hmem
    have h1 : ((0 : ℝ), y) ∈ φ ⁻¹' pSet ![c₂] := by
      rw [hC]
      rfl
    have h2 : φ (0, y) ∈ pSet ![c₂] := h1
    rw [pSet_single] at h2
    obtain ⟨t', ht'⟩ := h2
    have ht'' : proj (c₂ t') = φ (0, y) := ht'
    -- the parameter, brought into one turn round `s₂`
    obtain ⟨k, t₁, ht₁I, ht₁⟩ : ∃ (k : ℤ) (t₁ : ℝ), t₁ ∈ Icc (s₂ - 1 / 2) (s₂ + 1 / 2) ∧
        t' = t₁ + k :=
      ⟨⌊t' - s₂ + 1 / 2⌋, t' - ⌊t' - s₂ + 1 / 2⌋,
        ⟨by linarith [Int.floor_le (t' - s₂ + 1 / 2)],
          by linarith [Int.lt_floor_add_one (t' - s₂ + 1 / 2)]⟩, by ring⟩
    have h3 : q - c₂ t₁ ∈ lattice := by
      have h4 : q - c₂ t' ∈ lattice :=
        (proj_eq_proj_iff (hballoff q hqb) (hoff₂ t')).1 (hqp.trans ht''.symm)
      have h5 : c₂ t' = c₂ t₁ + (k : ℝ) • ((w₂.1 : ℝ), (w₂.2 : ℝ)) := by
        rw [ht₁]
        exact hc₂.apply_add_intCast t₁ k
      have h6 : q - c₂ t₁ = (q - c₂ t') + (k : ℝ) • ((w₂.1 : ℝ), (w₂.2 : ℝ)) := by
        rw [h5]
        abel
      rw [h6, Int.cast_smul_eq_zsmul]
      exact add_mem h4 (zsmul_mem (intCast_mem_lattice w₂) k)
    have h7 : t₁ ∈ Ioo (s₂ - δ₁) (s₂ + δ₁) := by
      by_contra hn
      exact (hball hqb).2 ⟨c₂ t₁, ⟨t₁, ⟨ht₁I, hn⟩, rfl⟩, q - c₂ t₁, h3, by
        change c₂ t₁ + (q - c₂ t₁) = q
        abel⟩
    have h8 : |t₁ - s₂| < δ₁ := by
      rw [abs_lt]
      constructor <;> linarith [h7.1, h7.2]
    have h9 : q - c₂ t₁ = 0 := by
      refine eq_of_mem_lattice_of_dist_lt_one h3 (zero_mem _) ?_
      rw [dist_zero_right, ← dist_eq_norm]
      calc dist q (c₂ t₁) ≤ dist q (c₁ s₁) + dist (c₂ t₁) (c₁ s₁) := dist_triangle_right _ _ _
        _ < 1 / 2 + 1 / 2 :=
          add_lt_add (lt_of_lt_of_le (Metric.mem_ball.1 hqb) hr2) (hcont t₁ h8)
        _ = 1 := by norm_num
    exact ⟨t₁, lt_of_lt_of_le h8 hδ₁δ, by rw [← sub_eq_zero.1 h9]; exact hqX⟩
  -- the two halves of the vertical axis lie over different sides
  obtain ⟨pU, hpU, hpU2, hpUO⟩ := hnear U hU hclU
  obtain ⟨pV, hpV, hpV2, hpVO⟩ := hnear V hV hclV
  have hhalf : ∀ p ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) η, p.2 ≠ 0 →
      p ∈ Ioo (-η) η ×ˢ Ioo (0 : ℝ) η ∨ p ∈ Ioo (-η) η ×ˢ Ioo (-η) (0 : ℝ) := fun p hp hp2 => by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
      max_lt_iff, abs_lt, abs_lt] at hp
    rcases lt_or_gt_of_ne hp2 with h1 | h1
    · exact Or.inr ⟨hp.1, hp.2.1, h1⟩
    · exact Or.inl ⟨hp.1, h1, hp.2.2⟩
  have hyup : ((0 : ℝ), η / 2) ∈ Ioo (-η) η ×ˢ Ioo (0 : ℝ) η :=
    ⟨⟨by linarith, hη⟩, by linarith, by linarith⟩
  have hydown : ((0 : ℝ), -(η / 2)) ∈ Ioo (-η) η ×ˢ Ioo (-η) (0 : ℝ) :=
    ⟨⟨by linarith, hη⟩, by linarith, by linarith⟩
  rcases hupside with hu | hu <;> rcases hdownside with hd | hd
  · exfalso
    rcases hhalf pV hpV hpV2 with h1 | h1
    · exact Set.disjoint_left.1 hOdisj (hu h1) hpVO
    · exact Set.disjoint_left.1 hOdisj (hd h1) hpVO
  · exact ⟨haxis U (η / 2) (hu hyup), haxis V (-(η / 2)) (hd hydown)⟩
  · exact ⟨haxis U (-(η / 2)) (hd hydown), haxis V (η / 2) (hu hyup)⟩
  · exfalso
    rcases hhalf pU hpU hpU2 with h1 | h1
    · exact Set.disjoint_left.1 hOdisj hpUO (hu h1)
    · exact Set.disjoint_left.1 hOdisj hpUO (hd h1)

/-! ### Two curves with closed lifts do not cross once -/

/-- **The two sides of a closed curve of the plane.**  The complement of the image of a
continuous curve of period `1` which is injective modulo its period is the union of two disjoint
open sets, and every point of the curve is in the closure of each of them. -/
theorem exists_sides_of_periodic {c : ℝ → ℝ × ℝ} (hc : Continuous c)
    (hper : Function.Periodic c 1) (hinj : ∀ s s', c s = c s' → ∃ k : ℤ, s' = s + k) :
    ∃ U V : Set (ℝ × ℝ), IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ U ∪ V = (range c)ᶜ ∧
      range c ⊆ closure U ∧ range c ⊆ closure V := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  let e : ℝ × ℝ ≃ₜ ℂ := Complex.equivRealProdCLM.symm.toHomeomorph
  obtain ⟨γ₀, hγ₀⟩ : ∃ γ₀ : ℝ → ℂ, ∀ t, γ₀ t = e (c (t / (2 * Real.pi))) := ⟨_, fun t => rfl⟩
  have hγ₀c : Continuous γ₀ := by
    have h1 : γ₀ = fun t => e (c (t / (2 * Real.pi))) := funext hγ₀
    rw [h1]
    exact e.continuous.comp (hc.comp (continuous_id.div_const _))
  have hγ₀per : Function.Periodic γ₀ (2 * Real.pi) := fun t => by
    rw [hγ₀, hγ₀, add_div, div_self hpi, hper]
  have hγ₀inj : ∀ s t, γ₀ s = γ₀ t → ∃ k : ℤ, s - t = k * (2 * Real.pi) := fun s t h => by
    rw [hγ₀, hγ₀] at h
    obtain ⟨k, hk⟩ := hinj _ _ (e.injective h)
    refine ⟨-k, ?_⟩
    field_simp at hk
    push_cast
    linarith
  have hγc : Continuous (Manifold.circleDescent γ₀) :=
    (Manifold.contMDiff_circleDescent (J := 𝓘(ℝ, ℂ)) (n := 0) (contMDiff_zero_iff.2 hγ₀c)
      hγ₀per).continuous
  have hγinj : Function.Injective (Manifold.circleDescent γ₀) :=
    Manifold.injective_circleDescent hγ₀inj
  have hrange : range (Manifold.circleDescent γ₀) = e '' range c := by
    rw [Manifold.range_circleDescent hγ₀per]
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨c (t / (2 * Real.pi)), mem_range_self _, (hγ₀ t).symm⟩
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      exact ⟨2 * Real.pi * s, by rw [hγ₀, mul_div_cancel_left₀ _ hpi]⟩
  obtain ⟨h1, -, -, h2, -, -, h3, h4, h5, h6⟩ := Jordan.jordan_curve_theorem hγc hγinj
  refine ⟨e ⁻¹' Jordan.inside (range (Manifold.circleDescent γ₀)),
    e ⁻¹' Jordan.outside (range (Manifold.circleDescent γ₀)), h1.preimage e.continuous,
    h2.preimage e.continuous, h3.preimage e, ?_, ?_, ?_⟩
  · rw [← preimage_union, h4, hrange, preimage_compl, e.preimage_image]
  · rw [← e.preimage_closure]
    intro q hq
    have h7 : e q ∈ range (Manifold.circleDescent γ₀) := hrange ▸ mem_image_of_mem e hq
    rw [← h5] at h7
    exact frontier_subset_closure h7
  · rw [← e.preimage_closure]
    intro q hq
    have h7 : e q ∈ range (Manifold.circleDescent γ₀) := hrange ▸ mem_image_of_mem e hq
    rw [← h6] at h7
    exact frontier_subset_closure h7

/-- **Two curves whose lifts close up do not cross once.**  Two simple closed curves of the
punctured torus whose lifts to the plane are closed curves do not cross transversally in exactly
one point: the lift of the second one, off the crossing point, would lie on both sides of the
lift of the first one. -/
theorem not_crossOnce_of_closed {c₁ c₂ : ℝ → ℝ × ℝ} (hc₁ : IsPLoop c₁ 0) (hc₂ : IsPLoop c₂ 0) :
    ¬ Surface.CrossOnce (pSet ![c₁]) (pSet ![c₂]) := by
  intro h
  have hoff₁ := hc₁.2.2.2.1
  have hoff₂ := hc₂.2.2.2.1
  have hper₁ : Function.Periodic c₁ 1 := fun s => by
    rw [hc₁.2.1 s]
    simp
  have hper₂ : Function.Periodic c₂ 1 := fun s => by
    rw [hc₂.2.1 s]
    simp
  have hinj₁ : ∀ s s', c₁ s = c₁ s' → ∃ k : ℤ, s' = s + k := fun s s' h =>
    hc₁.2.2.2.2 s s' (by rw [h, sub_self]; exact zero_mem _)
  -- the crossing point and its lifts
  obtain ⟨φ, -, hinter, -, -⟩ := id h
  have hx₀ : φ (0, 0) ∈ pSet ![c₁] ∩ pSet ![c₂] := by
    rw [hinter]
    exact mem_singleton _
  obtain ⟨s₁, hs₁⟩ : ∃ s₁, proj (c₁ s₁) = φ (0, 0) := by
    have h1 := hx₀.1
    rw [pSet_single] at h1
    exact h1
  obtain ⟨s₂, hs₂⟩ : ∃ s₂, proj (c₂ s₂) = φ (0, 0) := by
    have h1 := hx₀.2
    rw [pSet_single] at h1
    exact h1
  obtain ⟨m, hm⟩ : ∃ m : ℝ × ℝ, m = c₁ s₁ - c₂ s₂ := ⟨_, rfl⟩
  have hmL : m ∈ lattice := by
    rw [hm]
    exact (proj_eq_proj_iff (hoff₁ s₁) (hoff₂ s₂)).1 (hs₁.trans hs₂.symm)
  have hq₀ : c₁ s₁ = c₂ s₂ + m := by
    rw [hm]
    abel
  -- the two sides of the first lift
  obtain ⟨U, V, hU, hV, hUV, hcover, hclU, hclV⟩ :=
    exists_sides_of_periodic hc₁.1.continuous hper₁ hinj₁
  -- the translated second lift meets the first lift only at the lifted crossing point
  have hmeet : ∀ s t, c₁ s = c₂ t + m → ∃ k : ℤ, t = s₂ + k := fun s t h => by
    have h1 : proj (c₁ s) = proj (c₂ t) :=
      (proj_eq_proj_iff (hoff₁ s) (hoff₂ t)).2 (by rw [h, add_sub_cancel_left]; exact hmL)
    have h2 : proj (c₂ t) ∈ pSet ![c₁] ∩ pSet ![c₂] :=
      ⟨by rw [← h1, pSet_single]; exact ⟨s, rfl⟩, by rw [pSet_single]; exact ⟨t, rfl⟩⟩
    rw [hinter, mem_singleton_iff, ← hs₂, proj_eq_proj_iff (hoff₂ t) (hoff₂ s₂)] at h2
    obtain ⟨k, hk⟩ := hc₂.2.2.2.2 t s₂ h2
    exact ⟨-k, by push_cast; linarith⟩
  -- off the crossing point, the translated second lift lies on one side
  have hA : IsPreconnected ((fun t => c₂ t + m) '' Ioo s₂ (s₂ + 1)) :=
    isPreconnected_Ioo.image _ (hc₂.1.continuous.add continuous_const).continuousOn
  have hAsub : (fun t => c₂ t + m) '' Ioo s₂ (s₂ + 1) ⊆ U ∪ V := by
    rw [hcover]
    rintro _ ⟨t, ht, rfl⟩ ⟨s, hs⟩
    obtain ⟨k, hk⟩ := hmeet s t hs
    have h1 : (0 : ℝ) < k := by linarith [ht.1]
    have h2 : (k : ℝ) < 1 := by linarith [ht.2]
    have h3 : (0 : ℤ) < k := by exact_mod_cast h1
    have h4 : k < 1 := by exact_mod_cast h2
    omega
  have hAside := hA.subset_or_subset hU hV hUV hAsub
  -- but it has points on both sides near the crossing point
  have h' : Surface.CrossOnce (pSet ![c₁]) (pSet ![fun s => c₂ s + m]) := by
    rw [pSet_add_lattice hoff₂ hmL]
    exact h
  obtain ⟨⟨t, ht, htU⟩, ⟨t', ht', htV⟩⟩ := exists_mem_of_crossOnce_of_sides hc₁
    (hc₂.add_lattice hmL) h' hq₀ hU hV hUV one_pos (fun q _ hq => by rw [hcover]; exact hq)
    (hclU (mem_range_self s₁)) (hclV (mem_range_self s₁)) (δ := 1 / 2) (by norm_num)
  -- a parameter near `s₂` on a side gives a parameter in one turn with the same point
  have hturn : ∀ X : Set (ℝ × ℝ), X ⊆ (range c₁)ᶜ → ∀ t, |t - s₂| < 1 / 2 → c₂ t + m ∈ X →
      ∃ t₀ ∈ Ioo s₂ (s₂ + 1), c₂ t₀ + m ∈ X := fun X hX t ht htX => by
    rw [abs_lt] at ht
    have hne : t ≠ s₂ := by
      rintro rfl
      exact hX htX ⟨s₁, hq₀⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨t + 1, ⟨by linarith, by linarith⟩, by rw [hper₂ t]; exact htX⟩
    · exact ⟨t, ⟨hgt, by linarith⟩, htX⟩
  have hUc : U ⊆ (range c₁)ᶜ := hcover ▸ subset_union_left
  have hVc : V ⊆ (range c₁)ᶜ := hcover ▸ subset_union_right
  obtain ⟨t₀, ht₀, ht₀U⟩ := hturn U hUc t ht htU
  obtain ⟨t₀', ht₀', ht₀V⟩ := hturn V hVc t' ht' htV
  rcases hAside with h1 | h1
  · exact Set.disjoint_left.1 hUV (h1 ⟨t₀', ht₀', rfl⟩) ht₀V
  · exact Set.disjoint_left.1 hUV ht₀U (h1 ⟨t₀, ht₀, rfl⟩)

/-! ### Curves which cross once -/

/-- If two simple closed curves of the punctured torus cross transversally in exactly one point
and the lift of the first one advances, the advances of their lifts have determinant `±1`. -/
theorem det_eq_one_or_neg_one_of_crossOnce_of_ne_zero {c₁ c₂ : ℝ → ℝ × ℝ} {w₁ w₂ : ℤ × ℤ}
    (hc₁ : IsPLoop c₁ w₁) (hc₂ : IsPLoop c₂ w₂) (hw₁ : w₁ ≠ 0)
    (h : Surface.CrossOnce (pSet ![c₁]) (pSet ![c₂])) :
    w₁.1 * w₂.2 - w₁.2 * w₂.1 = 1 ∨ w₁.1 * w₂.2 - w₁.2 * w₂.1 = -1 := by
  -- straighten the first curve, and lift the image of the second one
  obtain ⟨hcop, G, hG, hG0, himg⟩ := hc₁.exists_family_slopeLoop hw₁
  obtain ⟨K₂, -, hK₂⟩ := hc₂.exists_link
  obtain ⟨c₂', w₂', hc₂', hset⟩ := exists_isPLoop_of_link (K₂.mapDiffeo (G 1))
  rw [Knot.Link.carrier_mapDiffeo, hK₂] at hset
  have hcross : Surface.CrossOnce (pSet ![slopeLoop w₁]) (pSet ![c₂']) := by
    rw [← himg, hset]
    exact h.image (G 1).toHomeomorph.isOpenEmbedding
  have hdet := det_eq_one_or_neg_one_of_crossOnce_slopeLoop hcop hc₂' hcross
  -- the advances of the second curve and of its image are proportional
  obtain ⟨σ, hσ⟩ := exists_equiv_of_homotopic_id (isPMulti_single hc₂) (isPMulti_single hc₂')
    (w := fun _ => w₂) (w' := fun _ => w₂') (fun i => by rwa [Matrix.cons_val_fin_one])
    (fun i => by rwa [Matrix.cons_val_fin_one]) (G 1).toHomeomorph
    (homotopic_id_of_smooth_family hG hG0) hset.symm
  have hpar : w₂.1 * w₂'.2 - w₂.2 * w₂'.1 = 0 := by
    have h1 := (hσ 0 (-w₂.2, w₂.1)).1 (by ring)
    linarith
  have hw₂ : w₂ ≠ 0 := by
    rintro rfl
    have h1 := (hσ 0 (1, 0)).1 (by simp)
    have h2 := (hσ 0 (0, 1)).1 (by simp)
    simp only [one_mul, zero_mul, add_zero, zero_add] at h1 h2
    rw [h1, h2] at hdet
    simp at hdet
  obtain ⟨a, e, hae⟩ := hc₂.isCoprime_of_ne_zero hw₂
  have h1 : w₂'.1 = (a * w₂'.1 + e * w₂'.2) * w₂.1 := by
    linear_combination (-w₂'.1) * hae - e * hpar
  have h2 : w₂'.2 = (a * w₂'.1 + e * w₂'.2) * w₂.2 := by
    linear_combination (-w₂'.2) * hae + a * hpar
  have h3 : w₁.1 * w₂'.2 - w₁.2 * w₂'.1 =
      (w₁.1 * w₂.2 - w₁.2 * w₂.1) * (a * w₂'.1 + e * w₂'.2) := by
    linear_combination w₁.1 * h2 - w₁.2 * h1
  rw [h3] at hdet
  rcases hdet with hdet | hdet
  · exact Int.eq_one_or_neg_one_of_mul_eq_one hdet
  · exact Int.eq_one_or_neg_one_of_mul_eq_neg_one hdet

/-- **Curves which cross once have advances of determinant `±1`.**  If two simple closed curves
of the once-punctured torus cross transversally in exactly one point, the vectors `w₁`, `w₂` by
which their lifts to the plane advance in one turn satisfy `det (w₁, w₂) = ±1`. -/
theorem det_eq_one_or_neg_one_of_crossOnce {c₁ c₂ : ℝ → ℝ × ℝ} {w₁ w₂ : ℤ × ℤ}
    (hc₁ : IsPLoop c₁ w₁) (hc₂ : IsPLoop c₂ w₂)
    (h : Surface.CrossOnce (pSet ![c₁]) (pSet ![c₂])) :
    w₁.1 * w₂.2 - w₁.2 * w₂.1 = 1 ∨ w₁.1 * w₂.2 - w₁.2 * w₂.1 = -1 := by
  by_cases hw₁ : w₁ = 0
  · by_cases hw₂ : w₂ = 0
    · subst hw₁ hw₂
      exact absurd h (not_crossOnce_of_closed hc₁ hc₂)
    · rcases det_eq_one_or_neg_one_of_crossOnce_of_ne_zero hc₂ hc₁ hw₂ h.symm
        with h1 | h1
      · right
        linarith
      · left
        linarith
  · exact det_eq_one_or_neg_one_of_crossOnce_of_ne_zero hc₁ hc₂ hw₁ h


/-- **The coincidences of the lifts of two curves which cross once.**  If two simple closed
curves of the punctured torus cross once, the pairs of parameters at which their lifts differ by
a lattice vector are the integer translates of one pair. -/
theorem exists_coincidence_of_crossOnce {c₁ c₂ : ℝ → ℝ × ℝ} {w₁ w₂ : ℤ × ℤ}
    (hc₁ : IsPLoop c₁ w₁) (hc₂ : IsPLoop c₂ w₂)
    (h : Surface.CrossOnce (pSet ![c₁]) (pSet ![c₂])) :
    ∃ s₁ s₂ : ℝ, c₁ s₁ - c₂ s₂ ∈ lattice ∧ ∀ s t, c₁ s - c₂ t ∈ lattice →
      (∃ j : ℤ, s = s₁ + j) ∧ ∃ k : ℤ, t = s₂ + k := by
  obtain ⟨φ, -, hinter, -, -⟩ := h
  have hoff₁ := hc₁.2.2.2.1
  have hoff₂ := hc₂.2.2.2.1
  have hx₀ : φ (0, 0) ∈ pSet ![c₁] ∩ pSet ![c₂] := by
    rw [hinter]
    exact mem_singleton _
  obtain ⟨s₁, hs₁⟩ : ∃ s₁, proj (c₁ s₁) = φ (0, 0) := by
    have h1 := hx₀.1
    rw [pSet_single] at h1
    exact h1
  obtain ⟨s₂, hs₂⟩ : ∃ s₂, proj (c₂ s₂) = φ (0, 0) := by
    have h1 := hx₀.2
    rw [pSet_single] at h1
    exact h1
  refine ⟨s₁, s₂, (proj_eq_proj_iff (hoff₁ s₁) (hoff₂ s₂)).1 (hs₁.trans hs₂.symm),
    fun s t hst => ?_⟩
  have h1 : proj (c₁ s) = proj (c₂ t) := (proj_eq_proj_iff (hoff₁ s) (hoff₂ t)).2 hst
  have h2 : proj (c₁ s) ∈ pSet ![c₁] ∩ pSet ![c₂] :=
    ⟨by rw [pSet_single]; exact ⟨s, rfl⟩, by rw [h1, pSet_single]; exact ⟨t, rfl⟩⟩
  rw [hinter, mem_singleton_iff] at h2
  have h3 : proj (c₂ t) = φ (0, 0) := h1 ▸ h2
  rw [← hs₁, proj_eq_proj_iff (hoff₁ s) (hoff₁ s₁)] at h2
  rw [← hs₂, proj_eq_proj_iff (hoff₂ t) (hoff₂ s₂)] at h3
  obtain ⟨j, hj⟩ := hc₁.2.2.2.2 s s₁ h2
  obtain ⟨k, hk⟩ := hc₂.2.2.2.2 t s₂ h3
  exact ⟨⟨-j, by push_cast; linarith⟩, ⟨-k, by push_cast; linarith⟩⟩

end Skein.Punctured
