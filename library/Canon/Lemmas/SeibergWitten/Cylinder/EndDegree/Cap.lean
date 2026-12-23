/-
The degree of the field which caps the turned ends.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.AdaptedData.Coordinates
import Canon.Lemmas.SeibergWitten.Cylinder.AdaptedData.EndExtension
import Canon.Lemmas.SeibergWitten.Cylinder.EndDegree.Coordinates
import Canon.Lemmas.SeibergWitten.Cylinder.EndDegree.Horizontal
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Classes

/-!
# Caps on turned ends

In a frame which on each end is the coordinate frame turned by a linear angle, the first
coordinate field has as direction the turned horizontal unit vector.  The cap is that vector far
out, the vertical one behind the ends, and on a collar the meridian between.  Its pull-back of
the area form is supported in the collars, where against the form of a map to the circle it is an
exact derivative across, so the pairing is the sum over the ends of the determinants of the
periods of the angle and of the map.

## Main definitions

* `SeibergWitten.Cylinder.capVector`: the cap.

## Main results

* `SeibergWitten.Cylinder.exists_capField`: the field of unit vectors.
* `SeibergWitten.Cylinder.integral_sum_mul_areaComponent_cap`: the pairing.
-/

open scoped Manifold ContDiff Topology Matrix Real
open Set Filter Function Manifold Matrix MeasureTheory CircleLattice

noncomputable section

namespace SeibergWitten.Cylinder

/-- The height of the cap at the coordinate `t` across. -/
def capHeight (t : ℝ) : ℝ :=
  Real.cos (π / 2 * Real.smoothTransition (4 * t))

/-- The radius of the cap at the coordinate `t` across. -/
def capRadius (t : ℝ) : ℝ :=
  Real.sin (π / 2 * Real.smoothTransition (4 * t))

/-- **The cap**: vertical for `t ≤ 0` and the horizontal vector of angle `s` for `1 / 4 ≤ t`. -/
def capVector (s t : ℝ) : Fin 3 → ℝ :=
  ![capRadius t * Real.cos s, capRadius t * Real.sin s, capHeight t]

theorem contDiff_capHeight : ContDiff ℝ ∞ capHeight :=
  Real.contDiff_cos.comp (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)))

theorem contDiff_capRadius : ContDiff ℝ ∞ capRadius :=
  Real.contDiff_sin.comp (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)))

theorem capVector_dotProduct_self (s t : ℝ) : capVector s t ⬝ᵥ capVector s t = 1 := by
  simp [capVector, capRadius, capHeight, dotProduct, Fin.sum_univ_three]
  linear_combination Real.sin (π / 2 * Real.smoothTransition (4 * t)) ^ 2 *
    Real.cos_sq_add_sin_sq s + Real.cos_sq_add_sin_sq (π / 2 * Real.smoothTransition (4 * t))

theorem capVector_of_nonpos (s : ℝ) {t : ℝ} (ht : t ≤ 0) : capVector s t = Pi.single 2 1 := by
  funext i
  fin_cases i <;> simp [capVector, capRadius, capHeight,
    Real.smoothTransition.zero_of_nonpos (show 4 * t ≤ 0 by linarith)]

theorem capVector_two_of_le (s : ℝ) {t : ℝ} (ht : 1 / 4 ≤ t) : capVector s t 2 = 0 := by
  simp [capVector, capHeight, Real.smoothTransition.one_of_one_le (show 1 ≤ 4 * t by linarith)]

theorem deriv_capHeight_of_lt {t : ℝ} (ht : 1 / 4 < t) : deriv capHeight t = 0 := by
  rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)), deriv_const]
  filter_upwards [lt_mem_nhds ht] with z hz
  simp [capHeight, Real.smoothTransition.one_of_one_le (show 1 ≤ 4 * z by linarith)]

/-- The cap in periodic coordinates. -/
theorem contDiff_capVector (φ : (Fin 3 → ℝ) →L[ℝ] ℝ) :
    ContDiff ℝ ∞ fun y : Fin 3 → ℝ => capVector (φ y) (y 2) := by
  have hR : ContDiff ℝ ∞ fun y : Fin 3 → ℝ => capRadius (y 2) :=
    contDiff_capRadius.comp (contDiff_apply ℝ ℝ 2)
  refine contDiff_pi.2 fun i => ?_
  fin_cases i <;> simp [capVector]
  · exact hR.mul (Real.contDiff_cos.comp φ.contDiff)
  · exact hR.mul (Real.contDiff_sin.comp φ.contDiff)
  · exact contDiff_capHeight.comp (contDiff_apply ℝ ℝ 2)

/-- The area which the cap spans is the derivative of the height. -/
theorem capVector_triple (φ : (Fin 3 → ℝ) →L[ℝ] ℝ) (y u v : Fin 3 → ℝ) :
    capVector (φ y) (y 2) ⬝ᵥ (fderiv ℝ (fun z => capVector (φ z) (z 2)) y u ⨯₃
        fderiv ℝ (fun z => capVector (φ z) (z 2)) y v) =
      deriv capHeight (y 2) * (φ u * v 2 - φ v * u 2) := by
  set a := π / 2 * Real.smoothTransition (4 * y 2) with ha
  set a' := deriv (fun t => π / 2 * Real.smoothTransition (4 * t)) (y 2) with ha'
  have hA : HasDerivAt (fun t => π / 2 * Real.smoothTransition (4 * t)) a' (y 2) :=
    ((contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_const.mul
      contDiff_id))).differentiable (n := (⊤ : ℕ∞)) (by simp) (y 2)).hasDerivAt
  have hw : deriv capHeight (y 2) = -Real.sin a * a' := hA.cos.deriv
  have h2 : HasFDerivAt (fun z : Fin 3 → ℝ => z 2)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) y := hasFDerivAt_apply 2 y
  have hφ : HasFDerivAt (fun z => φ z) φ y := φ.hasFDerivAt
  have hr : HasFDerivAt (fun z : Fin 3 → ℝ => capRadius (z 2))
      ((Real.cos a * a') • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) y :=
    HasDerivAt.comp_hasFDerivAt (h₂ := capRadius) y hA.sin h2
  have hh : HasFDerivAt (fun z : Fin 3 → ℝ => capHeight (z 2))
      ((-Real.sin a * a') • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) y :=
    HasDerivAt.comp_hasFDerivAt (h₂ := capHeight) y hA.cos h2
  have hd : ∀ w : Fin 3 → ℝ, fderiv ℝ (fun z => capVector (φ z) (z 2)) y w =
      ![Real.cos a * a' * w 2 * Real.cos (φ y) - Real.sin a * Real.sin (φ y) * φ w,
        Real.cos a * a' * w 2 * Real.sin (φ y) + Real.sin a * Real.cos (φ y) * φ w,
        -Real.sin a * a' * w 2] := fun w => by
    funext i
    refine (DFunLike.congr_fun (fderiv_apply
      ((contDiff_capVector φ).differentiable (by simp) y) i) w).symm.trans ?_
    fin_cases i
    · have h : HasFDerivAt (fun z => capRadius (z 2) * Real.cos (φ z)) _ y := hr.mul hφ.cos
      show fderiv ℝ (fun z => capRadius (z 2) * Real.cos (φ z)) y w = _
      rw [h.fderiv]
      simp [capRadius, ← ha]
      ring
    · have h : HasFDerivAt (fun z => capRadius (z 2) * Real.sin (φ z)) _ y := hr.mul hφ.sin
      show fderiv ℝ (fun z => capRadius (z 2) * Real.sin (φ z)) y w = _
      rw [h.fderiv]
      simp [capRadius, ← ha]
      ring
    · show fderiv ℝ (fun z => capHeight (z 2)) y w = _
      rw [hh.fderiv]
      simp
  rw [hd u, hd v, hw]
  simp [capVector, capRadius, capHeight, ← ha, dotProduct, Fin.sum_univ_three, cross_apply]
  linear_combination -(a' * Real.sin a * (φ u * v 2 - φ v * u 2)) *
    ((Real.sin a ^ 2 + Real.cos a ^ 2) * Real.cos_sq_add_sin_sq (φ y) + Real.cos_sq_add_sin_sq a)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {ι : Type*} [Finite ι] {Φ : ι → (Fin 3 → ℝ) → M} {L : ι → AddSubgroup (Fin 3 → ℝ)}
  {φ : ι → (Fin 3 → ℝ) →L[ℝ] ℝ}

omit [T2Space M] in
/-- **The field which caps the turned ends**: the cap on each end and vertical behind them. -/
theorem exists_capField (hΦ : ∀ i ℓ, IsTorusCollar I (Φ i) (L i) ℓ)
    (hdisj : Pairwise fun i j => Disjoint (range (Φ i)) (range (Φ j)))
    (hclosed : ∀ i, IsClosed (Φ i '' {y | 0 ≤ y 2}))
    (hφL : ∀ i, ∀ l ∈ L i, ∃ n : ℤ, φ i l = n * (2 * π)) :
    ∃ n : M → Fin 3 → ℝ, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n ∧ (∀ x, n x ⬝ᵥ n x = 1) ∧
      (∀ i y, n (Φ i y) = capVector (φ i y) (y 2)) ∧
      ∀ x, (∀ i, x ∉ Φ i '' {y | 0 ≤ y 2}) → n x = Pi.single 2 1 := by
  obtain ⟨n, hn, hin, hout⟩ := exists_extension_ends hΦ hdisj hclosed
    (d := fun _ => (Pi.single 2 1 : Fin 3 → ℝ)) contMDiff_const
    (f := fun i y => capVector (φ i y) (y 2))
    (fun i y l hl => by
      obtain ⟨k, hk⟩ := hφL i l hl
      simp [capVector, hk, (hΦ i 1).horizontal l hl, Real.cos_add_int_mul_two_pi,
        Real.sin_add_int_mul_two_pi])
    (fun i => contDiff_capVector (φ i)) (fun i y hy => capVector_of_nonpos _ hy.le)
  refine ⟨n, hn, fun x => ?_, hin, hout⟩
  by_cases h : ∃ i y, Φ i y = x
  · obtain ⟨i, y, rfl⟩ := h
    rw [hin, capVector_dotProduct_self]
  · rw [hout x fun i ⟨y, _, hy⟩ => h ⟨i, y, hy⟩]
    simp

variable [MeasurableSpace M] [BorelSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- **The pairing of the cap.**  For a map to the circle whose angle in the coordinates of each
end is `F` and grows by `m a` along the period `b a`, the pairing with the cap is the sum over the
ends of the determinants of the periods of the turning angle and of `F`. -/
theorem integral_sum_mul_areaComponent_cap [Fintype ι]
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hΦ : ∀ i ℓ, IsTorusCollar I (Φ i) (L i) ℓ)
    (hdisj : Pairwise fun i j => Disjoint (range (Φ i)) (range (Φ j)))
    (hclosed : ∀ i, IsClosed (Φ i '' {y | 0 ≤ y 2}))
    (hφ2 : ∀ i, φ i (Pi.single 2 1) = 0) (hφL : ∀ i, ∀ l ∈ L i, ∃ n : ℤ, φ i l = n * (2 * π))
    (hframe : ∀ i, ∀ y : Fin 3 → ℝ, -(1 / 2) < y 2 → ∀ j, (e j (Φ i y) : EuclideanSpace ℝ (Fin 3)) =
      ∑ k, axisRotation (φ i y) j k •
        (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I (Φ i) y (Pi.single k 1) : EuclideanSpace ℝ (Fin 3)))
    {b : ι → Fin 2 → Fin 3 → ℝ} (hb : ∀ i, 0 < b i 0 0 * b i 1 1 - b i 0 1 * b i 1 0)
    (hL : ∀ i l, l ∈ L i ↔ ∃ n : Fin 2 → ℤ, l = (n 0 : ℝ) • b i 0 + (n 1 : ℝ) • b i 1)
    {θ : M → ℂ} (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) {F : ι → (Fin 3 → ℝ) → ℝ}
    (hF : ∀ i, ContDiff ℝ ∞ (F i)) (hθF : ∀ i y, θ (Φ i y) = turn (F i y)) {m : ι → Fin 2 → ℝ}
    (hm : ∀ i a y, F i (y + b i a) = F i y + m i a) {n : M → Fin 3 → ℝ}
    (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hncap : ∀ i y, n (Φ i y) = capVector (φ i y) (y 2))
    (hnout : ∀ x, (∀ i, x ∉ Φ i '' {y | 0 ≤ y 2}) → n x = Pi.single 2 1) :
    ∫ x, ∑ k, angularForm I θ x (fun _ => e k x) * areaComponent e n (k + 1) (k + 2) x
        ∂frameVolume e =
      ∑ i, (φ i (b i 0) * m i 1 - φ i (b i 1) * m i 0) := by
  classical
  set G : M → ℝ := fun x =>
    ∑ k, angularForm I θ x (fun _ => e k x) * areaComponent e n (k + 1) (k + 2) x with hG
  have hGc : Continuous G := continuous_finsetSum _ fun k _ =>
    (contMDiff_angularForm_frame he hθ k).continuous.mul
      (contMDiff_areaComponent he hn _ _).continuous
  have hsm : ∀ i y, ContMDiffAt 𝓘(ℝ, Fin 3 → ℝ) I ∞ (Φ i) y := fun i => contMDiffAt_end (hΦ i)
  -- the pairing in coordinates
  have hpt : ∀ i, ∀ y : Fin 3 → ℝ, -(1 / 2) < y 2 → G (Φ i y) = deriv capHeight (y 2) *
      (fderiv ℝ (F i) y (Pi.single 0 1) * φ i (Pi.single 1 1) -
        fderiv ℝ (F i) y (Pi.single 1 1) * φ i (Pi.single 0 1)) := by
    intro i y hy
    set R := axisRotation (φ i y) with hR
    set D : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) I (Φ i) y with hD
    have hej : ∀ j, (e j (Φ i y) : EuclideanSpace ℝ (Fin 3)) = D (R j) := fun j => by
      rw [pi_eq_sum_univ' (R j), map_sum]
      simp only [map_smul]
      exact hframe i y hy j
    have hη : ∀ j, angularForm I θ (Φ i y) (fun _ => e j (Φ i y)) = fderiv ℝ (F i) y (R j) := by
      intro j
      have e1 := angularForm_comp_mfderiv (hθ.mdifferentiableAt (by simp))
        ((hsm i y).mdifferentiableAt (by simp)) (R j : Fin 3 → ℝ)
      rw [show θ ∘ Φ i = fun z => turn (F i z) from funext (hθF i)] at e1
      have e2 := Manifold.angularForm_exp_apply 𝓘(ℝ, Fin 3 → ℝ) (g := F i) (x := y)
        ((hF i).contMDiff.mdifferentiableAt (by simp)) ![(R j : Fin 3 → ℝ)]
      rw [mfderiv_eq_fderiv] at e2
      refine Eq.trans ?_ (e1.trans e2)
      congr 1
      funext z
      fin_cases z
      exact hej j
    have hd : ∀ j, frameDeriv e j n (Φ i y) =
        fderiv ℝ (fun z => capVector (φ i z) (z 2)) y (R j) := by
      intro j
      have hc := mfderiv_comp y (hn.mdifferentiableAt (by simp))
        ((hsm i y).mdifferentiableAt (by simp))
      rw [show n ∘ Φ i = fun z => capVector (φ i z) (z 2) from funext (hncap i),
        mfderiv_eq_fderiv] at hc
      refine Eq.trans ?_ (DFunLike.congr_fun hc (R j : Fin 3 → ℝ)).symm
      exact congrArg (mfderiv I 𝓘(ℝ, Fin 3 → ℝ) n (Φ i y)) (hej j)
    have hlin : ∀ (l : (Fin 3 → ℝ) →L[ℝ] ℝ) (j : Fin 3), l (R j) =
        R j 0 * l (Pi.single 0 1) + R j 1 * l (Pi.single 1 1) + R j 2 * l (Pi.single 2 1) :=
      fun l j => by
        conv_lhs => rw [pi_eq_sum_univ' (R j)]
        simp [Fin.sum_univ_three]
    simp only [hG, areaComponent, hη, hd, hncap i y, capVector_triple]
    rw [Fin.sum_univ_three, show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
      show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
    simp only [hlin, hφ2 i]
    simp [hR, axisRotation_eq]
    linear_combination deriv capHeight (y 2) *
      (fderiv ℝ (F i) y (Pi.single 0 1) * φ i (Pi.single 1 1) -
        fderiv ℝ (F i) y (Pi.single 1 1) * φ i (Pi.single 0 1)) *
      Real.cos_sq_add_sin_sq (φ i y)
  -- it is supported in the collars
  have hsupp : ∀ x, (∀ i, x ∉ Φ i '' {y | 0 ≤ y 2 ∧ y 2 ≤ 1 / 4}) → G x = 0 := by
    intro x hx
    by_cases h : ∃ i y, 0 ≤ y 2 ∧ Φ i y = x
    · obtain ⟨i, y, hy, rfl⟩ := h
      have hlt : 1 / 4 < y 2 := not_le.1 fun hle => hx i ⟨y, ⟨hy, hle⟩, rfl⟩
      rw [hpt i y (by linarith), deriv_capHeight_of_lt hlt, zero_mul]
    · push Not at h
      have hev : ∀ᶠ z in 𝓝 x, n z = Pi.single 2 1 := by
        filter_upwards [eventually_all.2 fun i => (hclosed i).isOpen_compl.mem_nhds
          fun ⟨y, hy, hyx⟩ => h i y hy hyx] with z hz using hnout z hz
      have hd : ∀ j, frameDeriv e j n x = 0 := fun j => by
        unfold frameDeriv
        rw [Filter.EventuallyEq.mfderiv_eq (hev : n =ᶠ[𝓝 x] fun _ => _), mfderiv_const]
        rfl
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [areaComponent, hd]
  -- fundamental boxes
  have hbz : ∀ i a, b i a 2 = 0 := fun i a => (hΦ i 0).horizontal _ ((hL i _).2
    ⟨Pi.single a 1, by fin_cases a <;> simp⟩)
  choose T hT0 hT1 hT2 hTy hTdet using fun i =>
    exists_planeEquiv (b i 0) (b i 1) (hbz i 0) (hbz i 1) (hb i).ne'
  have hTexp : ∀ i z, T i z = z 0 • b i 0 + z 1 • b i 1 + z 2 • Pi.single 2 1 := fun i z => by
    conv_lhs => rw [pi_eq_sum_univ' z]
    simp [Fin.sum_univ_three, hT0, hT1, hT2]
  set s : ι → Set (Fin 3 → ℝ) := fun i => T i '' cube 3 with hs
  have hsmeas : ∀ i, MeasurableSet (s i) := fun i =>
    (T i).toHomeomorph.measurableEmbedding.measurableSet_image.2 (measurableSet_cube 3)
  have hsO : ∀ i, s i ⊆ {y | -(1 / 2) < y 2} := by
    rintro i _ ⟨z, hz, rfl⟩
    show -(1 / 2) < T i z 2
    rw [hTy]
    linarith [(hz 2 (mem_univ _)).1]
  have hper : ∀ i y, ∀ l ∈ L i, Φ i (y + l) = Φ i y := fun i y l hl =>
    (hΦ i _).apply_add hl (mem_slab_abs_add_one y)
  have hinj : ∀ i, InjOn (Φ i) (s i) := by
    rintro i _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ h
    obtain ⟨k, hk⟩ := (hL i _).1 (sub_mem_periods (hΦ i) h)
    rw [← map_sub] at hk
    have hd : z' - z = ![(k 0 : ℝ), k 1, 0] := (T i).injective (by rw [hk, hTexp]; simp)
    have hint : ∀ (a : Fin 3) (c : ℤ), z' a - z a = c → z' a = z a := fun a c hc => by
      have h1 := hz a (mem_univ _)
      have h2 := hz' a (mem_univ _)
      have : |(c : ℝ)| < 1 := by
        rw [← hc, abs_lt]
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      rw [← Int.cast_abs] at this
      have hc0 : c = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast this)
      rw [hc0] at hc
      simpa [sub_eq_zero] using hc
    refine congrArg (T i) (funext fun a => (hint a (![k 0, k 1, 0] a) ?_).symm)
    have := congrFun hd a
    fin_cases a <;> simpa using this
  have hcover : ∀ i, Φ i '' {y | 0 ≤ y 2 ∧ y 2 ≤ 1 / 4} ⊆ Φ i '' s i := by
    rintro i _ ⟨y, hy, rfl⟩
    set z := (T i).symm y with hz
    have hz2 : z 2 = y 2 := by
      conv_rhs => rw [← (T i).apply_symm_apply y, hTy]
    refine ⟨T i ![Int.fract (z 0), Int.fract (z 1), z 2], ⟨_, fun a _ => ?_, rfl⟩, ?_⟩
    · fin_cases a
      · exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      · exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      · exact ⟨hz2.symm ▸ hy.1, hz2.symm ▸ lt_of_le_of_lt hy.2 (by norm_num)⟩
    · have hl : (-⌊z 0⌋ : ℝ) • b i 0 + (-⌊z 1⌋ : ℝ) • b i 1 ∈ L i :=
        (hL i _).2 ⟨![-⌊z 0⌋, -⌊z 1⌋], by simp⟩
      rw [← hper i y _ hl]
      congr 1
      conv_rhs => rw [← (T i).apply_symm_apply y, ← hz, hTexp]
      rw [hTexp]
      simp [← Int.self_sub_floor, sub_smul]
      abel
  have := isLocallyFiniteMeasure_frameVolume he
  have hint : ∀ i, IntegrableOn G (Φ i '' s i) (frameVolume e) := fun i => by
    refine (hGc.continuousOn.integrableOn_compact
      (((isCompact_univ_pi fun _ : Fin 3 => isCompact_Icc (a := (0 : ℝ)) (b := 1)).image
        (T i).continuous).image (continuous_iff_continuousAt.2 fun y =>
          (hsm i y).continuousAt))).mono_set ?_
    exact image_mono (image_mono (pi_mono fun _ _ => Ico_subset_Icc_self))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ⋃ i, Φ i '' s i)
    fun x hx => hsupp x fun i hi => hx (mem_iUnion.2 ⟨i, hcover i hi⟩),
    integral_iUnion_fintype (fun i => (hsmeas i).image_of_continuousOn_injOn
      (fun y _ => (hsm i y).continuousAt.continuousWithinAt) (hinj i))
      (fun i j hij => (hdisj hij).mono (image_subset_range _ _) (image_subset_range _ _)) hint]
  refine Finset.sum_congr rfl fun i _ => ?_
  -- one box
  let A : M → Matrix (Fin 3) (Fin 3) ℝ := fun x =>
    if h : ∃ y, Φ i y = x then (axisRotation (φ i h.choose))ᵀ else 1
  have hAy : ∀ y, A (Φ i y) = (axisRotation (φ i y))ᵀ := fun y => by
    have h : ∃ z, Φ i z = Φ i y := ⟨y, rfl⟩
    obtain ⟨k, hk⟩ := hφL i _ (sub_mem_periods (hΦ i) h.choose_spec)
    simp only [A, dif_pos h]
    rw [map_sub, sub_eq_iff_eq_add] at hk
    rw [hk, add_comm, axisRotation_add_int_mul_two_pi]
  have hAdet : ∀ x, |(A x).det| = 1 := fun x => by
    by_cases h : ∃ y, Φ i y = x
    · obtain ⟨y, rfl⟩ := h
      simp [hAy, axisRotation_eq, Matrix.det_fin_three, ← sq]
    · simp [A, dif_neg h]
  have hcoord : ∀ y ∈ {y : Fin 3 → ℝ | -(1 / 2) < y 2}, ∀ a,
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) I (Φ i) y (Pi.single a 1) =
        ∑ j, A (Φ i y) a j • e j (Φ i y) := by
    intro y hy a
    rw [hAy]
    set D : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) I (Φ i) y
    have hx := Real.cos_sq_add_sin_sq (φ i y)
    have key : ∀ (v : Fin 3 → EuclideanSpace ℝ (Fin 3)) (a : Fin 3), v a =
        ∑ j, axisRotation (φ i y) j a • ∑ k, axisRotation (φ i y) j k • v k := fun v a => by
      simp only [Fin.sum_univ_three, axisRotation_eq]
      fin_cases a <;> simp [smul_add, smul_smul]
      · match_scalars <;> first | ring1 | linear_combination -hx
      · match_scalars <;> first | ring1 | linear_combination -hx
    have h1 : D (Pi.single a 1) = ∑ j, axisRotation (φ i y) j a •
        (e j (Φ i y) : EuclideanSpace ℝ (Fin 3)) :=
      (key (fun k => D (Pi.single k 1)) a).trans (Finset.sum_congr rfl fun j _ =>
        congrArg (fun v : EuclideanSpace ℝ (Fin 3) => axisRotation (φ i y) j a • v)
          (hframe i y hy j).symm)
    exact h1
  rw [Manifold.setIntegral_image_of_coordinateMap he
      (isOpen_Ioi.preimage (continuous_apply 2)) (fun y _ => (hsm i y).mdifferentiableAt (by simp))
      hAdet hcoord (hsmeas i) (hsO i) (hinj i) hGc.aestronglyMeasurable,
    hs, integral_image_eq_integral_abs_det_fderiv_smul volume (measurableSet_cube 3)
      (fun z _ => ((T i).hasFDerivAt (x := z)).hasFDerivWithinAt) (T i).injective.injOn]
  set F' : (Fin 3 → ℝ) → ℝ := fun z => F i (T i z) with hF'def
  have hF' : ContDiff ℝ ∞ F' := (hF i).comp (T i).contDiff
  have hF'd : ∀ z u, fderiv ℝ F' z u = fderiv ℝ (F i) (T i z) (T i u) := fun z u => by
    have h : HasFDerivAt F' ((fderiv ℝ (F i) (T i z)).comp (T i : (Fin 3 → ℝ) →L[ℝ] _)) z :=
      (((hF i).differentiable (by simp)) (T i z)).hasFDerivAt.comp z (T i).hasFDerivAt
    rw [h.fderiv]
    rfl
  have hval : ∀ z ∈ cube 3,
      |(T i : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)).det| • G (Φ i (T i z)) =
        fderiv ℝ F' z (Pi.single 0 1) * deriv capHeight (z 2) * φ i (b i 1) -
          fderiv ℝ F' z (Pi.single 1 1) * deriv capHeight (z 2) * φ i (b i 0) := by
    intro z hz
    have hexp : ∀ (l : (Fin 3 → ℝ) →L[ℝ] ℝ) (a : Fin 2), l (b i a) =
        b i a 0 * l (Pi.single 0 1) + b i a 1 * l (Pi.single 1 1) := fun l a => by
      conv_lhs => rw [pi_eq_sum_univ' (b i a)]
      simp [Fin.sum_univ_three, hbz]
    rw [hpt i _ (hsO i (mem_image_of_mem _ hz)), hTy, hF'd, hF'd, hT0, hT1, hexp, hexp, hexp, hexp,
      show (T i : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)).det = _ from hTdet i, abs_of_pos (hb i),
      smul_eq_mul]
    ring
  rw [setIntegral_congr_fun (measurableSet_cube 3) hval]
  have hmF : ∀ a : Fin 3, ∀ c : Fin 2, T i (Pi.single a 1) = b i c →
      ∀ z, F' (z + Pi.single a 1) = F' z + m i c := fun a c h z => by
    simp only [hF'def, map_add, h, hm]
  have hcw : Continuous (deriv capHeight) := contDiff_capHeight.continuous_deriv (by simp)
  have hFint : ∀ (a : Fin 3) (c : ℝ), IntegrableOn
      (fun z => fderiv ℝ F' z (Pi.single a 1) * deriv capHeight (z 2) * c) (cube 3) := fun a c =>
    (((((hF'.continuous_fderiv (by simp)).clm_apply continuous_const).mul
      (hcw.comp (continuous_apply 2))).mul continuous_const).continuousOn.integrableOn_compact
        (isCompact_univ_pi fun _ : Fin 3 => isCompact_Icc (a := (0 : ℝ)) (b := 1))).mono_set
      (pi_mono fun _ _ => Ico_subset_Icc_self)
  have hw : ∫ t in (0)..1, deriv capHeight t = -1 := by
    rw [intervalIntegral.integral_deriv_eq_sub
      (fun t _ => (contDiff_capHeight.differentiable (by simp)) t) (hcw.intervalIntegrable _ _)]
    simp [capHeight, Real.smoothTransition.one_of_one_le, Real.smoothTransition.zero]
  rw [integral_sub (hFint 0 _) (hFint 1 _), integral_mul_const, integral_mul_const,
    setIntegral_cube_fderiv_mul hF' hcw (by decide) (hmF 0 0 (hT0 i)),
    setIntegral_cube_fderiv_mul hF' hcw (by decide) (hmF 1 1 (hT1 i)), hw]
  ring

end SeibergWitten.Cylinder

end
