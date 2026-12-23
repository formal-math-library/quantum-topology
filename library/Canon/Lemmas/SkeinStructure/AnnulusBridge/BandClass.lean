/-
The class over a plane region of a family of bands in space.
-/
import Canon.Lemmas.SkeinStructure.AnnulusBridge.CurveClass
import Canon.Lemmas.Homfly.Writhe.Normal
import Canon.Lemmas.Skein.CableInvariance
import Canon.Lemmas.Topology.SelfLinkingOrder.Determinant
import Canon.Lemmas.Knot.FramedTwist
import Canon.Skein.FramedSkeinModule

/-!
# The class of a family of bands

A family of bands in the thickening of a plane region `F` gives the framed link of its centre
lines with the fields across the bands.  Every level `|t| ≤ 1` and every field transverse to the
bands gives the same class, so the class does not see the exchange of the edges and is unchanged
by isotopies of bands.

## Main definitions and results

* `SkeinStructure.BandBridge.bandClass F b h`: the class.
* `SkeinStructure.BandBridge.bandClass_eq_level`, `bandClass_eq_of_transverse`: other levels and
  transverse fields.
* `SkeinStructure.BandBridge.bandClass_eq_of_bandIsotopy`: invariance under isotopy.
-/

noncomputable section

namespace SkeinStructure.BandBridge

open Set Function Homfly Homfly.Writhe Skein SelfLinkingOrder
open Knot (cross contDiff_cross)
open scoped ContDiff Manifold

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {m n : ℕ} {F : Set ℂ}

/-- The bands lie in the thickened interior of `F`. -/
def IsBandsIn (F : Set ℂ) (b : Fin n → ℝ × ℝ → R3) : Prop :=
  IsBandFamily (𝓡 3) b ∧ bandSet b ⊆ thickening F

/-- The curves of the level `t` of the bands. -/
def level (b : Fin n → ℝ × ℝ → R3) (t : ℝ) (i : Fin n) (s : ℝ) : R3 := b i (s, t)

/-- The field across the bands along the level `t`. -/
def side (b : Fin n → ℝ × ℝ → R3) (t : ℝ) (i : Fin n) (s : ℝ) : R3 :=
  fderiv ℝ (b i) (s, t) (0, 1)

/-- The normal field of the bands along the centre lines. -/
def normal (b : Fin n → ℝ × ℝ → R3) (i : Fin n) (s : ℝ) : R3 :=
  cross (deriv (level b 0 i) s) (side b 0 i s)

variable {b : Fin n → ℝ × ℝ → R3}

/-- The bands are smooth maps. -/
theorem IsBandsIn.contDiff (h : IsBandsIn F b) (i : Fin n) : ContDiff ℝ ∞ (b i) :=
  contMDiff_iff_contDiff.1 (h.1.1 i)

/-- The velocity of a level is the derivative along the band. -/
theorem IsBandsIn.deriv_level (h : IsBandsIn F b) (i : Fin n) (s t : ℝ) :
    deriv (level b t i) s = fderiv ℝ (b i) (s, t) (1, 0) :=
  (((h.contDiff i).differentiable (by simp) (s, t)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))).deriv

/-- The velocity of a level and the field across are independent. -/
theorem IsBandsIn.indep_side (h : IsBandsIn F b) (i : Fin n) (s : ℝ) {t : ℝ} (ht : |t| ≤ 1) :
    LinearIndependent ℝ ![deriv (level b t i) s, side b t i s] := by
  have hinj : Injective (fderiv ℝ (b i) (s, t)) := by
    have := h.1.2.2.1 i s t ht
    rwa [mfderiv_eq_fderiv] at this
  rw [h.deriv_level, side, LinearIndependent.pair_iff]
  intro a c e
  rw [← map_smul, ← map_smul, ← map_add] at e
  have := hinj (e.trans (map_zero _).symm)
  simpa [Prod.ext_iff] using this

/-- Each level of the bands is a family of framed closed curves over `F`. -/
theorem IsBandsIn.isCurvesIn_level (h : IsBandsIn F b) {t : ℝ} (ht : |t| ≤ 1) :
    IsCurvesIn F (level b t) (side b t) := by
  have hl : ContDiff ℝ ∞ fun s : ℝ => ((s, t) : ℝ × ℝ) := contDiff_id.prodMk contDiff_const
  have hper : ∀ i, (fun p : ℝ × ℝ => b i (p + ((1, 0) : ℝ × ℝ))) = b i := fun i => by
    funext p
    rw [show p + ((1, 0) : ℝ × ℝ) = (p.1 + 1, p.2) by ext <;> simp]
    exact h.1.2.1 i p.1 p.2
  refine ⟨⟨fun i => (h.contDiff i).comp hl,
    fun i => (((h.contDiff i).fderiv_right (by simp)).comp hl).clm_apply contDiff_const,
    fun i s => h.1.2.1 i s t, fun i s => ?_, fun i j s s' e => ?_,
    fun i s => h.indep_side i s ht⟩, fun i s => h.2 ⟨i, s, t, ht, rfl⟩⟩
  · have hd := congrArg (fun g => fderiv ℝ g (s, t)) (hper i)
    simp only [fderiv_comp_add_right] at hd
    simp only [side]
    rw [← hd]
    simp
  · obtain ⟨hij, -, k, hk⟩ := h.1.2.2.2.1 i j s t s' t ht ht e
    exact ⟨hij, -k, by push_cast; linarith⟩

/-- Zero is a level of every band. -/
theorem abs_zero_le_one : |(0 : ℝ)| ≤ 1 := by simp

/-- The class over `F` of a family of bands. -/
def bandClass (F : Set ℂ) (b : Fin n → ℝ × ℝ → R3) (h : IsBandsIn F b) :
    Quot (FramedCurves.Isotopic (IsSurfaceTangle F ∅ ∅)) :=
  curveClass F (level b 0) (side b 0) (h.isCurvesIn_level abs_zero_le_one)

/-- The field across along the moving levels is smooth. -/
theorem IsBandsIn.contDiff_sliding (h : IsBandsIn F b) (i : Fin n) (c : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => level b (p.1 * c) i p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × ℝ => side b (p.1 * c) i p.2) := by
  have hl : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((p.2, p.1 * c) : ℝ × ℝ) :=
    contDiff_snd.prodMk (contDiff_fst.mul contDiff_const)
  exact ⟨(h.contDiff i).comp hl,
    (((h.contDiff i).fderiv_right (by simp)).comp hl).clm_apply contDiff_const⟩

/-- Every level gives the class of the bands. -/
theorem bandClass_eq_level (h : IsBandsIn F b) {t : ℝ} (ht : |t| ≤ 1) :
    bandClass F b h = curveClass F (level b t) (side b t) (h.isCurvesIn_level ht) := by
  refine curveClass_eq_of_family _ _ (fun u => level b (u * t)) (fun u => side b (u * t))
    (fun i => (h.contDiff_sliding i t).1) (fun i => (h.contDiff_sliding i t).2)
    (fun u hu => h.isCurvesIn_level ?_) ?_ ?_ ?_ ?_
  · rw [abs_mul, abs_of_nonneg hu.1]
    exact (mul_le_mul hu.2 ht (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  all_goals simp only [zero_mul, one_mul]

/-- The triple of velocity, field across and a third vector with non-zero determinant shows that
no combination of the last two is tangent. -/
theorem indep_combo_of_det_ne_zero {T S W : R3} (h : det3E T S W ≠ 0) {x y : ℝ}
    (hxy : x ≠ 0 ∨ y ≠ 0) : LinearIndependent ℝ ![T, x • S + y • W] := by
  rw [LinearIndependent.pair_iff]
  intro a c e
  obtain ⟨ha, h1, h2⟩ := eq_zero_of_det3E_ne_zero h (x := a) (y := c * x) (z := c * y)
    (by rw [← e, smul_add, smul_smul, smul_smul, add_assoc])
  refine ⟨ha, ?_⟩
  rcases hxy with hx | hy
  · exact (mul_eq_zero.1 h1).resolve_right hx
  · exact (mul_eq_zero.1 h2).resolve_right hy

/-- The curves of the centre lines with a field transverse to the bands. -/
theorem IsBandsIn.isCurvesIn_transverse (h : IsBandsIn F b) {W : Fin n → ℝ → R3}
    (hW : ∀ i, ContDiff ℝ ∞ (W i)) (hper : ∀ i, Periodic (W i) 1)
    (hdet : ∀ i s, det3E (deriv (level b 0 i) s) (side b 0 i s) (W i s) ≠ 0) :
    IsCurvesIn F (level b 0) W := by
  have h0 := h.isCurvesIn_level abs_zero_le_one
  exact ⟨⟨h0.1.contDiff, hW, h0.1.periodic, hper, h0.1.inj, fun i s => by
    simpa using indep_combo_of_det_ne_zero (hdet i s) (x := 0) (y := 1) (Or.inr one_ne_zero)⟩,
    h0.2⟩

/-- A field transverse to the bands gives the class of the bands. -/
theorem bandClass_eq_of_transverse (h : IsBandsIn F b) {W : Fin n → ℝ → R3}
    (hW : ∀ i, ContDiff ℝ ∞ (W i)) (hper : ∀ i, Periodic (W i) 1)
    (hdet : ∀ i s, det3E (deriv (level b 0 i) s) (side b 0 i s) (W i s) ≠ 0) :
    bandClass F b h = curveClass F (level b 0) W (h.isCurvesIn_transverse hW hper hdet) := by
  refine curveClass_eq_of_segment _ _ fun u hu i s => indep_combo_of_det_ne_zero (hdet i s) ?_
  rcases eq_or_ne u 0 with rfl | hu0
  · exact Or.inl (by simp)
  · exact Or.inr hu0

/-- The determinant with the cross product of two vectors is its square norm. -/
theorem det3E_cross (T S : R3) : det3E T S (cross T S) = ‖cross T S‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [det3E, Matrix.det_fin_three, cross]
  ring

/-- The normal field is transverse: its determinant with the bands is positive. -/
theorem IsBandsIn.det_normal_pos (h : IsBandsIn F b) (i : Fin n) (s : ℝ) :
    0 < det3E (deriv (level b 0 i) s) (side b 0 i s) (normal b i s) := by
  rw [normal, det3E_cross]
  have := cross_ne_zero_of_indep (h.indep_side i s abs_zero_le_one)
  positivity

/-- The normal field is smooth and periodic. -/
theorem IsBandsIn.normal_regular (h : IsBandsIn F b) (i : Fin n) :
    ContDiff ℝ ∞ (normal b i) ∧ Periodic (normal b i) 1 := by
  have h0 := h.isCurvesIn_level abs_zero_le_one
  refine ⟨contDiff_cross (h0.1.contDiff i).deriv' (h0.1.contDiff_field i), fun s => ?_⟩
  simp [normal, h0.1.periodic_deriv i s, h0.1.periodic_field i s]

/-- The normal field gives the class of the bands. -/
theorem bandClass_eq_normal (h : IsBandsIn F b) :
    bandClass F b h = curveClass F (level b 0) (normal b)
      (h.isCurvesIn_transverse (fun i => (h.normal_regular i).1) (fun i => (h.normal_regular i).2)
        fun i s => (h.det_normal_pos i s).ne') :=
  bandClass_eq_of_transverse h (fun i => (h.normal_regular i).1)
    (fun i => (h.normal_regular i).2) fun i s => (h.det_normal_pos i s).ne'

/-- The determinant is linear in the second vector. -/
theorem det3E_smul_mid (T S W : R3) (c : ℝ) : det3E T (c • S) W = c * det3E T S W := by
  simp [det3E, Matrix.det_fin_three]
  ring

/-- Exchanging edges of the bands does not change the class. -/
theorem bandClass_comp_sign (h : IsBandsIn F b) {e : Fin n → ℝ} (he : ∀ i, |e i| = 1)
    (h' : IsBandsIn F fun i p => b i (p.1, e i * p.2)) :
    bandClass F (fun i p => b i (p.1, e i * p.2)) h' = bandClass F b h := by
  have hl : level (fun i p => b i (p.1, e i * p.2)) 0 = level b 0 := by
    funext i s
    simp [level]
  have hs : ∀ i s, side (fun i p => b i (p.1, e i * p.2)) 0 i s = e i • side b 0 i s := fun i s =>
      by
    have hA : HasFDerivAt (fun p : ℝ × ℝ => (p.1, e i * p.2))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (e i • ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, 0) :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_mul (e i))
    have h2 := ((h.contDiff i).differentiable (by simp)
      ((fun p : ℝ × ℝ => (p.1, e i * p.2)) (s, 0))).hasFDerivAt.comp (s, 0) hA
    show fderiv ℝ ((b i) ∘ fun p : ℝ × ℝ => (p.1, e i * p.2)) (s, 0) (0, 1) = _
    rw [h2.fderiv, side]
    simp only [ContinuousLinearMap.coe_comp, comp_apply, ContinuousLinearMap.prod_apply]
    rw [show ((e i • ContinuousLinearMap.snd ℝ ℝ ℝ) ((0, 1) : ℝ × ℝ)) = e i by simp,
      ← map_smul]
    congr 2
    all_goals simp
  have hdet : ∀ i s, det3E (deriv (level (fun i p => b i (p.1, e i * p.2)) 0 i) s)
      (side (fun i p => b i (p.1, e i * p.2)) 0 i s) (normal b i s) ≠ 0 := fun i s => by
    rw [hl, hs, det3E_smul_mid]
    exact mul_ne_zero (abs_pos.1 (by rw [he]; exact one_pos)) (h.det_normal_pos i s).ne'
  rw [bandClass_eq_of_transverse h' (fun i => (h.normal_regular i).1)
    (fun i => (h.normal_regular i).2) hdet, bandClass_eq_normal h]
  exact curveClass_congr hl rfl

/-- A renumbering does not change the class. -/
theorem bandClass_reindex {b' : Fin m → ℝ × ℝ → R3} (h : IsBandsIn F b) (h' : IsBandsIn F b')
    (σ : Fin n ≃ Fin m) (e : ∀ i, b' (σ i) = b i) : bandClass F b h = bandClass F b' h' :=
  curveClass_reindex σ (fun i => by funext s; simp [level, e]) fun i => by
    funext s; simp [side, e]

/-- A smooth family of bands over `F` keeps the class. -/
theorem bandClass_eq_of_bandFamily {B : ℝ → Fin n → ℝ × ℝ → R3}
    (hB : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => B p.1 i p.2)
    (hu : ∀ u ∈ Icc (0 : ℝ) 1, IsBandsIn F (B u)) :
    bandClass F (B 0) (hu 0 ⟨le_rfl, zero_le_one⟩) =
      bandClass F (B 1) (hu 1 ⟨zero_le_one, le_rfl⟩) := by
  have hl : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((p.1, p.2, 0) : ℝ × ℝ × ℝ) :=
    contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
  refine curveClass_eq_of_family _ _ (fun u => level (B u) 0) (fun u => side (B u) 0)
    (fun i => (hB i).comp hl) (fun i => ?_)
    (fun u h => (hu u h).isCurvesIn_level abs_zero_le_one) rfl rfl rfl rfl
  have e : (fun p : ℝ × ℝ => side (B p.1) 0 i p.2) =
      fun p => fderiv ℝ (fun q : ℝ × ℝ × ℝ => B q.1 i q.2) (p.1, p.2, 0) (0, 0, 1) := by
    funext p
    have hA : HasFDerivAt (fun q : ℝ × ℝ => ((p.1, q) : ℝ × ℝ × ℝ))
        ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (ℝ × ℝ))) (p.2, 0) :=
      (hasFDerivAt_const p.1 _).prodMk (hasFDerivAt_id _)
    have h2 := ((hB i).differentiable (by simp)
      ((fun q : ℝ × ℝ => ((p.1, q) : ℝ × ℝ × ℝ)) (p.2, 0))).hasFDerivAt.comp (p.2, 0) hA
    show fderiv ℝ ((fun q : ℝ × ℝ × ℝ => B q.1 i q.2) ∘ fun q : ℝ × ℝ => (p.1, q)) (p.2, 0)
      (0, 1) = _
    rw [h2.fderiv]
    simp
  rw [e]
  exact ((((hB i).fderiv_right (by simp)).comp hl)).clm_apply contDiff_const

/-- An isotopy of bands over `F` keeps the class. -/
theorem bandClass_eq_of_bandIsotopy {b' : Fin m → ℝ × ℝ → R3} (h : IsBandsIn F b)
    (h' : IsBandsIn F b') {B : ℝ → Fin n → ℝ × ℝ → R3} (σ : Fin n ≃ Fin m) (e : Fin n → ℝ)
    (hB : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => B p.1 i p.2)
    (hu : ∀ u ∈ Icc (0 : ℝ) 1, IsBandsIn F (B u)) (he : ∀ i, |e i| = 1) (h0 : B 0 = b)
    (h1 : ∀ i s t, B 1 i (s, t) = b' (σ i) (s, e i * t)) :
    bandClass F b h = bandClass F b' h' := by
  subst h0
  rw [bandClass_eq_of_bandFamily hB hu]
  have hsq : ∀ i, e i * e i = 1 := fun i => by
    rw [← abs_mul_abs_self, he, one_mul]
  have e1 : ∀ i, b' (σ i) = fun p => B 1 i (p.1, e i * p.2) := fun i => by
    funext p
    rw [h1, ← mul_assoc, hsq, one_mul]
  have hs : IsBandsIn F fun i p => B 1 i (p.1, e i * p.2) := by
    have h1' := hu 1 ⟨zero_le_one, le_rfl⟩
    refine ⟨h1'.1.comp_sign fun i => (abs_eq zero_le_one).1 (he i), ?_⟩
    rintro x ⟨i, s, t, ht, rfl⟩
    exact h1'.2 ⟨i, s, e i * t, by rw [abs_mul, he, one_mul]; exact ht, rfl⟩
  rw [← bandClass_comp_sign (hu 1 ⟨zero_le_one, le_rfl⟩) he hs]
  exact bandClass_reindex hs h' σ e1

end SkeinStructure.BandBridge
