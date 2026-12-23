/-
The disc on the flat brane can be shifted along `Jν`.
-/
import Canon.Lemmas.Manifold.SpinHalfPlane.Core
import Canon.Lemmas.SkeinCount.Cylinder.DiscCurve
import Canon.Lemmas.SkeinCount.Shift.Number

/-!
# The shifted disc

The unit normal of the disc `z ↦ (z, i (1 - |z|²))` on the flat brane is the point of the unit
circle. So the disc is shifted along `Jν` by adding small multiples of `i z`, cut off away from its
boundary.

* `SkeinsOnBranes.Disc.exists_isShift`: there are shifts in each neighbourhood of the boundary.
-/

open Set Filter Module
open Canon.Models.CayleyDisc
open scoped Manifold Topology ContDiff

noncomputable section

namespace SkeinsOnBranes.Disc

/-- The unit normal of the boundary and the vertical field. -/
def normalVector (z : ℂ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![z.re, z.im, 0]

theorem isUnitNormal {p : Surface} (hp : p ∈ (𝓡∂ 2).boundary Surface)
    (m : EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    Flat.brane.toBraneFamily.IsUnitNormal s m (stretch p • tangentVector (val p))
      (Flat.brane.vectorField s m) (normalVector (val p)) := by
  have h2 := sq_add_sq hp
  have hs := stretch_pos p
  let v : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
    ![stretch p • tangentVector (val p), Flat.field, normalVector (val p)]
  have hin (a b : EuclideanSpace ℝ (Fin 3)) : inner ℝ a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [mul_comm]
  have hv (i j : Fin 3) (h : i ≠ j) : inner ℝ (v i) (v j) = (0 : ℝ) := by
    rw [hin]
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl h | (simp [v, tangentVector, normalVector, Flat.field]; try ring)
  have hn : inner ℝ (v 2) (v 2) = (1 : ℝ) := by
    rw [hin]
    simp [v, normalVector]
    linear_combination h2
  have hm : (Matrix.of fun a c : Fin 3 => v c a).det = stretch p := by
    rw [Matrix.det_fin_three]
    simp [v, tangentVector, normalVector, Flat.field]
    linear_combination stretch p * h2
  have hli : LinearIndependent ℝ v := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun i h => hs.ne' ?_) fun i j => hv i j
    rw [← hm]
    exact Matrix.det_eq_zero_of_column_eq_zero i fun a =>
      congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x a) h
  have h3 : 3 = finrank ℝ (EuclideanSpace ℝ (Fin 3)) := finrank_euclideanSpace_fin.symm
  let e := (basisOfLinearIndependentOfCardEqFinrank hli (by simp)).reindex (finCongr h3)
  have he (k : Fin 3) : e (Fin.cast h3 k) = v k := by
    simp [e, Basis.reindex_apply]
  refine ⟨hv 0 2 (by decide), hv 1 2 (by decide), hn, h3, e, ?_, fun k => (he k).trans ?_⟩
  · refine (Manifold.orientation_eq_euclidean_iff e m).2 ?_
    refine hs.trans_eq (hm.symm.trans (congrArg Matrix.det ?_))
    ext a c
    exact congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x a) (he c).symm
  · fin_cases k <;> rfl

/-- A cut-off function of the plane, which is one on the unit circle and zero for `|z|² ≤ 1 - δ`. -/
def cutoff (δ : ℝ) (z : ℂ) : ℝ :=
  Real.smoothTransition ((Complex.normSq z - (1 - δ)) / δ)

/-- The shifted discs as maps of the plane. -/
def shifted (δ : ℝ) (x : ℝ × ℂ) : Fin 3 → ℂ :=
  discFormula x.2 + (x.1 * cutoff δ x.2) • Flat.mulI (Flat.real (normalVector x.2))

theorem contDiff_shifted (δ : ℝ) : ContDiff ℝ ∞ (shifted δ) := by
  have hn : ContDiff ℝ ∞ fun z : ℂ => Complex.normSq z :=
    (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  have hβ : ContDiff ℝ ∞ (cutoff δ) :=
    Real.smoothTransition.contDiff.comp ((hn.sub contDiff_const).div_const δ)
  have hv : ContDiff ℝ ∞ normalVector := by
    refine (contDiff_piLp 2).2 fun k => ?_
    fin_cases k
    exacts [Complex.reCLM.contDiff, Complex.imCLM.contDiff, contDiff_const]
  exact (contDiff_discFormula.comp contDiff_snd).add ((contDiff_fst.mul (hβ.comp contDiff_snd)).smul
    (Flat.mulI.contDiff.comp (Flat.real.contDiff.comp (hv.comp contDiff_snd))))

theorem shifted_of_cutoff {δ t : ℝ} {z : ℂ} (h : t * cutoff δ z = 0) :
    shifted δ (t, z) = discFormula z := by
  rw [shifted, h, zero_smul, add_zero]

/-- **The disc can be shifted** along `Jν` in each neighbourhood of its boundary. -/
theorem exists_isShift (s : ℝ) {K : Set curve.carrier}
    (hK : K ∈ 𝓝ˢ ((𝓡∂ 2).boundary curve.carrier)) :
    ∃ Φ, curve.IsShift Flat.brane.toBraneFamily s K Φ := by
  obtain ⟨δ, hδ, hδK⟩ : ∃ δ > 0, ∀ p : Surface, 1 - δ < Complex.normSq (val p) → p ∈ K := by
    have h1 : IsClosedMap fun p : Surface => Complex.normSq (val p) :=
      (Complex.continuous_normSq.comp continuous_val).isClosedMap
    have h2 := h1.eventually_nhds_fiber (p := (· ∈ K)) 1 fun p hp => by
      refine mem_nhdsSet_iff_forall.1 hK p ((mem_boundary_iff p).2 ?_)
      have h3 : Complex.normSq (val p) = 1 := hp
      rw [Complex.normSq_eq_norm_sq] at h3
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h3
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 h2
    refine ⟨δ, hδ, fun p hp => h ?_ p rfl⟩
    have h4 : Complex.normSq (val p) ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq]
      exact pow_le_one₀ (norm_nonneg _) (norm_val_le p)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, Fin 3 → ℂ) ∞ fun x : ℝ × Surface =>
      shifted δ (x.1, val x.2) := (contDiff_shifted δ).contMDiff.comp
    (contMDiff_fst.prodMk_space (contMDiff_val.comp contMDiff_snd))
  refine ⟨fun x : ℝ × Surface => shifted δ (x.1, val x.2), hs, fun p =>
    shifted_of_cutoff (zero_mul _), fun t p hp => shifted_of_cutoff ?_, fun p hp => ?_⟩
  · rw [cutoff, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by linarith [not_lt.1 (mt (hδK p) hp)]) hδ.le), mul_zero]
  have h1 : cutoff δ (val p) = 1 := Real.smoothTransition.one_of_one_le (by
    rw [Complex.normSq_eq_norm_sq, (mem_boundary_iff p).1 hp, one_pow, sub_sub_cancel,
      div_self hδ.ne'])
  refine ⟨normalVector (val p), stretch p • tangentVector (val p), normalVector (val p),
    (discMap_boundary hp).symm, ?_, isUnitNormal hp _ s, fun (w : EuclideanSpace ℝ (Fin 3)) => ?_⟩
  · refine Eq.trans ?_ (partialDeriv_one hp).symm
    show mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) Flat.real _ (stretch p • tangentVector (val p)) = _
    rw [mfderiv_eq_fderiv, Flat.real.fderiv]
    exact Flat.real.map_smul _ _
  · have h2 : HasDerivAt (fun t : ℝ => shifted δ (t, val p))
        ((1 * cutoff δ (val p)) • Flat.mulI (Flat.real (normalVector (val p)))) 0 :=
      (((hasDerivAt_id (0 : ℝ)).mul_const (cutoff δ (val p))).smul_const
        (Flat.mulI (Flat.real (normalVector (val p))))).const_add (discFormula (val p))
    rw [h1, one_mul, one_smul] at h2
    have h3 : (show Fin 3 → ℂ from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 3 → ℂ)
        (fun t : ℝ => shifted δ (t, val p)) 0 (1 : ℝ)) =
        Flat.mulI (Flat.real (normalVector (val p))) :=
      (DFunLike.congr_fun h2.hasFDerivAt.hasMFDerivAt.mfderiv (1 : ℝ)).trans (one_smul ℝ _)
    have h4 : (show Fin 3 → ℂ from mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) Flat.real
        (normalVector (val p)) w) = Flat.real w := by
      rw [mfderiv_eq_fderiv, Flat.real.fderiv]
      rfl
    refine (congrArg₂ (fun a b : Fin 3 → ℂ => Flat.form ![a, b]) h4 h3).trans ?_
    show _ = inner ℝ w (normalVector (val p))
    rw [Flat.form_apply, PiLp.inner_apply]
    simp [Flat.mulI_apply, Flat.real_apply, mul_comm]

end SkeinsOnBranes.Disc
