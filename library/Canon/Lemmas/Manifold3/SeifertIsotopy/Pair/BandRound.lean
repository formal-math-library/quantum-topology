/-
A curve goes onto any essential circle of a band that holds one of its parallels.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.BandCircle
import Canon.Lemmas.Port.Manifold.Surface.PlanarRegion
import Canon.Lemmas.Surface.Circle

/-!
# Circles of two bands

An injective continuous map of the infinite band into a surface is an open embedding. If a band
round an essential curve has a parallel of the curve inside a second band, then the curve goes by
an isotopy of the compact space onto each circle that runs round the second band. A map of the
circle to itself that never takes a point to its antipode runs round it.

## Main results

* `Manifold3.SeifertIsotopy.isOpenEmbedding_band`
* `Manifold3.SeifertIsotopy.not_nullhomotopic_of_ne_neg`
* `Manifold3.SeifertIsotopy.exists_isotopy_band_round`
-/

open Set Function Topology Metric
open scoped unitInterval
open Jordan (dir)

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- An injective band in a surface is openly embedded. -/
theorem isOpenEmbedding_band {S : Type*} [TopologicalSpace S] (hS : Port.HasPlaneCharts S)
    {f : Circle × ℝ → S} (hf : Continuous f) (hi : Injective f) : IsOpenEmbedding f := by
  refine .of_continuous_injective_isOpenMap hf hi fun U hU => ?_
  set P : ℂ → Circle × ℝ := fun z => (dir z, Real.log ‖z‖)
  have hP : ContinuousOn P {0}ᶜ := Jordan.continuousOn_dir.prodMk
    (continuous_norm.continuousOn.log fun z hz => norm_ne_zero_iff.2 hz)
  have hPi : InjOn P {0}ᶜ := fun z hz w hw h => by
    rw [← Jordan.norm_mul_dir hz, ← Jordan.norm_mul_dir hw, (Prod.mk.inj h).1]
    rw [Real.log_injOn_pos (norm_pos_iff.2 hz) (norm_pos_iff.2 hw) (Prod.mk.inj h).2]
  have himg : P '' ({0}ᶜ ∩ P ⁻¹' U) = U := by
    refine Subset.antisymm (image_subset_iff.2 fun z hz => hz.2) fun p hp => ?_
    exact ⟨(Real.exp p.2 : ℂ) * p.1, ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _))
      (Circle.coe_ne_zero _), show P _ ∈ U by rwa [show P _ = p from bandLog_exp_mul p]⟩,
      bandLog_exp_mul p⟩
  rw [← himg, ← image_comp]
  exact Port.isOpen_image_of_planeCharts Port.hasPlaneCharts_plane hS
    (hP.isOpen_inter_preimage isOpen_compl_singleton hU) (hf.comp_continuousOn
      (hP.mono inter_subset_left)) (hi.injOn.comp (hPi.mono inter_subset_left) fun z _ => mem_univ _)

/-- A map of the circle that never reaches the antipode is not null. -/
theorem not_nullhomotopic_of_ne_neg {f : C(Circle, Circle)}
    (hf : ∀ u : Circle, (f u : ℂ) ≠ -(u : ℂ)) : ¬f.Nullhomotopic := by
  intro hn
  have hslit : ∀ u : Circle, ((f u / u : Circle) : ℂ) ∈ Complex.slitPlane := fun u => by
    by_contra h
    rw [Complex.mem_slitPlane_iff, not_or, not_lt, ne_eq, not_not] at h
    have hn1 := Circle.norm_coe (f u / u)
    rw [← Complex.re_add_im ((f u / u : Circle) : ℂ), h.2] at hn1
    simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos h.1] at hn1
    refine hf u ?_
    have he : ((f u / u : Circle) : ℂ) = -1 :=
      Complex.ext (by simp only [Complex.neg_re, Complex.one_re]; linarith) (by simpa using h.2)
    rw [Circle.coe_div, div_eq_iff (Circle.coe_ne_zero u)] at he
    rw [he, neg_one_mul]
  set g : Circle → ℝ := fun u => Complex.arg ((f u / u : Circle) : ℂ)
  have hg : Continuous g := continuous_iff_continuousAt.2 fun u =>
    (Complex.continuousAt_arg (hslit u)).comp (f := fun u : Circle => ((f u / u : Circle) : ℂ))
      (continuous_subtype_val.comp (f.continuous.div' continuous_id)).continuousAt
  have hfg : ∀ u, Circle.exp (g u) * u = f u := fun u => by
    rw [Circle.exp_arg, div_mul_cancel]
  refine Circle.not_nullhomotopic_id ?_
  obtain ⟨c, hc⟩ := hn
  refine ⟨c, ContinuousMap.Homotopic.trans ⟨{
    toFun := fun q => Circle.exp ((q.1 : ℝ) * g q.2) * q.2
    continuous_toFun := by fun_prop
    map_zero_left := fun u => by simp
    map_one_left := fun u => by simpa using hfg u }⟩ hc⟩

variable {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S]

/-- **A curve goes onto a circle that runs round a band holding one of its parallels.** -/
theorem exists_isotopy_band_round {e₀ e : Circle × ℝ → S} (he₀ : IsOpenEmbedding e₀)
    (he : IsOpenEmbedding e)
    (hess : ¬(⟨fun z => e₀ (z, 0), he₀.continuous.comp (by fun_prop)⟩ : C(Circle, S)).Nullhomotopic)
    {s : ℝ} (hs : ∀ z, e₀ (z, s) ∈ range e) {δ : C(Circle, S)} (hδ : Injective δ)
    {w : C(Circle, Circle × ℝ)} (hw : ∀ z, e (w z) = δ z)
    (hround : ¬(ContinuousMap.fst.comp w).Nullhomotopic) :
    ∃ H : I → S ≃ₜ S, Continuous (fun p : I × S => H p.1 p.2) ∧ H 0 = Homeomorph.refl S ∧
      H 1 '' (range fun z => e₀ (z, 0)) = range δ := by
  let par : C(Circle, S) := ⟨fun z => e₀ (z, s), he₀.continuous.comp (by fun_prop)⟩
  have hpar : Injective par := fun z z' h => (Prod.mk.inj (he₀.injective h)).1
  obtain ⟨Ka, hKa, hKa0, hKa1⟩ := exists_isotopy_band_middle he₀ hpar
    (w := ⟨fun z => (z, s), by fun_prop⟩) (fun z => rfl) Circle.not_nullhomotopic_id
  let wb : C(Circle, Circle × ℝ) := ⟨fun z => he.isEmbedding.toHomeomorph.symm ⟨par z, hs z⟩,
    he.isEmbedding.toHomeomorph.symm.continuous.comp (par.continuous.subtype_mk _)⟩
  have hwb : ∀ z, e (wb z) = par z := fun z => by
    show e (he.isEmbedding.toHomeomorph.symm _) = par z
    rw [← he.isEmbedding.toHomeomorph_apply_coe, Homeomorph.apply_symm_apply]
  obtain ⟨Kb, hKb, hKb0, hKb1⟩ := exists_isotopy_band_middle he hpar hwb fun hn => by
    refine hess ?_
    have h1 : wb.Nullhomotopic := by
      obtain ⟨c, ⟨K⟩⟩ := hn
      exact ⟨(c, 0), ⟨{
        toFun := fun q => (K q, (1 - (q.1 : ℝ)) * (wb q.2).2)
        continuous_toFun := by fun_prop
        map_zero_left := fun z => by simp [K.apply_zero]
        map_one_left := fun z => by simp [K.apply_one] }⟩⟩
    obtain ⟨c, hc⟩ := h1.comp_right (⟨e, he.continuous⟩ : C(Circle × ℝ, S))
    rw [show (⟨e, he.continuous⟩ : C(Circle × ℝ, S)).comp wb = par from
      ContinuousMap.ext hwb] at hc
    exact ⟨c, ContinuousMap.Homotopic.trans ⟨{
      toFun := fun q => e₀ (q.2, (q.1 : ℝ) * s)
      continuous_toFun := he₀.continuous.comp (by fun_prop)
      map_zero_left := fun z => by simp
      map_one_left := fun z => by simp [par] }⟩ hc⟩
  obtain ⟨Kc, hKc, hKc0, hKc1⟩ := exists_isotopy_band_middle he hδ hw hround
  refine ⟨fun t => (Ka t).symm.trans ((Kb t).trans (Kc t).symm),
    (continuous_family_symm hKc).comp (continuous_fst.prodMk
      (hKb.comp (continuous_fst.prodMk (continuous_family_symm hKa)))), ?_, ?_⟩
  · simp only [hKa0, hKb0, hKc0]
    rfl
  · show (fun x => (Kc 1).symm (Kb 1 ((Ka 1).symm x))) '' _ = _
    rw [← image_image (fun x => (Kc 1).symm (Kb 1 x)), ← hKa1, (Ka 1).image_symm,
      (Ka 1).injective.preimage_image, ← image_image (Kc 1).symm, hKb1, ← hKc1,
      (Kc 1).image_symm, (Kc 1).injective.preimage_image]

end Manifold3.SeifertIsotopy

end
