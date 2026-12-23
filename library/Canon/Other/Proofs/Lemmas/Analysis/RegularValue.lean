import Canon.Other.Proofs.Lemmas.Analysis.InverseFunctionChart
import Canon.Other.Proofs.Lemmas.Analysis.MorseSard

/-!
# Smooth maps have regular values near every value

For any finite dimensions the regular values of a smooth map on an open set are dense: the
coordinates of the value are chosen one at a time, the next one off the critical values of the
coordinate on the common level of those before, a null set by Morse and Sard.

## Main results

* `Canon.volume_image_critical_onRegularLevel_eq_zero`
* `Canon.exists_mem_regularValue`
-/

noncomputable section

open Set Filter MeasureTheory Function Module
open scoped Topology ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The critical values of a smooth function on the regular part of a level of a smooth map are
null. -/
theorem volume_image_critical_onRegularLevel_eq_zero {U : Set E} (hU : IsOpen U) {Φ : E → F}
    {h : E → ℝ} (hΦ : ContDiffOn ℝ ∞ Φ U) (hh : ContDiffOn ℝ ∞ h U) :
    volume (h '' {x ∈ U | Φ x = 0 ∧ Surjective (fderiv ℝ Φ x) ∧
      ¬Surjective ((fderiv ℝ Φ x).prod (fderiv ℝ h x))}) = 0 := by
  refine measure_image_eq_zero_of_locally h fun z hz => ?_
  obtain ⟨hzU, -, hzs, -⟩ := hz
  set N := LinearMap.ker (fderiv ℝ Φ z).toLinearMap
  obtain ⟨P, hP⟩ := N.subtype.exists_leftInverse_of_injective N.ker_subtype
  have hPN : ∀ v : N, P v = v := fun v => DFunLike.congr_fun hP v
  let P' : E →L[ℝ] N := LinearMap.toContinuousLinearMap P
  let g : E → F × N := fun x => (Φ x, P' x)
  have hg : ContDiffOn ℝ ∞ g U := hΦ.prodMk P'.contDiff.contDiffOn
  have hgd : fderiv ℝ g z = (fderiv ℝ Φ z).prod P' :=
    (((hΦ.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)).hasFDerivAt.prodMk
      P'.hasFDerivAt).fderiv
  have hbij : Bijective (fderiv ℝ g z) := by
    rw [hgd]
    refine ⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_, fun ⟨f, m⟩ => ?_⟩
    · have h2 : P v = 0 := congrArg Prod.snd hv
      have := hPN ⟨v, congrArg Prod.fst hv⟩
      exact (congrArg Subtype.val this).symm.trans (congrArg Subtype.val h2)
    · obtain ⟨v, rfl⟩ := hzs f
      refine ⟨v + ((m - P v : N) : E), Prod.ext ?_ ?_⟩
      · show fderiv ℝ Φ z (v + ((m - P v : N) : E)) = fderiv ℝ Φ z v
        rw [map_add, show fderiv ℝ Φ z ((m - P v : N) : E) = 0 from (m - P v).2, add_zero]
      · show P (v + ((m - P v : N) : E)) = m
        rw [map_add, hPN, add_sub_cancel]
  obtain ⟨ψ, hzψ, hψU, heq, hψs, hψs'⟩ := exists_smoothChart hU hg hzU hbij
  refine ⟨ψ.source, ψ.open_source.mem_nhds hzψ, ?_⟩
  let c : N → E := fun m => ψ.symm (0, m)
  set O : Set N := (fun m => ((0 : F), m)) ⁻¹' ψ.target
  have hO : IsOpen O := ψ.open_target.preimage (by fun_prop)
  have hc : ContDiffOn ℝ ∞ c O :=
    hψs'.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hm => hm
  have hcU : MapsTo c O U := fun m hm => hψU (ψ.map_target hm)
  refine measure_mono_null ?_ (volume_image_critical_eq_zero hO (hh.comp hc hcU))
  rintro _ ⟨x, ⟨⟨hxU, hx0, hxs, hxb⟩, hxψ⟩, rfl⟩
  have hxc : ψ x = ((0 : F), P' x) := (heq hxψ).trans (Prod.ext hx0 rfl)
  have hmO : P' x ∈ O := by
    show ((0 : F), P' x) ∈ ψ.target
    rw [← hxc]
    exact ψ.map_source hxψ
  have hcx : c (P' x) = x := by
    show ψ.symm (0, P' x) = x
    rw [← hxc, ψ.left_inv hxψ]
  refine ⟨P' x, ⟨hmO, ?_⟩, by simp [hcx]⟩
  have hcd : HasFDerivAt c (fderiv ℝ c (P' x)) (P' x) :=
    ((hc.contDiffAt (hO.mem_nhds hmO)).differentiableAt (by simp)).hasFDerivAt
  have hΦd : HasFDerivAt Φ (fderiv ℝ Φ x) (c (P' x)) :=
    hcx.symm ▸ ((hΦ.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)).hasFDerivAt
  have hhd : HasFDerivAt h (fderiv ℝ h x) (c (P' x)) :=
    hcx.symm ▸ ((hh.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)).hasFDerivAt
  have hzero : Φ ∘ c =ᶠ[𝓝 (P' x)] fun _ => (0 : F) := by
    filter_upwards [hO.mem_nhds hmO] with m hm
    have := (heq (ψ.map_target hm)).symm.trans (ψ.right_inv hm)
    exact congrArg Prod.fst this
  have hker : (fderiv ℝ Φ x).comp (fderiv ℝ c (P' x)) = 0 :=
    (hΦd.comp (P' x) hcd).unique ((hasFDerivAt_const (0 : F) _).congr_of_eventuallyEq hzero)
  rw [(hhd.comp (P' x) hcd).fderiv]
  refine ContinuousLinearMap.ext fun w => ?_
  by_contra hw
  refine hxb fun ⟨f, t⟩ => ?_
  obtain ⟨v, rfl⟩ := hxs f
  set u := fderiv ℝ c (P' x) w
  refine ⟨v + ((t - fderiv ℝ h x v) / fderiv ℝ h x u) • u, Prod.ext ?_ ?_⟩
  · have hu : fderiv ℝ Φ x u = 0 := DFunLike.congr_fun hker w
    simp [hu]
  · simp only [ContinuousLinearMap.prod_apply, map_add, map_smul, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul]
    rw [div_mul_cancel₀ _ (show fderiv ℝ h x u ≠ 0 from hw)]
    ring

/-- A smooth map into coordinate space has regular values near the origin. -/
theorem exists_regularValue_near {U : Set E} (hU : IsOpen U) : ∀ {n : ℕ} {G : E → Fin n → ℝ},
    ContDiffOn ℝ ∞ G U → ∀ ε > 0, ∃ a : Fin n → ℝ, (∀ i, |a i| < ε) ∧
      ∀ x ∈ U, G x = a → Surjective (fderiv ℝ G x) := by
  intro n
  induction n with
  | zero => exact fun _ ε _ => ⟨0, fun i => i.elim0, fun x _ _ y => ⟨0, Subsingleton.elim _ _⟩⟩
  | succ n ih =>
    intro G hG ε hε
    have hcomp : ∀ i, ContDiffOn ℝ ∞ (fun x => G x i) U := contDiffOn_pi.1 hG
    obtain ⟨a, ha, hreg⟩ := ih (G := fun x (i : Fin n) => G x i.castSucc)
      (contDiffOn_pi.2 fun i => hcomp (Fin.castSucc i)) ε hε
    set Φ : E → Fin n → ℝ := fun x => (fun i => G x i.castSucc) - a
    have hΦ : ContDiffOn ℝ ∞ Φ U :=
      (contDiffOn_pi.2 fun (i : Fin n) => hcomp i.castSucc).sub contDiffOn_const
    have hnull := volume_image_critical_onRegularLevel_eq_zero hU hΦ (hcomp (Fin.last n))
    obtain ⟨t, ht, htn⟩ : ∃ t ∈ Ioo (-ε) ε, t ∉ (fun x => G x (Fin.last n)) '' {x ∈ U | Φ x = 0 ∧
        Surjective (fderiv ℝ Φ x) ∧
          ¬Surjective ((fderiv ℝ Φ x).prod (fderiv ℝ (fun x => G x (Fin.last n)) x))} := by
      by_contra! hsub
      have := measure_mono_null hsub hnull
      rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this
      linarith
    refine ⟨Fin.snoc a t, fun i => ?_, fun x hx hxG => ?_⟩
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using abs_lt.2 ht
      · simpa using ha j
    have hΦ0 : Φ x = 0 := funext fun i => by simp [Φ, hxG]
    have hΦd : fderiv ℝ Φ x = fderiv ℝ (fun x i => G x i.castSucc) x := fderiv_sub_const a
    have hΦs : Surjective (fderiv ℝ Φ x) := hΦd ▸ hreg x hx (funext fun i => by simp [hxG])
    have hs : Surjective ((fderiv ℝ Φ x).prod (fderiv ℝ (fun x => G x (Fin.last n)) x)) := by
      by_contra hs
      exact htn ⟨x, ⟨hx, hΦ0, hΦs, hs⟩, by simp [hxG]⟩
    intro y
    obtain ⟨v, hv⟩ := hs (Fin.init y, y (Fin.last n))
    have hd : ∀ i, DifferentiableAt ℝ (fun x => G x i) x := fun i =>
      ((hcomp i).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    have hGd : ∀ i, fderiv ℝ G x v i = fderiv ℝ (fun x => G x i) x v := fun i => by
      rw [fderiv_pi hd]; rfl
    refine ⟨v, funext fun i => ?_⟩
    rw [hGd]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact congrArg Prod.snd hv
    · have h1 := congrFun (congrArg Prod.fst hv) j
      rw [ContinuousLinearMap.prod_apply, hΦd,
        fderiv_pi (φ := fun (i : Fin n) x => G x i.castSucc) fun i => hd i.castSucc] at h1
      exact h1

variable [FiniteDimensional ℝ F]

/-- Every neighbourhood of the origin contains a regular value of a smooth map on an open set. -/
theorem exists_mem_regularValue {U : Set E} (hU : IsOpen U) {G : E → F}
    (hG : ContDiffOn ℝ ∞ G U) {s : Set F} (hs : s ∈ 𝓝 0) :
    ∃ a ∈ s, ∀ x ∈ U, G x = a → Surjective (fderiv ℝ G x) := by
  let e : F ≃L[ℝ] Fin (finrank ℝ F) → ℝ := ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1
    (e.symm.continuous.tendsto' 0 0 (map_zero _) hs)
  obtain ⟨a, ha, hreg⟩ := exists_regularValue_near hU (G := fun x => e (G x))
    (e.contDiff.comp_contDiffOn hG) ε hε
  refine ⟨e.symm a, hεs (mem_ball_zero_iff.2 ((pi_norm_lt_iff hε).2 fun i => by
    simpa [Real.norm_eq_abs] using ha i)), fun x hx hxa y => ?_⟩
  obtain ⟨v, hv⟩ := hreg x hx (by simp [hxa]) (e y)
  refine ⟨v, e.injective ?_⟩
  rw [← hv, show (fun x => e (G x)) = e ∘ G from rfl, e.comp_fderiv]
  rfl

end Canon

end
