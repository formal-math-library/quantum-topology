import Canon.Other.Proofs.Lemmas.Analysis.DiscPush
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.HandleTwist
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Bands
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A handle twisted onto a disc sheet

A sheet that crosses the suture of a handle is met, after a twist of the handle, by the half plane
at angle zero. For a disc sheet the coordinate of this half plane in the hyperbolic push of the
disc is a local diffeomorphism that keeps the sides, and near the filled sutures the sheet meets
the twisted bands only there.

## Main results

* `Canon.Sutured.IsHandleChart.exists_twist_onto_sheet`
* `Canon.Sutured.IsHandleChart.exists_discCoord`
* `Canon.Sutured.IsFilling.eventually_band`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff ComplexConjugate

namespace Canon.Sutured

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- A curve that has a velocity in some coordinates has one in any three functions with
independent differentials. -/
theorem exists_hasDerivAt_ne_zero {c : ℝ → N} {F : N → ℝ × ℝ × ℝ} {L : N → ℂ × ℝ} {t : ℝ}
    (hF : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) F (c t))
    (hsurj : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) F (c t)))
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) c t)
    (hL : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ × ℝ) L (c t)) {v : ℂ × ℝ}
    (hv : HasDerivAt (fun s => L (c s)) v t) (hv0 : v ≠ 0) :
    ∃ d : ℝ × ℝ × ℝ, d ≠ 0 ∧ HasDerivAt (fun s => F (c s)) d t := by
  let dc : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c t
  let dF : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ × ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) F (c t)
  let dL : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℝ) L (c t)
  have hFc : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun s => F (c s)) t (dF.comp dc) :=
    hF.hasMFDerivAt.comp t hc.hasMFDerivAt
  have hLc : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ × ℝ) (fun s => L (c s)) t (dL.comp dc) :=
    hL.hasMFDerivAt.comp t hc.hasMFDerivAt
  have h1 : HasDerivAt (fun s => F (c s)) (dF (dc 1)) t := 
    (hasFDerivAt_iff_hasDerivAt (f' := dF.comp dc)).1 (hasMFDerivAt_iff_hasFDerivAt.1 hFc)
  have h2 : HasDerivAt (fun s => L (c s)) (dL (dc 1)) t :=
    (hasFDerivAt_iff_hasDerivAt (f' := dL.comp dc)).1 (hasMFDerivAt_iff_hasFDerivAt.1 hLc)
  refine ⟨_, fun h0 => hv0 ?_, h1⟩
  have hinj : Injective dF := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp) (f := dF.toLinearMap)).2 hsurj
  rw [hv.unique h2, (map_eq_zero_iff dF hinj).1 h0, map_zero]

variable [IsManifold (𝓡 3) ∞ N] [IsManifold (𝓡 3) ∞ M]
variable {ι : N → M} {γ : ℝ → M} {P P' : Piece N} {Q : Piece M} {a : N} {e : ℂ × ℝ → M}
  {τ : ℝ → ℝ} {φ : N → ℂ}

/-- In the chart of a handle the piece is outside the cylinder. -/
theorem IsHandleChart.height_iff_norm (h : IsHandleChart ι γ P Q a e τ) (hQ : IsFilling ι γ P Q)
    {E : OpenPartialHomeomorph N M} (hPE : P.side ⊆ E.source) (hEι : ⇑E = ι) {p : ℂ × ℝ}
    (hp : p ∈ handleBox) {y : N} (hy : y ∈ E.source) (hye : ι y = e p) :
    (0 < P.height y ↔ 1 < ‖p.1‖) ∧ (P.height y = 0 ↔ ‖p.1‖ = 1) := by
  have huniq : ∀ a' ∈ P.side, ι a' = e p → a' = y := fun a' ha' he =>
    E.injOn (hPE ha') hy (by rw [hEι, he, hye])
  have hside : 0 ≤ P.height y ↔ 1 ≤ ‖p.1‖ := by
    refine ⟨fun h' => (h.mem_side p hp).1 (hye ▸ mem_image_of_mem ι h'), fun h' => ?_⟩
    obtain ⟨a', ha', he⟩ := (h.mem_side p hp).2 h'
    exact huniq a' ha' he ▸ ha'
  have hzero : P.height y = 0 ↔ ‖p.1‖ = 1 := by
    refine ⟨fun h' => h.norm_eq_one hQ hp h' hye, fun h' => ?_⟩
    obtain ⟨a', ha', he⟩ := h.exists_edge hQ hp h'
    exact huniq a' (show 0 ≤ P.height a' from ha'.ge) he ▸ ha'
  exact ⟨by rw [lt_iff_le_and_ne, lt_iff_le_and_ne, hside, ne_comm, Ne, hzero, ne_comm], hzero⟩

variable [T2Space N] [T2Space M]

omit [T2Space N] in
/-- The handle is twisted so that its half plane at angle zero runs, near the suture, in the
sheet. -/
theorem IsHandleChart.exists_twist_onto_sheet (h : IsHandleChart ι γ P Q a e τ)
    (hQ : IsFilling ι γ P Q) (hφ : P'.IsSheet φ) (hheight : P'.height = P.height)
    (hsign : P'.sign = P.sign) (ha : a ∈ P.filled) (ha1 : φ a = 1)
    {E : OpenPartialHomeomorph N M} (hPE : P.side ⊆ E.source) (hEι : ⇑E = ι)
    (hE : ContMDiffOn (𝓡 3) (𝓡 3) ∞ E E.source)
    (hE' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ E.symm E.target) :
    ∃ (Θ : ℝ × ℝ → ℝ) (R : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M), ContDiff ℝ ∞ Θ ∧
      (∀ q ∈ tsupport Θ, 0 < q.1) ∧ (∀ p ∈ handleBox, R (e p) = e (twistPoint Θ p)) ∧
      (∀ y ∉ e '' handleBox, R y = y) ∧ KeepsPiece ι P R.symm ∧
      e (twistPoint Θ (1, 0)) = ι a ∧
      (∀ᶠ v : ℝ × ℝ in 𝓝 0,
        (φ (E.symm (e (twistPoint Θ (((1 + v.1 : ℝ) : ℂ), v.2))))).im = 0) ∧
      ∀ᶠ p : ℂ × ℝ in 𝓝 (1, 0), ∀ y ∈ P'.sheet φ, ι y = e (twistPoint Θ p) → ‖p.1‖ = 1 →
        p = (1, p.2) := by
  obtain ⟨Eh, hEhs, hEhe, hEh, hEh'⟩ := h.exists_partialHomeomorph
  obtain ⟨⟨A₀, t₀⟩, ⟨hA₀, ht₀⟩, hA₀a⟩ :=
    h.circle.ge (mem_image_of_mem ι (mem_connectedComponentIn ha))
  obtain rfl : t₀ = 0 := ht₀
  set θ := Complex.arg A₀
  have hθ : Complex.exp (θ * Complex.I) = A₀ := by
    simpa [mem_sphere_zero_iff_norm.1 hA₀] using Complex.norm_mul_exp_arg_mul_I A₀
  have hbox : IsOpen handleBox := isOpen_ball.prod isOpen_Ioo
  have haS : a ∈ P.side := (P.filled_subset ha).1.ge
  have haE : ι a ∈ E.target := hEι ▸ E.map_source (hPE haS)
  have hEa : E.symm (ι a) = a := hEι ▸ E.left_inv (hPE haS)
  have hmem : ∀ z : ℂ, ‖z‖ = 1 → (z, (0 : ℝ)) ∈ handleBox := fun z hz =>
    ⟨mem_ball_zero_iff.2 (hz.trans_lt one_lt_two), by norm_num⟩
  set f : ℂ × ℝ → ℝ := fun p => (φ (E.symm (e p))).im
  set V := handleBox ∩ e ⁻¹' E.target
  have hV : IsOpen V := h.continuousOn.isOpen_inter_preimage hbox E.open_target
  have hf : ContDiffOn ℝ ∞ f V := contMDiffOn_iff_contDiffOn.1
    ((Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff).comp_contMDiffOn
      (hE'.comp (h.contMDiffOn.mono inter_subset_left) fun p hp => hp.2))
  have hA₀V : (A₀, (0 : ℝ)) ∈ V :=
    ⟨hmem A₀ (mem_sphere_zero_iff_norm.1 hA₀), show e (A₀, 0) ∈ E.target by rwa [hA₀a]⟩
  have hf0 : f (A₀, 0) = 0 := by simp [f, hA₀a, hEa, ha1]
  -- the slope along the circle
  set z : ℝ → ℂ := fun s => Complex.exp ((θ + s : ℝ) * Complex.I)
  have hz0 : z 0 = A₀ := by simp [z, hθ]
  have hzd : HasDerivAt z (Complex.I * A₀) 0 := by
    refine ((((hasDerivAt_id (0 : ℝ)).const_add θ).ofReal_comp).mul_const
      Complex.I).cexp.congr_deriv ?_
    simp [hθ]
    ring
  have hzm : ∀ s, ∃ y ∈ P.filled, y ∈ P.side ∧ E.symm (e (z s, 0)) = y ∧ ι y = e (z s, 0) := by
    intro s
    obtain ⟨y, hy, hye⟩ := h.circle.le (mem_image_of_mem e (show (z s, (0 : ℝ)) ∈ sphere 0 1 ×ˢ {0}
      from ⟨mem_sphere_zero_iff_norm.2 (Complex.norm_exp_ofReal_mul_I _), rfl⟩))
    have hyf := connectedComponentIn_subset P.filled a hy
    exact ⟨y, hyf, (P.filled_subset hyf).1.ge,
      by rw [← hye, ← hEι]; exact E.left_inv (hPE (P.filled_subset hyf).1.ge), hye⟩
  set c : ℝ → N := fun s => E.symm (e (z s, 0))
  have hc0 : c 0 = a := by simp [c, hz0, hA₀a, hEa]
  have hcm : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) c 0 := by
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun s => e (z s, 0)) 0 := by
      refine ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ × ℝ)) (g := e) (f := fun s => (z s, (0 : ℝ))) 0 ?_ ?_
      · rw [hz0]; exact h.contMDiffOn.contMDiffAt (hbox.mem_nhds hA₀V.1)
      · exact contMDiffAt_iff_contDiffAt.2
          (((Complex.ofRealCLM.contDiff.comp (contDiff_const.add contDiff_id)).mul
            contDiff_const).cexp.prodMk contDiff_const).contDiffAt
    exact ((hE'.contMDiffAt (E.open_target.mem_nhds (by rwa [hz0, hA₀a]))).comp 0 h1
      ).mdifferentiableAt (by simp)
  have hLm : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ × ℝ) (fun y => Eh.symm (E y)) (c 0) := by
    rw [hc0]
    refine ((hEh'.contMDiffAt (Eh.open_target.mem_nhds ?_)).comp a
      (hE.contMDiffAt (E.open_source.mem_nhds (hPE haS)))).mdifferentiableAt (by simp)
    rw [hEι, ← hA₀a, ← hEhe]
    exact Eh.map_source (hEhs.symm ▸ hA₀V.1)
  have hLd : HasDerivAt (fun s => Eh.symm (E (c s))) (Complex.I * A₀, (0 : ℝ)) 0 :=
    (hzd.prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))).congr_of_eventuallyEq
      (Eventually.of_forall fun s => by
        obtain ⟨y, -, -, hyc, hye⟩ := hzm s
        show Eh.symm (E (E.symm (e (z s, 0)))) = _
        rw [hyc, hEι, hye, ← hEhe,
          Eh.left_inv (hEhs.symm ▸ hmem (z s) (Complex.norm_exp_ofReal_mul_I _))])
  have hsurj : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun y => (P.height y, P.sign y, (φ y).im)) (c 0)) := by
    rw [hc0]
    rw [← hheight, ← hsign]
    exact hφ.transverse_sutures a (hheight ▸ (P.filled_subset ha).1)
      (hsign ▸ (P.filled_subset ha).2) ha1
  obtain ⟨d, hd0, hd⟩ := exists_hasDerivAt_ne_zero (F := fun y => (P.height y, P.sign y, (φ y).im))
    ((((P.isCompactSide.contMDiff _).prodMk_space ((P.contMDiff_sign _).prodMk_space
      ((Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff) _)))).mdifferentiableAt (by simp))
    hsurj hcm hLm hLd fun h' => by
      have := congrArg (fun p : ℂ × ℝ => ‖p.1‖) h'
      simp [mem_sphere_zero_iff_norm.1 hA₀] at this
  have hfd : fderiv ℝ f (A₀, 0) (Complex.I * A₀, 0) ≠ 0 := fun h0 => hd0 <| by
    refine hd.unique ?_
    have h1 := ((hf.differentiableOn (by simp)).differentiableAt
      (hV.mem_nhds hA₀V)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      (hzd.prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))) (by rw [hz0])
    rw [h0] at h1
    refine ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
      h1)).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    obtain ⟨y, hyf, -, hyc, -⟩ := hzm s
    simp only [Function.comp_apply, f, c, hyc, (P.filled_subset hyf).1, (P.filled_subset hyf).2]
  obtain ⟨Θ, R, hΘ, hΘs, hΘ1, hRe, hRfix, hRk, hzero, huniq⟩ :=
    h.exists_twist hQ hV hf (θ := θ) (by rwa [hθ]) (by rwa [hθ]) (by rwa [hθ])
  have htw : twistPoint Θ (1, 0) = (A₀, 0) := by simp [twistPoint, hΘ1, hθ]
  refine ⟨Θ, R, hΘ, hΘs, hRe, hRfix, hRk, by rw [htw, hA₀a], ?_, ?_⟩
  · have hcont : Tendsto (fun v : ℝ × ℝ => (1 + v.1, v.2)) (𝓝 0) (𝓝 (1, 0)) := by
      have : Continuous fun v : ℝ × ℝ => (1 + v.1, v.2) := by fun_prop
      simpa using this.tendsto 0
    exact hcont.eventually hzero
  · have hcont : Tendsto (twistPoint Θ) (𝓝 (1, 0)) (𝓝 (A₀, 0)) :=
      htw ▸ (contDiff_twistPoint hΘ hΘs).continuous.tendsto _
    rw [hθ] at huniq
    filter_upwards [hcont.eventually huniq] with p hp y hy hye hp1
    have hyS : y ∈ P.side := show 0 ≤ P.height y from hheight ▸ hy.1
    have hEy : E.symm (ι y) = y := hEι ▸ E.left_inv (hPE hyS)
    have h0 := congrArg (twistPoint fun q => -Θ q) (hp (by simp [f, ← hye, hEy, hy.2]))
    rw [norm_twistPoint, hp1, twistPoint_neg, twistPoint_neg, Complex.ofReal_one] at h0
    exact h0.symm

omit [T2Space N] [T2Space M] in
/-- The coordinate of the twisted half plane in the push of a disc sheet. -/
theorem IsHandleChart.exists_discCoord (h : IsHandleChart ι γ P Q a e τ) (hQ : IsFilling ι γ P Q)
    {E : OpenPartialHomeomorph N M} (hPE : P.side ⊆ E.source) (hEι : ⇑E = ι)
    (hE : ContMDiffOn (𝓡 3) (𝓡 3) ∞ E E.source)
    (hE' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ E.symm E.target) {eD : OpenPartialHomeomorph (ℂ × ℝ) N}
    (heD : Chartwise.IsMeridianChart P.height eD)
    (hplane : ∀ p ∈ eD.source, (φ (eD p)).im = 0 ↔ p.2 = 0) {σ δ : ℝ} (hδ : 0 < Real.sin δ)
    (hsrc : (DiscPush.point σ δ 0, (0 : ℝ)) ∈ eD.source)
    (haD : eD (DiscPush.point σ δ 0, 0) = a) (haS : a ∈ P.side) {Θ : ℝ × ℝ → ℝ}
    (hΘ : ContDiff ℝ ∞ Θ) (hΘs : ∀ q ∈ tsupport Θ, 0 < q.1)
    (hbase : e (twistPoint Θ (1, 0)) = ι a)
    (hzero : ∀ᶠ v : ℝ × ℝ in 𝓝 0,
      (φ (E.symm (e (twistPoint Θ (((1 + v.1 : ℝ) : ℂ), v.2))))).im = 0) :
    ∃ C : ℝ × ℝ → ℂ, C 0 = 0 ∧ ContDiffAt ℝ 1 C 0 ∧
      (∀ x y : ℝ × ℝ, x.1 * y.2 - x.2 * y.1 ≠ 0 →
        (conj (fderiv ℝ C 0 x) * fderiv ℝ C 0 y).im ≠ 0) ∧
      (∃ c η : ℝ, 0 < η ∧ StrictMonoOn (fun t => c * (C (0, t)).im) (Icc (-η) η)) ∧
      ∀ᶠ v : ℝ × ℝ in 𝓝 0, C v + Complex.I * Complex.exp (-(δ * Complex.I)) ≠ 0 ∧
        (DiscPush.point σ δ (C v), (0 : ℝ)) ∈ eD.source ∧
        eD (DiscPush.point σ δ (C v), 0) ∈ E.source ∧
        ι (eD (DiscPush.point σ δ (C v), 0)) = e (twistPoint Θ (((1 + v.1 : ℝ) : ℂ), v.2)) ∧
        (0 < (C v).re ↔ 0 < v.1) ∧ ((C v).re = 0 ↔ v.1 = 0) := by
  obtain ⟨Eh, hEhs, hEhe, hEh, hEh'⟩ := h.exists_partialHomeomorph
  have hbox : IsOpen handleBox := isOpen_ball.prod isOpen_Ioo
  set A := DiscPush.point σ δ 0
  set tw : ℝ × ℝ → ℂ × ℝ := fun v => twistPoint Θ (((1 + v.1 : ℝ) : ℂ), v.2)
  have htw : ContDiff ℝ ∞ tw := (contDiff_twistPoint hΘ hΘs).comp
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.add contDiff_fst)).prodMk contDiff_snd)
  have htw0 : tw 0 = twistPoint Θ (1, 0) := by simp [tw]
  have hbox0 : tw 0 ∈ handleBox :=
    ⟨mem_ball_zero_iff.2 (by rw [htw0, norm_twistPoint]; norm_num), by norm_num [tw, twistPoint]⟩
  set X : ℝ × ℝ → M := fun v => e (tw v)
  have hX : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ X 0 :=
    (h.contMDiffOn.contMDiffAt (hbox.mem_nhds hbox0)).comp 0 htw.contMDiff.contMDiffAt
  have hX0 : X 0 = ι a := by simp only [X, htw0, hbase]
  have hX0E : X 0 ∈ E.target := by rw [hX0, ← hEι]; exact E.map_source (hPE haS)
  have hEX0 : E.symm (X 0) = a := by rw [hX0, ← hEι]; exact E.left_inv (hPE haS)
  have haT : a ∈ eD.target := haD ▸ eD.map_source hsrc
  set Y : ℝ × ℝ → ℂ × ℝ := fun v => eD.symm (E.symm (X v))
  have hY : ContDiffAt ℝ ∞ Y 0 := contMDiffAt_iff_contDiffAt.1
    ((heD.contMDiffOn_symm.contMDiffAt (eD.open_target.mem_nhds (hEX0.symm ▸ haT))).comp 0
      ((hE'.contMDiffAt (E.open_target.mem_nhds hX0E)).comp 0 hX))
  have hY0 : Y 0 = (A, 0) := by simp only [Y, hEX0, ← haD, eD.left_inv hsrc]
  have hAB : A ≠ Complex.exp ((σ - δ : ℝ) * Complex.I) :=
    (DiscPush.coord_point hδ.ne' (DiscPush.den_ne_zero hδ (le_of_eq Complex.zero_re.symm))).2
  set C : ℝ × ℝ → ℂ := fun v => DiscPush.coord σ δ (Y v).1
  have hC0 : C 0 = 0 := by
    simp only [C, hY0]
    exact (DiscPush.coord_point hδ.ne'
      (DiscPush.den_ne_zero hδ (le_of_eq Complex.zero_re.symm))).1
  have hC : ContDiffAt ℝ ∞ C 0 := by
    have hden : Complex.exp (-(σ * Complex.I)) * (Y 0).1 -
        Complex.exp (-(δ * Complex.I)) ≠ 0 := fun h0 => hAB <| by
      rw [hY0, sub_eq_zero] at h0
      rw [← one_mul A, ← DiscPush.exp_neg_mul_exp σ, mul_comm (Complex.exp _), mul_assoc, h0,
        ← Complex.exp_add]
      push_cast
      ring_nf
    have hY1 : ContDiffAt ℝ ∞ (fun v => (Y v).1) 0 := hY.fst
    simp only [C, DiscPush.coord, div_eq_mul_inv]
    exact (contDiffAt_const.mul (contDiffAt_const.sub
      (contDiffAt_const.mul (contDiffAt_const.mul hY1)))).mul
        (((contDiffAt_const.mul hY1).sub contDiffAt_const).inv hden)
  have hnear : ∀ᶠ v in 𝓝 0, tw v ∈ handleBox ∧ X v ∈ E.target ∧ E.symm (X v) ∈ eD.target ∧
      (Y v).1 ≠ Complex.exp ((σ - δ : ℝ) * Complex.I) ∧ -1 < v.1 := by
    refine (htw.continuous.continuousAt.eventually (hbox.mem_nhds hbox0)).and ?_
    refine (hX.continuousAt.eventually (E.open_target.mem_nhds hX0E)).and ?_
    refine (((E.continuousAt_symm hX0E).comp hX.continuousAt).eventually
      (eD.open_target.mem_nhds (show E.symm (X 0) ∈ eD.target by rwa [hEX0]))).and ?_
    refine (hY.continuousAt.fst.eventually_ne (by rw [hY0]; exact hAB)).and ?_
    exact (continuous_fst.tendsto (0 : ℝ × ℝ)).eventually (lt_mem_nhds (by norm_num))
  have hev : ∀ᶠ v in 𝓝 0, C v + Complex.I * Complex.exp (-(δ * Complex.I)) ≠ 0 ∧
      (DiscPush.point σ δ (C v), (0 : ℝ)) ∈ eD.source ∧
      eD (DiscPush.point σ δ (C v), 0) ∈ E.source ∧
      ι (eD (DiscPush.point σ δ (C v), 0)) = X v ∧
      (0 < (C v).re ↔ 0 < v.1) ∧ ((C v).re = 0 ↔ v.1 = 0) := by
    filter_upwards [hnear, hzero] with v ⟨hbv, hXE, hXD, hne, hv1⟩ hz
    obtain ⟨hd, hpc⟩ := DiscPush.point_coord hδ.ne' hne
    have hY2 : (Y v).2 = 0 := (hplane _ (eD.map_target hXD)).1 (by
      rw [eD.right_inv hXD]; exact hz)
    have hYe : ((DiscPush.point σ δ (C v), (0 : ℝ)) : ℂ × ℝ) = Y v := Prod.ext hpc hY2.symm
    have hy : eD (Y v) = E.symm (X v) := eD.right_inv hXD
    have hιy : ι (eD (Y v)) = X v := by rw [hy, ← hEι]; exact E.right_inv hXE
    have hym : eD (Y v) ∈ E.source := hy ▸ E.map_target hXE
    obtain ⟨hp, hp0⟩ := h.height_iff_norm hQ hPE hEι hbv hym hιy
    have hnorm : ‖(tw v).1‖ = 1 + v.1 := by
      simp only [tw, norm_twistPoint, Complex.norm_real, Real.norm_eq_abs]
      exact abs_of_pos (by linarith)
    obtain ⟨hn, hn0⟩ := DiscPush.norm_point_lt_one_iff (σ := σ) hδ hd
    rw [hpc] at hn hn0
    rw [hYe]
    refine ⟨hd, eD.map_target hXD, hym, hιy, ?_, ?_⟩
    · rw [← hn, ← heD.pos_iff _ (eD.map_target hXD), hp, hnorm, lt_add_iff_pos_right]
    · rw [← hn0, ← heD.eq_zero_iff _ (eD.map_target hXD), hp0, hnorm, add_eq_left]
  -- a left inverse
  set Ψ : ℂ → ℝ × ℝ := fun u =>
    (‖(Eh.symm (E (eD (DiscPush.point σ δ u, 0)))).1‖ - 1,
      (Eh.symm (E (eD (DiscPush.point σ δ u, 0)))).2)
  have hΨ : DifferentiableAt ℝ Ψ 0 := by
    have hpt : ContDiffAt ℝ ∞ (fun u => (DiscPush.point σ δ u, (0 : ℝ))) (0 : ℂ) := by
      simp only [DiscPush.point, div_eq_mul_inv]
      exact (contDiffAt_const.mul (((contDiffAt_id.mul contDiffAt_const).add contDiffAt_const).mul
        ((contDiffAt_id.add contDiffAt_const).inv
          (DiscPush.den_ne_zero hδ (le_of_eq Complex.zero_re.symm))))).prodMk contDiffAt_const
    have h1 : E (eD (DiscPush.point σ δ 0, 0)) = Eh (tw 0) := by
      rw [haD, hEι, hEhe, ← hX0]
    have hq : ContDiffAt ℝ ∞ (fun u => Eh.symm (E (eD (DiscPush.point σ δ u, 0)))) 0 :=
      contMDiffAt_iff_contDiffAt.1 ((hEh'.contMDiffAt (Eh.open_target.mem_nhds (by
        rw [h1]; exact Eh.map_source (hEhs.symm ▸ hbox0)))).comp 0
        ((hE.contMDiffAt (E.open_source.mem_nhds (by rw [haD]; exact hPE haS))).comp 0
          ((heD.contMDiffOn.contMDiffAt (eD.open_source.mem_nhds hsrc)).comp
            (f := fun u : ℂ => (DiscPush.point σ δ u, (0 : ℝ))) 0
            (contMDiffAt_iff_contDiffAt.2 hpt))))
    have hq0 : Eh.symm (E (eD (DiscPush.point σ δ 0, 0))) = tw 0 := by
      rw [h1, Eh.left_inv (hEhs.symm ▸ hbox0)]
    refine DifferentiableAt.prodMk ?_ (hq.differentiableAt (by simp)).snd
    refine ((hq.differentiableAt (by simp)).fst.norm ℝ ?_).sub_const 1
    rw [hq0]
    intro h0
    have := congrArg norm h0
    rw [htw0, norm_twistPoint] at this
    simp at this
  have hinj : Injective (fderiv ℝ C 0) := by
    have hid : (fun v => Ψ (C v)) =ᶠ[𝓝 0] id := by
      filter_upwards [hev, hnear] with v hv hn
      have : Eh.symm (E (eD (DiscPush.point σ δ (C v), 0))) = tw v := by
        rw [hEι, hv.2.2.2.1, show X v = Eh (tw v) by rw [hEhe],
          Eh.left_inv (hEhs.symm ▸ hn.1)]
      simp only [Ψ, this, tw, norm_twistPoint, Complex.norm_real, Real.norm_eq_abs, id]
      rw [abs_of_pos (by linarith [hn.2.2.2.2])]
      exact Prod.ext (by ring) rfl
    have h1 := ((hC0.symm ▸ hΨ : DifferentiableAt ℝ Ψ (C 0)).hasFDerivAt.comp (0 : ℝ × ℝ)
      (hC.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq hid.symm
    have h2 := (hasFDerivAt_id (0 : ℝ × ℝ)).unique h1
    intro x y hxy
    have hx := DFunLike.congr_fun h2 x
    have hy := DFunLike.congr_fun h2 y
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_id', id] at hx hy
    rw [hx, hy, hxy]
  set α := fderiv ℝ C 0 (1, 0)
  set β := fderiv ℝ C 0 (0, 1)
  have hlin : ∀ x : ℝ × ℝ, fderiv ℝ C 0 x = x.1 • α + x.2 • β := fun x => by
    conv_lhs => rw [show x = x.1 • ((1 : ℝ), (0 : ℝ)) + x.2 • ((0 : ℝ), (1 : ℝ)) by simp]
    rw [map_add, map_smul, map_smul]
  have hline : ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt (fun s : ℝ => C (0, s))
      (fderiv ℝ C (0, t) (0, 1)) t := by
    have hc : Tendsto (fun t : ℝ => ((0 : ℝ), t)) (𝓝 0) (𝓝 0) :=
      (continuous_const.prodMk continuous_id).tendsto (0 : ℝ)
    filter_upwards [hc.eventually ((hC.of_le (m := 1) (by simp)).eventually (by simp))] with t ht
    exact (ht.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id t))
  have hβre : β.re = 0 := by
    have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline.self_of_nhds
    refine h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
    have hc : Tendsto (fun t : ℝ => ((0 : ℝ), t)) (𝓝 0) (𝓝 0) :=
      (continuous_const.prodMk continuous_id).tendsto (0 : ℝ)
    filter_upwards [hc.eventually hev] with t ht
    exact ht.2.2.2.2.2.2 rfl
  have hβim : β.im ≠ 0 := fun h0 => by
    have : fderiv ℝ C 0 (0, 1) = fderiv ℝ C 0 0 := by
      rw [map_zero]; exact Complex.ext hβre h0
    simpa using hinj this
  have hαre : α.re ≠ 0 := fun h0 => by
    have : fderiv ℝ C 0 (β.im, -α.im) = fderiv ℝ C 0 0 := by
      rw [map_zero, hlin]
      refine Complex.ext ?_ ?_ <;> simp [h0, hβre]
      ring
    exact hβim (congrArg Prod.fst (hinj this))
  refine ⟨C, hC0, hC.of_le (by simp), fun x y hxy => ?_, ⟨β.im, ?_⟩, hev⟩
  · rw [hlin x, hlin y]
    have : (conj (x.1 • α + x.2 • β) * (y.1 • α + y.2 • β)).im =
        (x.1 * y.2 - x.2 * y.1) * (α.re * β.im) := by
      simp [hβre]
      ring
    rw [this]
    exact mul_ne_zero hxy (mul_ne_zero hαre hβim)
  · have hcd : ContinuousAt (fun t : ℝ => β.im * (fderiv ℝ C (0, t) (0, 1)).im) 0 := by
      have h1 : ContinuousAt (fderiv ℝ C) ((fun t : ℝ => ((0 : ℝ), t)) 0) :=
        hC.continuousAt_fderiv (by simp)
      exact continuousAt_const.mul (Complex.continuous_im.continuousAt.comp
        ((h1.comp (continuous_const.prodMk continuous_id).continuousAt).clm_apply
          continuousAt_const))
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1
      ((hcd.eventually (lt_mem_nhds (show 0 < β.im * (fderiv ℝ C (0, (0 : ℝ)) (0, 1)).im from
        mul_self_pos.2 hβim))).and hline)
    refine ⟨η / 2, half_pos hη, ?_⟩
    have hin : ∀ t ∈ Icc (-(η / 2)) (η / 2), dist t 0 < η := fun t ht => by
      rw [dist_zero_right, Real.norm_eq_abs]
      exact (abs_le.2 ht).trans_lt (half_lt_self hη)
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) (fun t ht => ?_)
      (f' := fun t => β.im * (fderiv ℝ C (0, t) (0, 1)).im) (fun t ht => ?_) fun t ht => ?_
    · exact (((Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hball (hin t ht)).2).const_mul
        β.im)).continuousAt.continuousWithinAt
    · exact ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt t
        (hball (hin t (interior_subset ht))).2).const_mul β.im).hasDerivWithinAt
    · exact (hball (hin t (interior_subset ht))).1

/-- Near the filled sutures a sheet that crosses them in one point meets the twisted bands only in
the half plane at angle zero. -/
theorem IsFilling.eventually_band (hQ : IsFilling ι γ P Q) {e : N → ℂ × ℝ → M} {τ : N → ℝ → ℝ}
    (hch : ∀ x ∈ P.filled, IsHandleChart ι γ P Q x (e x) (τ x))
    (hconst : ∀ x ∈ P.filled, ∀ y ∈ connectedComponentIn P.filled x, e y = e x ∧ τ y = τ x)
    (hdisj : ∀ x ∈ P.filled, ∀ y ∈ P.filled, y ∉ connectedComponentIn P.filled x →
      Disjoint (e x '' handleBox) (e y '' handleBox))
    (ha : a ∈ P.filled) (hS : IsCompact (P'.sheet φ)) (hheight : P'.height = P.height)
    (honly : ∀ y ∈ P.filled, φ y = 1 → y = a) {Θ : ℝ × ℝ → ℝ} {R : M → M}
    (hRe : ∀ p ∈ handleBox, R (e a p) = e a (twistPoint Θ p))
    (hRfix : ∀ y ∉ e a '' handleBox, R y = y)
    (hRc : Continuous R) (hbase : e a (twistPoint Θ (1, 0)) = ι a)
    (huniq : ∀ᶠ p : ℂ × ℝ in 𝓝 (1, 0), ∀ y ∈ P'.sheet φ, ι y = e a (twistPoint Θ p) →
      ‖p.1‖ = 1 → p = (1, p.2)) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ y ∈ P'.sheet φ, ∀ x ∈ P.filled, ∀ z : ℂ, ‖z‖ = 1 →
      R (e x (z, t)) = ι y → ι y = e a (twistPoint Θ (1, t)) := by
  obtain ⟨E, hPE, hEι, hE, -⟩ := hQ.exists_partialHomeomorph
  have hSP : P'.sheet φ ⊆ P.side := fun y hy => show 0 ≤ P.height y from hheight ▸ hy.1
  have hinj : InjOn ι P.side := hEι ▸ E.injOn.mono hPE
  have hSc : IsClosed (ι '' P'.sheet φ) :=
    (hS.image_of_continuousOn (hEι ▸ hE.continuousOn.mono (hSP.trans hPE))).isClosed
  let κ := connectedComponentIn P.filled '' P.filled
  choose f hf hfC using fun i : κ => i.2
  have : Finite κ := (Piece.finite_filledCircles (P := P)).to_subtype
  suffices h : ∀ i : κ, ∀ᶠ t : ℝ in 𝓝 0, ∀ z ∈ sphere (0 : ℂ) 1, ‖z‖ = 1 → ∀ y ∈ P'.sheet φ,
      R (e (f i) (z, t)) = ι y → ι y = e a (twistPoint Θ (1, t)) by
    filter_upwards [eventually_all.2 h] with t ht y hy x hx z hz hR
    let i : κ := ⟨_, mem_image_of_mem _ hx⟩
    exact ht i z (mem_sphere_zero_iff_norm.2 hz) hz y hy
      (by rwa [← (hconst _ (hf i) x ((hfC i).ge (mem_connectedComponentIn hx))).1])
  intro i
  refine (isCompact_sphere (0 : ℂ) 1).eventually_forall_of_forall_eventually fun z hz => ?_
  have hzb : (z, (0 : ℝ)) ∈ handleBox :=
    ⟨mem_ball_zero_iff.2 ((mem_sphere_zero_iff_norm.1 hz).trans_lt one_lt_two), by norm_num⟩
  set c : ℝ × ℂ → M := fun q => R (e (f i) (q.2, q.1))
  have hc : ContinuousAt c (0, z) := by
    refine hRc.continuousAt.comp ?_
    have h1 : ContinuousAt (e (f i)) ((fun q : ℝ × ℂ => (q.2, q.1)) (0, z)) :=
      (hch _ (hf i)).continuousOn.continuousAt ((isOpen_ball.prod isOpen_Ioo).mem_nhds hzb)
    exact h1.comp (f := fun q : ℝ × ℂ => (q.2, q.1))
      (continuous_snd.prodMk continuous_fst).continuousAt
  by_cases hzS : R (e (f i) (z, 0)) ∈ ι '' P'.sheet φ
  · obtain ⟨y, hy, hye⟩ := hzS
    obtain ⟨y₀, hy₀, hy₀e⟩ := (hch _ (hf i)).circle.le
      (mem_image_of_mem _ (show (z, (0 : ℝ)) ∈ sphere 0 1 ×ˢ {0} from ⟨hz, rfl⟩))
    have hy₀f := connectedComponentIn_subset P.filled _ hy₀
    have hea : f i ∈ connectedComponentIn P.filled a := by
      by_contra hne
      rw [hRfix _ (disjoint_right.1 (hdisj a ha _ (hf i) hne) (mem_image_of_mem _ hzb)),
        ← hy₀e] at hye
      obtain rfl := hinj (hSP hy) (P.filled_subset hy₀f).1.ge hye
      obtain rfl := honly _ hy₀f hy.2
      exact hne (connectedComponentIn_eq hy₀ ▸ mem_connectedComponentIn (hf i))
    have hei := (hconst a ha _ hea).1
    rw [hei, hRe _ hzb] at hye
    obtain ⟨y₁, hy₁, hy₁e⟩ := (hch a ha).circle.le (mem_image_of_mem _
      (show twistPoint Θ (z, 0) ∈ sphere (0 : ℂ) 1 ×ˢ {0} from
        ⟨mem_sphere_zero_iff_norm.2 ((norm_twistPoint Θ _).trans (mem_sphere_zero_iff_norm.1 hz)),
          rfl⟩))
    have hy₁f := connectedComponentIn_subset P.filled _ hy₁
    obtain rfl : y = y₁ := hinj (hSP hy) (P.filled_subset hy₁f).1.ge (hye.trans hy₁e.symm)
    obtain rfl := honly _ hy₁f hy.2
    have hbox : ∀ w : ℂ, ‖w‖ = 1 → twistPoint Θ (w, 0) ∈ handleBox := fun w hw =>
      ⟨mem_ball_zero_iff.2 (((norm_twistPoint Θ _).trans hw).trans_lt one_lt_two),
        by simp [twistPoint]⟩
    have hz1 := congrArg (twistPoint fun q => -Θ q) ((hch _ ha).injOn
      (hbox z (mem_sphere_zero_iff_norm.1 hz)) (hbox 1 norm_one) (hye.symm.trans hbase.symm))
    rw [twistPoint_neg, twistPoint_neg] at hz1
    obtain ⟨rfl, -⟩ := Prod.ext_iff.1 hz1
    have hq : Tendsto (fun q : ℝ × ℂ => (q.2, q.1)) (𝓝 (0, (1 : ℂ))) (𝓝 (1, 0)) :=
      (continuous_snd.prodMk continuous_fst).tendsto _
    filter_upwards [hq.eventually huniq,
      hq.eventually ((isOpen_ball.prod isOpen_Ioo).mem_nhds hzb)] with q hq1 hqb hq2 y' hy' hqy
    rw [hei, hRe _ hqb] at hqy
    have := congrArg Prod.fst (hq1 y' hy' hqy.symm hq2)
    simp only at this
    rw [← hqy, this]
  · filter_upwards [hc.eventually (hSc.isOpen_compl.mem_nhds hzS)] with q hq _ y hy hqy
    exact absurd ⟨y, hy, hqy.symm⟩ hq

end Canon.Sutured

end
