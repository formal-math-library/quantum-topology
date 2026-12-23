/-
Straight parametrisations of a region where the frame commutes.
-/
import Canon.Lemmas.Manifold.StraightParametrisation
import Canon.Lemmas.Manifold.FrameCommutator
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-!
# Commuting frames are coordinate frames

Where the structure functions of a frame vanish the dual one-forms are closed, so they are the
differential of a chart in which the frame is the coordinate basis.  A function moved at unit speed
by the last field and not by the others is then the last coordinate.

## Main results

* `Manifold.exists_straightParametrisation`: the parametrisation.
-/

open scoped Manifold ContDiff Topology
open Module Set Filter

noncomputable section

namespace Manifold

/-- A field of isomorphisms which carries a basis to commuting fields has a closed inverse. -/
theorem fderiv_inverse_symmetric {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) {W : ι → E → E}
    {A : E → E →L[ℝ] E} {y : E} (hA : ∀ᶠ z in 𝓝 y, ∀ i, A z (b i) = W i z)
    (hinv : ∀ᶠ z in 𝓝 y, (A z).IsInvertible) (hAd : DifferentiableAt ℝ A y)
    (hαd : DifferentiableAt ℝ (fun z => (A z).inverse) y)
    (hW : ∀ i k, fderiv ℝ (W k) y (W i y) = fderiv ℝ (W i) y (W k y)) (u v : E) :
    fderiv ℝ (fun z => (A z).inverse) y u v = fderiv ℝ (fun z => (A z).inverse) y v u := by
  set α : E → E →L[ℝ] E := fun z => (A z).inverse
  have key : ∀ a c, fderiv ℝ α y (A y a) (A y c) = -α y (fderiv ℝ A y (A y a) c) := fun a c => by
    have h : (fun z => α z (A z c)) =ᶠ[𝓝 y] fun _ => c := hinv.mono fun z hz =>
      (congrArg (fun L : E →L[ℝ] E => L c) hz.inverse_comp_self)
    have h1 := h.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_clm_apply hαd (hAd.clm_apply (differentiableAt_const c)), fderiv_fun_const,
      fderiv_clm_apply hAd (differentiableAt_const c), fderiv_fun_const] at h1
    have h2 := congrArg (fun L : E →L[ℝ] E => L (A y a)) h1
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_apply, zero_add] at h2
    exact eq_neg_of_add_eq_zero_right h2
  have hDA : ∀ a c, fderiv ℝ A y (A y a) c =
      ∑ i, ∑ k, (b.repr a i * b.repr c k) • fderiv ℝ (W k) y (W i y) := fun a c => by
    have hk : ∀ k w, fderiv ℝ A y w (b k) = fderiv ℝ (W k) y w := fun k w => by
      rw [← (Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) (f₁ := fun z => A z (b k)) (f := W k)
          (hA.mono fun z hz => hz k)),
        fderiv_clm_apply hAd (differentiableAt_const _), fderiv_fun_const]
      simp
    conv_lhs => rw [← b.sum_repr a, ← b.sum_repr c]
    simp only [map_sum, map_smul, sum_apply, smul_apply, Finset.smul_sum, hk,
      hA.self_of_nhds]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, mul_comm]
  have hsurj : ∀ w, ∃ a, A y a = w := fun w => ⟨α y w, hinv.self_of_nhds.self_apply_inverse w⟩
  obtain ⟨a, rfl⟩ := hsurj u
  obtain ⟨c, rfl⟩ := hsurj v
  rw [key, key, hDA, hDA, Finset.sum_comm]
  simp only [hW, mul_comm (b.repr a _)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] {e : Fin 3 → (x : M) → TangentSpace I x}

/-- In a chart, fields with vanishing bracket commute. -/
theorem fderiv_chartVectorField_comm (he : IsLocalFrameOn I E ∞ e univ) {p : M} {y : E}
    (hy : y ∈ (extChartAt I p).target)
    (hs : ∀ i j k, structureFunction he i j k ((extChartAt I p).symm y) = 0) (i k : Fin 3) :
    fderiv ℝ (chartVectorField (e k) p) y (chartVectorField (e i) p y) =
      fderiv ℝ (chartVectorField (e i) p) y (chartVectorField (e k) p y) := by
  have hT : (extChartAt I p).target ∈ 𝓝 y :=
    (isOpen_extChartAt_target_of_boundaryless p).mem_nhds hy
  have hΦ : ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I p).symm y :=
    (contMDiffOn_extChartAt_symm (I := I) (n := ∞) p).contMDiffAt hT
  have h2 : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le h2
  have hX : ∀ j, MDifferentiableAt I I.tangent
      (fun x => (⟨x, e j x⟩ : TangentBundle I M)) ((extChartAt I p).symm y) := fun j =>
    (he.contMDiffAt isOpen_univ (mem_univ _) j).mdifferentiableAt (by simp)
  have h0 : VectorField.mlieBracket I (e i) (e k) ((extChartAt I p).symm y) = 0 := by
    rw [he.coeff_sum_eq (VectorField.mlieBracket I (e i) (e k)) (mem_univ _)]
    exact Finset.sum_eq_zero fun m _ => by
      rw [show he.coeff m _ (VectorField.mlieBracket I (e i) (e k) ((extChartAt I p).symm y)) = 0
        from hs i k m, zero_smul]
  have hpull := VectorField.mpullback_mlieBracket (I := 𝓘(ℝ, E)) (I' := I)
    (f := (extChartAt I p).symm) (V := e i) (W := e k) (x₀ := y) (n := ∞) (hX i) (hX k) hΦ h2
  have hE : ∀ Z W : (z : E) → TangentSpace 𝓘(ℝ, E) z,
      VectorField.mlieBracket 𝓘(ℝ, E) Z W = VectorField.lieBracket ℝ Z W := fun Z W => by
    rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
    exact VectorField.lieBracketWithin_univ
  have hbr : VectorField.lieBracket ℝ (chartVectorField (e i) p) (chartVectorField (e k) p) y = 0 := by
    refine ((congrFun (hE _ _) y).symm.trans hpull.symm).trans ?_
    rw [VectorField.mpullback_apply, h0]
    exact map_zero _
  exact sub_eq_zero.1 hbr

/-- **A commuting frame is the coordinate frame of a parametrisation**, with `τ` the last
coordinate. -/
theorem exists_straightParametrisation (hE : finrank ℝ E = 3)
    (he : IsLocalFrameOn I E ∞ e univ) {U : Set M} (hU : IsOpen U)
    (hs : ∀ x ∈ U, ∀ i j k, structureFunction he i j k x = 0) {τ : M → ℝ}
    (hτ : ContMDiffOn I 𝓘(ℝ) ∞ τ U)
    (hd : ∀ x ∈ U, ∀ i, frameDeriv e i τ x = (Pi.single 2 1 : Fin 3 → ℝ) i) {p : M} (hp : p ∈ U) :
    ∃ f : OpenPartialHomeomorph E M, ContMDiffOn 𝓘(ℝ, E) I ∞ f f.source ∧
      (∀ z ∈ f.source, ∀ i, mfderiv 𝓘(ℝ, E) I f z (coordBasis hE i) = e i (f z)) ∧
      p ∈ f.target ∧ f.target ⊆ U ∧ ∀ z ∈ f.source, τ (f z) = (coordBasis hE).repr z 2 := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set b := coordBasis hE
  set χ := extChartAt I p
  set y₀ := χ p
  set W : Fin 3 → E → E := fun k => chartVectorField (e k) p
  have hTo : IsOpen χ.target := isOpen_extChartAt_target_of_boundaryless p
  have hy₀ : y₀ ∈ χ.target := mem_extChartAt_target p
  have hsym : ContinuousOn χ.symm χ.target := continuousOn_extChartAt_symm p
  obtain ⟨r, hr, hrU⟩ : ∃ r > 0, Metric.ball y₀ r ⊆ χ.target ∩ χ.symm ⁻¹' U :=
    Metric.mem_nhds_iff.1 ((hsym.isOpen_inter_preimage hTo hU).mem_nhds
      ⟨hy₀, by rwa [mem_preimage, extChartAt_to_inv]⟩)
  set B := Metric.ball y₀ r
  have hBT : ∀ y ∈ B, y ∈ χ.target := fun y hy => (hrU hy).1
  set A : E → E →L[ℝ] E := fun y =>
    ∑ k, (b.coord k).toContinuousLinearMap.smulRight (W k y)
  have hAb : ∀ y i, A y (b i) = W i y := fun y i => by
    simp [A, Finsupp.single_apply]
  have hWs : ∀ k, ContDiffOn ℝ ∞ (W k) χ.target := fun k =>
    contDiffOn_chartVectorField (contMDiff_totalSpace_of_isLocalFrameOn he k) p
  have hAs : ContDiffOn ℝ ∞ A χ.target := ContDiffOn.sum fun k _ =>
    ((ContinuousLinearMap.smulRightL ℝ E E (b.coord k).toContinuousLinearMap).contDiff.comp_contDiffOn
      (hWs k))
  have hmd : ∀ y ∈ χ.target, ∀ w, mfderiv 𝓘(ℝ, E) I χ.symm y (A y w) =
      ∑ k, b.repr w k • e k (χ.symm y) := fun y hy w => by
    have h : A y w = ∑ k, b.repr w k • W k y := by simp [A]
    rw [h]
    exact (map_sum (mfderiv 𝓘(ℝ, E) I χ.symm y : E →L[ℝ] TangentSpace I (χ.symm y)) _ _).trans
      (Finset.sum_congr rfl fun k _ => (map_smul _ _ _).trans
        (congrArg (b.repr w k • ·) (mfderiv_extChartAt_symm_chartVectorField (e k) p hy)))
  have hAinv : ∀ y ∈ χ.target, (A y).IsInvertible := fun y hy => by
    have hinj : LinearMap.ker (A y : E →ₗ[ℝ] E) = ⊥ := LinearMap.ker_eq_bot'.2 fun w hw => by
      have h1 := hmd y hy w
      rw [show A y w = 0 from hw] at h1
      have h2 := Fintype.linearIndependent_iff.1 (he.linearIndependent (mem_univ (χ.symm y)))
        (fun k => b.repr w k) (h1.symm.trans (map_zero _))
      exact b.repr.map_eq_zero_iff.1 (Finsupp.ext h2)
    exact ⟨(LinearEquiv.ofInjectiveEndo (A y : E →ₗ[ℝ] E)
      (LinearMap.ker_eq_bot.1 hinj)).toContinuousLinearEquiv, ContinuousLinearMap.ext fun _ => rfl⟩
  set α : E → E →L[ℝ] E := fun y => (A y).inverse
  have hαs : ∀ y ∈ χ.target, ContDiffAt ℝ ∞ α y := fun y hy => by
    obtain ⟨L, hL⟩ := hAinv y hy
    exact (hL ▸ contDiffAt_map_inverse L).comp y (hAs.contDiffAt (hTo.mem_nhds hy))
  have hclosed : ∀ y ∈ B, ∀ u v, fderiv ℝ α y u v = fderiv ℝ α y v u := fun y hy u v => by
    have hT := hTo.mem_nhds (hBT y hy)
    exact fderiv_inverse_symmetric b (Eventually.of_forall hAb)
      (eventually_of_mem hT hAinv) ((hAs.contDiffAt hT).differentiableAt (by simp))
      ((hαs y (hBT y hy)).differentiableAt (by simp))
      (fun i k => fderiv_chartVectorField_comm he (hBT y hy) (hs _ (hrU hy).2) i k) u v
  obtain ⟨F, hF⟩ := (convex_ball y₀ r).exists_forall_hasFDerivAt_of_fderiv_symmetric
    Metric.isOpen_ball (fun y hy => ((hαs y (hBT y hy)).differentiableAt
      (by simp)).differentiableWithinAt) hclosed
  set G : E → E := fun y => F y + (τ p - b.repr (F y₀) 2) • b 2
  have hG : ∀ y ∈ B, HasFDerivAt G (α y) y := fun y hy => (hF y hy).add_const _
  have hGs : ContDiffOn ℝ ∞ G B :=
    (contDiffOn_infty_iff_fderiv_of_isOpen Metric.isOpen_ball).2
      ⟨fun y hy => (hG y hy).differentiableAt.differentiableWithinAt,
        ContDiffOn.congr (fun y hy => (hαs y (hBT y hy)).contDiffWithinAt)
          fun y hy => (hG y hy).fderiv⟩
  -- the last coordinate
  have hτG : ∀ y ∈ B, τ (χ.symm y) = b.repr (G y) 2 := by
    set φ : E → ℝ := fun y => b.coord 2 (G y) - τ (χ.symm y)
    have hτat : ∀ y ∈ B, MDifferentiableAt I 𝓘(ℝ) τ (χ.symm y) := fun y hy =>
      (hτ.contMDiffAt (hU.mem_nhds (hrU hy).2)).mdifferentiableAt (by simp)
    have hφd : ∀ y ∈ B, HasFDerivAt φ (0 : E →L[ℝ] ℝ) y := fun y hy => by
      have hd1 : HasFDerivAt (fun z => b.coord 2 (G z))
          ((b.coord 2).toContinuousLinearMap ∘L α y) y :=
        (b.coord 2).toContinuousLinearMap.hasFDerivAt.comp y (hG y hy)
      have hd2 : DifferentiableAt ℝ (τ ∘ χ.symm) y :=
        mdifferentiableAt_iff_differentiableAt.1 ((hτat y hy).comp y
          ((mdifferentiableOn_extChartAt_symm (I := I) (x := p)).mdifferentiableAt
            (hTo.mem_nhds (hBT y hy))))
      refine (hd1.sub hd2.hasFDerivAt).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun v => ?_
      obtain ⟨a, rfl⟩ : ∃ a, A y a = v := ⟨α y v, (hAinv y (hBT y hy)).self_apply_inverse v⟩
      have h1 : fderiv ℝ (τ ∘ χ.symm) y (A y a) = b.repr a 2 := by
        have h : ∀ k, fderiv ℝ (τ ∘ χ.symm) y (W k y) = (Pi.single 2 1 : Fin 3 → ℝ) k := fun k => by
          rw [← hd _ (hrU hy).2 k]
          exact fderiv_comp_extChartAt_symm_chartVectorField (e k) p (hBT y hy) (hτat y hy)
        simp [A, map_smul, h, Fin.sum_univ_three]
      rw [sub_apply, h1, ContinuousLinearMap.comp_apply,
        show α y (A y a) = a from (hAinv y (hBT y hy)).inverse_apply_self a]
      simp
    intro y hy
    have h := (convex_ball y₀ r).is_const_of_fderivWithin_eq_zero
      (fun z hz => (hφd z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hφd z hz).hasFDerivWithinAt.fderivWithin
        (Metric.isOpen_ball.uniqueDiffOn z hz)) hy (Metric.mem_ball_self hr)
    have h0 : φ y₀ = 0 := by
      simp [φ, G, y₀, χ]
    rw [h0] at h
    simp only [φ, Basis.coord_apply, sub_eq_zero] at h
    exact h.symm
  -- the inverse function
  obtain ⟨L₀, hL₀⟩ := hAinv y₀ hy₀
  have hα0 : α y₀ = (L₀.symm : E →L[ℝ] E) := by simp [α, ← hL₀]
  have hGat : ContDiffAt ℝ ∞ G y₀ :=
    hGs.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  set Φ : OpenPartialHomeomorph E E :=
    (hGat.toOpenPartialHomeomorph G (hα0 ▸ hG y₀ (Metric.mem_ball_self hr))
      (by simp)).restrOpen B Metric.isOpen_ball
  have hΦG : ∀ y, Φ y = G y := fun y => rfl
  have hΦB : ∀ z ∈ Φ.target, Φ.symm z ∈ B := fun z hz => (Φ.map_target hz).2
  have hΦd : ∀ z ∈ Φ.target, ContDiffAt ℝ ∞ Φ.symm z ∧
      ∀ i, fderiv ℝ Φ.symm z (b i) = W i (Φ.symm z) := fun z hz => by
    obtain ⟨L, hL⟩ := hAinv _ (hBT _ (hΦB z hz))
    have h' : HasFDerivAt Φ (L.symm : E →L[ℝ] E) (Φ.symm z) := by
      have h := hG _ (hΦB z hz)
      rw [show α (Φ.symm z) = (L.symm : E →L[ℝ] E) by simp [α, ← hL]] at h
      exact h
    refine ⟨Φ.contDiffAt_symm hz h' (hGs.contDiffAt (Metric.isOpen_ball.mem_nhds (hΦB z hz))),
      fun i => ?_⟩
    rw [(Φ.hasFDerivAt_symm hz h').fderiv, L.symm_symm, hL, hAb]
  let c : OpenPartialHomeomorph M E :=
    { toPartialEquiv := χ
      open_source := isOpen_extChartAt_source p
      open_target := hTo
      continuousOn_toFun := continuousOn_extChartAt p
      continuousOn_invFun := hsym }
  refine ⟨(c.trans Φ).symm, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨hzΦ, hzc⟩ := hz
    exact (((contMDiffOn_extChartAt_symm (I := I) (n := ∞) p).contMDiffAt
      (hTo.mem_nhds hzc)).comp z (hΦd z hzΦ).1.contMDiffAt).contMDiffWithinAt
  · intro z hz i
    obtain ⟨hzΦ, hzc⟩ := hz
    show mfderiv 𝓘(ℝ, E) I (χ.symm ∘ Φ.symm) z (b i) = _
    rw [mfderiv_comp z ((mdifferentiableOn_extChartAt_symm (I := I) (x := p)).mdifferentiableAt
      (hTo.mem_nhds hzc)) ((hΦd z hzΦ).1.contMDiffAt.mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv]
    refine (congrArg (mfderiv 𝓘(ℝ, E) I χ.symm (Φ.symm z)) ((hΦd z hzΦ).2 i)).trans ?_
    exact mfderiv_extChartAt_symm_chartVectorField (e i) p hzc
  · refine ⟨mem_extChartAt_source p, ?_, Metric.mem_ball_self hr⟩
    exact hGat.mem_toOpenPartialHomeomorph_source _ _
  · rintro x ⟨hx, -, hxB⟩
    have := (hrU hxB).2
    have h' : χ.symm (χ x) ∈ U := this
    rwa [χ.left_inv hx] at h'
  · intro z hz
    obtain ⟨hzΦ, -⟩ := hz
    show τ (χ.symm (Φ.symm z)) = _
    rw [hτG _ (hΦB z hzΦ), ← hΦG, Φ.right_inv hzΦ]

end Manifold
