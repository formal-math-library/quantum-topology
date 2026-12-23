import Canon.Lemmas.Bordism.Higher.LocalEquation
import Canon.Lemmas.Bordism.Higher.TangentSpace
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Smooth graphs in zero sets and in submanifolds

A smooth map with bijective derivative at a point has a smooth inverse between neighbourhoods.
Consequently a submanifold is, near each of its points, the graph of a smooth section of any
linear map that completes the derivative of a local equation to a bijection.

## Main results

* `TangleGeneral.exists_smoothLocalInverse`: the inverse function, smooth on an open set.
* `TangleGeneral.exists_smoothGraph`: submanifolds as smooth graphs.
* `TangleGeneral.exists_smoothZeroSection`: zeros of a map with bijective partial derivative.
* `TangleGeneral.exists_smoothZeroGraph`: zeros of a function with nonzero time derivative.
-/

open Set Filter HigherBord
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A map that is smooth on an open set and has bijective derivative at a point of it has, between
neighbourhoods of the point and of its value, a smooth inverse. -/
theorem exists_smoothLocalInverse {f : E → F} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {x : E} (hx : x ∈ U) (hbij : Function.Bijective (fderiv ℝ f x)) :
    ∃ (V : Set E) (W : Set F) (g : F → E), IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ IsOpen W ∧ f x ∈ W ∧
      ContDiffOn ℝ ∞ g W ∧ (∀ v ∈ V, f v ∈ W ∧ g (f v) = v) ∧
        ∀ w ∈ W, g w ∈ V ∧ f (g w) = w := by
  have hat : ∀ y ∈ U, ContDiffAt ℝ ∞ f y := fun y hy => hf.contDiffAt (hU.mem_nhds hy)
  let A : E ≃L[ℝ] F := (LinearEquiv.ofBijective (fderiv ℝ f x).toLinearMap
    hbij).toContinuousLinearEquiv
  have hA : HasFDerivAt f (A : E →L[ℝ] F) x :=
    ((hat x hx).differentiableAt (by simp)).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun _ => rfl)
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  let P := (hat x hx).toOpenPartialHomeomorph f hA (by simp)
  let S : Set E := P.source ∩ (U ∩ fderiv ℝ f ⁻¹' range ((↑) : (E ≃L[ℝ] F) → E →L[ℝ] F))
  have hS : IsOpen S := P.open_source.inter
    ((hf.continuousOn_fderiv_of_isOpen hU (by simp)).isOpen_inter_preimage hU
      ContinuousLinearEquiv.isOpen)
  have hxS : x ∈ S :=
    ⟨(hat x hx).mem_toOpenPartialHomeomorph_source hA (by simp), hx, A, hA.fderiv.symm⟩
  have hW : IsOpen (P.target ∩ P.symm ⁻¹' S) := P.isOpen_inter_preimage_symm hS
  have hmaps : ∀ v ∈ S, f v ∈ P.target ∩ P.symm ⁻¹' S ∧ P.symm (f v) = v := fun v hv => by
    have h : P.symm (f v) = v := P.left_inv hv.1
    exact ⟨⟨P.map_source hv.1, by rw [mem_preimage, h]; exact hv⟩, h⟩
  refine ⟨S, P.target ∩ P.symm ⁻¹' S, P.symm, hS, hxS, fun v hv => hv.2.1, hW, (hmaps x hxS).1,
    fun w hw => ?_, hmaps, fun w hw => ⟨hw.2, P.right_inv hw.1⟩⟩
  obtain ⟨-, hwU, B, hB⟩ := hw.2
  refine (P.contDiffAt_symm hw.1 (f₀' := B) ?_ (hat _ hwU)).contDiffWithinAt
  rw [hB]
  exact ((hat _ hwU).differentiableAt (by simp)).hasFDerivAt

/-- Near a point of a set with a local equation, a linear map that completes the derivative of the
equation to a bijection identifies the set with the values of a smooth section of it. -/
theorem exists_smoothGraph {M : Set E} {x : E} {c : ℕ} {φ : E → Fin c → ℝ}
    (hφ : IsLocalEquation M x φ) (hx : x ∈ M) (p : E →L[ℝ] F)
    (hp : Function.Bijective ((fderiv ℝ φ x).prod p)) :
    ∃ (V : Set E) (B : Set F) (g : F → E), IsOpen V ∧ x ∈ V ∧ IsOpen B ∧ p x ∈ B ∧
      ContDiffOn ℝ ∞ g B ∧ g (p x) = x ∧ (∀ b ∈ B, g b ∈ M ∩ V ∧ p (g b) = b) ∧
        ∀ y ∈ M ∩ V, p y ∈ B ∧ g (p y) = y := by
  have hx0 := hφ.apply_eq_zero hx
  obtain ⟨hsm, -, U, hU, hxU, hMU⟩ := hφ
  have hd : fderiv ℝ (fun e => (φ e, p e)) x = (fderiv ℝ φ x).prod p :=
    ((hsm.differentiable (by simp) x).hasFDerivAt.prodMk p.hasFDerivAt).fderiv
  obtain ⟨V, W, g, hV, hxV, hVU, hW, hxW, hg, hleft, hright⟩ :=
    exists_smoothLocalInverse hU (hsm.prodMk p.contDiff).contDiffOn hxU (by rwa [hd])
  have hzero : ∀ y ∈ M ∩ V, φ y = 0 := fun y hy =>
    ((Set.ext_iff.1 hMU y).1 ⟨hy.1, hVU hy.2⟩).1
  have hj : ContDiff ℝ ∞ fun b : F => ((0 : Fin c → ℝ), b) := contDiff_const.prodMk contDiff_id
  refine ⟨V, (fun b => ((0 : Fin c → ℝ), b)) ⁻¹' W, fun b => g (0, b), hV, hxV,
    hW.preimage hj.continuous, ?_, hg.comp hj.contDiffOn fun b hb => hb, ?_, fun b hb => ?_,
    fun y hy => ?_⟩
  · show ((0 : Fin c → ℝ), p x) ∈ W
    rwa [← hx0]
  · rw [← hx0]
    exact (hleft x hxV).2
  · obtain ⟨hgV, he⟩ := hright _ hb
    refine ⟨⟨((Set.ext_iff.1 hMU _).2 ⟨congrArg Prod.fst he, hVU hgV⟩).1, hgV⟩,
      congrArg Prod.snd he⟩
  · obtain ⟨hW', he⟩ := hleft y hy.2
    rw [hzero y hy] at hW' he
    exact ⟨hW', he⟩

/-- Near a zero at which the derivative in the first variable is bijective, the zeros of a map
which is smooth on an open set are the graph of a smooth map of the second variable. -/
theorem exists_smoothZeroSection {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] {f : A × E → B}
    {U : Set (A × E)} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {b : A × E} (hb : b ∈ U)
    (hfb : f b = 0) (hd : Function.Bijective fun a => fderiv ℝ f b (a, 0)) :
    ∃ (θ η : ℝ) (c : E → A), 0 < θ ∧ 0 < η ∧ ContDiffOn ℝ ∞ c (Metric.ball b.2 η) ∧ c b.2 = b.1 ∧
      (∀ s ∈ Metric.ball b.2 η, c s ∈ Metric.ball b.1 θ) ∧
        ∀ s ∈ Metric.ball b.2 η, ∀ a ∈ Metric.ball b.1 θ,
          (a, s) ∈ U ∧ (f (a, s) = 0 ↔ a = c s) := by
  have hΦ : fderiv ℝ (fun q : A × E => (f q, q.2)) b =
      (fderiv ℝ f b).prod (ContinuousLinearMap.snd ℝ A E) :=
    (((hf.contDiffAt (hU.mem_nhds hb)).differentiableAt (by simp)).hasFDerivAt.prodMk
      hasFDerivAt_snd).fderiv
  have hbij : Function.Bijective ((fderiv ℝ f b).prod (ContinuousLinearMap.snd ℝ A E)) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun q hq => ?_, fun w => ?_⟩
    · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hq
      have hq' : q = (q.1, 0) := Prod.ext rfl (by simpa using h₂)
      have h0 : fderiv ℝ f b (q.1, 0) = fderiv ℝ f b (0, 0) := by
        rw [← hq', Prod.mk_zero_zero, map_zero]; exact h₁
      rw [hq', hd.1 h0]
      exact Prod.mk_zero_zero
    · obtain ⟨a, ha : fderiv ℝ f b (a, 0) = _⟩ := hd.2 (w.1 - fderiv ℝ f b (0, w.2))
      refine ⟨(a, w.2), Prod.ext ?_ rfl⟩
      rw [show ((a, w.2) : A × E) = (a, 0) + (0, w.2) by simp, ContinuousLinearMap.prod_apply,
        map_add, ha]
      simp
  obtain ⟨V, W, g, hV, hbV, hVU, hW, hbW, hg, hleft, hright⟩ := exists_smoothLocalInverse hU
    (f := fun q : A × E => (f q, q.2)) (hf.prodMk contDiff_snd.contDiffOn) hb (by rwa [hΦ])
  obtain ⟨θ, hθ, hθV⟩ := Metric.isOpen_iff.1 hV b hbV
  have hj : ContDiff ℝ ∞ fun s : E => ((0 : B), s) := contDiff_const.prodMk contDiff_id
  let c : E → A := fun s => (g (0, s)).1
  have hc : ContDiffOn ℝ ∞ c ((fun s : E => ((0 : B), s)) ⁻¹' W) :=
    contDiff_fst.comp_contDiffOn (hg.comp hj.contDiffOn fun s hs => hs)
  have hcb : c b.2 = b.1 := by
    show (g (0, b.2)).1 = b.1
    rw [← hfb, (hleft b hbV).2]
  obtain ⟨η, hη, hηO⟩ := Metric.isOpen_iff.1
    (hc.continuousOn.isOpen_inter_preimage (hW.preimage hj.continuous)
      (Metric.isOpen_ball (x := b.1) (ε := θ))) b.2
    ⟨by show ((0 : B), b.2) ∈ W; rw [← hfb]; exact hbW,
      by rw [mem_preimage, hcb]; exact Metric.mem_ball_self hθ⟩
  refine ⟨θ, min η θ, c, hθ, lt_min hη hθ,
    hc.mono fun s hs => (hηO (Metric.ball_subset_ball (min_le_left _ _) hs)).1, hcb,
    fun s hs => (hηO (Metric.ball_subset_ball (min_le_left _ _) hs)).2, fun s hs a ha => ?_⟩
  have haV : (a, s) ∈ V := hθV <| by
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt ha (lt_of_lt_of_le hs (min_le_right _ _))
  refine ⟨hVU haV, fun h => ?_, fun h => ?_⟩
  · have e := (hleft _ haV).2
    show a = (g (0, s)).1
    rw [← h, e]
  · obtain ⟨-, e⟩ := hright _ (hηO (Metric.ball_subset_ball (min_le_left _ _) hs)).1
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    rw [← show g (0, s) = (a, s) from Prod.ext h.symm e₂]
    exact e₁

/-- Near a zero at which its time derivative is not zero, the zeros of a function of a time and a
parameter which is smooth on an open set are the graph of a smooth function of the parameter. -/
theorem exists_smoothZeroGraph {f : ℝ × E → ℝ} {U : Set (ℝ × E)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {b : ℝ × E} (hb : b ∈ U) (hfb : f b = 0)
    (hd : fderiv ℝ f b (1, 0) ≠ 0) :
    ∃ (θ η : ℝ) (c : E → ℝ), 0 < θ ∧ 0 < η ∧ ContDiffOn ℝ ∞ c (Metric.ball b.2 η) ∧ c b.2 = b.1 ∧
      (∀ s ∈ Metric.ball b.2 η, c s ∈ Metric.ball b.1 θ) ∧
        ∀ s ∈ Metric.ball b.2 η, ∀ a ∈ Metric.ball b.1 θ,
          (a, s) ∈ U ∧ (f (a, s) = 0 ↔ a = c s) := by
  refine exists_smoothZeroSection hU hf hb hfb ?_
  have h : (fun a : ℝ => fderiv ℝ f b (a, 0)) = fun a => a * fderiv ℝ f b (1, 0) :=
    funext fun a => by
      rw [← smul_eq_mul, ← map_smul]
      simp
  rw [h]
  exact mulRight_bijective₀ _ hd

end TangleGeneral
