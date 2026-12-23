import Canon.Other.Proofs.Lemmas.Knot.BlackboardDiagram
import Canon.Other.Proofs.Lemmas.Knot.BlackboardWrithe
import Canon.Other.Proofs.Lemmas.Knot.Isotopies
import Canon.Other.Proofs.Lemmas.Knot.LinkingIsotopy
import Canon.Other.Proofs.Lemmas.Knot.Satellite.LoopPattern
import Canon.Other.Proofs.Lemmas.Knot.SatelliteClosure.BlackboardFrame
import Canon.Other.Proofs.Lemmas.Knot.SatelliteClosure.FrameTransport

/-!
# Thin patterns in the blackboard coordinates of a diagram

Coordinates about a knot whose field has framing number zero are carried by an isotopy to the
blackboard coordinates of a diagram of writhe zero, with the same thin patterns.

## Main results

* `Canon.exists_blackboard_isLoopModel`
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff
open Canon.GaussIntegral

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {G : ℝ → ℂ → E}

/-- A pattern with its level carried by a change of parameter is a pattern. -/
theorem IsLoopPattern.reparam {P : ℝ → ℝ × ℂ} (hP : IsLoopPattern P) (h : CircleReparam) :
    IsLoopPattern fun t => (h.toFun (P t).1, (P t).2) := by
  refine ⟨(h.smooth.comp hP.contDiff.fst).prodMk hP.contDiff.snd,
    fun t => by simp [hP.periodic t], fun t t' k e => hP.injective t t' k ?_, fun t e => ?_⟩
  · simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, add_zero] at e ⊢
    exact ⟨h.strictMono.injective (by rw [h.map_add_int]; exact e.1), e.2⟩
  · have hp := (hP.contDiff.differentiable (by simp) t).hasDerivAt
    have hd : HasDerivAt (fun t => (h.toFun (P t).1, (P t).2))
        (deriv h.toFun (P t).1 * (deriv P t).1, (deriv P t).2) t :=
      ((h.differentiable _).hasDerivAt.comp t
        ((ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt t hp)).prodMk
        ((ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt t hp)
    rw [hd.deriv, Prod.ext_iff] at e
    exact hP.deriv_ne_zero t (Prod.ext ((mul_eq_zero.1 e.1).resolve_left (h.deriv_pos _).ne') e.2)

/-- A change of parameter of the level of a pattern keeps its models. -/
theorem isLoopModel_reparam_iff (hG : IsFrameMap G) {P : ℝ → ℝ × ℂ} (hP : IsLoopPattern P)
    {M : Link} (h : CircleReparam) :
    IsLoopModel G (fun t => (h.toFun (P t).1, (P t).2)) M ↔ IsLoopModel G P M := by
  have hG' : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℂ => G y.2.1 y.2.2 := hG.contDiff.comp contDiff_snd
  have hQ : ∀ r : ℝ → ℝ, ContDiff ℝ ∞ r →
      ContDiff ℝ ∞ (uncurry fun u t => ((h.path (r u)).toFun (P t).1, (P t).2)) := fun r hr =>
    (h.contDiff_path.comp ((hr.comp contDiff_fst).prodMk (hP.contDiff.fst.comp contDiff_snd))).prodMk
      (hP.contDiff.snd.comp contDiff_snd)
  have h0 : ∀ t, (h.path 0).toFun t = t := fun t => by simp [CircleReparam.path]
  have h1 : ∀ t, (h.path 1).toFun t = h.toFun t := fun t => by simp [CircleReparam.path]
  constructor <;> intro hM
  · simpa [h0] using IsLoopModel.of_family (G := fun _ => G)
      (P := fun u t => ((h.path u).toFun (P t).1, (P t).2)) hG' (hQ id contDiff_id)
      (fun _ _ => hG) (fun u _ => hP.reparam _) (by simpa [h1] using hM)
  · simpa [h1] using IsLoopModel.of_family (G := fun _ => G)
      (P := fun u t => ((h.path (1 - u)).toFun (P t).1, (P t).2)) hG'
      (hQ (fun u => 1 - u) (contDiff_const.sub contDiff_id))
      (fun _ _ => hG) (fun u _ => hP.reparam _) (by simpa [h0] using hM)

/-- Coordinates about a knot whose field has framing number zero have the thin patterns of the
blackboard coordinates of a diagram of writhe zero of the knot. -/
theorem exists_blackboard_isLoopModel (hG : IsFrameMap G) {K : Knot}
    (hK : K.curve = fun x => G x 0) (h0 : HasPushOffLinking K.curve (frameField G) 0) :
    ∃ (D : LinkDiagram) (M : Link) (e : Fin 1 ≃ Fin M.numComponents),
      D.IsProjectionOf M ∧ D.writhe = 0 ∧ K.1.IsIsotopic M ∧
        ∀ P M₀, IsLoopPattern P → IsLoopModel G P M₀ →
          IsLoopModel (blackboardFrame (M.curve (e 0))) P M₀ := by
  let e₀ : Fin 1 ≃ Fin K.1.numComponents := finCongr (K.2 : K.1.numComponents = 1).symm
  have hcurve : ∀ i, K.1.curve i = fun x => G x 0 := fun i => (Knot.curve_apply K i).trans hK
  let F : SpatialFramedLink :=
    { toLink := K.1
      framing := fun _ => frameField G
      isFraming := fun i => by rw [hcurve i]; exact hG.isFraming_frameField }
  obtain ⟨D, hD⟩ := F.exists_representsFramed
  have hw : D.writhe = 0 := by
    rw [← hD.framingNumber_eq_writhe K.2 (e₀ 0)]
    exact F.framingNumber_eq_of_hasPushOffLinking _ (by
      show HasPushOffLinking (K.1.curve _) (frameField G) 0
      rw [Knot.curve_apply]
      exact h0)
  obtain ⟨M, hM, hMF⟩ := hD
  obtain ⟨π, ψ, g, hψ, hhom⟩ := hMF.symm
  refine ⟨D, M, e₀.trans π, hM, hw, ⟨π, ψ, g, hψ⟩, fun P M₀ hP hmod => ?_⟩
  set γ := M.curve ((e₀.trans π) 0)
  set h := g (e₀ 0)
  have hψ' : ∀ x, ψ.toFun 1 (G x 0) = γ (h.toFun x) := fun x => by
    have := hψ (e₀ 0) x
    rwa [show F.curve (e₀ 0) x = G x 0 from congrFun (hcurve _) x] at this
  have hhom' : AreFramingsHomotopic (fun x => γ (h.toFun x))
      (fun x => fderiv ℝ (ψ.toFun 1) (G x 0) (frameField G x))
      (fun x => blackboardField γ (h.toFun x)) := by
    have := hhom (e₀ 0)
    rwa [show (fun t => fderiv ℝ (ψ.toFun 1) (F.curve (e₀ 0) t) (F.framing (e₀ 0) t)) =
      fun x => fderiv ℝ (ψ.toFun 1) (G x 0) (frameField G x) from funext fun x => by
        rw [show F.curve (e₀ 0) x = G x 0 from congrFun (hcurve _) x]] at this
  set H := fun x ζ => ψ.toFun 1 (G x ζ) with hH
  have hHf : IsFrameMap H := hG.isotopy_comp ψ 1
  have hHm : IsLoopModel H P M₀ := by
    have := (isLoopModel_iff_of_family (G := fun u x ζ => ψ.toFun u (G x ζ)) (M := M₀) hP
      (ψ.smooth.comp (contDiff_fst.prodMk (hG.contDiff.comp contDiff_snd)))
      fun u _ => hG.isotopy_comp ψ u).1 (by simpa [ψ.map_zero] using hmod)
    exact this
  have hfield : frameField H = fun x => fderiv ℝ (ψ.toFun 1) (G x 0) (frameField G x) := by
    funext x
    have hd : HasFDerivAt (uncurry H)
        ((fderiv ℝ (ψ.toFun 1) (G x 0)).comp (fderiv ℝ (uncurry G) (x, 0))) (x, 0) :=
      HasFDerivAt.comp (g := ψ.toFun 1) (f := uncurry G) (x, (0 : ℂ))
        (((ψ.smooth.comp (contDiff_const.prodMk contDiff_id) :
          ContDiff ℝ ∞ (ψ.toFun 1)).differentiable (by simp)) _).hasFDerivAt
        (hG.contDiff.differentiable (by simp) _).hasFDerivAt
    show fderiv ℝ (uncurry H) (x, 0) (0, 1) = _
    rw [hd.fderiv]
    rfl
  have hΦ : IsFamilyInvariant fun G => IsLoopModel G P M₀ := fun _ => isLoopModel_iff_of_family hP
  have hax : (fun x => H x 0) = fun x => γ (h.toFun x) := funext hψ'
  have hlin := (hHf.iff_linFrame hΦ).1 hHm
  rw [hax, hfield] at hlin
  have himm : IsShadowImmersed γ := M.isShadowImmersed hM.1.immersed _
  have hinj : ∀ x x', γ x = γ x' → ∃ k : ℤ, x' = x + k := fun x x' e => (M.eq_imp _ _ _ _ e).2
  have hd : ∀ x, deriv (fun x => γ (h.toFun x)) x = deriv h.toFun x • deriv γ (h.toFun x) :=
    fun x => ((himm.smooth.differentiable (by simp) _).hasDerivAt.scomp x
      (h.differentiable x).hasDerivAt).deriv
  have hpos : ∀ x, 0 < triple (deriv (fun x => γ (h.toFun x)) x)
      (blackboardField γ (h.toFun x)) !₂[0, 0, 1] := fun x => by
    have e : triple (deriv h.toFun x • deriv γ (h.toFun x)) (blackboardField γ (h.toFun x))
        !₂[0, 0, 1] =
          deriv h.toFun x * (deriv γ (h.toFun x) 0 ^ 2 + deriv γ (h.toFun x) 1 ^ 2) := by
      rw [← triple_blackboard (γ := γ)]
      simp [triple_def]
      ring
    rw [hd, e]
    exact mul_pos (h.deriv_pos x) (himm.sq_pos _)
  have hbb := (hΦ.linFrame_iff (c := fun x => γ (h.toFun x)) (A := fun x => fderiv ℝ (ψ.toFun 1) (G x 0) (frameField G x))
    (B := fun x => fderiv ℝ (uncurry H) (x, 0) (0, Complex.I)) (B' := fun _ => !₂[0, 0, 1])
    (himm.smooth.comp h.smooth) (periodic_comp_circleReparam himm.periodic h)
    (fun x => by
      rw [hd]
      exact smul_ne_zero (h.deriv_pos x).ne' (deriv_ne_zero_of_isShadowImmersed himm _))
    (fun x x' e => by
      obtain ⟨k, hk⟩ := hinj _ _ e
      exact ⟨k, h.strictMono.injective (by rw [h.map_add_int]; exact hk)⟩)
    (hHf.contDiff_fderiv_apply _) (hHf.periodic_fderiv_apply _) contDiff_const (fun _ => rfl)
    (fun x => by
      have := hHf.triple_pos x
      rw [← hHf.deriv_axis, hax] at this
      rwa [← congrFun hfield x])
    hpos hhom').1 hlin
  refine (isLoopModel_reparam_iff (isFrameMap_blackboardFrame himm hinj) hP h).1 ?_
  exact hbb

end Canon
