import Canon.Other.Proofs.Lemmas.Knot.FramingReversal
import Canon.Other.Proofs.Lemmas.Knot.Isotopies
import Canon.Other.Proofs.Lemmas.Knot.SatelliteClosure.LinearFrame

/-!
# Frame maps moved along isotopies of their axes

A frame map may be run backwards, and it follows an isotopy and a change of parameter of its
axis. Neither changes the linking of its field with the axis.

## Main definitions

* `Canon.frameFlip`: a frame map run backwards.

## Main results

* `Canon.IsFrameMap.flip`, `Canon.IsFrameMap.hasPushOffLinking_flip`.
* `Canon.IsFrameMap.exists_transport`: the frame map at the end of an isotopy.
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff ComplexConjugate
open Canon.GaussIntegral

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Coordinates run backwards: both the axis and the plane are reflected. -/
def frameFlip (G : ℝ → ℂ → E) (x : ℝ) (ζ : ℂ) : E := G (-x) (conj ζ)

/-- The linear change of coordinates of a flip. -/
private def flipMap : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
  (-ContinuousLinearMap.fst ℝ ℝ ℂ).prod
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))

namespace IsFrameMap

variable {G : ℝ → ℂ → E} (hG : IsFrameMap G)

include hG

lemma fderiv_flip (x : ℝ) : fderiv ℝ (uncurry (frameFlip G)) (x, 0) =
    (fderiv ℝ (uncurry G) (-x, 0)).comp flipMap := by
  have e : flipMap (x, 0) = (-x, 0) := by simp [flipMap]
  have h := (e ▸ (hG.contDiff.differentiable (by simp) (-x, 0)).hasFDerivAt :
    HasFDerivAt (uncurry G) (fderiv ℝ (uncurry G) (-x, 0)) (flipMap (x, 0))).comp (x, (0 : ℂ))
      flipMap.hasFDerivAt
  exact h.fderiv

/-- A frame map run backwards is one. -/
theorem flip : IsFrameMap (frameFlip G) := by
  refine ⟨hG.contDiff.comp flipMap.contDiff, fun x ζ => ?_, fun x x' e => ?_, fun x => ?_⟩
  · simp only [frameFlip]
    rw [← hG.periodic (-(x + 1)), show -(x + 1) + 1 = -x by ring]
  · simp only [frameFlip, map_zero] at e
    obtain ⟨k, hk⟩ := hG.injective_axis _ _ e
    exact ⟨-k, by push_cast; linarith⟩
  · have h := hG.triple_pos (-x)
    simp only [hG.fderiv_flip, ContinuousLinearMap.comp_apply, flipMap]
    simp [triple_def] at h ⊢
    have e₁ : ((-1 : ℝ), (0 : ℂ)) = -((1 : ℝ), (0 : ℂ)) := by simp
    have e₂ : ((0 : ℝ), -Complex.I) = -((0 : ℝ), Complex.I) := by simp
    simp only [e₁, e₂, map_neg, PiLp.neg_apply]
    linarith

/-- The field of a frame map run backwards is the field run backwards. -/
lemma frameField_flip : frameField (frameFlip G) = fun x => frameField G (-x) :=
  funext fun x => by simp [frameField, hG.fderiv_flip, flipMap]

/-- Running backwards keeps the linking of the field with the axis. -/
theorem hasPushOffLinking_flip {k : ℤ}
    (h : HasPushOffLinking (fun x => G x 0) (frameField G) k) :
    HasPushOffLinking (fun x => frameFlip G x 0) (frameField (frameFlip G)) k := by
  have hi : ∀ _u : ℝ, ∀ s t, G s 0 = G t 0 → ∃ k : ℤ, t = s + k := fun _ => hG.injective_axis
  have hf : ContDiff ℝ ∞ (uncurry fun (_ : ℝ) x => G x 0) := hG.contDiff_axis.comp contDiff_snd
  have hv : ContDiff ℝ ∞ (uncurry fun _ : ℝ => frameField G) :=
    hG.isFraming_frameField.smooth.comp contDiff_snd
  have h0 := eventually_areDisjointLoops_pushOff (Γ := fun (_ : ℝ) x => G x 0)
    (W := fun _ => frameField G) hf hv (fun _ => hG.periodic_axis)
    (fun _ => hG.isFraming_frameField.periodic) hi (fun _ => hG.deriv_axis_ne_zero)
    (fun _ => hG.isFraming_frameField.ne_smul_deriv)
  have hd : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      AreDisjointLoops (fun x => G x 0) fun x => G x 0 + ε • frameField G x :=
    (h0.filter_mono (nhdsGT_le_nhdsNE 0)).mono fun _ h => h 0 (left_mem_Icc.2 zero_le_one)
  rw [hG.frameField_flip, show (fun x => frameFlip G x 0) = fun x => G (-x) 0 from
    funext fun x => by simp [frameFlip]]
  exact HasPushOffLinking.comp_neg (γ := fun x => G x 0) (v := frameField G) hd h

end IsFrameMap

/-- Along a family of frame maps the linking of the field with the axis is constant. -/
theorem hasPushOffLinking_of_frameFamily {G : ℝ → ℝ → ℂ → E}
    (hG : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℂ => G y.1 y.2.1 y.2.2) (hGf : ∀ u, IsFrameMap (G u))
    {k : ℤ} (h : HasPushOffLinking (fun x => G 0 x 0) (frameField (G 0)) k) :
    HasPushOffLinking (fun x => G 1 x 0) (frameField (G 1)) k := by
  refine HasPushOffLinking.of_family (Γ := fun u x => G u x 0) (W := fun u => frameField (G u))
    (hG.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))) ?_
    (fun u => (hGf u).periodic_axis) (fun u => (hGf u).injective_axis)
    (fun u => (hGf u).deriv_axis_ne_zero) (fun u => (hGf u).isFraming_frameField) h
  have e : (uncurry fun u => frameField (G u)) = fun y : ℝ × ℝ =>
      fderiv ℝ (fun y : ℝ × ℝ × ℂ => G y.1 y.2.1 y.2.2) (y.1, y.2, 0) (0, 0, 1) :=
    funext fun y => by simp [frameField, fderiv_slice hG, uncurry]
  rw [e]
  exact ((hG.fderiv_right (by simp)).comp
    (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))).clm_apply contDiff_const

namespace IsFrameMap

variable {G : ℝ → ℂ → E}

/-- A frame map moved by a stage of an isotopy is one. -/
theorem isotopy_comp (hG : IsFrameMap G) (ψ : AmbientIsotopy) (u : ℝ) :
    IsFrameMap fun x ζ => ψ.toFun u (G x ζ) := by
  have hψ := ψ.smooth.comp (contDiff_prodMk_right (𝕜 := ℝ) (n := ∞) u)
  refine ⟨hψ.comp hG.contDiff, fun x ζ => congrArg (ψ.toFun u) (hG.periodic x ζ),
    fun x x' e => hG.injective_axis x x'
      (by simpa [ψ.left_inv] using congrArg (ψ.invFun u) e), fun x => ?_⟩
  have h := ((hψ.differentiable (by simp) (G x 0)).hasFDerivAt.comp (x, (0 : ℂ))
    (hG.contDiff.differentiable (by simp) (x, 0)).hasFDerivAt).fderiv
  have e : (uncurry fun x ζ => ψ.toFun u (G x ζ)) = ψ.toFun u ∘ uncurry G := rfl
  rw [e]
  simp only [comp_def, uncurry_apply_pair] at h ⊢
  rw [h]
  simp only [ContinuousLinearMap.comp_apply, triple_map]
  exact mul_pos (ψ.det_fderiv_pos u _) (hG.triple_pos x)

/-- A frame map in another parameter of its axis is one. -/
theorem comp_reparam (hG : IsFrameMap G) (g : CircleReparam) :
    IsFrameMap fun x ζ => G (g.toFun x) ζ := by
  refine ⟨hG.contDiff.comp ((g.smooth.comp contDiff_fst).prodMk contDiff_snd), fun x ζ => ?_,
    fun x x' e => ?_, fun x => ?_⟩
  · rw [g.map_add_one, hG.periodic]
  · obtain ⟨k, hk⟩ := hG.injective_axis _ _ e
    exact ⟨k, g.strictMono.injective (by rw [hk, g.map_add_int])⟩
  · have hd : HasFDerivAt (fun y : ℝ × ℂ => (g.toFun y.1, y.2))
        ((deriv g.toFun x • ContinuousLinearMap.fst ℝ ℝ ℂ).prod
          (ContinuousLinearMap.snd ℝ ℝ ℂ)) (x, 0) :=
      ((g.differentiable x).hasDerivAt.comp_hasFDerivAt ((x, 0) : ℝ × ℂ) hasFDerivAt_fst).prodMk
        hasFDerivAt_snd
    have h := ((hG.contDiff.differentiable (by simp) (g.toFun x, 0)).hasFDerivAt.comp
      (x, (0 : ℂ)) hd).fderiv
    have e : (uncurry fun x ζ => G (g.toFun x) ζ) =
        uncurry G ∘ fun y : ℝ × ℂ => (g.toFun y.1, y.2) := rfl
    rw [e, h]
    set D := fderiv ℝ (uncurry G) (g.toFun x, 0)
    have h₁ : D (deriv g.toFun x, 0) = deriv g.toFun x • D (1, 0) := by
      rw [← map_smul]; simp
    have := mul_pos (g.deriv_pos x) (hG.triple_pos (g.toFun x))
    simp [h₁]
    simp [D, triple_def] at this ⊢
    linarith

/-- An isotopy and a change of parameter carry a frame map to one along the new axis, with the
same linking of the field, whose models are models of the first. -/
theorem exists_transport (hG : IsFrameMap G) {γ : ℝ → E} (ψ : AmbientIsotopy) (g : CircleReparam)
    (H : ∀ t, ψ.toFun 1 (G t 0) = γ (g.toFun t)) {k : ℤ}
    (hk : HasPushOffLinking (fun x => G x 0) (frameField G) k) :
    ∃ G', IsFrameMap G' ∧ (fun x => G' x 0) = γ ∧ HasPushOffLinking γ (frameField G') k ∧
      ∀ {q : ℕ} {w : ℝ → ℂ} {M : Link}, 0 < q → ContDiff ℝ ∞ w → IsSeparatedPattern q w →
        IsPatternModel G' q w M → IsPatternModel G q w M := by
  set G₁ : ℝ → ℝ → ℂ → E := fun u x ζ => ψ.toFun u (G x ζ)
  set G₂ : ℝ → ℝ → ℂ → E := fun u x ζ => G₁ 1 ((g.symm.path u).toFun x) ζ
  have h₁f : ∀ u, IsFrameMap (G₁ u) := hG.isotopy_comp ψ
  have h₂f : ∀ u, IsFrameMap (G₂ u) := fun u => (h₁f 1).comp_reparam _
  have h₁ : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℂ => G₁ y.1 y.2.1 y.2.2 :=
    ψ.smooth.comp (contDiff_fst.prodMk (hG.contDiff.comp contDiff_snd))
  have h₂ : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℂ => G₂ y.1 y.2.1 y.2.2 :=
    (h₁f 1).contDiff.comp ((g.symm.contDiff_path.comp
      (contDiff_fst.prodMk contDiff_snd.fst)).prodMk contDiff_snd.snd)
  have e₁ : G₁ 0 = G := by funext x ζ; simp [G₁, ψ.map_zero]
  have e₂ : G₂ 0 = G₁ 1 := by funext x ζ; simp [G₂, CircleReparam.path]
  have hax : (fun x => G₂ 1 x 0) = γ := by
    funext x
    simp [G₂, G₁, CircleReparam.path, H, CircleReparam.symm, CircleReparam.toFun_symm]
  refine ⟨G₂ 1, h₂f 1, hax, ?_, fun hq hw hws h => ?_⟩
  · have h0 := hasPushOffLinking_of_frameFamily h₁ h₁f (k := k) (by simpa [e₁] using hk)
    have h1 := hasPushOffLinking_of_frameFamily h₂ h₂f (k := k) (by simpa [e₂] using h0)
    rwa [hax] at h1
  · have h' := (isPatternModel_iff_of_family hq hw hws h₂ fun u _ => h₂f u).2 h
    rw [e₂] at h'
    have h'' := (isPatternModel_iff_of_family hq hw hws h₁ fun u _ => h₁f u).2 h'
    rwa [e₁] at h''

end IsFrameMap

end Canon
