/-
The fluxes of paths through the velocities of one-forms between a moving one and its late end.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FieldsBetween
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedZeros
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RigidEnergy
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RigidSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SmallerMotion
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StoppedEnergy
import Canon.Lemmas.SeibergWitten.VortexSurface.ReversedFlux

/-!
# Fluxes along the one-forms of a rigid surface

A rigid surface has a moving one-form. The one-forms between it and its late end join this motion to
the constant one. The flux of a path through their velocities is a continuous function of the ratio,
up to the flux of the difference of its curvature from that of the vacua.

## Main results

* `SeibergWitten.HeegaardPlug.integral_deriv_stoppedForm_reverseField`: paths read backwards.
* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.exists_curvatureFlux_eq`: the function.
-/

open Filter HeegaardFloer Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexSurface Topology
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The flux of a path through the velocity of a stopped one-form, read backwards. -/
theorem integral_deriv_stoppedForm_reverseField {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} [MeasurableSpace M] [BorelSpace M]
    {e f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    {u v : (x : M) → TangentSpace (𝓡 3) x} (h : AreOpposite f e v u 0 0)
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (G : ℝ → ExactField o)
    {G₁ : ExactField o} (hG : G₁.frame = e) (G₂ : ExactField o) (R : ℝ)
    (z : ℝ → MonopoleFloer.Field M) (A : ℝ → M → Fin 3 → ℝ) :
    ∫ t, ∫ y, deriv (fun t => stoppedForm e G G₁ G₂ R t y) t ⬝ᵥ
      (starCurvature he u (reverseField z t).1 y - A (-t) y) ∂frameVolume e =
    ∫ t, ∫ y, deriv (fun t => stoppedForm f G G₁ G₂ R (-t) y) t ⬝ᵥ
      (starCurvature hf v (z t).1 y - A t y) ∂frameVolume f := by
  have hG' (k : Fin 3) (x : M) : f k x = -G₁.frame k x := by rw [hG, h.frame, neg_neg]
  have h1 (t : ℝ) (x : M) : deriv (fun t => stoppedForm e G G₁ G₂ R t x) t =
      deriv (fun t => stoppedForm f G G₁ G₂ R (-t) x) (-t) := by
    rw [deriv_comp_neg fun t => stoppedForm f G G₁ G₂ R t x, neg_neg]
    simp only [stoppedForm_opposite hG', deriv.fun_neg, hG, neg_neg]
  have h2 (t : ℝ) : starCurvature he u (reverseField z t).1 = starCurvature hf v (z (-t)).1 :=
    h.starCurvature hf he _
  simp only [h1, h2, h.frameVolume hf]
  exact integral_neg_eq_self (fun t => ∫ y, deriv (fun t => stoppedForm f G G₁ G₂ R (-t) y) t ⬝ᵥ
    (starCurvature hf v (z t).1 y - A t y) ∂frameVolume f) volume

section

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {F : ℝ → ExactField o} {A : Set Y}
  {G G' : ExactField o}

/-- **The flux of a path** in the opposite frame. -/
private theorem IsMovingField.curvatureFlux_sub_eq (hF : IsMovingField F A G G')
    {e f : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ}
    {u v : (x : Y) → TangentSpace (𝓡 3) x} (ho : AreOpposite f e v u 0 0) (hGe : G.frame = e)
    {R : ℝ} (hR : 0 ≤ R) (h0 : ∀ t y, stoppedField F G G' R t y = 0 → ∀ᶠ z in 𝓝 y,
      (∀ s, (F s).form z = G.form z) ∧ G'.form z = G.form z)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    {W : ℝ → Y → Fin 3 → ℝ} {τ : ℝ → Y → Fin 3 → Fin 3 → ℝ}
    (hW : ∀ t, IsVacuumData he u (stoppedField F G G' R (-t)) (W t) (τ t)) {g : Y → ℝ}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ g) {H H' : ExactField o} (hH : H.HasMildZeros)
    (hH' : H'.HasMildZeros) (hHG : H.frame = e ∧ H.field = G.field ∧
      H.form = G.form + differential (𝓡 3) g)
    (hHG' : H'.frame = e ∧ H'.field = G'.field ∧ H'.form = G'.form + differential (𝓡 3) g)
    {b b' : ℝ} (hb : H.IsZeroEnergy (direction he u) b)
    (hb' : H'.IsZeroEnergy (direction he u) b') {z : ℝ → MonopoleFloer.Field Y}
    (hz : IsSmoothFamily z) :
    let α t y := deriv (fun t => stoppedForm f F G G' R (-t) y) t
    curvatureFlux hf v α z - curvatureFlux hf v α 0 = 4 * Real.pi * (b' - b) +
      ∫ t, ∫ y, α t y ⬝ᵥ (starCurvature hf v (z t).1 y - W t y) ∂frameVolume f := by
  intro α
  have hfG (k : Fin 3) (x : Y) : f k x = -G.frame k x := by rw [hGe, ho.frame, neg_neg]
  have hd : direction hf v = direction he u := (ho.direction hf he).symm
  have hz' : IsSmoothFamily (reverseField z) := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun p : ℝ × Y =>
        (-p.1, p.2) := (contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    exact ⟨(hz.1.comp h1).neg, hz.2.comp h1⟩
  have h1 := hF.integral_flux_sub_eq hGe hR h0 hn hn1 (W := fun t => W (-t)) (τ := fun t => τ (-t))
    (fun t => by simpa only [neg_neg] using hW (-t)) hg hH hH' hHG hHG' hb hb' hz'
  have h2 := integral_deriv_stoppedForm_reverseField ho hf he F hGe G' R z
  have h3 : starCurvature he u 0 = starCurvature hf v 0 := by
    rw [← ho.starCurvature hf he 0, neg_zero]
  dsimp only at h1
  rw [h2 W, h3, h2 fun _ => starCurvature hf v 0] at h1
  rw [← h1]
  refine curvatureFlux_sub (z' := 0) (hd ▸ hn) ?_ (R := R + 1) (fun t ht => funext fun x => ?_) hz
    ⟨contMDiff_const, contMDiff_const⟩
  · have h4 : IsSmoothFunctionFamily fun t x => stoppedForm f F G G' R (-t) x :=
      (hF.isSmoothFunctionFamily_stoppedForm hfG R).comp ((contDiff_neg.contMDiff.comp
        contMDiff_fst).prodMk contMDiff_snd)
    exact h4.deriv
  · have h4 := deriv_comp_neg (fun t => stoppedForm f F G G' R t x) t
    rw [deriv_stoppedForm_of_lt f F G G' hR (by rwa [abs_neg]), neg_zero] at h4
    exact h4

end

variable {M S : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M}
  {ι : S → M} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)}
  {T L w d : ℝ} {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {K κ ℓ η δ₁ η₁ : ℝ} {C : ℕ → ℝ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {q : ℂ → SymmetricProductSpace S g}
  {x : SymmetricProductSpace S g} {k m n : ℕ} {σ₀ : Option ℂ}

omit [ConnectedSpace M] in
/-- Near the zeros of the fields between a field that follows a surface and its late end the
one-forms do not move. -/
private theorem eventually_form_eq (R : N.RigidSurface K κ ℓ C η q u G₁ G₂ x k m n δ₁ η₁ σ₀)
    {s S : ℝ} (hs : s ∈ Icc 0 1) (hS : 0 ≤ S) {t : ℝ} {y : M}
    (hy : AffineMap.lineMap G₂.field (stoppedField R.field G₁ G₂ S t) s y = 0) :
    ∀ᶠ z in 𝓝 y, (∀ t, (R.field t).form z = G₁.form z) ∧ G₂.form z = G₁.form z := by
  have hN := N.contMDiff.continuous
  have h1 : N.field y = 0 := by
    by_contra h
    have h2 : 0 < N.field y ⬝ᵥ N.field y := (Finset.sum_nonneg fun _ _ =>
      mul_self_nonneg _).lt_of_ne fun h0 => h (dotProduct_self_eq_zero.1 h0.symm)
    have h3 := R.isMovingField.lineMap_mem (x := y)
      (K := {v | min (15 / 16) (N.field y ⬝ᵥ N.field y) ≤ N.field y ⬝ᵥ v})
      (convex_halfSpace_ge ⟨dotProduct_add _, fun c => dotProduct_smul c _⟩ _)
      (isClosed_le continuous_const (continuous_const.dotProduct continuous_id)) (fun t => by
        obtain h3 | ⟨-, h3⟩ := R.isGuided.field_eq_or t y
        · rw [h3]
          exact min_le_right (15 / 16) (N.field y ⬝ᵥ N.field y)
        · exact (min_le_left _ _).trans (h3.trans_eq (dotProduct_comm _ _))) hS hs t
    rw [hy, mem_ofPred_eq, dotProduct_zero] at h3
    exact h3.not_gt (lt_min (by norm_num) h2)
  filter_upwards [(hN.dotProduct hN).continuousAt.eventually_lt continuousAt_const
    (show N.field y ⬝ᵥ N.field y < 1 by simp [h1])] with z hz
  have h3 (j) (p) (hp : p ∈ N.strip η j) : N.line j p ≠ z := by
    rintro rfl
    exact hz.ne (R.isGuided.isLineMap j p hp).dotProduct_self
  obtain ⟨x', hx'⟩ := R.exists_isStill
  have h4 (i : Fin 2) : (![G₁, G₂] i).form z = N.form z :=
    (hx' i).1.form_eq z (by simpa using h3)
  exact ⟨fun t => (R.isGuided.form_eq t z fun j p hp _ => h3 j p hp).trans (h4 0).symm,
    (h4 1).trans (h4 0).symm⟩

omit [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- The flux through the velocity of one-forms between a path and a fixed one-form. -/
private theorem curvatureFlux_lineMap {f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
    (v : (x : M) → TangentSpace (𝓡 3) x) (r s : ℝ) (w : M → Fin 3 → ℝ) (ζ : ℝ → M → Fin 3 → ℝ)
    (z : ℝ → MonopoleFloer.Field M) :
    curvatureFlux hf v (fun t y => deriv (fun t => (r • AffineMap.lineMap w (ζ t) s) y) t) z =
      r * (s * curvatureFlux hf v (fun t y => deriv (fun t => ζ t y) t) z) := by
  have h1 (t : ℝ) (y : M) : deriv (fun t => (r • AffineMap.lineMap w (ζ t) s) y) t =
      (r * s) • deriv (fun t => ζ t y) t := by
    have h2 (t : ℝ) : (r • AffineMap.lineMap w (ζ t) s) y =
        (r * (1 - s)) • w y + (r * s) • ζ t y := by
      rw [AffineMap.lineMap_apply_module]
      simp only [Pi.smul_apply, Pi.add_apply]
      module
    simp only [h2, deriv_const_add]
    exact deriv_const_smul_field (r * s) _
  simp only [curvatureFlux, h1, smul_dotProduct, smul_eq_mul, integral_const_mul, mul_assoc]

/-- **The flux of a path** through the velocity of the one-forms of a rigid surface, or of those
between them and the late ones, in terms of the vacua. -/
private theorem AlignedField.RigidSurface.mul_curvatureFlux_sub_eq
    (R : N.RigidSurface K κ ℓ C η q u G₁ G₂ x k m n δ₁ η₁ σ₀)
    {f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    {hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ}
    {v v' : (x : M) → TangentSpace (𝓡 3) x} (ho : AreOpposite f N.frame v v' 0 0)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction N.isFrame v'))
    (hn1 : ∀ y, direction N.isFrame v' y ⬝ᵥ direction N.isFrame v' y = 1) {g : M → ℝ}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ g) {s S : ℝ} (hs : s ∈ Icc 0 1) (hS : 0 ≤ S) {Z Z' : ExactField o}
    {b b' : ℝ} (hZ : Z.HasMildZeros ∧ Z.frame = N.frame ∧
      Z.form = G₂.form + differential (𝓡 3) g ∧ Z.IsZeroEnergy (direction N.isFrame v') b)
    (hZ' : Z'.HasMildZeros ∧ Z'.frame = N.frame ∧
      Z'.form = AffineMap.lineMap G₂.form G₁.form s + differential (𝓡 3) g ∧
        Z'.IsZeroEnergy (direction N.isFrame v') b')
    {W : ℝ → M → Fin 3 → ℝ} {τ : ℝ → M → Fin 3 → Fin 3 → ℝ} (hW : ∀ t, IsVacuumData N.isFrame v'
      (AffineMap.lineMap G₂.field (stoppedField R.field G₁ G₂ S (-t)) s) (W t) (τ t))
    {z : ℝ → MonopoleFloer.Field M} (hz : IsSmoothFamily z) :
    let α t y := deriv (fun t => stoppedForm f R.field G₁ G₂ S (-t) y) t
    s * curvatureFlux hf v α z - s * curvatureFlux hf v α 0 = 4 * π * (b - b') +
      s * ∫ t, ∫ y, α t y ⬝ᵥ (starCurvature hf v (z t).1 y - W t y) ∂frameVolume f := by
  intro α
  have hfr : G₁.frame = N.frame := (R.isMovingField.frame_eq 0).symm.trans (R.isGuided.frame_eq 0)
  have hfr' : G₂.frame = N.frame := R.isMovingField.frame_end_eq.trans hfr
  obtain ⟨F', H, hF', ⟨hH, hHf, hHv⟩, hF1, hF2⟩ := R.isMovingField.exists_lineMap s
  have hfield {G G' : ExactField o} (h : G.frame = N.frame) (h' : G'.frame = N.frame)
      (hG : G'.form = G.form + differential (𝓡 3) g) : G'.field = G.field := by
    funext x k
    rw [G'.field_apply, G.field_apply, h, h', hG, extDeriv_add G.isSmoothForm
      (isSmoothForm_differential hg), differential,
        extDeriv_extDeriv (isSmoothForm_functionForm hg), add_zero]
  have h1 := hF'.curvatureFlux_sub_eq (he := N.isFrame) (hf := hf) ho (hH.trans hfr) hS
    (fun t y hy => ?_) hn hn1 (W := W) (τ := τ) (fun t => by rw [(hF2 S (-t)).1]; exact hW t) hg
    hZ'.1 hZ.1 ⟨hZ'.2.1, hfield (hH.trans hfr) hZ'.2.1 (by rw [hZ'.2.2.1, hHf]), by
      rw [hZ'.2.2.1, hHf]⟩ ⟨hZ.2.1, hfield hfr' hZ.2.1 hZ.2.2.1, hZ.2.2.1⟩ hZ'.2.2.2 hZ.2.2.2 hz
  · have h2 (t : ℝ) : stoppedForm f F' H G₂ S (-t) = (1 : ℝ) • AffineMap.lineMap
        (formField f G₂.form) (stoppedForm f R.field G₁ G₂ S (-t)) s := by
      rw [one_smul, (hF2 S (-t)).2]
    have h3 (t : ℝ) (y : M) : deriv (fun t => stoppedForm f F' H G₂ S (-t) y) t = s • α t y := by
      simp only [(hF2 S _).2, AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply,
        deriv_const_add]
      exact deriv_const_smul_field s _
    simp only [h2, curvatureFlux_lineMap, one_mul] at h1
    rw [h1]
    simp only [← h2, h3, smul_dotProduct, smul_eq_mul, integral_const_mul]
  · rw [(hF2 S t).1] at hy
    filter_upwards [eventually_form_eq R hs hS hy] with z hz
    rw [hHf, AffineMap.lineMap_apply_module]
    simp only [hF1, AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, hz.1, hz.2,
      implies_true, true_and]
    module

omit [ConnectedSpace M] in
/-- Stopped fields have vacua. -/
private theorem IsMovingField.exists_isVacuumData {F : ℝ → ExactField o} {G₁ G₂ : ExactField o}
    (h : IsMovingField F A G₁ G₂) {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (heG : G₁.frame = e)
    {v : (x : M) → TangentSpace (𝓡 3) x} (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he v))
    (hv1 : ∀ x, direction he v x ⬝ᵥ direction he v x = 1) (S : ℝ) :
    ∃ (W : ℝ → M → Fin 3 → ℝ) (τ : ℝ → M → Fin 3 → Fin 3 → ℝ), ∀ t,
      IsVacuumData he v (stoppedField F G₁ G₂ S t) (W t) (τ t) := by
  obtain ⟨C, hC⟩ := h.exists_derivSize_stoppedField_le 0
  obtain ⟨K, hK⟩ := h.exists_frameCurl_eq_stoppedField he heG
  obtain ⟨W, τ, hW, -⟩ := LargeField.exists_isVacuumData (W := ℝ) (he := fun _ => he)
    (u := fun _ => v) (v := stoppedField F G₁ G₂ S) (isFrameFamily_const he)
    (LargeField.isSmoothFunctionFamily_const hv) (fun _ => hv1) (hC S).1 fun t x => by
      obtain ⟨l, hl, hlt⟩ := hK S t
      simpa only [(hlt _).2] using FrameHodge.codifferential_frameCurl he hl x
  exact ⟨W, τ, hW⟩

/-- **The fluxes of paths** through the velocities of the one-forms between the late end of a rigid
surface and its stopped one-forms. Up to the differences of their curvatures from those of the
vacua, they are a continuous function, which is zero at the late end. -/
theorem AlignedField.RigidSurface.exists_curvatureFlux_eq
    (R : N.RigidSurface K κ ℓ C η q u G₁ G₂ x k m n δ₁ η₁ σ₀)
    {f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    {hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ}
    {v v' : (x : M) → TangentSpace (𝓡 3) x} (ho : AreOpposite f N.frame v v' 0 0)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction N.isFrame v'))
    (hn1 : ∀ y, direction N.isFrame v' y ⬝ᵥ direction N.isFrame v' y = 1) {g : M → ℝ}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ g) {Z : ℝ → ExactField o} {b : ℝ → ℝ}
    (hb : ContinuousOn b (Icc 0 1)) (hZ : ∀ s ∈ Icc (0 : ℝ) 1, (Z s).HasMildZeros ∧
      (Z s).frame = N.frame ∧ (Z s).form = AffineMap.lineMap G₂.form G₁.form
        (Real.smoothTransition s) + differential (𝓡 3) g ∧
      (Z s).IsZeroEnergy (direction N.isFrame v') (b s)) (r : ℝ) {S : ℝ} (hS : 0 ≤ S) :
    let ξ (s t : ℝ) := r • AffineMap.lineMap (formField f G₂.form)
      (stoppedForm f R.field G₁ G₂ S (-t)) (Real.smoothTransition s)
    let Φ (s : ℝ) := curvatureFlux hf v fun t y => deriv (fun t => ξ s t y) t
    ∃ φ : ℝ → ℝ, Continuous φ ∧ φ 0 = 0 ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      φ s - Φ s 0 = 4 * π * r * (b 0 - b s) ∧
      ∃ (W : ℝ → M → Fin 3 → ℝ) (τ : ℝ → M → Fin 3 → Fin 3 → ℝ),
        (∀ t, IsVacuumData N.isFrame v' (AffineMap.lineMap G₂.field
          (stoppedField R.field G₁ G₂ S (-t)) (Real.smoothTransition s)) (W t) (τ t)) ∧
        ∀ z, IsSmoothFamily z → Φ s z - φ s = r * (Real.smoothTransition s *
          ∫ t, ∫ y, deriv (fun t => stoppedForm f R.field G₁ G₂ S (-t) y) t ⬝ᵥ
            (starCurvature hf v (z t).1 y - W t y) ∂frameVolume f) := by
  intro ξ Φ
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  let Ψ := curvatureFlux hf v fun t y => deriv (fun t => stoppedForm f R.field G₁ G₂ S (-t) y) t
  have hΦ (s : ℝ) (z : ℝ → MonopoleFloer.Field M) : Φ s z = r * (Real.smoothTransition s * Ψ z) :=
    curvatureFlux_lineMap hf v r _ _ _ z
  refine ⟨fun s => r * (Real.smoothTransition s * Ψ 0 +
    4 * π * (b 0 - b (projIcc 0 1 zero_le_one s))), ?_, by simp, fun s hs => ?_⟩
  · have h1 := hb.comp_continuous (continuous_subtype_val.comp
      (continuous_projIcc (h := zero_le_one))) fun u => (projIcc (0 : ℝ) 1 zero_le_one u).2
    have h2 := Real.smoothTransition.continuous
    exact continuous_const.mul ((h2.mul continuous_const).add
      (continuous_const.mul (continuous_const.sub h1)))
  have hs' : Real.smoothTransition s ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  obtain ⟨F', H, hF', ⟨hH, -, -⟩, -, hF2⟩ := R.isMovingField.exists_lineMap
    (Real.smoothTransition s)
  obtain ⟨W, τ, hW⟩ := hF'.exists_isVacuumData N.isFrame (hH.trans
    ((R.isMovingField.frame_eq 0).symm.trans (R.isGuided.frame_eq 0))) hn hn1 S
  have hW' (t : ℝ) : IsVacuumData N.isFrame v' (AffineMap.lineMap G₂.field
      (stoppedField R.field G₁ G₂ S (-t)) (Real.smoothTransition s)) (W (-t)) (τ (-t)) := by
    rw [← (hF2 S (-t)).1]
    exact hW (-t)
  simp only [projIcc_of_mem zero_le_one hs, hΦ]
  refine ⟨by ring, fun t => W (-t), fun t => τ (-t), hW', fun z hz => ?_⟩
  have h1 := hZ 0 h0
  rw [Real.smoothTransition.zero, AffineMap.lineMap_apply_zero] at h1
  have h2 := R.mul_curvatureFlux_sub_eq (hf := hf) ho hn hn1 hg hs' hS h1 (hZ s hs) hW' hz
  rw [← mul_sub, ← sub_sub]
  exact congrArg (r * ·) (sub_eq_of_eq_add' h2)

end SeibergWitten.HeegaardPlug
