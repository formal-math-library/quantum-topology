/-
Trajectories for fine fields follow the curves of the rigid discs in the space of means.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NearClocks
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.FollowedDiscs
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveLine

/-!
# Trajectories that follow curves of means

The means of the rigid discs between two generators, also those for some clocks, are curves in a
space of functions. For fine fields the means of a trajectory between the labels of these generators
follow one of these curves, if the degree falls by one.

## Main result

* `SeibergWitten.HeegaardPlug.exists_holds_followsCurves`: trajectories for fine fields.
-/

open ContinuousLog Filter FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Manifold
open MeasureTheory Metric MonopoleFloer FurtherProofs.MonopoleKnot Set Topology Uniformity
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  (hE : IsGenericDiagram E) (hD : IsPlugDiagram E.upper E.lower c T)
  (hz : c.symm 0 = E.basepoint) {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
  (ht : (F 0).HasTime) (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody)
  (hshort : ∀ t, (F 0).density ((F 0).short (t, 0)) = 1)
  (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) {w : ℝ} (hw : 0 < w)
  {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀) (hLT : L ≤ T) {a : ℝ} (haL : a < L)
  (hx : ∀ x : E.spinGenerators s, (F 0).action x.1.1 ≤ a)
  {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  (hx' : ∀ x j, P j (x' x j) ∈ SymmetricProductSpace.points x.1.1) {m : Y → Fin 3 → ℝ}
  (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
  {C₀ : (E.Surface × ℝ → ℝ) → ℝ} (hC₀ : HasVacuumMeans F m C₀)
include hE hD hz hF ht hcl hshort hwind hv hw hA hLT haL hx hx' hm hm1 hC₀

/-- **Trajectories follow the curves of the rigid discs** between two labels, in the space of means
for fine fields. The function `Φ` is negative if it is so for trajectories near the discs. -/
theorem exists_holds_followsCurves {x : Fin 2 → E.spinGenerators s × ℕ} {Q : Type*} [Finite Q]
    {u : Q → C(closedBall (0 : ℂ) 1, E.SymProduct)}
    (hu : ∀ v, IsRigidDisc E.upper E.lower E.basepoint (x 1).1.1.1 (x 0).1.1.1
      ((x 0).2 - (x 1).2) v → ∃ q τ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t,
        stripForm v (s, t) = stripForm (u q) (s, t + τ))
    (H : ∀ q, StripClock (fun ζ => stripForm (u q) (ζ.re, ζ.im)) (c.symm '' closedBall 0 1))
    {k₀ : Q → Weight × PageFunction c} (hk₀ : ∀ q t, (k₀ q).1.1 t = (H q).im (-t))
    (hk₀' : ∀ q p, (k₀ q).2.1 p = -((H q).re (2 - p.2) * (H q).weight p.1)) :
    ∃ ε₀ > 0, ∀ ε₁ < ε₀, (F 0).IsFine ε₁ →
    ∀ K : Set E.Surface, IsClosed K → Disjoint K (c.symm '' closedBall 0 1) →
    (∀ p ∈ Manifold3.circleSet E.upper ∩ Manifold3.circleSet E.lower, Disjoint K (chartDisc p ε₁)) →
    (∀ f : E.Surface → ℂ, Continuous f → (∀ p, f p ≠ 0) → HasLogOn f K → HasLogOn f univ) →
    ∀ V ∈ 𝓤 ((Weight × PageFunction c) ⊕ Q × ℕ → ℝ), ∀ V' ∈ 𝓤 (Weight × PageFunction c → ℝ),
    ∀ D₀ : ℝ, HoldsForFineFields F w A P ν ε δ fun {n _ _ μ _} η N => ∀ G G₀ R,
      N.IsStar η x' G G₀ R → R.direction = m → G₀.HasMildZeros →
      (R.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) → ∀ k : Q → Weight × PageFunction c,
      (∀ q, (∀ t, (k q).1.1 t = (H q).im (-t / (1 - 2 * ε n + 2 * μ))) ∧
        ∀ p s, (k q).2.1 (p, s) = -((1 - 2 * ε n + 2 * μ)⁻¹ ^ 2) *
          (H q).re ((2 - s - ε n + μ) / (1 - 2 * ε n + 2 * μ)) * (H q).weight p) →
      ∀ κ : ℝ, ∀ᶠ r in atTop, ∀ D, (F n).HasLabelDegrees R (fun x : E.spinGenerators s => x.1.1)
        (fun x => (G x).field) ε₁ r K D →
      let lab := (F n).gradedSet m ε₁ r a D fun x : E.spinGenerators s => x.1.1
      let B := R.opposite.datum r
      ∀ l : Fin 2 → GradedLabel fun l : E.spinGenerators s × ℕ => (F n).action l.1.1.1 + l.2,
        (∀ i, (l i).label = x i) → (l 0).degree = (l 1).degree + 1 →
        ∀ v, (F n).IsMotion (A n) B.frame κ v → ∀ Φ : (ℝ → MonopoleFloer.Field Y) → ℝ,
        (∀ z, IsFlowOn B.isLocalFrameOn B.field (fun t _ => (r • v t, 0)) univ z →
          (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm B.frame 0 (timeDeriv 1 z t) ^ 2 ≤ D₀ * r) →
          ∀ i j, (∀ᶠ t in atBot, z t ∈ lab (l i)) → (∀ᶠ t in atTop, z t ∈ lab (l j)) →
          (∃ u' σ, (i = j ∧ u' = .const _ (x i).1.1.1 ∨ i = 0 ∧ j = 1 ∧ ∃ q, u' = u q) ∧
            ∀ τ, (discMeans (fun h => C₀ h.1) u' τ, (F n).pageMeans B.isLocalFrameOn B.field
              fun t => z (t + (σ + τ))) ∈ V') → Φ z < 0) →
        B.FollowsCurves lab l (B.curvatureMeans (fun j => (clockPlace k j).1)
          fun j => (F n).pageField (clockPlace k j).2)
          (fun i => discMeans (fun h => C₀ h.1) (.const _ (x i).1.1.1) 0 ∘ clockPlace k₀)
          (fun q τ => discMeans (fun h => C₀ h.1) (u q) τ ∘ clockPlace k₀) V Φ (D₀ * r)
          fun t _ => (r • v t, 0) := by
  borelize Y
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  have : ConnectedSpace E.Surface := connectedSpace_iff_univ.2
    ((dense_compl_iUnion_range hD.isCurveFamily_lower).closure_eq ▸ hD.isConnected_lower.closure)
  obtain ⟨ε₀, hε₀, hfol⟩ := exists_holds_follows hE hD hz hF ht hcl hshort hwind hv hw hA hx' hLT
    haL hx hm hm1 hC₀
  refine ⟨ε₀, hε₀, fun ε₁ hε₁ hfine K hK hK1 hK2 hK3 V hV V' hV' D₀ => ?_⟩
  obtain ⟨V₁, hV₁, hnear⟩ := exists_holds_comp_clockPlace_mem hD hF hA hm hm1 H hk₀ hk₀' hV
  refine ((hfol ε₁ hε₁ hfine K hK hK1 hK2 hK3 _ (inter_mem hV₁ hV') D₀).and
    (hnear hfine D₀)).mono ?_
  intro n d H' μ B' η N _ ⟨hfol, hnear⟩ G G₀ R hG hR hG₀ hs k hk κ
  obtain ⟨f, hf⟩ : ∃ f, ∀ r, R.opposite.frame r = f :=
    ⟨_, fun r => congrArg (fun e k y => -e k y) (hG.isFieldPath.frame_eq r)⟩
  filter_upwards [hfol G G₀ R hG hR hG₀ hs κ,
    hnear k hk f (hf 0 ▸ R.opposite.isLocalFrameOn 0) κ] with r hfol hnear D hD' lab B l hl hld v
      hv' Φ hΦ
  obtain rfl := hR
  obtain rfl := hf r
  refine ⟨fun hz' hzE _ _ hl' => (hfol D hD' v hv' _ hz' hzE _ hl').1,
    fun {z i j} hz' hzE _ hi hj => ?_⟩
  -- the disc
  obtain ⟨u', σ, hu', hσ⟩ : ∃ u' σ,
      (i = j ∧ u' = .const _ (x i).1.1.1 ∨ i = 0 ∧ j = 1 ∧ ∃ q, u' = u q) ∧
      ∀ τ, (discMeans (fun h => C₀ h.1) u' τ, (F n).pageMeans B.isLocalFrameOn B.field
        fun t => z (t + (σ + τ))) ∈ V₁ ∩ V' := by
    obtain ⟨v', σ, ⟨h1, h2⟩ | ⟨h1, h2⟩, hσ⟩ := (hfol D hD' v hv' z hz' hzE (l i) hi).2 (l j) hj (by
      fin_cases i <;> fin_cases j <;> simp <;> omega)
    · refine ⟨_, σ, .inl ⟨?_, ContinuousMap.ext fun w => (h2 w).trans (by rw [hl]; rfl)⟩, hσ⟩
      by_contra h3
      have h4 := congrArg (·.degree) h1
      fin_cases i <;> fin_cases j <;> simp at h3 h4 <;> omega
    · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by
        fin_cases i <;> fin_cases j <;> simp at h1 ⊢
        omega
      rw [hl, hl] at h2
      obtain ⟨q, τ₀, h3⟩ := hu v' h2
      refine ⟨u q, σ + τ₀, .inr ⟨rfl, rfl, q, rfl⟩, fun τ => ?_⟩
      have h4 := hσ (τ₀ + τ)
      rwa [discMeans_eq_of_stripForm_eq _ h3, add_sub_cancel_left, ← add_assoc] at h4
  -- the means for the clocks
  have h1 (τ : ℝ) : (discMeans (fun h => C₀ h.1) u' τ ∘ clockPlace k₀,
      (F n).pageMeans B.isLocalFrameOn B.field (fun t => z (t + (σ + τ))) ∘ clockPlace k) ∈ V := by
    obtain ⟨t₀, h1⟩ := hi.exists
    have h2 : (F n).action (l i).label.1.1.1 + (l i).label.2 ≤ a := h1.1
    exact hnear v hv' z hz' hzE (l i).label.1.1.1 ⟨(l i).label.1.1.2.2, (l i).label.1.1.2.1⟩
      (l i).label.2 (by linarith [hF.action_nonneg hD hv (l i).label.1.1 n])
        (hi.mono fun t h => h.2.1) _ _ (hσ τ).1
  refine ⟨hΦ z hz' hzE i j hi hj ⟨u', σ, hu', fun τ => (hσ τ).2⟩,
    hu'.imp (fun h => ⟨h.1, fun τ => ?_⟩) fun ⟨h, h', q, hq⟩ => ⟨h, h', q, σ, hq ▸ h1⟩⟩
  have h2 := h1 (τ - σ)
  rwa [add_sub_cancel, discMeans_const _ fun w => congrArg (· w) h.2] at h2

end SeibergWitten.HeegaardPlug
