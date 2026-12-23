/-
The flux of the curvature of the lines of a plug from a label to itself.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NonnegActions
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.FollowedDiscs
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RestingFlux

/-!
# The flux of the lines of a plug from a label to itself

For large multiples of a fine field which moves in a small set, and runs forward there, we consider
the solutions with the same label at early and late times. The flux of their curvature through
one-forms that live for a unit of time is at most a multiple of the size of the one-forms.

## Main result

* `SeibergWitten.HeegaardPlug.exists_holds_abs_curvatureFlux_le`
-/

open Complex ContinuousLog Filter FloerAnalysis HeegaardFloer Manifold MeasureTheory Metric
open MonopoleFloer Set Topology Uniformity
open FurtherProofs.MonopoleKnot SymmetricProductSpace
open SeibergWitten.VortexSurface (curvatureFlux curvatureFlux_reverseField isFlowOn_reverseField
  integral_timeDeriv_reverseField)
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : HeegaardFloer.AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  (hE : IsGenericDiagram E) (hD : IsPlugDiagram E.upper E.lower c T)
  (hz : c.symm 0 = E.basepoint) {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
  (ht : (F 0).HasTime) (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody)
  (hshort : ∀ t, (F 0).density ((F 0).short (t, 0)) = 1)
  (hpos : ∀ x, (F 0).field x ≠ 0 → 0 < (F 0).density x)
  (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) {w : ℝ} (hw : 0 < w)
  {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀)
  {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  (hx' : ∀ x j, P j (x' x j) ∈ SymmetricProductSpace.points x.1.1) (hLT : L ≤ T) {a : ℝ}
  (haL : a < L) (hx : ∀ x : E.spinGenerators s, (F 0).action x.1.1 ≤ a)
include hE hD hz hF ht hcl hshort hpos hwind hv hw hA hx' hLT haL hx

/-- **Lines from a label to itself** have a flux of at most a multiple of the size of the one-forms,
if the field runs forward and the one-forms live for a unit of time where it moves. -/
theorem exists_holds_abs_curvatureFlux_le {m : Y → Fin 3 → ℝ}
    (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1) :
    ∃ ε₀ > 0, ∀ ε₁ < ε₀, (F 0).IsFine ε₁ →
    ∀ K : Set E.Surface, IsClosed K → Disjoint K (c.symm '' closedBall 0 1) →
    (∀ p ∈ Manifold3.circleSet E.upper ∩ Manifold3.circleSet E.lower, Disjoint K (chartDisc p ε₁)) →
    (∀ f : E.Surface → ℂ, Continuous f → (∀ p, f p ≠ 0) → HasLogOn f K → HasLogOn f univ) →
    ∀ D₀ : ℝ, HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η N =>
      letI : MeasurableSpace Y := borel Y
      haveI : BorelSpace Y := ⟨rfl⟩
      ∀ G G₀ Q, N.IsStar η x' G G₀ Q → Q.direction = m → G₀.HasMildZeros →
      (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) →
      ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {Z : Set Y} {G' : ℝ → ExactField (-o)},
      N.RunsForward e Z G' →
      ∀ (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (fun k y => -e k y) univ) (D : ℝ),
        ∃ C : ℝ, ∀ᶠ r in atTop, ∀ D', (F n).HasLabelDegrees Q
          (fun x : E.spinGenerators s => x.1.1) (fun x => (G x).field) ε₁ r K D' →
        let lab := (F n).gradedSet m ε₁ r a D' fun x : E.spinGenerators s => x.1.1
        let u y := ∑ k, m y k • -e k y
        ∀ v : ℝ → Y → Fin 3 → ℝ, IsMeanField e D G' (fun t => v (-t)) →
        (∃ S, ∀ t, v t = v (max (-S) (min S t))) →
        ∀ z, IsFlowOn hf u (fun t _ => (r • v t, 0)) univ z →
          (∀ a b, a ≤ b →
            ∫ t in a..b, fieldNorm (fun k y => -e k y) 0 (timeDeriv 1 z t) ^ 2 ≤ D₀ * r) →
          ∀ l, (∀ᶠ t in atBot, z t ∈ lab l) → (∀ᶠ t in atTop, z t ∈ lab l) →
          ∀ (W : ℝ → Y → Fin 3 → ℝ) (t₀ ρ : ℝ), (∀ t y, ‖W t y‖ ≤ ρ) →
            (∀ t y, W t y ≠ 0 → t ∈ Icc t₀ (t₀ + 1) ∧ y ∈ Z) →
              |curvatureFlux hf u W z| ≤ C * ρ := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have : Finite E.Generator := AnalyticBridge.finite_generator E
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  have : ConnectedSpace E.Surface := connectedSpace_iff_univ.2
    ((dense_compl_iUnion_range hD.isCurveFamily_lower).closure_eq ▸ hD.isConnected_lower.closure)
  have hgT (x : E.spinGenerators s) : x.1.1 ∈ (torus fun j => range (E.upper j)) ∩
      torus fun j => range (E.lower j) := ⟨x.1.2.2, x.1.2.1⟩
  have h0 (n : ℕ) (x : E.spinGenerators s) := hF.action_nonneg hD hv x.1 n
  obtain ⟨C₀, hC₀⟩ := exists_hasVacuumMeans hD hF m
  obtain ⟨ε₁, hε₁, hfol⟩ := exists_holds_forall_follows hE hD hz hF ht hcl hshort hwind hv
    hw hA hx' hLT haL hx hm hm1 hC₀
  choose e he hflux using fun x : E.spinGenerators s =>
    exists_forall_abs_curvatureFlux_le_of_gradedSet hD hF hw hA hm hm1
      (q := fun x : E.spinGenerators s => x.1.1) hgT ht hpos hwind x fun h => C₀ h.1
  obtain ⟨ε₂, hε₂, hε₂0⟩ := ((eventually_all.2 fun x => (eventually_le_nhds (he x)).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂0, fun ε' hε' hfine K hK hK1 hK2 hK3 D₀ => ?_⟩
  obtain ⟨hε'1, hε'2⟩ := lt_min_iff.1 hε'
  choose V hV hflux using fun x => hflux x ε' (hε'2.trans_le (hε₂ x)) hfine a D₀ fun y k hk => by
    linarith [h0 0 y]
  have hB : HoldsForFineFields F w A P ν ε δ fun {_ _ H _ B} _ _ => H.radius 0 < B :=
    .of_isFlat ⟨0, 0, 1, one_pos, fun _ _ _ _ _ _ _ _ _ _ _ => .of_forall fun _ =>
      .of_forall fun _ H' _ _ => (eventually_gt_atTop (H'.radius 0)).mono fun _ hB =>
        .of_forall fun _ => .of_forall fun _ _ _ => hB⟩
  refine (((hfol ε' hε'1 hfine K hK hK1 hK2 hK3 (⋂ x, V x) (iInter_mem.2 hV) D₀).and
    (HoldsForFineFields.finite_forall hflux)).and hB).mono ?_
  intro n d H μ B η N _ ⟨⟨hfol, hflux⟩, hB⟩ G G₀ Q hG hQ hG₀ hQs e Z G' hrun hf D
  choose C hC using fun i : E.spinGenerators s × Fin (⌊a⌋₊ + 1) => hflux i.1 hrun hf D i.2
  obtain ⟨C', hC'⟩ := (finite_range C).bddAbove
  refine ⟨C', ?_⟩
  filter_upwards [eventually_all.2 hC, hfol G G₀ Q hG hQ hG₀ hQs _ hf D] with r h1 h2
  intro D' hD' lab u v hv' hvS z hz hzE l hl0 hl1 W t₀ ρ hWρ hW
  obtain ⟨t, ht, -⟩ := hl0.exists
  have h3 : l.label.2 < ⌊a⌋₊ + 1 :=
    Nat.lt_succ_of_le (Nat.le_floor (by linarith [h0 n l.label.1]))
  obtain ⟨u', σ, h4, h5⟩ := (h2 D' hD' v (hrun.isMotion (hA.isClosed n) hB hv' hvS) z hz hzE l
    hl0).2 l hl1 (lt_add_one _).le
  obtain rfl : u' = .const _ l.label.1.1.1 := ContinuousMap.ext fun w =>
    (h4.resolve_right fun h => by omega).2 w
  refine (h1 (l.label.1, ⟨l.label.2, h3⟩) D' v hv' hvS z hz hzE l rfl hl0 hl1
    ⟨σ, fun τ => mem_iInter.1 (h5 τ) l.label.1⟩ W t₀ ρ hWρ hW).trans
      (mul_le_mul_of_nonneg_right (hC' (mem_range_self _)) ?_)
  exact (norm_nonneg _).trans (hWρ 0 (Classical.arbitrary Y))

end SeibergWitten.HeegaardPlug
