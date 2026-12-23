/-
Official lines that pass a page outside a plug, for the generators of a Heegaard diagram.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageSolutions
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.PassedPages
import Canon.Lemmas.SeibergWitten.VortexSurface.PassageLine
import Canon.Lemmas.SeibergWitten.VortexSurface.ReversedFlux

/-!
# Official lines that pass a page

For large multiples of the field of a plug we consider official solutions between labels, whose
degrees differ by at most two. If the spinor is small at a point outside the plug, then the label
changes by one point of the short orbit. Read backwards, the solution passes a page.

## Main results

* `SeibergWitten.VortexSurface.isFlowOn_reverseField_of_isLabelledFlow`: solutions read backwards.
* `SeibergWitten.HeegaardPlug.IsAligning.holds_exists_isMotion`: the still fields.
* `SeibergWitten.HeegaardPlug.exists_holds_isPageLine`: the solutions pass a page.
-/

open Complex Filter FloerAnalysis HeegaardFloer Manifold MeasureTheory Metric MonopoleFloer Set
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexSurface
open SymmetricProductSpace Topology
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.VortexSurface

/-- Official solutions between labels, read backwards. -/
theorem isFlowOn_reverseField_of_isLabelledFlow {D : SliceDatum}
    {e : Fin 3 → (y : D.Slice) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u v : (y : D.Slice) → TangentSpace (𝓡 3) y} (ho : AreOpposite e D.frame u D.field 0 0)
    (huv : direction he u = direction he v) {Λ : Type*} {A : Λ → ℝ}
    {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)} {w : D.Slice → Fin 3 → ℝ} {E : ℝ}
    {l l' : GradedLabel A} {z : ℝ → MonopoleFloer.Field D.Slice}
    (hz : D.IsLabelledFlow lab (fun _ => (w, 0)) E l l' z) :
    IsFlowOn he v (fun _ _ => (w, 0)) univ (reverseField z) ∧ ∀ s t, s ≤ t →
      ∫ t in s..t, fieldNorm e 0 (MonopoleFloer.timeDeriv 1 (reverseField z) t) ^ 2 ≤ E := by
  have h1 := isFlowOn_reverseField (he' := he) ho.symm hz.isFlowOn
  refine ⟨⟨h1.1, fun t ht => ?_⟩, fun s t hst => ?_⟩
  · rw [← gradient_eq_of_direction_eq huv]
    exact h1.2 t ht
  · rw [integral_timeDeriv_reverseField (he := D.isLocalFrameOn) ho.symm]
    exact hz.integral_le _ _ (neg_le_neg hst)

end SeibergWitten.VortexSurface

namespace SeibergWitten.HeegaardPlug

/-- **Still fields do not move**, and off the handles they are the field of the plug. -/
theorem IsAligning.holds_exists_isMotion {M S : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
    [Nonempty S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
    {c : OpenPartialHomeomorph S ℂ} {T L w δ₀ : ℝ} {thin : ℕ → Set (S × ℝ)}
    {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {P : Fin g ⊕ Fin g → ℂ → S}
    {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} (hA : IsAligning F w A P ν ε δ δ₀)
    (hF : IsThinning F) (hD : IsPlugDiagram a b c T) (ht : (F 0).HasTime)
    (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) (hw : 0 < w)
    {x : SymmetricProductSpace S g} (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    {x' : Fin g ⊕ Fin g → ℝ} (hx' : ∀ j, P j (x' j) ∈ points x) :
    HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η N => ∀ G G₀ : ExactField o,
      N.IsStill η x' G → G₀.frame = N.frame → G₀.form = (F n).form →
        ∃ κ, (F n).IsMotion (A n) (fun k y => -N.frame k y) κ fun _ => G.field := by
  refine (hA.holds_exists_isMildSegment hF hD ht hv hw hx hx' one_pos).mono
    fun {n _ _ _ _} η N _ h G G₀ hG hG₀ hG₀' => ?_
  obtain ⟨G', hG', h1, h2, -⟩ := h G G₀ hG hG₀ hG₀'
  obtain ⟨κ, hκ⟩ := hG'.exists_forall_isMotion h2
  have h3 := hκ 1 ⟨zero_le_one, le_rfl⟩
  rw [(h1 0).1, (h1 1).2, one_smul, add_sub_cancel] at h3
  exact ⟨κ, h3⟩

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : HeegaardFloer.AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  (hE : IsGenericDiagram E) (hD : IsPlugDiagram E.upper E.lower c T)
  (hz : c.symm 0 = E.basepoint) {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
  (ht : (F 0).HasTime) (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody)
  (hshort : ∀ t, (F 0).density ((F 0).short (t, 0)) = 1)
  (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) {w : ℝ} (hw : 0 < w)
  {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀)
  {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  (hx' : ∀ x j, P j (x' x j) ∈ SymmetricProductSpace.points x.1.1) (hLT : L ≤ T)
  (hL : ∀ x : E.spinGenerators s, (F 0).action x.1.1 < L) {a : ℝ} (haL : a < L)
  {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
include hE hD hz hF ht hcl hshort hwind hv hw hA hx' hLT hL haL hm hm1

/-- **Official lines** whose spinor is small at a point outside the plug pass a page there. -/
theorem exists_holds_isPageLine : ∃ ε₀ > 0, ∀ ε₁ < ε₀, (F 0).IsFine ε₁ → ∀ K : Set E.Surface,
    IsClosed K → Disjoint K (c.symm '' closedBall 0 1) →
    (∀ p ∈ Manifold3.circleSet E.upper ∩ Manifold3.circleSet E.lower, Disjoint K (chartDisc p ε₁)) →
    (∀ f : E.Surface → ℂ, Continuous f → (∀ p, f p ≠ 0) → ContinuousLog.HasLogOn f K →
      ContinuousLog.HasLogOn f univ) → ∀ C : ℝ, ∃ R₀ : ℝ,
    HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η N =>
      letI : MeasurableSpace Y := borel Y
      haveI : BorelSpace Y := ⟨rfl⟩
      ∀ G G₀ Q, N.IsStar η x' G G₀ Q → Q.direction = m → G₀.HasMildZeros →
        (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) → ∀ᶠ r in atTop, ∀ D,
        (F n).HasLabelDegrees Q (fun x : E.spinGenerators s => x.1.1) (fun x => (G x).field) ε₁ r K
          D → let lab := (F n).gradedSet m ε₁ r a D fun x : E.spinGenerators s => x.1.1
        ∀ x l l' v, (Q.opposite.datum r).IsLabelledFlow lab (fun _ => (r • (G x).field, 0)) (C * r)
          l l' v → l.degree ≤ l'.degree + 2 → ∀ t, |t| ≤ 1 → ∀ y ∈ (F 0).slab (11 / 4) (13 / 4),
          ε₁ ≤ ‖(F 0).winding y‖ →
          ‖alphaPart ((F n).field y) (m y) ((√r)⁻¹ • (v t).2 y)‖ ^ 2 < 3 / 4 →
            l.label = (l'.label.1, l'.label.2 + 1) ∧ l.degree = l'.degree + 2 ∧
              ∀ u, direction N.isFrame u = m → (F n).IsPageLine N.isFrame u (G x).field ε₁ C R₀ r
                l'.label.1.1.1 l'.label.2 (reverseField v) := by
  borelize Y
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  have : Finite E.Generator := AnalyticBridge.finite_generator E
  obtain ⟨ε₀, hε₀, h1⟩ :=
    exists_holds_passes (s := s) hE hD hz hF ht hcl hshort hwind hv hw hA hx' hLT hL haL hm hm1
  refine ⟨ε₀, hε₀, fun ε₁ hε₁ hfine K hK hK1 hK2 hK3 C => ?_⟩
  obtain ⟨R, hR⟩ := h1 ε₁ hε₁ hfine K hK hK1 hK2 hK3 C
  refine ⟨R + 1, (hR.and (HoldsForFineFields.finite_forall fun x : E.spinGenerators s =>
    hA.holds_exists_isMotion hF hD ht hv hw (x := x.1.1) ⟨x.1.2.2, x.1.2.1⟩ (hx' x))).mono ?_⟩
  intro n d H μ B η N _ ⟨hN, hmove⟩ G G₀ Q hG hQm hG₀ hs
  choose κ hκ using fun x => hmove x (G x) G₀ (hG.isStill x) hG.frame_eq hG.form_eq
  filter_upwards [eventually_all.2 fun x => hN G G₀ Q hG hQm hG₀ hs (κ x)] with r h D hdeg
  intro lab x l l' v hv hle t ht y hy hy' hα
  have hf : (Q.opposite.datum r).frame = fun k (y : Y) => -N.frame k y := by
    refine funext fun k => funext fun (y : Y) => ?_
    show -Q.frame r k y = -N.frame k y
    rw [hG.isFieldPath.frame_eq, hG.frame_eq]
  obtain ⟨h1, h2, h3⟩ := h x D hdeg (fun _ => (G x).field) (hf ▸ hκ x) v hv.isFlowOn hv.integral_le
    l l' hv.eventually_atBot hv.eventually_atTop hle t y hy hy' hα
  refine ⟨h1, h2, fun u hu => ?_⟩
  -- the line read backwards
  let u₀ (y : Y) : TangentSpace (𝓡 3) y := ∑ k, m y k • N.frame k y
  have hu₀ : direction N.isFrame u₀ = m := funext fun y =>
    direction_sum_smul N.isFrame ((Finset.sum_congr rfl fun j _ => sq _).trans (hm1 y))
  have ho : AreOpposite (Y := Y) N.frame (Q.opposite.datum r).frame u₀
      (Q.opposite.datum r).field 0 0 := by
    refine ⟨hf, funext fun (y : Y) => ?_, fun _ => Prod.ext (neg_neg 0).symm neg_zero.symm⟩
    show ∑ j, Q.direction y j • -Q.frame r j y = -∑ j, m y j • N.frame j y
    simp only [hG.isFieldPath.frame_eq, hG.frame_eq, hQm, smul_neg, Finset.sum_neg_distrib]
  obtain ⟨h4, h5⟩ := isFlowOn_reverseField_of_isLabelledFlow ho (hu₀.trans hu.symm) hv
  obtain ⟨ht0, ht1⟩ := abs_le.1 ht
  exact
    { isFlowOn := h4
      integral_le := h5 _ _
      mem_left := fun {t'} ht' => hu ▸ ((h3 (-t')).2 (by linarith)).2.1
      mem_right := fun {t'} ht' => by
        have h6 := ((h3 (-t')).1 (by linarith)).2.1
        rw [h1] at h6
        exact hu ▸ h6
      exists_small := ⟨-t, y, by
        simpa only [PlugField.slab, PlugField.slice, hF.winding_eq n] using hy,
        hF.winding_eq n ▸ hy', by
        rw [hu]
        exact (congrArg (fun t => ‖alphaPart ((F n).field y) (m y) ((√r)⁻¹ • (v t).2 y)‖ ^ 2)
          (neg_neg t)).trans_lt hα⟩ }

end SeibergWitten.HeegaardPlug
