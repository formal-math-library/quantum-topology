/-
Structures with one label on one diagram have one label on every diagram.
-/
import Canon.Lemmas.FloerTheory.GradingAgreement.Proofs.DualSystem
import Canon.Lemmas.FloerAnalysis.SURG.SurfaceCircleMap
import Canon.Lemmas.FurtherProofs.FloerNaturality.Labels.Proofs.StructurePairings
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.PairVertices
import Canon.Lemmas.FurtherProofs.FloerNaturality.Sides.Proofs.DiagramPairs

/-!
# Structures with equal labels

The label of the generators of a `Spin^c` structure gives the values of its first Chern class on the
closed surfaces of the manifold.  So two structures whose generators have one label on one diagram
have one label on every other diagram.

A closed surface is dual to a map of the manifold to the circle.  The map dual to a loop of discs
depends, up to homotopy, on the turns of the loop only, and the index of the loop, less twice the
multiplicity at the basepoint, is the pairing of the structure with this map, read on the surface of
any diagram.

## Main results

* `RefinedNotions.exists_surfaceClass`: the maps dual to a loop of discs at a generator.
* `RefinedNotions.exists_dualMap`: one such map.
* `RefinedNotions.isDiagramPair_of_label_eq`: structures with one label.
-/

open Set Function Canon FloerAnalysis HeegaardFloer HeegaardFloer.CurveFamily Bruschlinsky
open FloerTheory.AbsoluteGrading FloerTheory.GradingAgreement FloerAnalysis.Isotopy
open Manifold3 Module
open FurtherProofs.FloerNaturality BasedSurface
open scoped Manifold ContDiff Real

noncomputable section

namespace RefinedNotions

/-- A map to the circle, with values in the additive circle. -/
theorem exists_toCircle_eq {S : Type*} [TopologicalSpace S] (θ : C(S, Circle)) :
    ∃ u : C(S, AddCircle (1 : ℝ)), ∀ x, AddCircle.toCircle (u x) = θ x :=
  let e := AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))
  ⟨(e.symm : C(Circle, AddCircle (1 : ℝ))).comp θ, fun x =>
    (AddCircle.homeomorphCircle_apply one_ne_zero _).symm.trans (e.apply_symm_apply (θ x))⟩

/-- Maps of the surface to the circle with the same windings differ by a real function. -/
theorem exists_realClass_eq_sub {S : Type} [TopologicalSpace S] [PathConnectedSpace S]
    [LocallyPathConnectedSpace S] {u u' : C(S, AddCircle (1 : ℝ))}
    (h : evalClass (angleClass u) = evalClass (angleClass u')) : ∃ g : C(S, ℝ),
      u - u' = realClass g := by
  have h0 : ∀ c : C(Circle, S), degree c (angleClass (u - u')) = 0 := fun c => by
    have := LinearMap.congr_fun h (circleClass ℚ c)
    rw [map_sub, map_sub, sub_eq_zero]
    exact Int.cast_injective (α := ℚ) this
  obtain ⟨F, hF⟩ := Link.isNull_of_forall_degree fun c => (degree_cls c _).symm.trans (h0 c)
  exact ⟨(2 * π)⁻¹ • F, ContinuousMap.ext fun x =>
    AddCircle.injective_toCircle one_ne_zero ((hF x).trans (by
      rw [realClass_apply, AddCircle.toCircle_apply_mk, div_one]
      exact congrArg Circle.exp (mul_inv_cancel_left₀ Real.two_pi_pos.ne' (F x)).symm))⟩

variable {X : BasedThreeManifold} {s t : X.SpinClass} {D D' : AnalyticDiagram X.orientation}

/-- Maps of the manifold to the circle that differ by a real function on the surface of a diagram do
so everywhere. -/
theorem exists_realClass_of_surface (D : AnalyticDiagram X.orientation)
    {θ θ' : C(X.carrier, Circle)} {u u' : C(D.Surface, AddCircle (1 : ℝ))}
    (hu : ∀ y, AddCircle.toCircle (u y) = θ (D.inclusion y))
    (hu' : ∀ y, AddCircle.toCircle (u' y) = θ' (D.inclusion y)) {g : C(D.Surface, ℝ)}
    (hg : u - u' = realClass g) {S : Type} [TopologicalSpace S] {ι : S → X.carrier}
    (hι : Continuous ι) {v v' : C(S, AddCircle (1 : ℝ))}
    (hv : ∀ y, AddCircle.toCircle (v y) = θ (ι y))
    (hv' : ∀ y, AddCircle.toCircle (v' y) = θ' (ι y)) : ∃ f : C(S, ℝ), v - v' = realClass f := by
  have hC := D.isDiagram.complexStructure
  obtain ⟨f, hf, hfθ⟩ := SpinAdmissible.liftsFromSurface_of_isHeegaardSplitting
    hC.isHeegaardSplitting hC.isEmbedding hC.range_eq (fun x => ((θ x / θ' x : Circle) : ℂ))
    (continuous_subtype_val.comp (θ.continuous.div' θ'.continuous)) (fun x => Circle.norm_coe _)
    ⟨g, fun y => congrArg (Subtype.val (p := (· ∈ Submonoid.unitSphere ℂ))) (by
      rw [← hu, ← hu', div_eq_mul_inv, ← AddCircle.toCircle_neg, ← AddCircle.toCircle_add,
        ← sub_eq_add_neg, ← ContinuousMap.sub_apply, hg, realClass_apply,
        AddCircle.toCircle_apply_mk, div_one])⟩
  refine ⟨⟨f ∘ ι, hf.comp hι⟩, ContinuousMap.ext fun y =>
    AddCircle.injective_toCircle one_ne_zero (Subtype.ext ?_)⟩
  rw [ContinuousMap.sub_apply, sub_eq_add_neg, AddCircle.toCircle_add, AddCircle.toCircle_neg, hv,
    hv', ← div_eq_mul_inv, hfθ, realClass_apply, AddCircle.toCircle_apply_mk, div_one,
    Circle.coe_exp]
  push_cast
  rfl

section Dual

variable (hd : 0 < D.genus + 1 - 1) {Q : LinearMap.BilinForm ℚ (H1 D.Surface →ₗ[ℤ] ℚ)}
  (hQ : IsIntersectionForm ℚ Q) [FiniteDimensional ℚ (H1 D.Surface →ₗ[ℤ] ℚ)]
  (hdim : finrank ℚ (H1 D.Surface →ₗ[ℤ] ℚ) = 2 * (D.genus + 1 - 1)) {x : D.Generator}
  {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) x}
  {μ : ℤ} {f : D.Surface → ℤ} {p : Fin (D.genus + 1 - 1) → ℤ}
include hd hQ hdim

/-- **The pairing with a loop** of discs at a generator is the index of the loop less twice its
multiplicity at the basepoint.  The maps dual to the loop have one class on the surface of the
diagram, and its windings are dual to the turns of the loop. -/
theorem exists_surfaceClass (hx : x ∈ D.spinGenerators s)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
    (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f) (hp : HasTurns D.lower D.upper f p)
    (hc : ∀ k, Continuous (D.lower k)) :
    HasChernPairing X.orientation D.lowerBody D.upperBody (fun k => D.inclusion ∘ D.lower k)
      (fun k => D.inclusion ∘ D.upper k) (extend D.inclusion (fun p => f p - f D.basepoint) 0) s
      (μ - 2 * f D.basepoint) ∧
    ∃ w : C(D.Surface, AddCircle (1 : ℝ)),
      evalClass (angleClass w) = -Q ((Int.castAddHom ℚ).toIntLinearMap ∘ₗ circleSum D.lower hc p) ∧
      ∀ θ : X.carrier → ℂ, Continuous θ → (∀ y, ‖θ y‖ = 1) → HasChernPairing.IsDual D.lowerBody
        D.upperBody (fun k => D.inclusion ∘ D.lower k) (fun k => D.inclusion ∘ D.upper k)
        (extend D.inclusion (fun p => f p - f D.basepoint) 0) θ →
          HasSurfaceClass D.inclusion θ w := by
  have hC := D.isDiagram.complexStructure
  let E := AnalyticBridge.pointed D hd
  have hS : Surface.IsOfType D.Surface (D.genus + 1 - 1) 0 0 := E.isOfType
  have := hS.compactSpace
  have := hS.connectedSpace
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ _
  have ha : IsAttachingFamily D.lower D.basepoint := isAttachingFamily_of_isDiagramFamily
    (D := E) rfl (isDiagramFamily_lower E) (0 : Fin 1)
  have hb : IsAttachingFamily D.upper D.basepoint := isAttachingFamily_of_isDiagramFamily
    (D := E) rfl (isDiagramFamily_upper E) (0 : Fin 1)
  have hab : Crosses D.lower D.upper := E.crosses
  have ha' := ha.isCurveFamily
  have hb' := hb.isCurveFamily
  obtain ⟨F, hF⟩ := exists_cutFamily_of_circles ha.1 ha.2.1
  obtain ⟨G, hG⟩ := exists_cutFamily_of_circles hb.1 hb.2.1
  have hFu : F.union = circleSet D.lower := iUnion_congr hF
  have hGu : G.union = circleSet D.upper := iUnion_congr hG
  obtain ⟨hP, hk⟩ := FloerTheory.TriangleEdges.hasChernPairing_loop D.isDiagram.isPointed
    X.orientation hC.contMDiff hC.isEmbedding hC.injective_mfderiv hC.range_eq ha' hb' hab
    (fun i => (ha.1 i).contMDiff.comp contMDiff_circleExp)
    (fun i => (hb.1 i).contMDiff.comp contMDiff_circleExp) x.2 hx hμ hf
  rw [← circleSet, ← circleSet, ← hFu, ← hGu] at hP
  have hX := exists_crossingCharts ha' hb' hab hFu hGu
  obtain ⟨v, w, L, hL, hv⟩ := exists_periodicLift_of_isPeriodicDomain (singleton_subset_iff.2
    fun h => h.elim (fun h => ha.2.2.2 (hFu ▸ h)) fun h => hb.2.2.2 (hGu ▸ h)) hP hX
  have hmem : ∀ {c : Fin (D.genus + 1 - 1) → Circle → D.Surface}
      {U : CutFamily D.Surface (Fin (D.genus + 1 - 1))}, U.union = circleSet c → ∀ q,
        D.inclusion q ∈ circleSet (fun i => D.inclusion ∘ c i) ↔ q ∈ U.union := fun e q => by
    rw [circleSet_comp, hC.isEmbedding.injective.mem_set_image, e]
  have hv' : ∀ q ∉ F.union ∪ G.union, liftValue F G v w L q =
      (extend D.inclusion (fun p => f p - f D.basepoint) 0 (D.inclusion q) : ℤ) := fun q hq => by
    rw [hC.isEmbedding.injective.extend_apply, hv q hq]
  refine ⟨hk, comboClass F (-v), ?_, fun θ h1 h2 h3 => hasSurfaceClass_of_hasCoefficient
    (SpinAdmissible.hasCoefficient_of_isDual hC.isEmbedding.continuous
      (fun x => hC.range_eq ▸ mem_range_self x) (hmem hFu) (hmem hGu) hX h1 h2 h3 hL hv').1⟩
  rw [map_neg, map_neg, show evalClass (-angleClass (comboClass F v)) =
      -evalClass (angleClass (comboClass F v)) from LinearMap.ext fun φ => map_neg φ _,
    eval_comboClass hS ha hb' hab hFu hGu (fun w hw => hf.eventually_eq ha' hb' hw)
      (k := f D.basepoint) (fun q hq => by rw [hv q hq]; push_cast; rfl) hp hQ hdim]
  refine congrArg (fun L => -Q L) (LinearMap.ext fun y => ?_)
  simp [circleSum, LinearMap.sum_apply]

/-- **The map dual to a loop** of discs at a generator.  On the surface of the diagram its windings
are dual to the turns of the loop, and read on any surface in the manifold its pairing with the
structure is the index of the loop less twice its multiplicity at the basepoint. -/
theorem exists_dualMap (hx : x ∈ D.spinGenerators s)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
    (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f) (hp : HasTurns D.lower D.upper f p)
    (hc : ∀ k, Continuous (D.lower k)) : ∃ θ : C(X.carrier, Circle),
      (∀ u : C(D.Surface, AddCircle (1 : ℝ)), (∀ y, AddCircle.toCircle (u y) = θ (D.inclusion y)) →
        evalClass (angleClass u) =
          -Q ((Int.castAddHom ℚ).toIntLinearMap ∘ₗ circleSum D.lower hc p)) ∧
      ∀ {S : Type} [TopologicalSpace S] {ι : S → X.carrier} {χ : C(S, AddCircle (1 : ℝ)) →+ ℝ},
        Continuous ι → IsChernFunction ι X.orientation s χ → ∀ u : C(S, AddCircle (1 : ℝ)),
          (∀ y, AddCircle.toCircle (u y) = θ (ι y)) → ((μ - 2 * f D.basepoint : ℤ) : ℝ) = χ u := by
  obtain ⟨hk, w, hw, key⟩ := exists_surfaceClass hd hQ hdim hx hμ hf hp hc
  obtain ⟨-, -, -, -, θ, -, -, -, hθ, hθ1, hdual, -⟩ := id hk
  obtain ⟨g, hg⟩ := key θ hθ.continuous hθ1 hdual
  refine ⟨⟨fun x => ⟨θ x, mem_sphere_zero_iff_norm.2 (hθ1 x)⟩, hθ.continuous.subtype_mk _⟩,
    fun u hu => ?_, fun {S _ ι χ} hι hχ u hu => hχ.eq hk fun θ' h1 h2 h3 => ?_⟩
  · have e : u = realClass g + w := ContinuousMap.ext fun y =>
      AddCircle.injective_toCircle one_ne_zero
        (Subtype.ext ((congrArg Subtype.val (hu y)).trans (hg y)))
    rw [e, map_add, angleClass_realClass, zero_add, hw]
  · obtain ⟨g', hg'⟩ := key θ' h1 h2 h3
    let θ₁ : C(X.carrier, Circle) :=
      ⟨fun x => ⟨θ' x, mem_sphere_zero_iff_norm.2 (h2 x)⟩, h1.subtype_mk _⟩
    obtain ⟨v₁, hv₁⟩ := exists_toCircle_eq (θ₁.comp ⟨ι, hι⟩)
    obtain ⟨r, hr⟩ := exists_realClass_of_surface D (θ := θ₁) (u := realClass g' + w)
      (u' := realClass g + w) (g := g' - g) (fun y => Subtype.ext (hg' y).symm)
      (fun y => Subtype.ext (hg y).symm) (by rw [add_sub_add_right_eq_sub, map_sub]) hι hv₁ hu
    refine ⟨r, fun y => ?_⟩
    rw [← hr, sub_add_cancel, hv₁]
    rfl

end Dual

/-- A map of the manifold to the circle has no windings along circles of the surface that bound
discs in the manifold. -/
theorem apply_angleClass_eq_zero {n : ℕ} {c : Fin n → Circle → D.Surface}
    (hc : ∀ i, Topology.IsEmbedding (c i))
    (h : ∀ i, ∃ F : C(Metric.closedBall (0 : ℂ) 1, X.carrier),
      ∀ (z : Metric.closedBall (0 : ℂ) 1) (v : Circle), (z : ℂ) = v → F z = D.inclusion (c i v))
    {θ : C(X.carrier, Circle)} {u : C(D.Surface, AddCircle (1 : ℝ))}
    (hu : ∀ y, AddCircle.toCircle (u y) = θ (D.inclusion y)) {L : H1 D.Surface →ₗ[ℤ] ℤ}
    (hL : L ∈ windingSpan (range (range ∘ c))) : L (angleClass u) = 0 := by
  obtain ⟨p, rfl⟩ := exists_circleSum_eq hc hL
  have h0 : ∀ i, degree ⟨c i, (hc i).continuous⟩ (angleClass u) = 0 := fun i => by
    obtain ⟨F, hF⟩ := h i
    exact (degree_cls _ _).trans ((congrArg Circle.degree (ContinuousMap.ext fun v =>
      hu (c i v))).trans (Surgery.degree_comp_eq_zero_of_disc θ (c := ⟨D.inclusion ∘ c i,
        D.isDiagram.complexStructure.isEmbedding.continuous.comp (hc i).continuous⟩) hF))
  simp [circleSum, LinearMap.sum_apply, h0]

/-- **Two structures with one label** on a diagram have the same pairing with every map of the
manifold to the circle. -/
theorem chernFunction_eq_of_label_eq {F : BasedSurface} {d : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
    {P : BodyPair F} (hs : (D.spinGenerators s).Nonempty) (ht : (D.spinGenerators t).Nonempty)
    (h : IsDiagramPair s D d P) (h' : IsDiagramPair t D d P)
    {χ χ' : C(D.Surface, AddCircle (1 : ℝ)) →+ ℝ}
    (hχ : IsChernFunction D.inclusion X.orientation s χ)
    (hχ' : IsChernFunction D.inclusion X.orientation t χ') {θ : C(X.carrier, Circle)}
    {u : C(D.Surface, AddCircle (1 : ℝ))}
    (hu : ∀ y, AddCircle.toCircle (u y) = θ (D.inclusion y)) : χ u = χ' u := by
  obtain ⟨x, hx⟩ := hs
  obtain ⟨y, hy⟩ := ht
  obtain ⟨κ, hκ, hκx⟩ := h.exists_label
  obtain ⟨κ', hκ', hκy⟩ := h'.exists_label
  have hd : 0 < D.genus + 1 - 1 := by
    have := h.genus_pos
    omega
  let E := AnalyticBridge.pointed D hd
  have hS : Surface.IsOfType D.Surface (D.genus + 1 - 1) 0 0 := E.isOfType
  have := hS.compactSpace
  have ha : IsAttachingFamily D.lower D.basepoint := isAttachingFamily_of_isDiagramFamily
    (D := E) rfl (isDiagramFamily_lower E) (0 : Fin 1)
  have hb : IsAttachingFamily D.upper D.basepoint := isAttachingFamily_of_isDiagramFamily
    (D := E) rfl (isDiagramFamily_upper E) (0 : Fin 1)
  have hab : Crosses D.lower D.upper := E.crosses
  have ha' := ha.isCurveFamily
  have hb' := hb.isCurveFamily
  have hlabel : HasLabel (pullback (d.toHomeomorph : C(D.Surface, F)) κ) D.lower D.upper
      D.basepoint y.1 := fun φ μ f p hc hμ hf hp => by
    obtain ⟨-, q, -, hq⟩ := exists_hasTurns ha' hb' hf
    have hsum := hp.circleSum_add_eq_zero ha' hb' hab (fun w hw => hf.eventually_eq ha' hb' hw) hq
    exact (hκy y hy φ μ f p hc hμ hf hp).trans (apply_pullback_eq (E := E) hκ' hκ h.lower h.upper
      ⟨circleSum_mem_windingSpan (fun k => (ha.1 k).isEmbedding) p,
        eq_neg_of_add_eq_zero_left hsum ▸
          neg_mem (circleSum_mem_windingSpan (fun k => (hb.1 k).isEmbedding) q)⟩)
  obtain ⟨ψ, hψ⟩ := exists_isClassPairing hS ha (pullback (d.toHomeomorph : C(D.Surface, F)) κ)
  have hl : ∀ L ∈ windingSpan (range (range ∘ D.lower)), L (angleClass u) = 0 := fun L hL =>
    apply_angleClass_eq_zero (fun k => (ha.1 k).isEmbedding) (fun i =>
      let ⟨F, hF, _, _, hFc⟩ := D.isDiagram.isPointed.lower_bounds i
      ⟨⟨F, hF.continuous⟩, hFc⟩) hu hL
  have hr : ∀ L ∈ windingSpan (range (range ∘ D.upper)), L (angleClass u) = 0 := fun L hL =>
    apply_angleClass_eq_zero (fun k => (hb.1 k).isEmbedding) (fun i =>
      let ⟨F, hF, _, _, hFc⟩ := D.isDiagram.isPointed.upper_bounds i
      ⟨⟨F, hF.continuous⟩, hFc⟩) hu hL
  exact (hχ.eq_of_hasLabel hd hx (hκx x hx) hψ hl hr).trans
    (hχ'.eq_of_hasLabel hd hy hlabel hψ hl hr).symm

variable {F F' : BasedSurface} {d : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
  {d' : D'.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F'} {P : BodyPair F} {P' : BodyPair F'}

/-- **Structures with one label** on one diagram have one label on every other diagram. -/
theorem isDiagramPair_of_label_eq (hs : (D.spinGenerators s).Nonempty)
    (ht : (D.spinGenerators t).Nonempty) (hs' : (D'.spinGenerators s).Nonempty)
    (h : IsDiagramPair s D d P) (h' : IsDiagramPair t D d P) (k : IsDiagramPair s D' d' P') :
    IsDiagramPair t D' d' P' := by
  obtain ⟨x, hx⟩ := hs'
  obtain ⟨κ, hκ, hκx⟩ := k.exists_label
  refine ⟨k.isReadOn, k.lower, k.upper, κ, hκ, fun y hy φ μ f p hc hμ hf hp => ?_⟩
  have hd : 0 < D'.genus + 1 - 1 := by
    have := k.genus_pos
    omega
  let E := AnalyticBridge.pointed D' hd
  have hS : Surface.IsOfType D'.Surface (D'.genus + 1 - 1) 0 0 := E.isOfType
  have := hS.compactSpace
  have := hS.pathConnectedSpace
  have := hS.locallyPathConnectedSpace
  have ha : IsAttachingFamily D'.lower D'.basepoint := isAttachingFamily_of_isDiagramFamily
    (D := E) rfl (isDiagramFamily_lower E) (0 : Fin 1)
  have hb : IsAttachingFamily D'.upper D'.basepoint := isAttachingFamily_of_isDiagramFamily
    (D := E) rfl (isDiagramFamily_upper E) (0 : Fin 1)
  have hab : Crosses D'.lower D'.upper := E.crosses
  have ha' := ha.isCurveFamily
  have hb' := hb.isCurveFamily
  -- a loop at a generator of the other structure with the same turns
  obtain ⟨-, q, -, hq⟩ := exists_hasTurns ha' hb' hf
  have hsum := hp.circleSum_add_eq_zero ha' hb' hab (fun w hw => hf.eventually_eq ha' hb' hw) hq
  obtain ⟨η, hη⟩ := FloerTheory.TriangleEdges.exists_loop_of_combination hS (by omega) ha' hb' x.2
    (p := p) (q := q) fun u => by
      simpa [circleSum_cls] using LinearMap.congr_fun hsum (cls u)
  obtain ⟨ν, hν, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex ha' hb' hab η
  obtain ⟨e, he⟩ := exists_isDomain η
  refine Eq.trans ?_ (hκx x hx η ν e p hc hν he (hη e he).1)
  -- the maps dual to the two loops
  obtain ⟨δ, hδ, hdual⟩ := exists_dual_system hS ha
  obtain ⟨Q, hQ, -, hn, hfin, hdim⟩ := exists_intersectionForm ℚ hS hdual ha hδ
  obtain ⟨θ, hθ, hθχ⟩ := exists_dualMap hd hQ hdim hy hμ hf hp hc
  obtain ⟨θ', hθ', hθχ'⟩ := exists_dualMap hd hQ hdim hx hν he (hη e he).1 hc
  have hC := D.isDiagram.complexStructure
  have hC' := D'.isDiagram.complexStructure
  obtain ⟨u, hu⟩ := exists_toCircle_eq (θ.comp ⟨D'.inclusion, hC'.isEmbedding.continuous⟩)
  obtain ⟨u', hu'⟩ := exists_toCircle_eq (θ'.comp ⟨D'.inclusion, hC'.isEmbedding.continuous⟩)
  obtain ⟨g, hg⟩ := exists_realClass_eq_sub ((hθ u hu).trans (hθ' u' hu').symm)
  obtain ⟨v, hv⟩ := exists_toCircle_eq (θ.comp ⟨D.inclusion, hC.isEmbedding.continuous⟩)
  obtain ⟨v', hv'⟩ := exists_toCircle_eq (θ'.comp ⟨D.inclusion, hC.isEmbedding.continuous⟩)
  obtain ⟨r, hr⟩ := exists_realClass_of_surface D' hu hu' hg hC.isEmbedding.continuous hv hv'
  obtain ⟨χ, hχ⟩ := exists_isChernFunction_inclusion D s
  obtain ⟨χ', hχ'⟩ := exists_isChernFunction_inclusion D t
  have h1 := hθχ hC.isEmbedding.continuous hχ' v hv
  have h2 := hθχ' hC.isEmbedding.continuous hχ v' hv'
  have h3 : χ' v = χ' v' := sub_eq_zero.1 ((map_sub χ' v v').symm.trans (hr ▸ hχ'.eq_zero r))
  rw [chernFunction_eq_of_label_eq hs ht h h' hχ hχ' hv', ← h3, ← h1] at h2
  exact_mod_cast h2.symm

end RefinedNotions

end
