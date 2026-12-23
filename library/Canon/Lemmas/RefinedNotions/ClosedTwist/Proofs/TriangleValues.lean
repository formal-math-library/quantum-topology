/-
Lemmas only: values of the first Chern class along triangles with a torsion corner.
-/
import Canon.Lemmas.FloerAnalysis.CobordismMaps.TwoHandle.Proofs.PairReadings
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.EqualLabels
import Canon.Lemmas.FurtherProofs.FloerNaturality.Labels.Proofs.PointLabels
import Canon.Lemmas.FurtherProofs.FloerNaturality.Labels.Proofs.TriangleLabels
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Proofs.HomologySums

/-!
# Values of the first Chern class along triangles

The first Chern class of the structure of a generator has on the fibres of a map to the circle the
value of a label of the generator on the winding that is dual to the map on the surface.  So when
two manifolds share a surface and, on it, the class of a map to the circle, a triangle with a
torsion corner joins generators whose structures have the same value on it.

## Main results

* `RefinedNotions.ClosedTwist.hasChernValue_of_hasLabel`: the value of a label.
* `RefinedNotions.ClosedTwist.hasChernValue_of_triangle`: triangles.
-/

open Set Function FloerAnalysis FloerAnalysis.TwoHandle HeegaardFloer HeegaardFloer.CurveFamily
open Bruschlinsky Module StatementNotions
open FloerTheory.AbsoluteGrading FloerTheory.GradingAgreement FloerAnalysis.Isotopy
open FurtherProofs.FloerNaturality FurtherProofs.MonopoleKnot
open FurtherProofs.PropertyP (IsCircleMap)
open scoped Manifold ContDiff Real

noncomputable section

namespace RefinedNotions.ClosedTwist

variable {X X' : BasedThreeManifold} {s : X.SpinClass} {s' : X'.SpinClass}

/-- **The value of the first Chern class on a map to the circle** is minus that of a label of a
generator on the winding dual to the map. -/
theorem hasChernValue_of_hasLabel {D : AnalyticDiagram X.orientation} (hd : 0 < D.genus + 1 - 1)
    {Q : LinearMap.BilinForm ℚ (H1 D.Surface →ₗ[ℤ] ℚ)} (hQ : IsIntersectionForm ℚ Q)
    (hfin : FiniteDimensional ℚ (H1 D.Surface →ₗ[ℤ] ℚ))
    (hdim : finrank ℚ (H1 D.Surface →ₗ[ℤ] ℚ) = 2 * (D.genus + 1 - 1)) {x : D.Generator}
    (hx : x ∈ D.spinGenerators s) {κ : H1 D.Surface}
    (hκ : HasLabel κ D.lower D.upper D.basepoint x.1) {θ : C(X.carrier, Circle)}
    (hθ : IsCircleMap fun y => (θ y : ℂ)) {u : C(D.Surface, AddCircle (1 : ℝ))}
    (hu : ∀ y, AddCircle.toCircle (u y) = θ (D.inclusion y)) {L : H1 D.Surface →ₗ[ℤ] ℤ}
    (hL : evalClass (angleClass u) = Q ((Int.castAddHom ℚ).toIntLinearMap ∘ₗ L))
    (hLa : L ∈ windingSpan (range (range ∘ D.lower)))
    (hLb : L ∈ windingSpan (range (range ∘ D.upper))) :
    MonopoleFloer.HasChernValue X.orientation s (fun y => θ y) (-L κ) := by
  let E := AnalyticBridge.pointed D hd
  have hS : Surface.IsOfType D.Surface (D.genus + 1 - 1) 0 0 := E.isOfType
  have := hS.compactSpace
  have := hS.pathConnectedSpace
  have := hS.locallyPathConnectedSpace
  have ha : IsAttachingFamily D.lower D.basepoint := isAttachingFamily_of_isDiagramFamily
    (D := E) rfl (isDiagramFamily_lower E) (0 : Fin 1)
  have hb : IsAttachingFamily D.upper D.basepoint := isAttachingFamily_of_isDiagramFamily
    (D := E) rfl (isDiagramFamily_upper E) (0 : Fin 1)
  have hab : Crosses D.lower D.upper := E.crosses
  have ha' := ha.isCurveFamily
  have hb' := hb.isCurveFamily
  -- a loop of discs with the turns of the winding, and the map dual to it
  obtain ⟨p, hp⟩ := exists_circleSum_eq (fun k => (ha.1 k).isEmbedding) (neg_mem hLa)
  obtain ⟨q, rfl⟩ := exists_circleSum_eq (fun k => (hb.1 k).isEmbedding) hLb
  obtain ⟨φ, hφ⟩ := FloerTheory.TriangleEdges.exists_loop_of_combination hS (by omega) ha' hb' x.2
    (p := p) (q := q) fun u => by
      simpa [circleSum_cls] using LinearMap.congr_fun (eq_neg_iff_add_eq_zero.1 hp) (cls u)
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex ha' hb' hab φ
  obtain ⟨f, hf⟩ := exists_isDomain φ
  obtain ⟨⟨e, he, v, hv, η, ho, hs, hvs, hη, hη1, hd, hdeg⟩, w, hw, key⟩ :=
    exists_surfaceClass hd hQ hdim hx hμ hf (hφ f hf).1 ha'.continuous
  obtain ⟨g, hg⟩ := key η hη.continuous hη1 hd
  rw [← LinearMap.neg_apply, ← hp, ← hκ φ μ f p ha'.continuous hμ hf (hφ f hf).1]
  -- the two maps differ by a real function
  let η' : C(X.carrier, Circle) :=
    ⟨fun y => ⟨η y, mem_sphere_zero_iff_norm.2 (hη1 y)⟩, hη.continuous.subtype_mk _⟩
  obtain ⟨r, hr⟩ := exists_realClass_eq_sub (u := u) (u' := realClass g + w) (by
    rw [map_add, angleClass_realClass, zero_add, hL, hw, hp, LinearMap.comp_neg, map_neg, neg_neg])
  obtain ⟨t, ht⟩ := exists_toCircle_eq θ
  obtain ⟨t', ht'⟩ := exists_toCircle_eq η'
  obtain ⟨F, hF⟩ := exists_realClass_of_surface D hu (fun y => Subtype.ext (hg y).symm) hr
    continuous_id ht ht'
  refine hasChernValue_of_sameClassOn ⟨e, he, v, hv, ho, hs, hvs, hη, hη1, hdeg⟩ hθ
    ⟨fun y => 2 * π * F y, by fun_prop, fun y _ => ?_⟩
  have e : θ y = η' y * Circle.exp (2 * π * F y) := by
    rw [← ht y, ← ht' y, ← sub_add_cancel t t', hF, ContinuousMap.add_apply, AddCircle.toCircle_add,
      realClass_apply, AddCircle.toCircle_apply_mk, div_one, mul_comm]
  exact (congrArg Subtype.val e).trans (by rw [Circle.coe_mul, Circle.coe_exp]; rfl)

/-- **Triangles with a torsion corner** join generators whose structures have the same value of the
first Chern class on a map to the circle that the two manifolds have in common on the surface. -/
theorem hasChernValue_of_triangle {Q : MultiDiagram 4} [Subsingleton (Fin Q.k)]
    {Δ : MultiAnalyticData Q} {m : Fin Q.k} {i j l : Fin 4} {hij : i < j} {hjl : j < l}
    (E : PairEmbedding X Δ m hij) (E' : PairEmbedding X' Δ m (hij.trans hjl)) {θ : X.carrier → ℂ}
    {θ' : X'.carrier → ℂ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ)
    (hθ' : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ') (h1 : ∀ x, ‖θ x‖ = 1) (h1' : ∀ x, ‖θ' x‖ = 1)
    {v : Q.Surface → ℝ} (hv : Continuous v)
    (h : ∀ p, θ' (E'.inclusion p) = θ (E.inclusion p) * Complex.exp (v p * Complex.I))
    {x : ↥(torus (range ∘ Q.curve i) ∩ torus (range ∘ Q.curve j))}
    {q : ↥(torus (range ∘ Q.curve j) ∩ torus (range ∘ Q.curve l))}
    {y : ↥(torus (range ∘ Q.curve i) ∩ torus (range ∘ Q.curve l))}
    (hq : IsTorsionGenerator (range ∘ Q.curve j) (range ∘ Q.curve l) (Q.w m) q)
    (ψ : TriangleClass (torus (range ∘ Q.curve i)) (torus (range ∘ Q.curve j))
      (torus (range ∘ Q.curve l)) x.1 q.1 y.1)
    (hx : x ∈ E.diagram.spinGenerators s) (hy : y ∈ E'.diagram.spinGenerators s') {k : ℤ}
    (hk : MonopoleFloer.HasChernValue X.orientation s θ k) :
    MonopoleFloer.HasChernValue X'.orientation s' θ' k := by
  have hd := Q.d_pos
  have hk1 : Q.k = 1 := by
    have := Fin.subsingleton_iff_le_one.1 ‹Subsingleton (Fin Q.k)›
    have := m.2
    omega
  have hS : Surface.IsOfType Q.Surface Q.d 0 0 := by
    have := Q.d_add_one
    exact (show Q.genus = Q.d by omega) ▸ Q.isOfType
  have ha : IsAttachingFamily (Q.curve i) (Q.w m) := isAttachingFamily_of_isDiagramFamily
    (D := Q.pair i j hij.ne) hk1 (isDiagramFamily_lower _) m
  have hb : IsAttachingFamily (Q.curve j) (Q.w m) := isAttachingFamily_of_isDiagramFamily
    (D := Q.pair i j hij.ne) hk1 (isDiagramFamily_upper _) m
  have hc : IsAttachingFamily (Q.curve l) (Q.w m) := isAttachingFamily_of_isDiagramFamily
    (D := Q.pair j l hjl.ne) hk1 (isDiagramFamily_upper _) m
  have hx' : ∀ {i j : Fin 4}, i < j → Crosses (Q.curve i) (Q.curve j) := fun h k k' s t =>
    Q.transverse _ _ h.ne k k' s t
  -- the class of the maps on the surface
  let η : C(X.carrier, Circle) :=
    ⟨fun y => ⟨θ y, mem_sphere_zero_iff_norm.2 (h1 y)⟩, hθ.continuous.subtype_mk _⟩
  let η' : C(X'.carrier, Circle) :=
    ⟨fun y => ⟨θ' y, mem_sphere_zero_iff_norm.2 (h1' y)⟩, hθ'.continuous.subtype_mk _⟩
  have hC := E.isDiagram.complexStructure
  have hC' := E'.isDiagram.complexStructure
  obtain ⟨u, hu⟩ := exists_toCircle_eq (η.comp ⟨E.inclusion, hC.isEmbedding.continuous⟩)
  obtain ⟨u', hu'⟩ := exists_toCircle_eq (η'.comp ⟨E'.inclusion, hC'.isEmbedding.continuous⟩)
  have huu : angleClass u' = angleClass u := by
    let r : C(Q.Surface, ℝ) := ⟨fun p => (2 * π)⁻¹ * v p, by fun_prop⟩
    have hr : ∀ p, 2 * π * r p = v p := fun p => mul_inv_cancel_left₀ Real.two_pi_pos.ne' _
    have e : u' = realClass r + u := ContinuousMap.ext fun p =>
      AddCircle.injective_toCircle one_ne_zero (Subtype.ext (by
        rw [ContinuousMap.add_apply, AddCircle.toCircle_add, hu, hu', realClass_apply,
          AddCircle.toCircle_apply_mk, div_one, hr, Circle.coe_mul, Circle.coe_exp, mul_comm]
        exact h p))
    rw [e, map_add, angleClass_realClass, zero_add]
  -- the winding dual to it
  obtain ⟨δ, hδ, hdual⟩ := exists_dual_system hS ha
  obtain ⟨P, hP, -, hn, hfin, hdim⟩ := exists_intersectionForm ℚ hS hdual ha hδ
  obtain ⟨L, hL⟩ := exists_dualValue_eq (fun k => circleMap (ha.1 k)) (fun k => circleMap (hδ.1 k))
    (angleClass u)
  have hPL : evalClass (angleClass u) = P ((Int.castAddHom ℚ).toIntLinearMap ∘ₗ L) := by
    refine (P.toDual hn).symm_apply_eq.1 (LinearMap.ext fun κ => ?_)
    exact (toDual_symm_evalClass hdual ha hδ hP hn hdim κ _).trans (congrArg Int.cast (hL κ).symm)
  have hspan : ∀ {c : Fin Q.d → Circle → Q.Surface}, IsAttachingFamily c (Q.w m) →
      (∀ M ∈ windingSpan (range (range ∘ c)), M (angleClass u) = 0) →
      L ∈ windingSpan (range (range ∘ c)) := fun hc h =>
    mem_windingSpan_of_dual hS hc hP hn hdim hPL fun k => h _ (degree_mem_windingSpan
      (γ := circleMap (hc.1 k)) (hc.1 k).isEmbedding ⟨k, rfl⟩)
  have hLa := hspan ha fun M hM => apply_angleClass_eq_zero (D := E.diagram) (θ := η)
    (fun k => (ha.1 k).isEmbedding) (fun k =>
      let ⟨F, hF, _, _, hFc⟩ := E.isDiagram.isPointed.lower_bounds k
      ⟨⟨F, hF.continuous⟩, hFc⟩) hu hM
  have hLb := hspan hb fun M hM => apply_angleClass_eq_zero (D := E.diagram) (θ := η)
    (fun k => (hb.1 k).isEmbedding) (fun k =>
      let ⟨F, hF, _, _, hFc⟩ := E.isDiagram.isPointed.upper_bounds k
      ⟨⟨F, hF.continuous⟩, hFc⟩) hu hM
  have hLc := hspan hc fun M hM => huu ▸ apply_angleClass_eq_zero (D := E'.diagram) (θ := η')
    (fun k => (hc.1 k).isEmbedding) (fun k =>
      let ⟨F, hF, _, _, hFc⟩ := E'.isDiagram.isPointed.upper_bounds k
      ⟨⟨F, hF.continuous⟩, hFc⟩) hu' hM
  -- the labels of the generators
  have hw : ∀ {n} k, Q.w m ∉ range (Q.curve n k) := fun k hk =>
    Q.w_notMem m _ (mem_iUnion.2 ⟨k, hk⟩)
  obtain ⟨κ, hκ⟩ := exists_hasLabel hS ha hb (hx' hij) x.2
  obtain ⟨κ', hκ'⟩ := exists_hasLabel hS ha hc (hx' (hij.trans hjl)) y.2
  have e : L κ = L κ' := HasLabel.apply_eq hS (by omega) ha.isCurveFamily hb.isCurveFamily
    hc.isCurveFamily (hx' hij) (hx' hjl) (hx' (hij.trans hjl)) (fun k => (ha.1 k).isEmbedding)
    (fun k => (hb.1 k).isEmbedding) (fun k => (hc.1 k).isEmbedding) hw hw hw hq ψ hκ hκ' hLa hLb hLc
  obtain rfl := hasChernValue_unique hk (hasChernValue_of_hasLabel (D := E.diagram) (θ := η) hd hP
    hfin hdim hx hκ ⟨hθ, h1⟩ hu hPL hLa hLb)
  exact e ▸ hasChernValue_of_hasLabel (D := E'.diagram) (θ := η') hd hP hfin hdim hy hκ'
    ⟨hθ', h1'⟩ hu' (huu ▸ hPL) hLa hLc

end RefinedNotions.ClosedTwist

end
