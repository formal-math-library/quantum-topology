/-
Changes of the lower circles near long necks on any surface, with signs.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.LongNecks
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.EdgeWindings
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Proofs.CrossingMaps
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Proofs.LowerNeckHoms

/-!
# Signed squares of a long neck

Near a long neck the generators with a crossing of the torus carry the signed complexes of the
triple to those of the stabilised triple, with the signs of their last crossings.  Changes of the
lower circles commute with these maps.

## Main definitions

* `RefinedNotions.SignedNaturality.IsMapAbove`: maps to the circle that are trivial on the torus.

## Main results

* `RefinedNotions.SignedNaturality.IsLongNeck.eventually_hasLowerSquare`: changes of the lower circles.
-/

open CategoryTheory Set Metric Filter HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Stab FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality hiding HasCountsAbove
open FurtherProofs.NeckTriangles RefinedNotions.SignedNecks
open FarFloer.Signs hiding crossAngle
open scoped Manifold ContDiff ENNReal NNReal Real

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {D W : MultiDiagram 3} {V : ∀ i j, Set (D.Generator i j)} {Δ : MultiAnalyticData D}
  {J : Fin 3 → Fin 3 → D.PathOn} {K : D.FamilyOn} {δ : Fin 3 → Circle → AngleTorus}
  {Δ₁ : MultiAnalyticData W} {J₁ : Fin 3 → Fin 3 → W.PathOn}
  {o : ∀ i j, D.Generator i j → ∀ p ∈ range (δ i) ∩ range (δ j), W.Generator i j}

/-- The map `u'` to the circle is `u` on the first circles of each family of `W`, and it is trivial
on the last one. -/
def IsMapAbove (u : C(D.Surface, Circle)) (u' : C(W.Surface, Circle)) : Prop :=
  ∃ j : Fin D.d → Fin W.d, (∀ k, (j k : ℕ) = k) ∧
    ∀ i, EdgeSigns.IsMapOver j (D.curve i) (W.curve i) u u'

/-- Near a long neck the map `u'` is `u` on the circles of the surface, and it is trivial on the
circles of the torus. -/
theorem IsMapAbove.apply {c : BoundaryCoordinates D.Surface 1} {hc : (c.coord 0).target = ball 0 4}
    {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)} {hδ : IsTorusSystem δ}
    {u : C(D.Surface, Circle)} {u' : C((modelMultiDiagram D c hc hdis hδ).Surface, Circle)}
    (h : IsMapAbove u u') : (∀ x ∈ circleUnion D, u' (oldMap c x) = u x) ∧
      ∀ i, ∀ y ∈ range (δ i), u' (newMap c y) = 1 := by
  obtain ⟨j, hj, h⟩ := h
  obtain rfl : j = Fin.castSucc := funext fun k => Fin.ext (hj k)
  have e := fun i => isJoinedFamily_model hc hdis hδ i
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨i, k, t, rfl⟩ := mem_iUnion₂.1 hx
    exact (congrArg u' ((e i).castSucc k t)).symm.trans ((h i).1 k t)
  · rintro i _ ⟨t, rfl⟩
    exact (congrArg u' ((e i).last t)).symm.trans ((h i).2 (Fin.last _) (fun ⟨k, hk⟩ =>
      (Fin.castSucc_lt_last k).ne hk) t)

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **Changes of the lower circles** commute with the maps `x ↦ x × {q}` and `x ↦ x × {r}` near a
long neck. -/
theorem IsLongNeck.eventually_hasLowerSquare (h : IsLongNeck V Δ J K δ W Δ₁ J₁ o) (hk : D.k = 1)
    {N : ℕ} (hN : HasLowTriangleBound D V N)
    (hN' : ∀ i j (hij : i < j), HasLowDomainBound (D.pair i j hij.ne) (V i j) N)
    (hV : ∀ i j, i < j → ∀ x ∈ V i j, ∀ y, Nonempty (D.DiscClass x y) → y ∈ V i j) {m : Fin D.k}
    {m' : Fin W.k} (hVm : V 0 1 = torsionGenerators D m 0 1) {u : C(D.Surface, Circle)}
    {u' : C(W.Surface, Circle)} (hu : IsMapAbove u u')
    {A : Set (Fin D.d → Circle → D.Surface)} {A' : Set (Fin W.d → Circle → W.Surface)}
    (hA : ∀ i, D.curve i ∈ A ↔ W.curve i ∈ A')
    (htop : ((absoluteRule _ _).twist (classTwist u A)).HasHatTop m 0 1 (J 0 1)) {q r : AngleTorus}
    (hq : q ∈ range (δ 1) ∩ range (δ 2)) (hr : r ∈ range (δ 0) ∩ range (δ 2))
    {S₂' : Set (W.Generator 1 2)} {S₃' : Set (W.Generator 0 2)}
    (h₂ : ∀ x p hp, o 1 2 x p hp ∈ S₂' ↔ x ∈ V 1 2) (h₃ : ∀ x p hp, o 0 2 x p hp ∈ S₃' ↔ x ∈ V 0 2)
    (H : IsLowerCorner D m (V 1 2) (V 0 2)) (H' : IsLowerCorner W m' S₂' S₃') :
    ∀ᶠ P in nearPaths Δ₁ (i := 1) (j := 2) (by decide) (J₁ 1 2) ×ˢ
        nearPaths Δ₁ (i := 0) (j := 2) (by decide) (J₁ 0 2),
      Δ₁.IsRegularPath 3 1 2 (by decide) P.1 → Δ₁.IsRegularPath 3 0 2 (by decide) P.2 →
      ∀ (ι₂ : V 1 2 → S₂') (ι₃ : V 0 2 → S₃'), (∀ x, (ι₂ x).1 = o 1 2 x.1 q hq) →
        (∀ x, (ι₃ x).1 = o 0 2 x.1 r hr) →
        SignRule.HasLowerSquare ((absoluteRule _ _).twist (classTwist u A))
          ((absoluteRule _ _).twist (classTwist u' A')) m m' H.product.ne.1 H.product.ne.1 ι₂ ι₃
          (fun x => lastSign (crossingFrame (W.curve 1) (W.curve 2) (ι₂ x).1.1).1)
          (fun x => lastSign (crossingFrame (W.curve 0) (W.curve 2) (ι₃ x).1.1).1) Δ Δ₁
          (J 1 2) (J 0 2) P.1 P.2 := by
  obtain @⟨T, hT, J, K, S, B, C, O, ρ, t, χ, c, hc, hdis, β, Δ', J', K', Θ, h, hd, hs, hρ⟩ := h
  obtain ⟨hW, hW'⟩ := hu.apply
  have : Subsingleton (Fin D.k) := hk ▸ inferInstance
  obtain rfl : m' = m := this.elim m' m
  filter_upwards [SignedNaturality.eventually_hasLowerSquare h hd hT hk hW hW' hA rfl rfl hs hρ hN
    hN' hV hVm htop hq hr h₂ h₃ H H'] with P hP h1 h2 ι₂ ι₃ e₂ e₃
  obtain rfl : ι₂ = AreAbove.lift h₂ hq := funext fun x => Subtype.ext (e₂ x)
  obtain rfl : ι₃ = AreAbove.lift h₃ hr := funext fun x => Subtype.ext (e₃ x)
  exact (hP h1 h2).of_eq (fun x => lastSign_overGenerator hc hdis x.1 hq)
    fun x => lastSign_overGenerator hc hdis x.1 hr

end RefinedNotions.SignedNaturality
