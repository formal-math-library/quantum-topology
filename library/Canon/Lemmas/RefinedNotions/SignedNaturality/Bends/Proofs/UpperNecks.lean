/-
Short necks for changes and exchanges of the upper circles, for the signed groups.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.CoordinateNecks
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.UpperCrossings

/-!
# Changes of the upper circles of signed groups over short necks

Three families of circles are off a disc.  Over short necks at almost every point near the centre of
the disc there are maps `x ↦ x × {p}` of the signed groups, and they commute with the changes and
the exchanges of the upper circles.

## Main results

* `RefinedNotions.SignedNaturality.frequently_exists_hasUpperSquare`: **the necks**.
-/

open CategoryTheory Set Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab Topology
open FurtherTheory.FloerNaturality FurtherProofs.NeckTriangles
open FurtherProofs.FloerNaturality hiding circleComplex
open FloerAnalysis.FlavourLevels (IsClassClosed)
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))]
  {E : PointedDiagram} (m : Fin E.k)

/-- **Changes and exchanges of the upper circles** are morphisms of hat tops. -/
theorem CircleTheory.IsTurn.exists_eq_circleHom {u : C(E.Surface, Circle)} {S S' : TupleSystem E}
    {a b b' : CircleFamily E} {ha : IsDiagramFamily E a} {hb : IsDiagramFamily E b}
    {hb' : IsDiagramFamily E b'} {hx : CurveFamily.Crosses a b} {hx' : CurveFamily.Crosses a b'}
    {Z : MarkedSurface E.Surface} {r : CirclePath S ha hb hx Z} {q : CirclePath S' ha hb' hx' Z} {t}
    (ht : (circleTheory u m).IsTurn r q t) :
    ∃ h : HasCircleHoms u m S S' ![a, b, b'], t = circleHom h r q := by
  obtain ⟨h, q⟩ | ⟨h, q⟩ := ht
  exacts [⟨hasCircleHoms_of_isSided u m h, rfl⟩, ⟨(h u).hasCircleHoms rfl rfl rfl, rfl⟩]

variable {N : NeckPlace E} {c : BoundaryCoordinates E.Surface 1}
  {hc : IsShrunkCoordinate c N.coord (1 / 2)} {u : C(E.Surface, Circle)}
  {u' : C((N.model hc).Surface, Circle)}

/-- **Over short necks** there are maps `x ↦ x × {p}`, and they commute with the changes and the
exchanges of the upper circles. -/
theorem frequently_exists_hasUpperSquare (hu : ∀ x ∉ (c.coord 0).source, u' (oldMap c x) = u x)
    (hu' : ∀ y ∉ (torusCoordinates.coord 0).source, u' (newMap c y) = 1)
    {a : Fin 3 → CircleFamily E} (H : AreFamilies E a) (ha : ∀ i, N.Misses (a i))
    {M : NeckPlace E} (haM : ∀ i, M.Misses (a i)) (hM : IsShrunkCoordinate N.coord M.coord (1 / 2))
    {S S₂ : TupleSystem E} {n : ℕ} (hn : HasLowTriangleBound H.multi (H.turnGens m S S₂) n)
    (hn' : ∀ i j (hij : i < j), HasLowDomainBound (H.multi.pair i j hij.ne)
      (H.turnGens m S S₂ i j) n)
    {Δ : MultiAnalyticData H.multi} (hΔ : M.IsQuietSet Δ.nearDiagonal) {Z : MarkedSurface E.Surface}
    (hZ : M.IsKeptBy Z) {h₀ : IsDiagramFamily E (a 0)} {h₁ : IsDiagramFamily E (a 1)}
    {h₂ : IsDiagramFamily E (a 2)} {h₀₁ : CurveFamily.Crosses (a 0) (a 1)}
    {h₀₂ : CurveFamily.Crosses (a 0) (a 2)}
    {r : LowPath (D := withCircles h₀ h₁ h₀₁) (Δ.pairData 0 1 (by decide)) 3
      {x | x.1 ∈ S (a 0) (a 1)} Z}
    {q : LowPath (D := withCircles h₀ h₂ h₀₂) (Δ.pairData 0 2 (by decide)) 3
      {x | x.1 ∈ S₂ (a 0) (a 2)} Z}
    (hr : (markedMultiData (M := H.multi) Z Δ).IsRegularPath 3 0 1 (by decide) r.1)
    (hq : (markedMultiData (M := H.multi) Z Δ).IsRegularPath 3 0 2 (by decide) q.1) {t}
    (ht : (circleTheory u m).IsTurn (⟨_, r⟩ : CirclePath S h₀ h₁ h₀₁ Z)
      (⟨_, q⟩ : CirclePath S₂ h₀ h₂ h₀₂ Z) t) :
    ∃ᶠ p in 𝓝 (0 : ℂ), ∃ (σ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus)
      (hσ : IsTorusMotion σ) (δ : Fin 3 → Circle → AngleTorus) (hδ : IsTorusSystem δ),
      σ '' range torusLower = range torusLower ∧
      range ∘ δ = range ∘ ![torusLower, torusUpper, σ ∘ torusUpper] ∧ IsThinSystem δ ![1, 2, 0] ∧
      ∀ (τ : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E.Surface) (hτ : IsDiscTranslation M.coord p τ),
        ∃ S₁ S₀, IsTorusStructure S₁ ∧ IsTorusStructure S₀ ∧
        ∃ U ∈ 𝓝 (AngleTorus.mk 1 1), ∃ κ : ℝ≥0, ∃ l ∈ Ioc (0 : ℝ) 1, ∀ᶠ b in 𝓝[>] (0 : ℝ),
          ∃ (X : MarkedSurface (N.model hc).Surface)
            (Δ' : MultiAnalyticData (H.addCircle N hc ha hδ).multi)
            (P' Q' : MarkedPath (M := (H.addCircle N hc ha hδ).multi) X),
            IsMultiNeck (N.ofFamilies H ha) hc hδ (show (0 : Fin 3) ≠ 1 by decide) Δ
              (Z := markedThrough ⟨E.Surface, τ, hτ.1⟩ Z) r.1 U κ l S₁ b (σ := .refl _ _ _)
                (fun _ _ => rfl) X P' ∧
            IsMultiNeck (N.ofFamilies H ha) hc hδ (show (0 : Fin 3) ≠ 2 by decide) Δ
              (Z := markedThrough ⟨E.Surface, τ, hτ.1⟩ Z) q.1 U κ l S₀ b hσ.eq_self X Q' ∧
            IsNearlySymmetricPathFor SymmetricProductSpace.mk
              (markedMultiData (M := (H.addCircle N hc ha hδ).multi) X Δ').nearDiagonal
              (markedMultiData (M := (H.addCircle N hc ha hδ).multi) X Δ').metric P' ∧
            IsNearlySymmetricPathFor SymmetricProductSpace.mk
              (markedMultiData (M := (H.addCircle N hc ha hδ).multi) X Δ').nearDiagonal
              (markedMultiData (M := (H.addCircle N hc ha hδ).multi) X Δ').metric Q' ∧
            (crossingMaps hc m u u').HasNecks (ha 0) (ha 1)
              (⟨_, r⟩ : CirclePath S h₀ h₁ h₀₁ Z) P' ∧
            (crossingMaps hc m u u').HasUpperSquare H ha hδ Δ' P' Q' (AngleTorus.mk 1 1)
              (σ (AngleTorus.mk 1 1)) t := by
  obtain ⟨hS, rfl⟩ := ht.exists_eq_circleHom
  have hk : E.k = 1 := hS.isUpperCorner.product.one
  have hV : IsClassClosed (H.multi.pair 0 1 (by decide)) (H.turnGens m S S₂ 0 1) :=
    hS.isUpperCorner.product.fst.closed
  refine (frequently_exists_upperLongNecks (N.ofFamilies H ha) hc hk hn hn'
    (M := M.ofFamilies H haM) hM hΔ hZ hr hq).mono fun p ⟨σ, hσ, δ, hδ, hσl, hδr, ht, key⟩ =>
      ⟨σ, hσ, δ, hδ, hσl, hδr, ht, fun τ hτ => ?_⟩
  have hα : range (δ 0) = range torusLower := congrFun hδr 0
  have hβ : range (δ 1) = range torusUpper := congrFun hδr 1
  have hall : range (δ 0) ∩ range (δ 1) = {AngleTorus.mk 1 1} := by
    rw [hα, hβ, range_torusLower_inter_range_torusUpper]
  have m₁ : AngleTorus.mk 1 1 ∈ range (δ 0) ∩ range (δ 1) := hall.ge rfl
  have m₂ : σ (AngleTorus.mk 1 1) ∈ range (δ 0) ∩ range (δ 2) :=
    ⟨hα.ge (hσl.subset (mem_image_of_mem σ ⟨1, rfl⟩)), (congrFun hδr 2).ge ⟨1, rfl⟩⟩
  obtain ⟨S₁, S₀, hS₁, hS₀, U, hU, κ, l, hl, key⟩ := key τ hτ
  refine ⟨S₁, S₀, hS₁, hS₀, U, hU, κ, l, hl, key.mono fun b ⟨X, Δ', P', Q', h₁', h₀', hP', hQ', Δ₂,
    _, hlong⟩ => ⟨X, Δ', P', Q', h₁', h₀', hP', hQ', ?_, fun S' S₂' A₁ A₂ => ?_⟩⟩
  · refine hasNecks_of_range_eq (h₀' := (H.addCircle N hc ha hδ).isDiagramFamily 0)
      (h₁' := (H.addCircle N hc ha hδ).isDiagramFamily 1)
      (h₀₁' := (H.addCircle N hc ha hδ).crosses 0 1 (by decide)) hα hβ (ha 0) (ha 1) hk
      ((isNearlySymmetricPathFor_markedMultiData (M := (H.addCircle N hc ha hδ).multi) X Δ'
        (show (0 : Fin 3) ≠ 1 by decide)).1 hP') fun S' hS' => ?_
    obtain ⟨O, hO, key⟩ := hlong.exists_isCrossingHom (r := ⟨_, r⟩) hk (hn' 0 1 (by decide)) hV hu
      hu' m₁ (fun r hr => hall.subset hr) S' fun x p hp => by
        obtain rfl := hall.subset hp
        exact hS' x.1 x.2
    exact ⟨O, hO, fun q hq _ => key ⟨_, q⟩ hq ((isNearlySymmetricPathFor_markedMultiData
      (M := (H.addCircle N hc ha hδ).multi) X Δ' (show (0 : Fin 3) ≠ 1 by decide)).2 q.2.1)⟩
  · obtain ⟨O, hO, O', hO', key⟩ := hlong.exists_comp_circleHom (r := ⟨_, r⟩) (q := ⟨_, q⟩) hn
      hn' hS hu hu' m₁ m₂ hr hq S' S₂' A₁ A₂
    refine ⟨O, hO, O', hO', fun r' q' _ _ hr' hq' hP hQ g g' t' hg hg' ht' => ?_⟩
    obtain ⟨hS', rfl⟩ := CircleTheory.IsTurn.exists_eq_circleHom (E := N.model hc) m ht'
    exact key r' q' hr' hq' hP hQ hS' hg hg'

end RefinedNotions.SignedNaturality
