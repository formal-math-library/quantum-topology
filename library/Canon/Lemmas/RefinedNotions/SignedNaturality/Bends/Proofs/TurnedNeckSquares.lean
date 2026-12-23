/-
Changes of the upper circles of a triple near long necks of the turned triple, with signs.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.MarkedNecks
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.UpperLongNecks
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.UpperNeckSquares
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.FaceHoms
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.CornerHoms

/-!
# Signed squares of a long neck of the turned triple

The first family of a triple is that of the lower circles, and the two others are upper ones.  The
triple that begins with the second family has long necks, and the changes of the upper circles of
the triple commute with the signed maps that add a crossing of the torus.

## Main results

* `RefinedNotions.SignedNaturality.IsLongNeck.eventually_isCarriedBy_turned`,
  `RefinedNotions.SignedNaturality.IsTurnedNeck.eventually_isCarriedBy`: adding a crossing.
* `RefinedNotions.SignedNaturality.IsLongNeck.eventually_hasUpperSquare_turned`: the squares.
* `RefinedNotions.SignedNaturality.IsTurnedNeck.eventually_hasUpperSquare`: those over marked surfaces.
-/

open CategoryTheory Set Function Metric Filter HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Stab FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality hiding HasCountsAbove
open FurtherProofs.NeckTriangles RefinedNotions.SignedNecks
open FarFloer.Signs hiding crossAngle
open FloerAnalysis.FlavourLevels (IsClassClosed)
open scoped Manifold ContDiff ENNReal NNReal Real

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {D : MultiDiagram 3} {m : Fin D.k}

/-- **Corners of the turned triple.** -/
theorem IsUpperCorner.turnedTriple {S₁ : Set (D.Generator 0 1)} {S₃ : Set (D.Generator 0 2)}
    (H : IsUpperCorner D m S₁ S₃) :
    IsUpperCorner (turnedTriple D) (i := 2) (j := 0) (l := 1) m S₁ S₃ :=
  ⟨H.product.turnedTriple, H.joined⟩

variable {V : ∀ i j, Set (D.Generator i j)}

section Turned

variable {D' : MultiDiagram 3} {Δ : MultiAnalyticData D}
  {J : Fin 3 → Fin 3 → D.PathOn} {K : D.FamilyOn} {δ : Fin 3 → Circle → AngleTorus}
  {Δ' : MultiAnalyticData D'} {J' : Fin 3 → Fin 3 → D'.PathOn}
  {o : ∀ i j, (turnedTriple D).Generator i j → ∀ p ∈ range (δ i) ∩ range (δ j),
    (turnedTriple D').Generator i j}

/-- **The complexes near a path of a long neck** of the turned triple are those of the surface, with
the signs of the last crossings. -/
theorem IsLongNeck.eventually_isCarriedBy_turned
    (h : IsLongNeck (turnedSets V) (Δ.face ![1, 2, 0] (by decide) D.two_le) J K δ (turnedTriple D')
      (Δ'.face ![1, 2, 0] (by decide) D'.two_le) J' o) (hk : D.k = 1) {N : ℕ}
    (hN : HasLowDomainBound (D.pair 0 1 (by decide)) (V 0 1) N)
    (hV : IsClassClosed (D.pair 0 1 (by decide)) (V 0 1)) {m' : Fin D'.k} {u : C(D.Surface, Circle)}
    {u' : C(D'.Surface, Circle)} (hu : IsMapAbove u u') {A : Set (Fin D.d → Circle → D.Surface)}
    {A' : Set (Fin D'.d → Circle → D'.Surface)} (hA : ∀ i, D.curve i ∈ A ↔ D'.curve i ∈ A')
    {p : AngleTorus} (hp : p ∈ range (δ 2) ∩ range (δ 0))
    (hall : ∀ r ∈ range (δ 2) ∩ range (δ 0), r = p)
    {S' : Set (D'.Generator 0 1)} (hS : ∀ x p hp, o 2 0 x p hp ∈ S' ↔ x ∈ V 0 1) :
    ∀ᶠ P in nearPaths Δ' (i := 0) (j := 1) (by decide) (orderedPath (D := D') J' 2 0),
      ∀ ι : V 0 1 → S', (∀ x, (ι x).1 = o 2 0 x.1 p hp) →
      (((absoluteRule _ _).twist (classTwist u A)).pathComplex m (orderedPath J 2 0)
        (V 0 1)).IsCarriedBy (((absoluteRule _ _).twist (classTwist u' A')).pathComplex m' P S') ι
          fun x => lastSign (crossingFrame (D'.curve 0) (D'.curve 1) (ι x).1.1).1 := by
  obtain ⟨e, he', hu⟩ := hu
  exact h.eventually_isCarriedBy_reverse (m := m) hk (show (0 : Fin 3) < 2 by decide)
    (hasLowDomainBound_swap (by decide) hN)
    (fun x hx y hy => (isClassClosed_swap (by decide) hV x y hy).1 hx)
    ⟨e, he', fun i => hu (![1, 2, 0] i)⟩ (fun i => hA (![1, 2, 0] i)) hS hp hall

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **Changes of the upper circles** commute with the maps `x ↦ x × {q}` and `x ↦ x × {r}` near a
long neck of the turned triple. -/
theorem IsLongNeck.eventually_hasUpperSquare_turned
    (h : IsLongNeck (turnedSets V) (Δ.face ![1, 2, 0] (by decide) D.two_le) J K δ (turnedTriple D')
      (Δ'.face ![1, 2, 0] (by decide) D'.two_le) J' o) (hk : D.k = 1) {N : ℕ}
    (hN : HasLowTriangleBound D V N)
    (hN' : ∀ i j (hij : i < j), HasLowDomainBound (D.pair i j hij.ne) (V i j) N)
    (hV : ∀ i j, i < j → ∀ x ∈ V i j, ∀ y, Nonempty (D.DiscClass x y) → y ∈ V i j) {m' : Fin D'.k}
    (hVm : V 1 2 = torsionGenerators D m 1 2) {u : C(D.Surface, Circle)}
    {u' : C(D'.Surface, Circle)} (hu : IsMapAbove u u') {A : Set (Fin D.d → Circle → D.Surface)}
    {A' : Set (Fin D'.d → Circle → D'.Surface)} (hA : ∀ i, D.curve i ∈ A ↔ D'.curve i ∈ A')
    (htop : ((absoluteRule _ _).twist (classTwist u A)).HasHatTop m 1 2 (J 0 1)) {q r : AngleTorus}
    (hq : q ∈ range (δ 2) ∩ range (δ 1)) (hr : r ∈ range (δ 2) ∩ range (δ 0))
    {S₁' : Set (D'.Generator 0 1)} {S₃' : Set (D'.Generator 0 2)}
    (h₁ : ∀ x p hp, o 2 0 x p hp ∈ S₁' ↔ x ∈ V 0 1) (h₃ : ∀ x p hp, o 2 1 x p hp ∈ S₃' ↔ x ∈ V 0 2)
    (H : IsUpperCorner D m (V 0 1) (V 0 2)) (H' : IsUpperCorner D' m' S₁' S₃') :
    ∀ᶠ P in nearPaths Δ' (i := 0) (j := 1) (by decide) (orderedPath (D := D') J' 2 0) ×ˢ
        nearPaths Δ' (i := 0) (j := 2) (by decide) (orderedPath (D := D') J' 2 1),
      Δ'.IsRegularPath 3 0 1 (by decide) P.1 → Δ'.IsRegularPath 3 0 2 (by decide) P.2 →
      ∀ (ι₁ : V 0 1 → S₁') (ι₃ : V 0 2 → S₃'),
        (∀ x, (ι₁ x).1 = o 2 0 x.1 r hr) → (∀ x, (ι₃ x).1 = o 2 1 x.1 q hq) →
        SignRule.HasUpperSquare ((absoluteRule _ _).twist (classTwist u A))
          ((absoluteRule _ _).twist (classTwist u' A')) m m' H.product.ne.2.1
          H'.product.ne.2.1 ι₁ ι₃
          (fun x => lastSign (crossingFrame (D'.curve 0) (D'.curve 1) (ι₁ x).1.1).1)
          (fun x => lastSign (crossingFrame (D'.curve 0) (D'.curve 2) (ι₃ x).1.1).1) Δ Δ'
          (orderedPath J 2 0) (orderedPath J 2 1) P.1 P.2 := by
  have he : Function.Injective ![(1 : Fin 3), 2, 0] := by decide
  have hV' : ∀ i j, i < j → ∀ x ∈ turnedSets V i j, ∀ y,
      Nonempty ((turnedTriple D).DiscClass x y) → y ∈ turnedSets V i j := fun i j hij x hx y h =>
    (isClassClosed_turnedSets (fun i j hij x y h => ⟨fun hx => hV i j hij x hx y h,
      fun hy => hV i j hij y hy x ((joinedPoints _ _).symm h)⟩) i j hij x y h).1 hx
  have htop' : SignRule.HasHatTop (D := turnedTriple D)
      ((absoluteRule _ _).twist (classTwist u A)) m 0 1 (J 0 1) :=
    have ⟨θ, hθ⟩ := htop
    ⟨θ, hθ.1, hθ.2⟩
  obtain ⟨e, he', hu⟩ := hu
  have key := h.eventually_hasUpperSquare (m := m) hk hN.turn (hasLowDomainBound_turnedSets hN')
    hV' hVm ⟨e, he', fun i => hu (![1, 2, 0] i)⟩ (fun i => hA (![1, 2, 0] i)) htop' hq hr h₁ h₃
    H.turnedTriple H'.turnedTriple
  refine key.mono fun P hP e₁ e₂ ι₁ ι₃ i₁ i₃ => ?_
  obtain ⟨k₁, k₃, φ, φ', hφ, hφ', e⟩ := hP
    ((isRegularPath_face he _ (a := 2) (b := 0) (by decide)).2 e₁)
    ((isRegularPath_face he _ (a := 2) (b := 1) (by decide)).2 e₂) ι₁ ι₃ i₁ i₃
  exact ⟨k₁, k₃, φ, φ', (SignRule.isUpperHom_face_iff he D.two_le (a := 2) (b := 0) (c := 1)
    (hab := by decide)).1 hφ, (SignRule.isUpperHom_face_iff he D'.two_le (a := 2) (b := 0) (c := 1)
      (hab := by decide)).1 hφ', e⟩

end Turned

section Marked

variable {N : MultiPlace D} {c : BoundaryCoordinates D.Surface 1}
  {hc : IsShrunkCoordinate c N.coord (1 / 2)} {δ : Fin 3 → Circle → AngleTorus}
  {hδ : IsTorusSystem δ} {u : C(D.Surface, Circle)} {u' : C((N.model hc hδ).Surface, Circle)}
  {Z : MarkedSurface D.Surface} {X : MarkedSurface (N.model hc hδ).Surface}
  {Δ₂ : MultiAnalyticData (markedMulti D Z)} {P Q : MarkedPath (M := D) Z}
  {P' Q' : MarkedPath (M := N.model hc hδ) X} {Δ' : MultiAnalyticData (N.model hc hδ)} {n : ℕ}
  {S₁' : Set ((N.model hc hδ).Generator 0 1)} {p : AngleTorus}

/-- **The complexes near a path of a long neck** over marked surfaces are those of the surface, with
the signs of the last crossings. -/
theorem IsTurnedNeck.eventually_isCarriedBy (h : IsTurnedNeck N hc hδ V Δ₂ P Q Δ' P' Q')
    (hk : D.k = 1) (hn : HasLowDomainBound (D.pair 0 1 (by decide)) (V 0 1) n)
    (hV : IsClassClosed (D.pair 0 1 (by decide)) (V 0 1))
    (A₁ : AreAbove hc.target (disjoint_source_of_shrunk hc N.disjoint) hδ (V 0 1) S₁')
    (hu : ∀ x ∉ (c.coord 0).source, u' (oldMap c x) = u x)
    (hu' : ∀ y ∉ (torusCoordinates.coord 0).source, u' (newMap c y) = 1)
    (hp : p ∈ range (δ 0) ∩ range (δ 1)) (hall : ∀ r ∈ range (δ 0) ∩ range (δ 1), r = p) :
    ∀ᶠ R in nearPaths (markedMultiData X Δ') (i := 0) (j := 1) (by decide) P',
      ∀ ι : markedPoint D Z 0 1 '' V 0 1 → markedPoint (N.model hc hδ) X 0 1 '' S₁',
        (∀ x, (ι x).1 = markedOver N hc Z hδ X 0 1 x.1 p hp) →
        (SignRule.pathComplex (D := markedMulti D Z) (sideRule u {0} Z) m P
          (markedPoint D Z 0 1 '' V 0 1)).IsCarriedBy
          (SignRule.pathComplex (D := markedMulti (N.model hc hδ) X) (sideRule u' {0} X) m R
            (markedPoint (N.model hc hδ) X 0 1 '' S₁')) ι
          fun x => lastSign (crossingFrame ((markedMulti (N.model hc hδ) X).curve 0)
            ((markedMulti (N.model hc hδ) X).curve 1) (ι x).1.1).1 := by
  obtain ⟨ρ, δ', hρ, J, K, J', rfl, rfl, rfl, rfl, h⟩ := h
  have hr {i : Fin 3} : range (δ' i) = ρ '' range (δ (![1, 2, 0] i)) := by
    rw [hρ, range_comp]
  have key := IsLongNeck.eventually_isCarriedBy_turned (D := markedMulti D Z)
    (D' := markedMulti (N.model hc hδ) X) h (m := m) (m' := m) hk
    (hasLowDomainBound_marked (D := D.pair 0 1 (by decide)) Z hn) (isClassClosed_markedPoint Z hV)
    (isMapAbove_marked hu hu' Z X) (A := (markedMulti D Z).curve '' {0})
    (A' := (markedMulti (N.model hc hδ) X).curve '' {0})
    (fun i => (injective_curve _).mem_set_image.trans (injective_curve _).mem_set_image.symm)
    (p := ρ p) ⟨hr.symm.subset (mem_image_of_mem _ hp.1), hr.symm.subset (mem_image_of_mem _ hp.2)⟩
    (fun r hr' => by
      obtain ⟨r, rfl⟩ := ρ.surjective r
      rw [hr, hr, ← image_inter ρ.injective, ρ.injective.mem_set_image] at hr'
      rw [hall r hr'])
    (S' := markedPoint (N.model hc hδ) X 0 1 '' S₁') (fun x p hp => markedOver_mem_iff Z X _ A₁ x)
  exact key.mono fun R hR ι hι =>
    hR ι fun x => (hι x).trans (turnedOver_apply (i := 2) (j := 0) hρ x.1 hp _).symm

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {Δ : MultiAnalyticData D}
  {S₃' : Set ((N.model hc hδ).Generator 0 2)} {q : AngleTorus}

/-- **Morphisms of hat tops of the upper circles** of a triple commute with the maps `x ↦ x × {p}`
and `x ↦ x × {q}` near a long neck over marked surfaces. -/
theorem IsTurnedNeck.eventually_hasUpperSquare
    (h : IsTurnedNeck N hc hδ V Δ₂ P Q Δ' P' Q') (hn : HasLowTriangleBound D V n)
    (hn' : ∀ i j (hij : i < j), HasLowDomainBound (D.pair i j hij.ne) (V i j) n)
    (hV : V 1 2 = torsionGenerators D m 1 2)
    (H : HasChangedHoms (D := markedMulti D Z) (sideTwist u {0} Z) m (i := 0) (j := 1) (l := 2)
      (by decide) (by decide) (by decide) (markedPoint D Z 0 1 '' V 0 1)
      (markedPoint D Z 0 2 '' V 0 2))
    (H' : IsUpperCorner (markedMulti (N.model hc hδ) X) m (markedPoint (N.model hc hδ) X 0 1 '' S₁')
      (markedPoint (N.model hc hδ) X 0 2 '' S₃'))
    (A₁ : AreAbove hc.target (disjoint_source_of_shrunk hc N.disjoint) hδ (V 0 1) S₁')
    (A₂ : AreAbove hc.target (disjoint_source_of_shrunk hc N.disjoint) hδ (V 0 2) S₃')
    (hu : ∀ x ∉ (c.coord 0).source, u' (oldMap c x) = u x)
    (hu' : ∀ y ∉ (torusCoordinates.coord 0).source, u' (newMap c y) = 1)
    (hp : p ∈ range (δ 0) ∩ range (δ 1)) (hq : q ∈ range (δ 0) ∩ range (δ 2))
    (hP : (markedMultiData Z Δ).IsRegularPath 3 0 1 (by decide) P)
    (hQ : (markedMultiData Z Δ).IsRegularPath 3 0 2 (by decide) Q) :
    ∀ᶠ R in nearPaths (markedMultiData X Δ') (i := 0) (j := 1) (by decide) P' ×ˢ
        nearPaths (markedMultiData X Δ') (i := 0) (j := 2) (by decide) Q',
      (markedMultiData X Δ').IsRegularPath 3 0 1 (by decide) R.1 →
      (markedMultiData X Δ').IsRegularPath 3 0 2 (by decide) R.2 →
      ∀ (ι₁ : markedPoint D Z 0 1 '' V 0 1 → markedPoint (N.model hc hδ) X 0 1 '' S₁')
        (ι₃ : markedPoint D Z 0 2 '' V 0 2 → markedPoint (N.model hc hδ) X 0 2 '' S₃'),
        (∀ x, (ι₁ x).1 = markedOver N hc Z hδ X 0 1 x.1 p hp) →
        (∀ x, (ι₃ x).1 = markedOver N hc Z hδ X 0 2 x.1 q hq) →
        SignRule.HasUpperSquare (D := markedMulti D Z) (D' := markedMulti (N.model hc hδ) X)
          (sideRule u {0} Z) (sideRule u' {0} X) m m (show (1 : Fin 3) ≠ 2 by decide)
          (show (1 : Fin 3) ≠ 2 by decide) ι₁ ι₃
          (fun x => lastSign (crossingFrame ((markedMulti (N.model hc hδ) X).curve 0)
            ((markedMulti (N.model hc hδ) X).curve 1) (ι₁ x).1.1).1)
          (fun x => lastSign (crossingFrame ((markedMulti (N.model hc hδ) X).curve 0)
            ((markedMulti (N.model hc hδ) X).curve 2) (ι₃ x).1.1).1)
          (markedMultiData Z Δ) (markedMultiData X Δ') P Q R.1 R.2 := by
  obtain ⟨ρ, δ', hρ, J, K, J', rfl, rfl, rfl, rfl, h⟩ := h
  have he : Function.Injective ![(1 : Fin 3), 2, 0] := by decide
  have hk : D.k = 1 := H.corner.product.one
  have hVm : markedPoint D Z 1 2 '' V 1 2 = torsionGenerators (markedMulti D Z) m 1 2 := by
    rw [hV]
    exact image_markedPoint_torsionGenerators m (by decide) Z
  have hV' : ∀ i j, i < j → ∀ x ∈ markedPoint D Z i j '' V i j, ∀ y,
      Nonempty ((markedMulti D Z).DiscClass x y) → y ∈ markedPoint D Z i j '' V i j := by
    intro i j hij x hx y h
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | skip
    · exact (H.corner.product.fst.closed x y h).1 hx
    · exact (H.corner.product.top.closed x y h).1 hx
    · exact hVm.symm.subset ((H.corner.product.snd.closed x y h).1 (hVm.subset hx))
  have hmem {i j : Fin 3} {p : AngleTorus} (hp : p ∈ range (δ (![1, 2, 0] i)) ∩
      range (δ (![1, 2, 0] j))) : ρ p ∈ range (δ' i) ∩ range (δ' j) := by
    rw [hρ, hρ, range_comp, range_comp]
    exact ⟨mem_image_of_mem _ hp.1, mem_image_of_mem _ hp.2⟩
  have key := IsLongNeck.eventually_hasUpperSquare_turned (D := markedMulti D Z)
    (D' := markedMulti (N.model hc hδ) X) h (m := m) (m' := m) hk
    (hasLowTriangleBound_marked hk hn Z)
    (fun i j hij => hasLowDomainBound_marked (D := D.pair i j hij.ne) Z (hn' i j hij)) hV' hVm
    (isMapAbove_marked hu hu' Z X) (A := (markedMulti D Z).curve '' {0})
    (A' := (markedMulti (N.model hc hδ) X).curve '' {0})
    (fun i => (injective_curve _).mem_set_image.trans (injective_curve _).mem_set_image.symm)
    (H.hasHatTop Δ₂ ((isRegularPath_face he _ (a := 0) (b := 1) (by decide)).1
      (h.isRegularPath (show (0 : Fin 3) < 1 by decide))))
    (q := ρ q) (r := ρ p) (hmem (i := 2) (j := 1) hq) (hmem (i := 2) (j := 0) hp)
    (S₁' := markedPoint (N.model hc hδ) X 0 1 '' S₁')
    (S₃' := markedPoint (N.model hc hδ) X 0 2 '' S₃')
    (fun x p hp => markedOver_mem_iff Z X _ A₁ x)
    (fun x p hp => markedOver_mem_iff Z X _ A₂ x) H.corner H'
  have hσ := isLawful_twist_absoluteRule (D := markedMulti D Z) (sideTwist u {0} Z) m
  have hreg {j : Fin 3} (hj : j < 2) : Δ₂.IsRegularPath 3 (![1, 2, 0] 2) (![1, 2, 0] j)
      (he.ne hj.ne') (orderedPath J 2 j) := by
    rw [orderedPath, if_neg hj.not_gt]
    exact (isRegularPath_face he _ hj.ne').1 (isRegularPath_reverse (h.isRegularPath hj))
  obtain ⟨P₀, hP₀⟩ := exists_regularPath (markedMultiData Z Δ) (show (1 : Fin 3) ≠ 2 by decide)
  obtain ⟨ψ, hψ⟩ := SignRule.exists_isUpperHom hσ H.corner hP hQ hP₀ (H.hasHatTop _ hP₀)
  refine key.mono fun R hR h₁ h₃ ι₁ ι₃ e₁ e₃ => ?_
  obtain ⟨k₁, k₃, φ, φ', hφ, hφ', e⟩ := hR h₁ h₃ ι₁ ι₃
    (fun x => (e₁ x).trans (turnedOver_apply (i := 2) (j := 0) hρ x.1 hp _).symm)
    (fun x => (e₃ x).trans (turnedOver_apply (i := 2) (j := 1) hρ x.1 hq _).symm)
  obtain rfl := SignRule.IsUpperHom.eq_of_common hσ H.corner (fun _ => H.hasHatTop _)
    (fun B hP hR => H.eq B hP hR) (hreg (j := 0) (by decide)) (hreg (j := 1) (by decide)) hP hQ hφ
    hψ
  exact ⟨k₁, k₃, φ, φ', hψ, hφ', e⟩

end Marked

end RefinedNotions.SignedNaturality
