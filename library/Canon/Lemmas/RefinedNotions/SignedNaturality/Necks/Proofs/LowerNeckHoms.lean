/-
Changes of the lower circles near a long neck, with signs.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.CarriedCorners
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.TopHoms
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.AbsoluteAssociativity
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Discs.Proofs.CountsAbove
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Proofs.NeckAngles
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Proofs.NeckComplexes

/-!
# Changes of the lower circles near a long neck

Near a long neck the generators with a crossing of the torus carry the complex of the surface to
that of the model, with the signs of the crossing.  The morphisms of hat tops of the first two
families commute with these maps.

## Main results

* `RefinedNotions.SignedNaturality.eventually_isCarriedBy_lift`: the maps.
* `RefinedNotions.SignedNaturality.eventually_hasLowerSquare`: the squares.
-/

open CategoryTheory Set Metric Filter HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Stab FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality hiding HasCountsAbove
open FurtherProofs.NeckTriangles RefinedNotions.SignedNecks
open scoped Manifold ContDiff ENNReal NNReal Real

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {D : MultiDiagram 3} {T : MarkedCircles} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)} {m : Fin D.k}
  {σ : SignRule D.Surface D.d}
  {σ' : SignRule (modelMultiDiagram D c hc hdis T.isTorusSystem).Surface
    (modelMultiDiagram D c hc hdis T.isTorusSystem).d}
  {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn} {K : D.FamilyOn}
  {V : ∀ i j, Set (D.Generator i j)} {S : TripleSetup Δ J K V T} {B : ℝ} {C : ℝ≥0}
  {O : Set (SymmetricProductSpace D.Surface D.d)} {ρ t : ℝ} {χ : AngleTorus → ℝ} {β : ℂ → ℝ}
  {Δ' : MultiAnalyticData (modelMultiDiagram D c hc hdis T.isTorusSystem)}
  {J' : Fin 3 → Fin 3 → (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn}
  {K' : (modelMultiDiagram D c hc hdis T.isTorusSystem).FamilyOn}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  (h : IsNeckTriple S B C O ρ t χ c hc hdis β Δ' J' K' Θ) (hd : HasSplitDiscs S hc hdis J' Θ)
  (hT : T.IsThinTriple) (hk : D.k = 1) {N : ℕ} {W : C(D.Surface, Circle)}
  {W' : C((modelMultiDiagram D c hc hdis T.isTorusSystem).Surface, Circle)}
  (hW : ∀ x ∈ circleUnion D, W' (oldMap c x) = W x)
  (hW' : ∀ i, ∀ y ∈ range (T.circle i), W' (newMap c y) = 1)
  {A : Set (Fin D.d → Circle → D.Surface)}
  {A' : Set (Fin (modelMultiDiagram D c hc hdis T.isTorusSystem).d → Circle →
    (modelMultiDiagram D c hc hdis T.isTorusSystem).Surface)}
  (hA : ∀ i, D.curve i ∈ A ↔ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i ∈ A')
  (hσ : σ = (absoluteRule _ _).twist (classTwist W A))
  (hσ' : σ' = (absoluteRule _ _).twist (classTwist W' A'))

include h hd hT hk hW hW' hA hσ hσ'

/-- **The complexes near a long neck**: those of the surface, with the signs of the crossing. -/
theorem eventually_isCarriedBy_lift {i j : Fin 3} (hij : i < j) (hρ : ρ ≤ 2 * T.radius)
    (hN : HasLowDomainBound (D.pair i j hij.ne) (V i j) N)
    (hV : ∀ x ∈ V i j, ∀ y, Nonempty (D.DiscClass x y) → y ∈ V i j)
    {S' : Set ((modelMultiDiagram D c hc hdis T.isTorusSystem).Generator i j)}
    (hS : AreAbove hc hdis T.isTorusSystem (V i j) S') {p : AngleTorus}
    (hp : p ∈ range (T.circle i) ∩ range (T.circle j))
    (hall : ∀ r ∈ range (T.circle i) ∩ range (T.circle j), r = p) :
    ∀ᶠ P in nearPaths Δ' hij.ne (J' i j), (σ.pathComplex m (J i j) (V i j)).IsCarriedBy
      (σ'.pathComplex (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m P S') (hS.lift hp)
        fun x => SignedNecks.neckSign T p x.1 := by
  subst hσ hσ'
  obtain ⟨τ, hτ⟩ := hT.exists_isCrossingDegree_of_lt hij
  filter_upwards [eventually_discs_neck h hd hT hk hρ hij hN hV] with P hP
  exact SignRule.isCarriedBy_lift hij.ne hS hp hall
    (fun _ _ => joinedPoints_overGenerator_iff hT.hasOldDiscs hk hij hτ hp hp)
    fun x hx y hy => hP hW hW' hA m hp x hx y hy

/-- **Changes of the lower circles commute with these maps** near a long neck. -/
theorem eventually_hasLowerSquare [Fact (1 ≤ (3 : ℝ≥0∞))] (hs : HasSplitTriangles S hc hdis K' Θ)
    (hρ : ρ < 2 * T.radius) (hN : HasLowTriangleBound D V N)
    (hN' : ∀ i j (hij : i < j), HasLowDomainBound (D.pair i j hij.ne) (V i j) N)
    (hV : ∀ i j, i < j → ∀ x ∈ V i j, ∀ y, Nonempty (D.DiscClass x y) → y ∈ V i j)
    (hVm : V 0 1 = torsionGenerators D m 0 1) (htop : σ.HasHatTop m 0 1 (J 0 1))
    {q r : AngleTorus} (hq : q ∈ range (T.circle 1) ∩ range (T.circle 2))
    (hr : r ∈ range (T.circle 0) ∩ range (T.circle 2))
    {S₂' : Set ((modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 1 2)}
    {S₃' : Set ((modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 0 2)}
    (h₂ : AreAbove hc hdis T.isTorusSystem (V 1 2) S₂')
    (h₃ : AreAbove hc hdis T.isTorusSystem (V 0 2) S₃') (H : IsLowerCorner D m (V 1 2) (V 0 2))
    (H' : IsLowerCorner (modelMultiDiagram D c hc hdis T.isTorusSystem) m S₂' S₃') :
    ∀ᶠ P in nearPaths Δ' (i := 1) (j := 2) (by decide) (J' 1 2) ×ˢ
        nearPaths Δ' (i := 0) (j := 2) (by decide) (J' 0 2),
      Δ'.IsRegularPath 3 1 2 (by decide) P.1 → Δ'.IsRegularPath 3 0 2 (by decide) P.2 →
      SignRule.HasLowerSquare (D' := modelMultiDiagram D c hc hdis T.isTorusSystem) σ σ' m m
        H.product.ne.1 H.product.ne.1 (h₂.lift hq) (h₃.lift hr)
          (fun x => SignedNecks.neckSign T q x.1) (fun x => SignedNecks.neckSign T r x.1) Δ Δ'
            (J 1 2) (J 0 2) P.1 P.2 := by
  have hlaw : σ.IsLawful m := hσ ▸ isLawful_twist_absoluteRule _ m
  have hlaw' : σ'.IsLawful (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m :=
    hσ' ▸ isLawful_twist_absoluteRule (D := modelMultiDiagram D c hc hdis T.isTorusSystem) _ m
  obtain ⟨τ, hτ, hlow⟩ := hT.exists_isCrossingDegree
  obtain ⟨θ, hθ⟩ := htop
  obtain ⟨n, hn⟩ := hθ.exists_hasParity hlaw (S.regular_path 0 1 (by decide))
  have hS₁ := areAbove_torsionGenerators (hc := hc) (hdis := hdis) (m := m) hT.hasOldDiscs hk
    (show (0 : Fin 3) < 1 by decide) hτ
  obtain ⟨κ, hκ⟩ := exists_unit_eventually_exists_isRegularFamily h hs hd hT hk hρ hN hV hq hr
  have key := hκ W W' A A' hW hW' hA (fun P => σ'.IsHatTop (D := modelMultiDiagram D c hc hdis
      T.isTorusSystem) m P (signedChains (hS₁.lift hT.crossing_mem) (fun x => addedSign T 0 1
        (AngleTorus.proj (-(π / 2 : ℝ))) x.1) θ) ∧ σ'.HasParity (D := modelMultiDiagram D c hc hdis
      T.isTorusSystem) m P (signedChains (hS₁.lift hT.crossing_mem) (fun x => addedSign T 0 1
        (AngleTorus.proj (-(π / 2 : ℝ))) x.1) θ) (n + 1)) (by
    filter_upwards [eventually_hasCountsAbove h hd hT hk hρ.le (i := 0) (j := 1) (by decide)
      (hN' 0 1 (by decide)) (hV 0 1 (by decide))] with P hP hPr
    have hcount := hP hW hW' hA m
    rw [← hσ, ← hσ', hVm] at hcount
    refine ⟨hcount.isHatTop hT.hasOldDiscs hk (by decide) hτ hT.crossing_mem hθ hlaw'
      H'.product.fst hPr hlow, hcount.hasParity (by decide) hS₁ hT.crossing_mem (fun s hs hne => ?_)
        (fun x => ?_) hn⟩
    · rw [hτ.discIndex_eq, (hlow s hs hne).1]
      omega
    · subst hσ hσ'
      refine (endParity_overGenerator hc hdis x hT.crossing_mem).trans ?_
      rw [floor_crossAngle hT]
      exact congrArg _ (by decide))
  filter_upwards [key,
    (eventually_isCarriedBy_lift h hd hT hk hW hW' hA hσ hσ' (m := m) (i := 1) (j := 2) (by decide)
      hρ.le (hN' 1 2 (by decide)) (hV 1 2 (by decide)) h₂ hq
        fun s hs => hT.crossing_eq (by decide) hs hq).prod_inl _,
    (eventually_isCarriedBy_lift h hd hT hk hW hW' hA hσ hσ' (m := m) (i := 0) (j := 2) (by decide)
      hρ.le (hN' 0 2 (by decide)) (hV 0 2 (by decide)) h₃ hr
        fun s hs => hT.crossing_eq (by decide) hs hr).prod_inr _] with P hP k₂ k₃ hP₁ hP₂
  obtain ⟨P₀, L, hP₀, ⟨hθ', hn'⟩, hL, hcount⟩ := hP hP₁ hP₂
  refine SignRule.hasLowerSquare (D' := modelMultiDiagram D c hc hdis T.isTorusSystem)
    (J' := trianglePaths 0 2 P₀ P.1 P.2) hlaw hlaw' H H' (S.regular_path 0 1 (by decide))
    (S.regular_path 1 2 (by decide)) (S.regular_path 0 2 (by decide)) S.regular_family hP₀ hP₁ hP₂
    hL (ι₁ := hS₁.lift hT.crossing_mem) (h₃.bijective_lift hr fun s hs => hT.crossing_eq (by decide)
      hs hr) (κ := κ) (e := ((⌊SignedNecks.crossAngle T 1 2 q / π⌋ : ℤ) : ZMod 2)) (fun y => ?_)
    (fun x y v => ?_) k₂ k₃ hθ hn hθ' hn'
  · subst hσ hσ'
    exact endParity_overGenerator hc hdis y.1 hq
  · subst hσ hσ'
    have hv : addedSign T 0 2 r v.1 = SignedNecks.neckSign T r v.1 :=
      (congrArg _ (if_neg (by decide))).trans (mul_one _)
    refine (hcount x.1 (hVm.symm.subset x.2) y.1 y.2 v.1 v.2 m).trans ?_
    rw [addedSign_second hT, hv]
    rfl

end RefinedNotions.SignedNaturality
