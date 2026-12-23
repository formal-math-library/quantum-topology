/-
Changes of the upper circles near a long neck, with signs.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.CarriedCorners
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.TopHoms
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.AbsoluteAssociativity
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Discs.Proofs.CountsAbove
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Discs.Proofs.TurnedCounts
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Proofs.NeckAngles
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Proofs.NeckComplexes
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Proofs.TurnedNecks

/-!
# Changes of the upper circles near a long neck

The third family of a long neck is that of the lower circles, and the first two are upper ones.
Near the reversed paths of the neck the generators with a crossing of the torus carry the complexes
of the surface to those of the model, and the morphisms of hat tops of the first two families
commute with these maps.

## Main results

* `RefinedNotions.SignedNaturality.eventually_isCarriedBy_lift_reverse`: the maps.
* `RefinedNotions.SignedNaturality.eventually_hasUpperSquare`: the squares.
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

/-- Sign changes of the odd points as a change of the signs of the generators. -/
theorem signedChains_involution_pow {N : ℕ} {D : MultiDiagram N} {i j : Fin N}
    {σ : SignRule D.Surface D.d} {S : Set (D.Generator i j)} {B : Type*} {ι : S → B} {ε : S → ℤˣ}
    (n : ℕ) (s : S →₀ ℤ) : signedChains ι ε ((σ.involution S ^ n) s) =
      signedChains ι (fun x => ε x * (-1) ^ ((n : ZMod 2) * σ.parity _ _ x.1).val) s := by
  induction s using Finsupp.induction_linear with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | single x r =>
    rw [SignRule.involution_pow_single, signedChains_single, signedChains_single]
    congr 1
    push_cast
    ring

include h hd hT hk hW hW' hA hσ hσ'

/-- **The complexes near the reversed paths of a long neck**: those of the surface, with the signs
of the crossing. -/
theorem eventually_isCarriedBy_lift_reverse {i j : Fin 3} (hij : i < j) (hρ : ρ ≤ 2 * T.radius)
    (hN : HasLowDomainBound (D.pair i j hij.ne) (V i j) N)
    (hV : ∀ x ∈ V i j, ∀ y, Nonempty (D.DiscClass x y) → y ∈ V i j)
    {S' : Set ((modelMultiDiagram D c hc hdis T.isTorusSystem).Generator j i)}
    (hS : AreAbove hc hdis T.isTorusSystem (swapSet (V i j)) S') {p : AngleTorus}
    (hp : p ∈ range (T.circle j) ∩ range (T.circle i))
    (hall : ∀ r ∈ range (T.circle j) ∩ range (T.circle i), r = p) :
    ∀ᶠ P in nearPaths Δ' hij.ne' (fun s => J' i j (1 - s)),
      (σ.pathComplex m (fun s => J i j (1 - s)) (swapSet (V i j))).IsCarriedBy (σ'.pathComplex
        (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m P S') (hS.lift hp)
          fun x => SignedNecks.neckSign T p x.1 := by
  subst hσ hσ'
  obtain ⟨τ, hτ⟩ := hT.exists_isCrossingDegree_of_lt hij
  filter_upwards [eventually_discs_neck_reverse h hd hT hk hρ hij hN hV] with P hP
  exact SignRule.isCarriedBy_lift hij.ne' hS hp hall
    (fun _ _ => joinedPoints_overGenerator_iff_swap hT.hasOldDiscs hk hij hτ hp hp)
    fun x hx y hy => by
      have e : ∀ z : D.Generator j i, swapGenerator (swapGenerator z) = z := fun _ => rfl
      have := hP hW hW' hA m hp.symm (swapGenerator y) hy (swapGenerator x) hx
      rwa [e, e] at this

/-- **Changes of the upper circles commute with these maps** near a long neck. -/
theorem eventually_hasUpperSquare [Fact (1 ≤ (3 : ℝ≥0∞))] (hs : HasSplitTriangles S hc hdis K' Θ)
    (hρ : ρ < 2 * T.radius) (hN : HasLowTriangleBound D V N)
    (hN' : ∀ i j (hij : i < j), HasLowDomainBound (D.pair i j hij.ne) (V i j) N)
    (hV : ∀ i j, i < j → ∀ x ∈ V i j, ∀ y, Nonempty (D.DiscClass x y) → y ∈ V i j)
    (hVm : V 0 1 = torsionGenerators D m 0 1) (htop : σ.HasHatTop m 0 1 (J 0 1))
    {q r : AngleTorus} (hq : q ∈ range (T.circle 2) ∩ range (T.circle 1))
    (hr : r ∈ range (T.circle 2) ∩ range (T.circle 0))
    {S₁' : Set ((modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 2 0)}
    {S₃' : Set ((modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 2 1)}
    (h₁ : AreAbove hc hdis T.isTorusSystem (swapSet (V 0 2)) S₁')
    (h₃ : AreAbove hc hdis T.isTorusSystem (swapSet (V 1 2)) S₃')
    (H : IsUpperCorner D m (swapSet (V 0 2)) (swapSet (V 1 2)))
    (H' : IsUpperCorner (modelMultiDiagram D c hc hdis T.isTorusSystem) m S₁' S₃') :
    ∀ᶠ P in nearPaths Δ' (i := 2) (j := 0) (by decide) (fun s => J' 0 2 (1 - s)) ×ˢ
        nearPaths Δ' (i := 2) (j := 1) (by decide) (fun s => J' 1 2 (1 - s)),
      Δ'.IsRegularPath 3 2 0 (by decide) P.1 → Δ'.IsRegularPath 3 2 1 (by decide) P.2 →
      SignRule.HasUpperSquare (D' := modelMultiDiagram D c hc hdis T.isTorusSystem) σ σ' m m
        H.product.ne.2.1 H.product.ne.2.1 (h₁.lift hr) (h₃.lift hq)
          (fun x => SignedNecks.neckSign T r x.1) (fun x => SignedNecks.neckSign T q x.1) Δ Δ'
            (fun s => J 0 2 (1 - s)) (fun s => J 1 2 (1 - s)) P.1 P.2 := by
  have hlaw : σ.IsLawful m := hσ ▸ isLawful_twist_absoluteRule _ m
  have hlaw' : σ'.IsLawful (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m :=
    hσ' ▸ isLawful_twist_absoluteRule (D := modelMultiDiagram D c hc hdis T.isTorusSystem) _ m
  obtain ⟨τ, hτ, hlow⟩ := hT.exists_isCrossingDegree
  obtain ⟨θ, hθ⟩ := htop
  obtain ⟨f, hf⟩ : ∃ f : ℕ, (f : ZMod 2) = ((⌊SignedNecks.crossAngle T 2 0 r / π⌋ : ℤ) : ZMod 2) :=
    ⟨_, ZMod.natCast_zmod_val _⟩
  have hθf := hθ.involution_pow hlaw (S.regular_path 0 1 (by decide)) f
  have hS₂ := areAbove_torsionGenerators (hc := hc) (hdis := hdis) (m := m) hT.hasOldDiscs hk
    (show (0 : Fin 3) < 1 by decide) hτ
  obtain ⟨κ, G, hG, hκ⟩ := exists_unit_eventually_exists_isRegularFamily_turned h hs hd hT hk hρ hN
    hV hq.symm hr.symm
  have key := hκ W W' A A' hW hW' hA (fun P => σ'.IsHatTop (D := modelMultiDiagram D c hc hdis
      T.isTorusSystem) m P (signedChains (hS₂.lift hT.crossing_mem) (fun x => addedSign T 0 1
        (AngleTorus.proj (-(π / 2 : ℝ))) x.1) ((σ.involution _ ^ f) θ))) (by
    filter_upwards [eventually_hasCountsAbove h hd hT hk hρ.le (i := 0) (j := 1) (by decide)
      (hN' 0 1 (by decide)) (hV 0 1 (by decide))] with P hP hPr
    have hcount := hP hW hW' hA m
    rw [← hσ, ← hσ', hVm] at hcount
    exact hcount.isHatTop hT.hasOldDiscs hk (by decide) hτ hT.crossing_mem hθf hlaw'
      H'.product.snd hPr hlow)
  filter_upwards [key,
    (eventually_isCarriedBy_lift_reverse h hd hT hk hW hW' hA hσ hσ' (m := m) (i := 0) (j := 2)
      (by decide) hρ.le (hN' 0 2 (by decide)) (hV 0 2 (by decide)) h₁ hr
        fun s hs => hT.crossing_eq (by decide) hs.symm hr.symm).prod_inl _,
    (eventually_isCarriedBy_lift_reverse h hd hT hk hW hW' hA hσ hσ' (m := m) (i := 1) (j := 2)
      (by decide) hρ.le (hN' 1 2 (by decide)) (hV 1 2 (by decide)) h₃ hq
        fun s hs => hT.crossing_eq (by decide) hs.symm hq.symm).prod_inr _] with P hP k₁ k₃ hP₁ hP₂
  obtain ⟨P₀, L, hP₀, hθ', hL, hcount⟩ := hP hP₁ hP₂
  refine SignRule.hasUpperSquare (D' := modelMultiDiagram D c hc hdis T.isTorusSystem)
    (J := trianglePaths 2 1 (fun s => J 0 2 (1 - s)) (J 0 1) fun s => J 1 2 (1 - s))
    (J' := trianglePaths 2 1 P.1 P₀ P.2) hlaw hlaw' H H'
    (isRegularPath_reverse (S.regular_path 0 2 (by decide))) (S.regular_path 0 1 (by decide))
    (isRegularPath_reverse (S.regular_path 1 2 (by decide))) hG hP₁ hP₀ hP₂ hL
    (ι₂ := hS₂.lift hT.crossing_mem) (h₃.bijective_lift hq fun s hs =>
      hT.crossing_eq (by decide) hs.symm hq.symm) (κ := κ) (ε₂ := fun x => addedSign T 0 1
        (AngleTorus.proj (-(π / 2 : ℝ))) x.1 * (-1) ^ ((f : ZMod 2) * σ.parity _ _ x.1).val)
    (fun x y v => ?_) k₁ k₃ hθ (signedChains_involution_pow f θ ▸ hθ')
  have e : ∀ {a b : Fin 3} (z : D.Generator a b), swapGenerator (swapGenerator z) = z :=
    fun _ => rfl
  have hxyv := hcount y.1 (hVm.symm.subset y.2) (swapGenerator v.1) v.2 (swapGenerator x.1) x.2 m
  rw [e, e] at hxyv
  have hy : addedSign T 0 1 (AngleTorus.proj (-(π / 2 : ℝ))) y.1 =
      SignedNecks.neckSign T (AngleTorus.proj (-(π / 2 : ℝ))) y.1 :=
    (congrArg _ (if_neg (by decide))).trans (mul_one _)
  subst hσ hσ'
  rw [hy, hf]
  exact hxyv

end RefinedNotions.SignedNaturality
