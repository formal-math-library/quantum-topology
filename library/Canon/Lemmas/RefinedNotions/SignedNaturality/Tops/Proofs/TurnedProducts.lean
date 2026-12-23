/-
Products of integral top generators near a long neck, in the cyclic order.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Discs.Proofs.TurnedCounts
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Proofs.TurnedNecks
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.NeckProducts
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneHandles.Proofs.CancelledHandles
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneHandles.Proofs.NeckComplements

/-!
# Products of integral top generators near a long neck, in the cyclic order

Let the product of the hat tops of two changes of circles be a hat top.  The changes of the
stabilised circles, the first one to a circle of the torus that crosses the old one once and the
second one to a thin translate, have this property as well: near a long neck the triangles are those
of the triple, up to signs of the corners.

## Main results

* `RefinedNotions.SignedNaturality.hasTopProduct_of_isNeckTriple_turned`: a dual pair before a thin
  one.
-/

open Set Function Metric Filter HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Stab FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality hiding HasCountsAbove HasTopProduct
open FurtherProofs.NeckTriangles RefinedNotions.SignedNecks
open scoped NNReal ENNReal Real

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {D : MultiDiagram 3} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)} {i j : Fin 3} {T : MarkedCircles}
  {m : Fin D.k}

/-- Parities of the generators change the signed numbers of discs by one sign. -/
theorem SignRule.HasCountsAbove.mul_paritySign {χ : ClassCharacter D.Surface D.d}
    {σ' : SignRule (modelMultiDiagram D c hc hdis T.isTorusSystem).Surface
      (modelMultiDiagram D c hc hdis T.isTorusSystem).d} {S : Set (D.Generator i j)}
    {ε : AngleTorus → D.Generator i j → ℤˣ} {J : D.PathOn}
    {P : (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn}
    (H : HasCountsAbove hc hdis T ((absoluteRule _ _).twist χ) σ' m S ε J P)
    [Fact (1 ≤ (3 : ℝ≥0∞))] {Δ : MultiAnalyticData D} {hij : i ≠ j}
    (hJ : Δ.IsRegularPath 3 i j hij J) (r : ℝ) :
    HasCountsAbove hc hdis T ((absoluteRule _ _).twist χ) σ' m S
      (fun p x => ε p x * paritySign r (crossingFrame (D.curve i) (D.curve j) x.1).1) J P := by
  refine ⟨fun {p} hp => ?_, H.eq_zero⟩
  obtain ⟨u, hu⟩ := H.exists_unit hp
  refine ⟨u * (-1) ^ ((⌊r / Real.pi⌋ : ℤ) : ZMod 2).val, fun x hx y hy => (hu x hx y hy).trans ?_⟩
  by_cases h0 : ((absoluteRule _ _).twist χ).discs m J x y = 0
  · simp [h0]
  · rw [← paritySign_mul_eq r (parity_discs χ hJ h0)]
    generalize paritySign r (crossingFrame (D.curve i) (D.curve j) x.1).1 = a
    generalize paritySign r (crossingFrame (D.curve i) (D.curve j) y.1).1 = b
    push_cast
    linear_combination -(u * ε p x * ε p y * ((absoluteRule _ _).twist χ).discs m J x y) *
      (Int.units_coe_mul_self a + a * a * Int.units_coe_mul_self b)

/-- **The hat top near a long neck** for two families in the other order, when their circles of the
torus cross once. -/
theorem SignRule.HasCountsAbove.isHatTop_reverse {σ : SignRule D.Surface D.d}
    {σ' : SignRule (modelMultiDiagram D c hc hdis T.isTorusSystem).Surface
      (modelMultiDiagram D c hc hdis T.isTorusSystem).d} {ε : AngleTorus → D.Generator j i → ℤˣ}
    {J : D.PathOn} {P : (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn}
    (H : HasCountsAbove hc hdis T σ σ' m (torsionGenerators D m j i) ε J P) {b : ℕ → ℕ}
    (hold : T.HasOldDiscs b) (hk : D.k = 1) (hij : i < j) {τ : AngleTorus → ℤ}
    (hτ : T.IsCrossingDegree i j τ) {p : AngleTorus}
    (hp : p ∈ range (T.circle i) ∩ range (T.circle j))
    (hall : ∀ r ∈ range (T.circle i) ∩ range (T.circle j), r = p)
    {θ : torsionGenerators D m j i →₀ ℤ} (hθ : σ.IsHatTop m J θ) :
    σ'.IsHatTop m P (signedChains ((areAbove_torsionGenerators_reverse hij.ne
      (areAbove_torsionGenerators hold hk hij hτ)).lift hp.symm) (fun x => ε p x.1) θ) :=
  hθ.signedChains (D' := modelMultiDiagram D c hc hdis T.isTorusSystem) hk hk hij.ne' hij.ne'
    (hasDegreeDifference_overGenerator_symm_iff hold hk hij hτ hp)
    (bijective_overGenerator hp.symm fun r hr => hall r hr.symm)
    ((H.exists_unit hp.symm).imp fun _ hu x y => hu x.1 x.2 y.1 y.2)

variable {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn} {K : D.FamilyOn}
  {S : TripleSetup Δ J K (torsionGenerators D m) T} {B : ℝ} {C : ℝ≥0}
  {O : Set (SymmetricProductSpace D.Surface D.d)} {ρ t : ℝ} {χ : AngleTorus → ℝ} {β : ℂ → ℝ}
  {Δ' : MultiAnalyticData (modelMultiDiagram D c hc hdis T.isTorusSystem)}
  {J' : Fin 3 → Fin 3 → (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn}
  {K' : (modelMultiDiagram D c hc hdis T.isTorusSystem).FamilyOn}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  (h : IsNeckTriple S B C O ρ t χ c hc hdis β Δ' J' K' Θ) (hd : HasSplitDiscs S hc hdis J' Θ)
  (hT : T.IsThinTriple) (hk : D.k = 1) (hρ : ρ < 2 * T.radius) {N : ℕ}
  (hN : ∀ i j (hij : i < j), HasLowDomainBound (D.pair i j hij.ne) (torsionGenerators D m i j) N)
include h hd hT hk hρ hN

/-- **A dual pair before a thin one**: when the triangles of a triple take hat tops to a hat top, so
do those of the model. -/
theorem hasTopProduct_of_isNeckTriple_turned [Fact (1 ≤ (3 : ℝ≥0∞))] {f : Flavour}
    (hs : HasSplitTriangles S hc hdis K' Θ) (hN' : HasLowTriangleBound D (torsionGenerators D m) N)
    (hset : IsDiscSetting ((modelMultiDiagram D c hc hdis T.isTorusSystem).pair 0 1 (by decide)) f
      (torsionGenerators (modelMultiDiagram D c hc hdis T.isTorusSystem) m 0 1))
    {u : torsionGenerators D m 2 0 →₀ ℤ} {θ : torsionGenerators D m 0 1 →₀ ℤ}
    (hu : (absoluteRule _ _).IsHatTop m (fun s => J 0 2 (1 - s)) u)
    (hθ : (absoluteRule _ _).IsHatTop m (J 0 1) θ)
    (hv : ∀ G, Δ.IsRegularFamily 3 (trianglePaths 2 1 (fun s => J 0 2 (1 - s)) (J 0 1)
      fun s => J 1 2 (1 - s)) 2 0 1 G → (absoluteRule _ _).IsHatTop m (fun s => J 1 2 (1 - s))
        ((absoluteRule _ _).product m G _ _ (torsionGenerators D m 2 1) u θ)) :
    (absoluteRule _ _).HasTopProduct (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m 2 0
      1 := by
  obtain ⟨q, hq, hq'⟩ := hT.exists_crossing (i := 1) (by decide)
  obtain ⟨r, hr, hr'⟩ := hT.exists_crossing (i := 0) (by decide)
  obtain ⟨τ, hτ, hlow⟩ := hT.exists_isCrossingDegree
  obtain ⟨τ₁, hτ₁⟩ := hT.exists_isCrossingDegree_of_lt (i := 1) (j := 2) (by decide)
  obtain ⟨τ₂, hτ₂⟩ := hT.exists_isCrossingDegree_of_lt (i := 0) (j := 2) (by decide)
  have hclosed := fun i j (hij : i < j) x hx y hxy =>
    (isClassClosed_torsionGenerators m hij.ne x y hxy).1 hx
  obtain ⟨κ, G, hG, hκ⟩ := exists_unit_eventually_exists_isRegularFamily_turned h hs hd hT hk hρ hN'
    hclosed hq hr
  have hε : ∀ᶠ P in nearPaths Δ' (i := 0) (j := 1) (by decide) (J' 0 1),
      SignRule.HasCountsAbove hc hdis T (absoluteRule _ _) (absoluteRule _ _) m
        (torsionGenerators D m 0 1) (fun p x => SignedNecks.neckSign T p x * paritySign
          (crossAngle T 2 0 r) (crossingFrame (D.curve 0) (D.curve 1) x.1).1) (J 0 1) P := by
    filter_upwards [SignedNecks.eventually_hasCountsAbove h hd hT hk hρ.le (i := 0) (j := 1)
      (by decide) (hN 0 1 (by decide)) (hclosed 0 1 (by decide))] with P hP
    have := (hP (W := 1) (W' := 1) (fun _ _ => rfl) (fun _ _ _ => rfl) (A := ∅) (A' := ∅)
      (fun _ => Iff.rfl) m).mul_paritySign (S.regular_path 0 1 (by decide)) (crossAngle T 2 0 r)
    rw [SignRule.twist_classTwist_empty, SignRule.twist_classTwist_empty, show addedSign T 0 1 =
      SignedNecks.neckSign T from funext₂ fun _ _ => mul_one _] at this
    exact this
  have hε' {i : Fin 3} (hi : i < 2) : ∀ᶠ P in nearPaths Δ' hi.ne' fun s => J' i 2 (1 - s),
      SignRule.HasCountsAbove hc hdis T (absoluteRule _ _) (absoluteRule _ _) m
        (torsionGenerators D m 2 i) (SignedNecks.neckSign T) (fun s => J i 2 (1 - s)) P := by
    filter_upwards [SignedNecks.eventually_hasCountsAbove_reverse h hd hT hk hρ.le hi (hN i 2 hi)
      (hclosed i 2 hi) rfl] with P hP
    have := hP (W := 1) (W' := 1) (fun _ _ => rfl) (fun _ _ _ => rfl) (A := ∅) (A' := ∅)
      (fun _ => Iff.rfl) m
    rwa [SignRule.twist_classTwist_empty, SignRule.twist_classTwist_empty,
      swapSet_torsionGenerators m hi.ne] at this
  replace hκ := hκ 1 1 ∅ ∅ (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => Iff.rfl) _
    (hε.mono fun _ h _ => h)
  simp only [SignRule.twist_classTwist_empty] at hκ
  obtain ⟨A, hA, E, hE, hAE⟩ := eventually_prod_iff.1 hκ
  obtain ⟨P₂, hP₂, hA₂, h₂⟩ := ((frequently_isRegularPath Δ' (by decide)
    (isNearlySymmetricPathFor_reverse _ (h.path 0 2 (by decide)))).and_eventually
      (hA.and (hε' (i := 0) (by decide)))).exists
  obtain ⟨P₁, hP₁, hE₁, h₁⟩ := ((frequently_isRegularPath Δ' (by decide)
    (isNearlySymmetricPathFor_reverse _ (h.path 1 2 (by decide)))).and_eventually
      (hE.and (hε' (i := 1) (by decide)))).exists
  obtain ⟨P₀, L, hP₀, h₀, hL, hKL⟩ := hAE hA₂ hE₁ hP₂ hP₁
  have hσ := isLawful_twist_absoluteRule (D := modelMultiDiagram D c hc hdis T.isTorusSystem) 1 m
  rw [SignRule.twist_one] at hσ
  have htop := h₀.isHatTop hT.hasOldDiscs hk (by decide) hτ hT.crossing_mem hθ hσ hset hP₀ hlow
  have htop₂ := h₂.isHatTop_reverse hT.hasOldDiscs hk (by decide) hτ₂ hr hr' hu
  have htop₁ := h₁.isHatTop_reverse hT.hasOldDiscs hk (by decide) hτ₁ hq hq' (hv G hG)
  refine ⟨by decide, by decide, by decide, Δ', trianglePaths 2 1 P₂ P₀ P₁, L, hP₂, hP₀, hP₁, hL, _,
    _, htop₂, htop, ?_⟩
  have := ((modelMultiDiagram D c hc hdis T.isTorusSystem).pair 2 1 (by decide)).finite_generator
  have hS {i j} (hij : i < j) := areAbove_torsionGenerators_reverse hij.ne
    (areAbove_torsionGenerators (hc := hc) (hdis := hdis) (m := m) hT.hasOldDiscs hk hij
      (hT.exists_isCrossingDegree_of_lt hij).choose_spec)
  have hm {i j : Fin 3} (hij : i ≠ j) (x : torsionGenerators D m i j) :=
    (swapGenerator_mem_torsionGenerators_iff m hij (x := x.1)).2 x.2
  have e : (absoluteRule _ _).product (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m L _ _
      (torsionGenerators (modelMultiDiagram D c hc hdis T.isTorusSystem) m 2 1) _ _ =
        κ • signedChains ((hS (i := 1) (j := 2) (by decide)).lift hq.symm)
          (fun x => SignedNecks.neckSign T q x.1) _ :=
    productMap_signedChains (ι₁ := (hS (i := 0) (j := 2) (by decide)).lift hr.symm)
      (ι₂ := (areAbove_torsionGenerators (hc := hc) (hdis := hdis) (m := m) hT.hasOldDiscs hk
        (i := 0) (j := 1) (by decide) hτ).lift hT.crossing_mem)
      (ε₁ := fun x => SignedNecks.neckSign T r x.1) (ε₂ := fun x =>
        SignedNecks.neckSign T (AngleTorus.proj (-(π / 2 : ℝ))) x.1 * paritySign
          (crossAngle T 2 0 r) (crossingFrame (D.curve 0) (D.curve 1) x.1.1).1)
      (c := fun x y v => (absoluteRule _ _).triangles m G x.1 y.1 v.1)
      ((hS (i := 1) (j := 2) (by decide)).bijective_lift hq.symm fun s hs => hq' s hs.symm)
      (fun x y v => (hKL y.1 y.2 _ (hm (by decide) v) _ (hm (by decide) x) m).trans
        (by push_cast; rfl)) u θ
  exact e ▸ htop₁.units_smul κ

end RefinedNotions.SignedNaturality
