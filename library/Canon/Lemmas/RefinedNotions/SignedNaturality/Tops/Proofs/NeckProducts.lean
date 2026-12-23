/-
Products of integral top generators near a long neck.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.AbsoluteAssociativity
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Discs.Proofs.CountsAbove
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneHandles.Proofs.NeckProducts

/-!
# Products of integral top generators near a long neck

Let the product of the hat tops of two changes of circles be a hat top.  The changes of the
stabilised circles, the first one to a thin translate of a circle of the torus and the second one to
a circle that crosses it once, have this property as well: near a long neck the triangles are those
of the triple, up to signs of the corners.

## Main definitions

* `RefinedNotions.SignedNaturality.SignRule.HasTopProduct σ m i j l`: the product of two hat tops is a
  hat top.

## Main results

* `RefinedNotions.SignedNaturality.hasTopProduct_of_isNeckTriple`: a thin pair before a dual one.
-/

open Set Function Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality hiding HasCountsAbove HasTopProduct
open FurtherProofs.NeckTriangles
open scoped NNReal ENNReal Real

noncomputable section

namespace RefinedNotions.SignedNaturality

namespace SignRule

variable {N : ℕ} {D : MultiDiagram N}

/-- For some regular paths and a regular family the product of two hat tops is a hat top. -/
def HasTopProduct [Fact (1 ≤ (3 : ℝ≥0∞))] (σ : SignRule D.Surface D.d) (m : Fin D.k)
    (i j l : Fin N) : Prop :=
  ∃ (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (Δ : MultiAnalyticData D)
    (J : Fin N → Fin N → D.PathOn) (K : D.FamilyOn), Δ.IsRegularPath 3 i j hij (J i j) ∧
      Δ.IsRegularPath 3 j l hjl (J j l) ∧ Δ.IsRegularPath 3 i l hil (J i l) ∧
        Δ.IsRegularFamily 3 J i j l K ∧ ∃ (s : torsionGenerators D m i j →₀ ℤ)
          (t : torsionGenerators D m j l →₀ ℤ), σ.IsHatTop m (J i j) s ∧ σ.IsHatTop m (J j l) t ∧
            σ.IsHatTop m (J i l) (σ.product m K _ _ (torsionGenerators D m i l) s t)

end SignRule

section Neck

variable {D : MultiDiagram 3} {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn}
  {K : D.FamilyOn} {T : MarkedCircles} {m : Fin D.k} {c : BoundaryCoordinates D.Surface 1}
  {S : TripleSetup Δ J K (torsionGenerators D m) T} {B : ℝ} {C : ℝ≥0}
  {O : Set (SymmetricProductSpace D.Surface D.d)} {ρ t : ℝ} {χ : AngleTorus → ℝ}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)} {β : ℂ → ℝ}
  {Δ' : MultiAnalyticData (modelMultiDiagram D c hc hdis T.isTorusSystem)}
  {J' : Fin 3 → Fin 3 → (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn}
  {K' : (modelMultiDiagram D c hc hdis T.isTorusSystem).FamilyOn}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  (h : IsNeckTriple S B C O ρ t χ c hc hdis β Δ' J' K' Θ) (hd : HasSplitDiscs S hc hdis J' Θ)
  (hT : T.IsThinTriple) (hk : D.k = 1) (hρ : ρ < 2 * T.radius) {N : ℕ}
  (hN : ∀ i j (hij : i < j), HasLowDomainBound (D.pair i j hij.ne) (torsionGenerators D m i j) N)
include h hd hT hk hρ hN

/-- **The signed numbers of discs** between torsion generators near a long neck. -/
theorem eventually_hasCountsAbove_torsion {i j : Fin 3} (hij : i < j) :
    ∀ᶠ P in nearPaths Δ' hij.ne (J' i j), SignRule.HasCountsAbove hc hdis T (absoluteRule _ _)
      (absoluteRule _ _) m (torsionGenerators D m i j) (addedSign T i j) (J i j) P := by
  filter_upwards [SignedNecks.eventually_hasCountsAbove h hd hT hk hρ.le hij (hN i j hij)
    fun x hx y hxy => (isClassClosed_torsionGenerators m hij.ne x y hxy).1 hx] with P hP
  have := hP (W := 1) (W' := 1) (fun _ _ => rfl) (fun _ _ _ => rfl) (A := ∅) (A' := ∅)
    (fun _ => Iff.rfl) m
  rwa [SignRule.twist_classTwist_empty, SignRule.twist_classTwist_empty] at this

/-- **A thin pair before a dual one**: when the triangles of a triple take hat tops to a hat top, so
do those of the model. -/
theorem hasTopProduct_of_isNeckTriple [Fact (1 ≤ (3 : ℝ≥0∞))] {f : Flavour}
    (hs : HasSplitTriangles S hc hdis K' Θ) (hN' : HasLowTriangleBound D (torsionGenerators D m) N)
    (hset : IsDiscSetting ((modelMultiDiagram D c hc hdis T.isTorusSystem).pair 0 1 (by decide)) f
      (torsionGenerators (modelMultiDiagram D c hc hdis T.isTorusSystem) m 0 1))
    {θ : torsionGenerators D m 0 1 →₀ ℤ} {u : torsionGenerators D m 1 2 →₀ ℤ}
    (hθ : (absoluteRule _ _).IsHatTop m (J 0 1) θ) (hu : (absoluteRule _ _).IsHatTop m (J 1 2) u)
    (hv : (absoluteRule _ _).IsHatTop m (J 0 2)
      ((absoluteRule _ _).product m K _ _ (torsionGenerators D m 0 2) θ u)) :
    (absoluteRule _ _).HasTopProduct (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m 0 1
      2 := by
  obtain ⟨q, hq, hq'⟩ := hT.exists_crossing (i := 1) (by decide)
  obtain ⟨r, hr, hr'⟩ := hT.exists_crossing (i := 0) (by decide)
  obtain ⟨τ, hτ, hlow⟩ := hT.exists_isCrossingDegree
  obtain ⟨τ₁, hτ₁⟩ := hT.exists_isCrossingDegree_of_lt (i := 1) (j := 2) (by decide)
  obtain ⟨τ₂, hτ₂⟩ := hT.exists_isCrossingDegree_of_lt (i := 0) (j := 2) (by decide)
  have hε {i j} (hij : i < j) := eventually_hasCountsAbove_torsion h hd hT hk hρ hN hij
  obtain ⟨κ, hκ⟩ := exists_unit_eventually_exists_isRegularFamily h hs hd hT hk hρ hN'
    (fun i j hij x hx y hxy => (isClassClosed_torsionGenerators m hij.ne x y hxy).1 hx) hq hr
  replace hκ := hκ 1 1 ∅ ∅ (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => Iff.rfl) _
    ((hε (i := 0) (j := 1) (by decide)).mono fun _ h _ => h)
  simp only [SignRule.twist_classTwist_empty] at hκ
  obtain ⟨A, hA, E, hE, hAE⟩ := eventually_prod_iff.1 hκ
  obtain ⟨P₁, hP₁, hA₁, h₁⟩ := ((frequently_isRegularPath Δ' (by decide)
    (h.path 1 2 (by decide))).and_eventually (hA.and (hε (by decide)))).exists
  obtain ⟨P₂, hP₂, hE₂, h₂⟩ := ((frequently_isRegularPath Δ' (by decide)
    (h.path 0 2 (by decide))).and_eventually (hE.and (hε (by decide)))).exists
  obtain ⟨P₀, L, hP₀, h₀, hL, hKL⟩ := hAE hA₁ hE₂ hP₁ hP₂
  have hS₀ := areAbove_torsionGenerators (hc := hc) (hdis := hdis) (m := m) hT.hasOldDiscs hk
    (i := 0) (j := 1) (by decide) hτ
  have hS₁ := areAbove_torsionGenerators (hc := hc) (hdis := hdis) (m := m) hT.hasOldDiscs hk
    (i := 1) (j := 2) (by decide) hτ₁
  have hS₂ := areAbove_torsionGenerators (hc := hc) (hdis := hdis) (m := m) hT.hasOldDiscs hk
    (i := 0) (j := 2) (by decide) hτ₂
  have := ((modelMultiDiagram D c hc hdis T.isTorusSystem).pair 0 2 (by decide)).finite_generator
  have hσ := isLawful_twist_absoluteRule (D := modelMultiDiagram D c hc hdis T.isTorusSystem) 1 m
  rw [SignRule.twist_one] at hσ
  refine ⟨by decide, by decide, by decide, Δ', trianglePaths 0 2 P₀ P₁ P₂, L, hP₀, hP₁, hP₂, hL, _,
    _, h₀.isHatTop hT.hasOldDiscs hk (by decide) hτ hT.crossing_mem hθ hσ hset hP₀ hlow,
    h₁.isHatTop_of_eq hT.hasOldDiscs hk (by decide) hτ₁ hq hu hq', ?_⟩
  have e : (absoluteRule _ _).product (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m L _ _
      (torsionGenerators (modelMultiDiagram D c hc hdis T.isTorusSystem) m 0 2) _ _ =
        κ • signedChains (hS₂.lift hr) (fun x => addedSign T 0 2 r x.1) _ :=
    productMap_signedChains (ι₁ := hS₀.lift hT.crossing_mem) (ι₂ := hS₁.lift hq)
      (ε₁ := fun x => addedSign T 0 1 _ x.1) (ε₂ := fun y => addedSign T 1 2 q y.1)
      (c := fun x y v => (absoluteRule _ _).triangles m K x.1 y.1 v.1) (hS₂.bijective_lift hr hr')
      (fun x y v => hKL x.1 x.2 y.1 y.2 v.1 v.2 m) θ u
  exact e ▸ (h₂.isHatTop_of_eq hT.hasOldDiscs hk (by decide) hτ₂ hr hv hr').units_smul κ

end Neck

end RefinedNotions.SignedNaturality
