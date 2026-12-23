/-
The signed counts of triangles of families near the family of a long neck.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.AbsoluteSigns.MultiDiagrams
import Canon.Lemmas.RefinedNotions.SignedNaturality.ContinuedSigns.Proofs.ChosenCorners
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneHandles.Proofs.NeckMaps

/-!
# Signed triangles of families near a long neck

The family of a long neck is regular at the corners of index zero of the torus, and the non-constant
discs of its paths have positive index.  So for all paths near those of the neck there are regular
families with the same numbers of rigid triangles that avoid the basepoint at these corners, counted
with their absolute signs and any character of classes.

## Main results

* `RefinedNotions.SignedNaturality.eventually_exists_triangles_eq`: the families near that of a long
  neck.
* `RefinedNotions.SignedNaturality.eventually_exists_isRegularFamily`: regular families for regular
  paths.
-/

open Set Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality FurtherProofs.NeckTriangles
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {D : MultiDiagram 3} {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn}
  {K : D.FamilyOn} {V : ∀ i j, Set (D.Generator i j)} {T : MarkedCircles}
  {c : BoundaryCoordinates D.Surface 1} {S : TripleSetup Δ J K V T} {B : ℝ} {C : ℝ≥0}
  {O : Set (SymmetricProductSpace D.Surface D.d)} {ρ t : ℝ} {χ : AngleTorus → ℝ}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)} {β : ℂ → ℝ}
  {Δ' : MultiAnalyticData (modelMultiDiagram D c hc hdis T.isTorusSystem)}
  {J' : Fin 3 → Fin 3 → (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn}
  {K' : (modelMultiDiagram D c hc hdis T.isTorusSystem).FamilyOn}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))}

variable (h : IsNeckTriple S B C O ρ t χ c hc hdis β Δ' J' K' Θ)
  (hs : HasSplitTriangles S hc hdis K' Θ) (hd : HasSplitDiscs S hc hdis J' Θ)
  (hT : T.HasSimpleDiscs) [Fact (1 ≤ (3 : ℝ≥0∞))] (hR : T.HasRegularTriangles 3)
  (hcross : ∀ i, range (T.circle i) ⊆ crossNbhd 1) {b b' : ℕ → ℕ} (hold : T.HasOldTriangles b)
  (hold' : T.HasOldDiscs b') (hk : D.k = 1) (hρ : ρ < 2 * T.radius) {N : ℕ}
  (hN : HasLowTriangleBound D V N) (hpos : ∀ i j p q, -1 ≤ T.discIndex i j p q)
  (hV : ∀ i j, i < j → ∀ x ∈ V i j, ∀ y, Nonempty (D.DiscClass x y) → y ∈ V i j)
  (κ : ClassCharacter (modelMultiDiagram D c hc hdis T.isTorusSystem).Surface
    (modelMultiDiagram D c hc hdis T.isTorusSystem).d)

include h hs hd hT hR hcross hold hold' hk hρ hN hpos hV

/-- **Families near that of a long neck**: for all paths near those of the neck every generic
property holds for a family with the signed numbers of triangles of the neck at the corners of index
zero of the torus, for every character of classes. -/
theorem eventually_exists_triangles_eq :
    ∀ᶠ P in nearPaths Δ' (i := 0) (j := 1) (by decide) (J' 0 1) ×ˢ
        nearPaths Δ' (i := 1) (j := 2) (by decide) (J' 1 2) ×ˢ
        nearPaths Δ' (i := 0) (j := 2) (by decide) (J' 0 2),
      ∀ Q, HoldsForGenericTriangleFamily
            (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 0)
            (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 1)
            (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 2) Δ'.marked
            Δ'.nearDiagonal Δ'.metric P.1 P.2.1 P.2.2 Q →
          ∃ L, Q L ∧ ∀ g ∈ flatCorners V c hc hdis T, ∀ m,
            ((absoluteRule _ _).twist κ).triangles m L g.1 g.2.1 g.2.2 =
              ((absoluteRule _ _).twist κ).triangles m K' g.1 g.2.1 g.2.2 := by
  have : Subsingleton (Fin (modelMultiDiagram D c hc hdis T.isTorusSystem).k) :=
    (congrArg (fun k => Subsingleton (Fin k)) hk).mpr inferInstance
  obtain ⟨τ, hτ, hfam⟩ := h.family
  have hA := fun (i j : Fin 3) (hij : i < j) => IsPositivePath.hasPositiveIndexOn
    (h.isPositivePath hd hT hold' hk hρ.le hij (hpos i j) (hV i j hij))
  exact eventually_nearPaths_of_nhds Δ' (by decide) (by decide) (by decide)
    (exists_nhds_generic_triangles_eq (E := flatCorners V c hc hdis T) Δ' (i := 0) (j := 1) (l := 2)
      (by decide) (by decide) (by decide) (J₀ := ![J' 0 1, J' 1 2, J' 0 2])
      (fun k => by fin_cases k <;> exact h.path _ _ (by decide)) (Fin.cast hk.symm 0) (p := 3)
      (by norm_num) ENNReal.ofNat_ne_top (hA 0 1 (by decide)) (hA 1 2 (by decide))
      (hA 0 2 (by decide)) hfam
      (fun _ hx _ hy _ hv _ _ _ hu _ => h.zero_le_triangleIndex hs hR hcross hold hk hρ hx hy hv hu)
      flatCorners_subset
      (fun _ hg _ _ hψ _ => h.isRegularTriangle_of_mem_flatCorners hs hR hcross hold hk hρ hg hψ)
      (fun _ hg _ hψ _ h0 _ hz _ => hold.multiplicity_le hk Δ hN Δ' hg hψ h0 hz) hτ
      ((areCrossing_curve _).three (by decide) (by decide)) κ)

/-- **Regular families near a long neck**: for regular paths near those of the neck at two vertices
there are a regular path at the first vertex, with any property of those near that of the neck, and
a regular family with the signed numbers of triangles of the neck. -/
theorem eventually_exists_isRegularFamily
    {F : (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn → Prop}
    (hF : ∀ᶠ P in nearPaths Δ' (i := 0) (j := 1) (by decide) (J' 0 1),
      Δ'.IsRegularPath 3 0 1 (by decide) P → F P) :
    ∀ᶠ P in nearPaths Δ' (i := 1) (j := 2) (by decide) (J' 1 2) ×ˢ
        nearPaths Δ' (i := 0) (j := 2) (by decide) (J' 0 2),
      Δ'.IsRegularPath 3 1 2 (by decide) P.1 → Δ'.IsRegularPath 3 0 2 (by decide) P.2 →
      ∃ P₀ L, Δ'.IsRegularPath 3 0 1 (by decide) P₀ ∧ F P₀ ∧
        Δ'.IsRegularFamily 3 (trianglePaths 0 2 P₀ P.1 P.2) 0 1 2 L ∧
        ∀ g ∈ flatCorners V c hc hdis T, ∀ m,
          ((absoluteRule _ _).twist κ).triangles m L g.1 g.2.1 g.2.2 =
            ((absoluteRule _ _).twist κ).triangles m K' g.1 g.2.1 g.2.2 := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  obtain ⟨A, hA, E, hE, hAE⟩ := eventually_prod_iff.1
    (eventually_exists_triangles_eq h hs hd hT hR hcross hold hold' hk hρ hN hpos hV κ)
  obtain ⟨P₀, hP₀, hP₀A, hP₀F⟩ := ((frequently_isRegularPath Δ' h01
    (h.path 0 1 (by decide))).and_eventually (hA.and hF)).exists
  filter_upwards [hE] with P hP hP₁ hP₂
  obtain ⟨L, hL, hcount⟩ := hAE hP₀A hP _ (holdsForGenericTriangleFamily_isRegularFamily (p := 3)
    (J := trianglePaths 0 2 P₀ P.1 P.2) h01 (by decide) (by decide) (by norm_num)
    ENNReal.ofNat_ne_top hP₀.path hP₁.path hP₂.path)
  exact ⟨P₀, L, hP₀, hP₀F hP₀, hL, hcount⟩

end RefinedNotions.SignedNaturality
