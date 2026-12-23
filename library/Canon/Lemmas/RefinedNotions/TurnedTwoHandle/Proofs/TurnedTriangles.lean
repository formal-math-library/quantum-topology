/-
The triangles that the map of a two-handle turned around counts.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.TurnedMap
import Canon.Lemmas.FurtherProofs.FloerNaturality.SurfaceEdges.Proofs.StepTriangles

/-!
# The triangles of a two-handle turned around

The map of a two-handle turned around is induced by the count of triangles of generic data.  So it
is induced by that of a regular family over the triangle, with a top generator of a regular path in
the corner of the upper families.

## Main definition

* `RefinedNotions.IsTurnedTriangle`: the regular data.

## Main results

* `RefinedNotions.IsTurnedTriangle.isEquivariantChainMap`: their count is a chain map.
* `RefinedNotions.IsTurnedTriangle.coefficient_of_neg`: their multiplicities.
* `RefinedNotions.exists_turnedTriangles`: the map is the count of some of them.
* `RefinedNotions.IsTurnedTriangle.inducesOnHomology`: all of them give the map.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality FurtherProofs.ContactClass
open FurtherTheory.FloerNaturality.Associativity (rightProduct discs)
open FloerTheory.TriangleEdges
open FloerAnalysis.AnalyticBridge (pointed IsRegular)
open FloerAnalysis.FlavourLevels (restrictCoeff IsClassClosed)
open scoped Manifold ContDiff ENNReal Polynomial

noncomputable section

namespace RefinedNotions

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {W : BasedCobordism X X₀}
  {T : Knot.Tube K} {c : X.carrier × unitInterval → W.bordism.carrier} {h : W.IsTwoHandle T c}
  {D₀ : AnalyticDiagram (-X₀.orientation)} {J₀ : D₀.StructurePath}
  {D : AnalyticDiagram (-X.orientation)} {J : D.StructurePath}
  (σ : TurnedTwoHandleTriple h D₀ J₀ D J) {hd : 0 < D₀.genus + 1 - 1} {hd' : 0 < D.genus + 1 - 1}
  [Fact (1 ≤ (3 : ℝ≥0∞))]

variable (hd) in
/-- Regular data over the triangle of a two-handle turned around: a path between the upper families
with a top generator and a family of structures. -/
structure IsTurnedTriangle (J₂ : (triple σ.toTripleData hd).PathOn)
    (θ : ↥(torus (range ∘ D₀.upper) ∩ torus (range ∘ σ.third)) × ↥(Iic (0 : ℤ)) →₀ ZMod 2)
    (L : (triple σ.toTripleData hd).FamilyOn) : Prop where
  path : (tripleData σ.toTripleData hd).IsRegularPath 3 1 2 (by decide) J₂
  top : IsTopGenerator (range ∘ D₀.upper) (range ∘ σ.third) D₀.basepoint J₂ θ
  family : (tripleData σ.toTripleData hd).IsRegularFamily 3
    (trianglePaths (0 : Fin 3) 2 J₀ J₂ σ.output) 0 1 2 L

/-- **The counts of triangles** of regular data are homotopic chain maps for the levels of the hat
and the plus flavour. -/
theorem IsTurnedTriangle.areEquivariantlyHomotopic (hJ₀ : IsRegular D₀ hd J₀)
    (hJ : IsRegular D hd' J) {G₀ : Set D₀.Generator} (hG₀ : IsClassClosed (pointed D₀ hd) G₀)
    {J₂ θ L J₂' θ' L'} (hL : IsTurnedTriangle σ hd J₂ θ L) (hL' : IsTurnedTriangle σ hd J₂' θ' L')
    {f : Flavour} (hf : (-1 : ℤ) ∉ f.levels) :
    AreEquivariantlyHomotopic (lowerLevel (ZMod 2) G₀ f.levels)
      (levelDifferential (fun x y : G₀ => levelCount SymmetricProductSpace.mk (range ∘ D₀.lower)
        (range ∘ D₀.upper) D₀.basepoint J₀ x.1.1 y.1.1) f.levels)
      (lowerLevel (ZMod 2) ↥(univ : Set D.Generator) f.levels)
      (levelDifferential (fun x y : ↥(univ : Set D.Generator) => levelCount
        SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint J x.1.1 y.1.1)
        f.levels)
      (levelMap (fun x y k => σ.coefficient L θ G₀ univ x y k) f.levels)
      (levelMap (fun x y k => σ.coefficient L' θ' G₀ univ x y k) f.levels) := by
  obtain ⟨hP, hR⟩ := isRegularPath_turned σ hd hd' hJ₀ hJ
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have H := isProductSetting_of_isAdmissible rfl (isAdmissible_triple σ hd) 0 h01 h12 (by decide)
    hG₀ hf
  obtain ⟨e, he, hσ⟩ := exists_turnedOutput σ hd
  have hφ : ∀ {J₂ θ L}, IsTurnedTriangle σ hd J₂ θ L → IsUpperMap (tripleData σ.toTripleData hd) 0
      f h12 J₀ σ.output (levelMap (restrictCoeff (rightProduct (D := triple σ.toTripleData hd)
        (i := 0) (j := 1) (l := 2) 0 L θ) G₀ univ) f.levels) := fun {J₂ θ L} hL => by
    have := isUpperMap_rightProduct (m := 0) (f := f) (S₁ := G₀)
      (S₃ := (univ : Set ((triple σ.toTripleData hd).Generator 0 2))) h01 h12 hL.family
      (by rw [trianglePaths_snd _ _ _ h01]; exact hL.top)
      (by rw [trianglePaths_snd _ _ _ h01]; exact hL.path)
    rwa [trianglePaths_fst _ _ _ h12, trianglePaths_top] at this
  have hrel := isEquivariantChainMap_relabel (L := f.levels) e
    (a := restrictCoeff (discs (D := triple σ.toTripleData hd) (i := 0) (j := 2) 0 σ.output) univ
      univ) (b := fun x y : ↥(univ : Set D.Generator) => levelCount SymmetricProductSpace.mk
        (range ∘ D.lower) (range ∘ D.upper) D.basepoint J x.1.1 y.1.1) he
  have key := fun L θ => levelMap_eq_relabel_comp e (L := f.levels)
    (c := restrictCoeff (rightProduct (D := triple σ.toTripleData hd) (i := 0) (j := 1) (l := 2) 0
      L θ) G₀ univ) (hσ L θ G₀)
  exact (congrArg₂ (AreEquivariantlyHomotopic _ _ _ _ · ·) (key L θ) (key L' θ')).mpr
    (((hφ hL).areHomotopicAt H hP hR (hφ hL')).comp_left hrel)

/-- The count of the triangles of regular data is a chain map for the levels of the hat and the
plus flavour. -/
theorem IsTurnedTriangle.isEquivariantChainMap (hJ₀ : IsRegular D₀ hd J₀) (hJ : IsRegular D hd' J)
    {G₀ : Set D₀.Generator} (hG₀ : IsClassClosed (pointed D₀ hd) G₀) {J₂ θ L}
    (hL : IsTurnedTriangle σ hd J₂ θ L) {f : Flavour} (hf : (-1 : ℤ) ∉ f.levels) :
    IsEquivariantChainMap (lowerLevel (ZMod 2) G₀ f.levels)
      (levelDifferential (fun x y : G₀ => levelCount SymmetricProductSpace.mk (range ∘ D₀.lower)
        (range ∘ D₀.upper) D₀.basepoint J₀ x.1.1 y.1.1) f.levels)
      (lowerLevel (ZMod 2) ↥(univ : Set D.Generator) f.levels)
      (levelDifferential (fun x y : ↥(univ : Set D.Generator) => levelCount
        SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint J x.1.1 y.1.1)
        f.levels)
      (levelMap (fun x y k => σ.coefficient L θ G₀ univ x y k) f.levels) :=
  (hL.areEquivariantlyHomotopic σ hJ₀ hJ hG₀ hL hf).1

/-- The triangles of regular data have no negative multiplicities. -/
theorem IsTurnedTriangle.coefficient_of_neg {G₀ : Set D₀.Generator}
    (hG₀ : IsClassClosed (pointed D₀ hd) G₀) {J₂ θ L} (hL : IsTurnedTriangle σ hd J₂ θ L) (x y n)
    (hn : n < 0) : σ.coefficient L θ G₀ univ x y n = 0 := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  obtain ⟨e, -, hσ⟩ := exists_turnedOutput σ hd
  exact (hσ L θ G₀ x y n).trans ((hasFlavour_rightProduct (S₁ := G₀) hL.family
    (by rw [trianglePaths_snd _ _ _ h01]; exact hL.top)
    (isProductSetting_of_isAdmissible rfl (isAdmissible_triple σ hd) 0 h01 (by decide) (by decide)
      hG₀ (f := .plus) fun h => absurd (show (0 : ℤ) ≤ -1 from h) (by norm_num))).neg x
    (e.symm y) n hn)

/-- **The map of a two-handle turned around** counts regular triangles. -/
theorem exists_turnedTriangles (hJ₀ : IsRegular D₀ hd J₀) (hJ : IsRegular D hd' J)
    {G₀ : Set D₀.Generator} {μ} (hμ : σ.IsMap G₀ univ μ) :
    ∃ J₂ θ L, IsTurnedTriangle σ hd J₂ θ L ∧
      InducesOnHomology (levelMap (fun x y k => σ.coefficient L θ G₀ univ x y k)
        Flavour.hat.levels) μ := by
  have := INV.compactSpace_surface D₀.isDiagram
  obtain ⟨hP, hR⟩ := isRegularPath_turned σ hd hd' hJ₀ hJ
  have hreg := (tripleData σ.toTripleData hd).holdsForGenericPath_isRegularPath (p := 3)
    (by norm_num) ENNReal.ofNat_ne_top (i := 1) (j := 2) (by decide)
  obtain ⟨J₂, ⟨⟨θ, hθ⟩, hm⟩, hJ₂⟩ := (hμ.and_of_compactSpace hreg).exists_path
  have hfam := holdsForGenericTriangleFamily_isRegularFamily (p := 3)
    (Δ := tripleData σ.toTripleData hd) (i := 0) (j := 1) (l := 2)
    (J := trianglePaths (0 : Fin 3) 2 J₀ J₂ σ.output)
    (by decide) (by decide) (by decide) (by norm_num) ENNReal.ofNat_ne_top hP.path hJ₂.path
    hR.path
  obtain ⟨L, hL, hL'⟩ := exists_family_and
    (σ.exists_isNearlySymmetric.imp fun _ h => h.1)
    (σ.exists_isNearlySymmetric.imp fun _ h => h.2.1) hfam (hm θ hθ)
  exact ⟨J₂, θ, L, ⟨hJ₂, hθ, hL⟩, hL'⟩

/-- **Regular data give the map** of the two-handle turned around. -/
theorem IsTurnedTriangle.inducesOnHomology (hJ₀ : IsRegular D₀ hd J₀) (hJ : IsRegular D hd' J)
    {G₀ : Set D₀.Generator} (hG₀ : IsClassClosed (pointed D₀ hd) G₀) {J₂ θ L}
    (hL : IsTurnedTriangle σ hd J₂ θ L) {μ} (hμ : σ.IsMap G₀ univ μ) :
    InducesOnHomology (levelMap (fun x y k => σ.coefficient L θ G₀ univ x y k)
      Flavour.hat.levels) μ := by
  obtain ⟨J₂', θ', L', hL', h'⟩ := exists_turnedTriangles σ hJ₀ hJ hμ
  have h := hL.areEquivariantlyHomotopic σ hJ₀ hJ hG₀ hL' (f := .hat) fun h =>
    absurd (show (-1 : ℤ) = 0 from h) (by norm_num)
  obtain ⟨m, hm⟩ := exists_inducesOnHomology h.1.2 h.1.1
  exact InducesOnHomology.eq_of_areEquivariantlyHomotopic hm h' h ▸ hm

end RefinedNotions

end
