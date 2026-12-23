/-
The chain maps of the finger moves of the standard torus.
-/
import Canon.FloerAnalysis.Naturality.ChainSystem
import Canon.Lemmas.FloerAnalysis.Naturality.StepBasepoint
import Canon.Models.FurtherNotions.GenusOneTriangles.StepMaps
import Canon.Models.FurtherNotions.GenusOneTriangles.Vertices

/-!
# Chain maps of the finger moves in genus one

The complexes of the two diagrams of a finger move of the standard torus have one generator and no
differential, and the chain maps of the move are those that carry the one generator to the other at
each level.

## Main results

* `FurtherNotions.GenusOneTriangles.isUpperChainMap_iff`,
  `FurtherNotions.GenusOneTriangles.isLowerChainMap_iff`: the chain maps.
-/

open scoped Manifold ContDiff ENNReal
open Set HeegaardFloer FloerAnalysis FloerAnalysis.FingerSteps FloerTheory.TriangleEdges
open FloerAnalysis.CliffordFinger TorusSphereMaps FloerTheory.FingerTriangle FloerTheory.CliffordMoves
open FurtherNotions.UnbrokenTriangles StabilisationExample

noncomputable section

namespace FurtherNotions.GenusOneTriangles

section OneGenerator

/-- Between complexes with one generator and without differential the maps that are homotopic to a
count with coefficient one at level difference zero are those that carry the generator along. -/
theorem areEquivariantlyHomotopic_iff {G G' : Type*} {L : Set ℤ} {x : G} {y : G'}
    (hx : ∀ x', x' = x) (hy : ∀ y', y' = y) {c : G → G' → ℤ → ZMod 2}
    (hc : ∀ k, c x y k = if k = 0 then 1 else 0)
    (φ : (G × L →₀ ZMod 2) →ₗ[ZMod 2] (G' × L →₀ ZMod 2)) :
    AreEquivariantlyHomotopic (lowerLevel (ZMod 2) G L) 0 (lowerLevel (ZMod 2) G' L) 0 φ
        (Finsupp.linearCombination (ZMod 2) fun p => ∑ᶠ q : G' × L,
          Finsupp.single q (c p.1 q.1 ((p.2 : ℤ) - q.2))) ↔
      ∀ i, φ (Finsupp.single (x, i) 1) = Finsupp.single (y, i) 1 := by
  have key : ∀ i : L, Finsupp.linearCombination (ZMod 2) (fun p : G × L => ∑ᶠ q : G' × L,
      Finsupp.single q (c p.1 q.1 ((p.2 : ℤ) - q.2))) (Finsupp.single (x, i) 1) =
        Finsupp.single (y, i) 1 := fun i => by
    rw [Finsupp.linearCombination_single, one_smul, finsum_eq_single _ (y, i)]
    · simp [hc]
    · rintro ⟨y', j⟩ hne
      obtain rfl := hy y'
      have : (i : ℤ) - j ≠ 0 := fun h => hne (Prod.ext rfl (Subtype.ext (sub_eq_zero.1 h).symm))
      simp [hc, this]
  have hext : ∀ {α β : (G × L →₀ ZMod 2) →ₗ[ZMod 2] (G' × L →₀ ZMod 2)},
      (∀ i, α (Finsupp.single (x, i) 1) = β (Finsupp.single (x, i) 1)) → α = β := fun h =>
    Finsupp.lhom_ext' fun p => LinearMap.ext_ring (by
      rw [← Prod.mk.eta (p := p), hx p.1]
      exact h _)
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨-, -, H, -, hH⟩ i
    rw [LinearMap.zero_comp, LinearMap.comp_zero, add_zero] at hH
    exact (sub_eq_zero.1 (LinearMap.congr_fun hH (Finsupp.single (x, i) 1))).trans (key i)
  · rw [← hext fun i => (h i).trans (key i).symm]
    have hφ : IsEquivariantChainMap (lowerLevel (ZMod 2) G L) 0 (lowerLevel (ZMod 2) G' L) 0 φ := by
      refine ⟨hext fun i => ?_, by simp⟩
      simp only [LinearMap.comp_apply, h, lowerLevel, Finsupp.linearCombination_single, one_smul]
      split_ifs with hi
      exacts [h _, map_zero _]
    exact ⟨hφ, hφ, 0, by simp, LinearMap.ext fun v => by simp⟩

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {n n' : FloerVertex X f s}

/-- The same for the complexes at two vertices of the system. -/
theorem areHomotopic_iff (hn : n.chainDifferential = 0) (hn' : n'.chainDifferential = 0)
    {x : n.diagram.spinGenerators s} {y : n'.diagram.spinGenerators s} (hx : ∀ x', x' = x)
    (hy : ∀ y', y' = y)
    {c : n.diagram.spinGenerators s → n'.diagram.spinGenerators s → ℤ → ZMod 2}
    (hc : ∀ k, c x y k = if k = 0 then 1 else 0) (φ : n.Chains →ₗ[ZMod 2] n'.Chains) :
    FloerVertex.AreHomotopic n n' φ (Finsupp.linearCombination (ZMod 2)
        fun p : _ × f.levels => ∑ᶠ q : _ × f.levels,
          Finsupp.single q (c p.1 q.1 ((p.2 : ℤ) - q.2)) :) ↔
      ∀ i : f.levels, φ (Finsupp.single (x, i) 1) = Finsupp.single (y, i) 1 := by
  unfold FloerVertex.AreHomotopic
  rw [hn, hn']
  exact areEquivariantlyHomotopic_iff hx hy hc φ

end OneGenerator

variable {b : baseSphere.carrier} (f : Flavour) (s : baseSphere.SpinClass)

/-- The complex structure is nearly symmetric for the data of both moves. -/
theorem isNearlySymmetricPathFor_data :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk upperData.nearDiagonal upperData.metric
        (complexStructurePath upperBase.SymProduct) ∧
      IsNearlySymmetricPathFor SymmetricProductSpace.mk lowerData.nearDiagonal lowerData.metric
        (complexStructurePath lowerBase.SymProduct) :=
  ⟨upperData.exists_isNearlySymmetric.elim fun _ h =>
      ComplexStructurePath.isNearlySymmetricPathFor_smul_I h.1.1.2.2.2.1 _,
    lowerData.exists_isNearlySymmetric.elim fun _ h =>
      ComplexStructurePath.isNearlySymmetricPathFor_smul_I h.1.1.2.2.2.1 _⟩

/-- **The chain maps of the finger of the longitude** are those that carry the one generator to the
other. -/
theorem isUpperChainMap_iff (hb : torusEmbed point = b) (φ) :
    IsUpperChainMap (upperVertex hb f s) (upperImageVertex hb f s) ((upperStep f s
        isNearlySymmetricPathFor_data.1 isNearlySymmetricPathFor_data.1).withBasepoint b) φ ↔
      ∀ i : f.levels, φ (Finsupp.single (upperSource s, i) 1) =
        Finsupp.single (upperTarget s, i) 1 := by
  have : CompactSpace upperBase.Surface := inferInstanceAs (CompactSpace AngleTorus)
  obtain ⟨h0, h0'⟩ := chainDifferential_upper f s hb
  obtain ⟨h1, h1'⟩ := subsingleton_upper f s hb
  exact holdsForGeneric_iff (Jab := fun _ => complexStructurePath upperBase.SymProduct)
    (Jbc := fun J₂ => J₂) (upperData.exists_isNearlySymmetric.imp fun _ h => h.1)
    (upperData.exists_isNearlySymmetric.imp fun _ h => h.2.1)
    (holdsForGenericPath_coefficient_upper f s isNearlySymmetricPathFor_data.1
      isNearlySymmetricPathFor_data.1)
    fun θ A hA => areHomotopic_iff h0 h0' (fun _ => h1.elim _ _) (fun _ => h1'.elim _ _) hA φ

/-- **The chain maps of the finger of the meridian** are those that carry the one generator to the
other. -/
theorem isLowerChainMap_iff (hb : torusEmbed (swap point) = b) (φ) :
    IsLowerChainMap (lowerVertex hb f s) (lowerImageVertex hb f s) ((lowerStep f s
        isNearlySymmetricPathFor_data.2 isNearlySymmetricPathFor_data.2).withBasepoint b) φ ↔
      ∀ i : f.levels, φ (Finsupp.single (lowerSource s, i) 1) =
        Finsupp.single (lowerTarget s, i) 1 := by
  have : CompactSpace lowerBase.Surface := inferInstanceAs (CompactSpace AngleTorus)
  obtain ⟨h0, h0'⟩ := chainDifferential_lower f s hb
  obtain ⟨h1, h1'⟩ := subsingleton_lower f s hb
  exact holdsForGeneric_iff (Jab := fun J₂ => J₂)
    (Jbc := fun _ => complexStructurePath lowerBase.SymProduct)
    (lowerData.exists_isNearlySymmetric.imp fun _ h => h.2.2)
    (lowerData.exists_isNearlySymmetric.imp fun _ h => h.1)
    (holdsForGenericPath_coefficient_lower f s isNearlySymmetricPathFor_data.2
      isNearlySymmetricPathFor_data.2)
    fun θ A hA => areHomotopic_iff h0 h0' (fun _ => h1.elim _ _) (fun _ => h1'.elim _ _) hA φ

end FurtherNotions.GenusOneTriangles

end
