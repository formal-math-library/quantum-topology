/-
Diagrams whose holomorphic discs are constant.
-/
import Canon.FloerAnalysis.Naturality.Vertex
import Canon.Lemmas.FloerTheory.GenusOneExample.Transverse
import Canon.Lemmas.FloerAnalysis.CLS.MaslovSplice
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.HeegaardFloer.NearlySymmetricContractible
import Canon.Models.FurtherTheory.FloerCount.Discs

/-!
# Diagrams whose discs are constant

On a diagram whose holomorphic discs for the complex structure of the symmetric product are all
constant this structure, as a path, is generic as soon as the surface has no sphere of the positive
class, and the differential of the Floer complex vanishes.

## Main results

* `FurtherNotions.GenusOneTriangles.mem_genericPaths_of_const`: the complex structure is a generic path.
* `FurtherNotions.GenusOneTriangles.levelCount_eq_zero_of_const`: no disc is counted.
-/

open scoped Manifold ContDiff ENNReal
open Set Metric HeegaardFloer FloerAnalysis

noncomputable section

namespace FurtherNotions.GenusOneTriangles

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram o}

/-- Every disc between the two tori that is holomorphic for the complex structure is constant. -/
def HasConstantDiscs (D : AnalyticDiagram o) : Prop :=
  ∀ (x y : D.Generator) (u : C(closedBall (0 : ℂ) 1, D.SymProduct)),
    IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x.1 : D.SymProduct) y.1 u →
    IsHolomorphicDisk 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) (complexStructurePath D.SymProduct) u →
      ∀ z z', u z = u z'

/-- With constant discs all moduli spaces of the complex structure are cut out transversally. -/
theorem isTransverse_of_const (hd : 0 < D.genus + 1 - 1) (hc : HasConstantDiscs D) :
    GenericPaths.IsTransverse SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
      (complexStructurePath D.SymProduct) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  let A := AnalyticBridge.data D hd
  exact FloerTheory.GenusOneExample.isTransverse_of_smoothDiscs (p := 4)
    (FurtherTheory.FloerCount.hasSmoothDiscs A) (by norm_num) (by norm_num)
    ⟨_, A.isPath_complexStructurePath⟩ fun x y u hu ⟨z, z', h⟩ => absurd (hc x y u hu.1 hu.2 z z') h

/-- **The complex structure is a generic path** where all discs are constant and there is no sphere
of the positive class. -/
theorem mem_genericPaths_of_const (hd : 0 < D.genus + 1 - 1) (hc : HasConstantDiscs D)
    (hs : ∀ U, GenericPaths.IsSphereFree SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) D.basepoint U) :
    complexStructurePath D.SymProduct ∈ GenericPaths D := by
  obtain ⟨J₀, h, hJ₀⟩ := D.exists_isNearlySymmetric
  have h0 := ComplexStructurePath.isNearlySymmetricPathFor_smul_I h.2.2.2.1 D.metric
  refine ⟨h0, ⟨{F | IsNearlySymmetric (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal
    D.metric F}, ⟨⟨univ, isOpen_univ, (inter_univ _).symm⟩, ⟨h, h0⟩, ?_, hs _⟩, fun _ _ => ⟨h, h0⟩⟩,
    isTransverse_of_const hd hc⟩
  have := NearlySymmetricContractible.contractibleSpace h.2.2.2.1 h.2.2.2.2.2.2 ⟨J₀, hJ₀⟩
  exact (Homeomorph.setCongr (Set.ext fun F => ⟨fun h => h.2, fun h' => ⟨h, h'⟩⟩ :
    {F : EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct |
      IsNearlySymmetric (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric F} =
      NearlySymmetricContractible.structures D.nearDiagonal D.metric)).contractibleSpace

/-- **No disc is counted** where all discs are constant, as the constant class has index zero. -/
theorem levelCount_eq_zero_of_const (hc : HasConstantDiscs D) (x y : D.Generator) (n : ℤ) :
    levelCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint
      (complexStructurePath D.SymProduct) (x.1 : D.SymProduct) y.1 n = 0 := by
  obtain ⟨ha, hb, hab⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram
    (a := D.lower) (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  unfold levelCount diskCount
  split_ifs
  · rfl
  refine finsum_eq_zero_of_forall_eq_zero fun φ => ?_
  split_ifs with h
  · refine (congrArg (fun s : Set (Set _) => (s.ncard : ZMod 2))
      (eq_empty_of_forall_notMem ?_)).trans (by simp)
    rintro _ ⟨u, ⟨-, hW, rfl, hol⟩, -⟩
    have hu := hc x y u hW hol
    have hxy : y = x := Subtype.ext ((hW.2.1 StripPath.topPoint rfl).symm.trans
      ((hu _ _).trans (hW.1 StripPath.bottomPoint rfl)))
    subst hxy
    have e : (WhitneyPath.classEquiv y.2 y.2).symm (Path.Homotopic.Quotient.refl _) =
        Quot.mk _ ⟨u, hW⟩ := (Equiv.symm_apply_eq _).2 (congrArg Path.Homotopic.Quotient.mk
      (Path.ext (funext fun t => Subtype.ext (ContinuousMap.ext fun s =>
        ((hu _ _).trans (hW.1 StripPath.bottomPoint rfl)).symm))))
    exact one_ne_zero ((DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab _).unique h.1
      (e ▸ MaslovSplice.maslovIndex_refl ha hb hab y.2))
  · rfl

end FurtherNotions.GenusOneTriangles

end
