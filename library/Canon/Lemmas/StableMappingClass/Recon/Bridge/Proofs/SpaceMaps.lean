/-
The maps of the bundles of a moving point to copies of the spaces of Deligne–Mumford data.
-/
import Canon.AlgebraicGeometry.Moduli.IntersectionData
import Canon.Lemmas.StableMappingClass.Recon.Bundle.Proofs.CurveMaps

/-!
# The maps to copies of the moduli spaces

Through homeomorphisms `e` with the spaces of stable curves and given copies of the spaces of
curves with no mark and with one, the orbits of families of metrics and the bundle of a moving
point of the capped surface map to the copies.

## Main definitions

* `StableMappingClass.Recon.baseSpaceMap`, `StableMappingClass.Recon.cappedSpaceMap`: the maps.
-/

open CategoryTheory Opposite Set Filter Topology Function HigherBord
open StableMappingClass.Classifying StableMappingClass.Moduli ModuliIntersectionData
open scoped Manifold ContDiff Simplicial

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} (e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n)

/-- Forgetting a mark, read through the homeomorphisms. -/
theorem forget_symm_apply
    (hf : ∀ (g n : ℕ) (h : 2 < 2 * g + n) (x : M.space g (n + 1)),
      e g n (M.forget h x) = forgetClass h (e g (n + 1) x))
    {g n : ℕ} (h : 2 < 2 * g + n) (x : StableNodalCurve.Moduli g (n + 1)) :
    M.forget h ((e g (n + 1)).symm x) = (e g n).symm (forgetClass h x) :=
  (e g n).injective (by rw [hf, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply])

/-- The class of a curve in a copy. -/
def copyClass {g n : ℕ} {Z : Type} [TopologicalSpace Z] (a : Z ≃ₜ M.space g n) :
    C((univ : Set (StableNodalCurve.Moduli g n)), Z) :=
  (a.symm : C(M.space g n, Z)).comp
    (((e g n).symm : C(StableNodalCurve.Moduli g n, M.space g n)).comp
      ⟨Subtype.val, continuous_subtype_val⟩)

/-- The classes off the boundary. -/
def offBoundary (g n : ℕ) : Set (StableNodalCurve.Moduli g n) :=
  {x | (e g n).symm x ∉ M.toModularGluingData.boundary g n}

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S}
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace Plane X]
  [IsManifold (𝓡 2) ∞ X] [ConnectedSpace X] {n : ℕ} (κ : QuantumRep.Capping S X n)
  {o' : Manifold.Orientation (𝓡 2) X}

variable {g₀ : MetricField X} (hg₀ : ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P],
    IsMetricFamilyOn (univ : Set P) fun _ => g₀)
  (hκ : o.Preserves o' κ.map) (hne : (range κ.map)ᶜ.Nonempty)
  {p : X} (hp : p ∉ range κ.map)
  {cap : Surface.Mod o (∅ : Set S) →* Surface.Mod o' ({p} : Set X)}
  (hcap : IsPointedExtensionHom o o' p cap κ.map)
  {G : ℕ} (hgen : Surface.genus X = G) (hG : 2 ≤ G)
  {Y₀ Y₁ : Type} [TopologicalSpace Y₀] [TopologicalSpace Y₁]
  (a₀ : Y₀ ≃ₜ M.space G 0) (a₁ : Y₁ ≃ₜ M.space G 1)

include hg₀ hκ hne hgen hG in
/-- **The orbits of families of metrics to the copy of the curves without marks.** -/
def baseSpaceMap : metricOrbits o κ hg₀ ⟶ TopCat.toSSet.obj (TopCat.of Y₀) :=
  orbitModuliMap κ hg₀ hκ hne
    (isModulus_fixedMarks κ (o' := o') (fun _ : PUnit => hne.some) (marks := Fin.elim0)
      (injective_of_subsingleton _) (fun i => i.elim0) hgen (by omega : 3 ≤ 2 * G + 0)
      (fun _ _ => mem_univ _) (copyClass e a₀))

include hgen hG in
/-- **The bundle of the capped surface to the copy of the curves with one mark.** -/
def cappedSpaceMap :
    (cappedPoint κ hg₀ hκ hne hp hcap).total ⟶ TopCat.toSSet.obj (TopCat.of Y₁) :=
  moduliMap κ hg₀ hκ hne (cappedPoint κ hg₀ hκ hne hp hcap) (fun _ _ _ _ => rfl)
    (isModulus_onePoint κ hgen (by omega : 3 ≤ 2 * G + 1) (fun _ _ => mem_univ _)
      (copyClass e a₁))

end StableMappingClass.Recon
