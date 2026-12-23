/-
The fibre of the bundle of a capped surface marked by point pushes.
-/
import Canon.Lemmas.StableMappingClass.Examples.CappedPushLifts
import Canon.StableMappingClass.SurfaceBundle

/-!
# The fibre of the bundle of a capped surface

The pushes along the marked loops of a capped surface, with the trivial class of the base, are the
fibre of its bundle.

## Main results

* `StableMappingClass.CappedPushes.exists_fibre`: the fibre, its lifts and the power.
-/

open Set Function Topology
open scoped Manifold ContDiff
open FundamentalGroup (fundamentalGroupMulEquivOfPath)
open Surface (surfaceRelator surfaceGroup)

noncomputable section

namespace StableMappingClass.CappedPushes

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {S' : Type} [TopologicalSpace S'] [T2Space S'] [CompactSpace S']
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] [IsManifold (𝓡 2) ∞ S']
  {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡 2) S'} {e : S → S'} {g : ℕ}

omit [CompactSpace S] in
/-- **The fibre of a capping.**  The pushes along the marked loops make the surface group of the
fibre, and lifts of the pushes along the generators have commutators whose product is the twist
to the power `2 - 2g`. -/
theorem exists_fibre (hS : Surface.IsOfType S g 1 0) (hS' : Surface.IsOfType S' g 0 0)
    (hg : 1 ≤ g) (hge : IsGluingOn o o' e 0 1) {x : S'} (hx : x ∉ range e)
    {cap : Surface.Mod o (∅ : Set S) →* Surface.Mod o' ({x} : Set S')}
    (hcap : IsPointedExtensionHom o o' x cap e) {t : Surface.Mod o (∅ : Set S)}
    (ht : IsLeftBoundaryTwist o t) (hsurj : Surjective cap)
    (hker : cap.ker = Subgroup.zpowers t) :
    ∃ (b : Circle × Icc (0 : ℝ) 1 → S) (hb : IsEmbedding b)
      (μ : FundamentalGroup S (b (1, ⊥)) ≃* FreeGroup (Fin g ⊕ Fin g))
      (δ : Path x (e (b (1, ⊥)))) (ι : surfaceGroup g →* bundleGroup o o' x cap)
      (y y' : Fin g → Surface.Mod o (∅ : Set S)),
      (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o b ∧
      range (bottomCircle hb.continuous) = (𝓡∂ 2).boundary S ∧
      μ (bottomClass hb.continuous rfl) = surfaceRelator g ∧
      (∀ s, δ s ∈ closure (range e)ᶜ) ∧
      (∀ v,
        (ι (PresentedGroup.mk _ v) : Surface.Mod o (∅ : Set S) × Surface.Mod o' ({x} : Set S')) =
        (1, Surface.Mod.pointPush o' x BoundarylessManifold.isInteriorPoint
          ((fundamentalGroupMulEquivOfPath δ).symm
            (FundamentalGroup.map ⟨e, hge.1.continuous⟩ (b (1, ⊥)) (μ.symm v))))) ∧
      (∀ i, cap (y i) = bundlePoint o o' x cap (ι (Surface.surfaceGroup.genA i))) ∧
      (∀ i, cap (y' i) = bundlePoint o o' x cap (ι (Surface.surfaceGroup.genB i))) ∧
      Fin.partialProd (fun i => y i * y' i * (y' i * y i)⁻¹) (Fin.last g) =
        t ^ (2 - 2 * (g : ℤ)) ∧
      ι.range = (bundleProj o o' x cap).ker ∧ (2 ≤ g → Injective ι) := by
  obtain ⟨b, hb, μ, δ, ρ, y, y', hbo, hr, hμ, hδ, hρ, hy, hy', hm, hrange, hinj⟩ :=
    exists_pushes hS hS' hg hge hx hcap ht hsurj hker
  have hmem : ∀ w, ((1 : Surface.Mod o (∅ : Set S)), ρ w) ∈ bundleGroup o o' x cap := fun w => by
    show forgetMarked o' {x} (cap 1) = forgetMarked o' {x} (ρ w)
    rw [map_one, map_one]
    exact (MonoidHom.mem_ker.1 (hrange ▸ mem_range_self w)).symm
  let ι : surfaceGroup g →* bundleGroup o o' x cap :=
    ((1 : surfaceGroup g →* Surface.Mod o (∅ : Set S)).prod ρ).codRestrict _ hmem
  refine ⟨b, hb, μ, δ, ι, y, y', hbo, hr, hμ, hδ, fun v => congrArg (Prod.mk 1) (hρ v), hy, hy',
    hm, le_antisymm ?_ fun u hu => ?_, fun hg2 w w' h => hinj hg2 (congrArg (fun u => u.1.2) h)⟩
  · rintro _ ⟨w, rfl⟩
    rfl
  · obtain ⟨⟨φ, ψ⟩, hmu⟩ := u
    obtain rfl : φ = 1 := hu
    have hψ : forgetMarked o' {x} (cap 1) = forgetMarked o' {x} ψ := hmu
    rw [map_one, map_one] at hψ
    obtain ⟨w, hw⟩ : ψ ∈ ρ.range := hrange ▸ MonoidHom.mem_ker.2 hψ.symm
    exact ⟨w, Subtype.ext (congrArg (Prod.mk 1) hw)⟩

end StableMappingClass.CappedPushes
