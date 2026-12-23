/-
The class of the moving point on the models of the section and of the group of two discs.
-/
import Canon.Lemmas.StableMappingClass.Recon.Bridge.ForgetData
import Canon.Lemmas.StableMappingClass.Recon.Bridge.Proofs.SpaceMaps
import Canon.Lemmas.StableMappingClass.Recon.Euler.Collision.Proofs.CapDisc

/-!
# The moving point on the section and on two discs

The section of the bundle of a moving point of a capped surface and the orbits of the metrics for
the surface less a second disc, with the centre of that disc as the moving point, both carry a
mark in the closed discs that the motion fixes.  So the cotangent class vanishes on both.

## Main results

* `StableMappingClass.Recon.cohomologyMap_centreSection_cappedSpaceMap_eq_zero`: on two discs.
-/

open CategoryTheory Opposite Set Filter Topology Function HigherBord AlgebraicTopology
open ModuliIntersectionData
open StableMappingClass.Classifying StableMappingClass.Moduli
open scoped Manifold ContDiff Simplicial

noncomputable section

namespace StableMappingClass.Recon

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S}
  {S₂ : Type} [TopologicalSpace S₂] [T2Space S₂] [CompactSpace S₂]
  [ChartedSpace (EuclideanHalfSpace 2) S₂] [IsManifold (𝓡∂ 2) ∞ S₂]
  {o₂ : Manifold.Orientation (𝓡∂ 2) S₂} (Φ : DiscFilling o₂ o)
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace Plane X]
  [IsManifold (𝓡 2) ∞ X] [ConnectedSpace X] {n n₂ : ℕ} (κ : QuantumRep.Capping S X n)
  (κ₂ : QuantumRep.Capping S₂ X n₂) (hmap : κ₂.map = κ.map ∘ Φ.map)
  {o' : Manifold.Orientation (𝓡 2) X} {g₀ : MetricField X}
  (hg₀ : ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P],
    IsMetricFamilyOn (univ : Set P) fun _ => g₀)
  (hκ : o.Preserves o' κ.map) (hne : (range κ.map)ᶜ.Nonempty)
  (hκ₂ : o₂.Preserves o' κ₂.map) (hne₂ : (range κ₂.map)ᶜ.Nonempty)
  {p : X} (hp : p ∉ range κ.map)
  {cap : Surface.Mod o (∅ : Set S) →* Surface.Mod o' ({p} : Set X)}
  (hcap : IsPointedExtensionHom o o' p cap κ.map)

include hmap hκ₂ hne₂

/-- **The cotangent class vanishes on the orbits for two discs**, along the map to the bundle of
the moving point that sends an orbit to its pair with the centre of the second disc. -/
theorem cohomologyMap_centreSection_cappedSpaceMap_eq_zero {M : ModuliIntersectionData.{1}}
    (hM : M.IsDeligneMumford) {e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n}
    (hr : ∀ (g n : ℕ) (τ : Equiv.Perm (Fin n)) (x : M.space g n),
      e g n (M.relabel τ x) = relabelMap g τ (e g n x))
    (hs : ∀ (g₁ n₁ g₂ n₂ g n : ℕ) (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n)
      (x : M.space g₁ (n₁ + 1)) (y : M.space g₂ (n₂ + 1)),
      e g n (M.glueSep h h' (x, y)) = glueSepMap h h' (e g₁ (n₁ + 1) x, e g₂ (n₂ + 1) y))
    (hn : ∀ (g g' n : ℕ) (h : g' + 1 = g) (x : M.space g' (n + 2)),
      e g n (M.glueNonsep h x) = glueNonsepMap h (e g' (n + 2) x))
    {G : ℕ} (hgen : Surface.genus X = G) (hG : 2 ≤ G) {Y₁ : Type} [TopologicalSpace Y₁]
    (a₁ : Y₁ ≃ₜ M.space G 1)
    (d : metricOrbits o₂ κ₂ hg₀ ⟶ (cappedPoint κ hg₀ hκ hne hp hcap).total)
    (hd : ∀ (l : SimplexCategoryᵒᵖ) (g : (metricClass g₀).toSSet.obj l),
      d.app l (Quotient.mk _ g) =
        (cappedPoint κ hg₀ hκ hne hp hcap).orbit g (.const _ (κ.map Φ.centre))) :
    cohomologyMap ℂ (d ≫ cappedSpaceMap e κ hg₀ hκ hne hp hcap hgen hG a₁) 2
      (simplicialClass 2 (cohomologyRingTransport ℂ (a₁ : C(Y₁, M.space G 1))
        (M.psiClass (0 : Fin 1)))) = 0 := by
  obtain ⟨pt⟩ := nonempty_space_zero_three hM
  have hoff : κ.map Φ.centre ∉ range κ₂.map :=
    map_disc_notMem_range Φ κ κ₂ hmap (by simp)
  have hM₂ := isModulus_fixedMarks κ₂ (o' := o') (fun _ : PUnit => hne₂.some)
    (injective_of_subsingleton ![κ.map Φ.centre]) (fun i => by fin_cases i; exact hoff) hgen
    (show 3 ≤ 2 * G + 1 by omega) (fun _ _ => mem_univ _) (copyClass e a₁)
  have key : d ≫ cappedSpaceMap e κ hg₀ hκ hne hp hcap hgen hG a₁ =
      orbitModuliMap κ₂ hg₀ hκ₂ hne₂ hM₂ := by
    ext l x
    induction x using Quotient.inductionOn with
    | h g =>
      show (cappedSpaceMap e κ hg₀ hκ hne hp hcap hgen hG a₁).app l
        (d.app l (Quotient.mk _ g)) = _
      rw [hd]
      rfl
  rw [key]
  exact cohomologyMap_orbitModuliMap_centre_eq_zero Φ κ κ₂ hmap hg₀ hκ₂ hne₂ hgen
    (by omega) (fun _ _ => mem_univ _) (copyClass e a₁) hr hs hn hM
    (fun x => a₁.apply_symm_apply _) pt hM₂

end StableMappingClass.Recon
