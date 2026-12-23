/-
The cotangent class on the section, in the copies of the spaces of curves.
-/
import Canon.Lemmas.StableMappingClass.Recon.Bridge.ForgetData
import Canon.Lemmas.StableMappingClass.Recon.Bridge.Proofs.SpaceMaps
import Canon.Lemmas.StableMappingClass.Recon.Euler.Collision.Proofs.CapSection

/-!
# The section in the copies

On the section of the bundle of a moving point of a capped surface the cotangent class of the
copy of the curves with one mark vanishes, as the point has a path in the closed cap to the
boundary.

## Main results

* `StableMappingClass.Recon.cohomologyMap_baseSection_cappedSpaceMap_eq_zero`.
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
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace Plane X]
  [IsManifold (𝓡 2) ∞ X] [ConnectedSpace X] {n : ℕ} (κ : QuantumRep.Capping S X n)
  {o' : Manifold.Orientation (𝓡 2) X} {g₀ : MetricField X}
  (hg₀ : ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P],
    IsMetricFamilyOn (univ : Set P) fun _ => g₀)
  (hκ : o.Preserves o' κ.map) (hne : (range κ.map)ᶜ.Nonempty)
  {p : X} (hp : p ∉ range κ.map)
  {cap : Surface.Mod o (∅ : Set S) →* Surface.Mod o' ({p} : Set X)}
  (hcap : IsPointedExtensionHom o o' p cap κ.map)

/-- **The cotangent class vanishes on the section**, in a copy of the curves with one mark. -/
theorem cohomologyMap_baseSection_cappedSpaceMap_eq_zero {M : ModuliIntersectionData.{1}}
    (hM : M.IsDeligneMumford) {e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n}
    (hr : ∀ (g n : ℕ) (τ : Equiv.Perm (Fin n)) (x : M.space g n),
      e g n (M.relabel τ x) = relabelMap g τ (e g n x))
    (hs : ∀ (g₁ n₁ g₂ n₂ g n : ℕ) (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n)
      (x : M.space g₁ (n₁ + 1)) (y : M.space g₂ (n₂ + 1)),
      e g n (M.glueSep h h' (x, y)) = glueSepMap h h' (e g₁ (n₁ + 1) x, e g₂ (n₂ + 1) y))
    (hn : ∀ (g g' n : ℕ) (h : g' + 1 = g) (x : M.space g' (n + 2)),
      e g n (M.glueNonsep h x) = glueNonsepMap h (e g' (n + 2) x))
    {G : ℕ} (hgen : Surface.genus X = G) (hG : 2 ≤ G) {Y₁ : Type} [TopologicalSpace Y₁]
    (a₁ : Y₁ ≃ₜ M.space G 1) {x₀ : S} (δ : Path p (κ.map x₀))
    (hδ : ∀ t, δ t ∈ closure (range κ.map)ᶜ) :
    cohomologyMap ℂ ((cappedPoint κ hg₀ hκ hne hp hcap).baseSection ≫
        cappedSpaceMap e κ hg₀ hκ hne hp hcap hgen hG a₁) 2
      (simplicialClass 2 (cohomologyRingTransport ℂ (a₁ : C(Y₁, M.space G 1))
        (M.psiClass (0 : Fin 1)))) = 0 := by
  obtain ⟨pt⟩ := nonempty_space_zero_three hM
  exact cohomologyMap_baseSection_onePoint_eq_zero κ hg₀ hκ hne hgen (by omega)
    (fun _ _ => mem_univ _) (copyClass e a₁) hp δ hδ (fun h => hp ⟨x₀, h⟩) hr hs hn hM
    (fun x => a₁.apply_symm_apply _) pt (cappedPoint κ hg₀ hκ hne hp hcap) fun _ _ _ _ => rfl

end StableMappingClass.Recon
