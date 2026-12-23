/-
The cotangent class at the centre of a disc filled in a bordered surface.
-/
import Canon.Lemmas.StableMappingClass.Holed.Filling
import Canon.Lemmas.StableMappingClass.Recon.Euler.Collision.Proofs.CapSection

/-!
# The centre of a second disc

Let a surface be a bordered surface less an open disc, capped compatibly.  Its motion fixes the
disc, so on the orbits of its families of metrics the cotangent class of the curves marked at
the centre of the disc vanishes.

## Main results

* `StableMappingClass.Recon.cohomologyMap_orbitModuliMap_centre_eq_zero`.
-/

open CategoryTheory Opposite Set Filter Topology Function HigherBord AlgebraicTopology
open ModuliIntersectionData
open StableMappingClass.Classifying StableMappingClass.Moduli
open scoped Manifold ContDiff Simplicial unitInterval

noncomputable section

namespace StableMappingClass.Recon

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}
  {S₂ : Type} [TopologicalSpace S₂] [T2Space S₂] [CompactSpace S₂]
  [ChartedSpace (EuclideanHalfSpace 2) S₂] [IsManifold (𝓡∂ 2) ∞ S₂]
  {o₂ : Manifold.Orientation (𝓡∂ 2) S₂} (Φ : DiscFilling o₂ o)
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace Plane X]
  [IsManifold (𝓡 2) ∞ X] [ConnectedSpace X] {n n₂ : ℕ} (κ : QuantumRep.Capping S X n)
  (κ₂ : QuantumRep.Capping S₂ X n₂) (hmap : κ₂.map = κ.map ∘ Φ.map)

omit [T2Space S₂] [CompactSpace S₂] [T2Space X] [CompactSpace X] [IsManifold (𝓡 2) ∞ X]
  [ConnectedSpace X] in
include hmap in
/-- The open disc is off the smaller surface. -/
theorem map_disc_notMem_range {z : EuclideanSpace ℝ (Fin 2)} (hz : ‖z‖ < 1) :
    κ.map (Φ.disc z) ∉ range κ₂.map := by
  rw [hmap]
  rintro ⟨x, hx⟩
  have h : Φ.disc z ∈ range Φ.map := ⟨x, κ.injective_map hx⟩
  rw [Φ.range_map] at h
  exact h ⟨z, by simpa using hz, rfl⟩

variable {o' : Manifold.Orientation (𝓡 2) X} {k : ℕ} {M : ModuliIntersectionData.{1}}
  {g₀ : MetricField X}
  (hg₀ : ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P],
    IsMetricFamilyOn (univ : Set P) fun _ => g₀)
  (hκ₂ : o₂.Preserves o' κ₂.map) (hne : (range κ₂.map)ᶜ.Nonempty) {Z : Type} [TopologicalSpace Z]
  (hgen : Surface.genus X = k) (hst : 3 ≤ 2 * k + 1)
  {W : Set (StableNodalCurve.Moduli k 1)}
  (hW : ∀ C : StableNodalCurve k 1, C.nodes = 0 → StableNodalCurve.Moduli.mk C ∈ W)
  (j : C(W, Z)) {a : C(Z, M.space k 1)}
  {e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n}
  (hr : ∀ (g n : ℕ) (τ : Equiv.Perm (Fin n)) (x : M.space g n),
    e g n (M.relabel τ x) = relabelMap g τ (e g n x))
  (hs : ∀ (g₁ n₁ g₂ n₂ g n : ℕ) (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n)
    (x : M.space g₁ (n₁ + 1)) (y : M.space g₂ (n₂ + 1)),
    e g n (M.glueSep h h' (x, y)) = glueSepMap h h' (e g₁ (n₁ + 1) x, e g₂ (n₂ + 1) y))
  (hn : ∀ (g g' n : ℕ) (h : g' + 1 = g) (x : M.space g' (n + 2)),
    e g n (M.glueNonsep h x) = glueNonsepMap h (e g' (n + 2) x))
  (hM : M.IsDeligneMumford) (ha : ∀ x, a (j x) = (e k 1).symm x.1) (pt : M.space 0 3)

include Φ hmap hr hs hn hM ha pt in
/-- **At the centre of the second disc the cotangent class vanishes on the orbits.** -/
theorem cohomologyMap_orbitModuliMap_centre_eq_zero
    (hG : IsModulus κ₂ o' (fun _ : PUnit => hne.some) fun _ hg _ => j ⟨StableNodalCurve.Moduli.mk
      (structCurve o' hg hgen ![κ.map Φ.centre] (injective_of_subsingleton _) hst), hW _ rfl⟩) :
    cohomologyMap ℂ (orbitModuliMap κ₂ hg₀ hκ₂ hne
      (G := fun _ hg => j ⟨StableNodalCurve.Moduli.mk
        (structCurve o' hg hgen ![κ.map Φ.centre] (injective_of_subsingleton _) hst), hW _ rfl⟩)
        hG) 2
      (simplicialClass 2 (cohomologyRingTransport ℂ a (M.psiClass (0 : Fin 1)))) = 0 := by
  let v : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • EuclideanSpace.single 0 1
  have hv : ‖v‖ = 1 / 2 := by simp [v, norm_smul]
  let δ : Path (κ.map Φ.centre) (κ.map (Φ.disc v)) :=
    { toFun := fun t => κ.map (Φ.disc ((t : ℝ) • v))
      continuous_toFun := κ.contMDiff_map.continuous.comp (Φ.contMDiff_disc.continuous.comp
        (continuous_subtype_val.smul continuous_const))
      source' := by simp [DiscFilling.centre]
      target' := by simp }
  refine cohomologyMap_orbitModuliMap_capPoint_eq_zero κ₂ hg₀ hκ₂ hne hgen hst hW j
    (map_disc_notMem_range Φ κ κ₂ hmap (by simp)) δ (fun t => subset_closure
      (map_disc_notMem_range Φ κ κ₂ hmap ?_)) (fun h => ?_) hr hs hn hM ha pt hG
  · rw [norm_smul, hv, Real.norm_eq_abs, abs_of_nonneg t.2.1]
    linarith [t.2.2]
  · have := congrArg norm (Φ.injective_disc (κ.injective_map h))
    rw [hv, norm_zero] at this
    norm_num at this

end StableMappingClass.Recon
