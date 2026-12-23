import Canon.Lemmas.SimplyConnectedFour.Proofs.Stabilisation.System
import Canon.Lemmas.SimplyConnectedFour.Proofs.Surgery.Exchange

/-!
# Surgery systems are exchanges of topological tubes

A simultaneous smooth surgery on circle tubes in a bordism is an exchange of topological tubes,
with the same cores.

## Main results

* `TopManifold.SphereSurgery.circles_eq_circleCores`, `spheres_eq_sphereCores`: the cores.
* `TopManifold.SphereSurgery.isExchange_of_isSurgerySystem`: the exchange.
-/

open Set Function Filter Topology
open HandleCalculus.Wall (CircleModel SphereModel)
open scoped Manifold ContDiff

noncomputable section

namespace TopManifold.SphereSurgery

/-- The cores of circle tubes, in both descriptions. -/
theorem circles_eq_circleCores {n : ℕ} {α : Type*} (T : Fin n → CircleModel → α) :
    circles T = SimplyConnectedFour.circleCores T := by
  refine iUnion_congr fun i => ?_
  ext x
  exact ⟨fun ⟨⟨a, θ⟩, ha, he⟩ => ⟨θ, by rw [← he, show a = 0 from ha]⟩,
    fun ⟨θ, he⟩ => ⟨(0, θ), rfl, he⟩⟩

/-- The cores of sphere tubes, in both descriptions. -/
theorem spheres_eq_sphereCores {n : ℕ} {α : Type*} (F : Fin n → SphereModel → α) :
    spheres F = SimplyConnectedFour.sphereCores F := by
  refine iUnion_congr fun i => ?_
  ext x
  exact ⟨fun ⟨⟨s, v⟩, hv, he⟩ => ⟨s, by rw [← he, show v = 0 from hv]⟩,
    fun ⟨s, he⟩ => ⟨(s, 0), rfl, he⟩⟩

/-- A simultaneous surgery is an exchange of topological tubes. -/
theorem isExchange_of_isSurgerySystem {A B : BordismB.ClosedOrientedManifold 3}
    {X W : BordismB A B} {n : ℕ} {T : Fin n → CircleModel → X.carrier}
    {F : Fin n → SphereModel → W.carrier} {K : X.carrier → W.carrier}
    (h : SimplyConnectedFour.IsSurgerySystem X W T F K) : IsExchange T F K where
  circleTube i := (h.circleTube i).isOpenEmbedding
  sphereTube i := (h.sphereTube i).isOpenEmbedding
  disjoint_circles _ _ hij :=
    (h.disjoint_circles hij).mono (image_subset_range _ _) (image_subset_range _ _)
  disjoint_spheres _ _ hij :=
    (h.disjoint_spheres hij).mono (image_subset_range _ _) (image_subset_range _ _)
  map_nhds x hx := by
    obtain ⟨Φ, hΦx, hΦ⟩ := h.isLocalDiffeomorphAt x (circles_eq_circleCores T ▸ hx)
    rw [map_congr (eventually_of_mem (Φ.open_source.mem_nhds hΦx) fun y hy => hΦ hy), hΦ hΦx]
    exact Φ.toOpenPartialHomeomorph.map_nhds_eq hΦx
  injOn := by rw [circles_eq_circleCores]; exact h.injOn
  image_eq := by rw [circles_eq_circleCores, spheres_eq_sphereCores]; exact h.image_eq
  map_tube := h.map_tube

end TopManifold.SphereSurgery
