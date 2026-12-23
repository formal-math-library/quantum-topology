import Canon.Models.CompactManifoldFinite
import Canon.AlgebraicTopology.HQFT.XManifold
import Canon.Geometry.Manifold.Bordism.Cobordism

open scoped Manifold

namespace EulerCharModels

theorem exists_hasFiniteHomology_hqftCobordism {n : ℕ} (W : HQFT.Cobordism.{0} n) :
    ∃ m, HasFiniteHomology W.W m :=
  exists_hasFiniteHomology_of_compact (𝓡∂ (n + 1))

theorem exists_hasFiniteHomology_bordism {n : ℕ} {Y₀ Y₁ : ClosedOrientedManifold.{0} n}
    (W : ClosedOrientedManifold.Cobordism Y₀ Y₁) : ∃ m, HasFiniteHomology W.W m :=
  exists_hasFiniteHomology_of_compact ((𝓡 n).prod (𝓡∂ 1))

theorem exists_hasFiniteHomology_surface {Y₀ Y₁ : ClosedOrientedManifold.{0} 1}
    (W : ClosedOrientedManifold.Cobordism Y₀ Y₁) : ∃ m, HasFiniteHomology W.W m :=
  exists_hasFiniteHomology_bordism W

theorem exists_hasFiniteHomology_closedOriented {n : ℕ} (Y : ClosedOrientedManifold.{0} n) :
    ∃ m, HasFiniteHomology Y m :=
  exists_hasFiniteHomology_of_closed n Y

end EulerCharModels
