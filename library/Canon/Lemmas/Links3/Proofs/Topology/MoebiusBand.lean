import Canon.Lemmas.Manifold3.Moebius
import Canon.Published3.Topology.MoebiusBand

/-!
# The Möbius band in the solid torus

## Main results

* `Published3.Links.moebiusBand_eq`: the Möbius band `Manifold3.moebiusBand` of the proofs is the
  official `Published3.moebiusBand`.
* `Published3.Links.image_moebiusBandIn`: the band `Manifold3.moebiusBandIn D` in the solid torus
  over a subset `D` of the plane consists of the points of the official band over `D`.
-/

open Set

namespace Published3.Links

/-- **Möbius band.** The two Möbius bands in the open solid torus are equal. -/
theorem moebiusBand_eq : Manifold3.moebiusBand = moebiusBand := rfl

/-- **Möbius band over a disc.** The band in the solid torus over `D` is the part of the official
Möbius band over `D`. -/
theorem image_moebiusBandIn (D : Set ℂ) :
    (fun p : D × Circle => ((p.1 : ℂ), p.2)) '' Manifold3.moebiusBandIn D =
      {p ∈ moebiusBand | p.1 ∈ D} := by
  ext p
  exact ⟨fun ⟨q, hq, h⟩ => h ▸ ⟨hq, q.1.2⟩, fun ⟨hp, hD⟩ => ⟨(⟨p.1, hD⟩, p.2), hp, rfl⟩⟩

end Published3.Links
