import Canon.Lemmas.NormalSurfaces.Verifier.CocycleCertificate
import Canon.Published3.Triangulation.Cochains

/-!
# Cochains on the tetrahedra of a gluing

Some proofs about triangulations use cochains modulo a number `p` on the vertices and edges of glued
tetrahedra.  They are the official cochains with coefficients in `ZMod p`.

## Main results

* `Published3.Links.GluingCochains.potentialSubmodule_eq`: the cochains on the vertices agree.
* `Published3.Links.GluingCochains.cocycleSubmodule_eq`: the cocycles on the edges agree.
* `Published3.Links.GluingCochains.vertexCoboundary_apply`: the coboundaries agree.
-/

open NormalSurfaces

namespace Published3.Links.GluingCochains

variable {n p : ℕ} (g : TetrahedralGluing (Fin n))

/-- **The functions on the vertices agree.** -/
theorem potentialSubmodule_eq : potentialSubmodule g = vertexCochains (ZMod p) (ZMod p) g := rfl

/-- **The cocycles agree.** -/
theorem cocycleSubmodule_eq : cocycleSubmodule g = edgeCocycles (ZMod p) (ZMod p) g :=
  Submodule.ext fun _ => ⟨fun h => ⟨h.add, h.glued⟩, fun h => ⟨h.1, h.2⟩⟩

/-- **The coboundaries agree.** -/
theorem vertexCoboundary_apply (c : vertexCochains (ZMod p) (ZMod p) g) :
    (vertexCoboundary (ZMod p) (ZMod p) g c : Fin n → Fin 4 → Fin 4 → ZMod p) = coboundary c.1 :=
  rfl

end Published3.Links.GluingCochains
