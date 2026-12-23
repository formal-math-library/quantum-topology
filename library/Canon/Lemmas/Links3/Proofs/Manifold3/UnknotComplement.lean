/-
The two homeomorphisms of an open solid torus with the complement of the unknot.
-/
import Canon.Other.Proofs.Lemmas.CharacterVariety.UnknotPeriphery
import Canon.Published3.Manifold3.UnknotComplement

/-!
# The complement of the unknot as an open solid torus

The proofs about the characters of the unknot identify the complement of the core of the standard
tube with an open solid torus.  That core is the official unknot `Knot.sphereUnknot`, and the
homeomorphism is the official one.

## Main results

* `Published3.Links.UnknotComplement.unknotComplement_eq`.
-/

open Metric

namespace Published3.Links.UnknotComplement

/-- The core of the standard tube is the unknot. -/
theorem tubeCore_standardTube :
    Canon.tubeCore Canon.standardTube = Knot.sphereUnknot :=
  Canon.tubeCore_standardTube

/-- **The homeomorphism of the proofs is the official one.** -/
theorem unknotComplement_eq : Canon.UnknotPeriphery.unknotComplement =
    unknotComplementHomeomorph.trans
      (Homeomorph.setCongr (congrArg Compl.compl tubeCore_standardTube.symm)) := by
  refine Homeomorph.ext fun p => Subtype.ext (Subtype.ext (PiLp.ext fun i => ?_))
  have h : Complex.normSq p.2 = ‖p.2‖ ^ 2 := (Complex.sq_norm _).symm
  have e (a : ℝ) : a / √(1 + ‖p.2‖ ^ 2) = (√(‖p.2‖ ^ 2 + 1))⁻¹ * a := by
    rw [add_comm, div_eq_inv_mul]
  show (Canon.planeSwap (Canon.standardTubeMap p)).1 i =
    ((√(‖p.2‖ ^ 2 + 1))⁻¹ • !₂[p.2.re, p.2.im, (p.1 : ℂ).re, (p.1 : ℂ).im]) i
  fin_cases i <;> simp [Canon.planeSwap, Canon.standardTubeMap, Canon.SphereThree.mk', h, e]

end Published3.Links.UnknotComplement
