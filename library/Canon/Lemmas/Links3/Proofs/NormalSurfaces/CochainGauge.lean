/-
Changing a cochain of a patterned complex by values on the cells is a lattice gauge transformation.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.ResewCochain
import Canon.Published3.Gauge.LatticeGaugeTransform

/-!
# Gauge transformations of cochains

A cochain of a patterned complex has values at its darts: that of crossing the region of the dart,
and potentials along its edge and at its corner.  The proofs on normal surfaces change the cochain
by a function on the darts that is constant on every cell.  This is the official gauge
transformation of a lattice field.  The vertices of the lattice are the darts and one more vertex,
at which the function is one; crossing a region is a link from a dart to the dart glued to it, and a
potential is the value of a link from its dart to the extra vertex.

## Main results

* `Published3.Links.NormalSurfaces.cochainGauge_eq`: the three kinds of values.
-/

open NormalSurfaces.Knottedness

namespace Published3.Links.NormalSurfaces

variable {C : PatternedComplex} {H : Type*} [Group H] (c : C.Cochain H) (φ : Fin C.size → H)

/-- The cochain changed by values on the cells is the transformed lattice field. -/
theorem cochainGauge_eq (hn : ∀ d, φ (C.next d) = φ d) (hf : ∀ d, φ (C.flip d) = φ d) :
    let h : Option (Fin C.size) → H := fun v => v.elim 1 φ
    (c.gauge φ hn hf).cross = latticeGaugeTransform some (fun d => some (C.glue d)) h c.cross ∧
      (c.gauge φ hn hf).edge = latticeGaugeTransform some (fun _ => none) h c.edge ∧
      (c.gauge φ hn hf).corner = latticeGaugeTransform some (fun _ => none) h c.corner :=
  ⟨rfl, funext fun _ => (mul_one _).symm, funext fun _ => (mul_one _).symm⟩

end Published3.Links.NormalSurfaces
