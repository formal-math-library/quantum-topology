import Canon.Topology.Knot.ColoredJones.KauffmanBracket.MultiBracketValue
import Canon.Models.UnknotCable

noncomputable section

open LaurentPolynomial
open scoped TensorProduct

namespace EmptyCableModel

/-- On any framed link `L ⊂ ℝ³` the colour `1 = z⁰` on every component has exactly the value `1`:
the cable `L(z⁰, …, z⁰)` is the empty link.
See more: Detcherry, Kalfagianni, Yang, Turaev–Viro invariants, colored Jones polynomials and
volume, §2.1, pdf p. 6.
-/
theorem isMultiBracketValue_one_iff (L : FramedLink (ℝ × ℝ × ℝ)) (c : ℤ[T;T⁻¹]) :
    L.IsMultiBracketValue (⨂ₜ[ℤ[T;T⁻¹]] _, (1 : Polynomial ℤ[T;T⁻¹])) c ↔ c = 1 := by
  have h := FramedLink.isMultiBracketValue_tprod_X_pow_iff (L := L) (fun _ => 0) c
  simp only [pow_zero] at h
  rw [h]
  exact UnknotCableModel.isBracketValue_iff_of_isEmpty (L.cable fun _ => 0)
    ⟨fun x => Fin.elim0 x.2⟩ c

end EmptyCableModel
