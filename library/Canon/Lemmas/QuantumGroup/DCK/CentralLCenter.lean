/-
The members of the central l-centre.
-/
import Canon.QuantumGroup.DeConciniKacDividedPower

/-!
# The `l`-centre as a subalgebra of the centre

Where the `l`-centre is proved central, the subalgebra of the centre that it gives has the same
elements.

## Main results

* `Uq.mem_centralLCenter`: that statement.
-/

noncomputable section

namespace QuantumGroup

namespace Uq

/-- The members of the central `Z₀` are the members of `Z₀`. -/
theorem mem_centralLCenter {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] {C : CartanDatum I}
    {ζ : kˣ} {w : List I} {l : ℕ}
    {hC : C.IsFiniteType} {hl : 1 < l} {hodd : Odd l} {hζ : IsPrimitiveRoot (ζ : k) l}
    {hd : (∀ i, l.Coprime (C.d i)) ∨ ∀ i j, C.d i < l ∧ (1 - C.cartan i j) * (C.d i : ℤ) ≤ l}
    {a : Subalgebra.center k (deConciniKacSpecialization k C ζ)} :
    a ∈ deConciniKacSpecialization.centralLCenter k C ζ w l hC hl hodd hζ hd ↔
      a.1 ∈ deConciniKacSpecialization.lCenter k C ζ w l :=
  ⟨fun ⟨x, hx⟩ => hx ▸ x.2, fun ha => ⟨⟨a.1, ha⟩, rfl⟩⟩

end Uq

end QuantumGroup

end
