/-
The data of the braiding of `Rep_q(G)`: the form on the simple roots.
-/
import Canon.QuantumGroup.LusztigRepBraiding
import Canon.Lemmas.Checks.QuantumGroup.BraidingForm

/-!
# The data of the braiding of `Rep_q(G)`

The data ask for the values of the form on every pair of a weight and a simple root.  For a
semisimple group these follow from the values on the pairs of simple roots.  For `GL₂` they do not,
and a form with other values belongs to no braiding.

## Main results

* `QuantumGroup.RibbonDatum.exists_equiv_of_semisimple`: the data of a semisimple group.
* `QuantumGroup.RibbonDatum.exists_form_gl2_forall_ne`: a form that belongs to no data.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct

namespace QuantumGroup.RibbonDatum

/-- **The data of a semisimple group**, one for which every weight has a nonzero multiple in the
span of the simple roots: an integer `d ≠ 0`, a symmetric form `B` with values in `(1/d)ℤ` and
`B(α_j, α_i) = α_i · α_j` for all simple roots, a `d`-th root of `q`, and a homomorphism `φ` to
`ℤ/2` that vanishes on the simple roots. -/
theorem exists_equiv_of_semisimple {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k]
    (q : kˣ) (hG : ∀ x : Λ, ∃ n : ℤ, n ≠ 0 ∧ n • x ∈ AddSubgroup.closure (Set.range G.root)) :
    ∃ e : RibbonDatum G k q ≃ {p : (ℤ × (Λ →+ Λ →+ ℤ)) × kˣ × (Λ →+ ZMod 2) //
        p.1.1 ≠ 0 ∧ (∀ x y, p.1.2 x y = p.1.2 y x) ∧
        (∀ i j, p.1.2 (G.root j) (G.root i) = p.1.1 * G.cartan.pairing i j) ∧
        p.2.1 ^ p.1.1 = q ∧ ∀ i, p.2.2 (G.root i) = 0},
      ∀ D, (e D).1 = ((D.denom, D.form), D.qRoot, D.parity) :=
  ⟨{ toFun D := ⟨((D.denom, D.form), D.qRoot, D.parity), D.denom_ne_zero, D.form_symm,
      fun i j => by rw [D.form_root, G.rootPairing_root, CartanDatum.pairing], D.qRoot_zpow,
      D.parity_root⟩
     invFun p := ⟨p.1.1.1, p.2.1, p.1.1.2, p.2.2.1,
      Checks.BraidingForm.apply_root_of_semisimple hG _ _ p.2.2.2.1, p.1.2.1, p.2.2.2.2.1, p.1.2.2,
      p.2.2.2.2.2⟩
     left_inv _ := rfl
     right_inv _ := rfl }, fun _ => rfl⟩

/-- **The values on the simple roots alone do not give a braiding of `Rep_q(GL₂)`.**  Some symmetric
form `B` on the weights has `B(α, α) = α · α` on the simple root and is the form of no data.  Over a
field with `q² ≠ 1` no braiding sends `v ⊗ w` to `q ^ B(x, y) • w ⊗ v` for all `w` of degree `y` and
all highest weight vectors `v` of degree `x`. -/
theorem exists_form_gl2_forall_ne :
    ∃ B : ℤ × ℤ →+ ℤ × ℤ →+ ℤ, (∀ x y, B x y = B y x) ∧
      (∀ i j, B (ReductiveDatum.gl2.root j) (ReductiveDatum.gl2.root i) =
        ReductiveDatum.gl2.cartan.pairing i j) ∧
      ∀ (k : Type u) [Field k] (q : kˣ), (∀ D : RibbonDatum ReductiveDatum.gl2 k q, D.form ≠ B) ∧
        (q ^ 2 ≠ 1 → ∀ β : BraidedCategory (LusztigRep ReductiveDatum.gl2 k q),
          ¬ ∀ (X Y : LusztigRep ReductiveDatum.gl2 k q) (x y : ℤ × ℤ) (v : X.V) (w : Y.V),
            v ∈ X.weight x → w ∈ Y.weight y →
            (∀ i n, n ≠ 0 → X.ρ (RestrictedUq.E ReductiveDatum.gl2.latticeDatum k q i n) v = 0) →
            (β.braiding X Y).hom.1 (v ⊗ₜ[k] w) = ((q ^ B x y : kˣ) : k) • w ⊗ₜ[k] v) := by
  obtain ⟨B, hs, hB, h0, h⟩ := Checks.BraidingForm.exists_form_gl2
  refine ⟨B, hs, hB, fun k _ q => ⟨fun D hD => (h0 0).2 ?_, fun hq β hβ => ?_⟩⟩
  · rw [← hD, D.form_root, ReductiveDatum.rootPairing, AddMonoidHom.smul_apply, (h0 0).1,
      smul_zero, mul_zero]
  · obtain ⟨X, Y, hXY⟩ := h k q hq
    exact hXY ⟨(β.braiding X Y).hom, fun x y v w hv hw => hβ X Y x y v w hv.1 hw hv.2⟩

end QuantumGroup.RibbonDatum
