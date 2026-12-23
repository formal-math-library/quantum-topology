/-
The bar involution of a quantum group as an algebra map to the quantum group at the inverse
parameter.
-/
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Lemmas.QuantumGroup.QNumber

/-!
# From a quantum group to the one at the inverse parameter

The Drinfeld–Jimbo relations at `q⁻¹` hold for `E_i`, `F_i` and `K_(-μ)` at `q`.

## Main definitions and results

* `Published3.QuantumGroup.barHom`: the algebra map with `E_i ↦ E_i`, `F_i ↦ F_i`, `K_μ ↦ K_(-μ)`.
* `Published3.QuantumGroup.barHom_comp_barHom`: the maps at `q` and at `q⁻¹` are inverse to each
  other.
-/

noncomputable section

namespace Published3.QuantumGroup

open _root_.QuantumGroup Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] (k : Type*) [Field k] {C : CartanDatum I}
  (R : LatticeDatum C Λ) {p q : kˣ}

/-- The algebra map to the quantum group at the inverse parameter with `E_i ↦ E_i`, `F_i ↦ F_i` and
`K_μ ↦ K_(-μ)`. -/
def barHom (h : p = q⁻¹) : Uq k q R →ₐ[k] Uq k p R :=
  lift (E k p R) (F k p R) (fun μ => K k p R (-μ)) (by rw [neg_zero, K_zero])
    (fun μ ν => by rw [K_mul_K, neg_add])
    (fun μ i => by rw [K_mul_E, map_neg, h, inv_zpow', neg_neg])
    (fun μ i => by rw [K_mul_F, map_neg, h, inv_zpow', neg_neg])
    (fun i => by
      rw [E_mul_F_sub, h, neg_neg, inv_pow, inv_inv, ← neg_sub ((q ^ C.d i : kˣ) : k), inv_neg,
        neg_smul, ← smul_neg, neg_sub])
    (fun _ _ hij => E_mul_F_comm hij)
    (fun i j hij => by
      have := qSerre_E (k := k) (q := p) (R := R) hij
      simpa only [h, inv_pow, qSerre, qBinomial_inv] using this)
    (fun i j hij => by
      have := qSerre_F (k := k) (q := p) (R := R) hij
      simpa only [h, inv_pow, qSerre, qBinomial_inv] using this)

variable {k} {R} (h : p = q⁻¹)

/-- The map fixes `E_i`. -/
@[simp]
theorem barHom_E (i : I) : barHom k R h (E k q R i) = E k p R i :=
  lift_E ..

/-- The map fixes `F_i`. -/
@[simp]
theorem barHom_F (i : I) : barHom k R h (F k q R i) = F k p R i :=
  lift_F ..

/-- The map inverts `K_μ`. -/
@[simp]
theorem barHom_K (μ : Λ) : barHom k R h (K k q R μ) = K k p R (-μ) :=
  lift_K ..

/-- The maps at `q` and at `q⁻¹` are inverse to each other. -/
theorem barHom_comp_barHom (h' : q = p⁻¹) :
    (barHom k R h').comp (barHom k R h) = AlgHom.id k (Uq k q R) := by
  refine hom_ext (fun i => ?_) (fun i => ?_) (fun μ => ?_) <;> simp

end Published3.QuantumGroup

end
