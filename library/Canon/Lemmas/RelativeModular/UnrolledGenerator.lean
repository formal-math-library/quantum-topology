import Canon.Lemmas.QuantumGroup.UnrolledPresentation
import Canon.RelativeModular.UnrolledSl2.Generator

/-!
# The presentation of the unrolled quantum group of `sl(2)`

The five generators, in the order `E`, `F`, `K`, `K⁻¹`, `H`, with their relations present the
unrolled quantum group.

## Main result

* `RelativeModular.existsUnique_comp_unrolledGenerator`
-/

namespace RelativeModular

open QuantumGroup

/-- **The presentation of the unrolled quantum group.** Elements `e`, `f`, `κ`, `κ'` and `h` of an
algebra that satisfy the relations of `E`, `F`, `K`, `K⁻¹` and `H` are, in this order, the values of
exactly one homomorphism at the generators. -/
theorem existsUnique_comp_unrolledGenerator {k B : Type*} [Field k] [Ring B] [Algebra k B] {q : kˣ}
    {e f κ κ' h : B} (hκ : κ * κ' = 1) (hκ' : κ' * κ = 1) (hK : h * κ = κ * h)
    (hE : h * e - e * h = (2 : k) • e) (hF : h * f - f * h = (-2 : k) • f)
    (hKE : κ * e * κ' = (q : k) ^ 2 • e) (hKF : κ * f * κ' = (q : k)⁻¹ ^ 2 • f)
    (hEF : e * f - f * e = ((q : k) - (q : k)⁻¹)⁻¹ • (κ - κ')) :
    ∃! φ : UnrolledSl2 k q →ₐ[k] B, φ ∘ unrolledGenerator = ![e, f, κ, κ', h] := by
  have hK' : h * κ' = κ' * h := by
    calc h * κ' = κ' * (κ * h) * κ' := by rw [← mul_assoc, hκ', one_mul]
      _ = κ' * h := by rw [← hK, mul_assoc, mul_assoc, hκ, mul_one]
  have key (φ : UnrolledSl2 k q →ₐ[k] B) : φ ∘ unrolledGenerator = ![e, f, κ, κ', h] ↔
      φ .E = e ∧ φ .F = f ∧ φ .K = κ ∧ φ .Kinv = κ' ∧ φ .H = h := by
    simp [funext_iff, Fin.forall_fin_succ, unrolledGenerator]
  refine ⟨UnrolledSl2.lift e f κ κ' h hK hK' hE hF hκ hκ' hKE hKF hEF, (key _).2 (by simp),
    fun φ hφ => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := (key φ).1 hφ
  exact UnrolledSl2.hom_ext (by simp [h1]) (by simp [h2]) (by simp [h3]) (by simp [h4])
    (by simp [h5])

end RelativeModular
