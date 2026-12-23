/-
The universal property of the classical limit of the h-adic quantized enveloping algebra.
-/
import Canon.Lemmas.QuantumGroup.HadicPBW.ClassicalLimit

/-!
# The universal property of `U_h(𝔤) / h U_h(𝔤)`

The quotient of `U_h(𝔤)` by the multiples of `h` is the algebra over `k` presented by the
Chevalley–Serre relations: its generators form a Chevalley family
(`QuantumGroup.UhB.isChevalleyFamily_toModH`), and every Chevalley family in an algebra over `k`
is the image of the generators under an algebra homomorphism
(`QuantumGroup.UhB.exists_algHom_modH`).  The homomorphism is the one that `U_h(𝔤)` has to the
algebra regarded over `k⟦X⟧` with `X` acting by `0`, where the Drinfeld–Jimbo relations become
the Chevalley–Serre relations.
-/

open PowerSeries

namespace QuantumGroup

namespace UhB

variable {I : Type*} (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I) (t : k⟦X⟧)
  {A : Type*} [Ring A] [Algebra k A]

/-- **The universal property of the classical limit.**  For every Chevalley family `e`, `f`,
`h` of the datum `C` in an algebra `A` over `k` there is a homomorphism of `k`-algebras from
`U_h(𝔤) / h U_h(𝔤)` to `A` that carries the classes of `E i`, `F i`, `H i` to `e i`, `f i`,
`h i`. -/
theorem exists_algHom_modH {e f h : I → A} (hrep : Classical.IsChevalleyFamily k C e f h) :
    ∃ φ : ModH k C t →ₐ[k] A, (∀ i, φ (toModH k C t (E k C t i)) = e i) ∧
      (∀ i, φ (toModH k C t (F k C t i)) = f i) ∧ ∀ i, φ (toModH k C t (H k C t i)) = h i := by
  -- `A` as an algebra over `k⟦X⟧` on which `X` acts by `0`
  let alg : Algebra k⟦X⟧ A := Algebra.compHom A (constantCoeff : k⟦X⟧ →+* k)
  have hsmul : ∀ (r : k⟦X⟧) (a : A), r • a = constantCoeff r • a := fun _ _ => rfl
  have hXpow : ∀ (n : ℕ) (a : A), (X ^ (n + 1) : k⟦X⟧) • a = 0 := by
    intro n a
    rw [hsmul, map_pow, constantCoeff_X, zero_pow (Nat.succ_ne_zero n), zero_smul]
  have hX : ∀ a : A, (X : k⟦X⟧) • a = 0 := fun a => by
    have := hXpow 0 a
    rwa [zero_add, pow_one] at this
  have hHaus : IsHausdorff (Ideal.span {(X : k⟦X⟧)}) A :=
    (Hadic.isHausdorff_span_iff (X : k⟦X⟧)).2 fun x hx => by
      obtain ⟨y, hy⟩ := hx 1
      rw [hy, pow_one, hX]
  have hPre : IsPrecomplete (Ideal.span {(X : k⟦X⟧)}) A :=
    (Hadic.isPrecomplete_span_iff (X : k⟦X⟧)).2 fun b => ⟨b 0, fun n => by
      rcases n with _ | n
      · exact ⟨b 0, by simp⟩
      · refine ⟨0, ?_⟩
        rw [Finset.sum_range_succ', pow_zero, one_smul, smul_zero,
          Finset.sum_eq_zero fun i _ => hXpow i (b (i + 1)), zero_add, sub_self]⟩
  have : IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A := { hHaus, hPre with }
  -- the Drinfeld–Jimbo relations
  have hcartan : ∀ (b : A) (P : (Polynomial k)⟦X⟧),
      cartanEval k b P = polyHom k b (constantCoeff P) := by
    intro b P
    rw [cartanEval, Hadic.seriesEval_apply, Hadic.hsum_succ, hX, add_zero,
      coeff_zero_eq_constantCoeff_apply]
  have hserre : ∀ (v : (k⟦X⟧)ˣ) (n : ℕ) (x y : A), qSerre k⟦X⟧ v n x y =
      qSerre k (Units.map ((constantCoeff : k⟦X⟧ →+* k) : k⟦X⟧ →* k) v) n x y := by
    intro v n x y
    rw [qSerre, qSerre]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hsmul, map_mul, map_pow, map_neg, map_one, map_qBinomial]
  have hrel : ∀ r ∈ relators k t C, preEval k e f h r = 0 := by
    refine preEval_eq_zero_of_relations e f h hrep.h_mul_h hrep.h_mul_e hrep.h_mul_f ?_
      hrep.e_mul_f_of_ne ?_ ?_
    · intro i
      rw [hcartan, constantCoeff_cartanSeries, polyHom_X]
      exact hrep.e_mul_f i
    · intro i j hij
      rw [hserre, units_map_constantCoeff_q_pow]
      exact hrep.serre_e i j hij
    · intro i j hij
      rw [hserre, units_map_constantCoeff_q_pow]
      exact hrep.serre_f i j hij
  -- the homomorphism from `U_h` and its descent to the quotient
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : UhB k C t →ₐ[k⟦X⟧] A, Φ = lift k C t e f h hrel := ⟨_, rfl⟩
  have hker : ∀ x y : UhB k C t, hCon k C t x y → Φ x = Φ y := by
    rintro x y ⟨z, hz⟩
    rw [← sub_eq_zero, ← map_sub, hz, map_smul, hX]
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ModH k C t →+* A, ∀ u, ψ (toModH k C t u) = Φ u :=
    ⟨(hCon k C t).lift (Φ : UhB k C t →+* A) fun x y hxy => hker x y hxy, fun u => rfl⟩
  have hcomm : ∀ c : k, ψ (algebraMap k (ModH k C t) c) = algebraMap k A c := by
    intro c
    have h1 : algebraMap k (ModH k C t) c =
        toModH k C t (algebraMap k⟦X⟧ (UhB k C t) (PowerSeries.C c)) := by
      rw [toModH_algebraMap, constantCoeff_C]
    rw [h1, hψ, AlgHom.commutes]
    change algebraMap k A (constantCoeff (PowerSeries.C c)) = _
    rw [constantCoeff_C]
  refine ⟨{ ψ with commutes' := hcomm }, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · exact (hψ _).trans (by rw [hΦ, lift_E])
  · exact (hψ _).trans (by rw [hΦ, lift_F])
  · exact (hψ _).trans (by rw [hΦ, lift_H])

end UhB

end QuantumGroup
