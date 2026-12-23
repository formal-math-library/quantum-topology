/-
Components of the characteristic variety that are stable under a symmetry of the module.
-/
import Canon.Lemmas.MainEquivalence.Frame.PoissonBracket

/-!
# Components of the characteristic variety that are stable under a symmetry

Let a derivation `δ` of the functions that commutes with the fields of a differential frame act on a
module with a good filtration, and let a field `v` on the base differ from this action only by a map
that respects the filtration, as for the pullback of a module along the action of a group. If the
symbol of `v` vanishes on a component of the characteristic variety, the component is stable under
`δ`.

## Main results

* `Derivation.mem_of_mem_minimalPrimes`: minimal primes over stable ideals are stable.
* `DifferentialFrame.Filtration.IsGood.coeffDerivation_mem`: the statement.
-/

noncomputable section

open MvPolynomial

/-- **Minimal primes over an ideal that is stable under a derivation** are stable. -/
theorem Derivation.mem_of_mem_minimalPrimes {S : Type*} [CommRing S] [Algebra ℚ S]
    (δ : Derivation ℤ S S) {I : Ideal S} (hI : ∀ x ∈ I, δ x ∈ I) {p : Ideal S}
    (hp : p ∈ I.minimalPrimes) {x : S} (hx : x ∈ p) : δ x ∈ p := by
  have := hp.1.1
  obtain ⟨s, hs, n, hn⟩ : ∃ s ∉ p, ∃ n : ℕ, s * x ^ n ∈ I := by
    by_contra! h
    let U : Submonoid S := p.primeCompl ⊔ Submonoid.powers x
    obtain ⟨q, hq, hIq, hqU⟩ := Ideal.exists_le_prime_disjoint I U (Set.disjoint_left.2
      fun y hy hyU => by
        obtain ⟨s, hs, _, ⟨n, rfl⟩, rfl⟩ := Submonoid.mem_sup.1 hyU
        exact h s hs n hy)
    have hqp : q ≤ p := fun y hy => of_not_not fun h0 =>
      Set.disjoint_left.1 hqU hy (Submonoid.mem_sup_left h0)
    exact Set.disjoint_left.1 hqU (hp.2 ⟨hq, hIq⟩ hqp hx)
      (Submonoid.mem_sup_right (Submonoid.mem_powers x))
  by_contra hδ
  induction n generalizing s with
  | zero => exact hs (hp.1.2 (by simpa using hn))
  | succ n ih =>
    refine ih (s * s * (n + 1 : ℕ) * δ x) (fun h => ?_) ?_
    · have h1 : IsUnit ((n + 1 : ℕ) : S) := by
        rw [← _root_.map_natCast (algebraMap ℚ S)]
        exact (IsUnit.mk0 _ (Nat.cast_ne_zero.2 n.succ_ne_zero)).map _
      obtain h | h := hp.1.1.mem_or_mem h
      · obtain h | h := hp.1.1.mem_or_mem h
        · exact (hp.1.1.mem_or_mem h).elim hs hs
        · exact hp.1.1.ne_top (Ideal.eq_top_of_isUnit_mem _ h h1)
      · exact hδ h
    · have h1 : s * s * (n + 1 : ℕ) * δ x * x ^ n =
          s * δ (s * x ^ (n + 1)) - δ s * (s * x ^ (n + 1)) := by
        rw [Derivation.leibniz, Derivation.leibniz_pow]
        simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
        ring
      rw [h1]
      exact sub_mem (I.mul_mem_left _ (hI _ hn)) (I.mul_mem_left _ hn)

namespace DifferentialFrame

variable {R D M : Type*} [CommRing R] [Ring D] {n : ℕ} {Φ : DifferentialFrame R D n}
  [AddCommGroup M] [Module D M]

/-- A map that acts like a derivation of the functions, on an operator in normal form. -/
theorem leibniz_nf_smul {δ : Derivation ℤ R R} {f : M →+ M}
    (hf : ∀ a m, f (Φ.coeff a • m) = Φ.coeff (δ a) • m + Φ.coeff a • f m)
    (hop : ∀ l m, f (Φ.op l • m) = Φ.op l • f m) (t : MvPolynomial (Fin n) R) (m : M) :
    f (Φ.nf t • m) = Φ.nf (coeffDerivation δ t) • m + Φ.nf t • f m := by
  induction t using MvPolynomial.induction_on generalizing m with
  | C a => rw [nf_C, hf, coeffDerivation_C, nf_C]
  | add s t hs ht => rw [map_add, add_smul, map_add, hs, ht, map_add, map_add, add_smul, add_smul,
      add_add_add_comm]
  | mul_X t l ht =>
    rw [nf_mul_X, mul_smul, ht, hop, Derivation.leibniz, coeffDerivation_X, smul_zero, zero_add,
      smul_eq_mul, mul_comm, nf_mul_X, mul_smul, mul_smul]

/-- **Components that are stable under a symmetry.** A derivation `δ` of the functions that commutes
with the fields of the frame acts on a module with a good filtration by `f`, and `f` differs from
the operator `s` by a map that respects the filtration. If the symbol of `s` vanishes on a component
of the characteristic variety, the component is stable under `δ`. -/
theorem Filtration.IsGood.coeffDerivation_mem [IsNoetherianRing R] [Algebra ℚ R]
    {G : Φ.Filtration M} (hG : G.IsGood) {δ : Derivation ℤ R R} {f : M →+ M}
    (hf : ∀ a m, f (Φ.coeff a • m) = Φ.coeff (δ a) • m + Φ.coeff a • f m)
    (hop : ∀ l m, f (Φ.op l • m) = Φ.op l • f m) {s : MvPolynomial (Fin n) R}
    (hs : s.IsHomogeneous 1) (hfs : ∀ j, ∀ m ∈ G.level j, f m - Φ.nf s • m ∈ G.level j)
    {p : Ideal (MvPolynomial (Fin n) R)}
    (hp : p ∈ (Module.annihilator (MvPolynomial (Fin n) R) G.Gr).minimalPrimes) (hsp : s ∈ p)
    {t : MvPolynomial (Fin n) R} (ht : t ∈ p) : coeffDerivation δ t ∈ p := by
  let Δ : Derivation ℤ (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R) :=
    Derivation.mk' (AddMonoidHom.toIntLinearMap ((coeffDerivation δ).toLinearMap.toAddMonoidHom -
      AddMonoidHom.mk' (poissonBracket Φ.der s) (poissonBracket_add_right _ s))) fun a b => by
      change coeffDerivation δ (a * b) - poissonBracket Φ.der s (a * b) =
        a * (coeffDerivation δ b - poissonBracket Φ.der s b) +
          b * (coeffDerivation δ a - poissonBracket Φ.der s a)
      rw [Derivation.leibniz, poissonBracket_mul_right, smul_eq_mul, smul_eq_mul]
      ring
  have hΔ (t) : Δ t = coeffDerivation δ t - poissonBracket Φ.der s t := rfl
  have h1 : ∀ t ∈ Module.annihilator (MvPolynomial (Fin n) R) G.Gr,
      Δ t ∈ Module.annihilator (MvPolynomial (Fin n) R) G.Gr := by
    intro t ht
    rw [← sum_homogeneousComponent t, map_sum]
    refine sum_mem fun a _ => ?_
    have hu := homogeneousComponent_isHomogeneous a t
    have hua := G.homogeneousComponent_mem_annihilator ht a
    set u := homogeneousComponent a t
    have hb := isHomogeneous_poissonBracket Φ.der hs hu
    rw [Nat.add_sub_cancel_left] at hb
    rw [hΔ, G.mem_annihilator_iff ((isHomogeneous_coeffDerivation δ hu).sub hb)]
    rw [G.mem_annihilator_iff hu] at hua
    intro j m hm
    have hE := Φ.commutator_nf_sub_mem (isHomogeneous_mem_polyLT hs) (isHomogeneous_mem_polyLT hu)
    rw [Nat.add_sub_cancel_left] at hE
    have h2 := add_mem (sub_mem (hfs _ _ (hua j m hm)) (hua j _ (hfs _ m hm)))
      (G.smul_mem_of_lt hE hm)
    convert h2 using 1
    rw [leibniz_nf_smul hf hop, map_sub, smul_sub, sub_smul, sub_smul, sub_smul, mul_smul, mul_smul]
    abel
  have h2 := Δ.mem_of_mem_minimalPrimes h1 hp ht
  exact (p.sub_mem_iff_left (hG.poissonBracket_mem hp hsp ht)).1 (hΔ t ▸ h2)

end DifferentialFrame
