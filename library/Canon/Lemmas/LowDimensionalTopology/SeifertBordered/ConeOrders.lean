/-
The cone orders of bordered Seifert groups as orders of torsion modulo the fibre.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Torsion

/-!
# Cone orders under a cut

Modulo the fibre a bordered group is a free product, in which an element of finite order is
conjugate into the cyclic group of a cone.  So pairwise coprime cone orders are the maximal orders
of torsion modulo the fibre, and they agree for two bordered groups as soon as one maps into the
other, fibre to fibre, with an image that meets every conjugacy class of such torsion: for example
the group of a piece cut along an annulus inside the group of the piece.

## Main results

* `LowDimensionalTopology.SeifertBordered.exists_equiv_of_dvd`: coprime orders up to a bijection.
* `LowDimensionalTopology.SeifertBordered.exists_dvd_cone_of_isOfFinOrder`: torsion of the free product.
* `LowDimensionalTopology.SeifertBordered.exists_equiv_cones_of_injective`: the cone orders agree.

This file contains lemmas and auxiliary definitions only.
-/

open NormalSurfaces.SeifertClass Monoid

namespace LowDimensionalTopology.SeifertBordered

variable {ε ε' : Bool} {g g' r r' m m' : ℕ} {α : Fin r → ℕ} {α' : Fin r' → ℕ} {β : Fin r → ℤ}
  {β' : Fin r' → ℤ}

/-- Pairwise coprime orders, at least two, that divide one another in both directions agree up to
a bijection. -/
theorem exists_equiv_of_dvd (hα : ∀ a, 2 ≤ α a) (hα' : ∀ b, 2 ≤ α' b)
    (hco : Pairwise fun a b => Nat.Coprime (α a) (α b))
    (hco' : Pairwise fun a b => Nat.Coprime (α' a) (α' b)) (hto : ∀ a, ∃ b, α a ∣ α' b)
    (hfrom : ∀ b, ∃ a, α' b ∣ α a) : ∃ τ : Fin r ≃ Fin r', ∀ a, α' (τ a) = α a := by
  have eq_of_dvd : ∀ {q : ℕ} (c : Fin q → ℕ), (∀ a, 2 ≤ c a) →
      (Pairwise fun a b => Nat.Coprime (c a) (c b)) → ∀ {a b}, c a ∣ c b → a = b := by
    intro q c hc hp a b hd
    by_contra hne
    have := (hp hne).eq_one_of_dvd hd
    have := hc a
    omega
  choose τ hτ using hto
  choose σ hσ using hfrom
  have hst : ∀ a, σ (τ a) = a := fun a =>
    (eq_of_dvd α hα hco ((hτ a).trans (hσ _))).symm
  have hts : ∀ b, τ (σ b) = b := fun b =>
    (eq_of_dvd α' hα' hco' ((hσ b).trans (hτ _))).symm
  exact ⟨⟨τ, σ, hst, hts⟩, fun a =>
    Nat.dvd_antisymm ((hσ (τ a)).trans (by rw [hst])) (hτ a)⟩

/-- The generator of the factor of a cone has the order of the cone. -/
theorem orderOf_factorUnit_inl (i : Fin r) :
    orderOf (factorUnit (.inl i) : FactorProduct ε g m α) = α i := by
  rw [factorUnit, orderOf_injective _ (CoprodI.of_injective _), orderOf_ofAdd_eq_addOrderOf]
  exact ZMod.addOrderOf_one _

/-- An element of finite order of the free product is trivial or its order divides that of a
cone. -/
theorem exists_dvd_cone_of_isOfFinOrder {x : FactorProduct ε g m α} (hx : IsOfFinOrder x) :
    x = 1 ∨ ∃ i, orderOf x ∣ α i := by
  classical
  rcases isEmpty_or_nonempty (Fin r ⊕ (Fin m ⊕ Fin g × cond ε Bool Unit)) with h | h
  · exact .inl (CoprodI.induction_on x rfl (fun i => h.elim i) fun a b ha hb => by simp [ha, hb])
  obtain ⟨f, a, u, rfl⟩ := CoprodI.exists_conj_of_isOfFinOrder
    (G := fun x => Multiplicative (ZMod (factorOrder ε g m α x))) hx
  rw [← MulAut.conj_apply] at hx ⊢
  rcases f with i | f
  · refine .inr ⟨i, ?_⟩
    rw [MulEquiv.orderOf_eq, orderOf_injective _ (CoprodI.of_injective _)]
    exact orderOf_dvd_natCard (G := Multiplicative (ZMod (α i))) a |>.trans
      (by simp [Nat.card_congr Multiplicative.toAdd])
  · refine .inl ?_
    have ha : IsOfFinOrder a := by
      rw [← orderOf_pos_iff, MulEquiv.orderOf_eq,
        orderOf_injective _ (CoprodI.of_injective _), orderOf_pos_iff] at hx
      exact hx
    have : a = 1 :=
      IsOfFinOrder.eq_one' (G := Multiplicative ℤ) ha
    rw [this, map_one, map_one]

/-- An element and its image have the same order modulo the fibres. -/
theorem orderOf_map_modFibre
    (i : BorderedGroup ε g (m + 1) α β →* BorderedGroup ε' g' (m' + 1) α' β')
    (hi : Function.Injective i) {s : ℤˣ} (hfib : i fibre = fibre ^ (s : ℤ))
    {ρ : BorderedGroup ε g (m + 1) α β →* FactorProduct ε g m α}
    (hρ : ρ.ker = Subgroup.zpowers fibre)
    {ρ' : BorderedGroup ε' g' (m' + 1) α' β' →* FactorProduct ε' g' m' α'}
    (hρ' : ρ'.ker = Subgroup.zpowers fibre) (x : BorderedGroup ε g (m + 1) α β) :
    orderOf (ρ' (i x)) = orderOf (ρ x) := by
  refine orderOf_eq_orderOf_iff.2 fun k => ?_
  rw [← map_pow ρ', ← map_pow i, ← map_pow ρ, ← MonoidHom.mem_ker, ← MonoidHom.mem_ker, hρ, hρ']
  have hss : (s : ℤ) * s = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  constructor
  · rintro ⟨e, he⟩
    refine ⟨s * e, hi ?_⟩
    simp only at he ⊢
    rw [map_zpow, hfib, ← zpow_mul, ← mul_assoc, hss, one_mul, he]
  · rintro ⟨e, he⟩
    refine ⟨s * e, ?_⟩
    simp only at he ⊢
    rw [← he, map_zpow, hfib, ← zpow_mul]

/-- **The cone orders agree** along a map of bordered groups whose image meets every conjugacy
class of torsion modulo the fibre. -/
theorem exists_equiv_cones_of_injective
    (i : BorderedGroup ε g (m + 1) α β →* BorderedGroup ε' g' (m' + 1) α' β')
    (hi : Function.Injective i) {s : ℤˣ} (hfib : i fibre = fibre ^ (s : ℤ))
    (hell : ∀ (x : BorderedGroup ε' g' (m' + 1) α' β') (k : ℕ), 0 < k →
      x ^ k ∈ Subgroup.zpowers fibre → ∃ u, u * x * u⁻¹ ∈ i.range)
    (hα : ∀ a, 2 ≤ α a) (hα' : ∀ b, 2 ≤ α' b)
    (hco : Pairwise fun a b => Nat.Coprime (α a) (α b))
    (hco' : Pairwise fun a b => Nat.Coprime (α' a) (α' b)) :
    ∃ τ : Fin r ≃ Fin r', ∀ a, α' (τ a) = α a := by
  obtain ⟨ρ, -, hρ, hρu⟩ := exists_toFreeProduct ε g m α β
  obtain ⟨ρ', -, hρ', hρu'⟩ := exists_toFreeProduct ε' g' m' α' β'
  have hto : ∀ a, ∃ b, α a ∣ α' b := fun a => by
    set x : BorderedGroup ε g (m + 1) α β := PresentedGroup.of (some (factorGen (.inl a)))
    have ho : orderOf (ρ' (i x)) = α a := by
      rw [orderOf_map_modFibre i hi hfib hρ hρ', hρu, orderOf_factorUnit_inl]
    rcases exists_dvd_cone_of_isOfFinOrder
      (orderOf_pos_iff.1 (by rw [ho]; have := hα a; omega : 0 < orderOf (ρ' (i x))))
      with h | ⟨b, h⟩
    · rw [h, orderOf_one] at ho
      have := hα a
      omega
    · exact ⟨b, ho ▸ h⟩
  have hfrom : ∀ b, ∃ a, α' b ∣ α a := fun b => by
    set x : BorderedGroup ε' g' (m' + 1) α' β' := PresentedGroup.of (some (factorGen (.inl b)))
    have hx : orderOf (ρ' x) = α' b := by rw [hρu', orderOf_factorUnit_inl]
    obtain ⟨u, z, hz⟩ := hell x (α' b) (by have := hα' b; omega) (by
      rw [← hρ', MonoidHom.mem_ker, map_pow, ← hx, pow_orderOf_eq_one])
    have ho : orderOf (ρ z) = α' b := by
      rw [← orderOf_map_modFibre i hi hfib hρ hρ', hz, map_mul, map_mul, map_inv]
      rw [← MulAut.conj_apply, MulEquiv.orderOf_eq, hx]
    rcases exists_dvd_cone_of_isOfFinOrder
      (orderOf_pos_iff.1 (by rw [ho]; have := hα' b; omega : 0 < orderOf (ρ z))) with h | ⟨a, h⟩
    · rw [h, orderOf_one] at ho
      have := hα' b
      omega
    · exact ⟨a, ho ▸ h⟩
  exact exists_equiv_of_dvd hα hα' hco hco' hto hfrom

end LowDimensionalTopology.SeifertBordered
