/-
The number of the roots of a point of a torus.
-/
import Canon.Lemmas.StatementNotions.GenusOne.TorusPoints
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Roots of the points of a torus

A point of a torus of rank `r` has `l ^ r` roots of order `l`
(`StatementNotions.GenusOne.card_root`).  An automorphism of the torus whose order is prime to `l`
fixes at most `l ^ s` of them, where `s` is the rank of the characters that it fixes
(`StatementNotions.GenusOne.card_fixed_root_le`).
-/

open Module Multiplicative

namespace StatementNotions.GenusOne

variable {k Λ : Type*} [Field k] [AddCommGroup Λ] {l : ℕ}

/-- Homomorphisms of a lattice are given by their values at a basis. -/
private theorem bijective_apply_basis {ι : Type*} (b : Basis ι ℤ Λ) (G : Type*) [CommGroup G] :
    Function.Bijective fun (c : Multiplicative Λ →* G) i => c (ofAdd (b i)) := by
  refine ⟨fun c d h => ?_, fun r => ?_⟩
  · have h1 : (MonoidHom.toAdditiveRight c).toIntLinearMap =
        (MonoidHom.toAdditiveRight d).toIntLinearMap := b.ext fun i => congrFun h i
    exact MonoidHom.ext fun x => LinearMap.congr_fun h1 x.toAdd
  · refine ⟨AddMonoidHom.toMultiplicativeLeft
      (b.constr ℤ fun i => Additive.ofMul (r i)).toAddMonoidHom, funext fun i => ?_⟩
    exact b.constr_basis ℤ (fun i => Additive.ofMul (r i)) i

/-- Quotients of roots of one point are roots of the unit. -/
private theorem div_pow_eq_one_iff (c d : Multiplicative Λ →* kˣ) :
    (c / d) ^ l = 1 ↔ c ^ l = d ^ l :=
  (Iff.of_eq (congrArg (· = 1) (div_pow c d l))).trans div_eq_one

variable [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

variable (Λ) in
/-- The number of the homomorphisms of a lattice to a commutative group. -/
theorem card_monoidHom (G : Type*) [CommGroup G] :
    Nat.card (Multiplicative Λ →* G) = Nat.card G ^ finrank ℤ Λ := by
  let b := Free.chooseBasis ℤ Λ
  rw [finrank_eq_nat_card_basis b, ← Nat.card_fun]
  exact Nat.card_congr (.ofBijective _ (bijective_apply_basis b G))

/-- The roots of the unit are the homomorphisms to the roots of unity. -/
private def rootEquiv (l : ℕ) :
    (Multiplicative Λ →* rootsOfUnity l k) ≃ {c : Multiplicative Λ →* kˣ // c ^ l = 1} where
  toFun c := ⟨(rootsOfUnity l k).subtype.comp c, MonoidHom.ext fun x => (c x).2⟩
  invFun c := c.1.codRestrict _ fun x => DFunLike.congr_fun c.2 x
  left_inv _ := rfl
  right_inv _ := rfl

/-- The number of the roots of a point of a torus. -/
theorem card_root [IsAlgClosed k] [CharZero k] (hl : l ≠ 0) (s : Multiplicative Λ →* kˣ) :
    Nat.card {c : Multiplicative Λ →* kˣ // c ^ l = s} = l ^ finrank ℤ Λ := by
  have : NeZero l := ⟨hl⟩
  obtain ⟨c₀, rfl⟩ : ∃ c : Multiplicative Λ →* kˣ, c ^ l = s := by
    let b := Free.chooseBasis ℤ Λ
    have h (u : kˣ) : ∃ r : kˣ, r ^ l = u := by
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (u : k) (Nat.pos_of_ne_zero hl)
      exact ⟨.mk0 r fun h0 => u.ne_zero (by rw [← hr, h0, zero_pow hl]), Units.ext hr⟩
    choose r hr using h
    obtain ⟨c, hc⟩ := (bijective_apply_basis b kˣ).2 fun i => r (s (ofAdd (b i)))
    exact ⟨c, (bijective_apply_basis b kˣ).1 (funext fun i =>
      (congrArg (· ^ l) (congrFun hc i)).trans (hr _))⟩
  have e := ((Equiv.divRight c₀).subtypeEquiv fun c =>
    (div_pow_eq_one_iff (l := l) c c₀).symm).trans (rootEquiv l).symm
  rw [Nat.card_congr e, card_monoidHom, HasEnoughRootsOfUnity.natCard_rootsOfUnity]

/-- **The number of the roots that an automorphism fixes.** -/
theorem card_fixed_root_le (hl : l ≠ 0) (s : Multiplicative Λ →* kˣ) {v : Λ ≃ₗ[ℤ] Λ} {N : ℕ}
    (hN : N.Coprime l) (hv : v ^ N = 1) :
    Nat.card {c : Multiplicative Λ →* kˣ // c ^ l = s ∧ movePoint v c = c} ≤
      l ^ finrank ℤ (LinearMap.ker ((v : Λ →ₗ[ℤ] Λ) - .id)) := by
  have : NeZero l := ⟨hl⟩
  obtain h | ⟨c₀, hc₀, -⟩ :=
    isEmpty_or_nonempty {c : Multiplicative Λ →* kˣ // c ^ l = s ∧ movePoint v c = c}
  · rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _
  let K := LinearMap.ker ((v : Λ →ₗ[ℤ] Λ) - .id)
  let ι : Multiplicative K →* Multiplicative Λ :=
    AddMonoidHom.toMultiplicative K.subtype.toAddMonoidHom
  let f (c : {c : Multiplicative Λ →* kˣ // c ^ l = s ∧ movePoint v c = c}) :
      Multiplicative K →* rootsOfUnity l k := ((c.1 / c₀).comp ι).codRestrict _ fun x =>
    DFunLike.congr_fun ((div_pow_eq_one_iff c.1 c₀).2 (c.2.1.trans hc₀.symm)) (ι x)
  have hf : Function.Injective f := fun c d h => by
    have h1 (x : Λ) (hx : v x = x) : (c.1 / d.1) (ofAdd x) = 1 := by
      have h2 := congrArg (fun g : Multiplicative K →* rootsOfUnity l k =>
        ((g (ofAdd ⟨x, sub_eq_zero.2 hx⟩) : rootsOfUnity l k) : kˣ)) h
      exact div_eq_one.2 (div_left_injective h2)
    have h2 := (div_pow_eq_one_iff c.1 d.1).2 (c.2.1.trans d.2.1.symm)
    have h3 {c : Multiplicative Λ →* kˣ} (hc : movePoint v c = c) (x : Λ) :
        c (ofAdd (v x)) = c (ofAdd x) := by
      conv_lhs => rw [← hc]
      exact congrArg (fun y => c (ofAdd y)) (v.symm_apply_apply x)
    have h4 (x : Λ) (i : ℕ) : (c.1 / d.1) (ofAdd ((v ^ i) x)) = (c.1 / d.1) (ofAdd x) := by
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [pow_succ', ← ih]
        exact congrArg₂ (· / ·) (h3 c.2.2 _) (h3 d.2.2 _)
    refine Subtype.ext (div_eq_one.1 (MonoidHom.ext fun x => ?_))
    have h5 : v (∑ i ∈ Finset.range N, (v ^ i) x.toAdd) =
        ∑ i ∈ Finset.range N, (v ^ i) x.toAdd := by
      have h6 := (Finset.sum_range_succ' (fun i => (v ^ i) x.toAdd) N).symm.trans
        (Finset.sum_range_succ (fun i => (v ^ i) x.toAdd) N)
      rw [hv, pow_zero, add_left_inj] at h6
      rw [map_sum, ← h6]
      exact Finset.sum_congr rfl fun i _ => by rw [pow_succ']; rfl
    have h6 : (c.1 / d.1) x ^ N = 1 := by
      rw [← h1 _ h5, ofAdd_sum, map_prod]
      simp only [h4, Finset.prod_const, Finset.card_range, ofAdd_toAdd]
    have h7 := pow_gcd_eq_one.2 ⟨h6, DFunLike.congr_fun h2 x⟩
    rwa [hN.gcd_eq_one, pow_one] at h7
  have hfin : Finite (Multiplicative K →* rootsOfUnity l k) := by
    refine Nat.finite_of_card_ne_zero ?_
    rw [card_monoidHom]
    exact pow_ne_zero _ Nat.card_pos.ne'
  refine (Nat.card_le_card_of_injective f hf).trans ?_
  rw [card_monoidHom]
  exact Nat.pow_le_pow_left (card_rootsOfUnity k l) _

end StatementNotions.GenusOne
