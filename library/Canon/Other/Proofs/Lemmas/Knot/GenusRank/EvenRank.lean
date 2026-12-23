import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.ZMod.Basic

/-!
# Freeness and parity from integral pairings

A finitely generated abelian group is free as soon as an integral pairing gives, modulo every
prime, every homomorphism to the integers modulo that prime. An alternating integral matrix of
odd size is singular, which gives the parity of such ranks.
-/

namespace Canon.GenusRank

variable {H : Type} [AddCommGroup H]

/-- A torsion element is killed by every homomorphism to `ZMod p` that comes from an integral
pairing. -/
lemma apply_torsion_eq_zero {M : Type} [AddCommGroup M] {p : ℕ} (b : M →+ H →+ ℤ) {t : H}
    {m : ℕ} (hm : m ≠ 0) (ht : m • t = 0) (c : H →+ ZMod p) (x : M) (hc : ∀ y, c y = (b x y : ZMod p)) : c t = 0 := by
  have h : (m : ℤ) * b x t = 0 := by
    rw [← nsmul_eq_mul, ← map_nsmul, ht, map_zero]
  rw [hc, (mul_eq_zero.1 h).resolve_left (by exact_mod_cast hm), Int.cast_zero]

/-- The determinant of an alternating integral matrix of odd size vanishes. -/
lemma det_eq_zero_of_odd {r : ℕ} (hr : Odd r) {A : Matrix (Fin r) (Fin r) ℤ}
    (hA : A.transpose = -A) : A.det = 0 := by
  have h := Matrix.det_transpose A
  rw [hA, Matrix.det_neg, Fintype.card_fin, hr.neg_one_pow] at h
  omega

/-- A finitely generated abelian group paired with another one so that modulo every prime all
homomorphisms to the integers modulo that prime arise is free. -/
theorem exists_addEquiv_of_pairing [AddGroup.FG H] {M : Type} [AddCommGroup M] (b : M →+ H →+ ℤ)
    (hp : ∀ p : ℕ, p.Prime → ∀ c : H →+ ZMod p, ∃ x, ∀ y, c y = (b x y : ZMod p)) :
    ∃ r : ℕ, Nonempty (H ≃+ (Fin r → ℤ)) := by
  classical
  obtain ⟨r, ι, hι, p, hpp, e, ⟨φ⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod H
  -- no torsion summand
  have hzero : ∀ i, e i = 0 := fun i => by
    by_contra he
    have : Fact (p i).Prime := ⟨hpp i⟩
    let π : H →+ ZMod (p i) := ((ZMod.castHom (dvd_pow_self (p i) he) (ZMod (p i))).toAddMonoidHom.comp
      ((DFinsupp.evalAddMonoidHom i).comp ((AddMonoidHom.snd _ _).comp φ.toAddMonoidHom)))
    set t : H := φ.symm (0, DirectSum.of (fun j => ZMod (p j ^ e j)) i 1) with ht
    obtain ⟨x, hx⟩ := hp (p i) (hpp i) π
    have h0 : π t = 0 := apply_torsion_eq_zero b (pow_ne_zero (e i) (hpp i).ne_zero) (by
      rw [ht, ← map_nsmul, Prod.smul_mk, smul_zero, ← map_nsmul, nsmul_one, ZMod.natCast_self,
        map_zero]
      exact map_zero φ.symm) π x hx
    have h1 : π t = 1 := by
      simp only [π, t, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
        AddEquiv.apply_symm_apply, AddMonoidHom.coe_snd, RingHom.toAddMonoidHom_eq_coe,
        AddMonoidHom.coe_coe]
      show ZMod.castHom (dvd_pow_self (p i) he) (ZMod (p i))
        ((DFinsupp.single i (1 : ZMod (p i ^ e i)) : Π₀ j, ZMod (p j ^ e j)) i) = 1
      rw [DFinsupp.single_eq_same, map_one]
    exact one_ne_zero (h1.symm.trans h0)
  have hsub : Subsingleton (DirectSum ι fun i => ZMod (p i ^ e i)) := ⟨fun u v => DFinsupp.ext fun i => by
    have : Subsingleton (ZMod (p i ^ e i)) := by
      rw [hzero i, pow_zero]
      infer_instance
    exact Subsingleton.elim _ _⟩
  have hsub' : Unique (DirectSum ι fun i => ZMod (p i ^ e i)) := uniqueOfSubsingleton 0
  exact ⟨r, ⟨φ.trans (AddEquiv.prodUnique.trans Finsupp.addEquivFunOnFinite)⟩⟩

end Canon.GenusRank
