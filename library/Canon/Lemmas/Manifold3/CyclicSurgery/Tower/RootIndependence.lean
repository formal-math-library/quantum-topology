/-
Group rings over the root of the product of the strands.
-/
import Canon.Lemmas.GroupTheory.TreeSpelling.UniqueProds
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Int.Basic

/-!
# Translates that a unit modulo a prime keeps independent

Let `τ` be an element of the group ring of `P`, let a prime `p` divide `n` and not `q`, let `r`
die in `Q` and let the image of `g` in the group ring of `Q` be non-zero.  Then a combination of
the translates of `g` by a locally indicable subgroup that is `(q + n τ) c`, with `c` killed by
`1 + r + ⋯ + r ^ (m - 1)`, vanishes together with `c`: modulo a high power of `p` it would make a
non-zero element a left zero divisor over a domain.

## Main results

* `Manifold3.CyclicSurgery.Tower.eq_zero_of_root_equation`
* `Manifold3.CyclicSurgery.Tower.eq_zero_and_eq_zero_of_root_equation`

This file contains lemmas and auxiliary definitions only.
-/

namespace Manifold3.CyclicSurgery.Tower

open MonoidAlgebra TreeSpelling

variable {P Q R : Type*} [Group P] [Group Q] [Group R]

/-- A group ring without zero divisors acts without torsion on that of a larger group. -/
theorem eq_zero_of_mul_mapDomain {k : Type*} [Semiring k] [NoZeroDivisors (MonoidAlgebra k R)]
    {ι : R →* P} (hι : Function.Injective ι) {x : MonoidAlgebra k P} {a : MonoidAlgebra k R}
    (h : x * mapDomainRingHom k ι a = 0) (ha : a ≠ 0) : x = 0 := by
  classical
  have hinj : ∀ y : P, Function.Injective fun r => y * ι r :=
    fun y r r' h => hι (mul_left_cancel h)
  let pr : P → MonoidAlgebra k P → MonoidAlgebra k R := fun y z =>
    comapDomain (fun r => y * ι r) (hinj y) z
  have hpr : ∀ y z r, (pr y z).coeff r = z.coeff (y * ι r) := fun _ _ _ => rfl
  have hmul : ∀ y z (b : MonoidAlgebra k R),
      pr y (z * mapDomainRingHom k ι b) = pr y z * b := fun y z b => by
    induction b using induction_linear with
    | zero => ext r; simp [hpr]
    | add b b' hb hb' =>
      rw [map_add, mul_add, mul_add, ← hb, ← hb']
      ext r; simp [hpr]
    | single n c =>
      ext r
      simp [hpr, mul_assoc]
  ext y
  have h0 : pr y x * a = 0 := by rw [← hmul, h]; ext r; simp [hpr]
  simpa [hpr] using congrArg (fun z => z.coeff 1) ((mul_eq_zero.1 h0).resolve_right ha)

/-- What dies modulo `d` is a multiple of `d`. -/
theorem exists_smul_of_dvd {d : ℤ} {x : MonoidAlgebra ℤ P} (h : ∀ z, d ∣ x.coeff z) :
    ∃ y, x = d • y := by
  refine ⟨ofCoeff (x.coeff.mapRange (fun z => z / d) (by simp)), ?_⟩
  ext z
  rw [coeff_smul, Finsupp.smul_apply, coeff_ofCoeff, Finsupp.mapRange_apply, smul_eq_mul,
    Int.mul_ediv_cancel' (h z)]

/-- A multiple of every power of a prime is zero. -/
theorem eq_zero_of_forall_pow_dvd {p : ℕ} (hp : p.Prime) {z : ℤ}
    (h : ∀ i : ℕ, ((p ^ i : ℕ) : ℤ) ∣ z) : z = 0 :=
  Int.eq_zero_of_abs_lt_dvd (h z.natAbs) (by
    rw [Int.abs_eq_natAbs]; exact_mod_cast Nat.lt_pow_self hp.one_lt)

variable {p : ℕ} {q : ℤ} (τ : MonoidAlgebra ℤ P)

/-- `q + p τ` is invertible modulo every power of the prime `p` that does not divide `q`. -/
theorem exists_inverse_mod (hp : p.Prime) (hq : ¬ (p : ℤ) ∣ q) (M : ℕ) :
    ∃ u W : MonoidAlgebra ℤ P, (q • 1 + (p : ℤ) • τ) * u = u * (q • 1 + (p : ℤ) • τ) ∧
      (q • 1 + (p : ℤ) • τ) * u = 1 + ((p ^ M : ℕ) : ℤ) • W := by
  obtain ⟨v, s, hvs⟩ : IsCoprime q ((p ^ M : ℕ) : ℤ) := by
    push_cast
    exact ((Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd.2 hq).symm.pow_right
  set y := -(v • ((p : ℤ) • τ))
  set G := ∑ i ∈ Finset.range M, y ^ i
  have hc : Commute τ G := Commute.sum_right _ _ _ fun i _ =>
    (((Commute.refl τ).smul_right (p : ℤ)).smul_right v).neg_right.pow_right i
  refine ⟨v • G, -((-v • τ) ^ M) - s • G, ?_, ?_⟩
  · exact (((Commute.one_left _).smul_left q).add_left (hc.smul_left _)).smul_right v
  · have h1 : (1 - y) * G = 1 - y ^ M := mul_neg_geom_sum y M
    have h2 : y ^ M = ((p ^ M : ℕ) : ℤ) • (-v • τ) ^ M := by
      rw [show y = (p : ℤ) • (-v • τ) by rw [neg_smul, smul_neg, smul_comm], smul_pow]
      push_cast; rfl
    calc (q • 1 + (p : ℤ) • τ) * (v • G)
        = (v * q) • G + (1 - y) * G - G := by
          simp only [y, add_mul, sub_neg_eq_add, smul_mul_assoc, mul_smul_comm, one_mul,
            smul_smul, smul_add]
          abel
      _ = _ := by
          rw [h1, h2, show v * q = 1 - ((p ^ M : ℕ) : ℤ) * s by rw [← hvs]; ring, sub_smul,
            one_smul, mul_smul, smul_sub, smul_neg]
          abel

variable {ι : R →* P} (hι : Function.Injective ι) (hR : IsLocallyIndicable R) (π : P →* Q) {r : P}
  (hπr : π r = 1) {m : ℕ} (hm : 0 < m) (hp : p.Prime) (hq : ¬ (p : ℤ) ∣ q) {g : MonoidAlgebra ℤ P}
  (hg : mapDomainRingHom ℤ π g ≠ 0)

include hι hR hπr hm hp hq hg in
/-- **No relation among translates.** -/
theorem eq_zero_of_root_equation {a : MonoidAlgebra ℤ R} {c : MonoidAlgebra ℤ P}
    (hc : (∑ i ∈ Finset.range m, single (r ^ i) 1) * c = 0)
    (h : (q • (1 : MonoidAlgebra ℤ P) + (p : ℤ) • τ) * c = g * mapDomainRingHom ℤ ι a) :
    a = 0 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : UniqueProds R := hR.uniqueProds
  set N := ∑ i ∈ Finset.range m, single (r ^ i) (1 : ℤ)
  set A := q • (1 : MonoidAlgebra ℤ P) + (p : ℤ) • τ
  obtain ⟨y, hy⟩ : ∃ y, (mapDomainRingHom ℤ π g).coeff y ≠ 0 := by
    by_contra! h0
    exact hg (by ext z; simpa using h0 z)
  set z₀ := (m : ℤ) * (mapDomainRingHom ℤ π g).coeff y
  obtain ⟨M₀, hM₀⟩ : ∃ M₀, ¬ ((p ^ M₀ : ℕ) : ℤ) ∣ z₀ := not_forall.1 fun hd =>
    mul_ne_zero (Nat.cast_ne_zero.2 hm.ne') hy (eq_zero_of_forall_pow_dvd hp hd)
  suffices key : ∀ i : ℕ, ∀ z, ((p ^ i : ℕ) : ℤ) ∣ a.coeff z by
    ext z
    exact eq_zero_of_forall_pow_dvd hp fun i => key i z
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    obtain ⟨a', rfl⟩ := exists_smul_of_dvd ih
    obtain ⟨u, W, hcomm, hW⟩ := exists_inverse_mod τ hp hq (M₀ + i)
    set X := N * u * g
    have hX : ((p ^ i : ℕ) : ℤ) • (X * mapDomainRingHom ℤ ι a') =
        ((p ^ (M₀ + i) : ℕ) : ℤ) • (N * W * c) := by
      rw [← mul_smul_comm, ← map_zsmul (mapDomainRingHom ℤ ι), mul_assoc, ← h, ← mul_assoc,
        mul_assoc N, ← hcomm, hW, mul_add, mul_one, add_mul, hc, zero_add, mul_smul_comm,
        smul_mul_assoc]
    -- it is not divisible by `p ^ M₀`
    have hX₀ : ∀ Y, X ≠ ((p ^ M₀ : ℕ) : ℤ) • Y := fun Y hY => hM₀ (by
      have hN : mapDomainRingHom ℤ π N = (m : ℤ) • 1 := by
        simp [N, hπr, one_def]
      have e := congrArg (mapDomainRingHom ℤ π A * ·) (congrArg (mapDomainRingHom ℤ π) hY)
      have hA : mapDomainRingHom ℤ π A * mapDomainRingHom ℤ π X =
          (m : ℤ) • mapDomainRingHom ℤ π g +
            ((p ^ (M₀ + i) : ℕ) : ℤ) • ((m : ℤ) • mapDomainRingHom ℤ π (W * g)) := by
        rw [map_mul _ (N * u) g, map_mul _ N u, hN, smul_one_mul, smul_mul_assoc, mul_smul_comm,
          ← mul_assoc, ← map_mul, hW, map_add, map_one, map_zsmul, add_mul, one_mul,
          smul_mul_assoc, ← map_mul, smul_add, smul_comm]
      simp only [map_zsmul, mul_smul_comm] at e
      rw [hA] at e
      have e' := congrArg (fun z => z.coeff y) e
      simp only [coeff_add, coeff_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at e'
      rw [show z₀ = _ from eq_sub_of_add_eq e']
      exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left
        (Int.natCast_dvd_natCast.2 (pow_dvd_pow p (Nat.le_add_right M₀ i))) _))
    obtain ⟨j, hj, X', hX', hX'p⟩ : ∃ j < M₀, ∃ X', X = ((p ^ j : ℕ) : ℤ) • X' ∧
        mapRingHom P (Int.castRingHom (ZMod p)) X' ≠ 0 := by
      by_contra! hno
      suffices ∀ j ≤ M₀, ∃ Y, X = ((p ^ j : ℕ) : ℤ) • Y from
        let ⟨Y, hY⟩ := this M₀ le_rfl; hX₀ Y hY
      intro j
      induction j with
      | zero => exact fun _ => ⟨X, by simp⟩
      | succ j ihj =>
        intro hj
        obtain ⟨Y, hY⟩ := ihj (by omega)
        obtain ⟨Y', rfl⟩ := exists_smul_of_dvd (d := p) fun z => by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          simpa using congrArg (fun v => v.coeff z) (hno j (by omega) Y hY)
        exact ⟨Y', by rw [hY, smul_smul, pow_succ]; push_cast; rfl⟩
    have hdiv : X' * mapDomainRingHom ℤ ι a' = ((p ^ (M₀ - j) : ℕ) : ℤ) • (N * W * c) := by
      ext z
      have e := congrArg (fun v => v.coeff z) hX
      simp only [hX', smul_mul_assoc, coeff_smul, Finsupp.smul_apply, smul_eq_mul] at e ⊢
      refine mul_left_cancel₀ (a := ((p ^ i : ℕ) : ℤ) * (p ^ j : ℕ))
        (by simp [hp.ne_zero]) (by rw [mul_assoc, e, ← mul_assoc, show M₀ + i =
          i + j + (M₀ - j) by omega]; push_cast; ring)
    have hmod : mapRingHom P (Int.castRingHom (ZMod p)) X' *
        mapDomainRingHom (ZMod p) ι (mapRingHom R (Int.castRingHom (ZMod p)) a') = 0 := by
      rw [← RingHom.comp_apply (mapDomainRingHom (ZMod p) ι),
        ← mapRingHom_comp_mapDomainRingHom, RingHom.comp_apply, ← map_mul, hdiv]
      ext z
      have h0 : ((p ^ (M₀ - j) : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).2 (dvd_pow_self p (by omega))
      rw [map_zsmul, coeff_smul, Finsupp.smul_apply, coeff_zero, Finsupp.zero_apply, zsmul_eq_mul,
        Int.cast_natCast, h0, zero_mul]
    intro z
    have ha' : mapRingHom R (Int.castRingHom (ZMod p)) a' = 0 :=
      by_contra fun hne => hX'p (eq_zero_of_mul_mapDomain hι hmod hne)
    have hz : (p : ℤ) ∣ a'.coeff z := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa using congrArg (fun v => v.coeff z) ha'
    rw [coeff_smul, Finsupp.smul_apply, smul_eq_mul, pow_succ]
    push_cast
    exact mul_dvd_mul_left _ hz

include hι hR hπr hm hp hq hg in
/-- **The equation of the root has only the zero solution.** -/
theorem eq_zero_and_eq_zero_of_root_equation {n : ℕ} (hpn : p ∣ n) {a : MonoidAlgebra ℤ R}
    {c : MonoidAlgebra ℤ P} (hc : (∑ i ∈ Finset.range m, single (r ^ i) 1) * c = 0)
    (h : q • c + n • (τ * c) = g * mapDomainRingHom ℤ ι a) : a = 0 ∧ c = 0 := by
  obtain ⟨d, rfl⟩ := hpn
  have e : (q • (1 : MonoidAlgebra ℤ P) + (p : ℤ) • ((d : ℤ) • τ)) * c =
      g * mapDomainRingHom ℤ ι a := by
    rw [← h, add_mul, smul_mul_assoc, one_mul, smul_mul_assoc, smul_mul_assoc, smul_smul,
      ← natCast_zsmul, Nat.cast_mul]
  have ha := eq_zero_of_root_equation _ hι hR π hπr hm hp hq hg hc e
  refine ⟨ha, ?_⟩
  rw [ha, map_zero, mul_zero] at e
  ext z
  refine eq_zero_of_forall_pow_dvd hp fun i => ?_
  obtain ⟨u, W, hcomm, hW⟩ := exists_inverse_mod ((d : ℤ) • τ) hp hq i
  have e' : c + ((p ^ i : ℕ) : ℤ) • (W * c) = 0 := by
    rw [← smul_mul_assoc, ← one_mul c, ← mul_assoc, mul_one, ← add_mul, ← hW, hcomm, mul_assoc, e,
      mul_zero]
  have e'' := congrArg (fun v => v.coeff z) e'
  simp only [coeff_add, coeff_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at e''
  exact ⟨-(W * c).coeff z, by linarith⟩

end Manifold3.CyclicSurgery.Tower
