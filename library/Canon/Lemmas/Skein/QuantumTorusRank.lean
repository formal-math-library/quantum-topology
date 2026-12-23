/-
The rank two quantum torus at a root of unity has rank N^2 over its centre.
-/
import Canon.Lemmas.Skein.QuantumTorusRankTwo
import Canon.Lemmas.Skein.TwistedCenter
import Canon.Lemmas.QuantumTorus.Ore
import Canon.Lemmas.RingTheory.RankOverCenter
import Mathlib.Data.Complex.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# The rank two quantum torus at a root of unity: centre and rank over the centre

Let `T` be an algebra over a commutative domain `R` with a basis `e` indexed by `ℤ × ℤ` such that
`e a * e b = q ^ detForm a b • e (a + b)`: a twisted group algebra of `ℤ × ℤ` for the determinant
form, such as the rank two quantum torus `Skein.QuantumTorus R q detForm`.  Let `N` be the order
of `q ^ 2`.

* `Skein.TorusCenter.mem_center_iff`: the centre of `T` consists of the elements supported on
  the multiples of `N`.
* `Skein.TorusCenter.centerBasis`: for `N > 0`, the `N ^ 2` vectors `e (i, j)`, `0 ≤ i, j < N`,
  form a basis of `T` over its centre.
* `Skein.TorusCenter.rankOverCenter_eq`, `Skein.QuantumTorus.rankOverCenter_detForm`: the rank of
  `T` over its centre is `N ^ 2`.
-/

namespace Skein

namespace TorusCenter

variable {R T : Type*} [CommRing R] [Ring T] [Algebra R T]
  (e : Module.Basis (ℤ × ℤ) R T) (q : Rˣ)

/-- In a twisted group algebra of `ℤ × ℤ` for the determinant form, two basis vectors commute up
to the scalar `q ^ (2 * detForm a b)`. -/
theorem basis_mul_comm (hmul : ∀ a b, e a * e b = ((q ^ detForm a b : Rˣ) : R) • e (a + b))
    (a b : ℤ × ℤ) : e a * e b = ((q ^ (2 * detForm a b) : Rˣ) : R) • (e b * e a) := by
  rw [hmul a b, hmul b a, smul_smul, add_comm b a, ← Units.val_mul, ← zpow_add, detForm_swap a b]
  congr 3
  ring

/-- If `(q ^ 2) ^ N = 1`, the basis vectors `e (N • c)` are central. -/
theorem basis_zsmul_mem_center (hmul : ∀ a b, e a * e b = ((q ^ detForm a b : Rˣ) : R) • e (a + b))
    {N : ℕ} (hN : (q ^ 2) ^ N = 1) (c : ℤ × ℤ) : e ((N : ℤ) • c) ∈ Subring.center T := by
  rw [Subring.mem_center_iff]
  intro g
  have key : LinearMap.mulRight R (e ((N : ℤ) • c)) = LinearMap.mulLeft R (e ((N : ℤ) • c)) := by
    apply e.ext
    intro b
    have hd : detForm ((N : ℤ) • c) b = (N : ℤ) * detForm c b := by
      simp only [detForm_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have h1 : q ^ (2 * ((N : ℤ) * detForm c b)) = 1 := by
      rw [← mul_assoc, zpow_mul, zpow_mul, zpow_natCast, zpow_ofNat, hN, one_zpow]
    rw [LinearMap.mulRight_apply, LinearMap.mulLeft_apply, basis_mul_comm e q hmul _ b, hd, h1,
      Units.val_one, one_smul]
  exact congrArg (fun f => f g) key

/-- A central element of a twisted group algebra of `ℤ × ℤ` for the determinant form, over a
domain, is supported on the multiples of the order of `q ^ 2`. -/
theorem dvd_of_repr_ne_zero [IsDomain R]
    (hmul : ∀ a b, e a * e b = ((q ^ detForm a b : Rˣ) : R) • e (a + b)) {x : T}
    (hx : x ∈ Subring.center T) {a : ℤ × ℤ} (ha : e.repr x a ≠ 0) :
    (orderOf (q ^ 2) : ℤ) ∣ a.1 ∧ (orderOf (q ^ 2) : ℤ) ∣ a.2 := by
  have key : ∀ b : ℤ × ℤ, (q ^ 2) ^ detForm a b = 1 := by
    intro b
    have hcomm : x * e b = e b * x := (Subring.mem_center_iff.1 hx (e b)).symm
    have h1 := TwistedCenter.repr_mul_basis e q detForm hmul x b (a + b)
    have h2 := TwistedCenter.repr_basis_mul e q detForm hmul x b (a + b)
    rw [add_sub_cancel_right] at h1 h2
    rw [hcomm, h2] at h1
    have h3 : ((q ^ detForm b a : Rˣ) : R) = ((q ^ detForm a b : Rˣ) : R) :=
      mul_right_cancel₀ ha h1
    have h4 : q ^ detForm b a = q ^ detForm a b := Units.ext h3
    rw [detForm_swap a b] at h4
    rw [← zpow_natCast, ← zpow_mul, Nat.cast_ofNat, two_mul, zpow_add]
    nth_rewrite 1 [← h4]
    rw [← zpow_add, neg_add_cancel, zpow_zero]
  constructor
  · have := key (0, 1)
    rw [detForm_apply] at this
    simp only [mul_one, mul_zero, sub_zero] at this
    exact orderOf_dvd_iff_zpow_eq_one.2 this
  · have := key (1, 0)
    rw [detForm_apply] at this
    simp only [mul_one, mul_zero, zero_sub] at this
    exact (dvd_neg).1 (orderOf_dvd_iff_zpow_eq_one.2 this)

/-- The centre of a twisted group algebra of `ℤ × ℤ` for the determinant form over a domain: an
element is central exactly when its coordinates vanish outside the multiples of the order of
`q ^ 2`. -/
theorem mem_center_iff [IsDomain R]
    (hmul : ∀ a b, e a * e b = ((q ^ detForm a b : Rˣ) : R) • e (a + b)) (x : T) :
    x ∈ Subring.center T ↔ ∀ a : ℤ × ℤ, e.repr x a ≠ 0 →
      (orderOf (q ^ 2) : ℤ) ∣ a.1 ∧ (orderOf (q ^ 2) : ℤ) ∣ a.2 := by
  refine ⟨fun hx a ha => dvd_of_repr_ne_zero e q hmul hx ha, fun h => ?_⟩
  rw [← e.linearCombination_repr x, Finsupp.linearCombination_apply]
  refine Subring.sum_mem _ fun a ha => ?_
  obtain ⟨h1, h2⟩ := h a (Finsupp.mem_support_iff.1 ha)
  have hc : e a ∈ Subring.center T := by
    have := basis_zsmul_mem_center e q hmul (pow_orderOf_eq_one (q ^ 2))
      (a.1 / (orderOf (q ^ 2) : ℤ), a.2 / (orderOf (q ^ 2) : ℤ))
    have ha' : (orderOf (q ^ 2) : ℤ) •
        ((a.1 / (orderOf (q ^ 2) : ℤ), a.2 / (orderOf (q ^ 2) : ℤ)) : ℤ × ℤ) = a :=
      Prod.ext (Int.mul_ediv_cancel' h1) (Int.mul_ediv_cancel' h2)
    rwa [ha'] at this
  show e.repr x a • e a ∈ Subring.center T
  rw [Algebra.smul_def]
  exact Subring.mul_mem _ (Subring.mem_center_iff.2 fun g => (Algebra.commutes _ g).symm) hc

/-- The basis vectors `e (i, j)` with `0 ≤ i, j < N`, `N` the order of `q ^ 2`, are linearly
independent over the centre. -/
theorem linearIndependent_center [IsDomain R]
    (hmul : ∀ a b, e a * e b = ((q ^ detForm a b : Rˣ) : R) • e (a + b)) :
    LinearIndependent (Subring.center T)
      (fun r : Fin (orderOf (q ^ 2)) × Fin (orderOf (q ^ 2)) =>
        e (((r.1 : ℕ) : ℤ), ((r.2 : ℕ) : ℤ))) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg r₀
  have hcoord : ∀ c : ℤ × ℤ, e.repr (g r₀ : T) ((orderOf (q ^ 2) : ℤ) • c) = 0 := by
    intro c
    have h := congrArg (fun y => e.repr y ((orderOf (q ^ 2) : ℤ) • c +
      (((r₀.1 : ℕ) : ℤ), ((r₀.2 : ℕ) : ℤ)))) hg
    simp only [map_sum, map_zero, Finsupp.coe_finsetSum, Finset.sum_apply, Subring.smul_def,
      smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply] at h
    rw [Finset.sum_eq_single r₀] at h
    · rw [TwistedCenter.repr_mul_basis e q detForm hmul, add_sub_cancel_right] at h
      exact (mul_eq_zero.1 h).resolve_left (Units.ne_zero _)
    · intro r _ hr
      rw [TwistedCenter.repr_mul_basis e q detForm hmul]
      by_contra hne
      have hne' := right_ne_zero_of_mul hne
      obtain ⟨d1, d2⟩ := dvd_of_repr_ne_zero e q hmul (g r).2 hne'
      simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.snd_sub,
        Prod.snd_add, Prod.smul_snd] at d1 d2
      have e1 : ((r₀.1 : ℕ) : ℤ) - ((r.1 : ℕ) : ℤ) = 0 := by
        apply Int.eq_zero_of_abs_lt_dvd (m := (orderOf (q ^ 2) : ℤ))
        · have : (orderOf (q ^ 2) : ℤ) * c.1 + ((r₀.1 : ℕ) : ℤ) - ((r.1 : ℕ) : ℤ) =
              (orderOf (q ^ 2) : ℤ) * c.1 + (((r₀.1 : ℕ) : ℤ) - ((r.1 : ℕ) : ℤ)) := by ring
          rw [this] at d1
          exact (dvd_add_right (dvd_mul_right _ _)).1 d1
        · have h1 := r₀.1.2
          have h2 := r.1.2
          rw [abs_lt]
          omega
      have e2 : ((r₀.2 : ℕ) : ℤ) - ((r.2 : ℕ) : ℤ) = 0 := by
        apply Int.eq_zero_of_abs_lt_dvd (m := (orderOf (q ^ 2) : ℤ))
        · have : (orderOf (q ^ 2) : ℤ) * c.2 + ((r₀.2 : ℕ) : ℤ) - ((r.2 : ℕ) : ℤ) =
              (orderOf (q ^ 2) : ℤ) * c.2 + (((r₀.2 : ℕ) : ℤ) - ((r.2 : ℕ) : ℤ)) := by ring
          rw [this] at d2
          exact (dvd_add_right (dvd_mul_right _ _)).1 d2
        · have h1 := r₀.2.2
          have h2 := r.2.2
          rw [abs_lt]
          omega
      apply hr
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
      · omega
      · omega
    · intro h
      exact absurd (Finset.mem_univ _) h
  apply Subtype.ext
  apply e.repr.injective
  ext a
  rw [ZeroMemClass.coe_zero, map_zero, Finsupp.coe_zero, Pi.zero_apply]
  by_contra hne
  obtain ⟨⟨c1, h1⟩, ⟨c2, h2⟩⟩ := dvd_of_repr_ne_zero e q hmul (g r₀).2 hne
  apply hne
  have := hcoord (c1, c2)
  have ha : (orderOf (q ^ 2) : ℤ) • ((c1, c2) : ℤ × ℤ) = a := by
    refine Prod.ext ?_ ?_
    · simp [h1]
    · simp [h2]
  rwa [ha] at this

/-- The basis vectors `e (i, j)` with `0 ≤ i, j < N`, `N > 0` the order of `q ^ 2`, span the
algebra over its centre. -/
theorem span_center_eq_top
    (hmul : ∀ a b, e a * e b = ((q ^ detForm a b : Rˣ) : R) • e (a + b))
    (hN : 0 < orderOf (q ^ 2)) :
    Submodule.span (Subring.center T) (Set.range
      (fun r : Fin (orderOf (q ^ 2)) × Fin (orderOf (q ^ 2)) =>
        e (((r.1 : ℕ) : ℤ), ((r.2 : ℕ) : ℤ)))) = ⊤ := by
  set N := orderOf (q ^ 2) with hNdef
  have hN' : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
  rw [eq_top_iff]
  rintro x -
  -- every multiple of a basis vector lies in the span
  have hterm : ∀ (a : ℤ × ℤ) (s : R), s • e a ∈ Submodule.span (Subring.center T) (Set.range
      (fun r : Fin N × Fin N => e (((r.1 : ℕ) : ℤ), ((r.2 : ℕ) : ℤ)))) := by
    intro a s
    let c : ℤ × ℤ := (a.1 / N, a.2 / N)
    let r : Fin N × Fin N :=
      (⟨(a.1 % N).toNat, by
          have h1 := Int.emod_nonneg a.1 hN'.ne'
          have h2 := Int.emod_lt_of_pos a.1 hN'
          omega⟩,
        ⟨(a.2 % N).toNat, by
          have h1 := Int.emod_nonneg a.2 hN'.ne'
          have h2 := Int.emod_lt_of_pos a.2 hN'
          omega⟩)
    let rr : ℤ × ℤ := (((r.1 : ℕ) : ℤ), ((r.2 : ℕ) : ℤ))
    have ha : (N : ℤ) • c + rr = a := by
      refine Prod.ext ?_ ?_
      · have h1 := Int.emod_nonneg a.1 hN'.ne'
        have h3 := Int.emod_add_mul_ediv a.1 N
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, c, rr, r, Int.toNat_of_nonneg h1]
        linarith
      · have h1 := Int.emod_nonneg a.2 hN'.ne'
        have h3 := Int.emod_add_mul_ediv a.2 N
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, c, rr, r, Int.toNat_of_nonneg h1]
        linarith
    let z : Subring.center T :=
      ⟨algebraMap R T (s * ((q ^ (-detForm ((N : ℤ) • c) rr) : Rˣ) : R)) * e ((N : ℤ) • c),
        Subring.mul_mem _ (Subring.mem_center_iff.2 fun g => (Algebra.commutes _ g).symm)
          (basis_zsmul_mem_center e q hmul (pow_orderOf_eq_one (q ^ 2)) c)⟩
    have hz : s • e a = z • e rr := by
      rw [Subring.smul_def, smul_eq_mul]
      show s • e a = algebraMap R T (s * ((q ^ (-detForm ((N : ℤ) • c) rr) : Rˣ) : R)) *
        e ((N : ℤ) • c) * e rr
      rw [mul_assoc, hmul, ha, ← Algebra.smul_def, smul_smul, mul_assoc, ← Units.val_mul,
        ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, mul_one]
    rw [hz]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  rw [← e.linearCombination_repr x, Finsupp.linearCombination_apply]
  exact Submodule.sum_mem _ fun a _ => hterm a _

/-- For `N > 0` the order of `q ^ 2`, the basis vectors `e (i, j)`, `0 ≤ i, j < N`, form a basis
of a twisted group algebra of `ℤ × ℤ` for the determinant form over its centre. -/
noncomputable def centerBasis [IsDomain R]
    (hmul : ∀ a b, e a * e b = ((q ^ detForm a b : Rˣ) : R) • e (a + b))
    (hN : 0 < orderOf (q ^ 2)) :
    Module.Basis (Fin (orderOf (q ^ 2)) × Fin (orderOf (q ^ 2))) (Subring.center T) T :=
  Module.Basis.mk (linearIndependent_center e q hmul) (span_center_eq_top e q hmul hN).ge

/-- The centre of a twisted group algebra of `ℤ × ℤ` for the determinant form, over a domain, is
a domain. -/
theorem isDomain_center [IsDomain R]
    (hmul : ∀ a b, e a * e b = ((q ^ detForm a b : Rˣ) : R) • e (a + b)) :
    IsDomain (Subring.center T) := by
  have hnzd : NoZeroDivisors T :=
    TwistedBasis.noZeroDivisors e (fun a b => ((q ^ detForm a b : Rˣ) : R)) hmul
      (fun a b => Units.ne_zero _)
  have hnt : Nontrivial T := ⟨⟨e 0, 0, e.ne_zero 0⟩⟩
  exact NoZeroDivisors.to_isDomain _

/-- For `N > 0` the order of `q ^ 2`, a twisted group algebra of `ℤ × ℤ` for the determinant
form over a domain has rank `N ^ 2` as a module over its centre. -/
theorem rank_center [IsDomain R]
    (hmul : ∀ a b, e a * e b = ((q ^ detForm a b : Rˣ) : R) • e (a + b))
    (hN : 0 < orderOf (q ^ 2)) :
    Module.rank (Subring.center T) T = ((orderOf (q ^ 2) ^ 2 : ℕ) : Cardinal) := by
  have := isDomain_center e q hmul
  rw [rank_eq_card_basis (centerBasis e q hmul hN), Fintype.card_prod, Fintype.card_fin]
  congr 1
  ring

/-- **Rank over the centre of the rank two quantum torus at a root of unity.**  For `N > 0` the
order of `q ^ 2`, a twisted group algebra of `ℤ × ℤ` for the determinant form over a domain has
rank `N ^ 2` over its centre. -/
theorem rankOverCenter_eq [IsDomain R]
    (hmul : ∀ a b, e a * e b = ((q ^ detForm a b : Rˣ) : R) • e (a + b))
    (hN : 0 < orderOf (q ^ 2)) :
    Ring.rankOverCenterB T = ((orderOf (q ^ 2) ^ 2 : ℕ) : Cardinal) := by
  rw [Ring.rankOverCenter_eq_rank_center, rank_center e q hmul hN]

end TorusCenter

/-- The rank two quantum torus over a domain, at a parameter `q` whose square has finite order
`N`, has rank `N ^ 2` over its centre. -/
theorem QuantumTorus.rankOverCenter_detForm {R : Type*} [CommRing R] [IsDomain R] (q : Rˣ)
    (hN : 0 < orderOf (q ^ 2)) :
    Ring.rankOverCenterB (QuantumTorus R q detForm) = ((orderOf (q ^ 2) ^ 2 : ℕ) : Cardinal) :=
  TorusCenter.rankOverCenter_eq (QuantumTorus.basis q detForm) q
    (fun a b => by simp only [QuantumTorus.basis_apply, QuantumTorus.e_mul_e]) hN

/-- At `q ^ 2 = 1` the rank two quantum torus over a domain has rank one over its centre: it is
commutative. -/
theorem QuantumTorus.rankOverCenter_detForm_of_sq_eq_one {R : Type*} [CommRing R] [IsDomain R]
    (q : Rˣ) (hq : q ^ 2 = 1) : Ring.rankOverCenterB (QuantumTorus R q detForm) = 1 := by
  have h1 : orderOf (q ^ 2) = 1 := by rw [hq, orderOf_one]
  rw [QuantumTorus.rankOverCenter_detForm q (by rw [h1]; exact one_pos), h1]
  simp

/-- At `q ^ 2 = -1 ≠ 1` the rank two quantum torus over a domain has rank four over its
centre. -/
theorem QuantumTorus.rankOverCenter_detForm_of_sq_eq_neg_one {R : Type*} [CommRing R]
    [IsDomain R] (q : Rˣ) (hq : q ^ 2 = -1) (hne : (-1 : Rˣ) ≠ 1) :
    Ring.rankOverCenterB (QuantumTorus R q detForm) = 4 := by
  have h1 : orderOf (q ^ 2) = 2 := by
    rw [hq]
    exact orderOf_eq_prime (by simp) hne
  rw [QuantumTorus.rankOverCenter_detForm q (by rw [h1]; exact two_pos), h1]
  norm_num

/-- Over the complex numbers, the rank two quantum torus at `q = i` has rank four over its
centre. -/
theorem QuantumTorus.rankOverCenter_detForm_complex_I :
    Ring.rankOverCenterB (QuantumTorus ℂ (Units.mk0 Complex.I Complex.I_ne_zero) detForm) = 4 := by
  refine QuantumTorus.rankOverCenter_detForm_of_sq_eq_neg_one _ (Units.ext ?_) ?_
  · simp
  · intro h
    have := congrArg Units.val h
    norm_num at this

end Skein
