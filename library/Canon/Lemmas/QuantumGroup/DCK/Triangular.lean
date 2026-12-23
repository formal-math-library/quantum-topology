/-
Generation of the specialised form by triangular steps for the derivation of `E_i ^ l`.
-/
import Canon.Lemmas.QuantumGroup.DCK.BracketNeg
import Canon.Lemmas.QuantumGroup.DCK.BracketRankOne
import Canon.Lemmas.QuantumGroup.DCK.Central
import Canon.Lemmas.QuantumGroup.PowerCenter

/-!
# Triangularity of the derivations of `E_i ^ l` and `F_i ^ l`

Let `D` be the derivation `{E_i ^ l, ·}` of `U_ζ`.  It kills `E_i` and the `F_j`, `j ≠ i`, is a
multiple of `E_i ^ l` on each `K_μ`, and takes `F_i` to combinations of the `E_i ^ (l-1) K_μ`.  It
takes the iterated twisted commutators of `E_i` on `E_j` to multiples of themselves by `E_i ^ l`
plus combinations of the further ones, of which only finitely many are nonzero.  Hence a subalgebra
of `U_ζ` closed under the step `D x - a E_i ^ l x ∈ S ⇒ x ∈ S` is all of `U_ζ`.

## Main results

* `Uq.eq_top_of_step_E`, `Uq.eq_top_of_step_F`: that statement and the one for `F_i`.
-/

noncomputable section

namespace QuantumGroup

section Twist

variable {k B : Type*} [Field k] [Ring B] [Algebra k B]

/-- The span of the `z u * x ^ m` with `t ≤ u` and `u + m = d`. -/
def twistSpan (x : B) (z : ℕ → B) (t d : ℕ) : Submodule k B :=
  Submodule.span k {y | ∃ u m : ℕ, t ≤ u ∧ u + m = d ∧ y = z u * x ^ m}

/-- A monomial of the span. -/
theorem mul_pow_mem_twistSpan (x : B) (z : ℕ → B) {t d u m : ℕ} (hu : t ≤ u) (hd : u + m = d) :
    z u * x ^ m ∈ (twistSpan x z t d : Submodule k B) :=
  Submodule.subset_span ⟨u, m, hu, hd, rfl⟩

/-- **The triangular step along twisted commutators.** -/
theorem mem_of_twist (δ : B →ₗ[k] B) (hmul : ∀ a b, δ (a * b) = δ a * b + a * δ b) {x : B}
    (hx : δ x = 0) {l : ℕ} (S : Subalgebra k B)
    (hstep : ∀ (a : k) (y : B), δ y - a • (x ^ l * y) ∈ S → y ∈ S) (c : ℕ → k) (z : ℕ → B)
    (hz : ∀ t, z (t + 1) = x * z t - c t • (z t * x)) {n : ℕ} (hn : z n = 0)
    (hcomm : ∀ b, x ^ l * b = b * x ^ l)
    (hbase : δ (z 0) ∈ Submodule.span k {y | ∃ a b : ℕ, a + b = l ∧ y = x ^ a * z 0 * x ^ b}) :
    z 0 ∈ S := by
  have hxS : x ∈ S := hstep 0 x (by rw [hx, zero_smul, sub_zero]; exact zero_mem S)
  have hvan : ∀ t, n ≤ t → z t = 0 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact hn
    | succ t _ ih => rw [hz, ih, mul_zero, zero_mul, smul_zero, sub_zero]
  -- moving `x` to the right
  have hleft : ∀ (d : ℕ) y, y ∈ (twistSpan x z 0 d : Submodule k B) →
      x * y ∈ (twistSpan x z 0 (d + 1) : Submodule k B) := by
    intro d y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨u, m, -, hd, rfl⟩ := hy
      have e : x * (z u * x ^ m) = z (u + 1) * x ^ m + c u • (z u * x ^ (m + 1)) := by
        rw [hz, sub_mul, smul_mul_assoc, pow_succ', mul_assoc, mul_assoc]
        abel
      rw [e]
      exact add_mem (mul_pow_mem_twistSpan x z (Nat.zero_le _) (by omega))
        (Submodule.smul_mem _ _ (mul_pow_mem_twistSpan x z (Nat.zero_le _) (by omega)))
    | zero => rw [mul_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
    | smul r a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha
  have hmono : ∀ a b : ℕ, x ^ a * z 0 * x ^ b ∈ (twistSpan x z 0 (a + b) : Submodule k B) := by
    intro a b
    induction a with
    | zero =>
      rw [pow_zero, one_mul]
      exact mul_pow_mem_twistSpan x z le_rfl rfl
    | succ a ih =>
      rw [pow_succ', mul_assoc, mul_assoc, ← mul_assoc (x ^ a), Nat.add_right_comm]
      exact hleft _ _ ih
  have hδ : ∀ t, δ (z t) ∈ (twistSpan x z t (t + l) : Submodule k B) := by
    intro t
    induction t with
    | zero =>
      rw [Nat.zero_add]
      refine Submodule.span_le.mpr ?_ hbase
      rintro _ ⟨a, b, hab, rfl⟩
      exact hab ▸ hmono a b
    | succ t ih =>
      have e : δ (z (t + 1)) = x * δ (z t) - c t • (δ (z t) * x) := by
        rw [hz, map_sub, map_smul, hmul, hmul, hx, zero_mul, mul_zero, zero_add, add_zero]
      rw [e]
      generalize δ (z t) = y at ih
      induction ih using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨u, m, hu, hd, rfl⟩ := hy
        have e' : x * (z u * x ^ m) - c t • (z u * x ^ m * x) =
            z (u + 1) * x ^ m + (c u - c t) • (z u * x ^ (m + 1)) := by
          rw [hz, sub_mul, smul_mul_assoc, sub_smul, mul_assoc (z u) x, ← pow_succ',
            mul_assoc (z u) (x ^ m), ← pow_succ, mul_assoc x]
          abel
        rw [e']
        refine add_mem (mul_pow_mem_twistSpan x z (by omega) (by omega)) ?_
        rcases eq_or_lt_of_le hu with rfl | hlt
        · rw [sub_self, zero_smul]; exact zero_mem _
        · exact Submodule.smul_mem _ _ (mul_pow_mem_twistSpan x z hlt (by omega))
      | zero => rw [mul_zero, zero_mul, smul_zero, sub_zero]; exact zero_mem _
      | add a b _ _ ha hb =>
        rw [mul_add, add_mul, smul_add, add_sub_add_comm]
        exact add_mem ha hb
      | smul r a _ ha =>
        rw [mul_smul_comm, smul_mul_assoc, smul_comm, ← smul_sub]
        exact Submodule.smul_mem _ _ ha
  suffices h : ∀ j t, n ≤ j + t → z t ∈ S from h n 0 le_rfl
  intro j
  induction j with
  | zero => intro t ht; rw [hvan t (by omega)]; exact zero_mem S
  | succ j ih =>
    intro t ht
    have hspan : ∀ y ∈ (twistSpan x z t (t + l) : Submodule k B),
        ∃ a : k, y - a • (x ^ l * z t) ∈ S := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨u, m, hu, hd, rfl⟩ := hy
        rcases eq_or_lt_of_le hu with rfl | hlt
        · refine ⟨1, ?_⟩
          rw [show m = l by omega, one_smul, hcomm, sub_self]
          exact zero_mem S
        · refine ⟨0, ?_⟩
          rw [zero_smul, sub_zero]
          exact mul_mem (ih u (by omega)) (pow_mem hxS m)
      | zero => exact ⟨0, by rw [zero_smul, sub_zero]; exact zero_mem S⟩
      | add p q _ _ hp hq =>
        obtain ⟨a, ha⟩ := hp
        obtain ⟨b, hb⟩ := hq
        refine ⟨a + b, ?_⟩
        rw [add_smul, add_sub_add_comm]
        exact add_mem ha hb
      | smul r p _ hp =>
        obtain ⟨a, ha⟩ := hp
        refine ⟨r * a, ?_⟩
        rw [mul_smul, ← smul_sub]
        exact S.smul_mem ha r
    obtain ⟨a, ha⟩ := hspan _ (hδ t)
    exact hstep a _ ha

end Twist

namespace Uq

variable {I : Type*} {k : Type*} [Field k] {C : CartanDatum I} {ζ : kˣ}

/-- A regular function that vanishes at `ζ` is a multiple of `v - ζ`. -/
theorem exists_eq_paramSub_mul {r : regularAt k (ζ : k)} (h : evalAt k (ζ : k) r = 0) :
    ∃ s : regularAt k (ζ : k), (r : RatFunc k) = paramSub ζ * (s : RatFunc k) := by
  have hden : (r : RatFunc k).denom.eval (ζ : k) ≠ 0 := mem_regularAt.mp r.2
  have hnum : (r : RatFunc k).num.eval (ζ : k) = 0 := by
    have h' : (r : RatFunc k).eval (RingHom.id k) (ζ : k) = 0 := h
    rw [RatFunc.eval, Polynomial.eval₂_id, Polynomial.eval₂_id, div_eq_zero_iff] at h'
    exact h'.resolve_right hden
  obtain ⟨p, hp⟩ := Polynomial.dvd_iff_isRoot.mpr hnum
  refine ⟨⟨_, div_mem_regularAt p hden⟩, ?_⟩
  conv_lhs => rw [← RatFunc.num_div_denom (r : RatFunc k), hp]
  rw [map_mul, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, mul_div_assoc]

/-- The divided commutator is spanned by the classes of elements in terms of which the commutator
is written with coefficients vanishing at `ζ`. -/
theorem dckPoisson_mem_span {α : Type*} (s : Finset α) (r : α → regularAt k (ζ : k))
    (f : α → dckLocalForm k C ζ) {x y : dckLocalForm k C ζ}
    (h0 : ∀ a ∈ s, evalAt k (ζ : k) (r a) = 0)
    (h : (x : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) * y - y * x =
      ∑ a ∈ s, (r a : RatFunc k) •
        (f a : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C))) :
    dckPoisson x y ∈ Submodule.span k ((fun a => dckLocalMk k C ζ (f a)) '' s) := by
  have hex : ∀ a, ∃ t : regularAt k (ζ : k), a ∈ s → (r a : RatFunc k) = paramSub ζ * t :=
    fun a => by
      by_cases ha : a ∈ s
      · obtain ⟨t, ht⟩ := exists_eq_paramSub_mul (h0 a ha)
        exact ⟨t, fun _ => ht⟩
      · exact ⟨0, fun h => absurd h ha⟩
  choose t ht using hex
  obtain ⟨z, hz, hz'⟩ := exists_sum_eq_paramSub_smul s _
    (fun a => evalAt k (ζ : k) (t a) • dckLocalMk k C ζ (f a)) fun a ha =>
      ⟨localSMul (t a) (f a), by rw [coe_localSMul, smul_smul, ← ht a ha],
        dckLocalMk_localSMul _ _⟩
  rw [dckPoisson_eq (h.trans hz), hz']
  exact Submodule.sum_mem _ fun a ha =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, rfl⟩)

variable [Fintype I] [DecidableEq I] [CharZero k] {l : ℕ} (hC : C.IsFiniteType) (hl : 1 < l)
  (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i)) (hζ : IsPrimitiveRoot (ζ : k) l)
include hC hl hodd hd hζ

omit [Fintype I] [DecidableEq I] [CharZero k] hC in
/-- The divided commutator of `E_i ^ l` with `E_j` is spanned by the `E_i ^ a E_j E_i ^ b`,
`a + b = l`. -/
theorem dckPoisson_E_pow_E_mem_span {i j : I} (hij : i ≠ j) (hn : C.serreExp i j ≤ l) :
    dckPoisson (localE C ζ i ^ l) (localE C ζ j) ∈
      Submodule.span k {y | ∃ a b : ℕ, a + b = l ∧
        y = deConciniKacSpecialization.E k C ζ i ^ a *
          deConciniKacSpecialization.E k C ζ j *
          deConciniKacSpecialization.E k C ζ i ^ b} := by
  set n := C.serreExp i j
  set w : (regularAt k (ζ : k))ˣ := regularAtParameter ζ ^ C.d i with hw
  obtain ⟨hι, hev⟩ := map_regularAtParameter_pow (k := k) ζ (C.d i)
  rw [← hw] at hι hev
  let co : ℕ → regularAt k (ζ : k) := fun s =>
    (-1) ^ s * ((w ^ ((s : ℤ) * ((l : ℤ) - 1 + (1 - (n : ℤ)))) : (regularAt k (ζ : k))ˣ) :
      regularAt k (ζ : k)) * qBinomial w l s
  let r : ℕ → regularAt k (ζ : k) := fun s =>
    (if s = 0 then 1 else 0) - (if s = l then 1 else 0) - co s
  have hco : ∀ s, (co s : RatFunc k) = (-1) ^ s *
      ((genericParameter k ^ C.d i) ^ ((s : ℤ) * ((l : ℤ) - 1 + (1 - (n : ℤ)))) :
        (RatFunc k)ˣ) * qBinomial (genericParameter k ^ C.d i) l s := fun s => by
    rw [← hι, ← map_qBinomial, ← map_zpow, Units.coe_map]
    simp [co]
  have hco' : ∀ s, evalAt k (ζ : k) (co s) = (-1) ^ s *
      ((ζ ^ C.d i) ^ ((s : ℤ) * ((l : ℤ) - 1 + (1 - (n : ℤ)))) : kˣ) *
        qBinomial (ζ ^ C.d i) l s := fun s => by
    rw [← hev, map_mul, map_mul, map_pow, map_neg, map_one, ← map_qBinomial, ← map_zpow]
    rfl
  have h0 : ∀ s ∈ Finset.range (l + 1), evalAt k (ζ : k) (r s) = 0 := by
    intro s hs
    rcases eq_or_ne s 0 with rfl | hs0
    · have h0l : ¬(0 : ℕ) = l := by omega
      simp only [r, co, if_true, if_neg h0l, sub_zero, pow_zero, Nat.cast_zero, zero_mul,
        zpow_zero, Units.val_one, one_mul, qBinomial_zero_right, sub_self, map_zero]
    rcases eq_or_ne s l with rfl | hsl
    · simp only [r, if_neg hs0, if_true, map_sub, map_neg, map_one, zero_sub, hco',
        qBinomial_self, mul_one, hodd.neg_one_pow]
      rw [zpow_mul, zpow_natCast, pow_d_pow_eq_one hζ i, one_zpow, Units.val_one]
      ring
    · simp only [r, if_neg hs0, if_neg hsl, sub_zero, zero_sub, map_neg, hco']
      rw [qBinomial_self_eq_zero _ (fun m => pow_d_two_mul_ne_one hodd hd hζ i) hl
        (pow_d_pow_eq_one hζ i) (Nat.pos_of_ne_zero hs0)
        (lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)) hsl), mul_zero, neg_zero]
  set E' := E (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) i with hE'
  set Z' := E (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) j with hZ'
  have hser : ∑ s ∈ Finset.range (l + 1), (co s : RatFunc k) • (E' ^ (l - s) * Z' * E' ^ s) = 0 := by
    have h := qSerre_E (k := RatFunc k) (q := genericParameter k) (R := RootDatum.rootLattice C)
      hij
    rw [qSerre_eq_twAd] at h
    have h2 := twAd_serreTwists_eq_zero_of_le _ _ hn h
    rw [twAd_serreTwists_eq_sum] at h2
    rw [← h2]
    exact Finset.sum_congr rfl fun s _ => by rw [hco]
  refine Submodule.span_mono ?_ (dckPoisson_mem_span (Finset.range (l + 1)) r
    (fun s => localE C ζ i ^ (l - s) * localE C ζ j * localE C ζ i ^ s) h0 ?_)
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨l - s, s, by have := Finset.mem_range.mp hs; omega,
      by simp only [map_mul, map_pow, dckLocalMk_localE]⟩
  · simp only [SubmonoidClass.coe_pow, MulMemClass.coe_mul, coe_localE, ← hE', ← hZ']
    simp only [r, AddSubgroupClass.coe_sub, sub_smul, Finset.sum_sub_distrib, hser, sub_zero]
    rw [Finset.sum_eq_single 0 (fun s _ hs => by rw [if_neg hs, ZeroMemClass.coe_zero, zero_smul])
        (by simp),
      Finset.sum_eq_single l (fun s _ hs => by rw [if_neg hs, ZeroMemClass.coe_zero, zero_smul])
        (by simp)]
    simp

omit [Fintype I] [DecidableEq I] [CharZero k] hC in
/-- The divided commutator of `E_i ^ l` with `F_i` is spanned by the `E_i ^ (l-1) K_μ`. -/
theorem dckPoisson_E_pow_F_mem_span (hgood : IsGoodValue C ζ) (i : I) :
    dckPoisson (localE C ζ i ^ l) (localF C ζ i) ∈
      Submodule.span k {y | ∃ μ : I →₀ ℤ,
        y = deConciniKacSpecialization.E k C ζ i ^ (l - 1) *
          deConciniKacSpecialization.K k C ζ μ} := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  set w : (regularAt k (ζ : k))ˣ := regularAtParameter ζ ^ C.d i with hw
  obtain ⟨hι, hev⟩ := map_regularAtParameter_pow (k := k) ζ (C.d i)
  rw [← hw] at hι hev
  obtain ⟨a, ha, -⟩ := exists_regularAt_inv_sub_inv hgood i
  let g : Bool → regularAt k (ζ : k) := fun b =>
    ∑ t ∈ Finset.range (m + 1),
      ((if b then (w ^ 2) else (w ^ 2)⁻¹ : (regularAt k (ζ : k))ˣ) : regularAt k (ζ : k)) ^ t
  let r : Bool → regularAt k (ζ : k) := fun b => if b then a * g b else -(a * g b)
  have hp : (RootDatum.rootLattice C).pairing i ((RootDatum.rootLattice C).root i) =
      (C.d i : ℤ) * 2 := by
    rw [(RootDatum.rootLattice C).pairing_root, C.cartan_diag]
  set V : (RatFunc k)ˣ := genericParameter k ^ C.d i
  set E' := E (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) i with hE'
  set F' := F (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) i with hF'
  set K₁ := K (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)
    ((RootDatum.rootLattice C).root i) with hK₁
  set K₂ := K (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)
    (-(RootDatum.rootLattice C).root i) with hK₂
  have hef : F' * E' = E' * F' + ((V : RatFunc k) - ((V⁻¹ : (RatFunc k)ˣ) : RatFunc k))⁻¹ •
      (K₂ - K₁) := by
    rw [hE', hF', hK₁, hK₂, ← neg_sub (K _ _ _ ((RootDatum.rootLattice C).root i)), smul_neg,
      ← E_mul_F_sub i]
    abel
  have h := mul_pow_succ_of_commutator hef (K_mul_E _ i) (K_mul_E _ i) m
  have e1 : ∀ b : Bool, ((genericParameter k ^ (RootDatum.rootLattice C).pairing i
      (if b then (RootDatum.rootLattice C).root i else -(RootDatum.rootLattice C).root i) :
        (RatFunc k)ˣ) : RatFunc k) =
      ((if b then (w ^ 2) else (w ^ 2)⁻¹ : (regularAt k (ζ : k))ˣ) : regularAt k (ζ : k)) := by
    intro b
    have hsq : ((V ^ 2 : (RatFunc k)ˣ) : RatFunc k) =
        ((w ^ 2 : (regularAt k (ζ : k))ˣ) : regularAt k (ζ : k)) ∧
        (((V ^ 2)⁻¹ : (RatFunc k)ˣ) : RatFunc k) =
        (((w ^ 2)⁻¹ : (regularAt k (ζ : k))ˣ) : regularAt k (ζ : k)) := by
      rw [← hι, ← map_pow, ← map_inv]
      exact ⟨rfl, rfl⟩
    cases b
    · simp only [Bool.false_eq_true, if_false, map_neg, hp, zpow_neg, zpow_natCast_mul_two]
      exact hsq.2
    · simp only [if_true, hp, zpow_natCast_mul_two]
      exact hsq.1
  refine Submodule.span_mono ?_ (dckPoisson_mem_span Finset.univ r
    (fun b : Bool => localE C ζ i ^ m * localK C ζ
      (if b then (RootDatum.rootLattice C).root i else -(RootDatum.rootLattice C).root i))
    (fun b _ => ?_) ?_)
  · rintro _ ⟨b, -, rfl⟩
    exact ⟨if b = true then (RootDatum.rootLattice C).root i else -(RootDatum.rootLattice C).root i,
      by simp only [map_mul, map_pow, dckLocalMk_localE, dckLocalMk_localK, Nat.add_sub_cancel]⟩
  · have hg : evalAt k (ζ : k) (g b) = 0 := by
      rw [map_sum]
      simp only [map_pow]
      refine geom_sum_eq_zero_of_pow_eq_one ?_ ?_
      · rw [← map_pow, ← Units.val_pow_eq_pow_val]
        have : evalAt k (ζ : k) (((if b then w ^ 2 else (w ^ 2)⁻¹) ^ (m + 1) :
            (regularAt k (ζ : k))ˣ) : regularAt k (ζ : k)) =
            (((if b then (ζ ^ C.d i) ^ 2 else ((ζ ^ C.d i) ^ 2)⁻¹) ^ (m + 1) : kˣ) : k) := by
          rw [← hev, ← map_pow, ← map_inv]
          cases b <;> simp
        have h2 : ((ζ ^ C.d i) ^ 2) ^ (m + 1) = 1 := by
          rw [pow_right_comm, pow_d_pow_eq_one hζ i, one_pow]
        rw [this, show (if b then (ζ ^ C.d i) ^ 2 else ((ζ ^ C.d i) ^ 2)⁻¹) ^ (m + 1) = 1 from by
          cases b <;> simp only [if_true, Bool.false_eq_true, if_false, inv_pow, h2, inv_one],
          Units.val_one]
      · have hne := pow_d_two_mul_ne_one (C := C) hodd hd hζ i one_pos hl
        rw [mul_one] at hne
        intro h1
        refine hne ?_
        have h2 : ((if b then (ζ ^ C.d i) ^ 2 else ((ζ ^ C.d i) ^ 2)⁻¹ : kˣ) : k) = 1 := by
          rw [← h1, ← hev, ← map_pow, ← map_inv]
          cases b <;> rfl
        cases b
        · exact inv_eq_one.mp (Units.ext h2)
        · exact Units.ext h2
    cases b <;> simp [r, hg]
  · simp only [Fintype.sum_bool, SubmonoidClass.coe_pow, MulMemClass.coe_mul, coe_localE,
      coe_localF, coe_localK, ← hE', ← hF', r, if_true, Bool.false_eq_true, if_false,
      NegMemClass.coe_neg, AddSubmonoidClass.coe_finsetSum, g, ha]
    rw [h, show ((genericParameter k ^ (RootDatum.rootLattice C).pairing i
        (-(RootDatum.rootLattice C).root i) : (RatFunc k)ˣ) : RatFunc k) = _ from e1 false,
      show ((genericParameter k ^ (RootDatum.rootLattice C).pairing i
        ((RootDatum.rootLattice C).root i) : (RatFunc k)ˣ) : RatFunc k) = _ from e1 true]
    simp only [if_true, Bool.false_eq_true, if_false, ← hK₁, ← hK₂, Units.val_inv_eq_inv_val,
      mul_sub, mul_smul_comm, smul_sub, smul_smul, neg_smul]
    abel

omit [CharZero k] in
/-- **A subalgebra closed under the triangular step of `{E_i ^ l, ·}` is everything.** -/
theorem eq_top_of_step_E (i : I)
    (hx : dckLocalMk k C ζ (localE C ζ i ^ l) ∈ Subalgebra.center k
      (deConciniKacSpecialization k C ζ))
    (S : Subalgebra k (deConciniKacSpecialization k C ζ))
    (hstep : ∀ (a : k) y, dckAd (localE C ζ i ^ l) hx y -
      a • (deConciniKacSpecialization.E k C ζ i ^ l * y) ∈ S → y ∈ S) :
    S = ⊤ := by
  have hgood := isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ
  set E₁ := deConciniKacSpecialization.E k C ζ with hE₁
  have hzero : ∀ y : dckLocalForm k C ζ,
      Commute ((localE C ζ i : dckLocalForm k C ζ) : Uq (RatFunc k) (genericParameter k)
        (RootDatum.rootLattice C)) y →
      dckAd (localE C ζ i ^ l) hx (dckLocalMk k C ζ y) = 0 := fun y hy => by
    rw [dckAd_mk, ← map_zero (dckLocalMk k C ζ)]
    refine dckPoisson_eq ?_
    rw [SubmonoidClass.coe_pow, (hy.pow_left l).eq, sub_self, ZeroMemClass.coe_zero, smul_zero]
  have hcenter : ∀ b, E₁ i ^ l * b = b * E₁ i ^ l := fun b => by
    have := (Subalgebra.mem_center_iff.1 hx b).symm
    rwa [map_pow, dckLocalMk_localE] at this
  have hDi : dckAd (localE C ζ i ^ l) hx (E₁ i) = 0 := by
    rw [hE₁, ← dckLocalMk_localE]
    exact hzero _ (Commute.refl _)
  have hEi : E₁ i ∈ S := hstep 0 _ (by rw [hDi, zero_smul, sub_zero]; exact zero_mem S)
  have hK : ∀ μ, deConciniKacSpecialization.K k C ζ μ ∈ S := fun μ => by
    refine hstep _ _ (?_ : dckAd _ _ _ - (-(((l : ℤ) * (RootDatum.rootLattice C).pairing i μ : ℤ)
      : k) * ((ζ⁻¹ : kˣ) : k)) • _ ∈ S)
    rw [← dckLocalMk_localK, dckAd_mk, dckPoisson_E_pow_K i l μ (by
      rw [zpow_mul, zpow_natCast, (IsPrimitiveRoot.coe_units_iff.1 hζ).pow_eq_one, one_zpow]),
      dckLocalMk_localK, hE₁, sub_self]
    exact zero_mem S
  have hE : ∀ j, E₁ j ∈ S := fun j => by
    rcases eq_or_ne i j with rfl | hij
    · exact hEi
    set n := C.serreExp i j
    set v : kˣ := ζ ^ C.d i
    let z : ℕ → deConciniKacSpecialization k C ζ := fun t =>
      twAd (E₁ i) (serreTwists ((v ^ (1 - (n : ℤ)) : kˣ) : k) ((v ^ (2 : ℤ) : kˣ) : k) t) (E₁ j)
    refine mem_of_twist (dckAd (localE C ζ i ^ l) hx) (dckAd_mul hx) hDi S hstep
      (fun t => ((v ^ (1 - (n : ℤ)) : kˣ) : k) * ((v ^ (2 : ℤ) : kˣ) : k) ^ t) z
      (fun t => rfl) (n := n) ?_ hcenter ?_
    · show twAd _ _ _ = 0
      rw [← qSerre_eq_twAd, hE₁, ← specHom_E hgood i, ← specHom_E hgood j, ← map_qSerre,
        qSerre_E hij, map_zero]
    · show dckAd _ hx (E₁ j) ∈ Submodule.span k {y | ∃ a b : ℕ, a + b = l ∧
        y = E₁ i ^ a * E₁ j * E₁ i ^ b}
      rw [hE₁, ← dckLocalMk_localE (i := j), dckAd_mk]
      simp only [dckLocalMk_localE]
      exact dckPoisson_E_pow_E_mem_span hl hodd hd hζ hij
        (serreExp_le_of_coprime hC hl hodd hd hij)
  have hF : ∀ j, deConciniKacSpecialization.F k C ζ j ∈ S := fun j => by
    refine hstep 0 _ ?_
    rw [zero_smul, sub_zero, ← dckLocalMk_localF]
    rcases eq_or_ne i j with rfl | hij
    · rw [dckAd_mk]
      refine Submodule.span_le (p := S.toSubmodule).mpr ?_
        (dckPoisson_E_pow_F_mem_span hl hodd hd hζ hgood i)
      rintro _ ⟨μ, rfl⟩
      exact (mul_mem (pow_mem hEi _) (hK μ) : _ ∈ S)
    · rw [hzero _ (by rw [coe_localE, coe_localF]; exact E_mul_F_comm hij)]
      exact zero_mem S
  refine eq_top_iff.mpr fun u _ => ?_
  obtain ⟨x, rfl⟩ := specHom_surjective hgood u
  clear * - hE hF hK
  induction x using Uq.induction_on with
  | algebraMap r => rw [AlgHom.commutes]; exact S.algebraMap_mem r
  | E j => rw [specHom_E]; exact hE j
  | F j => rw [specHom_F]; exact hF j
  | K μ => rw [specHom_K]; exact hK μ
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul p q hp hq => rw [map_mul]; exact mul_mem hp hq

omit [CharZero k] in
/-- **A subalgebra closed under the triangular step of `{F_i ^ l, ·}` is everything.** -/
theorem eq_top_of_step_F (i : I)
    (hx : dckLocalMk k C ζ (localF C ζ i ^ l) ∈ Subalgebra.center k
      (deConciniKacSpecialization k C ζ))
    (S : Subalgebra k (deConciniKacSpecialization k C ζ))
    (hstep : ∀ (a : k) y, dckAd (localF C ζ i ^ l) hx y -
      a • (deConciniKacSpecialization.F k C ζ i ^ l * y) ∈ S → y ∈ S) :
    S = ⊤ := by
  have hinv : ∀ u, chevalleySpec k C ζ (chevalleySpec k C ζ u) = u :=
    DFunLike.congr_fun chevalleySpec_comp_self
  have hE : dckLocalMk k C ζ (localE C ζ i ^ l) ∈ Subalgebra.center k
      (deConciniKacSpecialization k C ζ) := by
    have h := chevalleySpec_mem_center hx
    rwa [map_pow, dckLocalMk_localF, map_pow, chevalleySpec_F, ← dckLocalMk_localE,
      ← map_pow] at h
  have htop := eq_top_of_step_E hC hl hodd hd hζ i hE (S.comap (chevalleySpec k C ζ)) fun a y hy => by
    refine hstep a _ ?_
    rw [Subalgebra.mem_comap, map_sub, map_smul, map_mul, map_pow, chevalleySpec_E,
      chevalleySpec_dckAd hE (y := localF C ζ i ^ l) (by
        rw [SubmonoidClass.coe_pow, SubmonoidClass.coe_pow, coe_localE, coe_localF, map_pow,
          chevalleyHom_E]) hx] at hy
    exact hy
  refine eq_top_iff.mpr fun u _ => ?_
  have h : chevalleySpec k C ζ u ∈ S.comap (chevalleySpec k C ζ) := by rw [htop]; trivial
  rwa [Subalgebra.mem_comap, hinv] at h

end Uq

end QuantumGroup

end
