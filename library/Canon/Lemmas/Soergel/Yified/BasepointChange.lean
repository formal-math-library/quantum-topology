import Canon.Lemmas.Soergel.Yified.CycleContraction
import Canon.Lemmas.Soergel.Yified.TautologicalHomology

/-!
# Change of the base point of the tautological operators

For dot-sliding homotopies along a cycle, the corrections of the higher homotopies for two
consecutive base points differ by a graded commutator with the differential and an explicit
multiple of `ξ r * ∑ i, ξ i`, the sum over the cycle. So on y-ified homology the tautological
operators of any permutation do not depend on the strands chosen on its cycles.

## Main results

* `Soergel.exists_cycleCorrection_apply`.
* `Soergel.TwistedAction.tautologicalHomology_eq_tautologicalHomology`.
-/

open TensorProduct

noncomputable section

namespace Soergel

attribute [local instance] polyTensorAddCommGroup

section Ring

variable {ι A : Type*} [Fintype ι] [Ring A] {σ : Equiv.Perm ι} {x ξ : ι → A} {d : A}

/-- The difference of the corrections for the base points `r` and `σ r` is a graded commutator
with `d` plus `Q * (ξ r * ∑ i, ξ i)`, where `Q * (x r - x (σ r))` is the difference of the
derivatives `l * x r ^ (l - 1)` and `l * x (σ r) ^ (l - 1)`. -/
theorem exists_cycleCorrection_apply (hxx : ∀ i j, Commute (x i) (x j))
    (hxd : ∀ i, Commute (x i) d) (hxξ : ∀ i j, Commute (x i) (ξ j))
    (hξξ : ∀ i j, ξ i * ξ j = -(ξ j * ξ i)) (hsq : ∀ i, ξ i * ξ i = 0)
    (hdξ : ∀ i, d * ξ i + ξ i * d = x i - x (σ i)) {r : ι} (hσ : ∀ i, σ.SameCycle r i) (l : ℕ) :
    ∃ Z Q : A,
      (∀ a, (∀ i, Commute a (x i)) → (∀ i, a * ξ i = -(ξ i * a)) → a * Z + Z * a = 0) ∧
      (∀ j, Commute (x j) Z) ∧ Commute d Q ∧
      (∀ j, Commute (x j) Q) ∧ (∀ a, (∀ i, Commute a (x i)) → Commute a Q) ∧
      Q * (x r - x (σ r)) = (l : A) * x r ^ (l - 1) - (l : A) * x (σ r) ^ (l - 1) ∧
      cycleCorrection σ x ξ r l - cycleCorrection σ x ξ (σ r) l =
        d * Z + Z * d + Q * (ξ r * ∑ i, ξ i) := by
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card ι = N + 1 :=
    ⟨Fintype.card ι - 1, by have := Fintype.card_pos_iff.mpr ⟨r⟩; omega⟩
  set q : ℕ → ι := fun m => (σ ^ m) r with hq
  have hcyc := fun f : ι → A => sum_eq_sum_range_pow_apply hσ f
  have hqN : q (N + 1) = r := hN ▸ (hcyc ξ).2
  have hq1 : q 1 = σ r := by simp [hq]
  have hqs : ∀ m, σ (q m) = q (m + 1) := fun m => by simp [hq, pow_succ']
  have hsum : ∑ i, ξ i = ∑ m ∈ Finset.range (N + 1), ξ (q m) := hN ▸ (hcyc ξ).1
  set R : ℕ → A := fun m => ∑ p ∈ Finset.Ico m (N + 1), ξ (q p) with hR
  set g : ℕ → A := fun m => hThree l (x r) (x (σ r)) (x (q m)) with hg
  set H : ℕ → A := fun m => hFour l (x r) (x (σ r)) (x (q m)) (x (q (m + 1))) with hH
  set Z : A := ∑ m ∈ Finset.range N, H (m + 1) * (ξ r * ξ (q (m + 1)) * R (m + 2)) with hZ
  set Q : A := hThree l (x r) (x (σ r)) (x (σ r)) + hThree l (x r) (x r) (x (σ r)) with hQ
  have hxR : ∀ j m, Commute (x j) (R m) := fun j m => Commute.sum_right _ _ _ fun p _ => hxξ j _
  have hdH : ∀ m, Commute d (H m) := fun m =>
    commute_hFour (hxd _).symm (hxd _).symm (hxd _).symm (hxd _).symm l
  have haQ : ∀ a : A, (∀ i, Commute a (x i)) → Commute a Q := fun a ha =>
    (commute_hThree (ha _) (ha _) (ha _) l).add_right (commute_hThree (ha _) (ha _) (ha _) l)
  refine ⟨Z, Q, fun e hex heξ => ?_, fun j => ?_,
    (commute_hThree (hxd _).symm (hxd _).symm (hxd _).symm l).add_right
      (commute_hThree (hxd _).symm (hxd _).symm (hxd _).symm l),
    fun j => (commute_hThree (hxx j _) (hxx j _) (hxx j _) l).add_right
      (commute_hThree (hxx j _) (hxx j _) (hxx j _) l), haQ, ?_, ?_⟩
  · simp only [hZ, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun m _ => ?_
    have hR' : e * R (m + 2) = -(R (m + 2) * e) := by
      simp only [hR, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun p _ => heξ _
    have h3 : ∀ a b c : A, e * a = -(a * e) → e * b = -(b * e) → e * c = -(c * e) →
        e * (a * b * c) = -(a * b * c * e) := fun a b c ha hb hc' => by
      rw [← mul_assoc, ← mul_assoc, ha, neg_mul, mul_assoc a, hb, mul_neg, neg_neg, mul_assoc,
        mul_assoc b, hc']
      noncomm_ring
    rw [← mul_assoc e, (commute_hFour (hex _) (hex _) (hex _) (hex _) l).eq, mul_assoc,
      h3 _ _ _ (heξ _) (heξ _) hR']
    noncomm_ring
  · exact Commute.sum_right _ _ _ fun m _ =>
      (commute_hFour (hxx j _) (hxx j _) (hxx j _) (hxx j _) l).mul_right
        (((hxξ j _).mul_right (hxξ j _)).mul_right (hxR j _))
  · rw [hQ, add_mul, (hThree_mul (hxx r (σ r)) (hxx r (σ r)) (hxx _ _) l).2,
      (hThree_mul (hxx r r) (hxx r (σ r)) (hxx r (σ r)) l).1, hTwo_self, hTwo_self]
    abel
  -- the commutator with one summand of the homotopy
  have hdR : ∀ m, m ≤ N + 1 → d * R m + R m * d = x (q m) - x r := by
    intro m hm
    simp only [hR, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, hdξ, hqs]
    rw [Finset.sum_Ico_eq_sum_range]
    have h := Finset.sum_range_sub' (fun i => x (q (m + i))) (N + 1 - m)
    rw [show m + (N + 1 - m) = N + 1 by omega, hqN, add_zero] at h
    exact h
  have hRs : ∀ m, m ≤ N → R m = ξ (q m) + R (m + 1) := fun m hm =>
    Finset.sum_eq_sum_Ico_succ_bot (by omega) _
  have hterm : ∀ m, m < N →
      d * (H (m + 1) * (ξ r * ξ (q (m + 1)) * R (m + 2))) +
          H (m + 1) * (ξ r * ξ (q (m + 1)) * R (m + 2)) * d =
        hThree l (x r) (x (q (m + 1))) (x (q (m + 2))) * (ξ (q (m + 1)) * R (m + 2)) -
          hThree l (x (σ r)) (x (q (m + 1))) (x (q (m + 2))) *
            (ξ (q (m + 1)) * (R (m + 2) + ξ r)) -
          (g (m + 1) * (ξ r * R (m + 1)) - g (m + 2) * (ξ r * R (m + 2))) := by
    intro m hm
    have e : d * (ξ r * ξ (q (m + 1)) * R (m + 2)) + ξ r * ξ (q (m + 1)) * R (m + 2) * d =
        (d * ξ r + ξ r * d) * ξ (q (m + 1)) * R (m + 2) -
          ξ r * (d * ξ (q (m + 1)) + ξ (q (m + 1)) * d) * R (m + 2) +
            ξ r * ξ (q (m + 1)) * (d * R (m + 2) + R (m + 2) * d) := by
      noncomm_ring
    have c1 : Commute (ξ r) (x (q (m + 1)) - x (q (m + 2))) :=
      (hxξ _ _).symm.sub_right (hxξ _ _).symm
    have c2 : Commute (ξ r * ξ (q (m + 1))) (x (q (m + 2)) - x r) :=
      (((hxξ _ _).mul_right (hxξ _ _)).symm).sub_right ((hxξ _ _).mul_right (hxξ _ _)).symm
    rw [← mul_assoc d, (hdH _).eq, mul_assoc (H (m + 1)) d, mul_assoc (H (m + 1)) _ d,
      ← mul_add, e, hdξ, hdξ, hdR _ (by omega), hqs, c1.eq, c2.eq, hRs (m + 1) (by omega)]
    obtain ⟨i1, -, i3⟩ := hFour_mul (hxx r (σ r)) (hxx r (q (m + 1))) (hxx r (q (m + 2)))
      (hxx (σ r) (q (m + 1))) (hxx (σ r) (q (m + 2))) (hxx (q (m + 1)) (q (m + 2))) l
    have i4 := hFour_mul_sub (hxx r (σ r)) (hxx r (q (m + 1))) (hxx r (q (m + 2)))
      (hxx (σ r) (q (m + 1))) (hxx (σ r) (q (m + 2))) (hxx (q (m + 1)) (q (m + 2))) l
    simp only [hH, mul_add, mul_sub, ← mul_assoc, show m + 1 + 1 = m + 2 from rfl]
    simp only [← mul_sub, i1, i3, i4]
    simp only [hg, mul_assoc, hξξ (q (m + 1)) r]
    noncomm_ring
  have hC : cycleCorrection σ x ξ r l = hThree l (x r) (x r) (x (σ r)) * (ξ r * R 1) +
      ∑ m ∈ Finset.range N,
        hThree l (x r) (x (q (m + 1))) (x (q (m + 2))) * (ξ (q (m + 1)) * R (m + 2)) := by
    have h : cycleCorrection σ x ξ r l = ∑ m ∈ Finset.range (N + 1),
        hThree l (x r) (x (q m)) (x (q (m + 1))) * (ξ (q m) * R (m + 1)) := by
      rw [Finset.sum_range_succ, cycleCorrection, hN, Nat.add_sub_cancel,
        show R (N + 1) = 0 by simp [hR], mul_zero, mul_zero, add_zero]
    rw [h, Finset.sum_range_succ', add_comm, ← hq1]
    rfl
  have hC' : cycleCorrection σ x ξ (σ r) l = ∑ m ∈ Finset.range N,
      hThree l (x (σ r)) (x (q (m + 1))) (x (q (m + 2))) *
        (ξ (q (m + 1)) * (R (m + 2) + ξ r)) := by
    have hq' : ∀ m, (σ ^ m) (σ r) = q (m + 1) := fun m => by simp [hq, pow_succ]
    rw [cycleCorrection, hN, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_range] at hm
    simp only [hq']
    rw [Finset.sum_Ico_add' (fun p => ξ (q p)) (m + 1) (N + 1) 1,
      Finset.sum_Ico_succ_top (by omega), hqN]
  have hZd : d * Z + Z * d = ∑ m ∈ Finset.range N,
      (hThree l (x r) (x (q (m + 1))) (x (q (m + 2))) * (ξ (q (m + 1)) * R (m + 2)) -
        hThree l (x (σ r)) (x (q (m + 1))) (x (q (m + 2))) *
          (ξ (q (m + 1)) * (R (m + 2) + ξ r)) -
        (g (m + 1) * (ξ r * R (m + 1)) - g (m + 2) * (ξ r * R (m + 2)))) := by
    simp only [hZ, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m hm => hterm m (Finset.mem_range.mp hm)
  have hS : ξ r * ∑ i, ξ i = ξ r * R 1 := by
    rw [hsum, Finset.range_eq_Ico, show ∑ p ∈ Finset.Ico 0 (N + 1), ξ (q p) = R 0 from rfl,
      hRs 0 N.zero_le, mul_add, show q 0 = r from rfl, hsq, zero_add]
  rw [hS, hZd, hC, hC', Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_range_sub' (fun m => g (m + 1) * (ξ r * R (m + 1))), hQ, add_mul,
    show R (N + 1) = 0 by simp [hR], zero_add, show g 1 = hThree l (x r) (x (σ r)) (x (σ r)) by
      simp [hg, hq1], mul_zero, mul_zero, sub_zero]
  abel

end Ring

open scoped Classical in
/-- On `k[y] ⊗ V`: the homotopy `Z + Q ξ i ∂/∂y c` gives the difference of two operators
`g ∂/∂y c + u` of which the graded commutators of `Z`, `Q` and `ξ i` with `d` and with the sum of
the `ξ j` labelled `c` are as prescribed. -/
theorem extensionDifferential_homotopy {k ι κ V : Type} [CommRing k] [AddCommGroup V] [Module k V]
    [Fintype κ] {lab : κ → ι} {c : ι} {d Z Q f g : Module.End k V}
    {ξ : κ → Module.End k V} (hZ : ∀ j, ξ j * Z + Z * ξ j = 0) (hdQ : Commute d Q)
    (hξQ : ∀ j, Commute (ξ j) Q) {i : κ} (hξ : ∀ j, ξ j * ξ i = -(ξ i * ξ j))
    (hf : Q * (d * ξ i + ξ i * d) = g)
    (hu : f = d * Z + Z * d + Q * (ξ i * ∑ j with lab j = c, ξ j)) :
    coeffDeriv V c * scalarEnd ι g + scalarEnd ι f =
      extensionDifferential lab d ξ *
          (scalarEnd ι Z + coeffDeriv V c * scalarEnd ι (Q * ξ i)) +
        (scalarEnd ι Z + coeffDeriv V c * scalarEnd ι (Q * ξ i)) *
          extensionDifferential lab d ξ := by
  set e := scalarEnd (k := k) (V := V) ι with he
  set P := coeffDeriv (k := k) V c with hPdef
  have hP : ∀ a, Commute P (e a) := fun a => commute_coeffEnd_scalarEnd _ a
  have hterm : ∀ j, coeffMulX V (lab j) * e (ξ j) * (e Z + P * e (Q * ξ i)) +
      (e Z + P * e (Q * ξ i)) * (coeffMulX V (lab j) * e (ξ j)) =
        if lab j = c then e (Q * (ξ i * ξ j)) else 0 := fun j => by
    set X := coeffMulX (k := k) V (lab j)
    have hX : ∀ a, Commute X (e a) := fun a => commute_coeffEnd_scalarEnd _ a
    have h1 : ξ j * (Q * ξ i) = -(Q * ξ i * ξ j) := by
      rw [← mul_assoc, (hξQ j).eq, mul_assoc, hξ j, mul_neg, mul_assoc]
    have hPX : P * X = X * P + if c = lab j then 1 else 0 := coeffDeriv_mul_coeffMulX _ _
    calc X * e (ξ j) * (e Z + P * e (Q * ξ i)) + (e Z + P * e (Q * ξ i)) * (X * e (ξ j))
        = X * (e (ξ j) * e Z) + X * (e (ξ j) * P) * e (Q * ξ i) +
            ((e Z * X) * e (ξ j) + P * (e (Q * ξ i) * X) * e (ξ j)) := by noncomm_ring
      _ = X * e (ξ j * Z + Z * ξ j) + X * P * e (ξ j * (Q * ξ i) + Q * ξ i * ξ j) +
            (if c = lab j then 1 else 0) * e (Q * ξ i * ξ j) := by
          rw [← (hP _).eq, ← (hX Z).eq, ← (hX (Q * ξ i)).eq, ← mul_assoc P X, hPX]
          simp only [map_add, map_mul]
          noncomm_ring
      _ = _ := by
          rw [hZ, h1, neg_add_cancel, map_zero, mul_zero, mul_zero, zero_add, zero_add,
            mul_assoc Q]
          simp only [eq_comm (a := lab j), ite_mul, one_mul, zero_mul]
  rw [extensionDifferential, ← he, add_mul (e d), mul_add _ (e d), add_add_add_comm,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl fun j _ => hterm j, ← Finset.sum_filter, ← map_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, mul_add (e d), add_mul _ (P * _), ← mul_assoc (e d) P, ← (hP d).eq,
    mul_assoc P (e d), mul_assoc P _ (e d), hu, ← hf]
  have hQd : ∀ v, e d * (e Q * v) = e Q * (e d * v) := fun v => by
    rw [← mul_assoc, ← map_mul, hdQ.eq, map_mul, mul_assoc]
  simp only [map_add, map_mul, mul_add, mul_assoc, hQd]
  abel

namespace TwistedAction

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)}

open scoped Classical in
/-- On the y-ified homology the tautological operators do not depend on the strands chosen on the
cycles. -/
theorem tautologicalHomology_eq_tautologicalHomology (T : TwistedAction M σ)
    {R R' : Quotient (Equiv.Perm.SameCycle.setoid σ) → Fin n}
    (hR : ∀ c, Quotient.mk _ (R c) = c) (hR' : ∀ c, Quotient.mk _ (R' c) = c) (l : ℕ) :
    T.tautologicalHomology R hR l = T.tautologicalHomology R' hR' l := by
  let x := hochschildX M Finset.univ
  let ξ := T.hochschildXi Finset.univ
  let τ (c : Quotient (Equiv.Perm.SameCycle.setoid σ)) :
      Equiv.Perm {i // Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i = c} :=
    σ.subtypePerm (mk_apply_eq_iff σ c)
  let E (c : Quotient (Equiv.Perm.SameCycle.setoid σ))
      (a : {i // Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i = c}) :
      Module.End k T.YifiedComplex :=
    coeffDeriv _ c * scalarEnd _ ((l : Module.End k (M.HochschildTotal Finset.univ)) *
        x a.1 ^ (l - 1)) +
      scalarEnd _ (cycleCorrection (τ c) (fun i => x i.1) (fun i => ξ i.1) a l)
  have hcyc : ∀ c a b, (τ c).SameCycle a b := fun c a b =>
    Equiv.Perm.sameCycle_subtypePerm.mpr (Quotient.exact (a.2.trans b.2.symm))
  have step : ∀ c a, ∃ H : Module.End k T.YifiedComplex,
      E c a - E c (τ c a) = T.yifiedDifferential * H + H * T.yifiedDifferential := by
    intro c a
    have h := T.isTwistedAction_hochschild Finset.univ (Finset.erase_subset a.1 Finset.univ)
    obtain ⟨Z, Q, hZ, -, hdQ, -, hξQ, hQ, hC⟩ :=
      exists_cycleCorrection_apply (σ := τ c) (x := fun i => x i.1) (ξ := fun i => ξ i.1)
        (fun i j => h.x_x _ _) (fun i => h.x_d _) (fun i j => h.x_ξ _ _) (fun i j => h.ξ_ξ _ _)
        (fun i => h.ξ_sq _) (fun i => h.d_ξ i.1) (hcyc c a) l
    refine ⟨_, Eq.trans ?_ (extensionDifferential_homotopy (c := c) (i := a.1) (Z := Z)
      (lab := fun i => Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i) ?_ hdQ ?_
      (fun j => h.ξ_ξ j a.1) ((congrArg (Q * ·) (h.d_ξ a.1)).trans hQ) (hC.trans ?_))⟩
    · simp only [E, map_sub, mul_sub]
      abel
    · exact fun j => hZ _ (fun i => (h.x_ξ i.1 j).symm) fun i => h.ξ_ξ j i.1
    · exact fun j => hξQ _ fun i => (h.x_ξ i.1 j).symm
    · have hs : ∑ i : {i // Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i = c}, ξ i.1 =
          ∑ j with Quotient.mk (Equiv.Perm.SameCycle.setoid σ) j = c, ξ j :=
        (Finset.sum_subtype _ (fun i => Finset.mem_filter_univ i) ξ).symm
      rw [hs]
      simp only [ξ]
      congr!
  have all : ∀ c a b, ∃ H : Module.End k T.YifiedComplex,
      E c a - E c b = T.yifiedDifferential * H + H * T.yifiedDifferential := by
    intro c a b
    obtain ⟨m, rfl⟩ := (hcyc c a b).exists_nat_pow_eq
    induction m with
    | zero => exact ⟨0, by simp⟩
    | succ m ih =>
      obtain ⟨H, hH⟩ := ih
      obtain ⟨H', hH'⟩ := step c ((τ c ^ m) a)
      refine ⟨H + H', ?_⟩
      rw [pow_succ', Equiv.Perm.mul_apply, ← sub_add_sub_cancel _ (E c ((τ c ^ m) a)), hH, hH',
        mul_add, add_mul]
      abel
  choose H hH using fun c => all c ⟨R c, hR c⟩ ⟨R' c, hR' c⟩
  refine sub_eq_zero.mp ((map_sub T.homologyEnd _ _).symm.trans
    (T.homologyEnd_eq_zero_of_homotopy _ (∑ c, H c) ?_))
  change T.linkClass R hR l - T.linkClass R' hR' l = _
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_congr rfl fun c _ => hH c, Finset.sum_sub_distrib]
  simp only [E, x, ξ, τ, linkClass, linkCorrection, map_add, map_sum]
  erw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  abel

/-- On the y-ified homology of a twisted action whose permutation is a single cycle the
tautological operators do not depend on the base point. -/
theorem tautologicalHomology_eq_of_sameCycle (T : TwistedAction M σ) {r r' : Fin n}
    (hσ : ∀ i, σ.SameCycle r i) (hσ' : ∀ i, σ.SameCycle r' i) (l : ℕ) :
    T.tautologicalHomology (fun _ => r) (mk_eq_of_forall_sameCycle hσ) l =
      T.tautologicalHomology (fun _ => r') (mk_eq_of_forall_sameCycle hσ') l :=
  T.tautologicalHomology_eq_tautologicalHomology _ _ l

end TwistedAction

end Soergel
