import Canon.Other.Proofs.Lemmas.Category.GradedProjective.IdempotentSum
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Associativity
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.DividedPowerClasses

/-!
# The quantum Serre relations in the Grothendieck group of KLR algebras

For orthogonal colours the projectives of `i j` and `j i` are isomorphic; for colours joined by a
simple edge the projective of `i j i` is the sum of the projectives of `i^(2) j` and `j i^(2)`.

## Main results

* `Canon.KLR.of_seqModule_comm`: `[P_(ij)] = [P_(ji)]` when `Q i j = 1`.
* `Canon.KLR.of_seqModule_serre`: `[P_(iji)] = [P_(i^(2) j)] + [P_(j i^(2))]` when
  `Q i j = u + v`.
* `Canon.KLR.of_seqModule_ofGraph`: both relations for the parameters of a graph.
-/

noncomputable section

namespace Canon.KLR

open MvPolynomial (X)

open GradedProjective (ofIdempotent)

universe u v

variable {I : Type u} {D : CartanDatum I} {k : Type v}

section placement

variable [CommRing k] (P : KLRParameters D k) {ν : I →₀ ℕ}

lemma coe_eq_toMultiset_seqWeight (l : List I) :
    (l : Multiset I) = Finsupp.toMultiset (seqWeight (l.map (·, 1))) := by
  induction l with
  | nil => simp [seqWeight]
  | cons a l ih => simp [seqWeight, ← ih, Finsupp.toMultiset_single, Multiset.singleton_add]

/-- A word of single strands gives the idempotent of its colour sequence. -/
lemma seqIdempotent_map_one (l : List I) (h : seqWeight (l.map (·, 1)) = ν)
    (s : Seq ν) (hs : s.1 = l) :
    weightCast P h (reflectedSeqIdempotent P (l.map (·, 1))) = e P s := by
  subst h
  rw [weightCast_rfl]
  induction l with
  | nil =>
    show (1 : KLRAlgebra P (seqWeight [])) = e P s
    exact (sum_e P).symm.trans
      (Fintype.sum_eq_single s fun t ht => absurd (Seq.eq_of_weight_zero rfl t s) ht)
  | cons a l ih =>
    show juxtapose P (Finsupp.single a 1) (seqWeight (l.map (·, 1)))
      (dividedPowerIdempotent P a 1 ⊗ₜ reflectedSeqIdempotent P (l.map (·, 1))) = e P s
    rw [ih ⟨l, coe_eq_toMultiset_seqWeight l⟩ rfl, dividedPowerIdempotent_one, ← e_const P,
      juxtapose_e]
    exact congrArg (e P) (Seq.ext hs.symm)

lemma dividedPowerIdempotent_two (i : I) :
    dividedPowerIdempotent P i 2 =
      tau P (Finsupp.single i 2) 0 * (x P (Finsupp.single i 2) 0 * e P (Seq.const i 2)) := by
  simp [dividedPowerIdempotent, longestWord, descendingWord, staircase, initialProduct, e_const]

/-- The divided power idempotent of two strands beside other strands. -/
lemma juxtapose_dividedPower_two (i : I) {μ : I →₀ ℕ} (t : Seq μ) :
    juxtapose P (Finsupp.single i 2) μ (dividedPowerIdempotent P i 2 ⊗ₜ e P t) =
      tau P _ 0 * (x P _ 0 * e P ((Seq.const i 2).append t)) := by
  rw [dividedPowerIdempotent_two, juxtapose_tau_mul P (by simp), juxtapose_x_mul P (by simp),
    juxtapose_e]

lemma e_mul_of_val_eq {μ : I →₀ ℕ} (h : μ = ν) {t : Seq μ} {s : Seq ν} (hst : t.1 = s.1)
    (a : ℕ) :
    weightCast P h (tau P μ a * (x P μ a * e P t)) = tau P ν a * x P ν a * e P s := by
  subst h
  rw [weightCast_rfl, Seq.ext hst, mul_assoc]

/-- The idempotent of `i^(2) j`. -/
lemma seqIdempotent_two_one {i j : I} (h : seqWeight [(i, 2), (j, 1)] = ν)
    (s : Seq ν) (hs : s.1 = [i, i, j]) :
    weightCast P h (reflectedSeqIdempotent P [(i, 2), (j, 1)]) = tau P ν 0 * x P ν 0 * e P s := by
  let t : Seq (seqWeight [(j, 1)]) := ⟨[j], coe_eq_toMultiset_seqWeight [j]⟩
  have hj : reflectedSeqIdempotent P [(j, 1)] = e P t := seqIdempotent_map_one P [j] rfl t rfl
  have h0 : reflectedSeqIdempotent P [(i, 2), (j, 1)] = juxtapose P (Finsupp.single i 2)
      (seqWeight [(j, 1)])
      (dividedPowerIdempotent P i 2 ⊗ₜ reflectedSeqIdempotent P [(j, 1)]) := rfl
  rw [h0, hj, juxtapose_dividedPower_two]
  exact e_mul_of_val_eq P h (hs.symm : ((Seq.const i 2).append t).1 = s.1) 0

/-- The idempotent of `j i^(2)`. -/
lemma seqIdempotent_one_two {i j : I} (h : seqWeight [(j, 1), (i, 2)] = ν)
    (s : Seq ν) (hs : s.1 = [j, i, i]) :
    weightCast P h (reflectedSeqIdempotent P [(j, 1), (i, 2)]) = tau P ν 1 * x P ν 1 * e P s := by
  let o : Seq (0 : I →₀ ℕ) := ⟨[], by simp⟩
  have ho : (1 : KLRAlgebra P (0 : I →₀ ℕ)) = e P o := (sum_e P).symm.trans
    (Fintype.sum_eq_single o fun u hu => absurd (Seq.eq_of_weight_zero rfl u o) hu)
  have h0 : reflectedSeqIdempotent P [(j, 1), (i, 2)] =
      juxtapose P (Finsupp.single j 1) (Finsupp.single i 2 + 0) (dividedPowerIdempotent P j 1 ⊗ₜ
        juxtapose P (Finsupp.single i 2) 0 (dividedPowerIdempotent P i 2 ⊗ₜ 1)) := rfl
  have h1 : juxtapose P (Finsupp.single j 1) (Finsupp.single i 2 + 0)
      (dividedPowerIdempotent P j 1 ⊗ₜ
        juxtapose P (Finsupp.single i 2) 0 (dividedPowerIdempotent P i 2 ⊗ₜ 1)) =
      tau P _ 1 * (x P _ 1 * e P ((Seq.const j 1).append ((Seq.const i 2).append o))) := by
    rw [ho, juxtapose_dividedPower_two, juxtapose_mul_tau, juxtapose_mul_x, size_single,
      dividedPowerIdempotent_one, ← e_const P, juxtapose_e]
  rw [h0, h1]
  exact e_mul_of_val_eq P h
    (hs.symm : ((Seq.const j 1).append ((Seq.const i 2).append o)).1 = s.1) 1

lemma evalPair_X_add_X {A : Type*} [Semiring A] [Algebra k A] [Nontrivial k] (a b c : A) :
    evalPair (X 0 + X 1 : MvPolynomial (Fin 2) k) a b = a + b ∧
      dividedDiff (X 0 + X 1 : MvPolynomial (Fin 2) k) a b c = 1 := by
  classical
  have h01 : (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := fun he => by
    simpa using DFunLike.congr_fun he 0
  have hsup : (X 0 + X 1 : MvPolynomial (Fin 2) k).support =
      {Finsupp.single 0 1, Finsupp.single 1 1} := by
    ext m
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_add, MvPolynomial.coeff_X,
      MvPolynomial.coeff_X]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    split_ifs <;> simp_all [eq_comm]
  rw [evalPair, dividedDiff, hsup, Finset.sum_pair h01, Finset.sum_pair h01]
  simp [MvPolynomial.coeff_X, h01, h01.symm]

end placement

section field

variable [Field k] (P : KLRParameters D k) {i j : I}

lemma crossingDegree_zero (a b : I) (l : List I) :
    crossingDegree D (a :: b :: l) 0 = -D.dot a b := rfl

lemma crossingDegree_one (a b c : I) (l : List I) :
    crossingDegree D (a :: b :: c :: l) 1 = -D.dot b c := rfl

/-- The crossing and the divided power idempotent of two neighbouring strands of one colour. -/
lemma same_colour {ν : I →₀ ℕ} {t : Seq ν} {l₁ l₂ : List I} {a : ℕ}
    (ht : t.1 = l₁ ++ i :: i :: l₂) (ha : a = l₁.length) :
    let f := tau P ν a * x P ν a * e P t
    t.swap a = t ∧ tau P ν a * tau P ν a * e P t = 0 ∧ tau P ν a * f = 0 ∧
      f * (tau P ν a * e P t) = tau P ν a * e P t ∧ e P t * f = f ∧ f * e P t = f ∧ f * f = f ∧
      tau P ν a * e P t ∈ degreePiece P ν (-2 * D.d i) ∧ f ∈ degreePiece P ν 0 := by
  classical
  intro f
  have hsw : t.swap a = t := Seq.ext ((Seq.swap_val_append ht ha).trans ht.symm)
  have hsq : tau P ν a * tau P ν a * e P t = 0 := by
    rw [tau_sq P ht ha, P.Q_self, evalPair_zero, zero_mul]
  have hte : e P t * tau P ν a = tau P ν a * e P t := by rw [tau_mul_e, hsw]
  have hxe : e P t * x P ν a = x P ν a * e P t := (x_mul_e P a t).symm
  have hte' (r : KLRAlgebra P ν) : e P t * (tau P ν a * r) = tau P ν a * (e P t * r) := by
    rw [← mul_assoc, hte, mul_assoc]
  have hxe' (r : KLRAlgebra P ν) : e P t * (x P ν a * r) = x P ν a * (e P t * r) := by
    rw [← mul_assoc, hxe, mul_assoc]
  have hef : e P t * f = f := by simp only [f, mul_assoc, hte', hxe', e_mul_self]
  have hfe : f * e P t = f := by simp only [f, mul_assoc, e_mul_self]
  have hft : f * (tau P ν a * e P t) = tau P ν a * e P t := by
    have h := x_mul_tau_left P ht ha
    rw [if_pos rfl, sub_mul, sub_eq_iff_eq_add] at h
    calc f * (tau P ν a * e P t) = tau P ν a * x P ν a * tau P ν a * e P t := by
          simp only [f, mul_assoc, hte', e_mul_self]
      _ = tau P ν a * e P t + tau P ν a * tau P ν a * e P t * x P ν (a + 1) := by
          rw [mul_assoc (tau P ν a) (x P ν a), mul_assoc (tau P ν a) _ (e P t), h, mul_add,
            mul_assoc (tau P ν a * tau P ν a), ← x_mul_e]
          simp only [mul_assoc]
      _ = tau P ν a * e P t := by rw [hsq, zero_mul, add_zero]
  have hdeg : tau P ν a * e P t ∈ degreePiece P ν (-2 * D.d i) := by
    have h := tau_mul_e_mem_degreePiece P a t
    have hc : crossingDegree D t.1 a = -D.dot i i := by
      subst ha
      simp [crossingDegree, ht]
    rwa [hc, CartanDatum.dot_self, ← neg_mul] at h
  refine ⟨hsw, hsq, ?_, hft, hef, hfe, ?_, hdeg, ?_⟩
  · calc tau P ν a * f = tau P ν a * tau P ν a * (x P ν a * e P t) := by
          simp only [f, mul_assoc]
      _ = 0 := by rw [x_mul_e, ← mul_assoc, hsq, zero_mul]
  · calc f * f = f * (e P t * f) := by rw [hef]
      _ = f * (tau P ν a * e P t) * (x P ν a * e P t) := by
          simp only [f, mul_assoc, hte', hxe', e_mul_self]
      _ = f := by
          rw [hft]
          simp only [mul_assoc, hxe', e_mul_self, f]
  · have hx := x_mul_e_mem_degreePiece P a t
    have hc : dotDegree D t.1 a = D.dot i i := by
      subst ha
      simp [dotDegree, ht]
    rw [hc] at hx
    have h := SetLike.GradedMul.mul_mem hdeg hx
    rw [CartanDatum.dot_self, show -2 * (D.d i : ℤ) + 2 * D.d i = 0 by ring, mul_assoc,
      ← mul_assoc (e P t), hxe, mul_assoc, e_mul_self, ← mul_assoc] at h
    exact h

/-- A double crossing of orthogonal colours is the identity, so `[P_(ij)] = [P_(ji)]`. -/
theorem of_seqModule_comm (hdot : D.dot i j = 0) (hQ : P.Q i j = 1) :
    K0.of P (seqModule P [(i, 1), (j, 1)]) = K0.of P (seqModule P [(j, 1), (i, 1)]) := by
  classical
  let ν := seqWeight [(i, 1), (j, 1)]
  have hν : seqWeight [(j, 1), (i, 1)] = ν := by
    show Finsupp.single j 1 + (Finsupp.single i 1 + 0) =
      Finsupp.single i 1 + (Finsupp.single j 1 + 0)
    rw [add_zero, add_zero, add_comm]
  let s : Seq ν := ⟨[i, j], coe_eq_toMultiset_seqWeight [i, j]⟩
  let t : Seq ν := s.swap 0
  have ht : t.1 = [j, i] := rfl
  have hts : t.swap 0 = s := Seq.ext rfl
  have hsq : ∀ {u : Seq ν} {a b : I}, u.1 = [a, b] → P.Q a b = 1 →
      tau P ν 0 * tau P ν 0 * e P u = e P u := by
    intro u a b hu h
    rw [tau_sq P (show u.1 = [] ++ a :: b :: [] from hu) (a := 0) rfl, h, evalPair,
      MvPolynomial.support_one, Finset.sum_singleton]
    simp
  have hQ' : P.Q j i = 1 := by rw [← P.Q_swap i j, hQ, map_one]
  have hu : tau P ν 0 * e P t ∈ degreePiece P ν 0 := by
    have h := tau_mul_e_mem_degreePiece P 0 t
    rwa [ht, crossingDegree_zero, D.dot_comm, hdot, neg_zero] at h
  have hv : tau P ν 0 * e P s ∈ degreePiece P ν 0 := by
    have h := tau_mul_e_mem_degreePiece P 0 s
    rwa [show s.1 = [i, j] from rfl, crossingDegree_zero, hdot, neg_zero] at h
  have h0 : (0 : ℤ) = 0 - 0 := (sub_zero 0).symm
  have hmain := GradedProjective.K0.of_ofIdempotent_eq_sum (𝒜 := degreePiece P ν)
    (he := e_mem_degreePiece P s) (hee := e_mul_self P s) (ι := Unit) (b := fun _ => 0)
    (f := fun _ => e P t) (hf := fun _ => e_mem_degreePiece P t)
    (hff := fun _ => e_mul_self P t) (a := 0)
    (fun _ => tau P ν 0 * e P t) (fun _ => tau P ν 0 * e P s) (fun _ => h0 ▸ hu) (fun _ => h0 ▸ hv)
    (fun _ => by
      rw [tau_mul_e, hts, ← mul_assoc, e_mul_self])
    (fun _ => by rw [mul_assoc, e_mul_self])
    (fun _ => by rw [tau_mul_e, ← mul_assoc, e_mul_self])
    (fun _ => by rw [mul_assoc, e_mul_self])
    (by
      rw [Finset.sum_unique_nonempty _ _ Finset.univ_nonempty, mul_assoc (tau P ν 0),
        ← mul_assoc (e P t), ← tau_mul_e, mul_assoc _ (e P s) (e P s), e_mul_self, ← mul_assoc]
      exact hsq rfl hQ)
    (fun _ _ => by
      rw [if_pos rfl, mul_assoc (tau P ν 0), ← mul_assoc (e P s), ← hts, ← tau_mul_e,
        mul_assoc _ (e P t) (e P t), e_mul_self, ← mul_assoc]
      exact hsq ht hQ')
  have hs' : reflectedSeqIdempotent P [(i, 1), (j, 1)] = e P s :=
    seqIdempotent_map_one P [i, j] rfl s rfl
  have ht' : weightCast P hν (reflectedSeqIdempotent P [(j, 1), (i, 1)]) = e P t :=
    seqIdempotent_map_one P [j, i] hν t ht
  calc K0.of P (seqModule P [(i, 1), (j, 1)])
      = K0.of P (ofIdempotent 0 (e P s) (e_mem_degreePiece P s) (e_mul_self P s)) :=
        K0.of_eq_of_presentation P rfl _ _ (Equiv.refl Unit) (fun _ => by
          show (0 : ℤ) = -(D.d i * (1 : ℕ).choose 2 + (D.d j * (1 : ℕ).choose 2 + 0))
          simp) fun _ _ => by
          rw [weightCast_rfl]
          exact hs'.symm
    _ = K0.of P (ofIdempotent 0 (e P t) (e_mem_degreePiece P t) (e_mul_self P t)) := by
        rw [K0.of, K0.of, hmain, Finset.sum_unique_nonempty _ _ Finset.univ_nonempty]
    _ = K0.of P (seqModule P [(j, 1), (i, 1)]) :=
        (K0.of_eq_of_presentation P hν _ _ (Equiv.refl Unit) (fun _ => by
          show (0 : ℤ) = -(D.d j * (1 : ℕ).choose 2 + (D.d i * (1 : ℕ).choose 2 + 0))
          simp) fun _ _ => ht'.symm).symm

/-- The quantum Serre relation: `[P_(iji)] = [P_(i^(2) j)] + [P_(j i^(2))]` for colours joined by
a simple edge. -/
theorem of_seqModule_serre (hij : i ≠ j) (hdot : D.dot i j = -D.d i)
    (hQ : P.Q i j = X 0 + X 1) :
    K0.of P (seqModule P [(i, 1), (j, 1), (i, 1)]) =
      K0.of P (seqModule P [(i, 2), (j, 1)]) + K0.of P (seqModule P [(j, 1), (i, 2)]) := by
  classical
  let ν := seqWeight [(i, 1), (j, 1), (i, 1)]
  let s : Seq ν := ⟨[i, j, i], coe_eq_toMultiset_seqWeight [i, j, i]⟩
  let t₁ : Seq ν := s.swap 0
  let t₂ : Seq ν := s.swap 1
  obtain ⟨h1s, -, h1τ, h1ft, h1ef, -, h1ff, h1t, h1f⟩ :=
    same_colour P (t := t₁) (l₁ := [j]) (l₂ := []) (a := 1) rfl rfl
  obtain ⟨h2s, -, h2τ, h2ft, h2ef, -, h2ff, h2t, h2f⟩ :=
    same_colour P (t := t₂) (l₁ := []) (l₂ := [j]) (a := 0) rfl rfl
  set T₀ := tau P ν 0
  set T₁ := tau P ν 1
  set f₁ := T₁ * x P ν 1 * e P t₁
  set f₂ := T₀ * x P ν 0 * e P t₂
  have hQ' : P.Q j i = X 0 + X 1 := by
    rw [← P.Q_swap i j, hQ, map_add, MvPolynomial.rename_X, MvPolynomial.rename_X,
      Equiv.swap_apply_left, Equiv.swap_apply_right, add_comm]
  have hdot' : D.dot j i = -D.d i := by rw [D.dot_comm]; exact hdot
  have es₀ : e P s * T₀ = T₀ * e P t₁ := by
    rw [tau_mul_e, show t₁.swap 0 = s from Seq.ext rfl]
  have et₁ : e P t₁ * T₀ = T₀ * e P s := (tau_mul_e P 0 s).symm
  have es₁ : e P s * T₁ = T₁ * e P t₂ := by
    rw [tau_mul_e, show t₂.swap 1 = s from Seq.ext rfl]
  have et₂ : e P t₂ * T₁ = T₁ * e P s := (tau_mul_e P 1 s).symm
  have hs_braid : (T₀ * T₁ * T₀ - T₁ * T₀ * T₁) * e P s = e P s := by
    rw [braid P (show s.1 = [] ++ i :: j :: i :: [] from rfl) (a := 0) rfl, if_pos rfl, hQ,
      (evalPair_X_add_X _ _ _).2, one_mul]
  have ht₁_braid : T₀ * T₁ * T₀ * e P t₁ = T₁ * T₀ * T₁ * e P t₁ := by
    have h := braid P (show t₁.1 = [] ++ j :: i :: i :: [] from rfl) (a := 0) rfl
    rwa [if_neg hij.symm, sub_mul, sub_eq_zero] at h
  have ht₂_braid : T₀ * T₁ * T₀ * e P t₂ = T₁ * T₀ * T₁ * e P t₂ := by
    have h := braid P (show t₂.1 = [] ++ i :: i :: j :: [] from rfl) (a := 0) rfl
    rwa [if_neg hij, sub_mul, sub_eq_zero] at h
  have ht₁_sq : T₀ * T₀ * e P t₁ = (x P ν 0 + x P ν 1) * e P t₁ := by
    rw [tau_sq P (show t₁.1 = [] ++ j :: i :: [i] from rfl) (a := 0) rfl, hQ',
      (evalPair_X_add_X _ _ (x P ν 0)).1]
  have ht₂_sq : T₁ * T₁ * e P t₂ = (x P ν 1 + x P ν 2) * e P t₂ := by
    rw [tau_sq P (show t₂.1 = [i] ++ i :: j :: [] from rfl) (a := 1) rfl, hQ,
      (evalPair_X_add_X _ _ (x P ν 1)).1]
  have es₀' (r : KLRAlgebra P ν) : e P s * (T₀ * r) = T₀ * (e P t₁ * r) := by
    rw [← mul_assoc, es₀, mul_assoc]
  have es₁' (r : KLRAlgebra P ν) : e P s * (T₁ * r) = T₁ * (e P t₂ * r) := by
    rw [← mul_assoc, es₁, mul_assoc]
  have et₁' (r : KLRAlgebra P ν) : e P t₁ * (T₀ * r) = T₀ * (e P s * r) := by
    rw [← mul_assoc, et₁, mul_assoc]
  have et₂' (r : KLRAlgebra P ν) : e P t₂ * (T₁ * r) = T₁ * (e P s * r) := by
    rw [← mul_assoc, et₂, mul_assoc]
  have ek₁ (r : KLRAlgebra P ν) : e P t₁ * (T₁ * r) = T₁ * (e P t₁ * r) := by
    rw [← mul_assoc, show e P t₁ * T₁ = T₁ * e P t₁ by rw [tau_mul_e, h1s], mul_assoc]
  have ek₂ (r : KLRAlgebra P ν) : e P t₂ * (T₀ * r) = T₀ * (e P t₂ * r) := by
    rw [← mul_assoc, show e P t₂ * T₀ = T₀ * e P t₂ by rw [tau_mul_e, h2s], mul_assoc]
  have hee (t : Seq ν) (r : KLRAlgebra P ν) : e P t * (e P t * r) = e P t * r := by
    rw [← mul_assoc, e_mul_self]
  have hxt (a : ℕ) (t : Seq ν) (r : KLRAlgebra P ν) :
      e P t * (x P ν a * r) = x P ν a * (e P t * r) := by
    rw [← mul_assoc, ← x_mul_e, mul_assoc]
  have hf₁ : e P t₁ * f₁ = f₁ := h1ef
  have hf₂ : e P t₂ * f₂ = f₂ := h2ef
  have u₁deg : T₀ * e P t₁ * f₁ ∈ degreePiece P ν (D.d i) := by
    have h := SetLike.GradedMul.mul_mem (tau_mul_e_mem_degreePiece P 0 t₁) h1f
    rwa [show t₁.1 = [j, i, i] from rfl, crossingDegree_zero, hdot', neg_neg, add_zero] at h
  have u₂deg : T₁ * e P t₂ * f₂ ∈ degreePiece P ν (D.d i) := by
    have h := SetLike.GradedMul.mul_mem (tau_mul_e_mem_degreePiece P 1 t₂) h2f
    rwa [show t₂.1 = [i, i, j] from rfl, crossingDegree_one, hdot, neg_neg, add_zero] at h
  have v₁deg : T₁ * e P t₁ * (T₀ * e P s) ∈ degreePiece P ν (-D.d i) := by
    have h := SetLike.GradedMul.mul_mem h1t (tau_mul_e_mem_degreePiece P 0 s)
    rwa [show s.1 = [i, j, i] from rfl, crossingDegree_zero, hdot, neg_neg,
      show -2 * (D.d i : ℤ) + D.d i = -D.d i by ring] at h
  have v₂deg : T₀ * e P t₂ * (T₁ * e P s) ∈ degreePiece P ν (-D.d i) := by
    have h := SetLike.GradedMul.mul_mem h2t (tau_mul_e_mem_degreePiece P 1 s)
    rwa [show s.1 = [i, j, i] from rfl, crossingDegree_one, hdot', neg_neg,
      show -2 * (D.d i : ℤ) + D.d i = -D.d i by ring] at h
  let u : Bool → KLRAlgebra P ν := fun r => bif r then T₀ * e P t₁ * f₁ else -(T₁ * e P t₂ * f₂)
  let v : Bool → KLRAlgebra P ν := fun r =>
    bif r then T₁ * e P t₁ * (T₀ * e P s) else T₀ * e P t₂ * (T₁ * e P s)
  let f : Bool → KLRAlgebra P ν := fun r => bif r then f₁ else f₂
  have hd : ((0 : ℤ) - -D.d i) = D.d i := by ring
  have hd' : ((-D.d i : ℤ) - 0) = -D.d i := sub_zero _
  have hsum : ∑ r, u r * v r = e P s := by
    have a₁ : T₀ * e P t₁ * f₁ * (T₁ * e P t₁ * (T₀ * e P s)) = T₀ * T₁ * T₀ * e P s := by
      rw [mul_assoc (T₀ * e P t₁), ← mul_assoc f₁, h1ft]
      simp only [mul_assoc, et₁', ek₁, e_mul_self]
    have a₂ : T₁ * e P t₂ * f₂ * (T₀ * e P t₂ * (T₁ * e P s)) = T₁ * T₀ * T₁ * e P s := by
      rw [mul_assoc (T₁ * e P t₂), ← mul_assoc f₂, h2ft]
      simp only [mul_assoc, et₂', ek₂, e_mul_self]
    rw [Fintype.sum_bool]
    show T₀ * e P t₁ * f₁ * (T₁ * e P t₁ * (T₀ * e P s)) +
      -(T₁ * e P t₂ * f₂) * (T₀ * e P t₂ * (T₁ * e P s)) = _
    rw [neg_mul, a₁, a₂, ← sub_eq_add_neg, ← sub_mul]
    exact hs_braid
  have v₁u₁ : T₁ * e P t₁ * (T₀ * e P s) * (T₀ * e P t₁ * f₁) = f₁ := by
    calc T₁ * e P t₁ * (T₀ * e P s) * (T₀ * e P t₁ * f₁)
        = T₁ * (T₀ * T₀ * e P t₁ * (e P t₁ * f₁)) := by
          simp only [mul_assoc, es₀', et₁', hee]
      _ = x P ν 0 * (T₁ * f₁) + T₁ * x P ν 1 * e P t₁ * f₁ := by
          rw [ht₁_sq, hf₁, mul_assoc _ (e P t₁), hf₁, add_mul, mul_add, ← mul_assoc,
            tau_mul_x P (show (0 : ℕ) ≠ 1 by decide) (show (0 : ℕ) ≠ 1 + 1 by decide), mul_assoc,
            mul_assoc (T₁ * _) (e P t₁), hf₁, mul_assoc]
      _ = f₁ := by rw [h1τ, mul_zero, zero_add]; exact h1ff
  have v₂u₂ : T₀ * e P t₂ * (T₁ * e P s) * -(T₁ * e P t₂ * f₂) = f₂ := by
    have hx : T₀ * x P ν 1 * e P t₂ = x P ν 0 * T₀ * e P t₂ - e P t₂ := by
      have h := x_mul_tau_left P (show t₂.1 = [] ++ i :: i :: [j] from rfl) (a := 0) rfl
      rw [if_pos rfl, sub_mul] at h
      conv_rhs => arg 2; rw [← h]
      abel
    calc T₀ * e P t₂ * (T₁ * e P s) * -(T₁ * e P t₂ * f₂)
        = -(T₀ * (T₁ * T₁ * e P t₂ * (e P t₂ * f₂))) := by
          simp only [mul_assoc, mul_neg, es₁', et₂', hee]
      _ = -(T₀ * x P ν 1 * e P t₂ * f₂ + x P ν 2 * (T₀ * f₂)) := by
          rw [ht₂_sq, hf₂, mul_assoc _ (e P t₂), hf₂, add_mul, mul_add, ← mul_assoc,
            mul_assoc (T₀ * x P ν 1) (e P t₂), hf₂, ← mul_assoc T₀ (x P ν 2),
            tau_mul_x P (show (2 : ℕ) ≠ 0 by decide) (show (2 : ℕ) ≠ 0 + 1 by decide), mul_assoc,
            mul_assoc]
      _ = f₂ := by
          rw [hx, sub_mul, hf₂, mul_assoc _ (e P t₂), hf₂, mul_assoc, h2τ, mul_zero, mul_zero,
            zero_sub, add_zero, neg_neg]
  have v₁u₂ : T₁ * e P t₁ * (T₀ * e P s) * -(T₁ * e P t₂ * f₂) = 0 := by
    calc T₁ * e P t₁ * (T₀ * e P s) * -(T₁ * e P t₂ * f₂)
        = -(T₁ * T₀ * T₁ * e P t₂ * (e P t₂ * f₂)) := by
          simp only [mul_assoc, mul_neg, et₁', es₁', hee]
      _ = -(T₀ * T₁ * (T₀ * f₂)) := by
          rw [← ht₂_braid, hf₂, mul_assoc _ (e P t₂), hf₂, mul_assoc]
      _ = 0 := by rw [h2τ, mul_zero, neg_zero]
  have v₂u₁ : T₀ * e P t₂ * (T₁ * e P s) * (T₀ * e P t₁ * f₁) = 0 := by
    calc T₀ * e P t₂ * (T₁ * e P s) * (T₀ * e P t₁ * f₁)
        = T₀ * T₁ * T₀ * e P t₁ * (e P t₁ * f₁) := by
          simp only [mul_assoc, et₂', es₀', hee]
      _ = T₁ * T₀ * (T₁ * f₁) := by
          rw [ht₁_braid, hf₁, mul_assoc _ (e P t₁), hf₁, mul_assoc]
      _ = 0 := by rw [h1τ, mul_zero]
  have hmain := GradedProjective.K0.of_ofIdempotent_eq_sum (𝒜 := degreePiece P ν) (a := 0)
    (he := e_mem_degreePiece P s) (hee := e_mul_self P s) (b := fun _ : Bool => -(D.d i : ℤ))
    (f := f) (hf := fun r => by cases r; exacts [h2f, h1f])
    (hff := fun r => by cases r; exacts [h2ff, h1ff]) u v
    (fun r => by rw [hd]; cases r; exacts [neg_mem u₂deg, u₁deg])
    (fun r => by rw [hd']; cases r; exacts [v₂deg, v₁deg])
    (fun r => by
      cases r
      · show e P s * -(T₁ * e P t₂ * f₂) = -(T₁ * e P t₂ * f₂)
        simp only [mul_neg, mul_assoc, es₁', hee]
      · show e P s * (T₀ * e P t₁ * f₁) = T₀ * e P t₁ * f₁
        simp only [mul_assoc, es₀', hee])
    (fun r => by
      cases r
      · show -(T₁ * e P t₂ * f₂) * f₂ = -(T₁ * e P t₂ * f₂)
        rw [neg_mul, mul_assoc _ f₂, h2ff]
      · show T₀ * e P t₁ * f₁ * f₁ = T₀ * e P t₁ * f₁
        rw [mul_assoc _ f₁, h1ff])
    (fun r => by
      cases r
      · show f₂ * (T₀ * e P t₂ * (T₁ * e P s)) = T₀ * e P t₂ * (T₁ * e P s)
        rw [← mul_assoc, h2ft]
      · show f₁ * (T₁ * e P t₁ * (T₀ * e P s)) = T₁ * e P t₁ * (T₀ * e P s)
        rw [← mul_assoc, h1ft])
    (fun r => by cases r <;> simp [v, mul_assoc, e_mul_self]) hsum
    (fun r r' => by
      cases r <;> cases r'
      exacts [v₂u₂, v₂u₁, v₁u₂, v₁u₁])
  have hν₁ : seqWeight [(j, 1), (i, 2)] = ν := by
    show Finsupp.single j 1 + (Finsupp.single i 2 + 0) =
      Finsupp.single i 1 + (Finsupp.single j 1 + (Finsupp.single i 1 + 0))
    rw [show (2 : ℕ) = 1 + 1 from rfl, Finsupp.single_add]
    abel
  have hν₂ : seqWeight [(i, 2), (j, 1)] = ν := by
    show Finsupp.single i 2 + (Finsupp.single j 1 + 0) =
      Finsupp.single i 1 + (Finsupp.single j 1 + (Finsupp.single i 1 + 0))
    rw [show (2 : ℕ) = 1 + 1 from rfl, Finsupp.single_add]
    abel
  have hs' : reflectedSeqIdempotent P [(i, 1), (j, 1), (i, 1)] = e P s :=
    seqIdempotent_map_one P [i, j, i] rfl s rfl
  have e₀ : K0.of P (seqModule P [(i, 1), (j, 1), (i, 1)]) =
      K0.of P (ofIdempotent 0 (e P s) (e_mem_degreePiece P s) (e_mul_self P s)) :=
    K0.of_eq_of_presentation P rfl _ _ (Equiv.refl Unit) (fun _ => by
      show (0 : ℤ) = -(D.d i * (1 : ℕ).choose 2 + (D.d j * (1 : ℕ).choose 2 +
        (D.d i * (1 : ℕ).choose 2 + 0)))
      simp) fun _ _ => by rw [weightCast_rfl]; exact hs'.symm
  have e₁ : K0.of P (seqModule P [(j, 1), (i, 2)]) =
      K0.of P (ofIdempotent (-(D.d i : ℤ)) f₁ h1f h1ff) :=
    K0.of_eq_of_presentation P hν₁ _ _ (Equiv.refl Unit) (fun _ => by
      show (-(D.d i : ℤ)) = -(D.d j * (1 : ℕ).choose 2 + (D.d i * (2 : ℕ).choose 2 + 0))
      simp) fun _ _ => (seqIdempotent_one_two P hν₁ t₁ rfl).symm
  have e₂ : K0.of P (seqModule P [(i, 2), (j, 1)]) =
      K0.of P (ofIdempotent (-(D.d i : ℤ)) f₂ h2f h2ff) :=
    K0.of_eq_of_presentation P hν₂ _ _ (Equiv.refl Unit) (fun _ => by
      show (-(D.d i : ℤ)) = -(D.d i * (2 : ℕ).choose 2 + (D.d j * (1 : ℕ).choose 2 + 0))
      simp) fun _ _ => (seqIdempotent_two_one P hν₂ t₂ rfl).symm
  rw [e₀, e₁, e₂, K0.of, K0.of, K0.of, hmain, Fintype.sum_bool, map_add, add_comm]
  rfl

end field

section graph

variable {G : SimpleGraph I} {i j : I} [Field k]

open scoped Classical in
/-- The Serre relations for the parameters of Khovanov and Lauda of a graph. -/
theorem of_seqModule_ofGraph (hij : i ≠ j) :
    let P := KLRParameters.khovanovLauda (CartanDatum.ofGraph G) k
    (¬ G.Adj i j →
        K0.of P (seqModule P [(i, 1), (j, 1)]) = K0.of P (seqModule P [(j, 1), (i, 1)])) ∧
      (G.Adj i j → K0.of P (seqModule P [(i, 1), (j, 1), (i, 1)]) =
        K0.of P (seqModule P [(i, 2), (j, 1)]) + K0.of P (seqModule P [(j, 1), (i, 2)])) := by
  intro P
  refine ⟨fun h => of_seqModule_comm P ?_ ?_, fun h => of_seqModule_serre P hij ?_ ?_⟩
  · simp [CartanDatum.dot, CartanDatum.ofGraph, hij, h]
  · simp [P, KLRParameters.khovanovLauda, CartanDatum.ofGraph, hij, h]
  · simp [CartanDatum.dot, CartanDatum.ofGraph, hij, h]
  · simp [P, KLRParameters.khovanovLauda, CartanDatum.ofGraph, hij, hij.symm, h, h.symm]

open scoped Classical in
/-- The Serre relations as identities of induction products. -/
theorem indProduct_ofGraph (hij : i ≠ j) :
    let P := KLRParameters.khovanovLauda (CartanDatum.ofGraph G) k
    let θ (i : I) (a : ℕ) : K0 P := K0.of P (seqModule P [(i, a)])
    (¬ G.Adj i j → indProduct P (θ i 1) (θ j 1) = indProduct P (θ j 1) (θ i 1)) ∧
      (G.Adj i j → indProduct P (indProduct P (θ i 1) (θ j 1)) (θ i 1) =
        indProduct P (θ i 2) (θ j 1) + indProduct P (θ j 1) (θ i 2)) := by
  intro P θ
  simp only [θ, ← of_seqModule_append, List.cons_append, List.nil_append]
  exact of_seqModule_ofGraph hij

end graph

end Canon.KLR
