import Canon.Lemmas.QuantumGroup.ClusterRealisation.DilogExpansion
import Canon.Lemmas.Skein.QuantumTorus

/-!
# The factorisation in a quantum torus

Two words of exponents of a quantum torus, orthogonal to each other, in each of which the form on
an earlier and a later exponent is the negated Cartan entry of their nodes, give two path-sum
families. The product over root vectors of these families is the product of the quantum
dilogarithms of the monomials of all pairs of exponents of a common node: the pairs in the order
of the second word, then of the first.

## Main result

* `theta_exponentWord`: this identity in the power series over the quantum torus, the monomials
  being placed at their degree.
-/

open PowerSeries NoncommutativeDilog QuantumGroup.TypeAStraightening Skein

namespace QuasiRFactorisation

/-- Minus the Cartan matrix entry of the chain. -/
def negCartan (i j : ℕ) : ℤ :=
  if i = j then -2 else if i + 1 = j ∨ j + 1 = i then 1 else 0

variable {k : Type*} [Field k] (t : kˣ) {Λ : Type*} [AddCommGroup Λ] (ω : Λ →+ Λ →+ ℤ)
  (φ : Λ →+ ℤ)

/-- The monomial `e a`, placed at the degree of `a`. -/
noncomputable def gradedMonomial (a : Λ) : (QuantumTorus k t ω)⟦X⟧ :=
  monomial (φ a).toNat (QuantumTorus.e t ω a)

/-- A word of exponents of the nodes `< n`: the degrees are positive, and an earlier exponent
pairs with a later one by the negated Cartan entry. -/
structure IsExponentWord (n : ℕ) (l : List (ℕ × Λ)) : Prop where
  lt : ∀ p ∈ l, p.1 < n
  pos : ∀ p ∈ l, 0 < φ p.2
  pairwise : l.Pairwise fun p r => ω p.2 r.2 = negCartan p.1 r.1

/-- The family of path sums of a word of exponents. -/
noncomputable def exponentFamily (l : List (ℕ × Λ)) : ℕ → (QuantumTorus k t ω)⟦X⟧ :=
  wordFamily (l.map fun p => (p.1, gradedMonomial t ω φ p.2))

variable {t ω φ}

/-- The scalar of a letter is a power of the parameter. -/
theorem letterScalar_eq (i j : ℕ) :
    letterScalar ((t : k) ^ 2) i j = ((t ^ (2 * negCartan i j) : kˣ) : k) := by
  unfold letterScalar negCartan
  split_ifs <;> simp [zpow_ofNat, ← pow_mul]

/-- Scalars pass through the placement at a degree. -/
theorem monomial_smul {A : Type*} [Semiring A] [Module k A] (c : k) (x : A) (d : ℕ) :
    monomial d (c • x) = c • monomial d x := by
  ext j
  rw [coeff_monomial]
  show _ = c • coeff j (monomial d x)
  rw [coeff_monomial]
  split <;> simp

/-- Placed monomials of positive degree have no constant term. -/
theorem constantCoeff_gradedMonomial {a : Λ} (h : 0 < φ a) :
    constantCoeff (gradedMonomial t ω φ a) = 0 := by
  rw [gradedMonomial, ← coeff_zero_eq_constantCoeff_apply, coeff_monomial, if_neg (by omega)]

/-- The product of two placed monomials. -/
theorem gradedMonomial_mul {a b : Λ} (ha : 0 < φ a) (hb : 0 < φ b) :
    gradedMonomial t ω φ a * gradedMonomial t ω φ b =
      ((t ^ ω a b : kˣ) : k) • gradedMonomial t ω φ (a + b) := by
  rw [gradedMonomial, gradedMonomial, gradedMonomial, monomial_mul_monomial, QuantumTorus.e_mul_e,
    monomial_smul, map_add, Int.toNat_add ha.le hb.le]

/-- Two placed monomials commute up to a power of the parameter. -/
theorem gradedMonomial_comm (hω : ∀ a b, ω b a = -ω a b) {a b : Λ} (ha : 0 < φ a) (hb : 0 < φ b) :
    gradedMonomial t ω φ a * gradedMonomial t ω φ b =
      ((t ^ (2 * ω a b) : kˣ) : k) • (gradedMonomial t ω φ b * gradedMonomial t ω φ a) := by
  rw [gradedMonomial_mul ha hb, gradedMonomial_mul hb ha, hω a b, smul_smul, ← Units.val_mul,
    ← zpow_add, add_comm b a]
  congr 3
  ring

/-- Orthogonal placed monomials commute. -/
theorem commute_gradedMonomial (hω : ∀ a b, ω b a = -ω a b) {a b : Λ} (ha : 0 < φ a)
    (hb : 0 < φ b) (h : ω a b = 0) :
    Commute (gradedMonomial t ω φ a) (gradedMonomial t ω φ b) := by
  rw [Commute, SemiconjBy, gradedMonomial_comm hω ha hb, h, mul_zero, zpow_zero, Units.val_one,
    one_smul]

/-- A sum of members of a list commutes with what each member commutes with. -/
theorem commute_wordFamily {A : Type*} [Ring A] [Algebra k A] {x : A⟦X⟧} {l : List (ℕ × A⟦X⟧)}
    (h : ∀ p ∈ l, Commute x p.2) (j : ℕ) : Commute x (wordFamily l j) := by
  rw [wordFamily_apply]
  exact Commute.list_sum_right _ _ (by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
    exact h p (List.mem_of_mem_filter hp))

/-- **The factorisation in a quantum torus**: for two orthogonal words of exponents the product
over root vectors is the product of the dilogarithms of the monomials of the pairs of exponents
of a common node. -/
theorem theta_exponentWord (hq : IsGeneric ((t : k) ^ 2)) (hω : ∀ a b, ω b a = -ω a b) {n : ℕ}
    {lW lM : List (ℕ × Λ)} (hW : IsExponentWord ω φ n lW) (hM : IsExponentWord ω φ n lM)
    (hWM : ∀ p ∈ lW, ∀ r ∈ lM, ω p.2 r.2 = 0) :
    theta ((t : k) ^ 2) (exponentFamily t ω φ lW) (fun j => -exponentFamily t ω φ lM j) n =
      (lM.flatMap fun r => (lW.filter fun p => p.1 = r.1).map fun p =>
        dilog ((t : k) ^ 2) (gradedMonomial t ω φ (p.2 + r.2))).prod := by
  set g := gradedMonomial t ω φ with hg
  set q := (t : k) ^ 2 with hqdef
  set LW := lW.map fun p => (p.1, g p.2) with hLW
  set LM := lM.map fun p => (p.1, -g p.2) with hLM
  have hrel : ∀ {l : List (ℕ × Λ)}, IsExponentWord ω φ n l → ∀ (c : k),
      (l.map fun p => (p.1, c • g p.2)).Pairwise fun p r =>
        p.2 * r.2 = letterScalar q p.1 r.1 • (r.2 * p.2) := by
    intro l hl c
    rw [List.pairwise_map]
    refine hl.pairwise.imp_of_mem fun {p r} hp hr h => ?_
    rw [smul_mul_smul_comm, smul_mul_smul_comm, hg,
      gradedMonomial_comm hω (hl.pos p hp) (hl.pos r hr), h, smul_comm, hqdef,
      letterScalar_eq]
  have hz : IsChainSerre q (fun _ => (0 : (QuantumTorus k t ω)⟦X⟧)) :=
    ⟨fun _ _ _ => Commute.zero_left _, fun _ => by simp, fun _ => by simp⟩
  have wW : IsWord q (fun _ => 0) n LW := by
    refine ⟨?_, ?_, fun _ _ _ => Commute.zero_left _, ?_⟩
    · intro p hp
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
      exact hW.lt r hr
    · intro p hp
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
      exact constantCoeff_gradedMonomial (hW.pos r hr)
    · simpa using hrel hW 1
  have hWser := (wordProd_eq_theta hq hz wW).1
  have wM : IsWord q (wordFamily LW) n LM := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
      exact hM.lt r hr
    · intro p hp
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
      rw [map_neg, hg, constantCoeff_gradedMonomial (hM.pos r hr), neg_zero]
    · intro p hp a
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
      refine (commute_wordFamily (k := k) (fun x hx => ?_) a).symm
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
      exact ((commute_gradedMonomial hω (hW.pos w hw) (hM.pos r hr) (hWM w hw r hr)).neg_right).symm
    · simpa using hrel hM (-1)
  have hneg : (fun j => -exponentFamily t ω φ lM j) = wordFamily LM := by
    funext j
    rw [exponentFamily, wordFamily_apply, wordFamily_apply, List.sum_neg, hLM, List.filter_map,
      List.filter_map]
    simp [List.map_map, Function.comp_def, hg]
  rw [show exponentFamily t ω φ lW = wordFamily LW from rfl, hneg,
    ← (wordProd_eq_theta hq hWser wM).2.2.2]
  rw [wordProd_expand hq.pow_ne_one (W := fun i => (LW.filter fun p => p.1 = i).map Prod.snd)
    (fun i => wordFamily_apply LW i) wM.constantCoeff_eq]
  · rw [hLM, List.flatMap_map]
    congr 1
    refine List.flatMap_congr fun r hr => ?_
    rw [hLW, List.filter_map]
    simp only [List.map_map, Function.comp_def]
    refine List.map_congr_left fun p hp => ?_
    have hp' := List.mem_of_mem_filter hp
    rw [mul_neg, neg_neg, hg, gradedMonomial_mul (hW.pos p hp') (hM.pos r hr), hWM p hp' r hr,
      zpow_zero, Units.val_one, one_smul]
  · intro p hp w hw
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 (List.mem_of_mem_filter hx)
    exact ((commute_gradedMonomial hω (hW.pos v hv) (hM.pos r hr) (hWM v hv r hr)).neg_right).symm
  · intro p _
    rw [hLW, List.filter_map]
    simp only [List.map_map, Function.comp_def, List.pairwise_map]
    refine ((hW.pairwise.filter _).imp_of_mem fun {a b} ha hb h => ?_)
    simp only [List.mem_filter, decide_eq_true_eq] at ha hb
    have hab : g a.2 * g b.2 = (q ^ 2)⁻¹ • (g b.2 * g a.2) := by
      rw [hg, gradedMonomial_comm hω (hW.pos a ha.1) (hW.pos b hb.1), h,
        ← letterScalar_eq a.1 b.1, letterScalar, if_pos (ha.2.trans hb.2.symm)]
    rw [hab, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hq.ne_zero), one_smul]

end QuasiRFactorisation
