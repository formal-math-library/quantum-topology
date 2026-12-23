import Canon.Lemmas.QuantumTeichmuller.Dilog.Mutation

/-!
# The `(h + 2)`-gon relations of mutation operators

For a pair of labels `i`, `j` of a seed with `ε i j = ±p`, `p = 0, 1, 2, 3`, and `ε j i = 0` or
`∓1`, the composite of `h + 2 = 4, 5, 6, 8` alternating mutation operators is a phase times any
unitary that intertwines the systems along the relabelling, if the first system has trivial
commutant.

## Main definitions

* `QuantumTeichmuller.IsGonPair`: the pairs of labels, with the sign of the first two steps.
* `QuantumTeichmuller.gonLength`, `QuantumTeichmuller.gonPerm`: length and relabelling.

## Main results

* `QuantumTeichmuller.xGon`, `QuantumTeichmuller.doubleGon`: the relations.
-/

open scoped BoundedContinuousFunction Real
open Cluster WeylSystem
open Complex (fockGoncharovPhiLine)

noncomputable section

namespace QuantumTeichmuller

variable {I : Type*} [DecidableEq I]

/-- A pair of labels with `s ε i j = p` and `s ε j i = -min p 1`, `p ≤ 3`, `s = ±1`. -/
structure IsGonPair (ε : Matrix I I ℤ) (i j : I) (p : ℕ) (s : ℤ) : Prop where
  /-- The labels differ. -/
  ne : i ≠ j
  /-- The type is one of `A₁ × A₁`, `A₂`, `B₂`, `G₂`. -/
  le : p ≤ 3
  /-- `s` is a sign. -/
  sign : s = 1 ∨ s = -1
  /-- The entry at `(i, j)`. -/
  fst : s * ε i j = p
  /-- The entry at `(j, i)`. -/
  snd : s * ε j i = -min (p : ℤ) 1

/-- The number `h + 2` of mutations. -/
def gonLength : ℕ → ℕ
  | 0 => 4
  | 1 => 5
  | 2 => 6
  | _ => 8

/-- The relabelling by which the gon closes. -/
def gonPerm (i j : I) (p : ℕ) : Equiv.Perm I :=
  if p = 1 then Equiv.swap i j else 1

/-- The relabelling is an involution. -/
theorem gonPerm_gonPerm (i j : I) (p : ℕ) (l : I) : gonPerm i j p (gonPerm i j p l) = l := by
  unfold gonPerm; split_ifs <;> simp

/-- The frames of the gon return up to the relabelling. -/
theorem cycleFrame_gonLength {ε : Matrix I I ℤ} {i j : I} {p : ℕ} {s : ℤ}
    (h : IsGonPair ε i j p s) {E : Type*} [AddCommGroup E] (v : I → E) :
    cycleFrame (s • ε) i j v (gonLength p) = v ∘ gonPerm i j p := by
  obtain ⟨hij, hp, -, h1, h2⟩ := h
  interval_cases p
  · simpa [gonLength, gonPerm] using (cycleFrame_zero (ε := s • ε) hij v (by simpa using h1)
      (by simpa using h2)).2.2.2
  · simpa [gonLength, gonPerm] using (cycleFrame_one (ε := s • ε) hij v (by simpa using h1)
      (by simpa using h2)).2.2.2.2
  · simpa [gonLength, gonPerm] using (cycleFrame_two (ε := s • ε) hij v (by simpa using h1)
      (by simpa using h2)).2.2.2.2.2
  · simpa [gonLength, gonPerm] using (cycleFrame_three (ε := s • ε) hij v (by simpa using h1)
      (by simpa using h2)).2.2.2.2.2.2.2

/-- Orthogonality to a vector passes along the frames. -/
theorem form_cycleFrame_eq_zero {E : Type*} [AddCommGroup E] [Module ℝ E] (B : E →ₗ[ℝ] ℝ)
    (ε : Matrix I I ℤ) (i j : I) {v : I → E} (hv : ∀ l, B (v l) = 0) (m : ℕ) (l : I) :
    B (cycleFrame ε i j v m l) = 0 := by
  induction m generalizing l with
  | zero => exact hv l
  | succ m ih => simp [cycleFrame, frameMutation, apply_ite B, map_zsmul, ih]

/-- Mutation commutes with the sign change of a matrix. -/
theorem matrixMutation_smul_sign (ε : Matrix I I ℤ) {s : ℤ} (hs : s = 1 ∨ s = -1) (k : I) :
    matrixMutation id (s • ε) k = s • matrixMutation id ε k := by
  ext p r
  rcases eq_or_ne p k with rfl | hp
  · simp [matrixMutation_row]
  rcases eq_or_ne r k with rfl | hr
  · simp [matrixMutation_col]
  rw [matrixMutation_apply_of_ne (s • ε) (t := 1) (Or.inl rfl) hp hr, Matrix.smul_apply,
    Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply,
    matrixMutation_apply_of_ne ε hs hp hr]
  rcases hs with rfl | rfl <;> simp
  all_goals ring

/-- The matrices along the sequence commute with the sign change. -/
theorem cycleMatrix_smul_sign (ε : Matrix I I ℤ) {s : ℤ} (hs : s = 1 ∨ s = -1) (i j : I) (m : ℕ) :
    cycleMatrix (s • ε) i j m = s • cycleMatrix ε i j m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [cycleMatrix, cycleMatrix, ih, matrixMutation_smul_sign _ hs]

/-- The matrices along the sequence are skew-symmetrisable by the same multipliers. -/
theorem skew_cycleMatrix {ε : Matrix I I ℤ} {d : I → ℝ} (hd : ∀ i, 0 < d i)
    (hskew : ∀ i j, d i * ε i j = -(d j * ε j i)) (i j : I) (m : ℕ) (a b : I) :
    d a * cycleMatrix ε i j m a b = -(d b * cycleMatrix ε i j m b a) := by
  induction m generalizing a b with
  | zero => exact hskew a b
  | succ m ih =>
    set δ := cycleMatrix ε i j m
    set k := cycleLabel i j m
    simp only [cycleMatrix]
    rcases eq_or_ne a k with rfl | ha
    · rw [matrixMutation_row, matrixMutation_col]; push_cast; linear_combination -ih k b
    rcases eq_or_ne b k with rfl | hb
    · rw [matrixMutation_row, matrixMutation_col]; push_cast; linear_combination -ih a k
    rw [matrixMutation_apply_of_ne δ (t := 1) (Or.inl rfl) ha hb,
      matrixMutation_apply_of_ne δ (t := 1) (Or.inl rfl) hb ha]
    push_cast
    simp only [one_mul]
    have e1 : d b * max (δ b k : ℝ) 0 = d k * max (-(δ k b : ℝ)) 0 := by
      rw [mul_max_of_nonneg _ _ (hd b).le, mul_max_of_nonneg _ _ (hd k).le, mul_zero, mul_zero]
      congr 1; linear_combination ih b k
    have e2 : d k * max (-(δ k a : ℝ)) 0 = d a * max (δ a k : ℝ) 0 := by
      rw [mul_max_of_nonneg _ _ (hd k).le, mul_max_of_nonneg _ _ (hd a).le, mul_zero, mul_zero]
      congr 1; linear_combination -ih k a
    linear_combination ih a b + (δ k a : ℝ) * e1 + max (-(δ k b : ℝ)) 0 * ih k a +
      max (-(δ k a : ℝ)) 0 * ih b k - (δ k b : ℝ) * e2

/-- The first two steps and the last ones carry opposite signs. -/
theorem sign_mul_cycleSign {s : ℤ} (hs : s = 1 ∨ s = -1) (m : ℕ) :
    s * cycleSign m = 1 ∨ s * cycleSign m = -1 := by
  rcases hs with rfl | rfl <;> simp [cycleSign] <;> omega

section Product

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {ω : LinearMap.BilinForm ℝ E} {W : E → H →L[ℂ] H}

/-- A function of modulus one of a generator is unitary. -/
theorem calculus_mul_star_mul (hW : WeylSystem ω W) (r : E) {f : ℝ →ᵇ ℂ} (hf : ∀ x, ‖f x‖ = 1)
    (T : H →L[ℂ] H) :
    (hW.group r).calculus f * (star ((hW.group r).calculus f) * T) = T := by
  rw [← mul_assoc, Unitary.mul_star_self_of_mem ((hW.group r).calculus_mem_unitary hf), one_mul]

/-- An entry of the first kind. -/
theorem calculus_signedDilog (hW : WeylSystem ω W) (φ : ℝ →ᵇ ℂ) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (r : E) : (hW.group r).calculus (signedDilog φ s) =
      (hW.group ((s : ℝ) • r)).calculus (if s = 1 then φ else star φ) := by
  rcases hs with rfl | rfl
  · simp
  · rw [hW.calculus_smul_vector]
    congr 1
    ext x
    simp [signedDilog]

/-- An entry of the second kind. -/
theorem calculus_signedDilog_neg (hW : WeylSystem ω W) (φ : ℝ →ᵇ ℂ) {s : ℤ}
    (hs : s = 1 ∨ s = -1) (r : E) : (hW.group (-r)).calculus (signedDilog φ (-s)) =
      star ((hW.group ((s : ℝ) • r)).calculus (if s = 1 then φ else star φ)) := by
  rw [calculus_signedDilog hW φ (by omega), ← map_star]
  rcases hs with rfl | rfl <;> simp

/-- **The product identity of a gon**: the transported functions multiply to one. -/
theorem generatorProd_gon (hW : WeylSystem ω W) {ħ : ℝ} (hħ : 0 < ħ) {d : I → ℝ}
    (hd : ∀ i, 0 < d i) {ε : Matrix I I ℤ} (hskew : ∀ i j, d i * ε i j = -(d j * ε j i))
    {i j : I} {p : ℕ} {s : ℤ} (h : IsGonPair ε i j p s) (v : I → E) {φ : I → ℝ →ᵇ ℂ}
    (hφ : (ω (v i) (v j) = 2 * π * ħ * ε i j / d j ∧ φ = fun l => fockGoncharovPhiLine (ħ / d l)) ∨
      (ω (v i) (v j) = -(2 * π * ħ * ε i j / d j) ∧
        φ = fun l => star (fockGoncharovPhiLine (ħ / d l)))) :
    hW.generatorProd ((List.range (gonLength p)).map fun m =>
      (signedDilog (φ (cycleLabel i j m)) (s * cycleSign m),
        cycleFrame (s • ε) i j v m (cycleLabel i j m))) = 1 := by
  obtain ⟨hij, hp, hs, h1, h2⟩ := h
  set ψ : I → ℝ →ᵇ ℂ := fun l => if s = 1 then φ l else star (φ l) with hψ
  have hunit : ∀ l x, ‖ψ l x‖ = 1 := fun l x => by
    have := div_pos hħ (hd l)
    rcases hφ with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp only [hψ] <;> split_ifs <;>
      simp [norm_fockGoncharovPhiLine this]
  have hε : (ε i j : ℝ) = s * p := by
    rcases hs with rfl | rfl <;>
      (rw [← Int.cast_natCast (R := ℝ) p, ← Int.cast_mul]; congr 1; omega)
  have hdj : p ≠ 0 → d j = p * d i := fun hp0 => by
    have h' : (ε j i : ℝ) = -(s : ℝ) := by
      rcases hs with rfl | rfl <;> (rw [← Int.cast_neg]; congr 1; omega)
    have := hskew i j
    rw [hε, h'] at this
    rcases hs with rfl | rfl <;> push_cast at this <;> linarith
  -- the oriented hypothesis of the identities
  have horient : p ≠ 0 →
      (ω ((s : ℝ) • v i) ((s : ℝ) • v j) = -(2 * π * (ħ / d i)) ∧
        ψ i = star (fockGoncharovPhiLine (ħ / d i)) ∧
            ψ j = star (fockGoncharovPhiLine (ħ / d i / p))) ∨
      (ω ((s : ℝ) • v i) ((s : ℝ) • v j) = 2 * π * (ħ / d i) ∧
        ψ i = fockGoncharovPhiLine (ħ / d i) ∧
            ψ j = fockGoncharovPhiLine (ħ / d i / p)) := fun hp0 => by
    have hj : ħ / d i / p = ħ / d j := by rw [hdj hp0, mul_comm, div_div]
    have hval : 2 * π * ħ * ε i j / d j = s * (2 * π * (ħ / d i)) := by
      have := (hd i).ne'
      have : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp0
      rw [hε, hdj hp0]
      field_simp
    rw [hj]
    rcases hφ with ⟨hω, rfl⟩ | ⟨hω, rfl⟩ <;> rcases hs with rfl | rfl <;>
      simp [hψ, hω, hval]
  have hone : ∀ m, m < 2 → s * cycleSign m = s := fun m hm => by simp [cycleSign, hm]
  have htwo : ∀ m, ¬m < 2 → s * cycleSign m = -s := fun m hm => by simp [cycleSign, hm]
  have hpos := fun l r => calculus_signedDilog hW (φ l) hs r
  have hneg := fun l r => calculus_signedDilog_neg hW (φ l) hs r
  have cancel := fun l r T => calculus_mul_star_mul hW r (hunit l) T
  have last := fun l r => Unitary.mul_star_self_of_mem
    ((hW.group r).calculus_mem_unitary (hunit l))
  -- the vector of a root in the rescaled basis
  have q : ∀ a b : ℤ, (hW.group ((s : ℝ) • (a • v i + b • v j))).calculus =
      (hW.group ((a : ℝ) • ((s : ℝ) • v i) + (b : ℝ) • ((s : ℝ) • v j))).calculus :=
    fun a b => hW.calculus_congr_vector (by
      rw [← Int.cast_smul_eq_zsmul ℝ a, ← Int.cast_smul_eq_zsmul ℝ b]; module)
  have q11 := q 1 1
  have q12 := q 1 2
  have q13 := q 1 3
  have q23 := q 2 3
  simp only [one_smul, Int.cast_one, Int.cast_ofNat] at q11 q12 q13 q23
  interval_cases p
  · obtain ⟨a1, a2, a3, -⟩ := cycleFrame_zero (ε := s • ε) hij v (by simpa using h1)
      (by simpa using h2)
    have h0 : ω ((s : ℝ) • v i) ((s : ℝ) • v j) = 0 := by
      rcases hφ with ⟨hω, -⟩ | ⟨hω, -⟩ <;> simp [hω, hε]
    have e : ∀ T, (hW.group ((s : ℝ) • v i)).calculus (ψ i) *
        ((hW.group ((s : ℝ) • v j)).calculus (ψ j) * T) =
        (hW.group ((s : ℝ) • v j)).calculus (ψ j) *
          ((hW.group ((s : ℝ) • v i)).calculus (ψ i) * T) := fun T => by
      rw [← mul_assoc, (hW.commute_calculus h0 _ _).eq, mul_assoc]
    simp only [gonLength, List.range_succ, List.range_zero, List.nil_append, List.cons_append,
      List.map_cons, List.map_nil, generatorProd, List.prod_cons, List.prod_nil, mul_one,
      cycleFrame.eq_1, cycleLabel, Nat.reduceMod, if_true, if_false, one_ne_zero,
      hone, htwo, Nat.reduceLT, zero_lt_two, one_lt_two, not_false_eq_true, a1, a2, a3, hpos, hneg]
    rw [e, cancel i, last j]
  · obtain ⟨a1, a2, a3, a4, -⟩ := cycleFrame_one (ε := s • ε) hij v (by simpa using h1)
      (by simpa using h2)
    have e := pentagon hW (div_pos hħ (hd i)) (u := (s : ℝ) • v i) (v := (s : ℝ) • v j)
      (φ := ψ i) ((horient one_ne_zero).imp (fun h => ⟨h.1, h.2.1⟩) (fun h => ⟨h.1, h.2.1⟩))
    have hij' : ψ j = ψ i := by
      rcases horient one_ne_zero with ⟨-, hi, hj⟩ | ⟨-, hi, hj⟩ <;> simp [hi, hj]
    simp only [hψ] at hij'
    simp only [gonLength, List.range_succ, List.range_zero, List.nil_append, List.cons_append,
      List.map_cons, List.map_nil, generatorProd, List.prod_cons, List.prod_nil, mul_one,
      cycleFrame.eq_1, cycleLabel, Nat.reduceMod, if_true, if_false, one_ne_zero,
      hone, htwo, Nat.reduceLT, zero_lt_two, one_lt_two, not_false_eq_true, a1, a2, a3, a4, hpos,
      hneg, q11, hij']
    simp only [← mul_assoc]
    rw [e]
    simp only [mul_assoc]
    rw [cancel i, cancel i, last i]
  · obtain ⟨a1, a2, a3, a4, a5, -⟩ := cycleFrame_two (ε := s • ε) hij v (by simpa using h1)
      (by simpa using h2)
    have e := hexagon hW (div_pos hħ (hd i)) (u := (s : ℝ) • v i) (v := (s : ℝ) • v j)
      (φ := ψ i) (φ' := ψ j) (by simpa using horient two_ne_zero)
    simp only [gonLength, List.range_succ, List.range_zero, List.nil_append, List.cons_append,
      List.map_cons, List.map_nil, generatorProd, List.prod_cons, List.prod_nil, mul_one,
      cycleFrame.eq_1, cycleLabel, Nat.reduceMod, if_true, if_false, one_ne_zero,
      hone, htwo, Nat.reduceLT, zero_lt_two, one_lt_two, not_false_eq_true, a1, a2, a3, a4, a5,
      hpos, hneg, q11, q12]
    simp only [← mul_assoc]
    rw [e]
    simp only [mul_assoc]
    rw [cancel i, cancel j, cancel i, last j]
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, -⟩ := cycleFrame_three (ε := s • ε) hij v
      (by simpa using h1) (by simpa using h2)
    have e := octagon hW (div_pos hħ (hd i)) (u := (s : ℝ) • v i) (v := (s : ℝ) • v j)
      (φ := ψ i) (φ' := ψ j) (by simpa using horient three_ne_zero)
    simp only [gonLength, List.range_succ, List.range_zero, List.nil_append, List.cons_append,
      List.map_cons, List.map_nil, generatorProd, List.prod_cons, List.prod_nil, mul_one,
      cycleFrame.eq_1, cycleLabel, Nat.reduceMod, if_true, if_false, one_ne_zero,
      hone, htwo, Nat.reduceLT, zero_lt_two, one_lt_two, not_false_eq_true, a1, a2, a3, a4, a5, a6,
      a7, hpos, hneg, q11, q12, q13, q23]
    simp only [← mul_assoc]
    rw [e]
    simp only [mul_assoc]
    rw [cancel i, cancel j, cancel i, cancel j, cancel i, last j]

/-- Two families of commuting factors may be multiplied separately. -/
theorem generatorProd_flatMap_pair (hW : WeylSystem ω W) (f g : ℕ → (ℝ →ᵇ ℂ) × E)
    (hc : ∀ a b, ω (g a).2 (f b).2 = 0) (n : ℕ) :
    hW.generatorProd ((List.range n).flatMap fun m => [f m, g m]) =
      hW.generatorProd ((List.range n).map f) * hW.generatorProd ((List.range n).map g) := by
  induction n with
  | zero => simp [generatorProd]
  | succ n ih =>
    have hcn : Commute (hW.generatorProd ((List.range n).map g))
        ((hW.group (f n).2).calculus (f n).1) := by
      refine Commute.list_prod_left _ _ fun T hT => ?_
      simp only [List.mem_map] at hT
      obtain ⟨_, ⟨a, -, rfl⟩, rfl⟩ := hT
      exact hW.commute_calculus (hc a n) _ _
    simp [List.range_succ, generatorProd_append, ih]
    simp [generatorProd] at hcn ⊢
    simp only [mul_assoc]
    congr 1
    rw [← mul_assoc, hcn.eq, mul_assoc]

end Product

variable [Fintype I]

omit [DecidableEq I] [Fintype I] in
/-- The composite of maps acting on the two halves separately does so. -/
theorem compositeMap_prodMap (A B : ℕ → (I → ℝ) →ₗ[ℝ] I → ℝ) (n : ℕ) :
    compositeMap (fun m => (A m).prodMap (B m)) n =
      (compositeMap A n).prodMap (compositeMap B n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [compositeMap, ih, LinearMap.prodMap_comp]; rfl

variable {ħ : ℝ} {ε : Matrix I I ℤ} {d : I → ℝ} {i j : I} {p : ℕ} {s : ℤ}

/-- The composite monomial map moves the frame `x` along the cycle. -/
theorem compositeMap_monomialMap (hs : s = 1 ∨ s = -1) (m : ℕ) (l : I) :
    compositeMap (fun m => monomialMap ((s * cycleSign m) • cycleMatrix ε i j m)
      (cycleLabel i j m)) m (xFrame l) = cycleFrame (s • ε) i j xFrame m l := by
  induction m generalizing l with
  | zero => rfl
  | succ m ih =>
    rw [compositeMap, LinearMap.comp_apply, monomialMap_xFrame, map_frameMutation, cycleFrame,
      cycleMatrix_smul_sign ε hs, smul_smul, mul_comm (cycleSign m)]
    congr 1
    exact funext ih

/-- The composite monomial map is the relabelling. -/
theorem compositeMap_monomialMap_gonLength (h : IsGonPair ε i j p s) :
    compositeMap (fun m => monomialMap ((s * cycleSign m) • cycleMatrix ε i j m)
      (cycleLabel i j m)) (gonLength p) = LinearMap.funLeft ℝ ℝ (gonPerm i j p) := by
  refine (Pi.basisFun ℝ I).ext fun l => ?_
  rw [Pi.basisFun_apply, ← xFrame.eq_def, compositeMap_monomialMap h.sign,
    cycleFrame_gonLength h]
  ext q
  simp only [LinearMap.funLeft_apply, Function.comp_apply, xFrame, Pi.single_apply]
  congr 1
  exact propext ⟨fun e => by rw [e, gonPerm_gonPerm], fun e => by rw [← e, gonPerm_gonPerm]⟩

/-- **The gon relations on the X-torus.** -/
theorem xGon (hħ : 0 < ħ) (hd : ∀ i, 0 < d i) (hskew : ∀ i j, d i * ε i j = -(d j * ε j i))
    (h : IsGonPair ε i j p s) {H : ℕ → Type*} [∀ m, NormedAddCommGroup (H m)]
    [∀ m, InnerProductSpace ℂ (H m)] [∀ m, CompleteSpace (H m)]
    {W : ∀ m, (I → ℝ) → H m →L[ℂ] H m}
    (hW : ∀ m, WeylSystem (xForm ħ (cycleMatrix ε i j m) d) (W m))
    {T : ∀ m, H (m + 1) →L[ℂ] H m}
    (hT : ∀ m < gonLength p, IsXMutationOperator ħ d (cycleMatrix ε i j m) (cycleLabel i j m)
      (hW m) (W (m + 1)) (T m))
    (hnorm : ∀ m < gonLength p, ∀ x, ‖T m x‖ = ‖x‖)
    (R : H (gonLength p) ≃ₗᵢ[ℂ] H 0)
    (hR : ∀ v x, R (W (gonLength p) v x) = W 0 (v ∘ gonPerm i j p) (R x))
    (hschur : ∀ S : H 0 →L[ℂ] H 0, (∀ v, Commute S (W 0 v)) → ∃ a : ℂ, S = a • 1) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ x, composite T (gonLength p) x = a • R x := by
  refine exists_composite_eq_smul hW
    (L := fun m => monomialMap ((s * cycleSign m) • cycleMatrix ε i j m) (cycleLabel i j m))
    (l := fun m => [(signedDilog (fockGoncharovPhiLine (ħ / d (cycleLabel i j m)))
        (s * cycleSign m),
      xFrame (cycleLabel i j m))])
    (fun m hm => (hT m hm).exists_signed hħ hd (skew_cycleMatrix hd hskew i j m) (hW m)
      (sign_mul_cycleSign h.sign m)) hnorm (z := 1) ?_
    (compositeMap_monomialMap_gonLength h)
    (fun w => ⟨w ∘ gonPerm i j p, funext fun l => by simp [gonPerm_gonPerm]⟩) R hR hschur
  rw [one_smul]
  refine Eq.trans ?_ (generatorProd_gon (hW 0) hħ hd hskew h xFrame
    (Or.inl ⟨xForm_apply ħ ε d i j, rfl⟩))
  simp only [List.map_cons, List.map_nil, compositeMap_monomialMap h.sign, ← List.map_eq_flatMap]

/-- The composite monomial map of the double moves `x` along the cycle. -/
theorem compositeMap_doubleX (hs : s = 1 ∨ s = -1) (m : ℕ) (l : I) :
    compositeMap (fun m => doubleMap ((s * cycleSign m) • cycleMatrix ε i j m)
      (cycleLabel i j m)) m (doubleX l) = cycleFrame (s • ε) i j doubleX m l := by
  induction m generalizing l with
  | zero => rfl
  | succ m ih =>
    rw [compositeMap, LinearMap.comp_apply, doubleMap_doubleX, map_frameMutation, cycleFrame,
      cycleMatrix_smul_sign ε hs, smul_smul, mul_comm (cycleSign m)]
    congr 1
    exact funext ih

/-- The composite monomial map of the double moves `x̃` along the cycle. -/
theorem compositeMap_doubleXTilde (hd : ∀ i, 0 < d i)
    (hskew : ∀ i j, d i * ε i j = -(d j * ε j i)) (hs : s = 1 ∨ s = -1) (m : ℕ) (l : I) :
    compositeMap (fun m => doubleMap ((s * cycleSign m) • cycleMatrix ε i j m)
      (cycleLabel i j m)) m (doubleXTilde (cycleMatrix ε i j m) l) =
      cycleFrame (s • ε) i j (doubleXTilde ε) m l := by
  induction m generalizing l with
  | zero => rfl
  | succ m ih =>
    rw [compositeMap, LinearMap.comp_apply, show cycleMatrix ε i j (m + 1) =
      matrixMutation id (cycleMatrix ε i j m) (cycleLabel i j m) from rfl,
      doubleMap_doubleXTilde _ (sign_mul_cycleSign hs m)
        (diag_eq_zero hd (skew_cycleMatrix hd hskew i j m) _),
      map_frameMutation, cycleFrame, cycleMatrix_smul_sign ε hs, smul_smul,
      mul_comm (cycleSign m)]
    congr 1
    exact funext ih

/-- Monomial maps of the double compose to a relabelling on both halves as soon as they do so on
the first one, since they preserve the pairing. -/
theorem compositeMap_doubleMap_eq_funLeft (hħ : 0 < ħ) (hd : ∀ i, 0 < d i) {δ : ℕ → Matrix I I ℤ}
    (hδ : ∀ m a b, d a * δ m a b = -(d b * δ m b a)) (k : ℕ → I) {n : ℕ} {σ : Equiv.Perm I}
    (hσ : ∀ l, d (σ l) = d l)
    (h : compositeMap (fun m => monomialMap (δ m) (k m)) n = LinearMap.funLeft ℝ ℝ σ) :
    compositeMap (fun m => doubleMap (δ m) (k m)) n =
      (LinearMap.funLeft ℝ ℝ σ).prodMap (LinearMap.funLeft ℝ ℝ σ) := by
  unfold doubleMap
  rw [compositeMap_prodMap, h]
  congr 1
  set B := fun m => Fintype.linearCombination ℝ (dualFrameMutation (δ m) (k m)) with hB
  have hpair : ∀ (m : ℕ) (a w : I → ℝ), doublePairing ħ d
      (compositeMap (fun m => monomialMap (δ m) (k m)) m a) (compositeMap B m w) =
        doublePairing ħ d a w := by
    intro m
    induction m with
    | zero => intro a w; rfl
    | succ m ih =>
      intro a w
      rw [compositeMap, compositeMap, LinearMap.comp_apply, LinearMap.comp_apply, ih, hB]
      exact doublePairing_monomialMap hd (hδ m) _ _ _
  refine LinearMap.ext fun w => funext fun q => ?_
  have e := hpair n (xFrame (σ q)) w
  rw [h, doublePairing_xFrame_left,
    show LinearMap.funLeft ℝ ℝ σ (xFrame (σ q)) = xFrame q by
      ext r
      simp only [LinearMap.funLeft_apply, xFrame, Pi.single_apply, EmbeddingLike.apply_eq_iff_eq],
    doublePairing_xFrame_left, hσ] at e
  have := hd q
  exact mul_left_cancel₀ (by positivity) e

/-- The composite monomial map of the double is the relabelling. -/
theorem compositeMap_doubleMap_gonLength (hħ : 0 < ħ) (hd : ∀ i, 0 < d i)
    (hskew : ∀ i j, d i * ε i j = -(d j * ε j i)) (h : IsGonPair ε i j p s)
    (hperm : ∀ l, d (gonPerm i j p l) = d l) :
    compositeMap (fun m => doubleMap ((s * cycleSign m) • cycleMatrix ε i j m)
      (cycleLabel i j m)) (gonLength p) =
      (LinearMap.funLeft ℝ ℝ (gonPerm i j p)).prodMap
        (LinearMap.funLeft ℝ ℝ (gonPerm i j p)) :=
  compositeMap_doubleMap_eq_funLeft hħ hd
    (fun m a b => by
      simp only [Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
      linear_combination ((s : ℝ) * cycleSign m) * skew_cycleMatrix hd hskew i j m a b)
    (cycleLabel i j) hperm (compositeMap_monomialMap_gonLength h)

/-- **The gon relations on the double.** -/
theorem doubleGon (hħ : 0 < ħ) (hd : ∀ i, 0 < d i) (hskew : ∀ i j, d i * ε i j = -(d j * ε j i))
    (h : IsGonPair ε i j p s) {H : ℕ → Type*} [∀ m, NormedAddCommGroup (H m)]
    [∀ m, InnerProductSpace ℂ (H m)] [∀ m, CompleteSpace (H m)]
    {W : ∀ m, (I → ℝ) × (I → ℝ) → H m →L[ℂ] H m}
    (hW : ∀ m, WeylSystem (doubleForm ħ (cycleMatrix ε i j m) d) (W m))
    {T : ∀ m, H (m + 1) →L[ℂ] H m}
    (hT : ∀ m < gonLength p, IsDoubleMutationOperator ħ d (cycleMatrix ε i j m)
      (cycleLabel i j m) (hW m) (W (m + 1)) (T m))
    (hnorm : ∀ m < gonLength p, ∀ x, ‖T m x‖ = ‖x‖)
    (R : H (gonLength p) ≃ₗᵢ[ℂ] H 0)
    (hR : ∀ v x, R (W (gonLength p) v x) =
      W 0 (v.1 ∘ gonPerm i j p, v.2 ∘ gonPerm i j p) (R x))
    (hschur : ∀ S : H 0 →L[ℂ] H 0, (∀ v, Commute S (W 0 v)) → ∃ a : ℂ, S = a • 1) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ x, composite T (gonLength p) x = a • R x := by
  have hperm : ∀ l, d (gonPerm i j p l) = d l := fun l => by
    unfold gonPerm
    split_ifs with hp
    · subst hp
      have h1 := h.fst
      have h2 := h.snd
      have hdd : d i = d j := by
        have := hskew i j
        rcases h.sign with rfl | rfl
        · have e1 : ε i j = 1 := by simpa using h1
          have e2 : ε j i = -1 := by simpa using h2
          rw [e1, e2] at this; push_cast at this; linarith
        · have e1 : ε i j = -1 := by simp at h1; omega
          have e2 : ε j i = 1 := by simpa using h2
          rw [e1, e2] at this; push_cast at this; linarith
      rcases eq_or_ne l i with rfl | hi
      · simp [hdd]
      rcases eq_or_ne l j with rfl | hj
      · simp [hdd]
      · rw [Equiv.swap_apply_of_ne_of_ne hi hj]
    · rfl
  refine exists_composite_eq_smul hW
    (L := fun m => doubleMap ((s * cycleSign m) • cycleMatrix ε i j m) (cycleLabel i j m))
    (l := fun m => [(signedDilog (fockGoncharovPhiLine (ħ / d (cycleLabel i j m)))
        (s * cycleSign m),
      doubleX (cycleLabel i j m)),
      (signedDilog (star (fockGoncharovPhiLine (ħ / d (cycleLabel i j m)))) (s * cycleSign m),
        doubleXTilde (cycleMatrix ε i j m) (cycleLabel i j m))])
    (fun m hm => (hT m hm).exists_signed hħ hd (skew_cycleMatrix hd hskew i j m) (hW m)
      (sign_mul_cycleSign h.sign m)) hnorm (z := 1) ?_
    (compositeMap_doubleMap_gonLength hħ hd hskew h hperm)
    (fun w => ⟨(w.1 ∘ gonPerm i j p, w.2 ∘ gonPerm i j p), by
      ext l <;> simp [gonPerm_gonPerm]⟩) R hR hschur
  rw [one_smul]
  simp only [List.map_cons, List.map_nil, compositeMap_doubleX h.sign,
    compositeMap_doubleXTilde hd hskew h.sign]
  have horth : ∀ (a b : ℕ) (k l : I), doubleForm ħ ε d
      (cycleFrame (s • ε) i j (doubleXTilde ε) a k) (cycleFrame (s • ε) i j doubleX b l) = 0 :=
    fun a b k l => form_cycleFrame_eq_zero
      ((doubleForm ħ ε d).flip (cycleFrame (s • ε) i j doubleX b l)) _ i j
      (fun k => form_cycleFrame_eq_zero (doubleForm ħ ε d (doubleXTilde ε k)) _ i j
        (fun l => doubleForm_xTilde_x ħ ε d k l) b l) a k
  rw [generatorProd_flatMap_pair (hW 0)
      (fun m => (signedDilog (fockGoncharovPhiLine (ħ / d (cycleLabel i j m))) (s * cycleSign m),
        cycleFrame (s • ε) i j doubleX m (cycleLabel i j m)))
      (fun m => (signedDilog (star (fockGoncharovPhiLine (ħ / d (cycleLabel i j m))))
          (s * cycleSign m),
        cycleFrame (s • ε) i j (doubleXTilde ε) m (cycleLabel i j m)))
      (fun a b => horth a b _ _),
    generatorProd_gon (hW 0) hħ hd hskew h doubleX (Or.inl ⟨doubleForm_x_x ħ ε d i j, rfl⟩),
    generatorProd_gon (hW 0) hħ hd hskew h (doubleXTilde ε)
      (Or.inr ⟨doubleForm_xTilde_xTilde hd hskew i j, rfl⟩), mul_one]

end QuantumTeichmuller
