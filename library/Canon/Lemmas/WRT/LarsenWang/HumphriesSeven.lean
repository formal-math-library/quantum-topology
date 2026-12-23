import Canon.Lemmas.WRT.LarsenWang.ChainShift
import Canon.Lemmas.WRT.LarsenWang.TorusDensity
import Canon.Surface.HumphriesSystem

/-!
# Density from twists about Humphries curves at primes at least seven

Twists about curves in the pattern of Humphries' system, braided when the curves meet and
commuting otherwise, are conjugate along every path of two or three curves. So the block of
length two found in the chain of the first four curves and the top colour of one curve spread to
all meeting pairs, and the twists are dense in the unitary group.

## Main results

* `WRT.LarsenWang.forall_unitary_mem_of_humphries_seven`
-/

noncomputable section

namespace WRT.LarsenWang

open Matrix JonesRep Polynomial
open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n] {A : ℂˣ} {m : ℕ}

/-- The operator of a product of matrices applied to a vector. -/
lemma toEuclideanLin_mul_apply (x y : Matrix n n ℂ) (v : EuclideanSpace ℂ n) :
    Matrix.toEuclideanLin (x * y) v = Matrix.toEuclideanLin x (Matrix.toEuclideanLin y v) :=
  LinearMap.congr_fun (map_mul (Matrix.toLpLinAlgEquiv 2) x y) v

/-- Intertwined elements have intertwined polynomials. -/
lemma semiconjBy_aeval {u s t : Matrix n n ℂ} (h : SemiconjBy u s t) (R : ℂ[X]) :
    SemiconjBy u (aeval s R) (aeval t R) := by
  induction R using Polynomial.induction_on' with
  | add P P' hP hP' => simpa only [map_add] using hP.add_right hP'
  | monomial k c =>
    simpa only [aeval_monomial] using
      (show SemiconjBy u (algebraMap ℂ _ c) (algebraMap ℂ _ c) from
        (Algebra.commutes c u).symm).mul_right (h.pow_right k)

/-- A unitary intertwiner gives one backwards. -/
lemma semiconjBy_star {u s t : Matrix n n ℂ} (hu : star u * u = 1) (h : SemiconjBy u s t) :
    SemiconjBy (star u) t s :=
  calc star u * t = star u * (t * (u * star u)) := by rw [mul_eq_one_comm.1 hu, mul_one]
    _ = star u * (t * u) * star u := by simp only [mul_assoc]
    _ = s * star u := by rw [← h.eq, ← mul_assoc, hu, one_mul]

/-- An eigenvector is moved by an invertible intertwiner to an eigenvector. -/
lemma exists_eigen_of_semiconjBy {u x y : Matrix n n ℂ} (hu : star u * u = 1)
    (hxy : SemiconjBy u x y) {l : ℂ}
    (h : ∃ v, v ≠ 0 ∧ Matrix.toEuclideanLin x v = l • v) :
    ∃ v, v ≠ 0 ∧ Matrix.toEuclideanLin y v = l • v := by
  obtain ⟨v, hv0, hv⟩ := h
  refine ⟨Matrix.toEuclideanLin u v, fun e => hv0 ?_, ?_⟩
  · have e' := congrArg (Matrix.toEuclideanLin (star u)) e
    rwa [← toEuclideanLin_mul_apply, hu, map_zero,
      show Matrix.toEuclideanLin (1 : Matrix n n ℂ) v = v from
        LinearMap.congr_fun (map_one (Matrix.toLpLinAlgEquiv 2)) v] at e'
  · rw [← toEuclideanLin_mul_apply, ← hxy.eq, toEuclideanLin_mul_apply, hv, map_smul]

/-- A pair with a vector of colour one that the second curve does not raise is moved by an
invertible intertwiner to such a pair. -/
lemma exists_two_of_semiconjBy {u x y x' y' : Matrix n n ℂ} (hu : star u * u = 1)
    (hx : SemiconjBy u x x') (hy : SemiconjBy u y y')
    (h : ∃ v, v ≠ 0 ∧ Matrix.toEuclideanLin x v = colourValue A (1 : ℕ) • v ∧
      colourProj A m (Matrix.toEuclideanLin x) 2 (Matrix.toEuclideanLin y v) = 0) :
    ∃ v, v ≠ 0 ∧ Matrix.toEuclideanLin x' v = colourValue A (1 : ℕ) • v ∧
      colourProj A m (Matrix.toEuclideanLin x') 2 (Matrix.toEuclideanLin y' v) = 0 := by
  obtain ⟨v, hv0, hv, hk⟩ := h
  refine ⟨Matrix.toEuclideanLin u v, fun e => hv0 ?_, ?_, ?_⟩
  · have e' := congrArg (Matrix.toEuclideanLin (star u)) e
    rwa [← toEuclideanLin_mul_apply, hu, map_zero,
      show Matrix.toEuclideanLin (1 : Matrix n n ℂ) v = v from
        LinearMap.congr_fun (map_one (Matrix.toLpLinAlgEquiv 2)) v] at e'
  · rw [← toEuclideanLin_mul_apply, ← hx.eq, toEuclideanLin_mul_apply, hv, map_smul]
  · unfold colourProj at hk ⊢
    split_ifs at hk ⊢ with h2
    · rw [← toEuclideanLin_mul_apply, ← hy.eq, toEuclideanLin_mul_apply,
        ← toEuclideanLin_aeval, ← toEuclideanLin_mul_apply, ← (semiconjBy_aeval hx _).eq,
        toEuclideanLin_mul_apply, toEuclideanLin_aeval, hk, map_zero]
    · exact LinearMap.zero_apply _

/-- **Density from twists about Humphries curves**, at primes at least seven. A closed
multiplicative star-stable set of unitary matrices with the scalars that contains twists with
scalar commutant about curves meeting in the pattern of Humphries' system, one of which reaches
the top colour, is the unitary group. -/
theorem forall_unitary_mem_of_humphries_seven {H : Set (Matrix n n ℂ)} (hcl : IsClosed H)
    (hmul : ∀ a ∈ H, ∀ b ∈ H, a * b ∈ H) (hu : ∀ u ∈ H, star u * u = 1)
    (hstar : ∀ u ∈ H, star u ∈ H)
    (hsc : ∀ c : ℂ, ‖c‖ = 1 → c • (1 : Matrix n n ℂ) ∈ H)
    (hp : (2 * m + 1).Prime) (h7 : 7 ≤ 2 * m + 1)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1)))
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * m + 1))
    {c : ℂ} (hc : c ≠ 0) {Q : ℂ[X]}
    (hQ : ∀ k < m, Q.eval (colourValue A k) = c * ζ ^ (2 * k + 1) ^ 2)
    {g : ℕ} (hg : 2 ≤ g) {X : ℕ → Matrix n n ℂ}
    (hx : ∀ i ∈ Finset.range (2 * g + 1), aeval (X i) Q ∈ H)
    (hirr : ∀ M, (∀ i ∈ Finset.range (2 * g + 1), M * aeval (X i) Q = aeval (X i) Q * M) →
      ∃ s : ℂ, M = s • 1)
    (hpair : ∀ i ∈ Finset.range (2 * g + 1), ∀ j ∈ Finset.range (2 * g + 1),
      Surface.humphriesMeets i j →
        IsTorusPair A m (Matrix.toEuclideanLin (X i)) (Matrix.toEuclideanLin (X j)))
    (hbraid : ∀ i ∈ Finset.range (2 * g + 1), ∀ j ∈ Finset.range (2 * g + 1),
      Surface.humphriesMeets i j →
        aeval (X i) Q * aeval (X j) Q * aeval (X i) Q =
          aeval (X j) Q * aeval (X i) Q * aeval (X j) Q)
    (hcomm : ∀ i ∈ Finset.range (2 * g + 1), ∀ j ∈ Finset.range (2 * g + 1),
      ¬ Surface.humphriesMeets i j → Commute (X i) (X j))
    (htop : ∃ i ∈ Finset.range (2 * g + 1), ∃ v, v ≠ 0 ∧
      Matrix.toEuclideanLin (X i) v = colourValue A (m - 1 : ℕ) • v)
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) : U ∈ H := by
  have := Fact.mk hp
  obtain ⟨R, hR⟩ := exists_aeval_eq (n := n) (A := A) rfl hζ hc hQ
  set t : ℕ → Matrix n n ℂ := fun i => aeval (X i) Q with ht
  have hmem : ∀ {i}, i ≤ 2 * g → i ∈ Finset.range (2 * g + 1) := fun h =>
    Finset.mem_range.2 (Nat.lt_succ_of_le h)
  have hsucc : ∀ {k}, 1 ≤ k → Surface.humphriesMeets k (k + 1) := fun h => Or.inl ⟨h, rfl⟩
  have h34 : Surface.humphriesMeets 4 0 := Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  have hcurve : ∀ i ≤ 2 * g, IsCurveOperator A m (Matrix.toEuclideanLin (X i)) := by
    intro i hi
    rcases i with _ | _ | i
    · exact (hpair 4 (hmem (by omega)) 0 (hmem hi) h34).right
    · exact (hpair 1 (hmem hi) 2 (hmem (by omega)) (hsucc le_rfl)).left
    · exact (hpair (i + 1) (hmem (by omega)) (i + 2) (hmem hi) (hsucc (by omega))).right
  have lift : ∀ {u : Matrix n n ℂ} {i j}, i ≤ 2 * g → j ≤ 2 * g →
      SemiconjBy u (t i) (t j) → SemiconjBy u (X i) (X j) := fun {u i j} hi hj h => by
    simpa only [ht, hR _ (hcurve i hi), hR _ (hcurve j hj)] using semiconjBy_aeval h R
  -- two meeting twists conjugate one to the other
  have htwist : ∀ {i j}, i ≤ 2 * g → j ≤ 2 * g → Surface.humphriesMeets i j →
      SemiconjBy (t i * t j) (X i) (X j) := fun {i j} hi hj h => lift hi hj (by
    rw [SemiconjBy, hbraid i (hmem hi) j (hmem hj) h, mul_assoc])
  have hunit : ∀ {i j}, i ≤ 2 * g → j ≤ 2 * g → star (t i * t j) * (t i * t j) = 1 :=
    fun {i j} hi hj => hu _ (hmul _ (hx i (hmem hi)) _ (hx j (hmem hj)))
  let top : ℕ → Prop := fun i => ∃ v, v ≠ 0 ∧
    Matrix.toEuclideanLin (X i) v = colourValue A (m - 1 : ℕ) • v
  have hmove : ∀ {i j}, i ≤ 2 * g → j ≤ 2 * g → Surface.humphriesMeets i j →
      (top i ↔ top j) := fun {i j} hi hj h =>
    ⟨exists_eigen_of_semiconjBy (hunit hi hj) (htwist hi hj h),
      exists_eigen_of_semiconjBy (hunit hj hi) (htwist hj hi
        (by simp only [Surface.humphriesMeets] at h ⊢; omega))⟩
  have hfirst : ∀ k, k + 1 ≤ 2 * g → (top (k + 1) ↔ top 1) := by
    intro k
    induction k with
    | zero => exact fun _ => Iff.rfl
    | succ k ih =>
      exact fun hk => (hmove (i := k + 1) (by omega) hk (hsucc (by omega))).symm.trans
        (ih (by omega))
  have htop' : ∀ i ≤ 2 * g, top i := by
    obtain ⟨i, hi, hv⟩ := htop
    have hi' := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
    have h4 : top 0 ↔ top 1 := (hmove (i := 4) (j := 0) (by omega) (by omega) h34).symm.trans
      (hfirst 3 (by omega))
    have h1 : top 1 := by
      rcases i with _ | i
      · exact h4.1 hv
      · exact (hfirst i hi').1 hv
    intro j hj
    rcases j with _ | j
    · exact h4.2 h1
    · exact (hfirst j hj).2 h1
  -- three curves in a row conjugate one meeting pair to the next
  let two : ℕ → ℕ → Prop := fun i j => ∃ v, v ≠ 0 ∧
    Matrix.toEuclideanLin (X i) v = colourValue A (1 : ℕ) • v ∧
      colourProj A m (Matrix.toEuclideanLin (X i)) 2 (Matrix.toEuclideanLin (X j) v) = 0
  have hstep : ∀ {a b d}, a ≤ 2 * g → b ≤ 2 * g → d ≤ 2 * g → Surface.humphriesMeets a b →
      Surface.humphriesMeets b d → ¬ Surface.humphriesMeets a d → (two a b ↔ two b d) := by
    intro a b d ha hb hd hab hbd had
    have hcad : Commute (t a) (t d) := by
      have h := hcomm a (hmem ha) d (hmem hd) had
      exact semiconjBy_aeval (semiconjBy_aeval h.symm Q).symm Q
    have e1 : SemiconjBy (t a * t b * t d) (t a) (t b) := by
      rw [SemiconjBy, mul_assoc (t a * t b), ← hcad.eq, ← mul_assoc,
        hbraid a (hmem ha) b (hmem hb) hab]
      simp only [ht, mul_assoc]
    have e2 : SemiconjBy (t a * t b * t d) (t b) (t d) := by
      rw [SemiconjBy, mul_assoc (t a), mul_assoc (t a), hbraid b (hmem hb) d (hmem hd) hbd]
      simp only [← mul_assoc]
      rw [show aeval (X a) Q * aeval (X d) Q = aeval (X d) Q * aeval (X a) Q from hcad]
    have hu' := hu _ (hmul _ (hmul _ (hx a (hmem ha)) _ (hx b (hmem hb))) _ (hx d (hmem hd)))
    have hu'' : star (star (t a * t b * t d)) * star (t a * t b * t d) = 1 := by
      rw [star_star]
      exact mul_eq_one_comm.1 hu'
    refine ⟨exists_two_of_semiconjBy hu' (lift ha hb e1) (lift hb hd e2), ?_⟩
    exact exists_two_of_semiconjBy hu'' (lift hb ha (semiconjBy_star hu' e1))
      (lift hd hb (semiconjBy_star hu' e2))
  have hno : ∀ {a b : ℕ}, 1 ≤ a → b = a + 2 → ¬ Surface.humphriesMeets a b := fun {a b} ha hb =>
    by simp only [Surface.humphriesMeets]; omega
  have hnext : ∀ k, k + 2 ≤ 2 * g → (two (k + 1) (k + 2) ↔ two 1 2) := by
    intro k
    induction k with
    | zero => exact fun _ => Iff.rfl
    | succ k ih =>
      exact fun hk => (hstep (a := k + 1) (by omega) (by omega) hk (hsucc (by omega))
        (hsucc (by omega)) (hno (by omega) rfl)).symm.trans (ih (by omega))
  have h12 : two 1 2 := by
    have hchain : IsCurveChain A m (Matrix.toEuclideanLin (X 1)) (Matrix.toEuclideanLin (X 2))
        (Matrix.toEuclideanLin (X 3)) (Matrix.toEuclideanLin (X 4)) := by
      have hlin : ∀ i ≤ 2 * g, ∀ j ≤ 2 * g, ¬ Surface.humphriesMeets i j →
          Commute (Matrix.toEuclideanLin (X i)) (Matrix.toEuclideanLin (X j)) :=
        fun i hi j hj h => (hcomm i (hmem hi) j (hmem hj) h).map (Matrix.toLpLinAlgEquiv 2)
      exact ⟨⟨hpair 1 (hmem (by omega)) 2 (hmem (by omega)) (hsucc le_rfl),
          hpair 3 (hmem (by omega)) 2 (hmem (by omega)) (Or.inr (Or.inl ⟨by norm_num, rfl⟩)),
          hlin 1 (by omega) 3 (by omega) (hno le_rfl rfl)⟩,
        hpair 3 (hmem (by omega)) 4 (hmem (by omega)) (hsucc (by norm_num)),
        hlin 1 (by omega) 4 (by omega) (by simp [Surface.humphriesMeets]),
        hlin 2 (by omega) 4 (by omega) (hno (by norm_num) rfl)⟩
    obtain ⟨v, hv0, hv⟩ := htop' 1 (by omega)
    obtain ⟨w, hw0, hw | hw⟩ := hchain.exists_middle_block hA (by omega) hv hv0
    · exact ⟨w, hw0, hw⟩
    · exact (hnext 2 (by omega)).1 ⟨w, hw0, hw⟩
  have h40 : two 4 0 := (hstep (a := 3) (by omega) (by omega) (by omega) (hsucc (by norm_num))
    h34 (by simp [Surface.humphriesMeets])).1 ((hnext 2 (by omega)).2 h12)
  -- the oriented pairs
  let adj : Fin (2 * g + 1) → Fin (2 * g + 1) → Prop := fun i j =>
    (1 ≤ i.1 ∧ j.1 = i.1 + 1) ∨ (i.1 = 4 ∧ j.1 = 0)
  have hadj : ∀ i j, adj i j → Surface.humphriesMeets i j ∧ two i j := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · dsimp only at h1 h2 ⊢
      subst h2
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      exact ⟨hsucc (by omega), (hnext k (by omega)).2 h12⟩
    · dsimp only at h1 h2 ⊢
      subst h1 h2
      exact ⟨h34, h40⟩
  have hone : ∀ i : Fin (2 * g + 1), Relation.EqvGen adj ⟨1, by omega⟩ i := by
    have key : ∀ k (hk : k + 1 < 2 * g + 1),
        Relation.EqvGen adj ⟨1, by omega⟩ ⟨k + 1, hk⟩ := by
      intro k
      induction k with
      | zero => exact fun _ => .refl _
      | succ k ih =>
        exact fun hk => .trans _ _ _ (ih (by omega)) (.rel _ _ (Or.inl ⟨Nat.succ_pos k, rfl⟩))
    rintro ⟨_ | k, hk⟩
    · exact .trans _ _ _ (key 3 (by omega)) (.rel _ _ (Or.inr ⟨rfl, rfl⟩))
    · exact key k hk
  have : Nontrivial (Fin (2 * g + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
  exact forall_unitary_mem_of_torusPairs hcl hmul hu hstar hsc hp h7 hA hζ hc hQ
    (x := fun i : Fin (2 * g + 1) => X i) (fun i => hx _ (Finset.mem_range.2 i.2))
    (fun M hM => hirr M fun i hi => hM ⟨i, Finset.mem_range.1 hi⟩)
    (fun i j => .trans _ _ _ (.symm _ _ (hone i)) (hone j))
    (fun i j h => hpair _ (Finset.mem_range.2 i.2) _ (Finset.mem_range.2 j.2) (hadj i j h).1)
    (fun i j h => hbraid _ (Finset.mem_range.2 i.2) _ (Finset.mem_range.2 j.2) (hadj i j h).1)
    (fun i j h => (hadj i j h).2) (fun i _ _ => htop' _ (Nat.le_of_lt_succ i.2)) hU

end WRT.LarsenWang

end
