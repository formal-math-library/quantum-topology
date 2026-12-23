import Canon.Other.Proofs.Lemmas.Algebra.NilHeckeDecomposition
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Summands
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.DividedPowerClasses

/-!
# Powers of a generating 1-morphism

Homogeneous dots and crossings among the endomorphisms of a sequence that satisfy the nilHecke
relations, and commute with an idempotent, split off quantum factorials of the summand cut out by
the idempotent.

## Main statements

* `Canon.CategorifiedQuantumGroup.of_summand_eq_qFactorial`
* `Canon.CategorifiedQuantumGroup.ofPath_replicate`: the `m`-th power of a generating 1-morphism
  is `[m]!` times the divided power.
-/

noncomputable section

open CategoryTheory

namespace Canon

section maps

variable {A B : Type*} [Ring A] [Ring B]

lemma map_elementaryWord (φ : A →+* B) (x : ℕ → A) : ∀ j s,
    φ (elementaryWord x j s) = elementaryWord (fun a => φ (x a)) j s
  | j, 0 => by cases j <;> simp [elementaryWord]
  | 0, _ + 1 => by simp [elementaryWord]
  | j + 1, s + 1 => by
    simp [elementaryWord, map_elementaryWord φ x j s, map_elementaryWord φ x j (s + 1)]

lemma map_nilHeckeIdempotent (φ : A →+* B) (t x : ℕ → A) (n : ℕ) :
    φ (nilHeckeIdempotent t x n) = nilHeckeIdempotent (fun a => φ (t a)) (fun a => φ (x a)) n := by
  rw [nilHeckeIdempotent, map_mul, map_longestWord, map_staircase, nilHeckeIdempotent]

lemma map_splitLeft (φ : A →+* B) (t x : ℕ → A) (n r : ℕ) :
    φ (splitLeft t x n r) = splitLeft (fun a => φ (t a)) (fun a => φ (x a)) n r := by
  simp [splitLeft, map_nilHeckeIdempotent]

lemma map_splitRight (φ : A →+* B) (t x : ℕ → A) (n r : ℕ) :
    φ (splitRight t x n r) = splitRight (fun a => φ (t a)) (fun a => φ (x a)) n r := by
  simp [splitRight, map_longestWord, map_elementaryWord, map_staircase, map_nilHeckeIdempotent]

/-- An element that commutes with the generators commutes with the maps that split a strand off. -/
lemma commute_nilHeckeIdempotent {f : A} {t x : ℕ → A} (ht : ∀ a, Commute f (t a))
    (hx : ∀ a, Commute f (x a)) (n r : ℕ) :
    Commute f (nilHeckeIdempotent t x n) ∧ Commute f (splitLeft t x n r) ∧
      Commute f (splitRight t x n r) := by
  let S : Subring A := Subring.centralizer {f}
  let t' : ℕ → S := fun a => ⟨t a, Subring.mem_centralizer_iff.2 fun g hg => hg ▸ ht a⟩
  let x' : ℕ → S := fun a => ⟨x a, Subring.mem_centralizer_iff.2 fun g hg => hg ▸ hx a⟩
  have key : ∀ z : S, Commute f z := fun z => Subring.mem_centralizer_iff.1 z.2 f rfl
  exact ⟨map_nilHeckeIdempotent S.subtype t' x' n ▸ key _,
    map_splitLeft S.subtype t' x' n r ▸ key _, map_splitRight S.subtype t' x' n r ▸ key _⟩

end maps

variable {I X k : Type*} [AddCommGroup X] [CommRing k] {D : CartanDatum I}
  {R : RootDatum D X} {P : KLRParameters D k} {lam mu : X}
  {w : SignedSequence I}

namespace CategorifiedQuantumGroup

open TwoPresentation
open GradedTwoQuiver hiding degree source target

section degrees

variable {δ : ℤ} {t x : ℕ → (quiver R).DiagramAlgebra k}
  (ht : ∀ a, t a ∈ (quiver R).homogeneousDiagrams k lam w w (-δ))
  (hx : ∀ a, x a ∈ (quiver R).homogeneousDiagrams k lam w w δ)
include ht hx

omit hx in
lemma longestWord_mem_homogeneousDiagrams (j : ℕ) :
    longestWord t j ∈ (quiver R).homogeneousDiagrams k lam w w (-δ * j.choose 2) := by
  induction j with
  | zero => simpa [longestWord] using one_mem_homogeneousDiagrams (Q := quiver R) lam w
  | succ j ih =>
    have hd : descendingWord t j ∈ (quiver R).homogeneousDiagrams k lam w w (-δ * j) := by
      clear ih
      induction j with
      | zero => simpa [descendingWord] using one_mem_homogeneousDiagrams (Q := quiver R) lam w
      | succ l ihl => exact mul_mem_homogeneousDiagrams (ht l) ihl (by push_cast; ring)
    refine mul_mem_homogeneousDiagrams ih hd ?_
    rw [Nat.choose_succ_succ', Nat.choose_one_right]
    push_cast; ring

omit ht in
lemma staircase_mem_homogeneousDiagrams (j : ℕ) :
    staircase x j ∈ (quiver R).homogeneousDiagrams k lam w w (δ * j.choose 2) := by
  induction j with
  | zero => simpa [staircase] using one_mem_homogeneousDiagrams (Q := quiver R) lam w
  | succ j ih =>
    have hd : initialProduct x j ∈ (quiver R).homogeneousDiagrams k lam w w (δ * j) := by
      clear ih
      induction j with
      | zero => simpa [initialProduct] using one_mem_homogeneousDiagrams (Q := quiver R) lam w
      | succ l ihl => exact mul_mem_homogeneousDiagrams ihl (hx l) (by push_cast; ring)
    refine mul_mem_homogeneousDiagrams hd ih ?_
    rw [Nat.choose_succ_succ', Nat.choose_one_right]
    push_cast; ring

omit ht in
lemma elementaryWord_mem_homogeneousDiagrams : ∀ j s : ℕ,
    elementaryWord x j s ∈ (quiver R).homogeneousDiagrams k lam w w (δ * s)
  | j, 0 => by
    cases j <;> simpa [elementaryWord] using one_mem_homogeneousDiagrams (Q := quiver R) lam w
  | 0, _ + 1 => Submodule.zero_mem _
  | j + 1, s + 1 => add_mem
      (mul_mem_homogeneousDiagrams (hx j) (elementaryWord_mem_homogeneousDiagrams j s)
        (by push_cast; ring))
      (elementaryWord_mem_homogeneousDiagrams j (s + 1))

lemma nilHeckeIdempotent_mem_homogeneousDiagrams (j : ℕ) :
    nilHeckeIdempotent t x j ∈ (quiver R).homogeneousDiagrams k lam w w 0 :=
  mul_mem_homogeneousDiagrams (longestWord_mem_homogeneousDiagrams ht j)
    (staircase_mem_homogeneousDiagrams hx j) (by ring)

lemma splitLeft_mem_homogeneousDiagrams (j r : ℕ) :
    splitLeft t x j r ∈ (quiver R).homogeneousDiagrams k lam w w (δ * r) := by
  have hp : (-x j) ^ r ∈ (quiver R).homogeneousDiagrams k lam w w (δ * r) := by
    induction r with
    | zero => simpa using one_mem_homogeneousDiagrams (Q := quiver R) lam w
    | succ r ih =>
      rw [pow_succ]
      exact mul_mem_homogeneousDiagrams ih (neg_mem (hx j)) (by push_cast; ring)
  exact mul_mem_homogeneousDiagrams
    (mul_mem_homogeneousDiagrams (nilHeckeIdempotent_mem_homogeneousDiagrams ht hx j) hp rfl)
    (nilHeckeIdempotent_mem_homogeneousDiagrams ht hx (j + 1)) (by ring)

lemma splitRight_mem_homogeneousDiagrams (j r : ℕ) (hr : r ≤ j) :
    splitRight t x j r ∈ (quiver R).homogeneousDiagrams k lam w w (-(δ * r)) := by
  refine mul_mem_homogeneousDiagrams (mul_mem_homogeneousDiagrams (mul_mem_homogeneousDiagrams
    (longestWord_mem_homogeneousDiagrams ht (j + 1))
    (elementaryWord_mem_homogeneousDiagrams hx j (j - r)) rfl)
    (staircase_mem_homogeneousDiagrams hx j) rfl)
    (nilHeckeIdempotent_mem_homogeneousDiagrams ht hx j) ?_
  rw [Nat.choose_succ_succ', Nat.choose_one_right, Nat.cast_sub hr]
  push_cast; ring

end degrees

section powers

variable (h : lam + R.seqWeight w = mu) {d : ℤ} {N : ℕ}
  {τ y : ℕ → (presentation R P).endDiagrams w}
  (hN : NilHeckeRelations (A := (presentation R P).EndRing lam w) N
    (fun a => (presentation R P).toEndRing lam w (τ a))
    (fun a => (presentation R P).toEndRing lam w (y a)))
  (hτ : ∀ a, (τ a : (quiver R).DiagramAlgebra k) ∈
    (quiver R).homogeneousDiagrams k lam w w (-(2 * d)))
  (hy : ∀ a, (y a : (quiver R).DiagramAlgebra k) ∈
    (quiver R).homogeneousDiagrams k lam w w (2 * d))
  {f : (presentation R P).endDiagrams w}
  (hfm : (f : (quiver R).DiagramAlgebra k) ∈ (quiver R).homogeneousDiagrams k lam w w 0)
  (hf : IsIdempotentElem ((presentation R P).toEndRing lam w f))
  (hfτ : ∀ a, Commute ((presentation R P).toEndRing lam w f)
    ((presentation R P).toEndRing lam w (τ a)))
  (hfy : ∀ a, Commute ((presentation R P).toEndRing lam w f)
    ((presentation R P).toEndRing lam w (y a)))

include hτ hy hfm in
lemma nilHeckeIdempotent_mul_mem (n : ℕ) :
    ((nilHeckeIdempotent τ y n * f : (presentation R P).endDiagrams w) :
      (quiver R).DiagramAlgebra k) ∈ (quiver R).homogeneousDiagrams k lam w w 0 := by
  refine mul_mem_homogeneousDiagrams ?_ hfm (add_zero 0)
  show ((presentation R P).endDiagrams w).val.toRingHom (nilHeckeIdempotent τ y n) ∈ _
  rw [map_nilHeckeIdempotent]
  exact nilHeckeIdempotent_mem_homogeneousDiagrams hτ hy n

include hN hf hfτ hfy in
lemma congr_nilHeckeIdempotent_mul {n : ℕ} (hn : n ≤ N) :
    (presentation R P).Congr lam w w
      (((nilHeckeIdempotent τ y n * f) * (nilHeckeIdempotent τ y n * f) :
        (presentation R P).endDiagrams w) : (quiver R).DiagramAlgebra k)
      (nilHeckeIdempotent τ y n * f : (presentation R P).endDiagrams w) := by
  refine (toEndRing_eq_iff _).1 ?_
  simp only [map_mul, map_nilHeckeIdempotent]
  exact IsIdempotentElem.mul_of_commute
    (commute_nilHeckeIdempotent hfτ hfy n 0).1.symm (hN.mono hn).isIdempotentElem hf

/-- The summand cut out by `e_n f`, for the nilHecke idempotent `e_n` of the first `n` strands. -/
def powerSummand (t : ℤ) {n : ℕ} (hn : n ≤ N) : (presentation R P).Completion lam mu :=
  summand h t _ (nilHeckeIdempotent_mul_mem hτ hy hfm n)
    (congr_nilHeckeIdempotent_mul hN hf hfτ hfy hn)

lemma of_powerSummand_succ (t : ℤ) {n : ℕ} (hn : n + 1 ≤ N) :
    K0.of (powerSummand h hN hτ hy hfm hf hfτ hfy t (Nat.le_of_succ_le hn)) =
      ∑ r ∈ Finset.range (n + 1),
        K0.of (powerSummand h hN hτ hy hfm hf hfτ hfy (t - 2 * d * r) hn) := by
  classical
  let H := hN.mono hn
  let φ := (presentation R P).toEndRing lam w
  have key : ∀ {p q : (presentation R P).endDiagrams w}, φ p = φ q →
      (presentation R P).Congr lam w w (p : (quiver R).DiagramAlgebra k) q :=
    fun e => (toEndRing_eq_iff _).1 e
  let c : ℕ → (presentation R P).endDiagrams w := fun r => splitLeft τ y n r * f
  let e : ℕ → (presentation R P).endDiagrams w := fun r =>
    if r ≤ n then splitRight τ y n r * f else 0
  have hcm : ∀ r : ℕ, (c r : (quiver R).DiagramAlgebra k) ∈
      (quiver R).homogeneousDiagrams k lam w w (t - (t - 2 * d * r)) := fun r => by
    refine mul_mem_homogeneousDiagrams ?_ hfm (m := 2 * d * r) (by ring)
    show ((presentation R P).endDiagrams w).val.toRingHom (splitLeft τ y n r) ∈ _
    rw [map_splitLeft]
    exact splitLeft_mem_homogeneousDiagrams hτ hy n r
  have hem : ∀ r : ℕ, (e r : (quiver R).DiagramAlgebra k) ∈
      (quiver R).homogeneousDiagrams k lam w w (t - 2 * d * r - t) := fun r => by
    by_cases hr : r ≤ n
    · simp only [e, if_pos hr]
      refine mul_mem_homogeneousDiagrams ?_ hfm (m := -(2 * d * r)) (by ring)
      show ((presentation R P).endDiagrams w).val.toRingHom (splitRight τ y n r) ∈ _
      rw [map_splitRight]
      exact splitRight_mem_homogeneousDiagrams hτ hy n r hr
    · simp only [e, if_neg hr]
      exact Submodule.zero_mem _
  set F := φ f with hF
  have hFF : F * F = F := hf.eq
  have cL : ∀ r, Commute F (splitLeft (fun a => φ (τ a)) (fun a => φ (y a)) n r) := fun r =>
    (commute_nilHeckeIdempotent hfτ hfy n r).2.1
  have cR : ∀ r, Commute F (splitRight (fun a => φ (τ a)) (fun a => φ (y a)) n r) := fun r =>
    (commute_nilHeckeIdempotent hfτ hfy n r).2.2
  have cE : ∀ m, Commute F (nilHeckeIdempotent (fun a => φ (τ a)) (fun a => φ (y a)) m) :=
    fun m => (commute_nilHeckeIdempotent hfτ hfy m 0).1
  -- a product of two factors, each followed by the idempotent
  have hpair : ∀ {p q : (presentation R P).EndRing lam w}, Commute F q →
      p * F * (q * F) = p * q * F := fun {p q} hq => by
    rw [mul_assoc, ← mul_assoc F, hq.eq, mul_assoc q, hFF, ← mul_assoc]
  refine of_summand_eq_sum (Finset.range (n + 1)) h t _ _ (fun _ => w) (fun _ => h)
    (fun r : ℕ => t - 2 * d * r) _ (fun r => (c r : (quiver R).DiagramAlgebra k))
    (fun r => (e r : (quiver R).DiagramAlgebra k)) _ _ hcm hem
    (fun r => key (p := _ * c r) (q := c r) ?_) (fun r => key (p := c r * _) (q := c r) ?_)
    (fun r => key (p := _ * e r) (q := e r) ?_) (fun r => key (p := e r * _) (q := e r) ?_)
    ?_ (fun r hr => key (p := e r * c r) (q := _) ?_)
    (fun r hr r' hr' hne => key (p := e r * c r') (q := 0) ?_)
  · simp only [c, φ, map_mul, map_nilHeckeIdempotent, map_splitLeft]
    rw [hpair (cL r), H.nilHeckeIdempotent_mul_splitLeft]
  · simp only [c, φ, map_mul, map_nilHeckeIdempotent, map_splitLeft]
    rw [hpair (cE (n + 1)), H.splitLeft_mul_nilHeckeIdempotent]
  · by_cases hr : r ≤ n
    · simp only [e, if_pos hr, φ, map_mul, map_nilHeckeIdempotent, map_splitRight]
      rw [hpair (cR r), H.nilHeckeIdempotent_mul_splitRight]
    · simp [e, if_neg hr]
  · by_cases hr : r ≤ n
    · simp only [e, if_pos hr, φ, map_mul, map_nilHeckeIdempotent, map_splitRight]
      rw [hpair (cE n), H.splitRight_mul_nilHeckeIdempotent]
    · simp [e, if_neg hr]
  · have hs := key (p := ∑ r ∈ Finset.range (n + 1), c r * e r)
      (q := nilHeckeIdempotent τ y n * f) (by
        rw [map_sum, map_mul, map_nilHeckeIdempotent, ← H.sum_splitLeft_mul_splitRight,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun r hr => ?_
        simp only [c, e, if_pos (Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)), φ, map_mul,
          map_splitLeft, map_splitRight]
        exact hpair (cR r))
    simpa using hs
  · rw [Finset.mem_range] at hr
    simp only [c, e, if_pos (show r ≤ n by omega), φ, map_mul, map_nilHeckeIdempotent,
      map_splitLeft, map_splitRight]
    rw [hpair (cL r), H.splitRight_mul_splitLeft (by omega) (by omega), if_pos rfl]
  · rw [Finset.mem_range] at hr hr'
    simp only [c, e, if_pos (show r ≤ n by omega), φ, map_mul, map_zero,
      map_splitLeft, map_splitRight]
    rw [hpair (cL r'), H.splitRight_mul_splitLeft (by omega) (by omega), if_neg hne, zero_mul]

/-- A summand cut out by an idempotent that commutes with the dots and crossings of `n` strands is
`[n]!` times the one cut out by its product with their nilHecke idempotent. -/
theorem of_summand_eq_qFactorial (t : ℤ) {n : ℕ} (hn : n ≤ N) :
    K0.of (powerSummand h hN hτ hy hfm hf hfτ hfy t (Nat.zero_le N)) =
      qFactorial (KLR.qUnit d) n •
        K0.of (powerSummand h hN hτ hy hfm hf hfτ hfy (t - d * n.choose 2) hn) := by
  induction n with
  | zero => simp [qFactorial]
  | succ n ih =>
    rw [ih (Nat.le_of_succ_le hn), of_powerSummand_succ h hN hτ hy hfm hf hfτ hfy _ hn,
      qFactorial, qFactorial, Finset.prod_range_succ, mul_smul, KLR.qInt_qUnit, Finset.sum_smul]
    refine congrArg (_ • ·) (Finset.sum_congr rfl fun r _ => ?_)
    rw [powerSummand, powerSummand, T_smul_of_summand]
    congr 2
    rw [Nat.choose_succ_succ', Nat.choose_one_right]
    push_cast; ring

end powers

variable (R P) in
/-- The `m`-th power of a generating 1-morphism is `[m]!` copies of the divided power. -/
theorem ofPath_replicate (s : SignedIndex I) (m : ℕ)
    (h : lam + R.seqWeight (List.replicate m s) = mu) :
    K0.ofPath (S := presentation R P) (List.replicate m s) h =
      qFactorial (KLR.qUnit (D.d s.index)) m • K0.of (dividedPower R P s m h) := by
  let τ : ℕ → (presentation R P).endDiagrams (List.replicate m s) :=
    fun a => ⟨_, strandCrossing_mem s m a⟩
  let y : ℕ → (presentation R P).endDiagrams (List.replicate m s) :=
    fun a => ⟨_, strandDot_mem s m a⟩
  have hd : (D.dot s.index s.index : ℤ) = 2 * (D.d s.index : ℤ) := D.dot_self _
  have hτ : ∀ a, (τ a : (quiver R).DiagramAlgebra k) ∈ (quiver R).homogeneousDiagrams k lam
      (List.replicate m s) (List.replicate m s) (-(2 * (D.d s.index : ℤ))) := fun a => by
    rw [← hd]; exact strandCrossing_mem_homogeneousDiagrams lam s m a
  have hy : ∀ a, (y a : (quiver R).DiagramAlgebra k) ∈ (quiver R).homogeneousDiagrams k lam
      (List.replicate m s) (List.replicate m s) (2 * (D.d s.index : ℤ)) := fun a => by
    rw [← hd]; exact strandDot_mem_homogeneousDiagrams lam s m a
  have h1 : ((1 : (presentation R P).endDiagrams (List.replicate m s)) :
      (quiver R).DiagramAlgebra k) ∈ (quiver R).homogeneousDiagrams k lam (List.replicate m s)
        (List.replicate m s) 0 :=
    one_mem_homogeneousDiagrams (Q := quiver R) lam _
  have hone : IsIdempotentElem ((presentation R P).toEndRing lam (List.replicate m s) 1) := by
    rw [map_one]; exact IsIdempotentElem.one
  have := of_summand_eq_qFactorial h (nilHeckeRelations R P lam s m) hτ hy h1 hone
    (fun a => by rw [map_one]; exact Commute.one_left _)
    (fun a => by rw [map_one]; exact Commute.one_left _) 0 le_rfl
  refine (ofPath_eq_summand_one h).trans (Eq.trans ?_ (this.trans ?_))
  · refine of_summand_eq_of_eq h 0 _ _ _ _ (Congr.of_eq ?_)
    simp [nilHeckeIdempotent, longestWord, staircase]
  · rw [powerSummand, zero_sub]
    refine congrArg (_ • ·) (of_summand_eq_of_eq h _ _ (dividedIdempotentDiagram_mem R lam s m) _
      (isIdempotent_dividedIdempotentDiagram R P lam s m) (Congr.of_eq ?_))
    show ((presentation R P).endDiagrams (List.replicate m s)).val.toRingHom
      (nilHeckeIdempotent τ y m * 1) = _
    rw [mul_one, map_nilHeckeIdempotent]
    rfl

end CategorifiedQuantumGroup

end Canon
