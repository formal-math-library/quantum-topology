import Canon.Lemmas.WRT.LarsenWang.Factor
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-!
# Splitting a Lie algebra by a seed

Let `W` be a star-closed Lie algebra of matrices normalised by twists with scalar commutant, and
let it contain a seed: `E` and `A - B` for the projections `A = E E*`, `B = E* E` with `A B = 0`,
and `R = 1 - A - B`. The bracket with `A - B` separates the parts `A X B` of an element `X`. If
`W` contains one non-zero element `u = A u R`, it contains the six off-diagonal parts of each of
its elements: the orthogonal complement of the pure elements in the weight one kills the sum of
their ranges, which is invariant, hence everything.

## Main results

* `WRT.LarsenWang.IsSeed.offDiagonal_mem`
-/

noncomputable section

namespace WRT.LarsenWang

open Matrix Polynomial
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A star-closed Lie algebra of matrices normalised by a set of twists of order `r` with scalar
commutant, each killed by a polynomial of degree less than `r`. -/
structure IsTwisted (r : ℕ) (T : Set (Matrix n n ℂ)) (W : Submodule ℂ (Matrix n n ℂ)) : Prop where
  prime : r.Prime
  unitary : ∀ t ∈ T, star t * t = 1
  irreducible : ∀ M, (∀ t ∈ T, M * t = t * M) → ∃ c : ℂ, M = c • 1
  order : ∀ t ∈ T, ∃ c : ℂ, c ≠ 0 ∧ t ^ r = c • 1
  degree : ∀ t ∈ T, ∃ p : ℂ[X], p ≠ 0 ∧ p.natDegree < r ∧ aeval t p = 0
  bracket : ∀ X ∈ W, ∀ Y ∈ W, X * Y - Y * X ∈ W
  star_mem : ∀ X ∈ W, star X ∈ W
  conj : ∀ t ∈ T, ∀ X ∈ W, t * X * star t ∈ W
  conj' : ∀ t ∈ T, ∀ X ∈ W, star t * X * t ∈ W

variable {r : ℕ} {T : Set (Matrix n n ℂ)} {W : Submodule ℂ (Matrix n n ℂ)}

/-- A non-zero subspace invariant under the twisted algebra and its commutant is everything. -/
theorem IsTwisted.eq_top (hW : IsTwisted r T W) {K : Submodule ℂ (n → ℂ)} (hK : K ≠ ⊥)
    (hKW : ∀ x ∈ W, ∀ v ∈ K, x *ᵥ v ∈ K)
    (hKC : ∀ c, (∀ x ∈ W, c * x = x * c) → ∀ v ∈ K, c *ᵥ v ∈ K) : K = ⊤ :=
  eq_top_of_invariant (W := (W : Set (Matrix n n ℂ))) hW.prime hW.unitary hW.irreducible hW.order
    hW.degree hW.star_mem hW.conj hW.conj' hK hKW hKC

/-- The projection of a matrix to a star-closed subspace along its orthogonal for the trace
form. -/
theorem exists_mem_forall_trace_eq {N : Submodule ℂ (Matrix n n ℂ)} (hN : ∀ X ∈ N, star X ∈ N)
    (Y : Matrix n n ℂ) : ∃ X ∈ N, ∀ Z ∈ N, ((Y - X) * Z).trace = 0 := by
  let φ : Matrix n n ℂ →ₗ[ℂ] Module.Dual ℂ N :=
    LinearMap.mk₂ ℂ (fun X Z => (X * (Z : Matrix n n ℂ)).trace)
      (fun x y z => by simp [add_mul]) (fun c x z => by simp)
      (fun x y z => by simp [mul_add]) (fun c x z => by simp)
  have hinj : Function.Injective (φ.comp N.subtype) := by
    refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun x hx => Subtype.ext ?_)
    have h : ((x : Matrix n n ℂ) * star (x : Matrix n n ℂ)).trace = 0 :=
      LinearMap.congr_fun hx ⟨_, hN x x.2⟩
    rw [star_eq_conjTranspose, Matrix.trace_mul_conjTranspose_self_eq_zero_iff] at h
    exact h
  obtain ⟨X, hX⟩ := ((φ.comp N.subtype).injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).1 hinj (φ Y)
  refine ⟨X, X.2, fun Z hZ => ?_⟩
  have h : (((X : Matrix n n ℂ)) * Z).trace = (Y * Z).trace := LinearMap.congr_fun hX ⟨Z, hZ⟩
  rw [sub_mul, trace_sub, h, sub_self]

/-- A seed in `W`: the element `E` with `A = E E*`, `B = E* E` orthogonal projections with
`A B = 0`, with `E` and `A - B` in `W`. -/
structure IsSeed (W : Submodule ℂ (Matrix n n ℂ)) (A B E : Matrix n n ℂ) : Prop where
  mul_star : E * star E = A
  adj_mul : star E * E = B
  idem : A * A = A
  orth : A * B = 0
  mem : E ∈ W
  diff_mem : A - B ∈ W

namespace IsSeed

variable {A B E : Matrix n n ℂ} (hS : IsSeed W A B E)
include hS

omit [DecidableEq n] in
/-- The first projection is self-adjoint. -/
lemma star_left : star A = A := by rw [← hS.mul_star, star_mul, star_star]

omit [DecidableEq n] in
/-- The second projection is self-adjoint. -/
lemma star_right : star B = B := by rw [← hS.adj_mul, star_mul, star_star]

/-- The seed maps into the first projection. -/
lemma left_mul : A * E = E := by
  refine sub_eq_zero.1 (CStarRing.mul_star_self_eq_zero_iff _ |>.1 ?_)
  rw [star_sub, star_mul, hS.star_left, mul_sub, sub_mul, sub_mul, ← mul_assoc (A * E),
    mul_assoc A, hS.mul_star, hS.idem, hS.idem, ← mul_assoc E, hS.mul_star, hS.idem, sub_self]

/-- The seed starts from the second projection. -/
lemma mul_right : E * B = E := by rw [← hS.adj_mul, ← mul_assoc, hS.mul_star, hS.left_mul]

/-- The second projection is idempotent. -/
lemma idem_right : B * B = B := by
  nth_rewrite 1 [← hS.adj_mul]
  rw [mul_assoc, hS.mul_right, hS.adj_mul]

omit [DecidableEq n] in
/-- The projections are orthogonal. -/
lemma orth' : B * A = 0 := by
  rw [← hS.star_left, ← hS.star_right, ← star_mul, hS.orth, star_zero]

omit hS in
/-- The nine parts of a matrix for `A`, `B` and their complement. -/
lemma parts (X : Matrix n n ℂ) : X = A * X * A + A * X * B + A * X * (1 - A - B) +
    (B * X * A + B * X * B + B * X * (1 - A - B)) +
    ((1 - A - B) * X * A + (1 - A - B) * X * B + (1 - A - B) * X * (1 - A - B)) := by
  noncomm_ring

/-- Products with the complement. -/
lemma compl : A * (1 - A - B) = 0 ∧ (1 - A - B) * A = 0 ∧ B * (1 - A - B) = 0 ∧
    (1 - A - B) * B = 0 ∧ (1 - A - B) * (1 - A - B) = 1 - A - B ∧
    star (1 - A - B) = 1 - A - B := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [mul_sub, sub_mul, mul_one, one_mul, hS.idem, hS.orth, hS.idem_right, hS.orth',
      star_sub, star_one, hS.star_left, hS.star_right] <;> abel

omit hS in
/-- The bracket with `A - B` on the nine parts. -/
lemma bracket_diff (X : Matrix n n ℂ) : (A - B) * X - X * (A - B) =
    (2 : ℂ) • (A * X * B) - (2 : ℂ) • (B * X * A) + (A * X * (1 - A - B) + (1 - A - B) * X * B) -
      (B * X * (1 - A - B) + (1 - A - B) * X * A) := by
  simp only [mul_sub, sub_mul, mul_one, one_mul, mul_assoc, two_smul]
  abel

/-- The parts of weights `2`, `-2`, `1`, `-1` of an element of a subspace stable under the bracket
with `A - B` lie in it. -/
lemma weight_mem {I : Submodule ℂ (Matrix n n ℂ)}
    (hI : ∀ X ∈ I, (A - B) * X - X * (A - B) ∈ I) {X : Matrix n n ℂ} (hX : X ∈ I) :
    A * X * B ∈ I ∧ B * X * A ∈ I ∧ A * X * (1 - A - B) + (1 - A - B) * X * B ∈ I ∧
      B * X * (1 - A - B) + (1 - A - B) * X * A ∈ I := by
  obtain ⟨c1, c2, c3, c4, c5, -⟩ := hS.compl
  set R := 1 - A - B
  set p := A * X * B
  set q := B * X * A
  set u := A * X * R + R * X * B
  set v := B * X * R + R * X * A
  let D : Matrix n n ℂ → Matrix n n ℂ := fun Z => (A - B) * Z - Z * (A - B)
  have h1 : D X = (2 : ℂ) • p - (2 : ℂ) • q + u - v := bracket_diff X
  have hp : D p = (2 : ℂ) • p := by
    simp only [D, p, sub_mul, mul_sub, ← mul_assoc, hS.idem, hS.orth']
    simp only [mul_assoc, hS.orth', hS.idem_right, mul_zero, zero_mul]
    simp only [two_smul, sub_zero, zero_sub, sub_neg_eq_add]
  have hq : D q = (-2 : ℂ) • q := by
    simp only [D, q, sub_mul, mul_sub, ← mul_assoc, hS.orth, hS.idem_right]
    simp only [mul_assoc, hS.orth, hS.idem, mul_zero, zero_mul]
    simp only [neg_smul, two_smul, zero_sub, sub_zero]
    abel
  have hu : D u = u := by
    simp only [D, u, sub_mul, mul_sub, add_mul, mul_add, ← mul_assoc, hS.idem, hS.orth', c1, c3]
    simp only [mul_assoc, c2, c4, hS.idem_right, hS.orth', mul_zero, zero_mul]
    abel
  have hv : D v = -v := by
    simp only [D, v, sub_mul, mul_sub, add_mul, mul_add, ← mul_assoc, hS.orth, hS.idem_right, c1,
      c3]
    simp only [mul_assoc, c2, c4, hS.idem, hS.orth, mul_zero, zero_mul]
    abel
  have hlin : ∀ (a b c d : ℂ), D (a • p + b • q + c • u + d • v) =
      a • D p + b • D q + c • D u + d • D v := fun a b c d => by
    simp only [D, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
    abel
  have h1' : D X = (2 : ℂ) • p + (-2 : ℂ) • q + (1 : ℂ) • u + (-1 : ℂ) • v := by rw [h1]; module
  have h2 : D (D X) = (4 : ℂ) • p + (4 : ℂ) • q + (1 : ℂ) • u + (1 : ℂ) • v := by
    rw [h1', hlin, hp, hq, hu, hv]; module
  have h3 : D (D (D X)) = (8 : ℂ) • p + (-8 : ℂ) • q + (1 : ℂ) • u + (-1 : ℂ) • v := by
    rw [h2, hlin, hp, hq, hu, hv]; module
  have h4 : D (D (D (D X))) = (16 : ℂ) • p + (16 : ℂ) • q + (1 : ℂ) • u + (1 : ℂ) • v := by
    rw [h3, hlin, hp, hq, hu, hv]; module
  have m1 : D X ∈ I := hI X hX
  have m2 : D (D X) ∈ I := hI _ m1
  have m3 : D (D (D X)) ∈ I := hI _ m2
  have m4 : D (D (D (D X))) ∈ I := hI _ m3
  have key : ∀ a b c d : ℂ, a • D X + b • D (D X) + c • D (D (D X)) + d • D (D (D (D X))) ∈ I :=
    fun a b c d => I.add_mem (I.add_mem (I.add_mem (I.smul_mem a m1) (I.smul_mem b m2))
      (I.smul_mem c m3)) (I.smul_mem d m4)
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert key (-1 / 12) (-1 / 24) (1 / 12) (1 / 24) using 1
    rw [h4, h3, h2, h1']; module
  · convert key (1 / 12) (-1 / 24) (-1 / 12) (1 / 24) using 1
    rw [h4, h3, h2, h1']; module
  · convert key (2 / 3) (2 / 3) (-1 / 6) (-1 / 6) using 1
    rw [h4, h3, h2, h1']; module
  · convert key (-2 / 3) (2 / 3) (1 / 6) (-1 / 6) using 1
    rw [h4, h3, h2, h1']; module

/-- A non-zero pure element gives all the off-diagonal parts. -/
theorem offDiagonal_mem (hW : IsTwisted r T W)
    (hu : ∃ u ∈ W, u ≠ 0 ∧ A * u * (1 - A - B) = u) {X : Matrix n n ℂ} (hX : X ∈ W) :
    A * X * B ∈ W ∧ B * X * A ∈ W ∧ A * X * (1 - A - B) ∈ W ∧ (1 - A - B) * X * A ∈ W ∧
      B * X * (1 - A - B) ∈ W ∧ (1 - A - B) * X * B ∈ W := by
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hS.compl
  set R := 1 - A - B with hR
  have a1 : ∀ x, A * (A * x) = A * x := fun x => by rw [← mul_assoc, hS.idem]
  have a2 : ∀ x, B * (B * x) = B * x := fun x => by rw [← mul_assoc, hS.idem_right]
  have a3 : ∀ x, R * (R * x) = R * x := fun x => by rw [← mul_assoc, c5]
  have a4 : ∀ x, A * (B * x) = 0 := fun x => by rw [← mul_assoc, hS.orth, zero_mul]
  have a5 : ∀ x, B * (A * x) = 0 := fun x => by rw [← mul_assoc, hS.orth', zero_mul]
  have a6 : ∀ x, A * (R * x) = 0 := fun x => by rw [← mul_assoc, c1, zero_mul]
  have a7 : ∀ x, R * (A * x) = 0 := fun x => by rw [← mul_assoc, c2, zero_mul]
  have a8 : ∀ x, B * (R * x) = 0 := fun x => by rw [← mul_assoc, c3, zero_mul]
  have a9 : ∀ x, R * (B * x) = 0 := fun x => by rw [← mul_assoc, c4, zero_mul]
  have hA := hS.star_left
  have hB := hS.star_right
  have hD : ∀ Z ∈ W, (A - B) * Z - Z * (A - B) ∈ W := fun Z hZ => hW.bracket _ hS.diff_mem Z hZ
  -- the elements that the splitting holds for
  let N : Submodule ℂ (Matrix n n ℂ) :=
    { carrier := {Z | A * Z * R ∈ W ∧ R * Z * A ∈ W ∧ B * Z * R ∈ W ∧ R * Z * B ∈ W ∧
        Z = A * Z * R + R * Z * A + B * Z * R + R * Z * B}
      add_mem' := fun {a b} ⟨a1, a2, a3, a4, a5⟩ ⟨b1, b2, b3, b4, b5⟩ => by
        simp only [Set.mem_ofPred_eq, mul_add, add_mul]
        exact ⟨W.add_mem a1 b1, W.add_mem a2 b2, W.add_mem a3 b3, W.add_mem a4 b4, by
          nth_rewrite 1 [a5, b5]; abel⟩
      zero_mem' := by simp
      smul_mem' := fun c a ⟨a1, a2, a3, a4, a5⟩ => by
        simp only [Set.mem_ofPred_eq, mul_smul_comm, smul_mul_assoc]
        refine ⟨W.smul_mem c a1, W.smul_mem c a2, W.smul_mem c a3, W.smul_mem c a4, ?_⟩
        nth_rewrite 1 [a5]; simp only [smul_add] }
  have hNstar : ∀ Z ∈ N, star Z ∈ N := fun Z ⟨a1, a2, a3, a4, a5⟩ => by
    have e : ∀ P Q : Matrix n n ℂ, star P = P → star Q = Q →
        P * star Z * Q = star (Q * Z * P) := fun P Q hP hQ => by
      rw [star_mul, star_mul, hP, hQ, mul_assoc]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [e A R hA c6]; exact hW.star_mem _ a2
    · rw [e R A c6 hA]; exact hW.star_mem _ a1
    · rw [e B R hB c6]; exact hW.star_mem _ a4
    · rw [e R B c6 hB]; exact hW.star_mem _ a3
    · rw [e A R hA c6, e R A c6 hA, e B R hB c6, e R B c6 hB]
      nth_rewrite 1 [a5]
      simp only [star_add]; abel
  -- pure elements lie in `N`
  have hpure : ∀ P Q : Matrix n n ℂ, ((P = A ∧ Q = R) ∨ (P = R ∧ Q = A) ∨ (P = B ∧ Q = R) ∨
      (P = R ∧ Q = B)) → ∀ Z ∈ W, P * Z * Q = Z → Z ∈ N := by
    intro P Q h Z hZ e
    show _ ∧ _
    rw [← e]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [← mul_assoc, hS.idem, hS.idem_right, hS.orth, hS.orth', c1, c2, c3, c4, c5,
        zero_mul] <;>
      simp only [mul_assoc, hS.idem, hS.idem_right, hS.orth, hS.orth', c5,
        mul_zero, zero_add, add_zero, W.zero_mem, true_and, and_true] <;>
      rw [← mul_assoc, e] <;> exact hZ
  -- the orthogonal part of the weight one kills the pure ranges
  have horth : ∀ Y ∈ W, A * Y * R + R * Y * B = Y →
      (∀ Z ∈ N, (Y * Z).trace = 0) → ∀ w ∈ W,
      (R * w * A = w → A * Y * R * w = 0 ∧ w * (A * Y * R) = 0) ∧
      (B * w * R = w → R * Y * B * w = 0 ∧ w * (R * Y * B) = 0) := by
    intro Y hY hYe hYN w hw
    have main : ∀ P Q : Matrix n n ℂ, ((P = R ∧ Q = A) ∨ (P = B ∧ Q = R)) → P * w * Q = w →
        Y * w - w * Y = 0 := by
      intro P Q hPQ he
      set Z := Y * w - w * Y
      have hZ : Z ∈ W := hW.bracket _ hY _ hw
      refine (Matrix.trace_mul_conjTranspose_self_eq_zero_iff).1 ?_
      rw [← star_eq_conjTranspose]
      -- `star Z` commutes with the two projections
      have hcomm : ∀ G : Matrix n n ℂ, (G = A ∨ G = B) → G * Z = Z * G := by
        intro G hG
        have h : G * ((A * Y * R + R * Y * B) * (P * w * Q) -
            (P * w * Q) * (A * Y * R + R * Y * B)) =
            ((A * Y * R + R * Y * B) * (P * w * Q) -
              (P * w * Q) * (A * Y * R + R * Y * B)) * G := by
          rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hG with rfl | rfl <;>
            simp only [mul_sub, sub_mul, mul_add, add_mul, mul_assoc, a1, a2, a3, a4, a5, a6, a7,
              a8, a9, hS.idem, hS.idem_right, hS.orth, hS.orth', c2, c4, mul_zero,
              zero_add, add_zero, sub_zero, zero_sub, sub_self]
        rwa [hYe, he] at h
      have hQ : ∀ G : Matrix n n ℂ, (G = A ∨ G = B ∨ G = R) → G * star Z = star Z * G := by
        intro G hG
        have hAB : ∀ G : Matrix n n ℂ, (G = A ∨ G = B) → G * star Z = star Z * G := fun G hG => by
          have h := congrArg star (hcomm G hG)
          rw [star_mul, star_mul] at h
          rcases hG with rfl | rfl
          · rw [hA] at h; exact h.symm
          · rw [hB] at h; exact h.symm
        rcases hG with rfl | rfl | rfl
        · exact hAB _ (Or.inl rfl)
        · exact hAB _ (Or.inr rfl)
        · rw [hR]; simp only [sub_mul, mul_sub, one_mul, mul_one, hAB A (Or.inl rfl),
            hAB B (Or.inr rfl)]
      have hwQ : P * (w * star Z - star Z * w) * Q = w * star Z - star Z * w := by
        have hP : (P = A ∨ P = B ∨ P = R) ∧ (Q = A ∨ Q = B ∨ Q = R) := by
          rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        calc P * (w * star Z - star Z * w) * Q
            = P * w * (star Z * Q) - (P * star Z) * (w * Q) := by noncomm_ring
          _ = P * w * Q * star Z - star Z * (P * w * Q) := by
            rw [← hQ Q hP.2, hQ P hP.1]; simp only [mul_assoc]
          _ = _ := by rw [he]
      have h0 := hYN _ (hpure P Q (by tauto) _ (hW.bracket _ hw _ (hW.star_mem _ hZ)) hwQ)
      rw [mul_sub, trace_sub, ← mul_assoc, ← mul_assoc] at h0
      rw [sub_mul, trace_sub, mul_assoc w Y, Matrix.trace_mul_comm w]
      exact h0
    constructor <;> intro he
    · have hz := main R A (Or.inl ⟨rfl, rfl⟩) he
      have e1 : A * w = 0 := by rw [← he, ← mul_assoc, ← mul_assoc, c1, zero_mul, zero_mul]
      have e2 : w * A = w := by rw [← he, mul_assoc, hS.idem]
      have e3 : R * w = w := by rw [← he, ← mul_assoc, ← mul_assoc, c5]
      have e4 : w * R = 0 := by rw [← he, mul_assoc, c1, mul_zero]
      have z1 : A * (Y * w) * A - A * (w * Y) * A = 0 := by
        rw [← sub_mul, ← mul_sub, hz, mul_zero, zero_mul]
      have z2 : R * (Y * w) * R - R * (w * Y) * R = 0 := by
        rw [← sub_mul, ← mul_sub, hz, mul_zero, zero_mul]
      constructor
      · rw [← mul_assoc A w Y, e1, zero_mul, zero_mul, sub_zero, mul_assoc A (Y * w) A,
          mul_assoc Y w A, e2, ← mul_assoc] at z1
        rw [mul_assoc (A * Y) R w, e3]
        exact z1
      · rw [mul_assoc R (Y * w) R, mul_assoc Y w R, e4, mul_zero, mul_zero, zero_sub, neg_eq_zero,
          ← mul_assoc R w Y, e3] at z2
        rw [← mul_assoc w (A * Y) R, ← mul_assoc w A Y, e2]
        exact z2
    · have hz := main B R (Or.inr ⟨rfl, rfl⟩) he
      have e1 : R * w = 0 := by rw [← he, ← mul_assoc, ← mul_assoc, c4, zero_mul, zero_mul]
      have e2 : w * R = w := by rw [← he, mul_assoc, c5]
      have e3 : B * w = w := by rw [← he, ← mul_assoc, ← mul_assoc, hS.idem_right]
      have e4 : w * B = 0 := by rw [← he, mul_assoc, c4, mul_zero]
      have z1 : R * (Y * w) * R - R * (w * Y) * R = 0 := by
        rw [← sub_mul, ← mul_sub, hz, mul_zero, zero_mul]
      have z2 : B * (Y * w) * B - B * (w * Y) * B = 0 := by
        rw [← sub_mul, ← mul_sub, hz, mul_zero, zero_mul]
      constructor
      · rw [← mul_assoc R w Y, e1, zero_mul, zero_mul, sub_zero, mul_assoc R (Y * w) R,
          mul_assoc Y w R, e2, ← mul_assoc] at z1
        rw [mul_assoc (R * Y) B w, e3]
        exact z1
      · rw [mul_assoc B (Y * w) B, mul_assoc Y w B, e4, mul_zero, mul_zero, zero_sub, neg_eq_zero,
          ← mul_assoc B w Y, e3] at z2
        rw [← mul_assoc w (R * Y) B, ← mul_assoc w R Y, e2]
        exact z2
  -- the ranges of the elements of `N`
  let K : Submodule ℂ (n → ℂ) := Submodule.span ℂ
    {x | ∃ Z ∈ W, ∃ v, x = Z *ᵥ v ∧ (A * Z * R = Z ∨ R * Z * A = Z ∨ B * Z * R = Z ∨
      R * Z * B = Z)}
  -- the orthogonal part vanishes
  have hzero : ∀ Y ∈ W, A * Y * R + R * Y * B = Y → (∀ Z ∈ N, (Y * Z).trace = 0) →
      ∀ v ∈ K, Y *ᵥ v = 0 ∧ star Y *ᵥ v = 0 := by
    intro Y hY hYe hYN
    have hY' : star Y * E - E * star Y ∈ W := hW.bracket _ (hW.star_mem _ hY) _ hS.mem
    set a := A * Y * R with ha
    set b := R * Y * B with hb
    have hsa : star a = R * star Y * A := by
      rw [ha, star_mul, star_mul, hA, c6, mul_assoc]
    have hsb : star b = B * star Y * R := by
      rw [hb, star_mul, star_mul, hB, c6, mul_assoc]
    have zE1 : R * E = 0 := by rw [← hS.left_mul, ← mul_assoc, c2, zero_mul]
    have zE2 : E * R = 0 := by rw [← hS.mul_right, mul_assoc, c3, mul_zero]
    have zE3 : E * A = 0 := by rw [← hS.mul_right, mul_assoc, hS.orth', mul_zero]
    have zE4 : B * E = 0 := by rw [← hS.left_mul, ← mul_assoc, hS.orth', zero_mul]
    have hexp : star Y * E - E * star Y = star a * E - E * star b := by
      rw [← hYe, star_add, hsa, hsb]
      simp only [add_mul, mul_add, mul_assoc, zE1, mul_zero]
      simp only [← mul_assoc, zE2, zero_mul]
      abel
    have p1 : A * (star Y * E - E * star Y) * R = -(E * star b) := by
      rw [hexp, hsa, hsb]
      simp only [mul_sub, ← mul_assoc, c1, zero_mul, hS.left_mul, zero_sub]
      rw [neg_mul, mul_assoc (E * B * star Y), c5]
    have p2 : R * (star Y * E - E * star Y) * B = star a * E := by
      rw [hexp, hsa, hsb]
      simp only [mul_sub, ← mul_assoc, c5, zE1, zero_mul, sub_zero]
      rw [mul_assoc _ E B, hS.mul_right]
    have hY'e : A * (star Y * E - E * star Y) * R + R * (star Y * E - E * star Y) * B =
        star Y * E - E * star Y := by rw [p1, p2, hexp]; abel
    have hY'N : ∀ Z ∈ N, ((star Y * E - E * star Y) * Z).trace = 0 := by
      intro Z hZ
      obtain ⟨z1, z2, z3, z4, z5⟩ := hZ
      have key : ∀ w ∈ W, (R * w * A = w ∨ B * w * R = w ∨ A * w * R = w ∨ R * w * B = w) →
          ((star Y * E - E * star Y) * w).trace = 0 := by
        intro w hw he
        have hbr := hW.bracket _ hS.mem _ hw
        rw [sub_mul, trace_sub, mul_assoc, mul_assoc E, Matrix.trace_mul_comm E, mul_assoc,
          ← trace_sub, ← mul_sub]
        have hmemN : star (E * w - w * E) ∈ N := by
          refine hNstar _ ?_
          rcases he with he | he | he | he
          · have e1 : E * w = 0 := by rw [← he, ← mul_assoc, ← mul_assoc, zE2, zero_mul, zero_mul]
            refine hpure R B (by tauto) _ hbr ?_
            rw [e1, zero_sub, mul_neg, neg_mul, ← mul_assoc]
            nth_rewrite 1 [← he]
            simp only [← mul_assoc, c5]
            rw [mul_assoc _ E B, hS.mul_right, he]
          · have e1 : w * E = 0 := by rw [← he, mul_assoc, zE1, mul_zero]
            refine hpure A R (by tauto) _ hbr ?_
            rw [e1, sub_zero, ← mul_assoc, hS.left_mul]
            nth_rewrite 1 [← he]
            simp only [mul_assoc, c5]
            rw [← mul_assoc B, he]
          · have e1 : E * w = 0 := by rw [← he, ← mul_assoc, ← mul_assoc, zE3, zero_mul, zero_mul]
            have e2 : w * E = 0 := by rw [← he, mul_assoc, zE1, mul_zero]
            rw [e1, e2, sub_zero]; exact N.zero_mem
          · have e1 : E * w = 0 := by rw [← he, ← mul_assoc, ← mul_assoc, zE2, zero_mul, zero_mul]
            have e2 : w * E = 0 := by rw [← he, mul_assoc, zE4, mul_zero]
            rw [e1, e2, sub_zero]; exact N.zero_mem
        have h := congrArg star (hYN _ hmemN)
        rw [← trace_conjTranspose, ← star_eq_conjTranspose, star_mul, star_star,
          star_zero, Matrix.trace_mul_comm] at h
        exact h
      rw [z5, mul_add, mul_add, mul_add, trace_add, trace_add, trace_add]
      have i1 : ∀ P Q : Matrix n n ℂ, P * P = P → Q * Q = Q →
          P * (P * Z * Q) * Q = P * Z * Q := fun P Q hP hQ => by
        rw [← mul_assoc, ← mul_assoc, hP, mul_assoc (P * Z), hQ]
      rw [key _ z1 (by right; right; left; exact i1 A R hS.idem c5),
        key _ z2 (by left; exact i1 R A c5 hS.idem),
        key _ z3 (by right; left; exact i1 B R hS.idem_right c5),
        key _ z4 (by right; right; right; exact i1 R B c5 hS.idem_right)]
      simp
    intro v hv
    induction hv using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy => simp [mulVec_add, hx.1, hx.2, hy.1, hy.2]
    | smul c x _ hx => simp [mulVec_smul, hx.1, hx.2]
    | mem x hx =>
      obtain ⟨Z, hZ, v, rfl, he⟩ := hx
      suffices h : Y * Z = 0 ∧ star Y * Z = 0 by
        simp [mulVec_mulVec, h.1, h.2]
      have hZs := hW.star_mem _ hZ
      have sw : ∀ P Q : Matrix n n ℂ, star P = P → star Q = Q → P * Z * Q = Z →
          Q * star Z * P = star Z := fun P Q hP hQ h => by
        conv_rhs => rw [← h, star_mul, star_mul, hP, hQ, ← mul_assoc]
      have hYs : star Y = star a + star b := by rw [← star_add, hYe]
      rw [hYs]
      nth_rewrite 1 [← hYe]
      rcases he with he | he | he | he
      · -- range in `A`
        constructor
        · rw [← he, ha, hb, add_mul]; simp only [← mul_assoc]
          rw [mul_assoc (A * Y) R A, c2, mul_assoc (R * Y) B A, hS.orth']
          simp
        · have h := ((horth Y hY hYe hYN _ hZs).1 (sw A R hA c6 he)).2
          have h' := congrArg star h
          rw [star_mul, star_star, star_zero] at h'
          rw [add_mul, h', zero_add, hsb, ← he]; simp only [← mul_assoc]
          rw [mul_assoc (B * star Y) R A, c2]
          simp
      · -- range in `R`, from `A`
        constructor
        · rw [add_mul, ((horth Y hY hYe hYN _ hZ).1 he).1, zero_add, hb, ← he]
          simp only [← mul_assoc]
          rw [mul_assoc (R * Y) B R, c3]
          simp
        · have h := ((horth _ hY' hY'e hY'N _ hZ).1 he).1
          rw [p1, neg_mul, neg_eq_zero, mul_assoc] at h
          have h2 : B * (star b * Z) = 0 := by
            rw [← hS.adj_mul, mul_assoc, h, mul_zero]
          rw [hsb, ← mul_assoc, ← mul_assoc, ← mul_assoc, hS.idem_right, ← hsb] at h2
          rw [add_mul, h2, add_zero, hsa, ← he]
          simp only [← mul_assoc]
          rw [mul_assoc (R * star Y) A R, c1]
          simp
      · -- range in `B`
        constructor
        · rw [add_mul, ((horth Y hY hYe hYN _ hZ).2 he).1, add_zero, ha, ← he]
          simp only [← mul_assoc]
          rw [mul_assoc (A * Y) R B, c4]
          simp
        · rw [hsa, hsb, ← he, add_mul]; simp only [← mul_assoc]
          rw [mul_assoc (R * star Y) A B, hS.orth, mul_assoc (B * star Y) R B, c4]
          simp
      · -- range in `R`, from `B`
        constructor
        · have h := ((horth _ hY' hY'e hY'N _ hZs).2 (sw R B c6 hB he)).2
          rw [p2, ← mul_assoc] at h
          have h2 := congrArg (· * star E) h
          simp only [zero_mul] at h2
          rw [mul_assoc, hS.mul_star, hsa, mul_assoc, mul_assoc (R * star Y), hS.idem, ← hsa] at h2
          have h3 := congrArg star h2
          rw [star_mul, star_star, star_star, star_zero] at h3
          rw [add_mul, h3, zero_add, hb, ← he]
          simp only [← mul_assoc]
          rw [mul_assoc (R * Y) B R, c3]
          simp
        · have h := ((horth Y hY hYe hYN _ hZs).2 (sw R B c6 hB he)).2
          have h' := congrArg star h
          rw [star_mul, star_star, star_zero] at h'
          rw [add_mul, h', add_zero, hsa, ← he]
          simp only [← mul_assoc]
          rw [mul_assoc (R * star Y) A R, c1]
          simp
  have ht : ∀ P Q P' Q' M M' : Matrix n n ℂ, Q' * P = 0 ∨ Q * P' = 0 →
      ((P * M * Q) * (P' * M' * Q')).trace = 0 := fun P Q P' Q' M M' h => by
    rcases h with h | h
    · rw [Matrix.trace_mul_comm]; simp only [← mul_assoc]
      rw [mul_assoc (P' * M') Q' P, h]; simp
    · simp only [← mul_assoc]
      rw [mul_assoc (P * M) Q P', h]; simp
  -- every element of weight one splits
  have hsplit : ∀ Y ∈ W, A * Y * R + R * Y * B = Y →
      ∃ Y' ∈ W, A * Y' * R + R * Y' * B = Y' ∧ (∀ Z ∈ N, (Y' * Z).trace = 0) ∧
        ∃ a' ∈ W, ∃ b' ∈ W, A * a' * R = a' ∧ R * b' * B = b' ∧ Y = Y' + a' + b' := by
    intro Y hY hYe
    obtain ⟨Z, ⟨z1, z2, z3, z4, z5⟩, hZ⟩ := exists_mem_forall_trace_eq hNstar Y
    refine ⟨Y - A * Z * R - R * Z * B, W.sub_mem (W.sub_mem hY z1) z4, ?_, ?_, _, z1, _, z4,
      by simp only [← mul_assoc, hS.idem]; simp only [mul_assoc, c5],
      by simp only [← mul_assoc, c5]; simp only [mul_assoc, hS.idem_right], by abel⟩
    · nth_rewrite 3 [← hYe]
      simp only [mul_sub, sub_mul, ← mul_assoc, hS.idem, c1, c2, c5, zero_mul]
      simp only [mul_assoc, c5, hS.idem_right]
      abel
    · intro G hG
      obtain ⟨g1, g2, g3, g4, g5⟩ := hG
      have hweight : ∀ X : Matrix n n ℂ, A * X * R + R * X * B = X →
          (X * G).trace = (X * (R * G * A + B * G * R)).trace := by
        intro X hXe
        have ho : (X * (A * G * R + R * G * B)).trace = 0 := by
          rw [← hXe, add_mul, mul_add, mul_add, trace_add, trace_add, trace_add,
            ht A R A R X G (Or.inr c2), ht A R R B X G (Or.inl hS.orth'),
            ht R B A R X G (Or.inr hS.orth'), ht R B R B X G (Or.inr c3)]
          simp
        conv_lhs => rw [g5]
        rw [show A * G * R + R * G * A + B * G * R + R * G * B =
          (A * G * R + R * G * B) + (R * G * A + B * G * R) by abel, mul_add, trace_add, ho,
          zero_add]
      have hG' : R * G * A + B * G * R ∈ N := N.add_mem
        (hpure R A (by tauto) _ g2 (by
          simp only [← mul_assoc, c5]; simp only [mul_assoc, hS.idem]))
        (hpure B R (by tauto) _ g3 (by
          simp only [← mul_assoc, hS.idem_right]; simp only [mul_assoc, c5]))
      have h := hZ _ hG'
      have hv : (Z * (R * G * A + B * G * R)).trace =
          ((A * Z * R + R * Z * B) * (R * G * A + B * G * R)).trace := by
        conv_lhs => rw [z5]
        simp only [add_mul, mul_add, trace_add, ht R A R A Z G (Or.inr c1),
          ht R A B R Z G (Or.inr hS.orth), ht B R R A Z G (Or.inl hS.orth),
          ht B R B R Z G (Or.inr c4)]
        abel
      rw [sub_mul, trace_sub, hv] at h
      have e : ∀ X : Matrix n n ℂ, ((Y - A * Z * R - R * Z * B) * X).trace =
          (Y * X).trace - ((A * Z * R + R * Z * B) * X).trace := fun X => by
        rw [sub_sub, sub_mul, trace_sub]
      rw [e, hweight Y hYe, hweight (A * Z * R + R * Z * B) ?_, h]
      simp only [mul_add, add_mul, ← mul_assoc, hS.idem, c1, c2, c5, zero_mul]
      simp only [mul_assoc, c5, hS.idem_right]
      abel
  have hK : K = ⊤ := by
    obtain ⟨u, huW, hu0, hue⟩ := hu
    refine hW.eq_top ?_ (fun x hx v hv => ?_) fun c hc v hv => ?_
    · intro h
      refine hu0 (Matrix.ext_iff_mulVec.2 fun v => ?_)
      have hm : u *ᵥ v ∈ K := Submodule.subset_span ⟨u, huW, v, rfl, Or.inl hue⟩
      rw [h, Submodule.mem_bot] at hm
      rw [hm, zero_mulVec]
    · induction hv using Submodule.span_induction with
      | zero => simp
      | add a b _ _ ha hb => rw [mulVec_add]; exact K.add_mem ha hb
      | smul s a _ ha => rw [mulVec_smul]; exact K.smul_mem _ ha
      | mem a ha =>
        obtain ⟨Z, hZ, v, rfl, he⟩ := ha
        -- the weights of `x`
        obtain ⟨h2, h2', h1, h1'⟩ := hS.weight_mem hD hx
        have hw1 : ∀ x : Matrix n n ℂ, A * x * R + R * x * B ∈ W →
            (A * x * R + R * x * B) *ᵥ (Z *ᵥ v) ∈ K ∧
            star (A * x * R + R * x * B) *ᵥ (Z *ᵥ v) ∈ K := by
          intro x hx1
          have he1 : A * (A * x * R + R * x * B) * R + R * (A * x * R + R * x * B) * B =
              A * x * R + R * x * B := by
            simp only [mul_add, add_mul, ← mul_assoc, hS.idem, c1, c2, c5, zero_mul]
            simp only [mul_assoc, c5, hS.idem_right]
            abel
          obtain ⟨Y', hY'W, hY'e, hY'o, a', ha', b', hb', hae, hbe, hsum⟩ := hsplit _ hx1 he1
          have hz := hzero Y' hY'W hY'e hY'o (Z *ᵥ v)
            (Submodule.subset_span ⟨Z, hZ, v, rfl, he⟩)
          rw [hsum, star_add, star_add, add_mulVec, add_mulVec, add_mulVec, add_mulVec, hz.1,
            hz.2, zero_add, zero_add]
          refine ⟨K.add_mem (Submodule.subset_span ⟨a', ha', _, rfl, Or.inl hae⟩)
            (Submodule.subset_span ⟨b', hb', _, rfl, Or.inr (Or.inr (Or.inr hbe))⟩),
            K.add_mem (Submodule.subset_span ⟨_, hW.star_mem _ ha', _, rfl, Or.inr (Or.inl ?_)⟩)
              (Submodule.subset_span ⟨_, hW.star_mem _ hb', _, rfl, Or.inr (Or.inr (Or.inl ?_))⟩)⟩
          · conv_rhs => rw [← hae, star_mul, star_mul, hA, c6, ← mul_assoc]
          · conv_rhs => rw [← hbe, star_mul, star_mul, hB, c6, ← mul_assoc]
        -- weight zero: a bracket and a product
        have h0 : A * x * A + B * x * B + R * x * R ∈ W := by
          have e : A * x * A + B * x * B + R * x * R = x - (A * x * B + B * x * A +
              (A * x * R + R * x * B) + (B * x * R + R * x * A)) := by
            nth_rewrite 4 [parts (A := A) (B := B) x]; abel
          rw [e]
          exact W.sub_mem hx (W.add_mem (W.add_mem (W.add_mem h2 h2') h1) h1')
        have hdec : x = (A * x * A + B * x * B + R * x * R) + A * x * B + B * x * A +
            (A * x * R + R * x * B) + (B * x * R + R * x * A) := by
          nth_rewrite 1 [parts (A := A) (B := B) x]; abel
        rw [hdec]
        simp only [add_mulVec]
        have hm2 : (A * x * R + R * x * B) *ᵥ (Z *ᵥ v) ∈ K := (hw1 x h1).1
        have hm3 : (B * x * R + R * x * A) *ᵥ (Z *ᵥ v) ∈ K := by
          have h := (hw1 (star x) (by
            have h := hW.star_mem _ h1'
            simpa only [star_add, star_mul, hA, hB, ← hR, c6, ← mul_assoc, add_comm] using h)).2
          simpa only [star_add, star_mul, star_star, hA, hB, ← hR, c6, ← mul_assoc,
            add_comm] using h
        simp only [add_mulVec] at hm2 hm3
        refine K.add_mem (K.add_mem (K.add_mem (K.add_mem ?_ ?_) ?_) hm2) hm3
        · -- weight zero
          have hbr := hW.bracket _ h0 _ hZ
          set Dx := A * x * A + B * x * B + R * x * R with hDx
          have hcP : ∀ P : Matrix n n ℂ, (P = A ∨ P = B ∨ P = R) → P * Dx = Dx * P := by
            intro P hP
            rcases hP with rfl | rfl | rfl <;>
              simp only [hDx, mul_add, add_mul, ← mul_assoc, hS.idem, hS.idem_right, hS.orth,
                hS.orth', c1, c2, c3, c4, c5, zero_mul] <;>
              simp only [mul_assoc, hS.idem, hS.idem_right, hS.orth, hS.orth', c1, c2, c3, c4, c5,
                mul_zero]
          have hPQ : ∀ P Q : Matrix n n ℂ, (P = A ∨ P = B ∨ P = R) → (Q = A ∨ Q = B ∨ Q = R) →
              P * Z * Q = Z → P * (Dx * Z - Z * Dx) * Q = Dx * Z - Z * Dx := by
            intro P Q hP hQ h
            calc P * (Dx * Z - Z * Dx) * Q = (P * Dx) * (Z * Q) - P * Z * (Dx * Q) := by
                  noncomm_ring
              _ = Dx * (P * Z * Q) - P * Z * Q * Dx := by
                  rw [hcP P hP, ← hcP Q hQ]; simp only [mul_assoc]
              _ = _ := by rw [h]
          rw [show (A * x * A) *ᵥ (Z *ᵥ v) + (B * x * B) *ᵥ (Z *ᵥ v) + (R * x * R) *ᵥ (Z *ᵥ v) =
            (Dx * Z - Z * Dx) *ᵥ v + Z *ᵥ (Dx *ᵥ v) by
              rw [mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, ← add_mulVec,
                ← add_mulVec, ← add_mulVec, sub_add_cancel, hDx, add_mul, add_mul]]
          refine K.add_mem (Submodule.subset_span ⟨_, hbr, v, rfl, ?_⟩)
            (Submodule.subset_span ⟨Z, hZ, _, rfl, he⟩)
          rcases he with h | h | h | h
          · exact Or.inl (hPQ A R (by simp) (by simp) h)
          · exact Or.inr (Or.inl (hPQ R A (by simp) (by simp) h))
          · exact Or.inr (Or.inr (Or.inl (hPQ B R (by simp) (by simp) h)))
          · exact Or.inr (Or.inr (Or.inr (hPQ R B (by simp) (by simp) h)))
        · -- weight two
          rw [mulVec_mulVec]
          rcases he with h | h | h | h
          · rw [← h]; simp only [← mul_assoc]
            rw [mul_assoc (A * x) B A, hS.orth']; simp
          · rw [← h]; simp only [← mul_assoc]
            rw [mul_assoc (A * x) B R, c3]; simp
          · refine Submodule.subset_span ⟨_, ?_, v, rfl, Or.inl ?_⟩
            · have e : Z * (A * x * B) = 0 := by
                rw [← h]; simp only [← mul_assoc]
                rw [mul_assoc (B * Z) R A, c2]; simp
              simpa [e] using hW.bracket _ h2 _ hZ
            · nth_rewrite 1 [← h]; simp only [← mul_assoc, hS.idem]
              simp only [mul_assoc, c5]; rw [← mul_assoc B Z R, h]
          · rw [← h]; simp only [← mul_assoc]
            rw [mul_assoc (A * x) B R, c3]; simp
        · -- weight minus two
          rw [mulVec_mulVec]
          rcases he with h | h | h | h
          · refine Submodule.subset_span ⟨_, ?_, v, rfl, Or.inr (Or.inr (Or.inl ?_))⟩
            · have e : Z * (B * x * A) = 0 := by
                rw [← h]; simp only [← mul_assoc]
                rw [mul_assoc (A * Z) R B, c4]; simp
              simpa [e] using hW.bracket _ h2' _ hZ
            · nth_rewrite 1 [← h]; simp only [← mul_assoc, hS.idem_right]
              simp only [mul_assoc, c5]; rw [← mul_assoc A Z R, h]
          · rw [← h]; simp only [← mul_assoc]
            rw [mul_assoc (B * x) A R, c1]; simp
          · rw [← h]; simp only [← mul_assoc]
            rw [mul_assoc (B * x) A B, hS.orth]; simp
          · rw [← h]; simp only [← mul_assoc]
            rw [mul_assoc (B * x) A R, c1]; simp
    · induction hv using Submodule.span_induction with
      | zero => simp
      | add a b _ _ ha hb => rw [mulVec_add]; exact K.add_mem ha hb
      | smul s a _ ha => rw [mulVec_smul]; exact K.smul_mem _ ha
      | mem a ha =>
        obtain ⟨Z, hZ, v, rfl, he⟩ := ha
        refine Submodule.subset_span ⟨Z, hZ, c *ᵥ v, ?_, he⟩
        rw [mulVec_mulVec, mulVec_mulVec, hc Z hZ]
  have hall : ∀ x ∈ W, A * x * R ∈ W ∧ R * x * B ∈ W := by
    intro x hx
    obtain ⟨-, -, h1, -⟩ := hS.weight_mem hD hx
    rw [← hR] at h1
    have he1 : A * (A * x * R + R * x * B) * R + R * (A * x * R + R * x * B) * B =
        A * x * R + R * x * B := by
      simp only [mul_add, add_mul, ← mul_assoc, hS.idem, c1, c2, c5, zero_mul]
      simp only [mul_assoc, c5, hS.idem_right]
      abel
    obtain ⟨Y', hY'W, hY'e, hY'o, a', ha', b', hb', hae, hbe, hsum⟩ := hsplit _ h1 he1
    have hY0 : Y' = 0 := Matrix.ext_iff_mulVec.2 fun v => by
      rw [zero_mulVec]
      exact (hzero Y' hY'W hY'e hY'o v (hK ▸ Submodule.mem_top)).1
    rw [hY0, zero_add] at hsum
    have ea : A * x * R = a' := by
      have h := congrArg (fun M => A * M * R) hsum
      rw [← hbe, ← hae] at h
      simp only [mul_add, add_mul, ← mul_assoc, hS.idem, c1, zero_mul] at h
      simp only [mul_assoc, c5, add_zero] at h
      rw [← hae]; simpa only [mul_assoc] using h
    have eb : R * x * B = b' := by
      have h := congrArg (fun M => R * M * B) hsum
      rw [← hbe, ← hae] at h
      simp only [mul_add, add_mul, ← mul_assoc, c2, c5, zero_mul] at h
      simp only [mul_assoc, hS.idem_right, zero_add] at h
      rw [← hbe]; simpa only [mul_assoc] using h
    exact ⟨ea ▸ ha', eb ▸ hb'⟩
  obtain ⟨h2, h2', -, -⟩ := hS.weight_mem hD hX
  have hs := hall _ (hW.star_mem _ hX)
  refine ⟨h2, h2', (hall X hX).1, ?_, ?_, (hall X hX).2⟩
  · simpa only [star_mul, star_star, hA, c6, mul_assoc] using hW.star_mem _ hs.1
  · simpa only [star_mul, star_star, hB, c6, mul_assoc] using hW.star_mem _ hs.2

end IsSeed

end WRT.LarsenWang
