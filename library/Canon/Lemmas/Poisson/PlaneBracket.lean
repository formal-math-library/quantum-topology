import Canon.RingTheory.Poisson.DeformationQuantization
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.RingTheory.Spectrum.Maximal.Basic

/-!
# Brackets on the affine plane

The coordinate ring `k[x, y]` of the affine plane carries, for every polynomial `w`, the bracket
`{f, g} = w (∂f/∂x ∂g/∂y − ∂f/∂y ∂g/∂x)`. For `w = 1` this is the symplectic plane. This file
determines the ideals that are closed under bracketing with arbitrary polynomials: over a field of
characteristic zero, such an ideal inside a prime ideal that does not contain `w` is zero. The
statements spell the closure condition out, so that they apply to any definition of a Poisson
ideal that unfolds to it.
-/

noncomputable section

open MvPolynomial

namespace PoissonPlane

/-! ### Brackets of a Poisson algebra -/

section General

variable {k Z : Type*} [CommRing k] [CommRing Z] [Algebra k Z] (P : PoissonAlgebra k Z)

/-- The bracket of a Poisson algebra is antisymmetric. -/
theorem bracket_swap (a b : Z) : P.bracket b a = -P.bracket a b := by
  have h := P.bracket_self (a + b)
  simp only [map_add, LinearMap.add_apply, P.bracket_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- The Leibniz rule in the first argument of the bracket. -/
theorem bracket_mul_left (a b c : Z) :
    P.bracket (a * b) c = P.bracket a c * b + a * P.bracket b c := by
  rw [bracket_swap, P.leibniz, bracket_swap P a c, bracket_swap P b c]
  ring

/-- An ideal that absorbs brackets with its elements in the first argument absorbs them in the
second argument too. -/
theorem bracket_mem_right {I : Ideal Z} (hI : ∀ a ∈ I, ∀ b, P.bracket a b ∈ I) {a : Z}
    (ha : a ∈ I) (b : Z) : P.bracket b a ∈ I := by
  rw [bracket_swap]
  exact I.neg_mem (hI a ha b)

/-- If every ideal of a family absorbs brackets, so does the sum of the family. -/
theorem bracket_mem_sSup {S : Set (Ideal Z)} (hS : ∀ I ∈ S, ∀ a ∈ I, ∀ b, P.bracket a b ∈ I) :
    ∀ a ∈ sSup S, ∀ b, P.bracket a b ∈ sSup S := by
  let N : Ideal Z :=
    { carrier := {a | a ∈ sSup S ∧ ∀ b, P.bracket a b ∈ sSup S}
      add_mem' := fun ha hb => ⟨(sSup S).add_mem ha.1 hb.1, fun c => by
        rw [map_add, LinearMap.add_apply]
        exact (sSup S).add_mem (ha.2 c) (hb.2 c)⟩
      zero_mem' := ⟨(sSup S).zero_mem, fun c => by simp⟩
      smul_mem' := fun c a ha => ⟨Ideal.mul_mem_left _ c ha.1, fun b => by
        rw [smul_eq_mul, bracket_mul_left]
        exact (sSup S).add_mem (Ideal.mul_mem_left _ _ ha.1) (Ideal.mul_mem_left _ _ (ha.2 b))⟩ }
  intro a ha b
  exact ((Submodule.mem_sSup.mp ha) N fun I hI x hx =>
    ⟨Ideal.mem_sSup_of_mem hI hx, fun c => Ideal.mem_sSup_of_mem hI (hS I hI x hx c)⟩).2 b

/-- An ideal absorbs brackets as soon as the brackets of a set of generators with all elements
lie in it. -/
theorem bracket_mem_span {S : Set Z} (h : ∀ s ∈ S, ∀ b, P.bracket s b ∈ Ideal.span S) :
    ∀ a ∈ Ideal.span S, ∀ b, P.bracket a b ∈ Ideal.span S := by
  intro a ha b
  induction ha using Submodule.span_induction with
  | mem x hx => exact h x hx b
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, LinearMap.add_apply]
    exact (Ideal.span S).add_mem hx hy
  | smul c x hxS hx =>
    rw [smul_eq_mul, bracket_mul_left]
    exact (Ideal.span S).add_mem (Ideal.mul_mem_left _ _ hxS) (Ideal.mul_mem_left _ _ hx)

/-- The bracket that vanishes identically. -/
def zeroBracket (k Z : Type*) [CommRing k] [CommRing Z] [Algebra k Z] : PoissonAlgebra k Z where
  bracket := 0
  bracket_self _ := rfl
  jacobi _ _ _ := by simp
  leibniz _ _ _ := by simp

/-- The zero bracket of any two elements is `0`. -/
theorem zeroBracket_apply (a b : Z) : (zeroBracket k Z).bracket a b = 0 :=
  rfl

end General

/-! ### The plane with bracket `{x, y} = w` -/

section Plane

variable (k : Type*) [CommRing k]

/-- The coordinate ring `k[x, y]` of the affine plane; `X 0` is `x` and `X 1` is `y`. -/
abbrev Plane := MvPolynomial (Fin 2) k

variable {k}

/-- Partial derivatives of polynomials in two variables commute. -/
theorem pderiv_comm (u : Plane k) : pderiv 1 (pderiv 0 u) = pderiv 0 (pderiv 1 u) := by
  have hc : ∀ (m : Fin 2) (q : Prop) [Decidable q],
      pderiv m (if q then (1 : Plane k) else 0) = 0 := by
    intro m q _
    split_ifs <;> simp
  induction u using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n h =>
    simp only [pderiv_mul, map_add, pderiv_X, Pi.single_apply, hc, mul_zero, add_zero, h]
    ring

/-- The bracket `{f, g} = w (∂f/∂x ∂g/∂y − ∂f/∂y ∂g/∂x)` on `k[x, y]`, for a polynomial `w`. -/
def planeBracket (w : Plane k) : PoissonAlgebra k (Plane k) where
  bracket := LinearMap.mk₂ k
    (fun f g => w * (pderiv 0 f * pderiv 1 g - pderiv 1 f * pderiv 0 g))
    (fun f f' g => by simp only [map_add]; ring)
    (fun c f g => by simp only [smul_eq_C_mul, pderiv_C_mul]; ring)
    (fun f g g' => by simp only [map_add]; ring)
    (fun c f g => by simp only [smul_eq_C_mul, pderiv_C_mul]; ring)
  bracket_self f := by simp only [LinearMap.mk₂_apply]; ring
  leibniz f g h := by simp only [LinearMap.mk₂_apply, pderiv_mul]; ring
  jacobi f g h := by
    simp only [LinearMap.mk₂_apply, pderiv_mul, map_sub, pderiv_comm]
    ring

/-- The bracket of the plane with weight `w` is `{f, g} = w * (∂f/∂x * ∂g/∂y - ∂f/∂y * ∂g/∂x)`. -/
theorem planeBracket_apply (w f g : Plane k) :
    (planeBracket w).bracket f g = w * (pderiv 0 f * pderiv 1 g - pderiv 1 f * pderiv 0 g) :=
  rfl

/-- In the plane with weight `w`, `{x, y} = w`. -/
theorem planeBracket_X_X (w : Plane k) : (planeBracket w).bracket (X 0) (X 1) = w := by
  simp [planeBracket_apply, pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide),
    pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide)]

/-- Bracketing with `y` is `w` times the derivative in `x`. -/
theorem planeBracket_X_one (w f : Plane k) :
    (planeBracket w).bracket f (X 1) = w * pderiv 0 f := by
  simp [planeBracket_apply, pderiv_X_of_ne (show (1 : Fin 2) ≠ 0 by decide)]

/-- Bracketing with `x` is `-w` times the derivative in `y`. -/
theorem planeBracket_X_zero (w f : Plane k) :
    (planeBracket w).bracket f (X 0) = -(w * pderiv 1 f) := by
  simp [planeBracket_apply, pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide)]

/-- Every bracket of the plane with weight `w` is a multiple of `w`, so an ideal that contains
`w` absorbs all brackets. -/
theorem planeBracket_mem_of_mem {w : Plane k} {I : Ideal (Plane k)} (h : w ∈ I) (a b : Plane k) :
    (planeBracket w).bracket a b ∈ I :=
  Ideal.mul_mem_right _ _ h

/-- The polynomial `x` is not a multiple of `y`. -/
theorem X_zero_notMem_span_X_one [Nontrivial k] : (X 0 : Plane k) ∉ Ideal.span {X 1} := by
  intro h
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h
  have h2 := congrArg (eval ![(1 : k), 0]) hc
  simp at h2

/-- The constant `1` is not a multiple of `x`. -/
theorem one_notMem_span_X_zero [Nontrivial k] : (1 : Plane k) ∉ Ideal.span {X 0} := by
  intro h
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h
  have h2 := congrArg (eval ![(0 : k), 0]) hc
  simp at h2

/-- Differentiating a polynomial lowers its total degree, unless the derivative vanishes. -/
theorem totalDegree_pderiv_lt {f : Plane k} {i : Fin 2} (h : pderiv i f ≠ 0) :
    (pderiv i f).totalDegree < f.totalDegree := by
  obtain ⟨m, hm, hdeg⟩ := Finset.exists_mem_eq_sup (pderiv i f).support
    (MvPolynomial.support_nonempty.mpr h) fun s => s.sum fun _ e => e
  have hm' : m + Finsupp.single i 1 ∈ f.support := by
    rw [mem_support_iff]
    intro h0
    have h1 := coeff_pderiv f m (i := i)
    rw [h0, zero_mul] at h1
    exact mem_support_iff.mp hm h1
  have h2 := le_totalDegree hm'
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl] at h2
  have h3 : (pderiv i f).totalDegree = m.sum fun _ e => e := hdeg
  omega

end Plane

/-! ### Ideals closed under brackets, over a field of characteristic zero -/

section CharZero

variable {K : Type*} [Field K] [CharZero K]

/-- Over a field of characteristic zero a polynomial with vanishing partial derivatives is
constant. -/
theorem eq_C_of_pderiv_eq_zero {f : Plane K} (h : ∀ i, pderiv i f = 0) : f = C (coeff 0 f) := by
  ext m
  rw [coeff_C]
  split_ifs with hm
  · rw [← hm]
  · obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
      by_contra hcon
      exact hm (Finsupp.ext fun i => (not_not.mp fun hi => hcon ⟨i, hi⟩).symm)
    have h1 := coeff_pderiv f (m - Finsupp.single i 1) (i := i)
    have h2 : m - Finsupp.single i 1 + Finsupp.single i 1 = m :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))
    rw [h i, coeff_zero, h2] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_right (Nat.cast_add_one_ne_zero _)

/-- Over a field of characteristic zero, an ideal of `K[x, y]` that is stable under both partial
derivatives is zero or the whole ring. -/
theorem eq_bot_or_eq_top_of_pderiv_mem {I : Ideal (Plane K)}
    (hI : ∀ f ∈ I, ∀ i, pderiv i f ∈ I) : I = ⊥ ∨ I = ⊤ := by
  by_cases h0 : I = ⊥
  · exact Or.inl h0
  right
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  suffices ∀ (n : ℕ) (f : Plane K), f ∈ I → f ≠ 0 → f.totalDegree = n → I = ⊤ from
    this _ f hf hf0 rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f hf hf0 hn
    by_cases hd : ∀ i, pderiv i f = 0
    · obtain ⟨c, rfl⟩ : ∃ c, f = C c := ⟨_, eq_C_of_pderiv_eq_zero hd⟩
      have hc0 : c ≠ 0 := fun h => hf0 (by rw [h, C_0])
      rw [Ideal.eq_top_iff_one]
      have h1 := I.mul_mem_left (C c⁻¹) hf
      rwa [← C_mul, inv_mul_cancel₀ hc0, C_1] at h1
    · obtain ⟨i, hi⟩ := not_forall.mp hd
      exact ih _ (hn ▸ totalDegree_pderiv_lt hi) _ (hI f hf i) hi rfl

/-- In the symplectic plane over a field of characteristic zero, an ideal that absorbs brackets
is zero or the whole ring. -/
theorem eq_bot_or_eq_top_of_bracket_mem {I : Ideal (Plane K)}
    (h : ∀ a ∈ I, ∀ b, (planeBracket (1 : Plane K)).bracket a b ∈ I) : I = ⊥ ∨ I = ⊤ := by
  refine eq_bot_or_eq_top_of_pderiv_mem fun f hf i => ?_
  fin_cases i
  · simpa [planeBracket_X_one] using h f hf (X 1)
  · simpa [planeBracket_X_zero] using h f hf (X 0)

/-- The polynomials that some power of `w` carries into the ideal `J`. -/
def saturation (w : Plane K) (J : Ideal (Plane K)) : Ideal (Plane K) where
  carrier := {g | ∃ N : ℕ, w ^ N * g ∈ J}
  add_mem' := by
    rintro a b ⟨N, hN⟩ ⟨M, hM⟩
    refine ⟨N + M, ?_⟩
    have e : w ^ (N + M) * (a + b) = w ^ M * (w ^ N * a) + w ^ N * (w ^ M * b) := by ring
    rw [e]
    exact J.add_mem (J.mul_mem_left _ hN) (J.mul_mem_left _ hM)
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro c a ⟨N, hN⟩
    exact ⟨N, by rw [smul_eq_mul, mul_left_comm]; exact J.mul_mem_left _ hN⟩

/-- `w ∂/∂xᵢ` multiplies `w ^ N` by `N ∂w/∂xᵢ`. -/
theorem mul_pderiv_pow (w : Plane K) (i : Fin 2) (N : ℕ) :
    w * pderiv i (w ^ N) = C (N : K) * pderiv i w * w ^ N := by
  rcases N with _ | N
  · simp
  · rw [pderiv_pow, Nat.add_sub_cancel, ← C_eq_coe_nat]
    ring

/-- For the bracket `{x, y} = w` over a field of characteristic zero, an ideal that absorbs
brackets and lies in a prime ideal that does not contain `w` is zero. -/
theorem eq_bot_of_bracket_mem_of_le {w : Plane K} {J m : Ideal (Plane K)}
    (hJ : ∀ a ∈ J, ∀ b, (planeBracket w).bracket a b ∈ J) (hm : m.IsPrime) (hJm : J ≤ m)
    (hw : w ∉ m) : J = ⊥ := by
  have hstable : ∀ g ∈ saturation w J, ∀ i, pderiv i g ∈ saturation w J := by
    rintro g ⟨N, hN⟩ i
    refine ⟨N + 1, ?_⟩
    change w ^ (N + 1) * pderiv i g ∈ J
    fin_cases i
    · have h1 := hJ _ hN (X 1)
      rw [bracket_mul_left, planeBracket_X_one, planeBracket_X_one, mul_pderiv_pow] at h1
      have e : w ^ (N + 1) * pderiv 0 g =
          C (N : K) * pderiv 0 w * w ^ N * g + w ^ N * (w * pderiv 0 g) -
            C (N : K) * pderiv 0 w * (w ^ N * g) := by ring
      rw [show ((⟨0, by decide⟩ : Fin 2)) = 0 from rfl, e]
      exact J.sub_mem h1 (J.mul_mem_left _ hN)
    · have h1 := hJ _ hN (X 0)
      rw [bracket_mul_left, planeBracket_X_zero, planeBracket_X_zero, mul_pderiv_pow] at h1
      have e : w ^ (N + 1) * pderiv 1 g =
          -(-(C (N : K) * pderiv 1 w * w ^ N) * g + w ^ N * -(w * pderiv 1 g)) -
            C (N : K) * pderiv 1 w * (w ^ N * g) := by ring
      rw [show ((⟨1, by decide⟩ : Fin 2)) = 1 from rfl, e]
      exact J.sub_mem (J.neg_mem h1) (J.mul_mem_left _ hN)
  rcases eq_bot_or_eq_top_of_pderiv_mem hstable with h | h
  · exact le_bot_iff.mp (h ▸ fun g hg => ⟨0, by simpa using hg⟩)
  · obtain ⟨N, hN⟩ : (1 : Plane K) ∈ saturation w J := h ▸ Submodule.mem_top
    rw [mul_one] at hN
    exact absurd (hm.mem_of_pow_mem N (hJm hN)) hw

end CharZero

/-! ### Points of the plane -/

section Points

variable {K : Type*} [Field K]

/-- The point `(a, b)` of the plane: the maximal ideal of the polynomials that vanish there. -/
def point (a b : K) : MaximalSpectrum (Plane K) :=
  ⟨RingHom.ker (eval ![a, b]), RingHom.ker_isMaximal_of_surjective _ fun c => ⟨C c, eval_C c⟩⟩

/-- A polynomial lies in the maximal ideal of the point `(a, b)` if and only if it vanishes at that
point. -/
theorem mem_point_iff (a b : K) (f : Plane K) : f ∈ (point a b).asIdeal ↔ eval ![a, b] f = 0 :=
  Iff.rfl

/-- Different pairs of coordinates give different points. -/
theorem point_eq_point_iff (a b a' b' : K) : point a b = point a' b' ↔ a = a' ∧ b = b' := by
  constructor
  · intro h
    have h0 : (X 0 - C a : Plane K) ∈ (point a' b').asIdeal := h ▸ (by simp [mem_point_iff])
    have h1 : (X 1 - C b : Plane K) ∈ (point a' b').asIdeal := h ▸ (by simp [mem_point_iff])
    rw [mem_point_iff] at h0 h1
    simp only [map_sub, eval_X, eval_C, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    exact ⟨(sub_eq_zero.mp h0).symm, (sub_eq_zero.mp h1).symm⟩
  · rintro ⟨rfl, rfl⟩
    rfl

end Points

/-! ### Exchanging the coordinates -/

section Swap

variable {k : Type*} [CommRing k]

/-- The permutations of the two coordinates act on `k[x, y]` by renaming the variables. -/
def swapAction (k : Type*) [CommRing k] : Equiv.Perm (Fin 2) →* (Plane k ≃ₐ[k] Plane k) where
  toFun g := renameEquiv k g
  map_one' := AlgEquiv.ext fun p => by simp
  map_mul' g h := AlgEquiv.ext fun p => by simp [rename_rename, Equiv.Perm.coe_mul]

/-- A permutation of the two coordinates acts on a polynomial by renaming its variables. -/
theorem swapAction_apply (g : Equiv.Perm (Fin 2)) (f : Plane k) :
    swapAction k g f = rename g f :=
  rfl

/-- A permutation of two points is the identity or the transposition. -/
theorem perm_fin_two (g : Equiv.Perm (Fin 2)) : g = 1 ∨ g = Equiv.swap 0 1 := by
  revert g
  decide

/-- If exchanging the coordinates changes the sign of `w`, the permutations of the coordinates
preserve the bracket `{x, y} = w`. -/
theorem swapAction_bracket {w : Plane k} (hw : rename (Equiv.swap 0 1) w = -w)
    (g : Equiv.Perm (Fin 2)) (f h : Plane k) :
    (planeBracket w).bracket (swapAction k g f) (swapAction k g h) =
      swapAction k g ((planeBracket w).bracket f h) := by
  rcases perm_fin_two g with rfl | rfl
  · simp
  · have h0 (u : Plane k) : pderiv 0 (rename (Equiv.swap (0 : Fin 2) 1) u) =
        rename (Equiv.swap (0 : Fin 2) 1) (pderiv 1 u) := by
      simpa using pderiv_rename (Equiv.swap (0 : Fin 2) 1).injective 1 u
    have h1 (u : Plane k) : pderiv 1 (rename (Equiv.swap (0 : Fin 2) 1) u) =
        rename (Equiv.swap (0 : Fin 2) 1) (pderiv 0 u) := by
      simpa using pderiv_rename (Equiv.swap (0 : Fin 2) 1).injective 0 u
    simp only [swapAction_apply, planeBracket_apply, h0, h1, map_mul, map_sub, hw]
    ring

/-- Exchanging the coordinates of a polynomial and evaluating at `(a, b)` is evaluating at
`(b, a)`. -/
theorem eval_rename_swap (a b : k) (f : Plane k) :
    eval ![a, b] (rename (Equiv.swap (0 : Fin 2) 1) f) = eval ![b, a] f := by
  rw [eval_rename]
  congr 2
  funext i
  fin_cases i <;> simp

end Swap

end PoissonPlane

end
