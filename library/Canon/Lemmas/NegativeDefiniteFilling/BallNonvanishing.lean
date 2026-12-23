/-
The algebra of non-vanishing of the map of a rational ball part of a negative definite filling.
-/
import Canon.Lemmas.NegativeDefiniteFilling.TowerOnto

/-!
# Non-vanishing on the towers of a rational ball part

The map of one-handles followed by as many two-handles, between rational homology spheres, is
shown to be non-zero on `HF^∞` in two steps.  Two such cobordisms that become equal after further
steps, each injective there, vanish at the same classes; this carries slides over a knot of
framing `-1`.  In the base case the class of a one-handle has the parity that the third manifold
of the surgery triangle does not reach, so the map of the two-handle does not kill it.  A non-zero
map between single towers is injective, so steps compose.

## Main results

* `FloerAnalysis.GradedTower.map_eq_zero_iff_of_slides`: invariance under a chain of slides.
* `FloerAnalysis.GradedTower.map_ne_zero_of_parity`: the base case by parity.
* `FloerAnalysis.GradedTower.degree_modEq_of_singleTower`: a single tower has one parity.
* `FloerAnalysis.GradedTower.injective_of_ne_zero`: non-zero maps of single towers are injective.
-/

open scoped Polynomial LaurentPolynomial
open Polynomial HeegaardFloer HeegaardFloer.PolynomialHomology

noncomputable section

namespace FloerAnalysis

namespace GradedTower

section Slides

variable {R : Type*} [Semiring R] {ι : Type*} {A : Type*} {B : ι → Type*} [AddCommMonoid A]
  [Module R A] [∀ i, AddCommMonoid (B i)] [∀ i, Module R (B i)]

/-- Cobordisms `i` and `j` that become one cobordism after steps injective on the towers kill the
same classes; so do the two ends of a chain of such pairs. -/
theorem map_eq_zero_iff_of_slides (f : ∀ i, A →ₗ[R] B i) {i j : ι}
    (h : Relation.ReflTransGen (fun i j => ∃ (C : Type) (_ : AddCommMonoid C) (_ : Module R C)
      (e : B i →ₗ[R] C) (e' : B j →ₗ[R] C),
        Function.Injective e ∧ Function.Injective e' ∧ e ∘ₗ f i = e' ∘ₗ f j) i j)
    (a : A) : f i a = 0 ↔ f j a = 0 := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
    obtain ⟨C, _, _, e, e', he, he', heq⟩ := hs
    rw [ih, ← map_eq_zero_iff e he, ← map_eq_zero_iff e' he', ← LinearMap.comp_apply, heq,
      LinearMap.comp_apply]

end Slides

section Parity

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- **The base case by parity.**  In an exact pair `A → B → C` of graded groups, with all of `A`
in degrees congruent to `p` modulo two and the first map of degree `t`, a non-zero class of `B`
of a degree not congruent to `p + t` survives in `C`. -/
theorem map_ne_zero_of_parity {P : ℤ → AddSubgroup B} {Q : ℤ → AddSubgroup A}
    (hP : DirectSum.IsInternal P) (hQ : DirectSum.IsInternal Q) (g : A →+ B) (f : B →+ C)
    (hex : Function.Exact g f) {t p k : ℤ} (hg : ∀ l, ∀ a ∈ Q l, g a ∈ P (l + t))
    (hA : ∀ l, ∀ a ∈ Q l, a ≠ 0 → l ≡ p [ZMOD 2]) (hk : ¬k ≡ p + t [ZMOD 2]) {θ : B}
    (hθ : θ ∈ P k) (hne : θ ≠ 0) : f θ ≠ 0 := by
  classical
  intro h0
  obtain ⟨a, rfl⟩ := (hex θ).1 h0
  let dP := hP.chooseDecomposition
  let dQ := hQ.chooseDecomposition
  refine hne ?_
  rw [← DirectSum.decompose_of_mem_same P hθ]
  conv_lhs => rw [← DirectSum.sum_support_decompose Q a]
  rw [map_sum, DirectSum.decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_eq_zero fun l hl => ?_
  have hmem := (DirectSum.decompose Q a l).2
  have hnz : ((DirectSum.decompose Q a l : Q l) : A) ≠ 0 := fun e =>
    DFinsupp.mem_support_iff.1 hl (Subtype.ext e)
  exact DirectSum.decompose_of_mem_ne P (hg l _ hmem) fun e =>
    hk (e ▸ (hA l _ hmem hnz).add_right t)

end Parity

section Tower

open FlavourLevels

variable {K : Type*} [Field K] {G G' : Type*} [Finite G] {c : G → G → ℤ → K} {M : G → ℤ}

/-- **A single tower has one parity**: the degrees of two non-zero homogeneous classes agree
modulo two. -/
theorem degree_modEq_of_singleTower (H : IsGradedBy c M)
    (e : (levelHomology c Flavour.infinity.levels) ≃ₗ[K[X]] K[T;T⁻¹]) {k k' : ℤ} {h h' : (levelHomology c Flavour.infinity.levels)}
    (hh : h ∈ levelInfinityPiece c M k) (hh' : h' ∈ levelInfinityPiece c M k') (hne : h ≠ 0)
    (hne' : h' ≠ 0) : k ≡ k' [ZMOD 2] := by
  classical
  obtain ⟨i, j, b, hb⟩ := exists_pow_smul_eq H e hh hh' hne
  have hint : DirectSum.IsInternal (levelInfinityPiece c M) := isInternal_piece H Flavour.infinity
  let dec := hint.chooseDecomposition
  have hx : (X : K[X]) ^ i • h' ≠ 0 := fun h0 => by
    have := congrArg e h0
    rw [map_smul, map_zero, Algebra.smul_def, LaurentPolynomial.algebraMap_eq_toLaurent,
      mul_eq_zero, Polynomial.toLaurent_eq_zero, e.map_eq_zero_iff] at this
    exact this.elim (pow_ne_zero i X_ne_zero) hne'
  have h₁ := pow_smul_mem_infinityPiece H hh' i
  have h₂ : C b • (X : K[X]) ^ j • h ∈ levelInfinityPiece c M (k - 2 * j) :=
    C_smul_mem_piece (H.commute Flavour.infinity) b (pow_smul_mem_infinityPiece H hh j)
  rw [← hb] at h₂
  have : k' - 2 * (i : ℤ) = k - 2 * j := by
    by_contra hl
    exact hx (by rw [← DirectSum.decompose_of_mem_same (levelInfinityPiece c M) h₁,
      DirectSum.decompose_of_mem_ne (levelInfinityPiece c M) h₂ fun e => hl e.symm])
  rw [Int.modEq_iff_dvd]
  exact ⟨(i : ℤ) - j, by omega⟩

omit [Finite G] in
/-- **A non-zero map between single towers is injective.** -/
theorem injective_of_ne_zero {V W : Type*} [AddCommGroup V] [Module K[X] V] [AddCommGroup W]
    [Module K[X] W] (e : V ≃ₗ[K[X]] K[T;T⁻¹]) (e' : W ≃ₗ[K[X]] K[T;T⁻¹])
    (φ : V →ₗ[K[X]] W) (hne : φ ≠ 0) : Function.Injective φ := by
  have key : ∀ v, ∃ (n : ℕ) (P : K[X]), (X : K[X]) ^ n • v = P • e.symm 1 ∧
      (P = 0 → v = 0) := fun v => by
    obtain ⟨n, P, hP⟩ := LaurentPolynomial.exists_T_pow (e v)
    refine ⟨n, P, e.injective ?_, fun h0 => e.map_eq_zero_iff.1 ?_⟩
    · rw [map_smul, map_smul, LinearEquiv.apply_symm_apply, Algebra.smul_def, Algebra.smul_def,
        LaurentPolynomial.algebraMap_eq_toLaurent, LaurentPolynomial.algebraMap_eq_toLaurent,
        hP, Polynomial.toLaurent_X_pow, mul_one, mul_comm]
    · rw [h0, map_zero] at hP
      exact (mul_eq_zero.1 hP.symm).resolve_right (LaurentPolynomial.isUnit_T _).ne_zero
  have hreg : ∀ (Q : K[X]) (w : W), Q • w = 0 → Q = 0 ∨ w = 0 := fun Q w h => by
    have := congrArg e' h
    rw [map_smul, map_zero, Algebra.smul_def, LaurentPolynomial.algebraMap_eq_toLaurent,
      mul_eq_zero, Polynomial.toLaurent_eq_zero, e'.map_eq_zero_iff] at this
    exact this
  rw [injective_iff_map_eq_zero]
  intro v hv
  obtain ⟨n, P, hP, hP0⟩ := key v
  have h := congrArg φ hP
  rw [map_smul, map_smul, hv, smul_zero] at h
  refine (hreg P _ h.symm).elim hP0 fun h1 => absurd ?_ hne
  refine LinearMap.ext fun w => ?_
  obtain ⟨m, Q, hQ, -⟩ := key w
  have h' := congrArg φ hQ
  rw [map_smul, map_smul, h1, smul_zero] at h'
  exact (hreg _ _ h').resolve_left (pow_ne_zero m X_ne_zero)

end Tower

end GradedTower

end FloerAnalysis

end
