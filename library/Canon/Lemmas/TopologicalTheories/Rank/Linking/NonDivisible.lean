/-
The linking number of the generator of the cyclic module is prime to the roots.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Linking.CoverDuality
import Canon.Lemmas.TopologicalTheories.Rank.Linking.CrossedCochain
import Canon.Lemmas.TopologicalFour.InfiniteRank.Blanchfield.Linking
import Canon.Lemmas.TopologicalFour.InfiniteRank.Blanchfield.Roots
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# The linking number of the cyclic Alexander module

On a closed oriented three-manifold whose coefficient system is the degree and whose Alexander
module is cyclic on a loop with annihilator `p²`, `p = t + t⁻¹ - 1`, let `w` be a cochain of
degree one with value one on the loop and coboundary `ε p²`. Then no prime factor of `p` divides
the value of `w ⌣ ε` on the fundamental chain: otherwise twisted duality at a sixth root of unity
would make `ε` exact there, and `ε p²/q` exact, against the annihilator.

## Main results

* `FarTopology.Rank.Linking.circleEval_cupValue_ne_zero`: the value at a root is not zero.
* `FarTopology.Rank.Linking.exists_linking_not_dvd`: the linking class with its properties.
-/

open CategoryTheory Simplicial AlgebraicTopology GroupRing MulOpposite SingularSimplex
open TopManifold TopManifold.IsEquivariantL2Signature Knot.CassonGordon
open MonoidAlgebra Multiplicative
open TopologicalFour.InfiniteRank
open scoped ComplexConjugate

noncomputable section

namespace FarTopology.Rank.Linking

variable {X : Type} [TopologicalSpace X] {a : singularCochain X (Multiplicative ℤ) 1}

/-! ### Values at a point of the circle -/

/-- The multipliers of the edges at a point of the circle. -/
abbrev circleMultiplier (θ : ℝ) (a : singularCochain X (Multiplicative ℤ) 1) :
    singularCochain X ℂ 1 :=
  fun e => circleEval θ (monomial (a e))

/-- The first edge of a simplex in the twisted coboundary. -/
theorem edgeValue_firstEdge {n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌) :
    edgeValue a 0 1 (Fin.zero_le _) σ = a (firstEdge σ) := by
  rw [edgeValue, firstEdge]
  exact congrArg (fun f : ⦋1⦌ ⟶ ⦋n + 1⦌ =>
    a ((TopCat.toSSet.obj (TopCat.of X)).map f.op σ))
      (simplexHom_ext_val _ _ fun k => by
        rw [frontFace_val]
        fin_cases k <;> rfl)

/-- The values of a coboundary are the twisted differential of the values. -/
theorem circleEval_equivariantCoboundary (θ : ℝ) {n : ℕ}
    (φ : singularCochain X LaurentAlgebra n) :
    (fun σ => circleEval θ (equivariantCoboundary a φ σ)) =
      twistedDifferential (circleMultiplier θ a) n fun σ => circleEval θ (φ σ) := by
  funext σ
  simp only [equivariantCoboundary, map_add, map_sum, map_mul, map_zsmul, edgeValue_firstEdge]
  rfl

/-- The value of a linking number at a point of the circle. -/
theorem circleEval_cupValue (θ : ℝ) (z : singularChain X 3)
    (φ : singularCochain X LaurentAlgebra 1) (ψ : singularCochain X LaurentAlgebra 2) :
    circleEval θ (cupValue a 1 2 3 z φ ψ) = characterCup (circleMultiplier θ a) z
      (fun σ => circleEval θ (φ σ)) (fun σ => circleEval θ (ψ σ)) := by
  rw [cupValue_apply, characterCup]
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single σ j =>
    have h : edgeValue a 0 ((backFace 2 3).toOrderHom 0) (Fin.zero_le _) σ =
        a ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace 1 3).op σ) := by
      rw [edgeValue]
      exact congrArg (fun f : ⦋1⦌ ⟶ ⦋3⦌ => a ((TopCat.toSSet.obj (TopCat.of X)).map f.op σ))
        (simplexHom_ext_val _ _ fun k => by
          rw [frontFace_val]
          fin_cases k <;> rfl)
    simp [twistedCup, edgeFromZero, h, circleEval_adjointElement]

/-! ### The roots -/

/-- The element `t - 1 + t⁻¹` is the product of the primes at the sixth roots and a unit. -/
theorem exists_rootElement_eq : ∃ u : LaurentAlgebra, IsUnit u ∧
    rootElement = rootPrime (Real.pi / 3) * rootPrime (-(Real.pi / 3)) * u := by
  refine ⟨monomial (ofAdd (-1)), IsUnit.of_mul_eq_one (monomial (ofAdd 1))
    (by simp [monomial, single_mul_single, one_def]), ?_⟩
  have hsum : Complex.exp ((Real.pi / 3 : ℝ) * Complex.I) +
      Complex.exp ((-(Real.pi / 3) : ℝ) * Complex.I) = 1 := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three]
    push_cast
    ring
  have hprod : Complex.exp ((Real.pi / 3 : ℝ) * Complex.I) *
      Complex.exp ((-(Real.pi / 3) : ℝ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    simp
  have h : monomial (ofAdd (-1)) * monomial (ofAdd 1) = 1 := by
    simp [monomial, single_mul_single, one_def]
  have hs : single (1 : Multiplicative ℤ) (Complex.exp ((Real.pi / 3 : ℝ) * Complex.I)) +
      single 1 (Complex.exp ((-(Real.pi / 3) : ℝ) * Complex.I)) = (1 : LaurentAlgebra) := by
    rw [← MonoidAlgebra.single_add, hsum, one_def]
  have hp : single (1 : Multiplicative ℤ) (Complex.exp ((Real.pi / 3 : ℝ) * Complex.I)) *
      single 1 (Complex.exp ((-(Real.pi / 3) : ℝ) * Complex.I)) = (1 : LaurentAlgebra) := by
    rw [single_mul_single, hprod, mul_one, one_def]
  simp only [rootElement, rootPrime, monomial] at *
  linear_combination (-(single (ofAdd (1 : ℤ)) (1 : ℂ)) + 1) * h +
    (single (ofAdd (1 : ℤ)) (1 : ℂ) * single (ofAdd (-1 : ℤ)) 1) * hs -
    single (ofAdd (-1 : ℤ)) (1 : ℂ) * hp

/-- The element `t - 1 + t⁻¹` is self-conjugate. -/
theorem adjointElement_rootElement : adjointElement rootElement = rootElement := by
  rw [rootElement, adjointElement_add, adjointElement_sub, adjointElement_one,
    adjointElement_single, adjointElement_single, ← ofAdd_neg, ← ofAdd_neg, neg_neg, map_one]
  ring

/-- The element `t - 1 + t⁻¹` is not zero. -/
theorem rootElement_ne_zero : rootElement ≠ 0 := by
  obtain ⟨u, hu, h⟩ := exists_rootElement_eq
  rw [h]
  exact mul_ne_zero (mul_ne_zero (prime_rootPrime _).ne_zero (prime_rootPrime _).ne_zero) hu.ne_zero

/-! ### The linking number -/

variable [T2Space X] [CompactSpace X] [PathConnectedSpace X]
  {O : singularChain X 3 → X → Prop} (hO : IsOrientation O) {z : singularChain X 3}
  (hz : IsOrientedFundamentalChain O Set.univ z) (hzb : singularChainBoundary X 3 z = 0)
  (ha : IsGroupCocycle a) {x : X} {γ : Path x x}
  (hP : IsAlexanderPair (cocycleHom ha x)
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))
include hO hz hzb hP

/-- **The value at a root is not zero.** -/
theorem circleEval_cupValue_ne_zero {k : ℤ} {θ : ℝ} (hθ : θ = 2 * Real.pi * k / (6 : ℕ))
    (hθp : rootPrime θ ∣ rootElement) {w : singularCochain X LaurentAlgebra 1}
    {ε : singularCochain X LaurentAlgebra 2}
    (hw : equivariantCoboundary a w = op (rootElement * rootElement) • ε)
    (hwγ : rootElement * rootElement ∣ w (ofPath γ) - 1) :
    circleEval θ (cupValue a 1 2 3 z w ε) ≠ 0 := by
  intro h0
  set p := rootElement
  set q := rootPrime θ
  set ev := circleEval θ
  set a6 : singularCochain X (ZMod 6) 1 := fun e => ((k * (a e).toAdd : ℤ) : ZMod 6) with ha6
  set χ : AddChar (ZMod 6) ℂ := ZMod.stdAddChar
  have hu : circleMultiplier θ a = charMultiplier χ a6 := funext fun e => by
    show circleEval θ _ = ZMod.stdAddChar _
    rw [circleEval_single, one_mul, ha6, ZMod.stdAddChar_coe, hθ]
    congr 1
    push_cast
    ring
  have hqp : q ∣ p * p := hθp.mul_right p
  have hq : IsCoprime (1 - monomial (ofAdd 1)) q :=
    isCoprime_one_sub_rootElement.of_isCoprime_of_dvd_right hθp
  have hevε : twistedDifferential (circleMultiplier θ a) 2 (fun σ => ev (ε σ)) = 0 := by
    rw [← circleEval_equivariantCoboundary]
    have h : equivariantCoboundary a ε = 0 := by
      have h := congrArg (twistedCoboundary a 2) hw
      rw [map_smul, twistedCoboundary_apply, twistedCoboundary_twistedCoboundary ha] at h
      refine funext fun σ => (mul_eq_zero.1 (congrFun h σ).symm).resolve_right ?_
      exact mul_ne_zero rootElement_ne_zero rootElement_ne_zero
    simp [h]
    rfl
  -- the class of `ε` at the root is orthogonal to everything
  have hpair : ∀ φ : singularCochain X ℂ 1,
      twistedDifferential (circleMultiplier θ a) 1 φ = 0 →
      characterCup (circleMultiplier θ a) z φ (fun σ => ev (ε σ)) = 0 := by
    intro φ hφ
    set α := φ (ofPath γ)
    set v : singularCochain X LaurentAlgebra 1 :=
      (fun e => single (1 : Multiplicative ℤ) (φ e)) -
        op (single (1 : Multiplicative ℤ) α) • w with hv
    have hev : ∀ c : ℂ, ev (single 1 c) = c := fun c => by simp [ev, circleEval_single]
    have hdv : ∀ σ, q ∣ equivariantCoboundary a v σ := fun σ => by
      rw [rootPrime_dvd_iff, hv, ← twistedCoboundary_apply, map_sub, Pi.sub_apply, map_sub,
        map_smul, twistedCoboundary_apply, twistedCoboundary_apply, hw]
      have h1 := congrFun (circleEval_equivariantCoboundary (a := a) θ fun e => single 1 (φ e)) σ
      rw [show (fun σ => circleEval θ (single 1 (φ σ))) = φ from funext fun e => hev _, hφ] at h1
      rw [h1]
      simp [smul_eq_mul_unop, (rootPrime_dvd_iff θ _).1 hqp]
    have hvγ : q ∣ v (ofPath γ) := by
      rw [rootPrime_dvd_iff, hv]
      have h1 := (rootPrime_dvd_iff θ _).1 (hqp.trans hwγ)
      rw [map_sub, map_one, sub_eq_zero] at h1
      simp [hev, h1, α, ev]
    obtain ⟨c, hc⟩ := exists_dvd_sub_coboundary ha hP hq hdv hvγ
    have hφeq : (fun e =>
        ev ((op (single (1 : Multiplicative ℤ) α) • w + equivariantCoboundary a c) e)) = φ :=
      funext fun e => by
        have h1 := (rootPrime_dvd_iff θ _).1 (hc e)
        rw [hv, map_sub, sub_eq_zero, Pi.sub_apply, map_sub] at h1
        rw [Pi.add_apply, map_add, ← h1, hev, add_sub_cancel]
    have hstokes : cupValue a 1 2 3 z (equivariantCoboundary a c) ε = 0 := by
      have hε0 : equivariantCoboundary a ε = 0 := by
        have h := congrArg (twistedCoboundary a 2) hw
        rw [map_smul, twistedCoboundary_apply, twistedCoboundary_twistedCoboundary ha] at h
        exact funext fun σ => (mul_eq_zero.1 (congrFun h σ).symm).resolve_right
          (mul_ne_zero rootElement_ne_zero rootElement_ne_zero)
      have h := cupValue_singularChainBoundary ha 0 2 z c ε
      rw [hzb, hε0, map_zero, pow_zero, one_smul, add_zero, cupValue_apply, map_zero] at h
      exact h.symm
    rw [← hφeq, ← circleEval_cupValue, cupValue_add_left, cupValue_smul_left, hstokes, add_zero,
      map_mul, h0, mul_zero]
  -- twisted duality on the cover of order six
  have hX : ∀ y : X, ∃ (C : Set (EuclideanSpace ℝ (Fin 3))), Convex ℝ C ∧
      ∃ Φ : OpenPartialHomeomorph X C, y ∈ Φ.source := fun y => by
    obtain ⟨e, hy, -⟩ := hO y
    exact ⟨Set.univ, convex_univ,
      e.transHomeomorph (Homeomorph.Set.univ _).symm, by simpa using hy⟩
  have := locallyPathConnectedSpace_of_convexModel hX
  have ha6c : a6 ∈ singularCocyclesB ℤ X (ZMod 6) 1 := by
    rw [singularCocycles_one_eq]
    intro s
    have h := congrArg toAdd (isCocycle_of_isGroupCocycle ha s)
    rw [toAdd_mul] at h
    simp only [ha6, ← h]
    push_cast
    ring
  obtain ⟨E, tE, actE, pc, b, hpc, hp, -⟩ :=
    exists_isCocycleCover ha6c (exists_primitive_near hX ha6c)
  have hcov : IsCoveringMap pc := hpc.toMultiplicative.isCoveringMap
  have : T2Space E := hcov.t2Space
  have : CompactSpace E := hpc.toMultiplicative.compactSpace_of_finite
  rw [hu] at hevε hpair
  obtain ⟨η, hη⟩ :=
    exists_twistedDifferential_eq_of_forall_characterCup hp hcov χ hO hz hevε hpair
  -- then `ε p² / q` is exact, against the annihilator
  set bη : singularCochain X LaurentAlgebra 1 := fun e => single 1 (η e) with hbη
  have hd : ∀ σ, q ∣ ε σ - equivariantCoboundary a bη σ := fun σ => by
    rw [rootPrime_dvd_iff, map_sub, sub_eq_zero]
    have h1 := congrFun (circleEval_equivariantCoboundary (a := a) θ bη) σ
    rw [show (fun σ => circleEval θ (bη σ)) = η from
      funext fun e => by simp [bη, circleEval_single], hu, hη] at h1
    exact h1.symm
  set v := w - op (p * p) • bη with hv
  have hdv : ∀ σ, p * p * q ∣ equivariantCoboundary a v σ := fun σ => by
    rw [hv, ← twistedCoboundary_apply, map_sub, Pi.sub_apply, map_smul, twistedCoboundary_apply,
      twistedCoboundary_apply, hw, Pi.smul_apply, Pi.smul_apply, smul_eq_mul_unop,
      smul_eq_mul_unop, unop_op, ← sub_mul, mul_comm _ (p * p)]
    exact mul_dvd_mul_left _ (hd σ)
  have hann := dvd_rootElement_sq_mul ha hP
    ((isCoprime_one_sub_rootElement.mul_right isCoprime_one_sub_rootElement).mul_right hq) hdv
  have hqv : q ∣ v (ofPath γ) :=
    (mul_dvd_mul_iff_left (mul_ne_zero rootElement_ne_zero rootElement_ne_zero)).1 hann
  have h1 := (rootPrime_dvd_iff θ _).1 (hqp.trans hwγ)
  have h2 := (rootPrime_dvd_iff θ _).1 hqv
  have h3 := (rootPrime_dvd_iff θ _).1 hqp
  rw [map_sub, map_one, sub_eq_zero] at h1
  simp [hv, smul_eq_mul_unop, h1, h3] at h2

/-- **The linking class**: a cocycle `ε` with a cochain `w` cobounding `ε p²`, of value one on the
loop, whose linking number is divisible by no prime factor of `p`. -/
theorem exists_linking_not_dvd :
    ∃ (w : singularCochain X LaurentAlgebra 1) (ε : singularCochain X LaurentAlgebra 2),
      equivariantCoboundary a w = op (rootElement * rootElement) • ε ∧
        equivariantCoboundary a ε = 0 ∧ rootElement * rootElement ∣ w (ofPath γ) - 1 ∧
        ∀ q, Prime q → q ∣ rootElement → ¬ q ∣ cupValue a 1 2 3 z w ε := by
  obtain ⟨w, hw, hwγ⟩ := exists_cochain_value_one ha hP
  choose ε hε using hw
  have hwε : equivariantCoboundary a w = op (rootElement * rootElement) • ε :=
    funext fun σ => by rw [Pi.smul_apply, smul_eq_mul_unop, unop_op, hε, mul_comm]
  refine ⟨w, ε, hwε, ?_, hwγ, fun q hq hqp hqc => ?_⟩
  · have h := congrArg (twistedCoboundary a 2) hwε
    rw [map_smul, twistedCoboundary_apply, twistedCoboundary_twistedCoboundary ha] at h
    exact funext fun σ => (mul_eq_zero.1 (congrFun h σ).symm).resolve_right
      (mul_ne_zero rootElement_ne_zero rootElement_ne_zero)
  obtain ⟨u, hu, hfac⟩ := exists_rootElement_eq
  have key : ∀ k : ℤ, ∀ θ : ℝ, θ = 2 * Real.pi * k / (6 : ℕ) → rootPrime θ ∣ rootElement →
      q ∣ rootPrime θ → False := fun k θ hθ hθp hqθ => by
    have h := ((prime_rootPrime θ).irreducible.associated_of_dvd hq.irreducible ?_)
    · exact circleEval_cupValue_ne_zero hO hz hzb ha hP hθ hθp hwε hwγ
        ((rootPrime_dvd_iff θ _).1 (h.dvd.trans hqc))
    · exact (hq.irreducible.associated_of_dvd (prime_rootPrime θ).irreducible hqθ).symm.dvd
  rw [hfac] at hqp
  rcases hq.dvd_or_dvd hqp with h | h
  · rcases hq.dvd_or_dvd h with h | h
    · exact key 1 _ (by push_cast; ring) (hfac ▸ (dvd_mul_right _ _).mul_right u) h
    · exact key (-1) _ (by push_cast; ring) (hfac ▸ (dvd_mul_left _ _).mul_right u) h
  · exact hq.not_isUnit (isUnit_of_dvd_unit h hu)

end FarTopology.Rank.Linking
