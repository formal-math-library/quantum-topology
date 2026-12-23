/-
The class dual to the loop of a cyclic root module.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Duality.Closed
import Canon.Lemmas.TopologicalTheories.Rank.Linking.CycleSpan
import Canon.Lemmas.TopologicalTheories.Rank.Linking.NonDivisible
import Canon.Lemmas.TopologicalTheories.Rank.Linking.RootModule
import Canon.Lemmas.TopologicalTheories.Rank.Survival.Step

/-!
# The class dual to the loop of a cyclic root module

On a closed oriented three-manifold with a cyclic root module on a loop there is a twisted class
`ε` of degree two which is dual to the loop, generates modulo coboundaries and has a cochain `w`
cobounding `ε p²` with linking number divisible by no prime factor of `p`.

Route: every cap product with the fundamental cycle is a multiple of the loop, which `p²` kills;
the multiple for the linking class is its linking number modulo `p²`, a unit there; the twisted
duality of closed manifolds makes the cap product injective.

## Main results

* `FarTopology.Rank.Linking.exists_dual_class`.
-/

open CategoryTheory Simplicial AlgebraicTopology SingularSimplex MulOpposite
open TopManifold TopManifold.IsEquivariantL2Signature GroupRing
open MonoidAlgebra Multiplicative
open TopologicalFour TopologicalFour.InfiniteRank TopologicalFour.LTwo

noncomputable section

namespace FarTopology.Rank.Linking

variable {X : Type} [TopologicalSpace X] {a : singularCochain X (Multiplicative ℤ) 1}

/-- The inversion of the variable fixes `t - 1 + t⁻¹`. -/
theorem flipHom_rootElement : flipHom rootElement = rootElement := by
  rw [rootElement]
  simp only [map_add, map_sub, map_one, flipHom_single, ← ofAdd_neg, neg_neg]
  ring

/-- The cap product of a cocycle with a cycle is a cycle. -/
theorem cupValue_coboundary_left_eq_zero (ha : IsGroupCocycle a) {z : singularChain X 3}
    (hzb : singularChainBoundary X 3 z = 0) {v : singularCochain X LaurentAlgebra 2}
    (hv : equivariantCoboundary a v = 0) (b : singularCochain X LaurentAlgebra 0) :
    cupValue a 1 2 3 z (equivariantCoboundary a b) v = 0 := by
  have h := cupValue_singularChainBoundary ha 0 2 z b v
  rw [hzb, hv, map_zero, pow_zero, one_smul, add_zero, cupValue_apply, map_zero] at h
  exact h.symm

/-- An element prime to the two prime factors of `p` is invertible modulo `p²`. -/
theorem isCoprime_of_not_dvd {c : LaurentAlgebra}
    (hc : ∀ q, Prime q → q ∣ rootElement → ¬ q ∣ c) :
    IsCoprime c (rootElement * rootElement) := by
  have key : ∀ θ, rootPrime θ ∣ rootElement → IsCoprime c (rootPrime θ) := fun θ hθ => by
    have hev : circleEval θ c ≠ 0 := fun h =>
      hc _ (prime_rootPrime θ) hθ ((rootPrime_dvd_iff θ c).2 h)
    obtain ⟨k, hk⟩ : rootPrime θ ∣ c - single (1 : Multiplicative ℤ) (circleEval θ c) := by
      rw [rootPrime_dvd_iff, map_sub, circleEval_single]
      simp
    refine ⟨single 1 (circleEval θ c)⁻¹, -(single 1 (circleEval θ c)⁻¹ * k), ?_⟩
    have h1 : single (1 : Multiplicative ℤ) (circleEval θ c)⁻¹ * single 1 (circleEval θ c) =
        (1 : LaurentAlgebra) := by
      rw [single_mul_single, inv_mul_cancel₀ hev, mul_one, one_def]
    linear_combination (single (1 : Multiplicative ℤ) (circleEval θ c)⁻¹) * hk + h1
  obtain ⟨u, hu, hfac⟩ := exists_rootElement_eq
  have hp : IsCoprime c rootElement := by
    rw [hfac]
    refine (IsCoprime.mul_right (key _ ?_) (key _ ?_)).mul_right ?_
    · rw [hfac]; exact (dvd_mul_right _ _).mul_right u
    · rw [hfac]; exact (dvd_mul_left _ _).mul_right u
    · exact ⟨0, ((hu.unit⁻¹ : LaurentAlgebraˣ) : LaurentAlgebra), by
        rw [zero_mul, zero_add, IsUnit.val_inv_mul]⟩
  exact hp.mul_right hp

variable [T2Space X] [CompactSpace X] [SecondCountableTopology X] [PathConnectedSpace X]
  (hX : ∀ x : X, ∃ Φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3)), x ∈ Φ.source)
  {O : singularChain X 3 → X → Prop} (hO : IsOrientation O) {z : singularChain X 3}
  (hzO : IsOrientedFundamentalChain O Set.univ z) (hz : IsLocallyGenerating z)
include hX hO hzO hz

/-- **The dual class.** -/
theorem exists_dual_class {α : C(Circle, X)} (h : HasCyclicRootModule X α) :
    ∃ (a : singularCochain X (Multiplicative ℤ) 1) (ha : IsGroupCocycle a)
      (w : singularCochain X LaurentAlgebra 1) (ε : singularCochain X LaurentAlgebra 2),
      Function.Surjective (cocycleHom ha (α 1)) ∧ a (ofPath (FundamentalGroup.circleLoop α)) = 1 ∧
      equivariantCoboundary a ε = 0 ∧
      equivariantCoboundary a w = op (rootElement * rootElement) • ε ∧
      (∀ q, Prime q → q ∣ rootElement → ¬ q ∣ cupValue a 1 2 3 z w ε) ∧
      (fun ψ => cupValue a 1 2 3 z ψ ε) - Rank.loopValue (FundamentalGroup.circleLoop α) ∈
        boundaryFunctionals a 1 ∧
      ∀ v : singularCochain X LaurentAlgebra 2, equivariantCoboundary a v = 0 →
        ∃ (r : LaurentAlgebra) (b : singularCochain X LaurentAlgebra 1),
          v = op r • ε + equivariantCoboundary a b := by
  obtain ⟨a, ha, hd, hP, hall⟩ := exists_degreeCocycle h
  rw [loopClass, FundamentalGroup.circleClass] at hP
  set γ := FundamentalGroup.circleLoop α
  set p := rootElement
  have hγ : a (ofPath γ) = 1 := loop_degree ha hP
  have hker : ∀ (A : Type) [AddCommGroup A] [Module LaurentAlgebra A]
      (c : FundamentalGroup X (α 1) → A),
      (∀ g g', c (g * g') = c g + monomial (cocycleHom ha (α 1) g) • c g') →
        c (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = 0 →
          ∀ g, cocycleHom ha (α 1) g = 1 → c g = 0 := fun A _ _ c hc => (hall A c hc).2
  -- `p²` kills the loop
  have hkill : ∀ s, (fun φ => adjointElement (φ (ofPath γ)) * (p * p * s)) ∈
      boundaryFunctionals a 1 := fun s => by
    have h1 := smul_loopFunctional_mem ha γ hγ (r := p * p)
      (hall _ _ (loopCrossed_mul ha (α 1))).1
    have h2 := mul_right_mem_boundaryFunctionals h1 s
    simpa only [map_mul, flipHom_rootElement, mul_assoc, p] using h2
  -- every cap product is a multiple of the loop
  have hcap : ∀ v, equivariantCoboundary a v = 0 → ∃ r, (fun ψ => cupValue a 1 2 3 z ψ v) -
      (fun φ => adjointElement (φ (ofPath γ)) * r) ∈ boundaryFunctionals a 1 := fun v hv => by
    obtain ⟨c, hc⟩ := exists_chainValue_eq_cupValue (a := a) z v
    obtain ⟨r, hr⟩ := exists_chainValue_sub_mem ha hγ hd hker (c := c) fun b => by
      rw [← hc]
      exact cupValue_coboundary_left_eq_zero ha hz.1 hv b
    exact ⟨r, by rwa [show (fun ψ => cupValue a 1 2 3 z ψ v) = fun ψ => chainValue 1 c ψ from
      funext hc]⟩
  obtain ⟨w, ε, hw, hε, hwγ, hnd⟩ := exists_linking_not_dvd hO hzO hz.1 ha hP
  obtain ⟨r, hr⟩ := hcap ε hε
  -- the multiple is the linking number modulo `p²`
  have hcong : p * p ∣ cupValue a 1 2 3 z w ε - r := by
    obtain ⟨d, hd'⟩ := mem_boundaryFunctionals.1 hr
    have h1 := hd' w
    rw [hw, Pi.sub_apply] at h1
    have h2 : p * p ∣ chainValue 2 d (op (p * p) • ε) := by
      clear hd' h1
      induction d using Finsupp.induction_linear with
      | zero => simp
      | add c c' h h' => rw [map_add, Pi.add_apply]; exact dvd_add h h'
      | single σ b =>
        rw [chainValue_single, Pi.smul_apply, smul_eq_mul_unop, unop_op, adjointElement_mul,
          adjointElement_mul, adjointElement_rootElement]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _
    obtain ⟨s, hs⟩ := hwγ
    have h3 : adjointElement (w (ofPath γ)) = 1 + p * p * adjointElement s := by
      rw [← sub_eq_iff_eq_add', ← adjointElement_one, ← adjointElement_sub, hs,
        adjointElement_mul, adjointElement_mul, adjointElement_rootElement]
      ring
    rw [← h1] at h2
    obtain ⟨k, hk⟩ := h2
    exact ⟨k + adjointElement s * r, by rw [h3] at hk; linear_combination hk⟩
  obtain ⟨x, y, hxy⟩ : IsCoprime r (p * p) := isCoprime_of_not_dvd fun q hq hqp hqr =>
    hnd q hq hqp (by simpa using dvd_add (dvd_trans (hqp.mul_right p) hcong) hqr)
  -- the rescaled class
  have hdual : (fun ψ => cupValue a 1 2 3 z ψ (op x • ε)) - Rank.loopValue γ ∈
      boundaryFunctionals a 1 := by
    have h1 := sub_mem (mul_right_mem_boundaryFunctionals hr x) (hkill y)
    refine (congrArg (· ∈ boundaryFunctionals a 1) (funext fun φ => ?_)).mpr h1
    simp only [Pi.sub_apply, map_smul, smul_eq_mul_unop, unop_op, Rank.loopValue]
    linear_combination (adjointElement (φ (ofPath γ))) * hxy
  have hεx : equivariantCoboundary a (op x • ε) = 0 := by
    rw [← twistedCoboundary_apply, map_smul, twistedCoboundary_apply, hε, smul_zero]
  refine ⟨a, ha, op x • w, op x • ε, hd, hγ, hεx, ?_, fun q hq hqp hqc => ?_, hdual,
    fun v hv => ?_⟩
  · rw [← twistedCoboundary_apply, map_smul, twistedCoboundary_apply, hw, smul_smul, smul_smul,
      ← op_mul, ← op_mul, mul_comm x]
  · rw [cupValue_smul_left, map_smul, smul_eq_mul_unop, unop_op] at hqc
    have hx : ∀ q', q' ∣ p → q' ∣ x → IsUnit q' := fun q' h1 h2 => isUnit_of_dvd_one
      (hxy ▸ dvd_add (h2.mul_right r) ((h1.mul_right p).mul_left y))
    rcases hq.dvd_or_dvd hqc with h1 | h1
    · obtain ⟨k, hk⟩ := h1
      obtain ⟨m, hm⟩ := hqp
      have hadj : IsUnit (adjointElement q) := hx _
        ⟨adjointElement m, by
          rw [mul_comm, ← adjointElement_mul, ← hm, adjointElement_rootElement]⟩
        ⟨adjointElement k, by
          rw [mul_comm, ← adjointElement_mul, ← hk, adjointElement_adjointElement]⟩
      obtain ⟨t, ht⟩ := hadj.exists_right_inv
      exact hq.not_isUnit (IsUnit.of_mul_eq_one (adjointElement t) (by
        rw [mul_comm, ← adjointElement_adjointElement q, ← adjointElement_mul, ht,
          adjointElement_one]))
    · rcases hq.dvd_or_dvd h1 with h2 | h2
      · exact hnd q hq hqp h2
      · exact hq.not_isUnit (hx q hqp h2)
  · obtain ⟨s, hs⟩ := hcap v hv
    obtain ⟨b, hb⟩ := exists_coboundary_eq_of_cup_mem (p := 1) (q := 1) hX hz
      (by norm_num [FarTopology.Rho.Duality.cupSign]) ha
      (θ := v - op s • op x • ε) (by
        rw [← twistedCoboundary_apply, map_sub, map_smul, twistedCoboundary_apply,
          twistedCoboundary_apply, hv, hεx, smul_zero, sub_zero]) (by
        have h1 := sub_mem hs (mul_right_mem_boundaryFunctionals hdual s)
        refine (congrArg (· ∈ boundaryFunctionals a 1) (funext fun φ => ?_)).mpr h1
        simp only [Pi.sub_apply, map_sub, map_smul, smul_eq_mul_unop, unop_op, Rank.loopValue]
        ring)
    exact ⟨s, b, by rw [hb, add_sub_cancel]⟩

end FarTopology.Rank.Linking

end
