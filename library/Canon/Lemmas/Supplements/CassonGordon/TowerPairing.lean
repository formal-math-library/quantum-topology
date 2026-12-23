/-
The pairing matrix of dual classes in a tower of cyclic coverings.
-/
import Canon.Lemmas.TopologicalTheories.CG.Piece.Residue
import Canon.Lemmas.TopologicalTheories.CG.Piece.TowerValues
import Canon.Lemmas.Supplements.CassonGordon.TowerClasses

/-!
# The pairing matrix in a tower

Let an `H₁`-bordism have dual classes, `k` of each kind.  Over the covering of degree `q` of the
infinite cyclic covering each class has `q` lifts.  In a covering of degree `p ^ a` with cyclic
group the classes of the higher level lift again, the others up to a polynomial in the shift and
multiples of `p`.  So the matrix of pairings over `ℤ[ℤ/p ^ a × ℤ]` is, modulo `p` and summed over
`ℤ/p ^ a`, a diagonal of units times that polynomial.

## Main results

* `Supplements.exists_towerPairing`: the cocycles, the cycles and the matrix.
-/

open AlgebraicTopology CyclicCovering Polynomial Set SingularHomology TopManifold Topology
open FarTopology.CG MixedLemmas.HalfSolvable
open scoped Polynomial
open Finsupp (linearCombination)

noncomputable section

namespace Supplements

variable {M W : Type} [TopologicalSpace M] [TopologicalSpace W] {W₁ : Type} [TopologicalSpace W₁]
  [T2Space W₁] {E : Type} [TopologicalSpace E] [AddAction ℤ E] {r : E → W₁}
  (hr : IsAddQuotientCoveringMap r ℤ) {p : ℕ} [Fact p.Prime]
  {X Y' : Type} [TopologicalSpace X] [TopologicalSpace Y'] [T2Space Y'] [AddAction ℤ X]
  {r' : X → Y'} (hr' : IsAddQuotientCoveringMap r' ℤ) {π : C(X, E)} (G : X ≃ₜ X) {a q : ℕ}
  (hπ : IsCoveringMap π) (hsurj : Function.Surjective π)
  (hπG : ∀ x, π (G x) = π x) (hfib : ∀ x y, π x = π y → ∃ i : ℕ, y = (G ^ i) x)
  (hG : G ^ p ^ a = 1) (hfree : ∀ x i, 0 < i → i < p ^ a → (G ^ i) x ≠ x)
  (hπq : ∀ x, π ((1 : ℤ) +ᵥ x) = (q : ℤ) +ᵥ π x)
  (hGq : ∀ x, G ((1 : ℤ) +ᵥ x) = (1 : ℤ) +ᵥ G x)

include hπq hπ hsurj hπG hfib hfree in
/-- **The pairing matrix.**  Every cycle of `E` lifting up to `F₀` and multiples of `p`, the pairing
matrix is seen modulo `p`. -/
theorem exists_towerPairing [ConnectedSpace M] [CompactSpace M] {i : C(M, W)} (hi : IsH1Bordism i)
    {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (h : HasDualClasses m n W)
    {O : singularChain W₁ 4 → W₁ → Prop} (hO : IsOrientation O)
    {f : C(↥(manifoldInterior 4 W), W₁)} (hf : IsOpenEmbedding f)
    {F₀ : ℤ[X]} (hF₀ : F₀.map (Int.castRingHom (ZMod p)) ≠ 0)
    (hlift : ∀ d, chainD E 1 d = 0 → ∃ z y, chainD X 1 z = 0 ∧
      chainPush π 2 z = aeval (chainShift (deck hr q) 2) F₀ d + p • y) :
    letI := hr'.toContinuousConstVAdd
    letI := towerAction hG hGq
    letI := continuousConstSMul_towerAction hG hGq
    ∃ (k : ℕ) (K : Fin (k * q) → Set X) (ψ : Fin (k * q) → singularCochain X ℤ 2)
      (a' z : Fin (k * q) → singularChain X 2)
      (F : Matrix (Fin (k * q)) (Fin (k * q)) (MonoidAlgebra ℤ (Values (p ^ a)))),
      Module.finrank ℤ (integralH2 W) = 2 * k ∧ (∀ j, IsDualPair (K j) (ψ j) (a' j)) ∧
      (∀ j l (h : Values (p ^ a)), linearCombination ℤ (ψ j) (translate h 2 (a' l)) = 0) ∧
      (∀ j, singularChainBoundary X 2 (z j) = 0) ∧
      (∀ j l h, (F j l).coeff h = linearCombination ℤ (ψ j) (translate h⁻¹ 2 (z l))) ∧
      residueHom (p ^ a) p F.det ≠ 0 := by
  classical
  have hcX := hr'.toContinuousConstVAdd
  have : T2Space X := hr'.isCoveringMap.t2Space
  let := towerAction hG hGq
  have hcΓ := continuousConstSMul_towerAction hG hGq
  have hrD : IsQuotientCoveringMap (proj hr) (Multiplicative ℤ) :=
    IsAddQuotientCoveringMap.toMultiplicative _ ℤ hr
  have hπC := isQuotientCoveringMap_of_generator (N := p ^ a) hG hπ hsurj hπG hfib hfree
  let := generatorAction G hG
  have := hrD.toContinuousConstSMul
  have := hπC.toContinuousConstSMul
  obtain ⟨k, K, ψ, a', d, Ψ, hk, hψ, hψa, hd, hΨ, hΨd⟩ :=
    exists_towerClasses hi hm hn h hO hf hrD hπC
  choose u hu using hΨd
  let e : Fin (k * q) ≃ Fin k × Fin q := finProdFinEquiv.symm
  let σ : Fin (k * q) → Fin k × Multiplicative ℤ := fun j =>
    ((e j).1, .ofAdd (((e j).2 : ℕ) : ℤ))
  have hπvadd : ∀ (c : ℤ) x, π (c +ᵥ x) = (q : ℤ) * c +ᵥ π x := apply_vadd_of_equivariant hπq
  -- the cycles
  have hz : ∀ j, ∃ (z : singularChain X 2) (y : singularChain E 2),
      singularChainBoundary X 2 z = 0 ∧ singularChainPush 2 π z =
        (∑ n ∈ Finset.range (F₀.natDegree + 1), F₀.coeff n • singularChainPush 2
          (deck hr ((q : ℤ) * n)) (translate (σ j).2 2 (d (σ j).1))) + p • y := fun j => by
    obtain ⟨d', hd'⟩ : ∃ d', finiteChain E 2 d' = translate (σ j).2 2 (d (σ j).1) :=
      (singularChainLinearEquivFinsupp ℤ E 2).surjective _
    have hd'0 : chainD E 1 d' = 0 := (singularChainLinearEquivFinsupp ℤ E 1).map_eq_zero_iff.1 (by
      show finiteChain E 1 _ = 0
      rw [← singularChainBoundary_finiteChain, hd', singularChainBoundary_translate _ (hd _)])
    obtain ⟨z, y, hz, hzy⟩ := hlift d' hd'0
    refine ⟨finiteChain X 2 z, finiteChain E 2 y, ?_, ?_⟩
    · rw [singularChainBoundary_finiteChain, hz, map_zero]
    · rw [singularChainPush_finiteChain, hzy, map_add, map_nsmul, finiteChain_aeval_shift, hd']
  choose z y hzc hzπ using hz
  -- the matrix
  have hfin : ∀ j l, (Function.support fun h : Values (p ^ a) =>
      linearCombination ℤ (ψ (σ j)) (translate h⁻¹ 2 (z l))).Finite := fun j l => by
    have hr'C := isQuotientCoveringMap_rangeFactorization (p := proj hr')
      (IsAddQuotientCoveringMap.toMultiplicative _ ℤ hr')
    have ho : IsOpen (range (proj hr')) :=
      hr'.isCoveringMap.isLocalHomeomorph.isOpenMap.isOpen_range
    have hj := hψ (σ j)
    obtain ⟨Φ, hΦ⟩ := exists_isTransfer hr'C ho hj.isCompact hj.isVanishingOn
      hj.singularCoboundary_eq_zero
    refine (finite_iUnion fun c : Multiplicative (ZMod (p ^ a)) => (hΦ.linearCombination_push hr'C
      ho hj.isCompact hj.isVanishingOn hj.singularCoboundary_eq_zero
      (singularChainBoundary_translate c (hzc l))).1.image fun g : Multiplicative ℤ =>
        (.ofAdd (-c.toAdd, -g.toAdd) : Values (p ^ a))).subset fun h hh => ?_
    obtain ⟨⟨c, b⟩, rfl⟩ := Multiplicative.ofAdd.surjective h
    refine mem_iUnion.2 ⟨.ofAdd (-c), .ofAdd (-b), ?_, by simp⟩
    rw [Function.mem_support] at hh ⊢
    rw [← singularChainPush_comp]
    convert hh using 4
    exact ContinuousMap.ext fun x => (pow_apply_vadd hGq _ _ x).symm
  let F : Matrix (Fin (k * q)) (Fin (k * q)) (MonoidAlgebra ℤ (Values (p ^ a))) :=
    .of fun j l => .ofCoeff (.ofSupportFinite _ (hfin j l))
  have hF : ∀ j l h, (F j l).coeff h = linearCombination ℤ (ψ (σ j)) (translate h⁻¹ 2 (z l)) :=
    fun _ _ _ => rfl
  have harith : ∀ (c : ℤ) (l l' : Fin q), (q : ℤ) * c + (l : ℕ) = (l' : ℕ) → c = 0 ∧ l = l' := by
    intro c l l' h
    have hl := l.2
    have hl' := l'.2
    rcases lt_trichotomy c 0 with hc | hc | hc
    · nlinarith
    · subst hc
      exact ⟨rfl, Fin.ext (by simpa using h)⟩
    · nlinarith
  have hsum : ∀ j l (b : ℤ), fibreSum (p ^ a) (F j l) b =
      (∑ n ∈ Finset.range (F₀.natDegree + 1),
        F₀.coeff n * if j = l ∧ n = b then (u (σ j) : ℤ) else 0) +
      p * linearCombination ℤ (Ψ (σ j)) (singularChainPush 2 (deck hr (-((q : ℤ) * b))) (y l)) :=
    fun j l b => by
    let w := singularChainPush 2 (deck hr' (-b)) (z l)
    have hw : singularChainBoundary X 2 w = 0 := by
      rw [singularChainBoundary_singularChainPush, hzc, map_zero]
    have h1 : fibreSum (p ^ a) (F j l) b =
        linearCombination ℤ (Ψ (σ j)) (singularChainPush 2 π w) := by
      rw [hΨ _ _ hw, finsum_eq_sum_of_fintype]
      refine Fintype.sum_equiv ((Equiv.neg _).trans Multiplicative.ofAdd) _ _ fun c => ?_
      rw [hF]
      refine congrArg (linearCombination ℤ (ψ (σ j))) (Eq.trans ?_ (singularChainPush_comp _ _ _ _))
      rfl
    have h2 : singularChainPush 2 π w =
        singularChainPush 2 (deck hr (-((q : ℤ) * b))) (singularChainPush 2 π (z l)) := by
      rw [← singularChainPush_comp, ← singularChainPush_comp]
      refine congrArg (fun g => singularChainPush 2 g (z l)) (ContinuousMap.ext fun x => ?_)
      show π (-b +ᵥ x) = -((q : ℤ) * b) +ᵥ π x
      rw [hπvadd, mul_neg]
    rw [h1, h2, hzπ, map_add, map_add, map_nsmul, map_nsmul, map_sum, map_sum, nsmul_eq_mul]
    refine congrArg (· + _) (Finset.sum_congr rfl fun n _ => ?_)
    rw [map_zsmul, map_zsmul, smul_eq_mul]
    refine congrArg _ ?_
    have h3 : singularChainPush 2 (deck hr (-((q : ℤ) * b))) (singularChainPush 2 (deck hr (q * n))
        (translate (σ l).2 2 (d (σ l).1))) =
        translate (.ofAdd (q * (n - b) + ((e l).2 : ℕ)) : Multiplicative ℤ) 2 (d (σ l).1) := by
      rw [← singularChainPush_comp, ← singularChainPush_comp]
      refine congrArg (fun g => singularChainPush 2 g (d (σ l).1)) (ContinuousMap.ext fun x => ?_)
      show -((q : ℤ) * b) +ᵥ ((q : ℤ) * n +ᵥ ((((e l).2 : ℕ) : ℤ) +ᵥ x)) =
        ((q : ℤ) * (n - b) + ((e l).2 : ℕ)) +ᵥ x
      rw [← add_vadd, ← add_vadd]
      ring_nf
    rw [h3, hu]
    refine if_congr ⟨fun h => ?_, ?_⟩ rfl rfl
    · obtain ⟨h4, h5⟩ := Prod.ext_iff.1 h
      obtain ⟨h6, h7⟩ := harith _ _ _ (congrArg Multiplicative.toAdd h5)
      exact ⟨(e.injective (Prod.ext h4 h7)).symm, sub_eq_zero.1 h6⟩
    · rintro ⟨rfl, rfl⟩
      rw [sub_self, mul_zero, zero_add]
  refine ⟨k, fun j => K (σ j), fun j => ψ (σ j), fun j => a' (σ j), z, F, hk, fun j => hψ _,
    fun j l h => hψa _ ?_ _ _, hzc, hF, ?_⟩
  · refine ContinuousMap.ext fun x => ?_
    show r (π ((G ^ h.toAdd.1.val) (h.toAdd.2 +ᵥ x))) = r (π x)
    rw [show π ((G ^ h.toAdd.1.val) (h.toAdd.2 +ᵥ x)) = π (h.toAdd.2 +ᵥ x) from
      hπC.map_smul (.ofAdd h.toAdd.1), hπvadd, hr.map_vadd]
  · refine residueHom_det_ne_zero (p ^ a) p F (u := fun j => u (σ j)) hF₀ (fun j hj => ?_)
      (fun j b => ?_) (fun j l b hjl => ?_)
    · exact (Nat.prime_iff_prime_int.1 Fact.out).not_isUnit (isUnit_of_dvd_unit hj (u (σ j)).isUnit)
    · have hb : (∑ n ∈ Finset.range (F₀.natDegree + 1),
          F₀.coeff n * if j = j ∧ n = b then (u (σ j) : ℤ) else 0) =
            u (σ j) * if 0 ≤ b then F₀.coeff b.toNat else 0 := by
        cases b with
        | ofNat m =>
          simp only [true_and, Int.ofNat_eq_natCast, Nat.cast_inj, mul_ite, mul_zero,
            Finset.sum_ite_eq', Int.natCast_nonneg, if_true, Int.toNat_natCast, Finset.mem_range]
          split_ifs with hm
          · exact mul_comm _ _
          · rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
        | negSucc m =>
          rw [if_neg (by omega), mul_zero]
          exact Finset.sum_eq_zero fun n _ => by rw [if_neg (by omega), mul_zero]
      rw [hsum, hb, add_sub_cancel_left]
      exact dvd_mul_right _ _
    · simp only [hsum, hjl, false_and, if_false, mul_zero, Finset.sum_const_zero, zero_add]
      exact dvd_mul_right _ _

end Supplements
