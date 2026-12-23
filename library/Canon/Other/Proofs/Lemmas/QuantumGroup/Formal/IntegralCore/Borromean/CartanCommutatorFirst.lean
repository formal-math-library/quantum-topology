import Canon.Other.Proofs.Lemmas.Algebra.Adic.Reindex
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Borromean.BorromeanValue
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Borromean.CartanSquare

/-!
# The commutator of a square of the Cartan part in the first legs and a factor

Let `y` act in the last two of three legs and conjugate the middle one with factors decaying in
the last leg, and let the maps of this conjugation extend to linear maps of the square that move
`D^{±2}` to multiples of it by twisted plain tensors of the lattices. Then the commutator of `D²`
in the first two legs with `y` decays in the last leg, and its expansion through the pairs of `y`
lies in the powers of the mixed form, so it and its inverse lie in the completed core.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Section 7.11.

## Main results

* `Canon.FormalQuantumGroup.IsStandardData.commutator_cartanUnit_sq_first_mem`: the commutator.
-/

noncomputable section

open PowerSeries (X)
open scoped commutatorElement

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → ℂˣ} {w : List I}
  {Q : Type*} {ν : Q → ℕ} {g : Q → I →₀ ℤ} {η : Q → RootPower D.a d 1}
  {δ : Q → (I →₀ ℤ) → RootPower D.a d 1 →ₗ[PowerSeries ℂ] RootPower D.a d 1}
  {y : (RootPower D.a d 2)ˣ} {ι : Type*} {e : ι → FormalQuantumGroup D.a d}
  {wt : ι → I →₀ ℤ} {s : ι → PowerSeries ℂ}
  {L : Q → RootPower D.a d 2 →ₗ[PowerSeries ℂ] RootPower D.a d 2}

section Conjugation

variable (hB : IsFirstLegConjugation e wt s ν g η δ y)
  (hL : ∀ q a b, IsRootWeight D d 0 b →
    L q (rootPlace D.a d (singleLeg (0 : Fin 2)) a * rootPlace D.a d (singleLeg 1) b) =
      rootPlace D.a d (singleLeg (0 : Fin 2)) a * rootPlace D.a d (singleLeg 1) (δ q 0 b))

omit [DecidableEq I] in
include hB hL in
/-- The conjugation of a combination of pairs of weight zero in the first two legs. -/
theorem hasAdicSum_conj_weightZeroPairs_firstPair {z : RootPower D.a d 2}
    (hz : z ∈ weightZeroPairs D d) :
    HasAdicSum (X : PowerSeries ℂ)
      (fun q ↦ rootPlace D.a d firstPair (L q z) * rootPlace D.a d (singleLeg (2 : Fin 3)) (η q))
      (rootPlace D.a d lastPair (y : RootPower D.a d 2) * rootPlace D.a d firstPair z *
        rootPlace D.a d lastPair ↑y⁻¹) := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, b, -, hb, rfl⟩ := hz
    have hin := (hB.hasAdicSum 0 b hb).map
      (LinearMap.mulLeft (PowerSeries ℂ) (rootPlace D.a d (singleLeg (0 : Fin 3)) a) ∘ₗ
        (rootPlace D.a d lastPair).toLinearMap)
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply,
      map_mul, rootPlace_rootPlace] at hin
    rw [show ((singleLeg (0 : Fin 2)).trans lastPair) = singleLeg 1 from rfl,
      show ((singleLeg (1 : Fin 2)).trans lastPair) = singleLeg 2 from rfl] at hin
    simp only [hL _ a b hb, map_mul, rootPlace_rootPlace]
    rw [show ((singleLeg (0 : Fin 2)).trans firstPair) = singleLeg 0 from rfl,
      show ((singleLeg (1 : Fin 2)).trans firstPair) = singleLeg 1 from rfl]
    convert hin using 1
    · funext q
      simp only [mul_assoc]
    · simp only [← mul_assoc]
      rw [(commute_rootPlace_singleLeg_pairLeg _ (by decide) (by decide) a _).eq]
  | zero =>
    simp only [map_zero, mul_zero, zero_mul]
    exact fun N ↦ ⟨∅, fun _ _ ↦ ⟨0, by simp⟩⟩
  | add u z _ _ hu hz =>
    simp only [map_add, mul_add, add_mul]
    exact hu.add hz
  | smul r u _ hu =>
    simp only [map_smul, mul_smul_comm, smul_mul_assoc]
    exact hu.smul r

omit [DecidableEq I] in
include hB hL in
/-- The conjugation of a sum of combinations of pairs of weight zero, regrouped along the factors
in the last leg. -/
theorem hasAdicSum_conj_of_weightZero_firstPair {P : Type*} {t : P → RootPower D.a d 2}
    (ht : ∀ p, t p ∈ weightZeroPairs D d) {u : RootPower D.a d 2}
    (hu : HasAdicSum (X : PowerSeries ℂ) t u) :
    HasAdicSum (X : PowerSeries ℂ)
      (fun q ↦ rootPlace D.a d firstPair (L q u) * rootPlace D.a d (singleLeg (2 : Fin 3)) (η q))
      (rootPlace D.a d lastPair (y : RootPower D.a d 2) * rootPlace D.a d firstPair u *
        rootPlace D.a d lastPair ↑y⁻¹) := by
  refine hu.sum_map (LinearMap.mulRight (PowerSeries ℂ)
    (rootPlace D.a d lastPair (↑y⁻¹ : RootPower D.a d 2)) ∘ₗ LinearMap.mulLeft (PowerSeries ℂ)
      (rootPlace D.a d lastPair (y : RootPower D.a d 2)) ∘ₗ
        (rootPlace D.a d firstPair).toLinearMap)
    (fun q ↦ LinearMap.mulRight (PowerSeries ℂ) (rootPlace D.a d (singleLeg (2 : Fin 3)) (η q)) ∘ₗ
      (rootPlace D.a d firstPair).toLinearMap ∘ₗ L q)
    (fun N ↦ (isAdicNull_factor_first hB N).subset fun q hq ⟨c, hc⟩ ↦ hq
      ⟨LinearMap.mulRight (PowerSeries ℂ) c ∘ₗ (rootPlace D.a d firstPair).toLinearMap ∘ₗ L q, ?_⟩)
    fun p ↦ hasAdicSum_conj_weightZeroPairs_firstPair hB hL (ht p)
  ext z
  simp [hc]

end Conjugation

namespace IsStandardData

variable (h : IsStandardData D d w)
include h

/-- An element that decays in the last leg and has an expansion in the mixed form with weights of
finite fibres there lies in the completed core. -/
theorem mem_evenMixedCompletion_of_last_leg {z : RootPower D.a d 3} {R : Type*}
    (hB : IsFirstLegConjugation (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) ν g η δ y)
    {v : Q → RootPower D.a d 2}
    (hv : ∀ q, v q * rootPlace D.a d (singleLeg 1) (rootLeg D.a d 0 (K D.a d (-g q))) ∈
      weightTensorCore (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) ![0, -g q])
    (hT : HasAdicSum (X : PowerSeries ℂ)
      (fun q ↦ rootPlace D.a d firstPair (v q) * rootPlace D.a d (singleLeg (2 : Fin 3)) (η q)) z)
    {S : R → RootPower D.a d 3} {μ : R → I →₀ ℤ} (hμ : ∀ γ, {p | μ p = γ}.Finite)
    (hS : ∀ p, IsLegWeight D d (2 : Fin 3) (μ p) (S p)) (hSU : ∀ p, S p ∈ mixedPower D d w 3)
    (hSz : HasAdicSum (X : PowerSeries ℂ) S z) : z ∈ evenMixedCompletion D d w 3 := by
  have hfibQ : ∀ γ : Fin 1 → I →₀ ℤ, {q | (fun _ : Fin 1 ↦ g q) = γ}.Finite := fun γ ↦
    (hB.finite_weight (γ 0)).subset fun p hp ↦ congrFun hp 0
  have hfibR : ∀ γ : Fin 1 → I →₀ ℤ, {p | (fun _ : Fin 1 ↦ μ p) = γ}.Finite := fun γ ↦
    (hμ (γ 0)).subset fun p hp ↦ congrFun hp 0
  have := mem_laterMixedSteps_of_components h.isFiniteType
    (L := braidedCore (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) 3)
    (U := (mixedPower D d w 3).toAddSubgroup)
    (fun r v hv ↦ parameterHom_smul_mem_integralPart r hv) 0 (j := (2 : Fin 3)) (e := ν)
    (fun q ↦ ?_) hSU (fun q ↦ ?_) hS hfibQ hfibR hB.finite hT hSz
  · simpa [evenMixedCompletion, mixedCompletion] using this
  · obtain ⟨u, hu, hu'⟩ := exists_mem_braidedCore_firstPair
      (linearIndependent_braidedBasis_evenMonomial h _) (pbwScaleRoot_mem D) (hv q)
      (hB.factor_span q) (hB.factor_lattice q)
    refine ⟨u, hu, ?_⟩
    rw [Nat.zero_max, ← hu', mul_assoc, ← map_mul (rootPlace D.a d (singleLeg (1 : Fin 2))),
      ← map_mul (rootLeg D.a d 0), K_mul_K, neg_add_cancel, K_zero_eq_one, map_one, map_one,
      mul_one]
  · have h₁ : IsLegWeight D d (2 : Fin 3) 0 (rootPlace D.a d firstPair (v q)) :=
      IsLegWeight.of_commute fun i ↦ by
        simpa [rootPlace_rootLeg] using commute_rootPlace_singleLeg_pairLeg
          (show (0 : Fin 3) ≠ 1 by decide) (show (2 : Fin 3) ≠ 0 by decide)
          (show (2 : Fin 3) ≠ 1 by decide) (rootLeg D.a d 0 (H D.a d i)) (v q)
    simpa using h₁.mul (IsLegWeight.rootPlace_singleLeg (j := (2 : Fin 3))
      (isRootWeight_factor_first (isRootWeight_evenMonomial h) hB q))

/-- A pair in the last two legs conjugated by `D²` in the first two. -/
theorem cartanUnit_sq_conj_lastPair {γ : I →₀ ℤ} {l : FormalQuantumGroup D.a d}
    (hl : IsRootWeight D d γ (rootLeg D.a d 0 l)) (r : FormalQuantumGroup D.a d) :
    rootPlace D.a d firstPair ((cartanUnit D d ^ 2 : (RootPower D.a d 2)ˣ) : RootPower D.a d 2) *
        rootPlace D.a d lastPair (rootPlace D.a d (singleLeg (0 : Fin 2)) (rootLeg D.a d 0 l) *
          rootPlace D.a d (singleLeg 1) (rootLeg D.a d 0 r)) *
        rootPlace D.a d firstPair
          (↑(cartanUnit D d ^ 2 : (RootPower D.a d 2)ˣ)⁻¹ : RootPower D.a d 2) =
      legTensor D.a d 3 ![rootLeg D.a d 0 (K D.a d (γ + γ)), rootLeg D.a d 0 l,
        rootLeg D.a d 0 r] := by
  have e := congrArg (rootPlace D.a d firstPair) (h.cartanUnit_sq_conj_pair (x := 1)
    (by rw [map_one]; exact IsRootWeight.one (D := D) (d := d)) hl)
  simp only [add_zero, K_zero_eq_one, one_mul, map_one, map_mul, rootPlace_rootPlace] at e
  rw [show ((singleLeg (0 : Fin 2)).trans firstPair) = singleLeg 0 from rfl,
    show ((singleLeg (1 : Fin 2)).trans firstPair) = singleLeg 1 from rfl] at e
  rw [legTensor_three, map_mul, rootPlace_rootPlace, rootPlace_rootPlace,
    show ((singleLeg (0 : Fin 2)).trans lastPair) = singleLeg 1 from rfl,
    show ((singleLeg (1 : Fin 2)).trans lastPair) = singleLeg 2 from rfl]
  simp only [mul_assoc] at e ⊢
  rw [(commute_rootPlace_singleLeg_pairLeg _ (by decide) (by decide) (rootLeg D.a d 0 r) _).eq,
    ← mul_assoc (rootPlace D.a d (singleLeg 1) _), ← mul_assoc (rootPlace D.a d firstPair _), e,
    mul_assoc]

/-- A `K` in the second leg of the square commutes with `D²`. -/
theorem commute_cartanUnit_sq_K (γ : I →₀ ℤ) :
    Commute ((cartanUnit D d ^ 2 : (RootPower D.a d 2)ˣ) : RootPower D.a d 2)
      (rootPlace D.a d (singleLeg (1 : Fin 2)) (rootLeg D.a d 0 (K D.a d γ))) := by
  have e := h.cartanUnit_sq_conj_pair (x := 1) (y := K D.a d γ)
    (by rw [map_one]; exact IsRootWeight.one (D := D) (d := d)) (isRootWeight_rootLeg_K γ)
  simp only [add_zero, K_zero_eq_one, mul_one, one_mul, map_one] at e
  exact Units.mul_inv_eq_iff_eq_mul _ |>.1 e

/-- The commutator of `D²` in the first two legs and a factor in the last two and its inverse lie
in the completed core. -/
theorem commutator_cartanUnit_sq_first_mem (hy : HasFactorExpansions (w := w) y)
    (hB : IsFirstLegConjugation (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) ν g η δ y)
    (hL : ∀ q, ∃ L : RootPower D.a d 2 →ₗ[PowerSeries ℂ] RootPower D.a d 2,
      (∀ a b, IsRootWeight D d 0 b →
        L (rootPlace D.a d (singleLeg (0 : Fin 2)) a * rootPlace D.a d (singleLeg 1) b) =
          rootPlace D.a d (singleLeg (0 : Fin 2)) a * rootPlace D.a d (singleLeg 1) (δ q 0 b)) ∧
      ∀ E : (RootPower D.a d 2)ˣ, E = cartanUnit D d ^ 2 ∨ E = (cartanUnit D d ^ 2)⁻¹ →
        L E * (↑E⁻¹ : RootPower D.a d 2) *
          rootPlace D.a d (singleLeg 1) (rootLeg D.a d 0 (K D.a d (-g q))) ∈
          weightTensorCore (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) ![0, -g q]) :
    ⁅Units.map (rootPlace D.a d firstPair).toMonoidHom (cartanUnit D d ^ 2),
      Units.map (rootPlace D.a d lastPair).toMonoidHom y⁆ ∈ mixedUnits h 3 := by
  choose L hLp hLe using hL
  obtain ⟨gX, l, r, l', r', hm, hf, hex, hex'⟩ := hy
  have hwt := isRootWeight_evenMonomial h
  obtain ⟨t, ht, hs⟩ := exists_hasAdicSum_cartanUnit_sq (D := D) (d := d)
    (e := cartanUnit D d ^ 2) (Or.inl rfl)
  obtain ⟨t', ht', hs'⟩ := exists_hasAdicSum_cartanUnit_sq (D := D) (d := d)
    (e := (cartanUnit D d ^ 2)⁻¹) (Or.inr rfl)
  set E := cartanUnit D d ^ 2 with hE
  have hU : ∀ {u v : FormalQuantumGroup D.a d}, u ∈ mixedLattice D d w ∧ v ∈ mixedLattice D d w →
      ∀ γ : I →₀ ℤ, legTensor D.a d 3 ![rootLeg D.a d 0 (K D.a d γ), rootLeg D.a d 0 u,
        rootLeg D.a d 0 v] ∈ mixedPower D d w 3 := fun {u v} huv γ ↦ by
    convert legTensor_mem_mixedPower (x := ![K D.a d γ, u, v]) ?_ using 1
    · congr 1
      funext i
      fin_cases i <;> rfl
    · intro i
      fin_cases i
      exacts [K_mem_mixedLattice _, huv.1, huv.2]
  have hU' : ∀ {u v : FormalQuantumGroup D.a d}, u ∈ mixedLattice D d w ∧ v ∈ mixedLattice D d w →
      rootPlace D.a d lastPair (rootPlace D.a d (singleLeg (0 : Fin 2)) (rootLeg D.a d 0 u) *
        rootPlace D.a d (singleLeg 1) (rootLeg D.a d 0 v)) ∈ mixedPower D d w 3 :=
    fun huv ↦ rootPlace_mem_mixedPower _ (pair_mem_mixedPower huv.1 huv.2)
  have hf' : ∀ γ, {p : _ × _ | -gX p.1 + -gX p.2 = γ}.Finite := fun γ ↦
    (hf (-γ)).subset fun p hp ↦ by
      rw [← show _ = γ from hp, neg_add_rev, neg_neg, neg_neg, add_comm]
      rfl
  rw [mem_mixedUnits, commutatorElement_inv]
  constructor
  · change rootPlace D.a d firstPair ↑E * rootPlace D.a d lastPair (y : RootPower D.a d 2) *
      rootPlace D.a d firstPair ↑E⁻¹ * rootPlace D.a d lastPair ↑y⁻¹ ∈ _
    have hv : ∀ q, (E : RootPower D.a d 2) * L q ↑E⁻¹ *
        rootPlace D.a d (singleLeg 1) (rootLeg D.a d 0 (K D.a d (-g q))) ∈
          weightTensorCore (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) ![0, -g q] :=
      fun q ↦ by
        have e := h.cartanUnit_sq_conj_mem_weightTensorCore (hLe q E⁻¹ (Or.inr rfl))
        have hc := h.commute_cartanUnit_sq_K (-g q)
        rw [inv_inv, ← hE, mul_assoc (L q _), hc.eq, ← mul_assoc (L q _), ← mul_assoc,
          Units.mul_inv_cancel_right, ← mul_assoc] at e
        exact e
    refine h.mem_evenMixedCompletion_of_last_leg hB hv ?_
      (μ := fun p : _ × _ ↦ -gX p.1 + -gX p.2) (S := fun p : _ × _ ↦
        legTensor D.a d 3 ![rootLeg D.a d 0 (K D.a d (gX p.1 + gX p.1)),
          rootLeg D.a d 0 (l p.1), rootLeg D.a d 0 (r p.1)] *
        rootPlace D.a d lastPair
          (rootPlace D.a d (singleLeg (0 : Fin 2)) (rootLeg D.a d 0 (l' p.2)) *
            rootPlace D.a d (singleLeg 1) (rootLeg D.a d 0 (r' p.2))))
      hf' (fun p ↦ ?_) (fun p ↦ h.mul_mem_mixedPower (hU (hm p.1).1 _) (hU' (hm p.2).2)) ?_
    · have hk := (hasAdicSum_conj_of_weightZero_firstPair hB hLp ht' hs').map
        (LinearMap.mulLeft (PowerSeries ℂ) (rootPlace D.a d firstPair (E : RootPower D.a d 2)))
      simp only [LinearMap.mulLeft_apply, ← mul_assoc, ← map_mul] at hk ⊢
      exact hk
    · exact (isLegWeight_legTensor (isRootWeight_rootLeg_K _)
        ((hex.pair p.1).isRootWeight hwt).2 1).mul (isLegWeight_lastPair hwt (hex'.pair p.2) 1)
    · have k₁ := hex.hasAdicSum.map (LinearMap.mulRight (PowerSeries ℂ)
        (rootPlace D.a d firstPair (↑E⁻¹ : RootPower D.a d 2)) ∘ₗ
        LinearMap.mulLeft (PowerSeries ℂ) (rootPlace D.a d firstPair (E : RootPower D.a d 2)) ∘ₗ
          (rootPlace D.a d lastPair).toLinearMap)
      have k₂ := hex'.hasAdicSum.map (rootPlace D.a d lastPair).toLinearMap
      have k := k₁.mul_prod k₂ k₁.isAdicNull k₂.isAdicNull
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply] at k
      convert k using 1
      funext p
      rw [hE, h.cartanUnit_sq_conj_lastPair ((hex.pair p.1).isRootWeight hwt).1 (r p.1)]
  · change rootPlace D.a d lastPair (y : RootPower D.a d 2) * rootPlace D.a d firstPair ↑E *
      rootPlace D.a d lastPair ↑y⁻¹ * rootPlace D.a d firstPair ↑E⁻¹ ∈ _
    refine h.mem_evenMixedCompletion_of_last_leg hB (fun q ↦ hLe q E (Or.inl rfl)) ?_
      (μ := fun p : _ × _ ↦ -gX p.1 + -gX p.2) (S := fun p : _ × _ ↦
        rootPlace D.a d lastPair
          (rootPlace D.a d (singleLeg (0 : Fin 2)) (rootLeg D.a d 0 (l p.1)) *
            rootPlace D.a d (singleLeg 1) (rootLeg D.a d 0 (r p.1))) *
        legTensor D.a d 3 ![rootLeg D.a d 0 (K D.a d (gX p.2 + gX p.2)),
          rootLeg D.a d 0 (l' p.2), rootLeg D.a d 0 (r' p.2)])
      hf' (fun p ↦ ?_) (fun p ↦ h.mul_mem_mixedPower (hU' (hm p.1).1) (hU (hm p.2).2 _)) ?_
    · have hk := (hasAdicSum_conj_of_weightZero_firstPair hB hLp ht hs).map
        (LinearMap.mulRight (PowerSeries ℂ)
          (rootPlace D.a d firstPair (↑E⁻¹ : RootPower D.a d 2)))
      simp only [LinearMap.mulRight_apply, mul_assoc,
        (commute_rootPlace_singleLeg_pairLeg (show (0 : Fin 3) ≠ 1 by decide)
          (show (2 : Fin 3) ≠ 0 by decide) (show (2 : Fin 3) ≠ 1 by decide) _ _).eq] at hk ⊢
      simp only [← mul_assoc, ← map_mul] at hk ⊢
      exact hk
    · exact (isLegWeight_lastPair hwt (hex.pair p.1) 1).mul
        (isLegWeight_legTensor (isRootWeight_rootLeg_K _) ((hex'.pair p.2).isRootWeight hwt).2 1)
    · have k₁ := hex.hasAdicSum.map (rootPlace D.a d lastPair).toLinearMap
      have k₂ := hex'.hasAdicSum.map (LinearMap.mulRight (PowerSeries ℂ)
        (rootPlace D.a d firstPair (↑E⁻¹ : RootPower D.a d 2)) ∘ₗ
        LinearMap.mulLeft (PowerSeries ℂ) (rootPlace D.a d firstPair (E : RootPower D.a d 2)) ∘ₗ
          (rootPlace D.a d lastPair).toLinearMap)
      have k := k₁.mul_prod k₂ k₁.isAdicNull k₂.isAdicNull
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply] at k
      convert k using 1
      · funext p
        rw [hE, h.cartanUnit_sq_conj_lastPair ((hex'.pair p.2).isRootWeight hwt).1 (r' p.2)]
      · simp only [mul_assoc]

end IsStandardData

end Canon.FormalQuantumGroup

end
