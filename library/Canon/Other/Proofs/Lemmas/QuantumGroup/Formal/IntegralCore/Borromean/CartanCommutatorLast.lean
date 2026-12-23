import Canon.Other.Proofs.Lemmas.Algebra.Adic.Reindex
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Borromean.BorromeanValue
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Borromean.CartanSquare

/-!
# The commutator of a factor and a square of the Cartan part in the last legs

Let `x` act in the first two of three legs and conjugate the middle one with factors decaying in
the first leg, and let the maps of this conjugation extend to linear maps of the square that move
`D^{±2}` to multiples of it by plain tensors of the lattices. Then the commutator of `x` with `D²`
in the last two legs decays in the first leg, and its expansion through the pairs of `x` lies in the
powers of the mixed form, so it and its inverse lie in the completed core.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Section 7.11.

## Main results

* `Canon.FormalQuantumGroup.IsStandardData.commutator_cartanUnit_sq_last_mem`: the commutator.
-/

noncomputable section

open PowerSeries (X)
open scoped commutatorElement

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → ℂˣ} {w : List I}
  {Q : Type*} {ν : Q → ℕ} {g : Q → I →₀ ℤ} {φ : Q → RootPower D.a d 1}
  {δ : Q → (I →₀ ℤ) → RootPower D.a d 1 →ₗ[PowerSeries ℂ] RootPower D.a d 1}
  {x : (RootPower D.a d 2)ˣ} {ι : Type*} {e : ι → FormalQuantumGroup D.a d}
  {wt : ι → I →₀ ℤ} {s : ι → PowerSeries ℂ}
  {L : Q → RootPower D.a d 2 →ₗ[PowerSeries ℂ] RootPower D.a d 2}

section Conjugation

variable (hA : IsSecondLegConjugation e wt s ν g φ δ x)
  (hL : ∀ q a b, IsRootWeight D d 0 a →
    L q (rootPlace D.a d (singleLeg (0 : Fin 2)) a * rootPlace D.a d (singleLeg 1) b) =
      rootPlace D.a d (singleLeg (0 : Fin 2)) (δ q 0 a) * rootPlace D.a d (singleLeg 1) b)

omit [DecidableEq I] in
include hA hL in
/-- The conjugation of a combination of pairs of weight zero in the last two legs. -/
theorem hasAdicSum_conj_weightZeroPairs {z : RootPower D.a d 2} (hz : z ∈ weightZeroPairs D d) :
    HasAdicSum (X : PowerSeries ℂ)
      (fun q ↦ rootPlace D.a d (singleLeg (0 : Fin 3)) (φ q) * rootPlace D.a d lastPair (L q z))
      (rootPlace D.a d firstPair (x : RootPower D.a d 2) * rootPlace D.a d lastPair z *
        rootPlace D.a d firstPair ↑x⁻¹) := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, b, ha, -, rfl⟩ := hz
    have hin := (hA.hasAdicSum 0 a ha).map
      (LinearMap.mulRight (PowerSeries ℂ) (rootPlace D.a d (singleLeg (2 : Fin 3)) b) ∘ₗ
        (rootPlace D.a d firstPair).toLinearMap)
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulRight_apply,
      map_mul, rootPlace_rootPlace] at hin
    rw [show ((singleLeg (0 : Fin 2)).trans firstPair) = singleLeg 0 from rfl,
      show ((singleLeg (1 : Fin 2)).trans firstPair) = singleLeg 1 from rfl] at hin
    simp only [hL _ a b ha, map_mul, rootPlace_rootPlace]
    rw [show ((singleLeg (0 : Fin 2)).trans lastPair) = singleLeg 1 from rfl,
      show ((singleLeg (1 : Fin 2)).trans lastPair) = singleLeg 2 from rfl]
    convert hin using 1
    · funext q
      simp only [mul_assoc]
    · simp only [mul_assoc]
      rw [(commute_rootPlace_singleLeg_pairLeg _ (by decide) (by decide) b _).eq]
  | zero =>
    simp only [map_zero, mul_zero, zero_mul]
    exact fun N ↦ ⟨∅, fun _ _ ↦ ⟨0, by simp⟩⟩
  | add y z _ _ hy hz =>
    simp only [map_add, mul_add, add_mul]
    exact hy.add hz
  | smul r y _ hy =>
    simp only [map_smul, mul_smul_comm, smul_mul_assoc]
    exact hy.smul r

omit [DecidableEq I] in
include hA hL in
/-- The conjugation of a sum of combinations of pairs of weight zero, regrouped along the factors
in the first leg. -/
theorem hasAdicSum_conj_of_weightZero {P : Type*} {t : P → RootPower D.a d 2}
    (ht : ∀ p, t p ∈ weightZeroPairs D d) {u : RootPower D.a d 2}
    (hu : HasAdicSum (X : PowerSeries ℂ) t u) :
    HasAdicSum (X : PowerSeries ℂ)
      (fun q ↦ rootPlace D.a d (singleLeg (0 : Fin 3)) (φ q) * rootPlace D.a d lastPair (L q u))
      (rootPlace D.a d firstPair (x : RootPower D.a d 2) * rootPlace D.a d lastPair u *
        rootPlace D.a d firstPair ↑x⁻¹) := by
  refine hu.sum_map (LinearMap.mulRight (PowerSeries ℂ)
    (rootPlace D.a d firstPair (↑x⁻¹ : RootPower D.a d 2)) ∘ₗ LinearMap.mulLeft (PowerSeries ℂ)
      (rootPlace D.a d firstPair (x : RootPower D.a d 2)) ∘ₗ
        (rootPlace D.a d lastPair).toLinearMap)
    (fun q ↦ LinearMap.mulLeft (PowerSeries ℂ) (rootPlace D.a d (singleLeg (0 : Fin 3)) (φ q)) ∘ₗ
      (rootPlace D.a d lastPair).toLinearMap ∘ₗ L q)
    (fun N ↦ (isAdicNull_factor_second hA N).subset fun q hq ⟨y, hy⟩ ↦ hq
      ⟨LinearMap.mulLeft (PowerSeries ℂ) y ∘ₗ (rootPlace D.a d lastPair).toLinearMap ∘ₗ L q, ?_⟩)
    fun p ↦ hasAdicSum_conj_weightZeroPairs hA hL (ht p)
  ext z
  simp [hy]

end Conjugation

namespace IsStandardData

variable (h : IsStandardData D d w)
include h

/-- An element that decays in the first leg and has an expansion in the mixed form with weights of
finite fibres there lies in the completed core. -/
theorem mem_evenMixedCompletion_of_first_leg {z : RootPower D.a d 3} {R : Type*}
    (hA : IsSecondLegConjugation (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) ν g φ δ x)
    {v : Q → RootPower D.a d 2}
    (hv : ∀ q, v q ∈ weightTensorCore (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D)
      ![-g q, 0])
    (hT : HasAdicSum (X : PowerSeries ℂ)
      (fun q ↦ rootPlace D.a d (singleLeg (0 : Fin 3)) (φ q) * rootPlace D.a d lastPair (v q)) z)
    {S : R → RootPower D.a d 3} {μ : R → I →₀ ℤ} (hμ : ∀ γ, {p | μ p = γ}.Finite)
    (hS : ∀ p, IsLegWeight D d (0 : Fin 3) (μ p) (S p)) (hSU : ∀ p, S p ∈ mixedPower D d w 3)
    (hSz : HasAdicSum (X : PowerSeries ℂ) S z) : z ∈ evenMixedCompletion D d w 3 := by
  have hfibQ : ∀ γ : Fin 1 → I →₀ ℤ, {q | (fun _ : Fin 1 ↦ g q) = γ}.Finite := fun γ ↦
    (hA.finite_weight (γ 0)).subset fun p hp ↦ congrFun hp 0
  have hfibR : ∀ γ : Fin 1 → I →₀ ℤ, {p | (fun _ : Fin 1 ↦ μ p) = γ}.Finite := fun γ ↦
    (hμ (γ 0)).subset fun p hp ↦ congrFun hp 0
  have := mem_laterMixedSteps_of_components h.isFiniteType
    (L := braidedCore (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) 3)
    (U := (mixedPower D d w 3).toAddSubgroup)
    (fun r v hv ↦ parameterHom_smul_mem_integralPart r hv) 0 (j := (0 : Fin 3)) (e := ν)
    (fun q ↦ ?_) hSU (fun q ↦ ?_) hS hfibQ hfibR hA.finite hT hSz
  · simpa [evenMixedCompletion, mixedCompletion] using this
  · obtain ⟨u, hu, hu'⟩ := exists_mem_braidedCore_lastPair
      (linearIndependent_braidedBasis_evenMonomial h _) (pbwScaleRoot_mem D) (hv q)
      (hA.factor_span q) (hA.factor_lattice q)
    exact ⟨u, hu, by rw [Nat.zero_max, hu']⟩
  · have h₁ : IsLegWeight D d (0 : Fin 3) 0 (rootPlace D.a d lastPair (v q)) :=
      IsLegWeight.of_commute fun i ↦ by
        simpa [rootPlace_rootLeg] using commute_rootPlace_singleLeg_pairLeg
          (show (1 : Fin 3) ≠ 2 by decide) (show (0 : Fin 3) ≠ 1 by decide)
          (show (0 : Fin 3) ≠ 2 by decide) (rootLeg D.a d 0 (H D.a d i)) (v q)
    simpa using (IsLegWeight.rootPlace_singleLeg (j := (0 : Fin 3))
      (isRootWeight_factor_second (isRootWeight_evenMonomial h) hA q)).mul h₁

/-- A pair conjugated by `D²` in the last two legs. -/
theorem cartanUnit_sq_conj_firstPair {γ : I →₀ ℤ} (l : FormalQuantumGroup D.a d)
    {r : FormalQuantumGroup D.a d} (hr : IsRootWeight D d γ (rootLeg D.a d 0 r)) :
    rootPlace D.a d lastPair ((cartanUnit D d ^ 2 : (RootPower D.a d 2)ˣ) : RootPower D.a d 2) *
        rootPlace D.a d firstPair (rootPlace D.a d (singleLeg (0 : Fin 2)) (rootLeg D.a d 0 l) *
          rootPlace D.a d (singleLeg 1) (rootLeg D.a d 0 r)) *
        rootPlace D.a d lastPair
          (↑(cartanUnit D d ^ 2 : (RootPower D.a d 2)ˣ)⁻¹ : RootPower D.a d 2) =
      legTensor D.a d 3 ![rootLeg D.a d 0 l, rootLeg D.a d 0 r,
        rootLeg D.a d 0 (K D.a d (γ + γ))] := by
  have e := congrArg (rootPlace D.a d lastPair) (h.cartanUnit_sq_conj_pair (y := 1) hr
    (by rw [map_one]; exact IsRootWeight.one (D := D) (d := d)))
  simp only [add_zero, K_zero_eq_one, mul_one, map_one, map_mul, rootPlace_rootPlace] at e
  rw [show ((singleLeg (0 : Fin 2)).trans lastPair) = singleLeg 1 from rfl,
    show ((singleLeg (1 : Fin 2)).trans lastPair) = singleLeg 2 from rfl] at e
  rw [legTensor_three, map_mul, rootPlace_rootPlace, rootPlace_rootPlace,
    show ((singleLeg (0 : Fin 2)).trans firstPair) = singleLeg 0 from rfl,
    show ((singleLeg (1 : Fin 2)).trans firstPair) = singleLeg 1 from rfl]
  simp only [mul_assoc] at e ⊢
  rw [← mul_assoc (rootPlace D.a d lastPair _), ← (commute_rootPlace_singleLeg_pairLeg _
    (by decide) (by decide) (rootLeg D.a d 0 l) _).eq, mul_assoc, e]

/-- The commutator of a factor in the first two legs and `D²` in the last two and its inverse lie
in the completed core. -/
theorem commutator_cartanUnit_sq_last_mem (hx : HasFactorExpansions (w := w) x)
    (hA : IsSecondLegConjugation (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) ν g φ δ x)
    (hL : ∀ q, ∃ L : RootPower D.a d 2 →ₗ[PowerSeries ℂ] RootPower D.a d 2,
      (∀ a b, IsRootWeight D d 0 a →
        L (rootPlace D.a d (singleLeg (0 : Fin 2)) a * rootPlace D.a d (singleLeg 1) b) =
          rootPlace D.a d (singleLeg (0 : Fin 2)) (δ q 0 a) * rootPlace D.a d (singleLeg 1) b) ∧
      ∀ E : (RootPower D.a d 2)ˣ, E = cartanUnit D d ^ 2 ∨ E = (cartanUnit D d ^ 2)⁻¹ →
        L E * (↑E⁻¹ : RootPower D.a d 2) ∈
          weightTensorCore (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) ![-g q, 0]) :
    ⁅Units.map (rootPlace D.a d firstPair).toMonoidHom x,
      Units.map (rootPlace D.a d lastPair).toMonoidHom (cartanUnit D d ^ 2)⁆ ∈
        mixedUnits h 3 := by
  choose L hLp hLe using hL
  obtain ⟨gX, l, r, l', r', hm, hf, hex, hex'⟩ := hx
  have hwt := isRootWeight_evenMonomial h
  obtain ⟨t, ht, hs⟩ := exists_hasAdicSum_cartanUnit_sq (D := D) (d := d)
    (e := cartanUnit D d ^ 2) (Or.inl rfl)
  obtain ⟨t', ht', hs'⟩ := exists_hasAdicSum_cartanUnit_sq (D := D) (d := d)
    (e := (cartanUnit D d ^ 2)⁻¹) (Or.inr rfl)
  set E := cartanUnit D d ^ 2 with hE
  have hU : ∀ {u v : FormalQuantumGroup D.a d}, u ∈ mixedLattice D d w ∧ v ∈ mixedLattice D d w →
      ∀ γ : I →₀ ℤ, legTensor D.a d 3 ![rootLeg D.a d 0 u, rootLeg D.a d 0 v,
        rootLeg D.a d 0 (K D.a d γ)] ∈ mixedPower D d w 3 := fun {u v} huv γ ↦ by
    convert legTensor_mem_mixedPower (x := ![u, v, K D.a d γ]) ?_ using 1
    · congr 1
      funext i
      fin_cases i <;> rfl
    · intro i
      fin_cases i
      exacts [huv.1, huv.2, K_mem_mixedLattice _]
  have hU' : ∀ {u v : FormalQuantumGroup D.a d}, u ∈ mixedLattice D d w ∧ v ∈ mixedLattice D d w →
      rootPlace D.a d firstPair (rootPlace D.a d (singleLeg (0 : Fin 2)) (rootLeg D.a d 0 u) *
        rootPlace D.a d (singleLeg 1) (rootLeg D.a d 0 v)) ∈ mixedPower D d w 3 :=
    fun huv ↦ rootPlace_mem_mixedPower _ (pair_mem_mixedPower huv.1 huv.2)
  rw [mem_mixedUnits, commutatorElement_inv]
  constructor
  · change rootPlace D.a d firstPair (x : RootPower D.a d 2) * rootPlace D.a d lastPair ↑E *
      rootPlace D.a d firstPair ↑x⁻¹ * rootPlace D.a d lastPair ↑E⁻¹ ∈ _
    refine h.mem_evenMixedCompletion_of_first_leg hA (fun q ↦ hLe q E (Or.inl rfl)) ?_
      (μ := fun p : _ × _ ↦ gX p.1 + gX p.2) (S := fun p : _ × _ ↦ rootPlace D.a d firstPair
        (rootPlace D.a d (singleLeg (0 : Fin 2)) (rootLeg D.a d 0 (l p.1)) *
          rootPlace D.a d (singleLeg 1) (rootLeg D.a d 0 (r p.1))) *
        legTensor D.a d 3 ![rootLeg D.a d 0 (l' p.2), rootLeg D.a d 0 (r' p.2),
          rootLeg D.a d 0 (K D.a d (-gX p.2 + -gX p.2))])
      hf (fun p ↦ ?_) (fun p ↦ h.mul_mem_mixedPower (hU' (hm p.1).1) (hU (hm p.2).2 _)) ?_
    · have hk := (hasAdicSum_conj_of_weightZero hA hLp ht hs).map
        (LinearMap.mulRight (PowerSeries ℂ)
          (rootPlace D.a d lastPair (↑E⁻¹ : RootPower D.a d 2)))
      simp only [LinearMap.mulRight_apply, mul_assoc, ← map_mul] at hk ⊢
      exact hk
    · exact (isLegWeight_firstPair hwt (hex.pair p.1) 0).mul
        (isLegWeight_legTensor ((hex'.pair p.2).isRootWeight hwt).1 (isRootWeight_rootLeg_K _) 0)
    · have k₁ := hex.hasAdicSum.map (rootPlace D.a d firstPair).toLinearMap
      have k₂ := hex'.hasAdicSum.map (LinearMap.mulRight (PowerSeries ℂ)
        (rootPlace D.a d lastPair (↑E⁻¹ : RootPower D.a d 2)) ∘ₗ
        LinearMap.mulLeft (PowerSeries ℂ) (rootPlace D.a d lastPair (E : RootPower D.a d 2)) ∘ₗ
          (rootPlace D.a d firstPair).toLinearMap)
      have k := k₁.mul_prod k₂ k₁.isAdicNull k₂.isAdicNull
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply] at k
      convert k using 1
      · funext p
        rw [hE, h.cartanUnit_sq_conj_firstPair (l' p.2) ((hex'.pair p.2).isRootWeight hwt).2]
      · simp only [mul_assoc]
  · change rootPlace D.a d lastPair ↑E * rootPlace D.a d firstPair (x : RootPower D.a d 2) *
      rootPlace D.a d lastPair ↑E⁻¹ * rootPlace D.a d firstPair ↑x⁻¹ ∈ _
    have hv : ∀ q, (E : RootPower D.a d 2) * L q ↑E⁻¹ ∈
        weightTensorCore (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) ![-g q, 0] :=
      fun q ↦ by
      have e := h.cartanUnit_sq_conj_mem_weightTensorCore (hLe q E⁻¹ (Or.inr rfl))
      rwa [inv_inv, ← hE, mul_assoc, Units.mul_inv_cancel_right] at e
    refine h.mem_evenMixedCompletion_of_first_leg hA hv ?_
      (μ := fun p : _ × _ ↦ gX p.1 + gX p.2) (S := fun p : _ × _ ↦
        legTensor D.a d 3 ![rootLeg D.a d 0 (l p.1), rootLeg D.a d 0 (r p.1),
          rootLeg D.a d 0 (K D.a d (-gX p.1 + -gX p.1))] *
        rootPlace D.a d firstPair
          (rootPlace D.a d (singleLeg (0 : Fin 2)) (rootLeg D.a d 0 (l' p.2)) *
            rootPlace D.a d (singleLeg 1) (rootLeg D.a d 0 (r' p.2))))
      hf (fun p ↦ ?_) (fun p ↦ h.mul_mem_mixedPower (hU (hm p.1).1 _) (hU' (hm p.2).2)) ?_
    · have hk := (hasAdicSum_conj_of_weightZero hA hLp ht' hs').map
        (LinearMap.mulLeft (PowerSeries ℂ) (rootPlace D.a d lastPair (E : RootPower D.a d 2)))
      simp only [LinearMap.mulLeft_apply, ← mul_assoc,
        ← (commute_rootPlace_singleLeg_pairLeg (show (1 : Fin 3) ≠ 2 by decide)
          (show (0 : Fin 3) ≠ 1 by decide) (show (0 : Fin 3) ≠ 2 by decide) _ _).eq] at hk ⊢
      simp only [mul_assoc, ← map_mul] at hk ⊢
      exact hk
    · exact (isLegWeight_legTensor ((hex.pair p.1).isRootWeight hwt).1
        (isRootWeight_rootLeg_K _) 0).mul (isLegWeight_firstPair hwt (hex'.pair p.2) 0)
    · have k₁ := hex.hasAdicSum.map (LinearMap.mulRight (PowerSeries ℂ)
        (rootPlace D.a d lastPair (↑E⁻¹ : RootPower D.a d 2)) ∘ₗ
        LinearMap.mulLeft (PowerSeries ℂ) (rootPlace D.a d lastPair (E : RootPower D.a d 2)) ∘ₗ
          (rootPlace D.a d firstPair).toLinearMap)
      have k₂ := hex'.hasAdicSum.map (rootPlace D.a d firstPair).toLinearMap
      have k := k₁.mul_prod k₂ k₁.isAdicNull k₂.isAdicNull
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply] at k
      convert k using 1
      funext p
      rw [hE, h.cartanUnit_sq_conj_firstPair (l p.1) ((hex.pair p.1).isRootWeight hwt).2]

end IsStandardData

end Canon.FormalQuantumGroup

end
