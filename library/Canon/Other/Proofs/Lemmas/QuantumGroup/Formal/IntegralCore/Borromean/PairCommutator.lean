import Canon.Other.Proofs.Lemmas.Algebra.Adic.SumMul
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Borromean.PairTerms
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Borromean.WeightComponents
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.MixedCompletion

/-!
# Commutators of factors in neighbouring pairs of legs

Let `x` act in the first two and `y` in the last two of three legs, both sums of transmuted pairs,
`x` conjugating the middle leg with factors decaying in the first leg and `y` with factors decaying
in the last one. Each of the commutators `[x, y]`, `[y, x]` has an expansion decaying in the first
leg, one decaying in the last and the plain expansion of a product of four. Weight by weight the
better decay holds, so the commutators lie in the completed braided core, and in its mixed
completion when the terms of the factors lie in the second subring.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Section 7.11.

## Main results

* `Canon.FormalQuantumGroup.commutator_mem_mixedCompletion`: both commutators.
-/

noncomputable section

open PowerSeries
open scoped LaurentPolynomial commutatorElement

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → ℂˣ} {ι : Type*}
  {e : ι → FormalQuantumGroup D.a d} {wt : ι → I →₀ ℤ} {s : ι → PowerSeries ℂ}

omit [Fintype I] [DecidableEq I] in
/-- A leg commutes with a pair of two others. -/
theorem commute_rootPlace_singleLeg_pairLeg {n : ℕ} {j p q : Fin n} (hpq : p ≠ q) (hp : j ≠ p)
    (hq : j ≠ q) (x : RootPower D.a d 1) (z : RootPower D.a d 2) :
    Commute (rootPlace D.a d (singleLeg j) x) (rootPlace D.a d (pairLeg hpq) z) := by
  refine LinearMap.congr_fun (linearMap_ext_pair
    (F := LinearMap.mulLeft (PowerSeries ℂ) (rootPlace D.a d (singleLeg j) x) ∘ₗ
      (rootPlace D.a d (pairLeg hpq)).toLinearMap)
    (G := LinearMap.mulRight (PowerSeries ℂ) (rootPlace D.a d (singleLeg j) x) ∘ₗ
      (rootPlace D.a d (pairLeg hpq)).toLinearMap) fun a b ↦ ?_) z
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, map_mul, rootPlace_rootPlace]
  exact ((commute_rootPlace (show singleLeg j 0 ≠ ((singleLeg 0).trans (pairLeg hpq)) 0 from hp)
    x a).mul_right
    (commute_rootPlace (show singleLeg j 0 ≠ ((singleLeg 1).trans (pairLeg hpq)) 0 from hq) x b)).eq

omit [Fintype I] [DecidableEq I] in
/-- A factor in the first leg and a pair in the last two make a tensor over three legs. -/
theorem rootPlace_mul_lastPair (a b c : RootPower D.a d 1) :
    rootPlace D.a d (singleLeg (0 : Fin 3)) a * rootPlace D.a d lastPair
      (rootPlace D.a d (singleLeg (0 : Fin 2)) b * rootPlace D.a d (singleLeg 1) c) =
      legTensor D.a d 3 ![a, b, c] := by
  rw [map_mul, rootPlace_rootPlace, rootPlace_rootPlace, legTensor_three, mul_assoc]
  rfl

omit [Fintype I] [DecidableEq I] in
/-- A factor in the last leg and a pair in the first two make a tensor over three legs. -/
theorem rootPlace_mul_firstPair (a b c : RootPower D.a d 1) :
    rootPlace D.a d (singleLeg (2 : Fin 3)) c * rootPlace D.a d firstPair
      (rootPlace D.a d (singleLeg (0 : Fin 2)) a * rootPlace D.a d (singleLeg 1) b) =
      legTensor D.a d 3 ![a, b, c] := by
  rw [(commute_rootPlace_singleLeg_pairLeg _ (by decide) (by decide) _ _).eq, map_mul,
    rootPlace_rootPlace, rootPlace_rootPlace, legTensor_three]
  rfl

omit [Fintype I] [DecidableEq I] in
/-- Multiples of `(q; q)` of indices tending to infinity tend to zero. -/
theorem isAdicNull_of_rootPochhammer {M P : Type*} [AddCommGroup M] [Module (PowerSeries ℂ) M]
    {ν : P → ℕ} (hν : ∀ j, {p | ν p ≤ j}.Finite) {f : P → M}
    (hf : ∀ p, ∃ y, f p = rootPochhammer ℂ (ν p) • y) :
    IsAdicNull (X : PowerSeries ℂ) f := fun N ↦ by
  refine (hν N).subset fun p hp ↦ show ν p ≤ N from not_lt.1 fun hN ↦ hp ?_
  obtain ⟨y, hy⟩ := hf p
  obtain ⟨r, hr⟩ := (pow_dvd_pow (X : PowerSeries ℂ) (show N ≤ 2 * ν p by omega)).trans
    (X_pow_dvd_rootPochhammer ℂ (ν p))
  exact ⟨r • y, by rw [hy, hr, mul_smul]⟩

omit [Fintype I] [DecidableEq I] in
/-- The weights of the outer legs of a tensor over three legs. -/
theorem isLegWeight_legTensor {g h : I →₀ ℤ} {a b c : RootPower D.a d 1}
    (ha : IsRootWeight D d g a) (hc : IsRootWeight D d h c) (l : Fin 2) :
    IsLegWeight D d (![0, 2] l : Fin 3) (![g, h] l) (legTensor D.a d 3 ![a, b, c]) := by
  have h0 : ∀ (j q : Fin 3) (z : RootPower D.a d 1), j ≠ q →
      IsLegWeight D d j 0 (rootPlace D.a d (singleLeg q) z) := fun j q z hjq ↦
    IsLegWeight.of_commute fun i ↦ by
      have hc := commute_rootPlace (show singleLeg j 0 ≠ singleLeg q 0 from hjq)
        (rootLeg D.a d 0 (H D.a d i)) z
      rwa [rootPlace_rootLeg] at hc
  rw [legTensor_three]
  fin_cases l
  · simpa using ((IsLegWeight.rootPlace_singleLeg (j := (0 : Fin 3)) ha).mul
      (h0 0 1 b (by decide))).mul (h0 0 2 c (by decide))
  · simpa using ((h0 2 0 a (by decide)).mul (h0 2 1 b (by decide))).mul
      (IsLegWeight.rootPlace_singleLeg (j := (2 : Fin 3)) hc)

/-- The weights of the outer legs of a transmuted pair in the first two legs. -/
theorem isLegWeight_firstPair (hwt : ∀ J, IsRootWeight D d (wt J) (rootLeg D.a d 0 (e J)))
    {g : I →₀ ℤ} {a b : RootPower D.a d 1} (h : IsTransmutedPair e wt s g a b) (l : Fin 2) :
    IsLegWeight D d (![0, 2] l : Fin 3) (![g, 0] l) (rootPlace D.a d firstPair
      (rootPlace D.a d (singleLeg (0 : Fin 2)) a * rootPlace D.a d (singleLeg 1) b)) := by
  have := isLegWeight_legTensor (b := b) (h.isRootWeight hwt).1
    (IsRootWeight.one (D := D) (d := d)) l
  rwa [← rootPlace_mul_firstPair, map_one, one_mul] at this

/-- The weights of the outer legs of a transmuted pair in the last two legs. -/
theorem isLegWeight_lastPair (hwt : ∀ J, IsRootWeight D d (wt J) (rootLeg D.a d 0 (e J)))
    {g : I →₀ ℤ} {a b : RootPower D.a d 1} (h : IsTransmutedPair e wt s g a b) (l : Fin 2) :
    IsLegWeight D d (![0, 2] l : Fin 3) (![0, -g] l) (rootPlace D.a d lastPair
      (rootPlace D.a d (singleLeg (0 : Fin 2)) a * rootPlace D.a d (singleLeg 1) b)) := by
  have := isLegWeight_legTensor (b := a) (IsRootWeight.one (D := D) (d := d))
    (h.isRootWeight hwt).2 l
  rwa [← rootPlace_mul_lastPair, map_one, one_mul] at this

omit [DecidableEq I] in
/-- The multiples of the core by the symbols decrease. -/
theorem antitone_mixedStep_braidedCore :
    Antitone (mixedStep (braidedCore e wt s 3) ⊤) := by
  intro j k hjk x hx
  obtain ⟨⟨u, hu, rfl⟩, -⟩ := mem_mixedStep.1 hx
  refine mem_mixedStep.2 ⟨⟨parameterHom
    (∏ i ∈ Finset.Ico j k, (1 - (LaurentPolynomial.T (2 : ℤ)) ^ (i + 1))) • u,
    parameterHom_smul_mem_integralPart _ hu, ?_⟩, trivial⟩
  rw [smul_smul, rootPochhammer_eq_parameterHom, rootPochhammer_eq_parameterHom, ← map_mul]
  congr 2
  rw [qPochhammer, qPochhammer, Finset.prod_range_mul_prod_Ico _ hjk]

omit [Fintype I] [DecidableEq I] in
/-- Four sums, mapped and multiplied. -/
theorem hasAdicSum_four {P₁ P₂ P₃ P₄ : Type*} {f₁ : P₁ → RootPower D.a d 2}
    {f₂ : P₂ → RootPower D.a d 2} {f₃ : P₃ → RootPower D.a d 2} {f₄ : P₄ → RootPower D.a d 2}
    {z₁ z₂ z₃ z₄ : RootPower D.a d 2} (h₁ : HasAdicSum (X : PowerSeries ℂ) f₁ z₁)
    (h₂ : HasAdicSum (X : PowerSeries ℂ) f₂ z₂) (h₃ : HasAdicSum (X : PowerSeries ℂ) f₃ z₃)
    (h₄ : HasAdicSum (X : PowerSeries ℂ) f₄ z₄)
    (g₁ g₂ g₃ g₄ : RootPower D.a d 2 →ₗ[PowerSeries ℂ] RootPower D.a d 3) :
    HasAdicSum (X : PowerSeries ℂ)
      (fun p : ((P₁ × P₂) × P₃) × P₄ ↦ g₁ (f₁ p.1.1.1) * g₂ (f₂ p.1.1.2) * g₃ (f₃ p.1.2) *
        g₄ (f₄ p.2)) (g₁ z₁ * g₂ z₂ * g₃ z₃ * g₄ z₄) := by
  have k₁ := (h₁.map g₁).mul_prod (h₂.map g₂) (h₁.map g₁).isAdicNull (h₂.map g₂).isAdicNull
  have k₂ := k₁.mul_prod (h₃.map g₃) k₁.isAdicNull (h₃.map g₃).isAdicNull
  exact k₂.mul_prod (h₄.map g₄) k₂.isAdicNull (h₄.map g₄).isAdicNull

omit [Fintype I] [DecidableEq I] in
/-- Fibres of sums of negatives. -/
theorem finite_neg_add {P Q : Type*} {g : P → I →₀ ℤ} {g' : Q → I →₀ ℤ}
    (h : ∀ γ, {p : P × Q | g p.1 + g' p.2 = γ}.Finite) (γ : I →₀ ℤ) :
    {p : P × Q | -g p.1 + -g' p.2 = γ}.Finite :=
  (h (-γ)).subset fun p (hp : -g p.1 + -g' p.2 = γ) ↦
    show g p.1 + g' p.2 = -γ by rw [← hp]; abel

omit [Fintype I] [DecidableEq I] in
/-- Tensors over three legs multiply leg by leg. -/
theorem legTensor_three_mul (a b c a' b' c' : RootPower D.a d 1) :
    legTensor D.a d 3 ![a, b, c] * legTensor D.a d 3 ![a', b', c'] =
      legTensor D.a d 3 ![a * a', b * b', c * c'] := by
  rw [legTensor_mul]
  congr 1
  funext i
  fin_cases i <;> rfl

section Conjugation

variable {Q : Type*} {ν : Q → ℕ} {g : Q → I →₀ ℤ} {c : Q → RootPower D.a d 1}
  {δ : Q → (I →₀ ℤ) → RootPower D.a d 1 →ₗ[PowerSeries ℂ] RootPower D.a d 1}
  {z : (RootPower D.a d 2)ˣ}

omit [DecidableEq I] in
/-- The factors in the first leg tend to zero. -/
theorem isAdicNull_factor_second (hA : IsSecondLegConjugation e wt s ν g c δ z) :
    IsAdicNull (X : PowerSeries ℂ) fun p ↦ rootPlace D.a d (singleLeg (0 : Fin 3)) (c p) :=
  isAdicNull_of_rootPochhammer hA.finite fun p ↦ by
    obtain ⟨v, -, hv⟩ := hA.factor_lattice p
    exact ⟨rootPlace D.a d (singleLeg 0) v, by rw [← map_smul, ← hv]⟩

omit [DecidableEq I] in
/-- The factors in the last leg tend to zero. -/
theorem isAdicNull_factor_first (hB : IsFirstLegConjugation e wt s ν g c δ z) :
    IsAdicNull (X : PowerSeries ℂ) fun p ↦ rootPlace D.a d (singleLeg (2 : Fin 3)) (c p) :=
  isAdicNull_of_rootPochhammer hB.finite fun p ↦ by
    obtain ⟨v, -, hv⟩ := hB.factor_lattice p
    exact ⟨rootPlace D.a d (singleLeg 2) v, by rw [← map_smul, ← hv]⟩

/-- The factors in the first leg have their weights. -/
theorem isRootWeight_factor_second
    (hwt : ∀ J, IsRootWeight D d (wt J) (rootLeg D.a d 0 (e J)))
    (hA : IsSecondLegConjugation e wt s ν g c δ z) (p : Q) : IsRootWeight D d (g p) (c p) :=
  isRootWeight_of_mul_K (isRootWeight_of_mem_weightSpan hwt (hA.factor_span p))

omit [DecidableEq I] in
/-- The factors in the last leg have their weights. -/
theorem isRootWeight_factor_first (hwt : ∀ J, IsRootWeight D d (wt J) (rootLeg D.a d 0 (e J)))
    (hB : IsFirstLegConjugation e wt s ν g c δ z) (p : Q) : IsRootWeight D d (g p) (c p) :=
  isRootWeight_of_mem_weightSpan hwt (hB.factor_span p)

omit [DecidableEq I] in
/-- The maps of a conjugation of the middle leg from the left shift twisted elements. -/
theorem mapsTwisted_of_conjugation (hA : IsSecondLegConjugation e wt s ν g c δ z) (p : Q)
    (γ : I →₀ ℤ) : MapsTwisted e wt s γ (-g p) (δ p γ) :=
  ⟨fun z hz ↦ by rw [← sub_eq_add_neg]; exact hA.map_span p γ z hz,
    fun z hz ↦ by rw [← sub_eq_add_neg]; exact hA.map_lattice p γ z hz⟩

omit [DecidableEq I] in
/-- The maps of a conjugation of the middle leg from the right twist plain elements. -/
theorem mapsPlain_of_conjugation (hB : IsFirstLegConjugation e wt s ν g c δ z) (p : Q)
    (γ : I →₀ ℤ) : MapsPlain e wt s γ (-g p) (δ p γ) :=
  ⟨fun z hz ↦ by rw [← sub_eq_add_neg]; exact hB.map_span p γ z hz,
    fun z hz ↦ by rw [← sub_eq_add_neg]; exact hB.map_lattice p γ z hz⟩

variable (hwt : ∀ J, IsRootWeight D d (wt J) (rootLeg D.a d 0 (e J))) {P : Type*}
  {gP : P → I →₀ ℤ} {l r : P → RootPower D.a d 1} {u : RootPower D.a d 2}

include hwt in
/-- The conjugation of a pair expansion in the last two legs. -/
theorem hasAdicSum_conj_lastPair (hA : IsSecondLegConjugation e wt s ν g c δ z)
    (hu : IsPairExpansion e wt s gP l r u) :
    HasAdicSum (X : PowerSeries ℂ)
      (fun p : Q × P ↦ legTensor D.a d 3 ![c p.1, δ p.1 (gP p.2) (l p.2), r p.2])
      (rootPlace D.a d firstPair (z : RootPower D.a d 2) * rootPlace D.a d lastPair u *
        rootPlace D.a d firstPair ↑z⁻¹) := by
  have hout := hu.hasAdicSum.map (LinearMap.mulLeft (PowerSeries ℂ)
    (rootPlace D.a d firstPair (z : RootPower D.a d 2)) ∘ₗ LinearMap.mulRight (PowerSeries ℂ)
      (rootPlace D.a d firstPair (↑z⁻¹ : RootPower D.a d 2)) ∘ₗ
        (rootPlace D.a d lastPair).toLinearMap)
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, ← mul_assoc] at hout
  refine HasAdicSum.comp_equiv (HasAdicSum.prod_of_iterated (w := fun b a ↦
    legTensor D.a d 3 ![c a, δ a (gP b) (l b), r b]) hout (fun b ↦ ?_) fun N ↦ ?_)
      (Equiv.prodComm Q P)
  · have hin := (hA.hasAdicSum (gP b) (l b) ((hu.pair b).isRootWeight hwt).1).map
      (LinearMap.mulRight (PowerSeries ℂ) (rootPlace D.a d (singleLeg (2 : Fin 3)) (r b)) ∘ₗ
        (rootPlace D.a d firstPair).toLinearMap)
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulRight_apply,
      map_mul, rootPlace_rootPlace] at hin ⊢
    rw [show ((singleLeg (0 : Fin 2)).trans firstPair) = singleLeg 0 from rfl,
      show ((singleLeg (1 : Fin 2)).trans firstPair) = singleLeg 1 from rfl] at hin
    rw [show ((singleLeg (0 : Fin 2)).trans lastPair) = singleLeg 1 from rfl,
      show ((singleLeg (1 : Fin 2)).trans lastPair) = singleLeg 2 from rfl]
    simp only [legTensor_three]
    convert hin using 1
    simp only [mul_assoc]
    rw [(commute_rootPlace_singleLeg_pairLeg _ (by decide) (by decide) (r b) _).eq]
  · obtain ⟨E, hE⟩ : ∃ E : Set Q, E = {a | ¬ ∃ y, rootPlace D.a d (singleLeg (0 : Fin 3)) (c a) =
        (X : PowerSeries ℂ) ^ N • y} := ⟨_, rfl⟩
    have hEf : E.Finite := hE ▸ isAdicNull_factor_second hA N
    refine ((hu.null N).prod hEf).subset fun p hp ↦ ⟨⟨fun ⟨y, hy⟩ ↦ hp ?_, fun ⟨y, hy⟩ ↦ hp ?_⟩,
      hE ▸ fun ⟨y, hy⟩ ↦ hp ?_⟩
    · refine ⟨legTensor D.a d 3 ![c p.2, δ p.2 (gP p.1) y, r p.1], ?_⟩
      simp [legTensor_three, hy]
    · refine ⟨legTensor D.a d 3 ![c p.2, δ p.2 (gP p.1) (l p.1), y], ?_⟩
      simp [legTensor_three, hy]
    · refine ⟨y * rootPlace D.a d (singleLeg 1) (δ p.2 (gP p.1) (l p.1)) *
        rootPlace D.a d (singleLeg 2) (r p.1), ?_⟩
      simp [legTensor_three, hy]

include hwt in
/-- The conjugation of a pair expansion in the first two legs. -/
theorem hasAdicSum_conj_firstPair (hB : IsFirstLegConjugation e wt s ν g c δ z)
    (hu : IsPairExpansion e wt s gP l r u) :
    HasAdicSum (X : PowerSeries ℂ)
      (fun p : Q × P ↦ legTensor D.a d 3 ![l p.2, δ p.1 (-gP p.2) (r p.2), c p.1])
      (rootPlace D.a d lastPair (z : RootPower D.a d 2) * rootPlace D.a d firstPair u *
        rootPlace D.a d lastPair ↑z⁻¹) := by
  have hout := hu.hasAdicSum.map (LinearMap.mulLeft (PowerSeries ℂ)
    (rootPlace D.a d lastPair (z : RootPower D.a d 2)) ∘ₗ LinearMap.mulRight (PowerSeries ℂ)
      (rootPlace D.a d lastPair (↑z⁻¹ : RootPower D.a d 2)) ∘ₗ
        (rootPlace D.a d firstPair).toLinearMap)
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, ← mul_assoc] at hout
  refine HasAdicSum.comp_equiv (HasAdicSum.prod_of_iterated (w := fun b a ↦
    legTensor D.a d 3 ![l b, δ a (-gP b) (r b), c a]) hout (fun b ↦ ?_) fun N ↦ ?_)
      (Equiv.prodComm Q P)
  · have hin := (hB.hasAdicSum (-gP b) (r b) ((hu.pair b).isRootWeight hwt).2).map
      (LinearMap.mulLeft (PowerSeries ℂ) (rootPlace D.a d (singleLeg (0 : Fin 3)) (l b)) ∘ₗ
        (rootPlace D.a d lastPair).toLinearMap)
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply,
      map_mul, rootPlace_rootPlace] at hin ⊢
    rw [show ((singleLeg (0 : Fin 2)).trans lastPair) = singleLeg 1 from rfl,
      show ((singleLeg (1 : Fin 2)).trans lastPair) = singleLeg 2 from rfl] at hin
    rw [show ((singleLeg (0 : Fin 2)).trans firstPair) = singleLeg 0 from rfl,
      show ((singleLeg (1 : Fin 2)).trans firstPair) = singleLeg 1 from rfl]
    simp only [legTensor_three, mul_assoc]
    convert hin using 1
    simp only [← mul_assoc]
    rw [(commute_rootPlace_singleLeg_pairLeg _ (by decide) (by decide) (l b) _).eq]
  · obtain ⟨E, hE⟩ : ∃ E : Set Q, E = {a | ¬ ∃ y, rootPlace D.a d (singleLeg (2 : Fin 3)) (c a) =
        (X : PowerSeries ℂ) ^ N • y} := ⟨_, rfl⟩
    have hEf : E.Finite := hE ▸ isAdicNull_factor_first hB N
    refine ((hu.null N).prod hEf).subset fun p hp ↦ ⟨⟨fun ⟨y, hy⟩ ↦ hp ?_, fun ⟨y, hy⟩ ↦ hp ?_⟩,
      hE ▸ fun ⟨y, hy⟩ ↦ hp ?_⟩
    · refine ⟨legTensor D.a d 3 ![y, δ p.2 (-gP p.1) (r p.1), c p.2], ?_⟩
      simp [legTensor_three, hy]
    · refine ⟨legTensor D.a d 3 ![l p.1, δ p.2 (-gP p.1) y, c p.2], ?_⟩
      simp [legTensor_three, hy]
    · refine ⟨rootPlace D.a d (singleLeg 0) (l p.1) *
        rootPlace D.a d (singleLeg 1) (δ p.2 (-gP p.1) (r p.1)) * y, ?_⟩
      simp [legTensor_three, hy]

end Conjugation

section Main

variable (hD : D.IsFiniteType) (hd : ∀ i, (d i : ℂ) = D.d i)
  (hwt : ∀ J, IsRootWeight D d (wt J) (rootLeg D.a d 0 (e J)))
  (he : LinearIndependent (PowerSeries ℂ) (braidedBasis e wt (n := 3)))
  (hs : ∀ J, s J ∈ rootCyclotomicRing)
  (h1 : ∀ J K, rootLeg D.a d 0 (e J * e K) ∈ weightSpan e wt (wt J + wt K))
  (h2 : ∀ J K, (s J * s K) • rootLeg D.a d 0 (e J * e K) ∈ weightLattice e wt s (wt J + wt K))

omit [DecidableEq I] in
include hD in
/-- An element with an expansion decaying in the first leg, one decaying in the last and one in a
subgroup lies in the mixed completion. -/
theorem mem_mixedCompletion_of_expansions {U : AddSubgroup (RootPower D.a d 3)}
    {P Q P' Q' : Type*} {z : RootPower D.a d 3}
    {T : P × Q → RootPower D.a d 3} {ν : P → ℕ} {g : P → I →₀ ℤ} {g₂ : Q → I →₀ ℤ}
    (hν : ∀ j, {p | ν p ≤ j}.Finite) (hg : ∀ γ, {p | g p = γ}.Finite)
    (hg₂ : ∀ γ, {p | g₂ p = γ}.Finite)
    (hTw : ∀ p l, IsLegWeight D d (![0, 2] l : Fin 3) (![g p.1, g₂ p.2] l) (T p))
    (hTm : ∀ p, ∃ u ∈ braidedCore e wt s 3, T p = rootPochhammer ℂ (ν p.1) • u)
    (hT : HasAdicSum (X : PowerSeries ℂ) T z)
    {T' : P' × Q' → RootPower D.a d 3} {ν' : P' → ℕ} {g' : P' → I →₀ ℤ} {g₀ : Q' → I →₀ ℤ}
    (hν' : ∀ j, {p | ν' p ≤ j}.Finite) (hg' : ∀ γ, {p | g' p = γ}.Finite)
    (hg₀ : ∀ γ, {p | g₀ p = γ}.Finite)
    (hTw' : ∀ p l, IsLegWeight D d (![0, 2] l : Fin 3) (![g₀ p.2, g' p.1] l) (T' p))
    (hTm' : ∀ p, ∃ u ∈ braidedCore e wt s 3, T' p = rootPochhammer ℂ (ν' p.1) • u)
    (hT' : HasAdicSum (X : PowerSeries ℂ) T' z)
    {R : Type*} {T'' : R → RootPower D.a d 3} {w : R → Fin 2 → I →₀ ℤ}
    (hw : ∀ γ, {p | w p = γ}.Finite)
    (hTw'' : ∀ p l, IsLegWeight D d (![0, 2] l : Fin 3) (w p l) (T'' p))
    (hTU : ∀ p, T'' p ∈ U) (hT'' : HasAdicSum (X : PowerSeries ℂ) T'' z) :
    z ∈ mixedCompletion (braidedCore e wt s 3) U := by
  have hmap : ∀ {x : RootPower D.a d 3} {k : ℕ},
      (∃ u ∈ braidedCore e wt s 3, x = rootPochhammer ℂ k • u) →
      x ∈ mixedStep (braidedCore e wt s 3) ⊤ k :=
    fun ⟨u, hu, h⟩ ↦ mem_mixedStep.2 ⟨⟨u, hu, h.symm⟩, trivial⟩
  obtain ⟨G, f, M, hM, hf, hsum⟩ := exists_hasAdicSum_components (D := D) (d := d) (n := 3)
    (m := 2) hD (σ := (![0, 2] : Fin 2 → Fin 3)) (T := T) (T' := T') (T'' := T'') (x := z)
    (U := U) (F := mixedStep (braidedCore e wt s 3) ⊤) antitone_mixedStep_braidedCore
    (e := fun p ↦ ν p.1) (e' := fun p ↦ ν' p.1) (ν := fun p ↦ ![g p.1, g₂ p.2])
    (ν' := fun p ↦ ![g₀ p.2, g' p.1]) (ν'' := w) (fun p ↦ hmap (hTm p)) (fun p ↦ hmap (hTm' p))
    hTU hTw hTw' hTw''
    (fun γ ↦ ((hg (γ 0)).prod (hg₂ (γ 1))).subset fun p (hp : ![g p.1, g₂ p.2] = γ) ↦ by
      subst hp; exact ⟨rfl, rfl⟩)
    (fun γ ↦ ((hg' (γ 1)).prod (hg₀ (γ 0))).subset fun p (hp : ![g₀ p.2, g' p.1] = γ) ↦ by
      subst hp; exact ⟨rfl, rfl⟩)
    hw
    (fun j ↦ ((((hν j).image g).prod ((hν' j).image g')).image fun γ ↦ ![γ.1, γ.2]).subset <| by
      rintro γ ⟨⟨p, rfl, hp⟩, q, hq, hq'⟩
      refine ⟨(g p.1, g' q.1), ⟨⟨p.1, hp, rfl⟩, q.1, hq', rfl⟩, ?_⟩
      have := congrFun hq 1
      funext l
      fin_cases l
      · rfl
      · exact this)
    hT hT' hT''
  exact mem_mixedCompletion_of_hasAdicSum hM
    (fun p ↦ mem_mixedStep.2 ⟨(mem_mixedStep.1 (hf p).1).1, (hf p).2⟩) hsum

variable {U : Subring (RootPower D.a d 3)} {x y : (RootPower D.a d 2)ˣ}
  {PX PX' PY PY' QX QY : Type*} {gX : PX → I →₀ ℤ} {lX rX : PX → RootPower D.a d 1}
  {gX' : PX' → I →₀ ℤ} {lX' rX' : PX' → RootPower D.a d 1}
  {gY : PY → I →₀ ℤ} {lY rY : PY → RootPower D.a d 1}
  {gY' : PY' → I →₀ ℤ} {lY' rY' : PY' → RootPower D.a d 1}
  {νX : QX → ℕ} {wX : QX → I →₀ ℤ} {φ : QX → RootPower D.a d 1}
  {δX : QX → (I →₀ ℤ) → RootPower D.a d 1 →ₗ[PowerSeries ℂ] RootPower D.a d 1}
  {νY : QY → ℕ} {wY : QY → I →₀ ℤ} {η : QY → RootPower D.a d 1}
  {δY : QY → (I →₀ ℤ) → RootPower D.a d 1 →ₗ[PowerSeries ℂ] RootPower D.a d 1}

include hwt in
/-- The commutator `[x, y]` decaying in the first leg. -/
theorem hasAdicSum_commutator_second
    (hy : IsPairExpansion e wt s gY lY rY y)
    (hy' : IsPairExpansion e wt s gY' lY' rY' (↑y⁻¹ : RootPower D.a d 2))
    (hA : IsSecondLegConjugation e wt s νX wX φ δX x) :
    HasAdicSum (X : PowerSeries ℂ) (fun p : QX × (PY × PY') ↦ legTensor D.a d 3
        ![φ p.1, δX p.1 (gY p.2.1) (lY p.2.1) * lY' p.2.2, rY p.2.1 * rY' p.2.2])
      (rootPlace D.a d firstPair (x : RootPower D.a d 2) * rootPlace D.a d lastPair ↑y *
        rootPlace D.a d firstPair ↑x⁻¹ * rootPlace D.a d lastPair ↑y⁻¹) := by
  have h := hasAdicSum_conj_lastPair hwt hA hy
  have h' := hy'.hasAdicSum.map (rootPlace D.a d lastPair).toLinearMap
  have hm := (h.mul_prod h' h.isAdicNull h'.isAdicNull).comp_equiv (Equiv.prodAssoc QX PY PY').symm
  simp only [AlgHom.toLinearMap_apply] at hm
  convert hm using 1
  funext p
  simp only [Function.comp_apply, Equiv.prodAssoc_symm_apply]
  rw [← one_mul (rootPlace D.a d lastPair _), ← map_one (rootPlace D.a d (singleLeg (0 : Fin 3))),
    rootPlace_mul_lastPair, legTensor_three_mul, mul_one]

include hwt in
/-- The commutator `[x, y]` decaying in the last leg. -/
theorem hasAdicSum_commutator_first
    (hx : IsPairExpansion e wt s gX lX rX x)
    (hx' : IsPairExpansion e wt s gX' lX' rX' (↑x⁻¹ : RootPower D.a d 2))
    (hB : IsFirstLegConjugation e wt s νY wY η δY y) :
    HasAdicSum (X : PowerSeries ℂ) (fun p : QY × (PX × PX') ↦ legTensor D.a d 3
        ![lX p.2.1 * lX' p.2.2, rX p.2.1 * δY p.1 (-gX' p.2.2) (rX' p.2.2), η p.1])
      (rootPlace D.a d firstPair (x : RootPower D.a d 2) * rootPlace D.a d lastPair ↑y *
        rootPlace D.a d firstPair ↑x⁻¹ * rootPlace D.a d lastPair ↑y⁻¹) := by
  have h := hasAdicSum_conj_firstPair hwt hB hx'
  have h' := hx.hasAdicSum.map (rootPlace D.a d firstPair).toLinearMap
  have hm := (h'.mul_prod h h'.isAdicNull h.isAdicNull).comp_equiv
    (⟨fun p ↦ (p.2.1, (p.1, p.2.2)), fun p ↦ (p.2.1, (p.1, p.2.2)), fun _ ↦ rfl, fun _ ↦ rfl⟩ :
      QY × (PX × PX') ≃ PX × (QY × PX'))
  convert hm using 1
  · funext p
    simp only [Function.comp_apply, Equiv.coe_fn_mk, AlgHom.toLinearMap_apply]
    rw [← one_mul (rootPlace D.a d firstPair _), ← map_one (rootPlace D.a d
      (singleLeg (2 : Fin 3))),
      rootPlace_mul_firstPair, legTensor_three_mul, one_mul]
  · simp only [AlgHom.toLinearMap_apply, mul_assoc]

include hwt in
/-- The commutator `[y, x]` decaying in the first leg. -/
theorem hasAdicSum_commutator_swap_second
    (hy : IsPairExpansion e wt s gY lY rY y)
    (hy' : IsPairExpansion e wt s gY' lY' rY' (↑y⁻¹ : RootPower D.a d 2))
    (hA : IsSecondLegConjugation e wt s νX wX φ δX x) :
    HasAdicSum (X : PowerSeries ℂ) (fun p : QX × (PY × PY') ↦ legTensor D.a d 3
        ![φ p.1, lY p.2.1 * δX p.1 (gY' p.2.2) (lY' p.2.2), rY p.2.1 * rY' p.2.2])
      (rootPlace D.a d lastPair (y : RootPower D.a d 2) * rootPlace D.a d firstPair ↑x *
        rootPlace D.a d lastPair ↑y⁻¹ * rootPlace D.a d firstPair ↑x⁻¹) := by
  have h := hasAdicSum_conj_lastPair hwt hA hy'
  have h' := hy.hasAdicSum.map (rootPlace D.a d lastPair).toLinearMap
  have hm := (h'.mul_prod h h'.isAdicNull h.isAdicNull).comp_equiv
    (⟨fun p ↦ (p.2.1, (p.1, p.2.2)), fun p ↦ (p.2.1, (p.1, p.2.2)), fun _ ↦ rfl, fun _ ↦ rfl⟩ :
      QX × (PY × PY') ≃ PY × (QX × PY'))
  convert hm using 1
  · funext p
    simp only [Function.comp_apply, Equiv.coe_fn_mk, AlgHom.toLinearMap_apply]
    rw [← one_mul (rootPlace D.a d lastPair _), ← map_one (rootPlace D.a d (singleLeg (0 : Fin 3))),
      rootPlace_mul_lastPair, legTensor_three_mul, one_mul]
  · simp only [AlgHom.toLinearMap_apply, mul_assoc]

include hwt in
/-- The commutator `[y, x]` decaying in the last leg. -/
theorem hasAdicSum_commutator_swap_first
    (hx : IsPairExpansion e wt s gX lX rX x)
    (hx' : IsPairExpansion e wt s gX' lX' rX' (↑x⁻¹ : RootPower D.a d 2))
    (hB : IsFirstLegConjugation e wt s νY wY η δY y) :
    HasAdicSum (X : PowerSeries ℂ) (fun p : QY × (PX × PX') ↦ legTensor D.a d 3
        ![lX p.2.1 * lX' p.2.2, δY p.1 (-gX p.2.1) (rX p.2.1) * rX' p.2.2, η p.1])
      (rootPlace D.a d lastPair (y : RootPower D.a d 2) * rootPlace D.a d firstPair ↑x *
        rootPlace D.a d lastPair ↑y⁻¹ * rootPlace D.a d firstPair ↑x⁻¹) := by
  have h := hasAdicSum_conj_firstPair hwt hB hx
  have h' := hx'.hasAdicSum.map (rootPlace D.a d firstPair).toLinearMap
  have hm := (h.mul_prod h' h.isAdicNull h'.isAdicNull).comp_equiv (Equiv.prodAssoc QY PX PX').symm
  simp only [AlgHom.toLinearMap_apply] at hm
  convert hm using 1
  funext p
  simp only [Function.comp_apply, Equiv.prodAssoc_symm_apply]
  rw [← one_mul (rootPlace D.a d firstPair _), ← map_one (rootPlace D.a d (singleLeg (2 : Fin 3))),
    rootPlace_mul_firstPair, legTensor_three_mul, mul_one]

include hD hd hwt he hs h1 h2 in
/-- The commutator of a factor in the first two legs and one in the last two lies in the mixed
completion of the braided core. -/
theorem commutator_mem_mixedCompletion
    (hx : IsPairExpansion e wt s gX lX rX x)
    (hx' : IsPairExpansion e wt s gX' lX' rX' (↑x⁻¹ : RootPower D.a d 2))
    (hy : IsPairExpansion e wt s gY lY rY y)
    (hy' : IsPairExpansion e wt s gY' lY' rY' (↑y⁻¹ : RootPower D.a d 2))
    (hA : IsSecondLegConjugation e wt s νX wX φ δX x)
    (hB : IsFirstLegConjugation e wt s νY wY η δY y)
    (hfX : ∀ γ, {p : PX × PX' | gX p.1 + gX' p.2 = γ}.Finite)
    (hfY : ∀ γ, {p : PY × PY' | gY p.1 + gY' p.2 = γ}.Finite)
    (hUX : ∀ p, rootPlace D.a d firstPair (rootPlace D.a d (singleLeg (0 : Fin 2)) (lX p) *
      rootPlace D.a d (singleLeg 1) (rX p)) ∈ U)
    (hUX' : ∀ p, rootPlace D.a d firstPair (rootPlace D.a d (singleLeg (0 : Fin 2)) (lX' p) *
      rootPlace D.a d (singleLeg 1) (rX' p)) ∈ U)
    (hUY : ∀ p, rootPlace D.a d lastPair (rootPlace D.a d (singleLeg (0 : Fin 2)) (lY p) *
      rootPlace D.a d (singleLeg 1) (rY p)) ∈ U)
    (hUY' : ∀ p, rootPlace D.a d lastPair (rootPlace D.a d (singleLeg (0 : Fin 2)) (lY' p) *
      rootPlace D.a d (singleLeg 1) (rY' p)) ∈ U) :
    (⁅Units.map (rootPlace D.a d firstPair).toMonoidHom x,
        Units.map (rootPlace D.a d lastPair).toMonoidHom y⁆ : (RootPower D.a d 3)ˣ).val ∈
        mixedCompletion (braidedCore e wt s 3) U.toAddSubgroup := by
  change rootPlace D.a d firstPair (x : RootPower D.a d 2) * rootPlace D.a d lastPair ↑y *
    rootPlace D.a d firstPair ↑x⁻¹ * rootPlace D.a d lastPair ↑y⁻¹ ∈ _
  have hT'' := hasAdicSum_four hx.hasAdicSum hy.hasAdicSum hx'.hasAdicSum hy'.hasAdicSum
    (rootPlace D.a d firstPair).toLinearMap (rootPlace D.a d lastPair).toLinearMap
    (rootPlace D.a d firstPair).toLinearMap (rootPlace D.a d lastPair).toLinearMap
  have hA' := mapsTwisted_of_conjugation hA
  have hB' := mapsPlain_of_conjugation hB
  refine mem_mixedCompletion_of_expansions hD hA.finite hA.finite_weight (finite_neg_add hfY)
    (fun p ↦ isLegWeight_legTensor (isRootWeight_factor_second hwt hA p.1)
      (((hy.pair p.2.1).isRootWeight hwt).2.mul ((hy'.pair p.2.2).isRootWeight hwt).2))
    (fun p ↦ ?_) (hasAdicSum_commutator_second hwt hy hy' hA)
    hB.finite hB.finite_weight hfX
    (fun p ↦ isLegWeight_legTensor
      (((hx.pair p.2.1).isRootWeight hwt).1.mul ((hx'.pair p.2.2).isRootWeight hwt).1)
      (isRootWeight_factor_first hwt hB p.1))
    (fun p ↦ ?_) (hasAdicSum_commutator_first hwt hx hx' hB)
    (w := fun p l ↦ ![gX p.1.1.1, 0] l + ![0, -gY p.1.1.2] l + ![gX' p.1.2, 0] l +
      ![0, -gY' p.2] l)
    (fun γ ↦ ?_) (fun p l ↦ ?_) (fun p ↦ ?_) hT''
  · simpa only [LinearMap.id_apply] using exists_mem_braidedCore_of_second hd hwt he hs h1 h2
      (hA.factor_span p.1)
      (hA.factor_lattice p.1) (hA' p.1 _) (mapsTwisted_id _) (add_zero _) (hy.pair p.2.1)
      (hy'.pair p.2.2)
  · simpa only [LinearMap.id_apply] using exists_mem_braidedCore_of_first hd hwt he hs h1 h2
      (hB.factor_span p.1)
      (hB.factor_lattice p.1) (mapsPlain_id _) (hB' p.1 _) (zero_add _) (hx.pair p.2.1)
      (hx'.pair p.2.2)
  · refine (((hfX (γ 0)).prod (finite_neg_add hfY (γ 1))).image
      fun q ↦ (((q.1.1, q.2.1), q.1.2), q.2.2)).subset fun p hp ↦ ?_
    refine ⟨((p.1.1.1, p.1.2), p.1.1.2, p.2), ?_, rfl⟩
    subst hp
    exact ⟨by simp, by simp⟩
  · exact (((isLegWeight_firstPair hwt (hx.pair _) l).mul
      (isLegWeight_lastPair hwt (hy.pair _) l)).mul
      (isLegWeight_firstPair hwt (hx'.pair _) l)).mul (isLegWeight_lastPair hwt (hy'.pair _) l)
  · exact U.mul_mem (U.mul_mem (U.mul_mem (hUX _) (hUY _)) (hUX' _)) (hUY' _)

include hD hd hwt he hs h1 h2 in
/-- The commutator in the other order lies in the mixed completion of the braided core. -/
theorem commutator_swap_mem_mixedCompletion
    (hx : IsPairExpansion e wt s gX lX rX x)
    (hx' : IsPairExpansion e wt s gX' lX' rX' (↑x⁻¹ : RootPower D.a d 2))
    (hy : IsPairExpansion e wt s gY lY rY y)
    (hy' : IsPairExpansion e wt s gY' lY' rY' (↑y⁻¹ : RootPower D.a d 2))
    (hA : IsSecondLegConjugation e wt s νX wX φ δX x)
    (hB : IsFirstLegConjugation e wt s νY wY η δY y)
    (hfX : ∀ γ, {p : PX × PX' | gX p.1 + gX' p.2 = γ}.Finite)
    (hfY : ∀ γ, {p : PY × PY' | gY p.1 + gY' p.2 = γ}.Finite)
    (hUX : ∀ p, rootPlace D.a d firstPair (rootPlace D.a d (singleLeg (0 : Fin 2)) (lX p) *
      rootPlace D.a d (singleLeg 1) (rX p)) ∈ U)
    (hUX' : ∀ p, rootPlace D.a d firstPair (rootPlace D.a d (singleLeg (0 : Fin 2)) (lX' p) *
      rootPlace D.a d (singleLeg 1) (rX' p)) ∈ U)
    (hUY : ∀ p, rootPlace D.a d lastPair (rootPlace D.a d (singleLeg (0 : Fin 2)) (lY p) *
      rootPlace D.a d (singleLeg 1) (rY p)) ∈ U)
    (hUY' : ∀ p, rootPlace D.a d lastPair (rootPlace D.a d (singleLeg (0 : Fin 2)) (lY' p) *
      rootPlace D.a d (singleLeg 1) (rY' p)) ∈ U) :
    (⁅Units.map (rootPlace D.a d lastPair).toMonoidHom y,
        Units.map (rootPlace D.a d firstPair).toMonoidHom x⁆ : (RootPower D.a d 3)ˣ).val ∈
        mixedCompletion (braidedCore e wt s 3) U.toAddSubgroup := by
  change rootPlace D.a d lastPair (y : RootPower D.a d 2) * rootPlace D.a d firstPair ↑x *
    rootPlace D.a d lastPair ↑y⁻¹ * rootPlace D.a d firstPair ↑x⁻¹ ∈ _
  have hT'' := hasAdicSum_four hy.hasAdicSum hx.hasAdicSum hy'.hasAdicSum hx'.hasAdicSum
    (rootPlace D.a d lastPair).toLinearMap (rootPlace D.a d firstPair).toLinearMap
    (rootPlace D.a d lastPair).toLinearMap (rootPlace D.a d firstPair).toLinearMap
  have hA' := mapsTwisted_of_conjugation hA
  have hB' := mapsPlain_of_conjugation hB
  refine mem_mixedCompletion_of_expansions hD hA.finite hA.finite_weight (finite_neg_add hfY)
    (fun p ↦ isLegWeight_legTensor (isRootWeight_factor_second hwt hA p.1)
      (((hy.pair p.2.1).isRootWeight hwt).2.mul ((hy'.pair p.2.2).isRootWeight hwt).2))
    (fun p ↦ ?_) (hasAdicSum_commutator_swap_second hwt hy hy' hA)
    hB.finite hB.finite_weight hfX
    (fun p ↦ isLegWeight_legTensor
      (((hx.pair p.2.1).isRootWeight hwt).1.mul ((hx'.pair p.2.2).isRootWeight hwt).1)
      (isRootWeight_factor_first hwt hB p.1))
    (fun p ↦ ?_) (hasAdicSum_commutator_swap_first hwt hx hx' hB)
    (w := fun p l ↦ ![0, -gY p.1.1.1] l + ![gX p.1.1.2, 0] l + ![0, -gY' p.1.2] l +
      ![gX' p.2, 0] l)
    (fun γ ↦ ?_) (fun p l ↦ ?_) (fun p ↦ ?_) hT''
  · simpa only [LinearMap.id_apply] using exists_mem_braidedCore_of_second hd hwt he hs h1 h2
      (hA.factor_span p.1)
      (hA.factor_lattice p.1) (mapsTwisted_id _) (hA' p.1 _) (zero_add _) (hy.pair p.2.1)
      (hy'.pair p.2.2)
  · simpa only [LinearMap.id_apply] using exists_mem_braidedCore_of_first hd hwt he hs h1 h2
      (hB.factor_span p.1)
      (hB.factor_lattice p.1) (hB' p.1 _) (mapsPlain_id _) (add_zero _) (hx.pair p.2.1)
      (hx'.pair p.2.2)
  · refine (((hfX (γ 0)).prod (finite_neg_add hfY (γ 1))).image
      fun q ↦ (((q.2.1, q.1.1), q.2.2), q.1.2)).subset fun p hp ↦ ?_
    refine ⟨((p.1.1.2, p.2), p.1.1.1, p.1.2), ?_, rfl⟩
    subst hp
    exact ⟨by simp, by simp⟩
  · exact (((isLegWeight_lastPair hwt (hy.pair _) l).mul
      (isLegWeight_firstPair hwt (hx.pair _) l)).mul
      (isLegWeight_lastPair hwt (hy'.pair _) l)).mul (isLegWeight_firstPair hwt (hx'.pair _) l)
  · exact U.mul_mem (U.mul_mem (U.mul_mem (hUY _) (hUX _)) (hUY' _)) (hUX' _)

end Main

end Canon.FormalQuantumGroup

end
