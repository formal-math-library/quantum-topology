/-
The torsion factor of a disjoint union of residual fields.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.Existence
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.TorsionClasses
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.TorsionFrame
import Canon.Lemmas.FieldTheoryResults.BVBFV.GraphStates

/-!
# The torsion factor of a disjoint union

On a space of residual fields that is the sum of two along an empty seam, reductions of the pieces
to cohomological fields add to one of the sum, in the union of the bases.  So the torsion factor of
the sum is the product of those of the pieces.

## Main results

* `QuantisationTheory.BVBFV.Union.isTorsionFactor_union`: the torsion factor.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical
open Module
open _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.Union

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P} [IsEmpty G.S]
  {W₁ : ResidualSpace P₁} {W₂ : ResidualSpace P₂} {W : ResidualSpace P}
  {r : W.Res ≃ W₁.Res ⊕ W₂.Res}

omit [IsEmpty G.S] in
/-- The residual coordinates of a union space are a sum. -/
def sumSpace (hW : IsUnionSpace G W₁ W₂ W r) : SumSpace W W₁ W₂ where
  res := r
  deg_inl a := by simpa using hW.2.1 (r.symm (Sum.inl a))
  deg_inr b := by simpa using hW.2.1 (r.symm (Sum.inr b))
  differential_inl a a' := by simpa using hW.2.2.2.2.1 (r.symm (Sum.inl a)) (r.symm (Sum.inl a'))
  differential_inr b b' := by simpa using hW.2.2.2.2.1 (r.symm (Sum.inr b)) (r.symm (Sum.inr b'))
  differential_inl_inr a b := by
    simpa using hW.2.2.2.2.1 (r.symm (Sum.inl a)) (r.symm (Sum.inr b))
  differential_inr_inl b a := by
    simpa using hW.2.2.2.2.1 (r.symm (Sum.inr b)) (r.symm (Sum.inl a))

variable (hW : IsUnionSpace G W₁ W₂ W r)

include hW

omit [IsEmpty G.S] in
/-- The coordinates of a cycle on each piece are cycles. -/
theorem mem_cycles_pieces {q : ℕ} (a : cycles W q) :
    (fun s => a.1 (r.symm (Sum.inl s))) ∈ cycles W₁ q ∧
      (fun s => a.1 (r.symm (Sum.inr s))) ∈ cycles W₂ q := by
  have hD : ∀ t, ∑ u, a.1 (r.symm u) * W.differential (r.symm u) t = 0 := fun t => by
    rw [r.symm.sum_comp (fun u => a.1 u * W.differential u t), ← differentialA_apply, a.2.2]
    rfl
  refine ⟨⟨fun s hs => a.2.1 _ fun h => hs (((sumSpace hW).deg_inl s).symm.trans h),
      funext fun s => ?_⟩,
    ⟨fun s hs => a.2.1 _ fun h => hs (((sumSpace hW).deg_inr s).symm.trans h),
      funext fun s => ?_⟩⟩
  · have h := hD (r.symm (Sum.inl s))
    rw [Fintype.sum_sum_type] at h
    simpa [differentialA_apply, show ∀ u, W.differential (r.symm (Sum.inl u)) (r.symm (Sum.inl s)) =
      W₁.differential u s from fun u => (sumSpace hW).differential_inl u s,
      show ∀ u, W.differential (r.symm (Sum.inr u)) (r.symm (Sum.inl s)) = 0 from
        fun u => (sumSpace hW).differential_inr_inl u s] using h
  · have h := hD (r.symm (Sum.inr s))
    rw [Fintype.sum_sum_type] at h
    simpa [differentialA_apply, show ∀ u, W.differential (r.symm (Sum.inr u)) (r.symm (Sum.inr s)) =
      W₂.differential u s from fun u => (sumSpace hW).differential_inr u s,
      show ∀ u, W.differential (r.symm (Sum.inl u)) (r.symm (Sum.inr s)) = 0 from
        fun u => (sumSpace hW).differential_inl_inr u s] using h

/-- **The class of a cycle of the sum is the pair of those of its parts.** -/
theorem classEquiv_cycleForm {q : ℕ} (a : cycles W q) :
    classEquiv G q (P.classA q (cycleForm W q a)) =
      (P₁.classA q (cycleForm W₁ q ⟨_, (mem_cycles_pieces hW a).1⟩),
        P₂.classA q (cycleForm W₂ q ⟨_, (mem_cycles_pieces hW a).2⟩)) := by
  have key : ∀ (A : PolarisedManifold n) (f : A.M → P.M) (x : A.M)
      (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
      Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f (cycleForm W q a).1.1 x v =
        ∑ t, a.1 t * wedgeValue [⟨W.deg t,
          Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f (W.chi t).1 x⟩] v := fun A f x v => by
    exact (Manifold.pullback_apply _ _ _ _).trans <|
      (formA_apply W q a.1 _ _).trans (sum_wedgeValue_map f a.1 a.2.1 (fun _ => rfl) x v)
  refine classEquiv_classA G _ _ _ (funext fun x => ContinuousAlternatingMap.ext fun v => ?_)
    (funext fun x => ContinuousAlternatingMap.ext fun v => ?_)
  · refine (formA_apply W₁ q _ x v).trans (Eq.trans ?_ (key P₁ _ x v).symm)
    rw [← r.symm.sum_comp (fun t => a.1 t * _), Fintype.sum_sum_type]
    simp only [(hW.2.2.1 _).1 x, Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr]
    refine (add_zero _).symm.trans (congrArg₂ (· + ·) rfl
      (Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _ (wedgeValue_zero v)).symm)
  · refine (formA_apply W₂ q _ x v).trans (Eq.trans ?_ (key P₂ _ x v).symm)
    rw [← r.symm.sum_comp (fun t => a.1 t * _), Fintype.sum_sum_type]
    simp only [(hW.2.2.1 _).2 x, Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr]
    refine (zero_add _).symm.trans (congrArg₂ (· + ·)
      (Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _ (wedgeValue_zero v)).symm rfl)

variable {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {gf : GaugeFixing P}
  {c₁ : ResidualBases gf₁} {c₂ : ResidualBases gf₂} {c : ResidualBases gf}

/-- The coordinates of the union of two pairs of bases. -/
def basesEquiv (e : ∀ p, Fin (c₁.rank p) ⊕ Fin (c₂.rank p) ≃ Fin (c.rank p)) :
    (ResidualSpace.ofBases c).Res ≃
      (ResidualSpace.ofBases c₁).Res ⊕ (ResidualSpace.ofBases c₂).Res :=
  (Equiv.sigmaCongrRight fun p => (e p).symm).trans (Equiv.sigmaSumDistrib _ _)

/-- The sum of two families of rows. -/
def sumMatrix (r : W.Res ≃ W₁.Res ⊕ W₂.Res)
    (e : ∀ p, Fin (c₁.rank p) ⊕ Fin (c₂.rank p) ≃ Fin (c.rank p))
    (M₁ : Bool → (ResidualSpace.ofBases c₁).Res → W₁.Res → ℝ)
    (M₂ : Bool → (ResidualSpace.ofBases c₂).Res → W₂.Res → ℝ) (k : Bool)
    (t : (ResidualSpace.ofBases c).Res) (u : W.Res) : ℝ :=
  Sum.elim (fun t₁ => Sum.elim (M₁ k t₁) (fun _ => 0) (r u))
    (fun t₂ => Sum.elim (fun _ => 0) (M₂ k t₂) (r u)) (basesEquiv e t)

variable (e : ∀ p, Fin (c₁.rank p) ⊕ Fin (c₂.rank p) ≃ Fin (c.rank p))
  (hc : ∀ p x, c.basisA p (e p x) = unionBasis G (c₁.basisA p) (c₂.basisA p) x)
  {M₁ : Bool → (ResidualSpace.ofBases c₁).Res → W₁.Res → ℝ}
  {M₂ : Bool → (ResidualSpace.ofBases c₂).Res → W₂.Res → ℝ}
  (hM₁ : IsResidualReduction W₁ (ResidualSpace.ofBases c₁) M₁)
  (hM₂ : IsResidualReduction W₂ (ResidualSpace.ofBases c₂) M₂)

include hc hM₁ hM₂

omit hc hM₁ hM₂ hW [IsEmpty G.S] in
/-- A row of the sum from the first family. -/
theorem sumMatrix_inl (k : Bool) (p : Fin (n + 2)) (j : Fin (c₁.rank p)) (u : W.Res) :
    sumMatrix r e M₁ M₂ k ⟨p, e p (Sum.inl j)⟩ u =
      Sum.elim (M₁ k ⟨p, j⟩) (fun _ => 0) (r u) := by
  have h : basesEquiv e ⟨p, e p (Sum.inl j)⟩ = Sum.inl ⟨p, j⟩ := by
    change Equiv.sigmaSumDistrib _ _ (Sigma.mk (β := fun q => Fin (c₁.rank q) ⊕ Fin (c₂.rank q))
      p ((e p).symm (e p (Sum.inl j)))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  unfold sumMatrix
  rw [h]
  rfl

omit hc hM₁ hM₂ hW [IsEmpty G.S] in
/-- A row of the sum from the second family. -/
theorem sumMatrix_inr (k : Bool) (p : Fin (n + 2)) (j : Fin (c₂.rank p)) (u : W.Res) :
    sumMatrix r e M₁ M₂ k ⟨p, e p (Sum.inr j)⟩ u =
      Sum.elim (fun _ => 0) (M₂ k ⟨p, j⟩) (r u) := by
  have h : basesEquiv e ⟨p, e p (Sum.inr j)⟩ = Sum.inr ⟨p, j⟩ := by
    change Equiv.sigmaSumDistrib _ _ (Sigma.mk (β := fun q => Fin (c₁.rank q) ⊕ Fin (c₂.rank q))
      p ((e p).symm (e p (Sum.inr j)))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  unfold sumMatrix
  rw [h]
  rfl

/-- The class of a cycle in the union of the bases. -/
theorem classA_cycleForm_eq_sum_sumMatrix (p : Fin (n + 2)) (a : cycles W p) :
    P.classA p (cycleForm W p a) =
      ∑ j, (∑ u, a.1 u * sumMatrix r e M₁ M₂ false ⟨p, j⟩ u) • c.basisA p j := by
  refine (classEquiv G p).injective ?_
  rw [classEquiv_cycleForm hW, classA_cycleForm_eq_sum hM₁, classA_cycleForm_eq_sum hM₂,
    ← (e p).sum_comp, map_sum, Fintype.sum_sum_type]
  have hL : ∀ j, (∑ u, a.1 u * sumMatrix r e M₁ M₂ false ⟨p, e p (Sum.inl j)⟩ u) =
      projection M₁ (fun s => a.1 (r.symm (Sum.inl s))) ⟨p, j⟩ := fun j => by
    rw [← r.symm.sum_comp, Fintype.sum_sum_type]
    refine Eq.trans ?_ (projection_apply _ _).symm
    simp only [sumMatrix_inl, Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr, mul_zero,
      Finset.sum_const_zero, add_zero]
  have hR : ∀ j, (∑ u, a.1 u * sumMatrix r e M₁ M₂ false ⟨p, e p (Sum.inr j)⟩ u) =
      projection M₂ (fun s => a.1 (r.symm (Sum.inr s))) ⟨p, j⟩ := fun j => by
    rw [← r.symm.sum_comp, Fintype.sum_sum_type]
    refine Eq.trans ?_ (projection_apply _ _).symm
    simp only [sumMatrix_inr, Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr, mul_zero,
      Finset.sum_const_zero, zero_add]
  simp only [map_smul, hL, hR, hc, classEquiv_unionBasis_inl, classEquiv_unionBasis_inr]
  refine Prod.ext ?_ ?_ <;> simp [Prod.fst_sum, Prod.snd_sum]

/-- A row of the sum is a cycle in the class of the basis. -/
theorem classA_sumMatrix
    (hdeg : ∀ k (t : (ResidualSpace.ofBases c).Res) u,
      W.deg u ≠ (ResidualSpace.ofBases c).deg t → sumMatrix r e M₁ M₂ k t u = 0)
    (hker : ∀ k (t : (ResidualSpace.ofBases c).Res),
      (bif k then differentialA W (sumMatrix r e M₁ M₂ k t)
        else differentialB W (sumMatrix r e M₁ M₂ k t)) = 0)
    (t : Σ p : Fin (n + 2), Fin (c.rank p)) :
    ∃ h : sumMatrix r e M₁ M₂ true t ∈ cycles W t.1,
      P.classA t.1 (cycleForm W t.1 ⟨_, h⟩) = c.basisA t.1 t.2 := by
  obtain ⟨p, j⟩ := t
  refine ⟨⟨hdeg true ⟨p, j⟩, hker true ⟨p, j⟩⟩, ?_⟩
  obtain ⟨j, rfl⟩ := (e p).surjective j
  rw [hc]
  refine (classEquiv G p).injective ((classEquiv_cycleForm hW _).trans ?_)
  rcases j with i | i
  · obtain ⟨h, hi⟩ := classA_reduction_row hM₁ p i
    refine (Prod.ext ?_ ?_).trans (classEquiv_unionBasis_inl G _ _ i).symm
    · refine Eq.trans ?_ hi
      exact congrArg (fun z : cycles W₁ p => P₁.classA p (cycleForm W₁ p z))
        (Subtype.ext (funext fun s => (sumMatrix_inl e true p i _).trans (by simp)))
    · refine (congrArg (fun z : cycles W₂ p => P₂.classA p (cycleForm W₂ p z))
        (show _ = (0 : cycles W₂ p) from Subtype.ext (funext fun s => ?_))).trans (by simp)
      exact (sumMatrix_inl e true p i _).trans (by simp)
  · obtain ⟨h, hi⟩ := classA_reduction_row hM₂ p i
    refine (Prod.ext ?_ ?_).trans (classEquiv_unionBasis_inr G _ _ i).symm
    · refine (congrArg (fun z : cycles W₁ p => P₁.classA p (cycleForm W₁ p z))
        (show _ = (0 : cycles W₁ p) from Subtype.ext (funext fun s => ?_))).trans (by simp)
      exact (sumMatrix_inr e true p i _).trans (by simp)
    · refine Eq.trans ?_ hi
      exact congrArg (fun z : cycles W₂ p => P₂.classA p (cycleForm W₂ p z))
        (Subtype.ext (funext fun s => (sumMatrix_inr e true p i _).trans (by simp)))

/-- **Two reductions to cohomological fields add.** -/
theorem isResidualReduction_sumMatrix :
    IsResidualReduction W (ResidualSpace.ofBases c) (sumMatrix r e M₁ M₂) := by
  have hdeg : ∀ k (t : (ResidualSpace.ofBases c).Res) u,
      W.deg u ≠ (ResidualSpace.ofBases c).deg t → sumMatrix r e M₁ M₂ k t u = 0 := by
    rintro k ⟨p, j⟩ u hu
    obtain ⟨j, rfl⟩ := (e p).surjective j
    obtain ⟨u, rfl⟩ := r.symm.surjective u
    rcases j with i | i <;> rcases u with s | s <;>
      simp only [sumMatrix_inl, sumMatrix_inr, Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr]
    · exact hM₁.1 k ⟨p, i⟩ s fun h => hu (((sumSpace hW).deg_inl s).trans h)
    · exact hM₂.1 k ⟨p, i⟩ s fun h => hu (((sumSpace hW).deg_inr s).trans h)
  have hker : ∀ k (t : (ResidualSpace.ofBases c).Res),
      (bif k then differentialA W (sumMatrix r e M₁ M₂ k t)
        else differentialB W (sumMatrix r e M₁ M₂ k t)) = 0 := by
    intro k t
    funext u
    obtain ⟨t, rfl⟩ := (basesEquiv e).symm.surjective t
    obtain ⟨u, rfl⟩ := r.symm.surjective u
    have h₁ : ∀ i s, (bif k then differentialA W₁ (M₁ k i) else differentialB W₁ (M₁ k i)) s = 0 :=
      fun i s => congrFun (differential_image hM₁ (fun _ _ => rfl) k i) s
    have h₂ : ∀ i s, (bif k then differentialA W₂ (M₂ k i) else differentialB W₂ (M₂ k i)) s = 0 :=
      fun i s => congrFun (differential_image hM₂ (fun _ _ => rfl) k i) s
    have d₁ := (sumSpace hW).differential_inl
    have d₂ := (sumSpace hW).differential_inr
    have d₁₂ := (sumSpace hW).differential_inl_inr
    have d₂₁ := (sumSpace hW).differential_inr_inl
    simp only [sumSpace] at d₁ d₂ d₁₂ d₂₁
    cases k <;>
      simp only [cond_true, cond_false, differentialA_apply, differentialB_apply] at h₁ h₂ ⊢ <;>
      rw [← r.symm.sum_comp, Fintype.sum_sum_type] <;>
      rcases t with t | t <;> rcases u with s | s <;>
      simp [sumMatrix, d₁, d₂, d₁₂, d₂₁, h₁, h₂]
  have hbasis := classA_sumMatrix hW e hc hM₁ hM₂ hdeg hker
  choose hcyc hclass using hbasis
  refine ⟨hdeg, fun t t' => ?_, fun t s => ?_, fun t s => ?_,
    fun q v β' β hv hval => classA_combination W c (fun t => ⟨_, hcyc t⟩) hclass v hv hval,
    fun q v β' β hv hval => ?_⟩
  · obtain ⟨t, rfl⟩ := (basesEquiv e).symm.surjective t
    obtain ⟨t', rfl⟩ := (basesEquiv e).symm.surjective t'
    rw [← r.symm.sum_comp, Fintype.sum_sum_type]
    rcases t with t | t <;> rcases t' with t' | t' <;>
      simp [sumMatrix, hM₁.2.1, hM₂.2.1]
  · refine Eq.trans ?_ (Finset.sum_eq_zero fun _ _ => zero_mul _).symm
    exact (differentialA_apply _ _ _).symm.trans (congrFun (hker true t) s)
  · refine Eq.trans ?_ (Finset.sum_eq_zero fun _ _ => zero_mul _).symm
    have h := congrFun (hker false t) s
    rw [cond_false, differentialB_apply] at h
    exact (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans h
  · refine classB_combination c (fun t => cocycleForm W t.1 (sumMatrix r e M₁ M₂ false t)
      (hdeg false t) (hker false t)) (fun t => classB_cocycleForm W _ (Nat.lt_succ_iff.1 t.1.2) _
      _ _ _ fun a => ?_) v hv fun x w => ⟨(hval x w).1, ?_⟩
    · obtain ⟨p, i⟩ := t
      rw [classA_cycleForm_eq_sum_sumMatrix hW e hc hM₁ hM₂ p a, map_sum, Finset.sum_eq_single i]
      · rw [map_smul, ← gf.classA_repA _ (c.basisA p i), ← gf.classB_repB _ (c.basisB p i),
          classPairing_apply, c.duality, if_pos rfl, smul_eq_mul, mul_one]
      · intro j _ hj
        rw [map_smul, ← gf.classA_repA _ (c.basisA p j), ← gf.classB_repB _ (c.basisB p i),
          classPairing_apply, c.duality, if_neg hj.symm, smul_zero]
      · simp
    · rw [(hval x w).2]
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases h : n + 1 - (t.1 : ℕ) = q
      · subst h
        refine Eq.trans ?_ (congrArg (v t * ·) (wedgeValue_singleton_apply _ w).symm)
        refine Eq.trans ?_ (congrArg (v t * ·) (formB_apply W _ _ x w).symm)
        simp only [Finset.mul_sum, mul_assoc]
      · simp [hv t h]

end QuantisationTheory.BVBFV.Union

namespace QuantisationTheory.BVBFV.Union

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P} [IsEmpty G.S]
  {W₁ : ResidualSpace P₁} {W₂ : ResidualSpace P₂} {W : ResidualSpace P}
  {r : W.Res ≃ W₁.Res ⊕ W₂.Res} {ι : Type} [Fintype ι]

/-- **The torsion factor of a disjoint union is the product**, if the torsion of the union exists
in all bases. -/
theorem isTorsionFactor_union
    (htorsion : ∀ (k : ℕ → ℕ) (h : ∀ p, Basis (Fin (k p)) ℝ (P.cohomologyA p)),
      ∃ t, IsRelativeTorsion P h t)
    (hW : IsUnionSpace G W₁ W₂ W r) {κ₁ κ₂ : LaurentSeries ℂ}
    (h₁ : W₁.IsTorsionFactor ι κ₁) (h₂ : W₂.IsTorsionFactor ι κ₂) :
    W.IsTorsionFactor ι (κ₁ * κ₂) := by
  obtain ⟨gf₁, c₁, M₁, Ψ₁, τ₁, hM₁, hF₁, hτ₁⟩ := h₁
  obtain ⟨gf₂, c₂, M₂, Ψ₂, τ₂, hM₂, hF₂, hτ₂⟩ := h₂
  obtain ⟨gf⟩ := nonempty_gaugeFixing (P := P)
  choose basisB hdual using fun p : Fin (n + 2) => exists_dualBasis gf p
    ((unionBasis G (c₁.basisA p) (c₂.basisA p)).reindex finSumFinEquiv)
  let c : ResidualBases gf :=
    { rank := fun p => c₁.rank p + c₂.rank p
      basisA := fun p => (unionBasis G (c₁.basisA p) (c₂.basisA p)).reindex finSumFinEquiv
      basisB := basisB
      duality := hdual }
  let e : ∀ p, Fin (c₁.rank p) ⊕ Fin (c₂.rank p) ≃ Fin (c.rank p) := fun p => finSumFinEquiv
  have hc : ∀ p x, c.basisA p (e p x) = unionBasis G (c₁.basisA p) (c₂.basisA p) x :=
    fun p x => by simp [c, e]
  have hM := isResidualReduction_sumMatrix hW e hc hM₁ hM₂
  obtain ⟨Ψ₀, τ, hF⟩ := exists_isFibreIntegral_exp (ι := ι) hM
  refine ⟨gf, c, sumMatrix r e M₁ M₂, Ψ₀, τ, hM, hF, ?_⟩
  obtain ⟨S₁⟩ := exists_splitting hM₁
  obtain ⟨S₂⟩ := exists_splitting hM₂
  have := S₁.fintypeIndex
  have := S₂.fintypeIndex
  have hS₁ := isStandardFrame ι hM₁ (fun _ _ => rfl) S₁
    (Fintype.equivFin (Bool × ι × S₁.Index)).symm
  have hS₂ := isStandardFrame ι hM₂ (fun _ _ => rfl) S₂
    (Fintype.equivFin (Bool × ι × S₂.Index)).symm
  let Ψ : Bool × ι × (ResidualSpace.ofBases c).Res ≃
      (Bool × ι × (ResidualSpace.ofBases c₁).Res) ⊕ (Bool × ι × (ResidualSpace.ofBases c₂).Res) :=
    ((Equiv.refl Bool).prodCongr (((Equiv.refl ι).prodCongr (basesEquiv e)).trans
      (Equiv.prodSumDistrib _ _ _))).trans (Equiv.prodSumDistrib _ _ _)
  rw [(sumSpace hW).fibreConstant_eq_mul hS₁ hS₂ Ψ ?_ ?_ hF hF₁ hF₂, mul_mul_mul_comm]
  · exact isTorsionFactor_mul G htorsion e hc hτ₁ hτ₂
  · rintro ⟨k, i, t⟩
    obtain ⟨t, rfl⟩ := (basesEquiv e).symm.surjective t
    rcases t with ⟨p, j⟩ | ⟨p, j⟩ <;> cases k <;>
      simp [Ψ, Equiv.prodSumDistrib, coordinateDegree] <;> rfl
  · funext x y
    obtain ⟨k, i, t⟩ := x
    obtain ⟨y, rfl⟩ := (sumSpace hW).coordinates.surjective y
    obtain ⟨t, rfl⟩ := (basesEquiv e).symm.surjective t
    rcases t with t | t <;> rcases y with ⟨k', i', u⟩ | ⟨k', i', u⟩ <;>
      simp [Ψ, Equiv.prodSumDistrib, SumSpace.rows, SumSpace.extendLeft, SumSpace.extendRight,
        SumSpace.coordinates, sumSpace, componentMatrix, sumMatrix]

end QuantisationTheory.BVBFV.Union
