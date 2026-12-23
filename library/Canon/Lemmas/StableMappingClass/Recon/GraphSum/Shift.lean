/-
Classes `ψ` raise the indices of the sums over graphs.
-/
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.Coeff
import Canon.Lemmas.StableMappingClass.Recon.Semisimple.Translation

/-!
# Classes `ψ` raise the indices

The product of `ψ_j` with a sum over graphs is the sum with the power at the `j`-th point raised
by one.  So the sums vanish at powers above the dimension, and the recursion may be read with any
larger bound.

## Main results

* `GluingCalculus.psiClass_mul_graphCoeff`: the shift.
* `GluingCalculus.graphCoeff_eq_zero_of_le`: vanishing.
* `GluingCalculus.graphCoeff_succ_of_le`: the recursion with a larger bound.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {r : ℕ} {E : ℕ × Fin r → ℕ × Fin r → ℂ}
  {c : ∀ g n, (Fin n → ℕ × Fin r) → ComplexCohomology (M.space g n)}

/-- A class on the left of a cross product, times the first factor. -/
theorem pullFst_mul_pairClass {X Y : Type 1} [TopologicalSpace X] [TopologicalSpace Y]
    (u a : ComplexCohomology X) (b : ComplexCohomology Y) :
    ComplexCohomology.pullback (ContinuousMap.fst : C(X × Y, X)) u * pairClass a b =
      pairClass (u * a) b := by
  rw [pairClass, pairClass, ← mul_assoc, map_mul]

/-- A class on the left of a cross product, times the second factor. -/
theorem pullSnd_mul_pairClass {X Y : Type 1} [TopologicalSpace X] [TopologicalSpace Y]
    {a : ComplexCohomology X} (ha : IsEvenClass a) (u b : ComplexCohomology Y) :
    ComplexCohomology.pullback (ContinuousMap.snd : C(X × Y, Y)) u * pairClass a b =
      pairClass a (u * b) := by
  rw [pairClass, pairClass, ← mul_assoc, ← ((ha.pullback _).commute _).eq, mul_assoc, map_mul]

namespace GluingCalculus

variable (C : GluingCalculus M) (H : IntersectionFacts M) (hc : IsVertexClass c)
  {g n g₁ n₁ g₂ n₂ : ℕ}

include C

/-- `ψ` at a label of the first side. -/
theorem pullback_labelGlue_psiClass_inl (hg : g₁ + g₂ = g) (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n)
    (h₁ : 2 < 2 * g₁ + (n₁ + 1)) (h₂ : 2 < 2 * g₂ + (n₂ + 1)) (i : Fin n₁) :
    ComplexCohomology.pullback (labelGlue M hg e) (M.psiClass (e (.inl i))) =
      ComplexCohomology.pullback
        (ContinuousMap.fst : C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₁ (n₁ + 1)))
        (M.psiClass i.castSucc) := by
  have hn := card_labels e
  rw [labelGlue, ← singularCohomologyRingMap_map, C.relabel g n (by omega),
    ← C.glueSep_left g n g₁ n₁ g₂ n₂ hg hn h₁ h₂ i]
  refine congrArg _ (congrArg _ ?_)
  rw [Equiv.symm_apply_eq]
  simp [labelPerm]

/-- `ψ` at a label of the second side. -/
theorem pullback_labelGlue_psiClass_inr (hg : g₁ + g₂ = g) (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n)
    (h₁ : 2 < 2 * g₁ + (n₁ + 1)) (h₂ : 2 < 2 * g₂ + (n₂ + 1)) (i : Fin n₂) :
    ComplexCohomology.pullback (labelGlue M hg e) (M.psiClass (e (.inr i))) =
      ComplexCohomology.pullback
        (ContinuousMap.snd : C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₂ (n₂ + 1)))
        (M.psiClass i.castSucc) := by
  have hn := card_labels e
  rw [labelGlue, ← singularCohomologyRingMap_map, C.relabel g n (by omega),
    ← C.glueSep_right g n g₁ n₁ g₂ n₂ hg hn h₁ h₂ i]
  refine congrArg _ (congrArg _ ?_)
  rw [Equiv.symm_apply_eq]
  simp [labelPerm]

include H

/-- The projection formula at a separating node. -/
theorem psiClass_mul_labelPush (hg : g₁ + g₂ = g) (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n)
    (h₁ : 2 < 2 * g₁ + (n₁ + 1)) (h₂ : 2 < 2 * g₂ + (n₂ + 1)) (j : Fin n)
    (y : ComplexCohomology (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1))) :
    M.psiClass j * labelPush M hg e y =
      labelPush M hg e (ComplexCohomology.pullback (labelGlue M hg e) (M.psiClass j) * y) := by
  have hn := card_labels e
  exact IsPushforward.unique (H.eq_zero_of_integral_mul g n (by omega))
    (IsPushforward.projection_of_even (C.isPushforward_labelPush hg e h₁ h₂ y) even_two (M.psi j))
    (C.isPushforward_labelPush hg e h₁ h₂ _)

/-- The projection formula at a non-separating node. -/
theorem psiClass_mul_loopPush {g' : ℕ} (h : g' + 1 = g) (hs : 2 < 2 * g' + (n + 2)) (j : Fin n)
    (y : ComplexCohomology (M.space g' (n + 2))) :
    M.psiClass j * loopPush M h y = loopPush M h (M.psiClass j.castSucc.castSucc * y) := by
  rw [← C.glueNonsep g g' n h hs j]
  exact IsPushforward.unique (H.eq_zero_of_integral_mul g n (by omega))
    (IsPushforward.projection_of_even (C.isPushforward_loopPush h hs y) even_two (M.psi j))
    (C.isPushforward_loopPush h hs _)

include hc

/-- **`ψ` raises the power.** -/
theorem psiClass_mul_graphCoeff (hE : ∀ x y, E x y = E y x) : ∀ N g n, 2 < 2 * g + n →
    ∀ (j : Fin n) p, M.psiClass j * graphCoeff M E c N g n p =
      graphCoeff M E c N g n (Function.update p j ((p j).1 + 1, (p j).2)) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro g n h j p
  rcases N with _ | N
  · simp only [graphCoeff_zero]
    exact hc.psiClass_mul g n h j p
  rw [graphCoeff_succ, graphCoeff_succ, mul_smul_comm, boundaryPush, boundaryPush, mul_smul_comm,
    mul_add, Finset.mul_sum, Finset.mul_sum]
  refine congrArg _ (congrArg _ (congrArg₂ (· + ·) (Finset.sum_congr rfl fun s _ => ?_)
    (Finset.sum_congr rfl fun z _ => ?_)))
  · rw [splitPush_eq_labelPush, C.psiClass_mul_labelPush H s.genus_eq (splitLabel s) s.stable_fst
      s.stable_snd]
    refine congrArg _ ?_
    obtain ⟨i | i, rfl⟩ := (splitLabel s).surjective j
    · rw [C.pullback_labelGlue_psiClass_inl s.genus_eq _ s.stable_fst s.stable_snd, edgePair,
        edgePair, ← LinearMap.mulLeft_apply ℂ, map_pairSum]
      refine pairSum_congr _ _ fun x y => ?_
      rw [LinearMap.mulLeft_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [pullFst_mul_pairClass, ih _ (by omega) _ _ s.stable_fst]
      refine congrArg₂ pairClass (congrArg _ ?_) (congrArg _ ?_)
      · rw [Fin.snoc_castSucc, ← Fin.snoc_update]
        congr 1
        funext k
        simp [Function.update_apply]
      · congr 1
        funext k
        simp
    · rw [C.pullback_labelGlue_psiClass_inr s.genus_eq _ s.stable_fst s.stable_snd, edgePair,
        edgePair, ← LinearMap.mulLeft_apply ℂ, map_pairSum]
      refine pairSum_congr _ _ fun x y => ?_
      rw [LinearMap.mulLeft_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [pullSnd_mul_pairClass (C.isEvenClass_graphCoeff H hc hE _ s.stable_fst _),
        ih _ (by omega) _ _ s.stable_snd]
      refine congrArg₂ pairClass (congrArg _ ?_) (congrArg _ ?_)
      · congr 1
        funext k
        simp
      · rw [Fin.snoc_castSucc, ← Fin.snoc_update]
        congr 1
        funext k
        simp [Function.update_apply]
  · have hs : 2 < 2 * (z.1 : ℕ) + (n + 2) := by have := z.2; omega
    rw [C.psiClass_mul_loopPush H z.2 hs, edgeLoop, edgeLoop, ← LinearMap.mulLeft_apply ℂ,
      map_pairSum]
    refine congrArg _ (pairSum_congr _ _ fun x y => ?_)
    rw [LinearMap.mulLeft_apply, ih N (by omega) _ _ hs]
    simp only [Fin.snoc_castSucc, Fin.snoc_update]

/-- A power of `ψ`. -/
theorem psiClass_pow_mul_graphCoeff (hE : ∀ x y, E x y = E y x) (N : ℕ) (h : 2 < 2 * g + n)
    (j : Fin n) (p : Fin n → ℕ × Fin r) : ∀ k, M.psiClass j ^ k * graphCoeff M E c N g n p =
      graphCoeff M E c N g n (Function.update p j ((p j).1 + k, (p j).2))
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ', mul_assoc, psiClass_pow_mul_graphCoeff hE N h j p k,
      C.psiClass_mul_graphCoeff H hc hE N g n h]
    simp [add_assoc]

/-- **Powers above the dimension give zero.** -/
theorem graphCoeff_eq_zero_of_le (hE : ∀ x y, E x y = E y x) (N : ℕ) (h : 2 < 2 * g + n)
    (j : Fin n) (p : Fin n → ℕ × Fin r) (hp : 3 * g + n - 2 ≤ (p j).1) :
    graphCoeff M E c N g n p = 0 := by
  have e := C.psiClass_pow_mul_graphCoeff H hc hE N h j (Function.update p j (0, (p j).2)) (p j).1
  rw [H.eq_zero_of_isPureDegree h
    (IsPureDegree.pow (⟨M.psi j, rfl⟩ : IsPureDegree 2 (M.psiClass j)) _) (by omega),
    zero_mul] at e
  simpa using e.symm

/-- The contraction at a separating node with a larger bound. -/
theorem edgePair_eq_of_le (hE : ∀ x y, E x y = E y x) {K L : ℕ} (hKL : K ≤ L)
    (F : ℕ × Fin r → ℕ × Fin r → ℂ) (N : ℕ) (p : Fin n → ℕ × Fin r)
    (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n) (h₁ : 2 < 2 * g₁ + (n₁ + 1)) (h₂ : 2 < 2 * g₂ + (n₂ + 1))
    (hK₁ : 3 * g₁ + (n₁ + 1) - 2 ≤ K) (hK₂ : 3 * g₂ + (n₂ + 1) - 2 ≤ K) :
    edgePair M E c L F N p g₁ n₁ g₂ n₂ e = edgePair M E c K F N p g₁ n₁ g₂ n₂ e := by
  refine pairSum_eq_of_le K F hKL fun x y hxy => Finset.sum_eq_zero fun a _ => ?_
  rcases hxy with hx | hy
  · rw [C.graphCoeff_eq_zero_of_le H hc hE _ h₁ (Fin.last n₁) _ (by simpa using hK₁.trans hx),
      pairClass, map_zero, zero_mul]
  · rw [C.graphCoeff_eq_zero_of_le H hc hE (N - (a : ℕ)) h₂ (Fin.last n₂) _
      (by simpa using hK₂.trans hy), pairClass, map_zero, mul_zero]

/-- The contraction at a non-separating node with a larger bound. -/
theorem edgeLoop_eq_of_le (hE : ∀ x y, E x y = E y x) {K L : ℕ} (hKL : K ≤ L)
    (F : ℕ × Fin r → ℕ × Fin r → ℂ) (N : ℕ) (p : Fin n → ℕ × Fin r) {g' : ℕ}
    (hs : 2 < 2 * g' + (n + 2)) (hK : 3 * g' + (n + 2) - 2 ≤ K) :
    edgeLoop M E c L F N p g' = edgeLoop M E c K F N p g' := by
  refine pairSum_eq_of_le K F hKL fun x y hxy => ?_
  rcases hxy with hx | hy
  · exact C.graphCoeff_eq_zero_of_le H hc hE _ hs (Fin.last n).castSucc _
      (by simpa using hK.trans hx)
  · exact C.graphCoeff_eq_zero_of_le H hc hE _ hs (Fin.last (n + 1)) _
      (by simpa using hK.trans hy)

/-- **The recursion with a larger bound.** -/
theorem graphCoeff_succ_of_le (hE : ∀ x y, E x y = E y x) (N : ℕ) {K : ℕ} (h : 2 < 2 * g + n)
    (hK : 3 * g + n - 2 ≤ K) (p : Fin n → ℕ × Fin r) :
    ((N : ℂ) + 1) • graphCoeff M E c (N + 1) g n p = boundaryPush M g n
      (fun s => edgePair M E c K E N p s.genusFst s.legs.card s.genusSnd s.legsᶜ.card
        (splitLabel s))
      (fun z => edgeLoop M E c K E N p (z.1 : ℕ)) := by
  rw [graphCoeff_succ, smul_smul, mul_inv_cancel₀ (Nat.cast_add_one_ne_zero N), one_smul]
  refine congrArg₂ (boundaryPush M g n) (funext fun s => ?_) (funext fun z => ?_)
  · have := s.genus_eq
    have := s.card_add_card_compl
    have := s.stable_fst
    have := s.stable_snd
    exact (C.edgePair_eq_of_le H hc hE hK E N p _ s.stable_fst s.stable_snd (by omega)
      (by omega)).symm
  · have := z.2
    exact (C.edgeLoop_eq_of_le H hc hE hK E N p (by omega) (by omega)).symm

end GluingCalculus

end StableMappingClass.Recon
