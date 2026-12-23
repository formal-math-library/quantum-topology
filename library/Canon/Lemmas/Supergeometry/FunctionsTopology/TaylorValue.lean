/-
Homomorphisms of smooth functions on an open set into an exterior algebra are finite Taylor sums.
-/
import Canon.Lemmas.Analysis.DefiningQuotient
import Canon.Lemmas.Manifold.SuperPoint.Grassmann
import Canon.Lemmas.Supergeometry.FunctionsSheaf.NilpotentTaylor
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Taylor sums on open sets, word by word

A Taylor sum in nilpotent increments is a sum over words of a derivative along coordinate vectors
times a product of increments.  A homomorphism of the smooth functions on an open set of `ℝ^p`
into an exterior algebra whose body is the evaluation at a point is such a sum.

## Main results

* `NilpotentTaylor.taylorTerm_eq_sum`: the terms, word by word.
* `NilpotentTaylor.apply_eq_sum`: the formula on an open set.
-/

open TopologicalSpace Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace NilpotentTaylor

variable {p q : ℕ}

/-- The product of the increments over a word, the last letter first. -/
def wordProd {A : Type*} [Ring A] (ν : Fin p → A) {k : ℕ} (w : Fin k → Fin p) : A :=
  (List.ofFn fun j => ν (w j)).reverse.prod

/-- A homomorphism respects the products over words. -/
theorem map_wordProd {A B F : Type*} [Ring A] [Ring B] [FunLike F A B] [MonoidHomClass F A B]
    (g : F) (ν : Fin p → A) {k : ℕ} (w : Fin k → Fin p) :
    g (wordProd ν w) = wordProd (fun i => g (ν i)) w := by
  rw [wordProd, map_list_prod, List.map_reverse, List.map_ofFn]
  rfl

/-- A Taylor term is a sum over words. -/
theorem taylorTerm_eq_sum {A : Type*} [Ring A] [Algebra ℝ A] (ν : Fin p → A) (k : ℕ)
    {f : EuclideanSpace ℝ (Fin p) → ℝ} (hf : ContDiff ℝ ∞ f) (x : EuclideanSpace ℝ (Fin p)) :
    taylorTerm ν k f x = ∑ w : Fin k → Fin p,
      iteratedFDeriv ℝ k f x (fun j => axis (w j)) • wordProd ν w := by
  induction k generalizing f with
  | zero =>
    rw [Fintype.sum_unique, iteratedFDeriv_zero_apply, taylorTerm, Algebra.algebraMap_eq_smul_one]
    simp [wordProd]
  | succ k ih =>
    rw [taylorTerm, ← (Fin.snocEquiv fun _ : Fin (k + 1) => Fin p).sum_comp,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ih (contDiff_partialDeriv i hf), Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hw : wordProd ν (Fin.snoc w i) = ν i * wordProd ν w := by
      rw [wordProd, wordProd, List.ofFn_succ', List.concat_eq_append, List.reverse_append,
        List.reverse_singleton, List.singleton_append, List.prod_cons]
      simp
    have hd : iteratedFDeriv ℝ k (partialDeriv i f) x (fun j => axis (w j)) =
        iteratedFDeriv ℝ (k + 1) f x
          (fun j => axis ((Fin.snoc w i : Fin (k + 1) → Fin p) j)) := by
      have e : (fun j => axis ((Fin.snoc w i : Fin (k + 1) → Fin p) j)) =
          Fin.snoc (fun j => axis (w j)) (axis i) := by
        funext j
        refine Fin.lastCases ?_ (fun l => ?_) j <;> simp
      rw [e, iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]
      show iteratedFDeriv ℝ k (ContinuousLinearMap.apply ℝ ℝ (axis i) ∘ fun y => fderiv ℝ f y) x _ =
        _
      rw [(ContinuousLinearMap.apply ℝ ℝ (axis i)).iteratedFDeriv_comp_left
        (hf.fderiv_right (m := ∞) (by simp)).contDiffAt (by exact_mod_cast le_top)]
      rfl
    rw [mul_smul_comm, hd, ← hw]
    rfl

variable {W : Opens (EuclideanSpace ℝ (Fin p))}

/-- A smooth function on an open set, extended by zero. -/
abbrev extendZero (g : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin p)), W; 𝓘(ℝ), ℝ⟯) :
    EuclideanSpace ℝ (Fin p) → ℝ :=
  Function.extend Subtype.val g 0

theorem extendZero_apply (g : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin p)), W; 𝓘(ℝ), ℝ⟯) (x : W) :
    extendZero g x = g x :=
  Subtype.val_injective.extend_apply _ _ _

/-- A function that is smooth on an open set stays so when extended by zero. -/
theorem contDiffOn_extend {f : W → ℝ}
    (hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) 𝓘(ℝ) ∞ f) :
    ContDiffOn ℝ ∞ (Function.extend Subtype.val f (0 : EuclideanSpace ℝ (Fin p) → ℝ)) W := by
  intro x hx
  have e : (fun y : W => Function.extend Subtype.val f (0 : EuclideanSpace ℝ (Fin p) → ℝ) y) = f :=
    funext fun y => Subtype.val_injective.extend_apply _ _ _
  have h := hf ⟨x, hx⟩
  rw [← e] at h
  exact (contMDiffAt_subtype_iff.mp h).contDiffAt.contDiffWithinAt

/-- Restriction of smooth functions on the space to an open set. -/
def restrictToOpen (W : Opens (EuclideanSpace ℝ (Fin p))) :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin p)), EuclideanSpace ℝ (Fin p); ℝ⟯ →ₐ[ℝ]
      C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin p)), W; 𝓘(ℝ), ℝ⟯ where
  toFun f := ⟨fun x => f x, f.contMDiff.comp contMDiff_subtype_val⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The coordinates. -/
def coord (W : Opens (EuclideanSpace ℝ (Fin p))) (i : Fin p) :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin p)), W; 𝓘(ℝ), ℝ⟯ :=
  restrictToOpen W ⟨fun x => x i, (contDiff_piLp_apply 2).contMDiff⟩

variable (Φ : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin p)), W; 𝓘(ℝ), ℝ⟯ →ₐ[ℝ]
    ExteriorAlgebra ℝ (Fin q → ℝ)) (c : EuclideanSpace ℝ (Fin p)) (hc : c ∈ W)
  (hΦ : ∀ g, ExteriorAlgebra.algebraMapInv (Φ g) = g ⟨c, hc⟩)

include hΦ in
/-- A function vanishing near the point goes to zero. -/
theorem apply_eq_zero_of_eventuallyEq (g : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin p)), W; 𝓘(ℝ), ℝ⟯)
    (hg : extendZero g =ᶠ[𝓝 c] 0) : Φ g = 0 := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hg
  let χ : ContDiffBump c := ⟨r / 2, r, by linarith, by linarith⟩
  let g' : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin p)), W; 𝓘(ℝ), ℝ⟯ :=
    restrictToOpen W ⟨χ, χ.contDiff.contMDiff⟩
  have hu : IsUnit (Φ g') := by
    have h1 : g' ⟨c, hc⟩ = 1 :=
      χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le)
    have hn : IsNilpotent (Φ g' - 1) := by
      refine ⟨q + 1, ?_⟩
      have h := Submodule.pow_mem_pow
        (LinearMap.ker (ExteriorAlgebra.algebraMapInv (R := ℝ) (M := Fin q → ℝ)).toLinearMap)
        (x := Φ g' - 1) (by simp [hΦ, h1]) (q + 1)
      have hbot := ExteriorAlgebra.ker_algebraMapInv_pow_eq_bot (K := ℝ) (W := Fin q → ℝ)
      rw [Module.finrank_fin_fun] at hbot
      rwa [hbot, Submodule.mem_bot] at h
    simpa using IsNilpotent.isUnit_one_add hn
  have e : g * g' = 0 := by
    ext x
    show g x * χ (x : EuclideanSpace ℝ (Fin p)) = 0
    by_cases hx : (x : EuclideanSpace ℝ (Fin p)) ∈ Metric.ball c r
    · rw [← extendZero_apply, hball x hx, Pi.zero_apply, zero_mul]
    · rw [χ.zero_of_le_dist (not_lt.mp hx), mul_zero]
  have h0 : Φ g * Φ g' = 0 := by rw [← map_mul, e, map_zero]
  exact hu.mul_left_eq_zero.mp h0

include hΦ in
/-- **The finite Taylor sum on an open set.** -/
theorem apply_eq_sum (g : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin p)), W; 𝓘(ℝ), ℝ⟯) :
    Φ g = ∑ m ∈ Finset.range (q + 1), ∑ w : Fin m → Fin p,
      ((m.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ m (extendZero g) c (fun j => axis (w j))) •
        wordProd (fun i => Φ (coord W i) - algebraMap ℝ _ (c i)) w := by
  obtain ⟨G, hG, heq⟩ := DefiningQuotient.exists_contDiff_eventuallyEq W.isOpen hc
    (contDiffOn_extend g.contMDiff)
  let G' : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin p)), EuclideanSpace ℝ (Fin p); ℝ⟯ := ⟨G, hG.contMDiff⟩
  have hg : Φ g = Φ (restrictToOpen W G') := by
    rw [← sub_eq_zero, ← map_sub]
    refine apply_eq_zero_of_eventuallyEq Φ c hc hΦ _ ?_
    filter_upwards [heq, W.isOpen.mem_nhds hc] with y hy hyW
    rw [show y = ((⟨y, hyW⟩ : W) : EuclideanSpace ℝ (Fin p)) from rfl, extendZero_apply]
    show g ⟨y, hyW⟩ - G y = 0
    rw [hy, sub_eq_zero]
    exact (extendZero_apply g ⟨y, hyW⟩).symm
  have hN := ExteriorAlgebra.ker_algebraMapInv_pow_eq_bot (K := ℝ) (W := Fin q → ℝ)
  rw [Module.finrank_fin_fun] at hN
  have hν : increment (Φ.comp (restrictToOpen W)) c =
      fun i => Φ (coord W i) - algebraMap ℝ _ (c i) := by
    funext i
    rw [← AlgHom.commutes Φ (c i), ← map_sub]
    rfl
  rw [hg, show Φ (restrictToOpen W G') = (Φ.comp (restrictToOpen W)) G' from rfl,
    eq_taylorSum hN (Φ.comp (restrictToOpen W)) (z := c) (fun f => hΦ _) G', taylorSum, hν]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [show (G' : EuclideanSpace ℝ (Fin p) → ℝ) = G from rfl, taylorTerm_eq_sum _ m hG,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [smul_smul, (heq.iteratedFDeriv ℝ m).eq_of_nhds]

end NilpotentTaylor

end
