/-
The norm of a real class and bounded cochains.
-/
import Canon.Lemmas.SingularHomology.Bounded.Cochain
import Canon.Lemmas.SingularHomology.RelativeChainClass
import Canon.TopManifold.SimplicialVolume
import Mathlib.Analysis.Convex.Cone.Extension

/-!
# The norm of a real class and bounded cochains

If every bounded cocycle that vanishes on the simplices in `B` takes the value zero on the
relative cycles, then the integral classes modulo `B`, read with real coefficients, have norm
zero.

Route: Hahn–Banach for the relative norm on the real chains.

## Main results

* `SingularSubdivision.gromovNorm_changeCoeff_eq_zero`: the vanishing.
-/

noncomputable section

open AlgebraicTopology CategoryTheory Finsupp Opposite Simplicial Set

universe u

namespace SingularSubdivision

variable {X : Type u} [TopologicalSpace X] {B : Set X} {k : ℕ}

theorem relativeChainNorm_nonneg (c : (singularChainComplexB ℝ (univ : Set X)).X k) :
    0 ≤ relativeChainNorm univ B k c := by
  classical
  exact Finset.sum_nonneg fun σ _ => by dsimp only; split_ifs <;> positivity

theorem relativeChainNorm_smul (r : ℝ) (c : (singularChainComplexB ℝ (univ : Set X)).X k) :
    relativeChainNorm univ B k (r • c) = |r| * relativeChainNorm univ B k c := by
  classical
  unfold relativeChainNorm
  rw [map_smul, Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.mul_sum]
  refine Finsupp.sum_congr fun σ _ => ?_
  split_ifs
  · rw [mul_zero]
  · rw [smul_eq_mul, abs_mul]

theorem relativeChainNorm_add_le (c d : (singularChainComplexB ℝ (univ : Set X)).X k) :
    relativeChainNorm univ B k (c + d) ≤
      relativeChainNorm univ B k c + relativeChainNorm univ B k d := by
  classical
  unfold relativeChainNorm
  rw [map_add]
  set s := singularChainLinearEquivFinsupp ℝ (univ : Set X) k c
  set t := singularChainLinearEquivFinsupp ℝ (univ : Set X) k d
  rw [Finsupp.sum_of_support_subset _ (Finsupp.support_add (g₁ := s) (g₂ := t)) _
      (fun σ _ => by simp),
    Finsupp.sum_of_support_subset _ (Finset.subset_union_left (s₂ := t.support)) _
      (fun σ _ => by simp),
    Finsupp.sum_of_support_subset _ (Finset.subset_union_right (s₁ := s.support)) _
      (fun σ _ => by simp), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun σ _ => ?_
  split_ifs
  · rw [add_zero]
  · exact abs_add_le _ _

theorem relativeChainNorm_ofSimplex_le (σ : C(Splx k, X)) :
    relativeChainNorm univ B k (singularChainComplexB.ofSimplex ℝ k
      (corestrict σ univ fun _ => mem_univ _)) ≤ 1 := by
  classical
  unfold relativeChainNorm
  rw [singularChainLinearEquivFinsupp_ofSimplex, Finsupp.sum_single_index (by simp)]
  split_ifs <;> simp

/-- The chains that do not change a class modulo `B`: boundaries plus chains in `B`. -/
def negligibleChains (B : Set X) (k : ℕ) :
    Submodule ℝ ((singularChainComplexB ℝ (univ : Set X)).X k) :=
  LinearMap.range ((singularChainComplexB ℝ (univ : Set X)).d (k + 1) k).hom ⊔
    LinearMap.range ((inclusionChainMap ℝ univ B (subset_univ B)).f k).hom

theorem isCycle_and_cycleClass_add_of_mem_negligible
    {w : (singularChainComplexB ℝ (univ : Set X)).X k} (hw : w ∈ negligibleChains B k)
    {c : (singularChainComplexB ℝ (univ : Set X)).X k}
    (hc : IsCycleModulo ℝ univ B (subset_univ B) k c) :
    IsCycleModulo ℝ univ B (subset_univ B) k (c + w) ∧
      relativeHomology.ofChain ℝ univ B (subset_univ B) k (c + w) =
        relativeHomology.ofChain ℝ univ B (subset_univ B) k c := by
  obtain ⟨_, ⟨e, rfl⟩, _, ⟨b, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hw
  have h : ((toRelativeChainComplex ℝ univ B (subset_univ B)).f k).hom
      (c + (((singularChainComplexB ℝ (univ : Set X)).d (k + 1) k).hom e +
        ((inclusionChainMap ℝ univ B (subset_univ B)).f k).hom b)) =
      ((toRelativeChainComplex ℝ univ B (subset_univ B)).f k).hom c +
        ((relativeChainComplex ℝ univ B (subset_univ B)).d (k + 1) k).hom
          (((toRelativeChainComplex ℝ univ B (subset_univ B)).f (k + 1)).hom e) := by
    rw [map_add, map_add, toRelativeChainComplex_inclusionChainMap_apply, add_zero]
    exact congrArg _ (congrArg (fun f => f.hom e)
      ((toRelativeChainComplex ℝ univ B (subset_univ B)).comm (k + 1) k).symm)
  unfold IsCycleModulo relativeHomology.ofChain
  rw [h]
  exact ⟨hc.add ℝ k (isCycle_d ℝ k _),
    by rw [cycleClass_add ℝ k _ _ hc (isCycle_d ℝ k _), cycleClass_d, add_zero]⟩

/-- If bounded cocycles vanishing on `B` kill the relative cycles, integral classes have norm
zero with real coefficients. -/
theorem gromovNorm_changeCoeff_eq_zero
    (hvan : ∀ f : C(Splx (k + 1), X) → ℝ, IsBoundedRel B f →
      (∀ σ, cobdry X (k + 1) f σ = 0) → ∀ c : SChain X (k + 1),
        (∀ τ ∈ (sbdry X k c).support, range τ ⊆ B) → linearCombination ℤ f c = 0)
    (c₀ : (singularChainComplexB ℤ (univ : Set X)).X (k + 1))
    (hc₀ : IsCycleModulo ℤ univ B (subset_univ B) (k + 1) c₀) :
    relativeHomology.gromovNorm univ B (subset_univ B) (k + 1)
      (relativeHomology.ofChain ℝ univ B (subset_univ B) (k + 1)
        (singularChainComplexB.changeCoeff (Int.castRingHom ℝ) (univ : Set X) (k + 1) c₀)) = 0 := by
  classical
  set c := singularChainComplexB.changeCoeff (Int.castRingHom ℝ) (univ : Set X) (k + 1) c₀
    with hcdef
  have hc : IsCycleModulo ℝ univ B (subset_univ B) (k + 1) c := by
    have h := IsCycle.map_addMonoidHom
      (θ := fun n => relativeChainComplex.changeCoeff (Int.castRingHom ℝ) univ B
        (subset_univ B) n) (fun n x => relativeChainComplex.changeCoeff_d _ _ x) hc₀
    rw [relativeChainComplex.changeCoeff_toRelativeChainComplex] at h
    exact h
  -- relative cycles near zero in the class
  have hsmall : ∀ ε > 0, ∃ w ∈ negligibleChains B (k + 1),
      relativeChainNorm univ B (k + 1) (c + w) < ε := by
    by_contra hcon
    push Not at hcon
    obtain ⟨ε, hε, hcon⟩ := hcon
    set W := negligibleChains B (k + 1) with hW
    have hnot : c ∉ W := fun hmem => by
      have h := hcon (-c) (W.neg_mem hmem)
      have h0 := relativeChainNorm_smul (B := B) 0 c
      rw [zero_smul, abs_zero, zero_mul] at h0
      rw [add_neg_cancel, h0] at h
      exact absurd h (not_le.2 hε)
    let f₀ : (singularChainComplexB ℝ (univ : Set X)).X (k + 1) →ₗ.[ℝ] ℝ :=
      LinearPMap.supSpanSingleton ⟨W, 0⟩ c ε hnot
    obtain ⟨φ, hφf, hφ⟩ := exists_extension_of_le_sublinear f₀ (relativeChainNorm univ B (k + 1))
      (fun r hr x => by rw [relativeChainNorm_smul, abs_of_pos hr])
      relativeChainNorm_add_le fun x => by
        obtain ⟨w, hw, t, hwt⟩ := Submodule.mem_sup.1 x.2
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hwt.1
        have hx : f₀ x = r * ε := by
          have hxeq : x = ⟨w + r • c, Submodule.add_mem_sup hw
              (Submodule.smul_mem _ r (Submodule.mem_span_singleton_self c))⟩ :=
            Subtype.ext hwt.2.symm
          rw [hxeq, LinearPMap.supSpanSingleton_apply_mk]
          · simp
          · exact hw
        rw [hx, ← hwt.2]
        rcases le_or_gt r 0 with hr | hr
        · exact (mul_nonpos_of_nonpos_of_nonneg hr hε.le).trans (relativeChainNorm_nonneg _)
        have h := hcon (r⁻¹ • w) (W.smul_mem _ hw)
        rw [show w + r • c = r • (c + r⁻¹ • w) from by
          rw [smul_add, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]; exact add_comm w _,
          relativeChainNorm_smul, abs_of_pos hr]
        exact mul_le_mul_of_nonneg_left h hr.le
    have hφW : ∀ w ∈ W, φ w = 0 := fun w hw => by
      rw [hφf ⟨w, Submodule.mem_sup_left hw⟩]
      have h := LinearPMap.supSpanSingleton_apply_of_mem (⟨W, 0⟩ : _ →ₗ.[ℝ] ℝ) ε hnot
        ⟨w, Submodule.mem_sup_left hw⟩ hw
      exact h.trans (by simp)
    have hφc : φ c = ε := by
      rw [hφf ⟨c, Submodule.mem_sup_right (Submodule.mem_span_singleton_self c)⟩]
      exact LinearPMap.supSpanSingleton_apply_self _ ε hnot
    let simp' : ∀ n, C(Splx n, X) → (singularChainComplexB ℝ (univ : Set X)).X n := fun n σ =>
      singularChainComplexB.ofSimplex ℝ n (corestrict σ univ fun _ => mem_univ _)
    let f : C(Splx (k + 1), X) → ℝ := fun σ => φ (simp' _ σ)
    have hf : IsBoundedRel B f := by
      refine ⟨⟨1, fun σ => abs_le.2 ⟨?_, (hφ _).trans (relativeChainNorm_ofSimplex_le σ)⟩⟩,
        fun σ hσ => hφW _ (Submodule.mem_sup_right ⟨_, inclusionChainMap_ofSimplex ℝ univ B
          (subset_univ B) (k + 1) σ fun x => hσ ⟨x, rfl⟩⟩)⟩
      have h := hφ ((-1 : ℝ) • simp' _ σ)
      rw [map_smul, relativeChainNorm_smul, abs_neg, abs_one, one_mul, smul_eq_mul] at h
      linarith [relativeChainNorm_ofSimplex_le (B := B) σ]
    have hcyc : ∀ σ, cobdry X (k + 1) f σ = 0 := fun σ => by
      have h := hφW _ (Submodule.mem_sup_left ⟨simp' _ σ, rfl⟩)
      rw [singularChainComplexB.d_ofSimplex, map_sum] at h
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
      rw [map_zsmul, zsmul_eq_mul]
      push_cast
      rfl
    have heval : ∀ x : (singularChainComplexB ℤ (univ : Set X)).X (k + 1),
        φ (singularChainComplexB.changeCoeff (Int.castRingHom ℝ) (univ : Set X) (k + 1) x) =
          linearCombination ℤ f (ofSubspaceChain (k + 1) x) := by
      intro x
      suffices h : φ.toAddMonoidHom.comp (singularChainComplexB.changeCoeff (Int.castRingHom ℝ)
          (univ : Set X) (k + 1)) =
          (linearCombination ℤ f).toAddMonoidHom.comp
            (ofSubspaceChain (k + 1) (A := (univ : Set X))).toAddMonoidHom from
        DFunLike.congr_fun h x
      refine singularChainComplexB.addMonoidHom_ext fun r s => ?_
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, LinearMap.toAddMonoidHom_coe,
        singularChainComplexB.changeCoeff_smul, singularChainComplexB.changeCoeff_ofSimplex,
        map_smul, ofSubspaceChain_ofSimplex, linearCombination_single, one_smul, smul_eq_mul]
      rw [zsmul_eq_mul]
      rfl
    have hbd : ∀ τ ∈ (sbdry X k (ofSubspaceChain (k + 1) c₀)).support, range τ ⊆ B := by
      have hk : ((singularChainComplexB ℤ (univ : Set X)).d (k + 1) k).hom c₀ ∈
          LinearMap.ker ((toRelativeChainComplex ℤ univ B (subset_univ B)).f k).hom := by
        rw [LinearMap.mem_ker]
        refine Eq.trans ?_ ((isCycle_succ_iff ℤ k _).1 hc₀)
        exact congrArg (fun f => f.hom c₀)
          ((toRelativeChainComplex ℤ univ B (subset_univ B)).comm (k + 1) k).symm
      rw [← range_inclusionChainMap_f] at hk
      obtain ⟨b, hb⟩ := hk
      intro τ hτ
      rw [← ofSubspaceChain_d, ← hb] at hτ
      exact range_subset_of_mem_support_inclusion b hτ
    have h0 := hvan f hf hcyc _ hbd
    rw [← heval, ← hcdef, hφc] at h0
    exact hε.ne' h0
  -- the infimum
  unfold relativeHomology.gromovNorm
  set S := {r | ∃ d : (singularChainComplexB ℝ (univ : Set X)).X (k + 1),
    IsCycleModulo ℝ univ B (subset_univ B) (k + 1) d ∧
    relativeHomology.ofChain ℝ univ B (subset_univ B) (k + 1) d =
      relativeHomology.ofChain ℝ univ B (subset_univ B) (k + 1) c ∧
    relativeChainNorm univ B (k + 1) d = r}
  have hnn : ∀ r ∈ S, 0 ≤ r := by
    rintro r ⟨d, -, -, rfl⟩
    exact relativeChainNorm_nonneg d
  refine le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (le_csInf ⟨_, c, hc, rfl, rfl⟩ hnn)
  obtain ⟨w, hw, hlt⟩ := hsmall ε hε
  obtain ⟨h1, h2⟩ := isCycle_and_cycleClass_add_of_mem_negligible hw hc
  rw [zero_add]
  exact (csInf_le ⟨0, hnn⟩ (show relativeChainNorm univ B (k + 1) (c + w) ∈ S from
    ⟨c + w, h1, h2, rfl⟩)).trans_lt hlt

end SingularSubdivision
