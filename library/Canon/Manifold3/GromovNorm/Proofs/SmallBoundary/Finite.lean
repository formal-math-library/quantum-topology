/-
Finiteness of the simplicial volume with small boundary for toroidal boundary.
-/
import Canon.Lemmas.TopManifold.RelativeFundamentalClassExists
import Canon.Manifold3.GromovNorm.Proofs.SmallBoundary.TorusDoubling
import Canon.Manifold3.GromovNorm.Proofs.Straighten.RealChain
import Canon.Manifold3.ToroidalBoundary
import Canon.TopManifold.Basic
import Canon.TopManifold.SmallBoundaryVolume

/-!
# The simplicial volume with small boundary is finite for toroidal boundary

Let `c` be an integral fundamental cycle and `b` its boundary, a cycle in `∂M`.  A self-map `f`
of `∂M` doubles `b` up to the boundary of a chain `u` in `∂M`.  Adding
`∑ i < m, 2 ^ (-(i + 1)) f^i u` to `c` keeps the relative class, makes the norm of the boundary
at most `2 ^ (-m) ‖b‖` and the norm at most `‖c‖ + ‖u‖`.

Route: in place of the uniform boundary condition for amenable groups, the self-map
`(z, w) ↦ (z, w ^ 2)` of each boundary torus gives the chains explicitly.

## Main results

* `Manifold3.SmallBoundary.smallBoundaryVolume_ne_top`: finiteness for toroidal boundary.
-/

open AlgebraicTopology CategoryTheory Finsupp Set SingularSubdivision TopManifold
open Manifold3.Straighten

noncomputable section

universe u

namespace Manifold3.SmallBoundary

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {n : ℕ}

/-- The push-forward of a composition is the composition of the push-forwards. -/
theorem push_comp (g : C(Y, Z)) (f : C(X, Y)) (c : SChain X n) :
    push (g.comp f) n c = push g n (push f n c) := by
  suffices h : push (g.comp f) n = push g n ∘ₗ push f n from LinearMap.congr_fun h c
  refine schain_hom_ext fun σ => ?_
  simp only [LinearMap.comp_apply, push_single]
  rfl

/-- The iterates of a push-forward are push-forwards. -/
theorem exists_iterate_push_eq (f : C(X, X)) (i : ℕ) (c : SChain X n) :
    ∃ g : C(X, X), (push f n)^[i] c = push g n c := by
  induction i with
  | zero => exact ⟨ContinuousMap.id X, (push_id c).symm⟩
  | succ i ih =>
    obtain ⟨g, hg⟩ := ih
    exact ⟨f.comp g, by rw [Function.iterate_succ_apply', hg, push_comp]⟩

/-- A chain of simplices in a subset comes from a chain of the subset. -/
theorem exists_push_subtype_eq (B : Set X) (c : SChain X n) (hc : ∀ σ ∈ c.support, range σ ⊆ B) :
    ∃ b : SChain B n, push (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X)) n b = c := by
  rw [← LinearMap.mem_range, ← c.sum_single, Finsupp.sum]
  refine Submodule.sum_mem _ fun σ hσ => ?_
  let τ : C(Splx n, B) :=
    ⟨fun t => ⟨σ t, hc σ hσ (mem_range_self t)⟩, σ.continuous.subtype_mk _⟩
  exact ⟨single τ (c σ), push_single _ _ _⟩

variable {M : Type u} [TopologicalSpace M]

/-- The norm of the real chain of the image of a chain of maps is at most the sum of the absolute
values of its coefficients. -/
theorem relativeChainNorm_realChain_push_le (g : C(X, M)) (c : SChain X n) :
    relativeChainNorm univ ∅ n (realChain M n (push g n c)) ≤ c.sum fun _ a => |(a : ℝ)| := by
  classical
  conv_lhs => rw [← c.sum_single, Finsupp.sum, map_sum, map_sum]
  refine (Finset.le_sum_of_subadditive (fun x => relativeChainNorm univ ∅ n x)
    (by simp [relativeChainNorm]) relativeChainNorm_add_le _ _).trans ?_
  refine Finset.sum_le_sum fun σ _ => ?_
  dsimp only
  rw [← smul_single_one, map_zsmul, map_zsmul, push_single, ← Int.cast_smul_eq_zsmul ℝ,
    relativeChainNorm_smul, relativeChainNorm_realChain_single]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  split_ifs <;> norm_num

/-- The chain of the whole space and back is the identity. -/
theorem univChain_ofSubspaceChain (c : (singularChainComplexB ℤ (univ : Set M)).X n) :
    univChain M n (ofSubspaceChain n c) = c := by
  suffices h : univChain M n ∘ₗ ofSubspaceChain n = LinearMap.id from LinearMap.congr_fun h c
  refine singularChainComplexB.linearMap_ext ℤ fun s => ?_
  rw [LinearMap.comp_apply, ofSubspaceChain_ofSimplex, univChain_single]
  rfl

/-- The boundary of an integral cycle modulo `B` consists of simplices in `B`. -/
theorem range_subset_of_mem_support_sbdry {B : Set M}
    {c : (singularChainComplexB ℤ (univ : Set M)).X (n + 1)}
    (hc : IsCycleModulo ℤ univ B (subset_univ B) (n + 1) c) {τ : C(Splx n, M)}
    (hτ : τ ∈ (sbdry M n (ofSubspaceChain (n + 1) c)).support) : range τ ⊆ B := by
  have h : ((singularChainComplexB ℤ (univ : Set M)).d (n + 1) n).hom c ∈
      LinearMap.range ((inclusionChainMap ℤ univ B (subset_univ B)).f n).hom := by
    rw [range_inclusionChainMap_f, LinearMap.mem_ker]
    refine Eq.trans ?_ ((isCycle_succ_iff ℤ n _).1 hc)
    exact congrArg (fun f => f.hom c)
      ((toRelativeChainComplex ℤ univ B (subset_univ B)).comm (n + 1) n).symm
  obtain ⟨b, hb⟩ := h
  rw [← ofSubspaceChain_d, ← hb] at hτ
  exact range_subset_of_mem_support_inclusion b hτ

/-- **Finiteness.** The simplicial volume with small boundary of a compact 3-manifold with empty
or toroidal boundary is finite. -/
theorem smallBoundaryVolume_ne_top [CompactSpace M] (hM : IsTopologicalManifold (2 + 1) M)
    (hbd : HasToroidalBoundary M)
    (μ : ROrientation ℤ (2 + 1) ↥(manifoldBoundary (2 + 1) M)ᶜ) :
    smallBoundaryVolume μ ≠ ⊤ := by
  classical
  obtain ⟨k, ⟨e⟩⟩ := hbd
  let B : Set M := manifoldBoundary (2 + 1) M
  let ι : C(B, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let e₁ : C(B, Fin k × (Circle × Circle)) := ⟨e, e.continuous⟩
  let e₂ : C(Fin k × (Circle × Circle), B) := ⟨e.symm, e.symm.continuous⟩
  let f : C(B, B) := e₂.comp ((squareTori k).comp e₁)
  obtain ⟨γ, hγ⟩ := exists_isRelativeFundamentalClass hM μ
  obtain ⟨c₀, hc₀, rfl⟩ := relativeHomology.exists_cycleClass_toRelativeChainComplex
    (subset_univ (manifoldBoundary (2 + 1) M)) ℤ γ
  let z : SChain M 3 := ofSubspaceChain 3 c₀
  obtain ⟨b, hb⟩ := exists_push_subtype_eq B (sbdry M 2 z)
    fun σ hσ => range_subset_of_mem_support_sbdry hc₀ hσ
  have hb0 : sbdry B 1 b = 0 := by
    refine Finsupp.mapDomain_injective (f := fun σ : C(Splx 1, B) => ι.comp σ)
      (fun σ σ' h => ContinuousMap.ext fun t => Subtype.ext (DFunLike.congr_fun h t)) ?_
    refine Eq.trans ?_ Finsupp.mapDomain_zero.symm
    exact (push_sbdry ι b).trans ((congrArg (sbdry M 1) hb).trans (sbdry_sbdry z))
  obtain ⟨u', hu'⟩ := exists_sbdry_eq_push_squareTori_sub k (push e₁ 2 b)
    (by rw [← push_sbdry, hb0, map_zero])
  set w : SChain B 3 := push e₂ 3 u'
  have hw : push f 2 b = (2 : ℤ) • b + sbdry B 2 w := by
    have hid : push e₂ 2 (push e₁ 2 b) = b := by
      rw [← push_comp, show e₂.comp e₁ = ContinuousMap.id B from
        ContinuousMap.ext e.symm_apply_apply, push_id]
    rw [← push_sbdry, hu', map_sub, map_zsmul, hid, ← push_comp, ← push_comp,
      ContinuousMap.comp_assoc]
    abel
  -- the boundary of the iterates
  let x : ℕ → SChain B 3 := fun i => (push f 3)^[i] w
  let y : ℕ → SChain B 2 := fun i => (push f 2)^[i] b
  have hy : ∀ i, y (i + 1) = (2 : ℤ) • y i + sbdry B 2 (x i) := by
    intro i
    induction i with
    | zero => exact hw
    | succ i ih =>
      show (push f 2)^[i + 1 + 1] b = _
      rw [Function.iterate_succ_apply']
      show push f 2 (y (i + 1)) = _
      rw [show push f 2 (y (i + 1)) = _ from congrArg _ ih, map_add, map_zsmul, push_sbdry]
      congr 2 <;> exact (Function.iterate_succ_apply' _ _ _).symm
  let R : ∀ n, SChain B n →+ (singularChainComplexB ℝ (univ : Set M)).X n := fun n =>
    (realChain M n).comp (push ι n).toAddMonoidHom
  let p : ℕ → (singularChainComplexB ℝ (univ : Set M)).X (2 + 1) := fun m =>
    ∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ (i + 1) • R 3 (x i)
  let c : ℕ → (singularChainComplexB ℝ (univ : Set M)).X (2 + 1) := fun m =>
    realChain M 3 z + p m
  -- the boundary
  have hd : ∀ m, ((singularChainComplexB ℝ (univ : Set M)).d (2 + 1) 2).hom (c m) =
      (1 / 2 : ℝ) ^ m • R 2 (y m) := by
    intro m
    induction m with
    | zero =>
      simp only [c, p, Finset.range_zero, Finset.sum_empty, add_zero, pow_zero, one_smul]
      rw [d_realChain, ← hb]
      rfl
    | succ m ih =>
      have hR : ((singularChainComplexB ℝ (univ : Set M)).d (2 + 1) 2).hom (R 3 (x m)) =
          R 2 (y (m + 1)) - (2 : ℝ) • R 2 (y m) := by
        rw [hy, map_add, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ]
        push_cast
        rw [add_sub_cancel_left]
        exact (d_realChain _).trans (congrArg (realChain M 2) (push_sbdry ι (x m)).symm)
      rw [show c (m + 1) = c m + (1 / 2 : ℝ) ^ (m + 1) • R 3 (x m) by
        simp only [c, p, Finset.sum_range_succ, add_assoc], map_add, map_smul, ih, hR, smul_sub,
        smul_smul, show (1 / 2 : ℝ) ^ (m + 1) * 2 = (1 / 2) ^ m by ring]
      abel
  -- the class
  have hzero : realChain M 3 z =
      singularChainComplexB.changeCoeff (Int.castRingHom ℝ) (univ : Set M) (2 + 1) c₀ :=
    congrArg (singularChainComplexB.changeCoeff (Int.castRingHom ℝ) (univ : Set M) 3)
      (univChain_ofSubspaceChain c₀)
  have hp : ∀ m, p m ∈ negligibleChains B (2 + 1) := fun m => by
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.mem_sup_right ?_)
    refine realChain_mem_range fun τ hτ => ?_
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hτ)
    exact range_subset_iff.2 fun t => (σ t).2
  -- the norm
  set L : ℝ := (b.sum fun _ a => |(a : ℝ)|)
  set W : ℝ := (w.sum fun _ a => |(a : ℝ)|)
  set N : ℝ := relativeChainNorm univ ∅ 3 (realChain M 3 z)
  have hny : ∀ i, relativeChainNorm univ ∅ 2 (R 2 (y i)) ≤ L := fun i => by
    obtain ⟨g, hg⟩ := exists_iterate_push_eq f i b
    show relativeChainNorm univ ∅ 2 (realChain M 2 (push ι 2 (y i))) ≤ _
    rw [show y i = push g 2 b from hg, ← push_comp]
    exact relativeChainNorm_realChain_push_le _ b
  have hnx : ∀ i, relativeChainNorm univ ∅ 3 (R 3 (x i)) ≤ W := fun i => by
    obtain ⟨g, hg⟩ := exists_iterate_push_eq f i w
    show relativeChainNorm univ ∅ 3 (realChain M 3 (push ι 3 (x i))) ≤ _
    rw [show x i = push g 3 w from hg, ← push_comp]
    exact relativeChainNorm_realChain_push_le _ w
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hnc : ∀ m, relativeChainNorm univ ∅ (2 + 1) (c m) ≤ N + (1 - (1 / 2 : ℝ) ^ m) * W := by
    intro m
    induction m with
    | zero => simp [c, p, N]
    | succ m ih =>
      rw [show c (m + 1) = c m + (1 / 2 : ℝ) ^ (m + 1) • R 3 (x m) by
        simp only [c, p, Finset.sum_range_succ, add_assoc]]
      refine (relativeChainNorm_add_le _ _).trans ?_
      rw [relativeChainNorm_smul, abs_of_nonneg (by positivity)]
      refine (add_le_add ih (mul_le_mul_of_nonneg_left (hnx m) (by positivity))).trans_eq ?_
      ring
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := N + W)) (iSup₂_le fun ε hε => ?_)
  obtain ⟨m, hm⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).mul_const L).eventually_le_const (show 0 * L < ε by simpa using hε) |>.exists
  have hcyc : IsCycleModulo ℝ univ B (subset_univ B) (2 + 1)
      (singularChainComplexB.changeCoeff (Int.castRingHom ℝ) (univ : Set M) (2 + 1) c₀) := by
    have h := IsCycle.map_addMonoidHom
      (θ := fun n => relativeChainComplex.changeCoeff (Int.castRingHom ℝ) univ B
        (subset_univ B) n) (fun n x => relativeChainComplex.changeCoeff_d _ _ x) hc₀
    rw [relativeChainComplex.changeCoeff_toRelativeChainComplex] at h
    exact h
  obtain ⟨h1, h2⟩ := isCycle_and_cycleClass_add_of_mem_negligible (hp m) hcyc
  rw [← hzero] at h1 h2
  refine iInf₂_le_of_le (c m) ⟨h1, ⟨c₀, hc₀, hγ, h2.trans (by rw [hzero])⟩, ?_⟩
    (ENNReal.ofReal_le_ofReal ((hnc m).trans (add_le_add le_rfl
      (mul_le_of_le_one_left hW (sub_le_self _ (by positivity))))))
  rw [hd, relativeChainNorm_smul, abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (hny m) (by positivity)).trans hm

end Manifold3.SmallBoundary
