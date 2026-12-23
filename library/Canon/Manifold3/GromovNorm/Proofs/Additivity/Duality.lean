/-
Bounded cocycles and the simplicial volume with small boundary.
-/
import Canon.Manifold3.GromovNorm.Proofs.Additivity.Orientation
import Canon.Manifold3.GromovNorm.Proofs.Straighten.RealChain

/-!
# Bounded cocycles and the simplicial volume with small boundary

A number below the simplicial volume with small boundary is detected by a cocycle of norm one:
however the cocycle is changed by the coboundary of a bounded cochain into one that vanishes on
the simplices of the boundary, the value on a fundamental chain is at least that number.
Conversely the value on a fundamental chain of a relative cocycle of norm one is at most both
simplicial volumes.

Route: Hahn–Banach for the norm `‖c‖ + θ ‖∂c‖` on pairs of real chains.

## Main results

* `Manifold3.Additivity.exists_cocycle_of_lt`: the cocycle.
* `Manifold3.Additivity.linearCombination_le_simplicialVolume`,
  `Manifold3.Additivity.ofReal_linearCombination_le`: the converse bounds.
-/

open AlgebraicTopology CategoryTheory Finsupp Opposite Simplicial Set Topology TopManifold
open SingularSubdivision Manifold3.Straighten Manifold3.GromovThurston

noncomputable section

universe u

namespace Manifold3.Additivity

variable {M : Type u} [TopologicalSpace M] {B : Set M} {k n : ℕ}

/-- A real cochain extends linearly to the real chains. -/
theorem exists_eval (F : C(Splx k, M) → ℝ) :
    ∃ φ : (singularChainComplexB ℝ (univ : Set M)).X k →ₗ[ℝ] ℝ,
      ∀ c, φ (realChain M k c) = linearCombination ℤ F c := by
  obtain ⟨φ, hφ⟩ := exists_linearMap_ofSimplex ℝ k (X := (univ : Set M)) (N := ℝ) fun s =>
    F ((⟨Subtype.val, continuous_subtype_val⟩ : C((univ : Set M), M)).comp s)
  refine ⟨φ, fun c => ?_⟩
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single σ a =>
    rw [← smul_single_one, map_zsmul, map_zsmul, map_zsmul, realChain_single, hφ,
      linearCombination_single, one_smul]
    rfl

/-- A functional bounded on the simplices outside `B` and zero on those inside is bounded by the
relative norm. -/
theorem abs_le_mul_relativeChainNorm (φ : (singularChainComplexB ℝ (univ : Set M)).X k →ₗ[ℝ] ℝ)
    {C : ℝ} (hB : ∀ σ : C(Splx k, M), range σ ⊆ B → φ (realChain M k (single σ 1)) = 0)
    (hC : ∀ σ : C(Splx k, M), |φ (realChain M k (single σ 1))| ≤ C)
    (c : (singularChainComplexB ℝ (univ : Set M)).X k) :
    |φ c| ≤ C * relativeChainNorm univ B k c := by
  classical
  rw [linearMap_singularChain_eq_sum ℝ k φ c]
  unfold relativeChainNorm
  rw [Finsupp.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τ _ => ?_)
  dsimp only
  set s := TopCat.toSSetObjEquiv (TopCat.of (univ : Set M)) (op ⦋k⦌) τ
  set σ : C(Splx k, M) := (⟨Subtype.val, continuous_subtype_val⟩ : C((univ : Set M), M)).comp s
  have hs : singularChainComplexB.ofSimplex ℝ k s = realChain M k (single σ 1) :=
    (realChain_single σ).symm
  rw [hs, smul_eq_mul, abs_mul]
  split_ifs with h
  · rw [hB σ (range_subset_iff.2 h), abs_zero, mul_zero, mul_zero]
  · rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC σ) (abs_nonneg _)

/-- The evaluation of a relative cocycle kills the negligible chains. -/
theorem eval_eq_zero_of_mem_negligible {F : C(Splx (k + 1), M) → ℝ}
    (hF : ∀ σ, cobdry M (k + 1) F σ = 0) (hB : ∀ σ : C(Splx (k + 1), M), range σ ⊆ B → F σ = 0)
    {φ : (singularChainComplexB ℝ (univ : Set M)).X (k + 1) →ₗ[ℝ] ℝ}
    (hφ : ∀ c, φ (realChain M (k + 1) c) = linearCombination ℤ F c)
    {w : (singularChainComplexB ℝ (univ : Set M)).X (k + 1)} (hw : w ∈ negligibleChains B (k + 1)) :
    φ w = 0 := by
  classical
  obtain ⟨_, ⟨e, rfl⟩, _, ⟨b, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hw
  have hd : φ ∘ₗ ((singularChainComplexB ℝ (univ : Set M)).d (k + 2) (k + 1)).hom = 0 := by
    refine realChain_hom_ext fun σ => ?_
    rw [LinearMap.comp_apply, d_realChain, hφ, ← linearCombination_cobdry,
      linearCombination_single, one_smul, hF, LinearMap.zero_apply]
  have he : φ (((singularChainComplexB ℝ (univ : Set M)).d (k + 2) (k + 1)).hom e) = 0 :=
    LinearMap.congr_fun hd e
  rw [map_add, he, zero_add, linearMap_singularChain_eq_sum ℝ (k + 1) φ]
  refine Finset.sum_eq_zero fun τ hτ => ?_
  dsimp only
  set s := TopCat.toSSetObjEquiv (TopCat.of (univ : Set M)) (op ⦋k + 1⦌) τ
  set σ : C(Splx (k + 1), M) :=
    (⟨Subtype.val, continuous_subtype_val⟩ : C((univ : Set M), M)).comp s
  have hs : singularChainComplexB.ofSimplex ℝ (k + 1) s = realChain M (k + 1) (single σ 1) :=
    (realChain_single σ).symm
  rw [hs, hφ, linearCombination_single, one_smul, hB σ (range_subset_iff.2 fun t =>
    forall_mem_of_mem_support_inclusionChainMap ℝ (k + 1) univ B (subset_univ B) b τ hτ t),
    smul_zero]

/-- Real chains in one class differ by negligible chains. -/
theorem sub_mem_negligible {c c' : (singularChainComplexB ℝ (univ : Set M)).X k}
    (hc : IsCycleModulo ℝ univ B (subset_univ B) k c)
    (hc' : IsCycleModulo ℝ univ B (subset_univ B) k c')
    (h : relativeHomology.ofChain ℝ univ B (subset_univ B) k c =
      relativeHomology.ofChain ℝ univ B (subset_univ B) k c') :
    c - c' ∈ negligibleChains B k := by
  obtain ⟨e, b, heb⟩ :=
    exists_sub_eq_d_add_inclusionChainMap ℝ k univ B (subset_univ B) c c' hc hc' h
  rw [heb]
  exact Submodule.add_mem_sup ⟨e, rfl⟩ ⟨b, rfl⟩

variable [CompactSpace M] [ConnectedSpace M] (hM : IsTopologicalManifold (n + 1) M)
  {μ : ROrientation ℤ (n + 1) ↥(manifoldBoundary (n + 1) M)ᶜ} {z : SChain M (n + 1)}
  (hz : ∀ τ ∈ (sbdry M n z).support, range τ ⊆ manifoldBoundary (n + 1) M)
  (hμ : IsRelativeFundamentalClass μ (relativeClass (manifoldBoundary (n + 1) M) z))

omit [CompactSpace M] [ConnectedSpace M] in
include hz in
/-- The real chain of a fundamental chain is a relative cycle. -/
theorem isCycleModulo_realChain :
    IsCycleModulo ℝ univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1)
      (realChain M (n + 1) z) :=
  isCycleModulo_changeCoeff (Int.castRingHom ℝ) (isCycle_univChain z hz)

include hM hz hμ

/-- A real chain in the fundamental class differs from a fundamental chain by a negligible
chain. -/
theorem sub_realChain_mem_negligible {c₀ : (singularChainComplexB ℤ (univ : Set M)).X (n + 1)}
    (hc₀ : IsCycleModulo ℤ univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1) c₀)
    (hfund : IsRelativeFundamentalClass μ
      (relativeHomology.ofChain ℤ univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1) c₀))
    {c : (singularChainComplexB ℝ (univ : Set M)).X (n + 1)}
    (hc : IsCycleModulo ℝ univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1) c)
    (hcls : relativeHomology.ofChain ℝ univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1) c =
      relativeHomology.ofChain ℝ univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1)
        (singularChainComplexB.changeCoeff (Int.castRingHom ℝ) (univ : Set M) (n + 1) c₀)) :
    c - realChain M (n + 1) z ∈ negligibleChains (manifoldBoundary (n + 1) M) (n + 1) := by
  refine sub_mem_negligible hc (isCycleModulo_realChain hz) (hcls.trans ?_)
  rw [ofChain_changeCoeff (Int.castRingHom ℝ) hc₀,
    eq_of_isRelativeFundamentalClass hM hμ hfund]
  exact (ofChain_changeCoeff (Int.castRingHom ℝ) (isCycle_univChain z hz)).symm

/-- The value of a relative cocycle of norm one on a fundamental chain is at most the relative
norm of every real chain in the class. -/
theorem linearCombination_le_relativeChainNorm {F : C(Splx (n + 1), M) → ℝ}
    (hF : ∀ σ, cobdry M (n + 1) F σ = 0) (hF1 : ∀ σ, |F σ| ≤ 1)
    (hFB : ∀ σ : C(Splx (n + 1), M), range σ ⊆ manifoldBoundary (n + 1) M → F σ = 0)
    {c₀ : (singularChainComplexB ℤ (univ : Set M)).X (n + 1)}
    (hc₀ : IsCycleModulo ℤ univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1) c₀)
    (hfund : IsRelativeFundamentalClass μ
      (relativeHomology.ofChain ℤ univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1) c₀))
    {c : (singularChainComplexB ℝ (univ : Set M)).X (n + 1)}
    (hc : IsCycleModulo ℝ univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1) c)
    (hcls : relativeHomology.ofChain ℝ univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1) c =
      relativeHomology.ofChain ℝ univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1)
        (singularChainComplexB.changeCoeff (Int.castRingHom ℝ) (univ : Set M) (n + 1) c₀)) :
    linearCombination ℤ F z ≤ relativeChainNorm univ (manifoldBoundary (n + 1) M) (n + 1) c := by
  obtain ⟨φ, hφ⟩ := exists_eval F
  have h0 := eval_eq_zero_of_mem_negligible hF hFB hφ
    (sub_realChain_mem_negligible hM hz hμ hc₀ hfund hc hcls)
  rw [map_sub, sub_eq_zero, hφ] at h0
  have hval : ∀ σ : C(Splx (n + 1), M), φ (realChain M (n + 1) (single σ 1)) = F σ := fun σ => by
    rw [hφ, linearCombination_single, one_smul]
  rw [← h0, ← one_mul (relativeChainNorm univ _ _ c)]
  exact (le_abs_self _).trans (abs_le_mul_relativeChainNorm φ
    (fun σ hσ => (hval σ).trans (hFB σ hσ)) (fun σ => (congrArg abs (hval σ)).trans_le (hF1 σ)) c)

/-- **A relative cocycle of norm one is at most the simplicial volume** on a fundamental
chain. -/
theorem linearCombination_le_simplicialVolume {F : C(Splx (n + 1), M) → ℝ}
    (hF : ∀ σ, cobdry M (n + 1) F σ = 0) (hF1 : ∀ σ, |F σ| ≤ 1)
    (hFB : ∀ σ : C(Splx (n + 1), M), range σ ⊆ manifoldBoundary (n + 1) M → F σ = 0) :
    linearCombination ℤ F z ≤ simplicialVolume μ := by
  refine le_csInf ⟨_, univChain M (n + 1) z, isCycle_univChain z hz, hμ, rfl⟩ ?_
  rintro r ⟨c₀, hc₀, hfund, rfl⟩
  refine le_csInf ⟨_, _, isCycleModulo_changeCoeff _ hc₀, rfl, rfl⟩ ?_
  rintro r ⟨c, hc, hcls, rfl⟩
  exact linearCombination_le_relativeChainNorm hM hz hμ hF hF1 hFB hc₀ hfund hc hcls

/-- **A relative cocycle of norm one is at most the simplicial volume with small boundary** on
a fundamental chain. -/
theorem ofReal_linearCombination_le {F : C(Splx (n + 1), M) → ℝ}
    (hF : ∀ σ, cobdry M (n + 1) F σ = 0) (hF1 : ∀ σ, |F σ| ≤ 1)
    (hFB : ∀ σ : C(Splx (n + 1), M), range σ ⊆ manifoldBoundary (n + 1) M → F σ = 0) :
    ENNReal.ofReal (linearCombination ℤ F z) ≤ smallBoundaryVolume μ := by
  classical
  refine le_iSup₂_of_le (1 : ℝ) one_pos (le_iInf₂ ?_)
  rintro c ⟨hc, ⟨c₀, hc₀, hfund, hcls⟩, -⟩
  refine ENNReal.ofReal_le_ofReal ((linearCombination_le_relativeChainNorm hM hz hμ hF hF1 hFB
    hc₀ hfund hc hcls).trans ?_)
  unfold relativeChainNorm
  refine Finset.sum_le_sum fun σ _ => ?_
  dsimp only
  have hne : ¬∀ t, ((TopCat.toSSetObjEquiv (TopCat.of (univ : Set M)) (op ⦋n + 1⦌) σ t :
      (univ : Set M)) : M) ∈ (∅ : Set M) := fun h => h (stdSimplex.vertex 0)
  rw [if_neg hne]
  split_ifs
  · exact abs_nonneg _
  · exact le_rfl

/-- **Duality.** A number below the simplicial volume with small boundary is at most the value
on a fundamental chain of every relative cocycle that differs from a certain cocycle of norm one
by the coboundary of a bounded cochain. -/
theorem exists_cocycle_of_lt (hfin : smallBoundaryVolume μ ≠ ⊤) {t : ℝ}
    (ht : ENNReal.ofReal t < smallBoundaryVolume μ) :
    ∃ f : C(Splx (n + 1), M) → ℝ, (∀ σ, |f σ| ≤ 1) ∧ (∀ σ, cobdry M (n + 1) f σ = 0) ∧
      ∀ (F : C(Splx (n + 1), M) → ℝ) (b : C(Splx n, M) → ℝ), (∃ C, ∀ σ, |b σ| ≤ C) →
        (∀ σ, f σ - F σ = cobdry M n b σ) →
        (∀ σ : C(Splx (n + 1), M), range σ ⊆ manifoldBoundary (n + 1) M → F σ = 0) →
          t ≤ linearCombination ℤ F z := by
  classical
  wlog ht0 : 0 ≤ t generalizing t
  · obtain ⟨f, h1, h2, h3⟩ := this (t := 0)
      (by rwa [ENNReal.ofReal_zero, ← ENNReal.ofReal_eq_zero.2 (not_le.1 ht0).le]) le_rfl
    exact ⟨f, h1, h2, fun F b hb hFb hFB => (not_le.1 ht0).le.trans (h3 F b hb hFb hFB)⟩
  let d : (singularChainComplexB ℝ (univ : Set M)).X (n + 1) →ₗ[ℝ]
      (singularChainComplexB ℝ (univ : Set M)).X n :=
    ((singularChainComplexB ℝ (univ : Set M)).d (n + 1) n).hom
  let W := negligibleChains (manifoldBoundary (n + 1) M) (n + 1)
  set z' := realChain M (n + 1) z with hz'
  have hz'c : IsCycleModulo ℝ univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1) z' :=
    isCycleModulo_realChain hz
  obtain ⟨ε, hε, hlt⟩ : ∃ ε > 0, ∀ w ∈ W, relativeChainNorm univ ∅ n (d (z' + w)) ≤ ε →
      t < relativeChainNorm univ ∅ (n + 1) (z' + w) := by
    obtain ⟨ε, hlt⟩ := lt_iSup_iff.1 ht
    obtain ⟨hε, hlt⟩ := lt_iSup_iff.1 hlt
    refine ⟨ε, hε, fun w hw hd => ?_⟩
    obtain ⟨h1, h2⟩ := isCycle_and_cycleClass_add_of_mem_negligible hw hz'c
    have h := hlt.trans_le (iInf₂_le (z' + w)
      ⟨h1, ⟨univChain M (n + 1) z, isCycle_univChain z hz, hμ, h2⟩, hd⟩)
    exact (ENNReal.ofReal_lt_ofReal_iff'.1 h).1
  set θ := t / ε + 1 with hθ
  have hθ0 : 0 < θ := by positivity
  let q : ((singularChainComplexB ℝ (univ : Set M)).X (n + 1)) ×
      ((singularChainComplexB ℝ (univ : Set M)).X n) → ℝ := fun x =>
    relativeChainNorm univ ∅ (n + 1) x.1 + θ * relativeChainNorm univ ∅ n x.2
  have hq : ∀ w ∈ W, t ≤ q (z' + w, d (z' + w)) := fun w hw => by
    rcases le_or_gt (relativeChainNorm univ ∅ n (d (z' + w))) ε with h | h
    · exact (hlt w hw h).le.trans (le_add_of_nonneg_right
        (mul_nonneg hθ0.le (relativeChainNorm_nonneg _)))
    · refine le_trans ?_ ((mul_le_mul_of_nonneg_left h.le hθ0.le).trans
        (le_add_of_nonneg_left (relativeChainNorm_nonneg _)))
      rw [hθ, add_mul, div_mul_cancel₀ _ hε.ne', one_mul]
      linarith
  have hnot : z' ∉ W := fun hmem => by
    have h0 : ∀ j, relativeChainNorm univ (∅ : Set M) j 0 = 0 := fun j => by
      simpa using relativeChainNorm_smul (B := (∅ : Set M)) (k := j) 0 0
    have h := hlt (-z') (W.neg_mem hmem) (by rw [add_neg_cancel, map_zero, h0]; exact hε.le)
    rw [add_neg_cancel, h0] at h
    exact absurd h (not_lt.2 ht0)
  let g : ((singularChainComplexB ℝ (univ : Set M)).X (n + 1)) →ₗ.[ℝ] ℝ :=
    LinearPMap.supSpanSingleton ⟨W, 0⟩ z' t hnot
  let graph : ((singularChainComplexB ℝ (univ : Set M)).X (n + 1)) →ₗ[ℝ]
      ((singularChainComplexB ℝ (univ : Set M)).X (n + 1)) ×
        ((singularChainComplexB ℝ (univ : Set M)).X n) :=
    LinearMap.id.prod d
  let f₀ : ((singularChainComplexB ℝ (univ : Set M)).X (n + 1)) ×
      ((singularChainComplexB ℝ (univ : Set M)).X n) →ₗ.[ℝ] ℝ :=
    ⟨g.domain.map graph, g.toFun.comp ((LinearMap.fst ℝ
      ((singularChainComplexB ℝ (univ : Set M)).X (n + 1))
      ((singularChainComplexB ℝ (univ : Set M)).X n)).restrict fun x hx => by
        obtain ⟨y, hy, rfl⟩ := hx
        exact hy)⟩
  have hf₀ : ∀ (w : ((singularChainComplexB ℝ (univ : Set M)).X (n + 1))) (hw : w ∈ W) (r : ℝ)
      (h : (w + r • z', d (w + r • z')) ∈ f₀.domain),
      f₀ ⟨_, h⟩ = r * t := fun w hw r h => by
    change g ⟨w + r • z', _⟩ = _
    rw [LinearPMap.supSpanSingleton_apply_mk _ _ _ _ w hw]
    simp
  obtain ⟨φ, hφf, hφq⟩ := exists_extension_of_le_sublinear f₀ q
    (fun r hr x => by
      simp only [q, Prod.smul_fst, Prod.smul_snd, relativeChainNorm_smul, abs_of_pos hr]
      ring)
    (fun x y => by
      refine (add_le_add (relativeChainNorm_add_le x.1 y.1)
        (mul_le_mul_of_nonneg_left (relativeChainNorm_add_le x.2 y.2) hθ0.le)).trans_eq ?_
      simp only [q]
      ring)
    fun x => by
      obtain ⟨_, y, hy, rfl⟩ := x
      obtain ⟨w, hw, _, hr, rfl⟩ := Submodule.mem_sup.1 hy
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hr
      refine (hf₀ w hw r _).trans_le ?_
      rcases le_or_gt r 0 with hr | hr
      · exact (mul_nonpos_of_nonpos_of_nonneg hr ht0).trans (add_nonneg
          (relativeChainNorm_nonneg _) (mul_nonneg hθ0.le (relativeChainNorm_nonneg _)))
      have he : w + r • z' = r • (z' + r⁻¹ • w) := by
        rw [smul_add, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
        exact add_comm _ _
      refine (mul_le_mul_of_nonneg_left (hq _ (W.smul_mem r⁻¹ hw)) hr.le).trans_eq ?_
      change _ = q (w + r • z', d (w + r • z'))
      rw [he, map_smul]
      simp only [q, relativeChainNorm_smul, abs_of_pos hr]
      ring
  have hφz : ∀ w ∈ W, ∀ r : ℝ, φ (w + r • z', d (w + r • z')) = r * t := fun w hw r => by
    have hmem : (w + r • z', d (w + r • z')) ∈ f₀.domain :=
      ⟨w + r • z', Submodule.add_mem_sup hw
        (Submodule.smul_mem _ r (Submodule.mem_span_singleton_self _)), rfl⟩
    rw [← hf₀ w hw r hmem]
    exact hφf ⟨_, hmem⟩
  let φ₁ : ((singularChainComplexB ℝ (univ : Set M)).X (n + 1)) →ₗ[ℝ] ℝ :=
    φ.comp (LinearMap.inl ℝ _ ((singularChainComplexB ℝ (univ : Set M)).X n))
  let φ₂ : ((singularChainComplexB ℝ (univ : Set M)).X n) →ₗ[ℝ] ℝ :=
    φ.comp (LinearMap.inr ℝ ((singularChainComplexB ℝ (univ : Set M)).X (n + 1)) _)
  have hφ12 : ∀ x y, φ (x, y) = φ₁ x + φ₂ y := fun x y => by
    simp only [φ₁, φ₂, LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply, ← map_add,
      Prod.mk_add_mk, add_zero, zero_add]
  have hφ₁ : ∀ x, φ₁ x ≤ relativeChainNorm univ ∅ (n + 1) x := fun x => by
    refine (hφq (x, 0)).trans_eq ?_
    have h0 := relativeChainNorm_smul (B := (∅ : Set M)) (k := n) 0
      (0 : (singularChainComplexB ℝ (univ : Set M)).X n)
    simp only [smul_zero, abs_zero, zero_mul] at h0
    simp only [q, h0, mul_zero, add_zero]
  have hφ₂ : ∀ y, φ₂ y ≤ θ * relativeChainNorm univ ∅ n y := fun y => by
    refine (hφq (0, y)).trans_eq ?_
    have h0 := relativeChainNorm_smul (B := (∅ : Set M)) (k := n + 1) 0
      (0 : (singularChainComplexB ℝ (univ : Set M)).X (n + 1))
    simp only [smul_zero, abs_zero, zero_mul] at h0
    simp only [q, h0, zero_add]
  set f : C(Splx (n + 1), M) → ℝ := fun σ => φ₁ (realChain M (n + 1) (single σ 1)) with hf
  have hfcyc : ∀ σ, cobdry M (n + 1) f σ = 0 := fun σ => by
    have hw : ((singularChainComplexB ℝ (univ : Set M)).d (n + 2) (n + 1)).hom
        (realChain M (n + 2) (single σ 1)) ∈ W := Submodule.mem_sup_left ⟨_, rfl⟩
    have h := hφz _ hw 0
    rw [zero_smul, add_zero, zero_mul, hφ12] at h
    have hdd : d (((singularChainComplexB ℝ (univ : Set M)).d (n + 2) (n + 1)).hom
        (realChain M (n + 2) (single σ 1))) = 0 :=
      congrArg (fun p => p.hom (realChain M (n + 2) (single σ 1)))
        ((singularChainComplexB ℝ (univ : Set M)).d_comp_d (n + 2) (n + 1) n)
    rw [hdd, map_zero, add_zero, d_realChain, sbdry_single, map_sum, map_sum] at h
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
    simp only [hf, map_zsmul, zsmul_eq_mul]
    push_cast
    ring
  refine ⟨f, fun σ => ?_, hfcyc, ?_⟩
  · have h1 := relativeChainNorm_realChain_single (∅ : Set M) σ
    have hle : relativeChainNorm univ ∅ (n + 1) (realChain M (n + 1) (single σ 1)) ≤ 1 := by
      rw [h1]
      split_ifs <;> norm_num
    refine abs_le.2 ⟨?_, (hφ₁ _).trans hle⟩
    have h := hφ₁ ((-1 : ℝ) • realChain M (n + 1) (single σ 1))
    rw [map_smul, relativeChainNorm_smul, abs_neg, abs_one, one_mul, smul_eq_mul] at h
    linarith
  rintro F b ⟨C, hC⟩ hFb hFB
  have hF : ∀ σ, cobdry M (n + 1) F σ = 0 := fun σ => by
    have e : F = fun τ => f τ - cobdry M n b τ := funext fun τ => by
      rw [← hFb τ]
      ring
    rw [e, cobdry_sub, cobdry_cobdry, sub_zero, hfcyc]
  obtain ⟨ψF, hψF⟩ := exists_eval F
  obtain ⟨ψb, hψb⟩ := exists_eval b
  refine le_of_forall_pos_lt_add fun δ hδ => ?_
  have hCpos : 0 < |C| + θ + 1 := by linarith [abs_nonneg C]
  obtain ⟨c, ⟨hc, ⟨c₀, hc₀, hfund, hcls⟩, hsmall⟩⟩ :
      ∃ c : ((singularChainComplexB ℝ (univ : Set M)).X (n + 1)),
        IsCycleModulo ℝ univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1) c ∧
        (∃ c₀ : (singularChainComplexB ℤ (univ : Set M)).X (n + 1),
          IsCycleModulo ℤ univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1) c₀ ∧
          IsRelativeFundamentalClass μ
            (relativeHomology.ofChain ℤ univ (manifoldBoundary (n + 1) M) (subset_univ _)
              (n + 1) c₀) ∧
          relativeHomology.ofChain ℝ univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1) c =
            relativeHomology.ofChain ℝ univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1)
              (singularChainComplexB.changeCoeff (Int.castRingHom ℝ) (univ : Set M) (n + 1) c₀)) ∧
        relativeChainNorm univ ∅ n (d c) ≤ δ / (|C| + θ + 1) := by
    by_contra hcon
    refine hfin (top_le_iff.1 (le_iSup₂_of_le _ (div_pos hδ hCpos) (le_iInf₂ ?_)))
    exact fun c hc => absurd ⟨c, hc⟩ hcon
  have hw := sub_realChain_mem_negligible hM hz hμ hc₀ hfund hc hcls
  have h1 := hφz _ hw 1
  rw [one_smul, sub_add_cancel, one_mul, hφ12] at h1
  have h2 := eval_eq_zero_of_mem_negligible hF hFB hψF hw
  rw [map_sub, sub_eq_zero, hψF] at h2
  have h3 : ψF = φ₁ - ψb ∘ₗ d := realChain_hom_ext fun σ => by
    have hd : d (realChain M (n + 1) (single σ 1)) = realChain M n (sbdry M n (single σ 1)) :=
      d_realChain _
    rw [LinearMap.sub_apply, show (ψb ∘ₗ d) (realChain M (n + 1) (single σ 1)) =
        ψb (d (realChain M (n + 1) (single σ 1))) from rfl, hψF, linearCombination_single, one_smul,
      hd, hψb, ← linearCombination_cobdry, linearCombination_single, one_smul]
    have h := hFb σ
    simp only [hf] at h
    linarith
  rw [h3, LinearMap.sub_apply, show (ψb ∘ₗ d) c = ψb (d c) from rfl] at h2
  have h4 : |ψb (d c)| ≤ |C| * relativeChainNorm univ ∅ n (d c) :=
    abs_le_mul_relativeChainNorm ψb (fun σ hσ => absurd (hσ ⟨stdSimplex.vertex 0, rfl⟩) id)
      (fun σ => by
        rw [hψb, linearCombination_single, one_smul]
        exact (hC σ).trans (le_abs_self C)) _
  have h5 := mul_le_mul_of_nonneg_left hsmall hCpos.le
  rw [mul_div_cancel₀ _ hCpos.ne'] at h5
  have h6 := relativeChainNorm_nonneg (B := (∅ : Set M)) (d c)
  nlinarith [hφ₂ (d c), le_abs_self (ψb (d c))]

end Manifold3.Additivity
