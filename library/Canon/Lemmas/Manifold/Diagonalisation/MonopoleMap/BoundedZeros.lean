/-
The eliminated Seiberg–Witten equation between Banach spaces: compactness and bounded zeros.
-/
import Canon.Lemmas.Manifold.Diagonalisation.MonopoleMap.GraphClosure
import Canon.Lemmas.Manifold.Diagonalisation.MonopoleMap.Operators
import Mathlib.Analysis.InnerProductSpace.Continuous

/-!
# The eliminated Seiberg–Witten equation

With `a = G (M τ φ - f₀)` the pair of equations `D φ + Φ(a, φ) = 0`, `d a = M τ φ - f₀` becomes
one equation on spinors.  Its nonlinear part is odd, continuous and compact, and the Weitzenböck
inequality bounds its zeros, because `τ φ` pairs with `Ψ(φ, φ)` to at least `c (‖φ‖² - v)`.

## Main result

* `SeibergWitten.exists_compact_odd_with_bounded_zeros`.
-/

open Filter Metric Set Topology Module
open scoped RealInnerProductSpace

noncomputable section

namespace SeibergWitten

variable {S T Ω A A' B Ea Us : Type*} [AddCommGroup S] [Module ℝ S] [AddCommGroup T] [Module ℝ T]
  [AddCommGroup Ω] [Module ℝ Ω]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
  [NormedAddCommGroup A'] [NormedSpace ℝ A'] [CompleteSpace A']
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
  [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [CompleteSpace Ea]
  [NormedAddCommGroup Us] [InnerProductSpace ℝ Us] [CompleteSpace Us]

/-- The nonlinear part of the eliminated Seiberg–Witten equation: it is continuous, odd, maps
bounded sets to relatively compact ones, and its sum with the closed operator has bounded
zeros. -/
theorem exists_compact_odd_with_bounded_zeros (j : S →ₗ[ℝ] A) (g : T →ₗ[ℝ] B) (D : S →ₗ[ℝ] T)
    (incl : A →L[ℝ] A') (iA : Ω →ₗ[ℝ] Ea) (d : Ω →ₗ[ℝ] Us) (Φ : Ea →L[ℝ] A →L[ℝ] B)
    (Ψ : A →L[ℝ] A →L[ℝ] Us) (τ : A' → Us) (f₀ : Us) {c c₀ s v Kτ C : ℝ}
    (hc : 0 < c) (hc₀ : 0 < c₀)
    (hτc : Continuous τ) (hτe : ∀ u, τ (-u) = τ u) (hτb : ∀ u, ‖τ u‖ ≤ Kτ)
    (hprod : ∀ z φ, Φ (iA z) (j φ) ∈ LinearMap.range g)
    (hfac : ∀ z, ∃ T₂ : A' →L[ℝ] B, ∀ f, Φ (iA z) f = T₂ (incl f))
    (hlow : ∀ φ, c * (‖incl (j φ)‖ ^ 2 - v) ≤ ⟪τ (incl (j φ)), Ψ (j φ) (j φ)⟫)
    (hweitz : ∀ z φ, c₀ * ‖j φ‖ ^ 2 + ⟪f₀ + d z, Ψ (j φ) (j φ)⟫ ≤
      ‖g (D φ) + Φ (iA z) (j φ)‖ ^ 2 + s * ‖incl (j φ)‖ ^ 2)
    (hcompact : ∀ R : ℝ, TotallyBounded
      ((fun φ => incl (j φ)) '' {φ | ‖incl (j φ)‖ ≤ R ∧ ‖g (D φ)‖ ≤ R}))
    (hbound : ∀ z, ‖iA z‖ ≤ C * ‖d z‖)
    (hf₀ : f₀ ∈ (LinearMap.range d).topologicalClosure)
    (hτmem : ∀ φ, τ (incl (j φ)) ∈ (LinearMap.range d).topologicalClosure) :
    ∃ N : graphClosure j (g.comp D) → (LinearMap.range g).topologicalClosure,
      Continuous N ∧ (∀ q, N (-q) = -N q) ∧
        (∀ t : Set (graphClosure j (g.comp D)), Bornology.IsBounded t →
          IsCompact (closure (N '' t))) ∧
        ∃ R : ℝ, ∀ q, closedOperator j g D q + N q = 0 → ‖q‖ ≤ R := by
  have hgc : IsClosed ((LinearMap.range g).topologicalClosure : Set B) :=
    Submodule.isClosed_topologicalClosure _
  have hUc : IsClosed ((LinearMap.range d).topologicalClosure : Set Us) :=
    Submodule.isClosed_topologicalClosure _
  have : CompleteSpace (graphClosure j (g.comp D)) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  obtain ⟨G, hG⟩ := exists_inverse_on_closure iA d hbound
  set K := weakIncl j (g.comp D) incl with hK
  have hKc : IsCompactOperator K := isCompactOperator_of_totallyBounded j (g.comp D) incl hcompact
  set p₁ : graphClosure j (g.comp D) →L[ℝ] A :=
    (ContinuousLinearMap.fst ℝ A B).comp (graphClosure j (g.comp D)).subtypeL
  set s₀ : ℝ := max s 0
  have hs : 0 ≤ s₀ := le_max_right _ _
  set M : ℝ := (s₀ + 1) / c with hM
  -- the curvature to be solved for, on the closure of the spinors in the weaker norm
  set Z : Set A' := closure (range fun φ => incl (j φ))
  have hZ : ∀ u ∈ Z, M • τ u - f₀ ∈ (LinearMap.range d).topologicalClosure := fun u hu =>
    Submodule.sub_mem _ (Submodule.smul_mem _ M
      (closure_minimal (by rintro _ ⟨φ, rfl⟩; exact hτmem φ) (hUc.preimage hτc) hu)) hf₀
  have hKZ : ∀ q, K q ∈ Z := fun q =>
    closure_graph_induction j (g.comp D) (p := fun q => incl q.1 ∈ Z)
      (isClosed_closure.preimage (incl.continuous.comp continuous_fst))
      (fun φ => subset_closure ⟨φ, rfl⟩) q.2
  let sol : Z → Ea := fun u => G ⟨M • τ u - f₀, hZ u u.2⟩
  have hsolc : Continuous sol :=
    G.continuous.comp
      ((((hτc.comp continuous_subtype_val).const_smul M).sub continuous_const).subtype_mk _)
  have hsolmem : ∀ u, sol u ∈ closure (range iA) := by
    intro u
    have h : ((sol u, M • τ u - f₀) : Ea × Us) ∈
        closure (LinearMap.range (iA.prod d) : Set (Ea × Us)) := hG _
    refine map_mem_closure (f := Prod.fst) continuous_fst h ?_
    rintro _ ⟨z, rfl⟩
    exact ⟨z, rfl⟩
  let a : graphClosure j (g.comp D) → Ea := fun q => sol ⟨K q, hKZ q⟩
  have hac : Continuous a := hsolc.comp (K.continuous.subtype_mk _)
  have hprod' : ∀ q, Φ (a q) (p₁ q) ∈ (LinearMap.range g).topologicalClosure := by
    intro q
    refine closure_graph_induction j (g.comp D)
      (p := fun p => Φ (a q) p.1 ∈ (LinearMap.range g).topologicalClosure)
      (hgc.preimage ((Φ (a q)).continuous.comp continuous_fst)) (fun φ => ?_) q.2
    refine map_mem_closure (f := fun e => Φ e (j φ)) (by fun_prop) (hsolmem _) ?_
    rintro _ ⟨z, rfl⟩
    exact hprod z φ
  let N : graphClosure j (g.comp D) → (LinearMap.range g).topologicalClosure := fun q =>
    ⟨Φ (a q) (p₁ q), hprod' q⟩
  refine ⟨N, ((Φ.continuous.comp hac).clm_apply p₁.continuous).subtype_mk _, fun q => ?_,
    fun t ht => ?_, ?_⟩
  · -- oddness
    have hae : a (-q) = a q := by
      refine congrArg G (Subtype.ext ?_)
      change M • τ (K (-q)) - f₀ = M • τ (K q) - f₀
      rw [map_neg, hτe]
    refine Subtype.ext ?_
    change Φ (a (-q)) (p₁ (-q)) = -Φ (a q) (p₁ q)
    rw [hae, map_neg, map_neg]
  · -- compactness
    have hKt : closure (K '' t) ⊆ Z :=
      closure_minimal (by rintro _ ⟨q, _, rfl⟩; exact hKZ q) isClosed_closure
    have hcpt : IsCompact (sol '' ((↑) ⁻¹' closure (K '' t))) := by
      refine IsCompact.image ?_ hsolc
      exact (isClosed_closure (s := range fun φ => incl (j φ))).isClosedEmbedding_subtypeVal
        |>.isCompact_preimage (hKc.isCompact_closure_image_of_bounded ht)
    set Φ' : Ea →L[ℝ] graphClosure j (g.comp D) →L[ℝ] B :=
      ((ContinuousLinearMap.compL ℝ (graphClosure j (g.comp D)) A B).flip p₁).comp Φ
    have hslot : ∀ b ∈ closure (range iA), IsCompactOperator (Φ' b) := by
      intro b hb
      refine closure_minimal ?_ (isClosed_setOfPred_isCompactOperator.preimage Φ'.continuous) hb
      rintro _ ⟨z, rfl⟩
      obtain ⟨T₂, hT₂⟩ := hfac z
      have heq : Φ' (iA z) = T₂.comp K := ContinuousLinearMap.ext fun q => hT₂ (p₁ q)
      rw [Set.mem_preimage, Set.mem_ofPred_eq, heq]
      exact hKc.clm_comp T₂
    have h2 := isCompact_closure_image2 Φ' hcpt
      (fun b hb => by obtain ⟨u, _, rfl⟩ := hb; exact hslot _ (hsolmem u)) ht
    rw [Topology.IsInducing.subtypeVal.isCompact_iff]
    refine h2.of_isClosed_subset (hgc.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_closure)
      ((image_closure_subset_closure_image continuous_subtype_val).trans (closure_mono ?_))
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨a q, ⟨⟨K q, hKZ q⟩, subset_closure ⟨q, hq, rfl⟩, rfl⟩, q, hq, rfl⟩
  · -- zeros are bounded
    set R₁ : ℝ := √((s₀ + 1) * v / c₀)
    set R₂ : ℝ := ‖Φ‖ * (‖G‖ * (|M| * Kτ + ‖f₀‖)) * R₁
    refine ⟨max R₁ R₂, fun q hq => ?_⟩
    have h0 : (q : A × B).2 + Φ (a q) (q : A × B).1 = 0 := congrArg Subtype.val hq
    have hlow' : c * (‖K q‖ ^ 2 - v) ≤ ⟪τ (K q), Ψ (q : A × B).1 (q : A × B).1⟫ :=
      closure_graph_induction j (g.comp D)
        (p := fun p => c * (‖incl p.1‖ ^ 2 - v) ≤ ⟪τ (incl p.1), Ψ p.1 p.1⟫)
        (isClosed_le (by fun_prop) ((hτc.comp (incl.continuous.comp continuous_fst)).inner
          ((Ψ.continuous.comp continuous_fst).clm_apply continuous_fst))) hlow q.2
    have hw : ∀ bw ∈ (LinearMap.range (iA.prod d)).topologicalClosure,
        c₀ * ‖(q : A × B).1‖ ^ 2 + ⟪f₀ + (bw : Ea × Us).2, Ψ (q : A × B).1 (q : A × B).1⟫ ≤
          ‖(q : A × B).2 + Φ bw.1 (q : A × B).1‖ ^ 2 + s₀ * ‖K q‖ ^ 2 := by
      intro bw hbw
      refine closure_graph_induction j (g.comp D)
        (p := fun p => c₀ * ‖p.1‖ ^ 2 + ⟪f₀ + bw.2, Ψ p.1 p.1⟫ ≤
          ‖p.2 + Φ bw.1 p.1‖ ^ 2 + s₀ * ‖incl p.1‖ ^ 2)
        (isClosed_le ((by fun_prop : Continuous fun p : A × B => c₀ * ‖p.1‖ ^ 2).add
          ((continuous_const (y := f₀ + bw.2)).inner
            ((Ψ.continuous.comp continuous_fst).clm_apply continuous_fst))) (by fun_prop))
        (fun φ => ?_) q.2
      refine closure_graph_induction iA d
        (p := fun bw => c₀ * ‖j φ‖ ^ 2 + ⟪f₀ + bw.2, Ψ (j φ) (j φ)⟫ ≤
          ‖g (D φ) + Φ bw.1 (j φ)‖ ^ 2 + s₀ * ‖incl (j φ)‖ ^ 2)
        (isClosed_le (continuous_const.add
          ((continuous_const.add continuous_snd).inner continuous_const)) (by fun_prop))
        (fun z => ?_) hbw
      exact (hweitz z φ).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
    have hkey := hw _ (hG ⟨M • τ (K q) - f₀, hZ _ (hKZ q)⟩)
    change c₀ * ‖(q : A × B).1‖ ^ 2 +
        ⟪f₀ + (M • τ (K q) - f₀), Ψ (q : A × B).1 (q : A × B).1⟫ ≤
      ‖(q : A × B).2 + Φ (a q) (q : A × B).1‖ ^ 2 + s₀ * ‖K q‖ ^ 2 at hkey
    rw [add_sub_cancel, h0, norm_zero, real_inner_smul_left] at hkey
    have hMlow := mul_le_mul_of_nonneg_left hlow' (div_nonneg (by linarith : 0 ≤ s₀ + 1) hc.le)
    rw [← mul_assoc, div_mul_cancel₀ _ hc.ne', ← hM] at hMlow
    have hsq : ‖(q : A × B).1‖ ^ 2 ≤ (s₀ + 1) * v / c₀ := by
      rw [le_div_iff₀ hc₀]
      nlinarith [sq_nonneg ‖K q‖]
    have h1 : ‖(q : A × B).1‖ ≤ R₁ := Real.le_sqrt_of_sq_le hsq
    have haq : ‖a q‖ ≤ ‖G‖ * (|M| * Kτ + ‖f₀‖) := by
      refine (G.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg G))
      change ‖M • τ (K q) - f₀‖ ≤ _
      refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hτb _) (abs_nonneg M)
    refine max_le (h1.trans (le_max_left _ _)) (le_trans ?_ (le_max_right _ _))
    change ‖(q : A × B).2‖ ≤ R₂
    rw [eq_neg_of_add_eq_zero_left h0, norm_neg]
    have hΦ := ContinuousLinearMap.opNorm_nonneg Φ
    exact (Φ.le_opNorm₂ _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left haq hΦ) h1
      (norm_nonneg _) (mul_nonneg hΦ ((norm_nonneg _).trans haq)))

end SeibergWitten
