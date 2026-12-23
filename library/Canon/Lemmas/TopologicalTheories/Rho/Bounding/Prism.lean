/-
The prism over a fundamental cycle of a closed 3-manifold generates.
-/
import Canon.Lemmas.Bordism.FundamentalCycleCollar
import Canon.Lemmas.TopologicalTheories.Rho.Bounding.Generation

/-!
# The prism over a fundamental cycle

The prism over a fundamental cycle of a closed connected 3-manifold `M` generates the local
homology of `ℝ × M` at every point of height strictly between `0` and `1`.  Near a point of `M`
the cycle is an affine simplex of a chart, the prism over it is its first simplex at an interior
point of that simplex, and generation spreads over `(0, 1) × M`.

## Main results

* `FarTopology.Rho.cylinderMap`: the inclusion of `[0, 1] × M` in `ℝ × M`.
* `FarTopology.Rho.generatesAt_prismOperator`: the prism generates.
-/

open CategoryTheory Simplicial Opposite Set Topology AlgebraicTopology
open Module (finrank Basis)
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.Rho

variable (M : Type) [TopologicalSpace M]

/-- The inclusion of `[0, 1] × M` in `ℝ × M`. -/
def cylinderMap : C(unitInterval × M, ℝ × M) :=
  ⟨fun p => ((p.1 : ℝ), p.2), by fun_prop⟩

variable {M} [T2Space M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

omit [T2Space M] [ConnectedSpace M] in
/-- The boundary of the prism over a fundamental cycle misses the heights strictly between `0`
and `1`. -/
theorem singularChainBoundary_prismOperator_cylinderMap_mem {o : Manifold.Orientation (𝓡 3) M}
    {z : singularChain M 3} (hz : Manifold.IsFundamentalCycle o z) :
    singularChainBoundary (ℝ × M) 4 (prismOperator (cylinderMap M) 3 z) ∈
      singularChainsIn (ℝ × M) (Ioo 0 1 ×ˢ univ)ᶜ 3 := by
  obtain ⟨r, hr, hr0, -⟩ := exists_singularChainBoundary_prismOperator (cylinderMap M) 3 z
  rw [hr, hr0 hz.boundary_eq_zero, sub_zero]
  refine sub_mem (singularChainPush_mem_singularChainsIn_of_forall _ _ (fun x hx => ?_) _)
    (singularChainPush_mem_singularChainsIn_of_forall _ _ (fun x hx => ?_) _)
  · exact lt_irrefl (1 : ℝ) hx.1.2
  · exact lt_irrefl (0 : ℝ) hx.1.1

/-- **The prism over a fundamental cycle generates** at every point of height strictly between
`0` and `1`. -/
theorem generatesAt_prismOperator {o : Manifold.Orientation (𝓡 3) M} {z : singularChain M 3}
    (hz : Manifold.IsFundamentalCycle o z) {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) (y : M) :
    GeneratesAt (prismOperator (cylinderMap M) 3 z) (τ, y) := by
  have hfin : finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) = 4 := by simp [Module.finrank_prod]
  let L : (ℝ × EuclideanSpace ℝ (Fin 3)) ≃L[ℝ] EuclideanSpace ℝ (Fin (3 + 1)) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [hfin]; simp)
  have hbd := singularChainBoundary_prismOperator_cylinderMap_mem hz
  obtain ⟨y₀⟩ : Nonempty M := inferInstance
  obtain ⟨a, bs, t₀, σ, w, u, c, hb, hor, ht₀, hp, hσ, hu, hw⟩ :=
    hz.2.2 y₀ BoundarylessManifold.isInteriorPoint
  have hc : IsUnit c := by
    rcases hor with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [isUnit_one, isUnit_one.neg]
  set χ := chartAt (EuclideanSpace ℝ (Fin 3)) y₀ with hχ
  have hext : ((extChartAt (𝓡 3) y₀).symm : EuclideanSpace ℝ (Fin 3) → M) = χ.symm := by
    simp [hχ]
  have htgt : (extChartAt (𝓡 3) y₀).target = χ.target := by simp [hχ]
  have hσ1 : ∀ r, SingularSimplex.affine a r ∈ χ.target := fun r => htgt ▸ (hσ r).1
  have hσ2 : ∀ r, SingularSimplex.toMap σ r = χ.symm (SingularSimplex.affine a r) := fun r =>
    (hσ r).2.trans (congrFun hext _)
  have hp' : χ.symm (SingularSimplex.affine a t₀) = y₀ := by
    rw [← hσ2, hσ2, ← congrFun hext]
    exact (congrArg _ hp).trans (extChartAt_to_inv y₀)
  have hli : LinearIndependent ℝ fun j : Fin 3 => a j.succ - a 0 := by
    let bE : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)) := bs
    have h1 := bE.linearIndependent.comp _ (finCongr hz.1.symm).injective
    have h2 : bE ∘ finCongr hz.1.symm = fun j : Fin 3 => a j.succ - a 0 :=
      funext fun j => hb _ j.succ (Fin.val_succ j)
    exact h2 ▸ h1
  have hinjA : ∀ r r', χ.symm (SingularSimplex.affine a r) =
      χ.symm (SingularSimplex.affine a r') → r = r' := fun r r' h =>
    Subtype.ext (funext fun k => Manifold.eq_of_affine_eq_of_linearIndependent hli
      (χ.symm.injOn (hσ1 r) (hσ1 r') h) k)
  -- a simplex of the product chart with an interior point where it generates
  obtain ⟨b, hbpos, hgen⟩ := exists_stdSimplex_point_forall_isLocalGenerator 3
  set v : Fin (3 + 1 + 1) → ℝ × EuclideanSpace ℝ (Fin 3) :=
    Fin.cons ((0 : ℝ), a 0) fun j => ((1 : ℝ), a j) with hv
  set e := (OpenPartialHomeomorph.refl ℝ).prod χ with he
  have hv1 : ∀ r, SingularSimplex.affine v r =
      (((prismMap (0 : Fin (3 + 1)) r).2 : ℝ),
        SingularSimplex.affine a (prismMap (0 : Fin (3 + 1)) r).1) := fun r => by
    rw [hv, affine_cons_prismMap_zero a 1 r, mul_one]
  have hve : ∀ r, SingularSimplex.affine v r ∈ e.target := fun r => by
    rw [hv1]
    exact ⟨mem_univ _, hσ1 _⟩
  have hwl : LinearIndependent ℝ fun i : Fin (3 + 1) => v i.succ - v 0 := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h1 := congrArg Prod.fst hg
    have h2 := congrArg Prod.snd hg
    simp only [hv, Fin.cons_succ, Fin.cons_zero, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst,
      Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero, sub_zero,
      smul_eq_mul, mul_one] at h1 h2
    rw [Fin.sum_univ_succ] at h1 h2
    rw [sub_self, smul_zero, zero_add] at h2
    have h3 := Fintype.linearIndependent_iff.1 hli (fun j => g j.succ) h2
    refine Fin.cases ?_ h3
    simpa [h3] using h1
  set B := basisOfLinearIndependentOfCardEqFinrank hwl (by rw [hfin]; simp) with hB
  have hgen' := hgen e.continuousOn_symm e.symm.injOn
    (fun U hU hUo => e.symm.isOpen_image_of_subset_source hUo hU) v hve B fun i => by simp [hB]
  set t₁ := (prismMap (0 : Fin (3 + 1)) b).1 with ht₁
  set h : ℝ := ((prismMap (0 : Fin (3 + 1)) b).2 : ℝ) with hh
  set y₁ := χ.symm (SingularSimplex.affine a t₁) with hy₁
  have hpt : e.symm (SingularSimplex.affine v b) = (h, y₁) := by
    rw [hv1]
    rfl
  rw [hpt] at hgen'
  have hsimp : affineSimplexOn e.continuousOn_symm v hve = prismSimplex (cylinderMap M) σ 0 := by
    refine congrArg SingularSimplex.ofMap (ContinuousMap.ext fun r => ?_)
    change e.symm (SingularSimplex.affine v r) =
      (((prismMap (0 : Fin (3 + 1)) r).2 : ℝ),
        SingularSimplex.toMap σ (prismMap (0 : Fin (3 + 1)) r).1)
    rw [hv1, hσ2]
    rfl
  have hh' : h = ∑ j : Fin (3 + 1), b j.succ := by
    change ∑ k ∈ Finset.univ.filter fun k => (0 : Fin (3 + 1)).castSucc < k, b k = _
    rw [Finset.sum_filter, Fin.sum_univ_succ, if_neg (by simp)]
    simp
  have hb1 : b 0 + h = 1 := by
    rw [hh', ← Fin.sum_univ_succ]
    exact stdSimplex.sum_eq_one b
  have hIoo : h ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨?_, by linarith [hbpos 0]⟩
    rw [hh']
    exact Finset.sum_pos (fun j _ => hbpos _) ⟨0, Finset.mem_univ _⟩
  have ht₁pos : ∀ k, 0 < t₁ k := fun k => by
    change 0 < stdSimplex.map (0 : Fin (3 + 1)).predAbove b k
    rw [stdSimplex_map_apply]
    refine Finset.sum_pos (fun j _ => hbpos _) ⟨k.succ, Finset.mem_filter.2
      ⟨Finset.mem_univ _, ?_⟩⟩
    fin_cases k <;> decide
  have ht₁0 : b 0 + b 1 ≤ t₁ 0 := by
    change _ ≤ stdSimplex.map (0 : Fin (3 + 1)).predAbove b 0
    rw [stdSimplex_map_apply]
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg (s := {0, 1})
      (by decide) fun k _ _ => (hbpos k).le)
    rw [Finset.sum_pair (by decide)]
  -- near the projection of the chosen point the cycle is the simplex
  have hzy : HomologousRel {y₁}ᶜ (Finsupp.single σ c) z := by
    have hK : ∀ p ∈ segment ℝ (SingularSimplex.affine a t₀) (SingularSimplex.affine a t₁),
        ∃ r : stdSimplex ℝ (Fin (3 + 1)), (∀ k, 0 < r k) ∧ SingularSimplex.affine a r = p := by
      rintro _ ⟨α, β, hα, hβ, hαβ, rfl⟩
      refine ⟨⟨α • t₀.1 + β • t₁.1, convex_stdSimplex ℝ _ t₀.2 t₁.2 hα hβ hαβ⟩, fun k => ?_, ?_⟩
      · change 0 < α * t₀ k + β * t₁ k
        rcases hα.lt_or_eq with hα' | hα'
        · exact add_pos_of_pos_of_nonneg (mul_pos hα' (ht₀ k)) (mul_nonneg hβ (ht₁pos k).le)
        · rw [← hα', zero_add] at hαβ
          rw [← hα', hαβ, zero_mul, one_mul, zero_add]
          exact ht₁pos k
      · simp only [SingularSimplex.affine_apply, Finset.smul_sum, ← Finset.sum_add_distrib,
          smul_smul, ← add_smul]
        rfl
    have hcomp : IsCompact (segment ℝ (SingularSimplex.affine a t₀)
        (SingularSimplex.affine a t₁)) := by
      rw [segment_eq_image_lineMap]
      exact isCompact_Icc.image AffineMap.lineMap_continuous
    have hd : HomologousRel {y₀}ᶜ (z - Finsupp.single σ c) 0 := by
      refine ⟨-w, -u, neg_mem hu, ?_⟩
      rw [map_neg, hw]
      abel
    have hK' := homologousRel_compl_zero_of_convex_chart χ.open_target χ.continuousOn_symm
      χ.symm.injOn (fun U hU hUo => χ.symm.isOpen_image_of_subset_source hUo hU) hcomp
      (convex_segment _ _) (fun p hp => by
        obtain ⟨r, -, rfl⟩ := hK p hp
        exact hσ1 r) (z - Finsupp.single σ c) (by
        rw [map_sub, hz.boundary_eq_zero, zero_sub]
        refine neg_mem (singularChainsIn_mono ?_ _ (singularChainBoundary_single_mem σ c))
        rintro _ ⟨r, ⟨k, hk⟩, rfl⟩ ⟨p, hp, hpr⟩
        obtain ⟨r', hr', rfl⟩ := hK p hp
        rw [hσ2] at hpr
        rw [hinjA _ _ hpr] at hr'
        exact (hr' k).ne' hk)
      (x := y₀) ⟨_, left_mem_segment ℝ _ _, hp'⟩ hd
    exact HomologousRel.of_sub (hK'.mono
      (compl_subset_compl.2 (singleton_subset_iff.2
      (mem_image_of_mem χ.symm (right_mem_segment ℝ _ _)))))
  -- so the prism over the cycle is the first simplex of the prism over the simplex
  have hP : HomologousRel {(h, y₁)}ᶜ (prismOperator (cylinderMap M) 3 (Finsupp.single σ c))
      (prismOperator (cylinderMap M) 3 z) := by
    obtain ⟨w', u', hu', hw'⟩ := hzy
    have h1 := singularChainBoundary_prismOperator_succ (cylinderMap M) 3 w'
    rw [hw', map_sub, map_sub] at h1
    refine ⟨-prismOperator (cylinderMap M) (3 + 1) w', prismOperator (cylinderMap M) 3 u' +
      (singularChainPush (3 + 1) (homotopySlice (cylinderMap M) 1) w' -
        singularChainPush (3 + 1) (homotopySlice (cylinderMap M) 0) w'), ?_, ?_⟩
    · refine add_mem (prismOperator_mem_singularChainsIn _ 3 (fun x hx s hs => ?_) hu')
        (sub_mem (singularChainPush_mem_singularChainsIn_of_forall _ _ (fun x hx => ?_) _)
          (singularChainPush_mem_singularChainsIn_of_forall _ _ (fun x hx => ?_) _))
      · exact hx (congrArg Prod.snd hs)
      · exact hIoo.2.ne' (congrArg Prod.fst hx)
      · exact hIoo.1.ne (congrArg Prod.fst hx)
    · rw [map_neg, h1]
      abel
  have hQ : HomologousRel {(h, y₁)}ᶜ (c • Finsupp.single (prismSimplex (cylinderMap M) σ 0) 1)
      (prismOperator (cylinderMap M) 3 (Finsupp.single σ c)) := by
    refine HomologousRel.of_sub (HomologousRel.of_mem ?_)
    rw [prismOperator_single, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_smul, smul_add,
      add_sub_cancel_left]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_)
    refine single_mem_singularChainsIn_of_forall_mem _ (fun r hr => ?_) 1
    rw [toMap_prismSimplex] at hr
    have hr' : (((prismMap i.succ r).2 : ℝ),
        SingularSimplex.toMap σ (prismMap i.succ r).1) = (h, y₁) := hr
    obtain ⟨h6, h5⟩ := Prod.mk.inj hr'
    have h4 := prismMap_snd_add_fst_zero_le (Fin.succ_ne_zero i) r
    rw [h6] at h4
    simp only [hσ2] at h5
    rw [hinjA _ _ h5] at h4
    linarith [hbpos 1]
  have hs0 : singularChainBoundary (ℝ × M) 4
      (Finsupp.single (prismSimplex (cylinderMap M) σ 0) 1) ∈
      singularChainsIn (ℝ × M) {(h, y₁)}ᶜ 3 := by
    rw [← hsimp]
    refine singularChainBoundary_single_affineSimplexOn_mem e.continuousOn_symm v hve 1
      fun r hr hgr => ?_
    have h2 : SingularSimplex.affine v r = SingularSimplex.affine v b :=
      e.symm.injOn (hve r) (hve b) ((mem_singleton_iff.1 hgr).trans hpt.symm)
    obtain ⟨k, hk⟩ := hr
    rw [affine_injective_of_basis v B (fun i => by simp [hB]) h2] at hk
    exact (hbpos k).ne' hk
  rw [hsimp] at hgen'
  have hpre : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set M),
      ∃ f : OpenPartialHomeomorph (ℝ × M) (EuclideanSpace ℝ (Fin (3 + 1))), p ∈ f.source :=
    fun p _ => ⟨((OpenPartialHomeomorph.refl ℝ).prod
      (chartAt (EuclideanSpace ℝ (Fin 3)) p.2)).trans L.toHomeomorph.toOpenPartialHomeomorph,
      by simp⟩
  refine GeneratesAt.of_isPreconnected (isPreconnected_Ioo.prod isPreconnected_univ) hpre hbd
    (x := (h, y₁)) ⟨hIoo, mem_univ _⟩ ?_ ⟨hτ, mem_univ _⟩
  exact (((generatesAt_single hgen' hs0).zsmul hc).of_homologousRel (hQ.trans hP)
    (singularChainsIn_mono (compl_subset_compl.2 (singleton_subset_iff.2
      (mk_mem_prod hIoo (mem_univ y₁)))) _ hbd))

end FarTopology.Rho
