import Canon.Other.Proofs.Lemmas.Manifold.Torsion.RibbonCollar
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.RibbonSurface

/-!
# Null ribbon cycles and points off all ribbons

A loop of a ribbon cycle that lifts to a closed curve of the coordinates of a shifted tube bounds
in each thin shell once it is near enough to the core, as the coordinates can be filled at any
depth. Points on an edge that leaves the subcomplex lie on no ribbon, so there are points of each
weight off all of them.

## Main results

* `Canon.SmoothTriangulation.RibbonCycle.exists_null_of_closed_lift`;
* `Canon.SmoothTriangulation.exists_offWeight_eq_notMem_ribbons`.
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.SmoothTriangulation

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M]
  [Nonempty M] {T T' : SmoothTriangulation 3 M}
  {F : Fin T'.numVertices → Finset (Fin T.numVertices)} {C : Finset (Fin T.numVertices)} {δ : ℝ}

/-- A cycle whose loops near the core lift to closed curves bounds in every thin shell, near
enough to the core. -/
theorem RibbonCycle.exists_null_of_closed_lift (R : RibbonCycle F C δ) (S : ShiftedTube M)
    (hcore : ∀ t, T'.extend (R.coreWeight t) ∈ S.core)
    (hzero : ∀ q ∈ S.core, (T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C)) q = 0)
        (hpos : ∀ q ∈ S.collar, 0 < (T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C)) q)
          {e₀ : ℝ} (he₀ : 0 < e₀)
    (hlift : ∀ l ∈ Ioc 0 e₀, ∃ Γ : ℝ → (ℝ × ℝ × ℝ), Continuous Γ ∧ Γ 1 = Γ 0 ∧
      ∀ t, Γ t ∈ ShiftedTube.logDomain ∧ S.logTube (Γ t) = R.loop l t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ l₁ : ℝ, 0 < l₁ ∧ ∀ l (hl : l ∈ Icc (0 : ℝ) 1), l ∈ Ioc 0 l₁ →
      ∃ d ∈ chainsWithin ((T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C)) ⁻¹' Ioo 0 ε) 2,
        singularBoundary M 1 d = (pathSimplex (R.loopEdge hl)).toChain := by
  have htc : Continuous S.tube := continuous_iff_continuousAt.2 fun p =>
    (S.tube_localDiffeomorph p).contMDiffAt.continuousAt
  -- a radius at which the weight is small
  obtain ⟨m, hm, hm4, hsmall⟩ : ∃ m : ℝ, 0 < m ∧ m ≤ 1 / 4 ∧
      ∀ x : ℝ × ℂ, ‖x.2‖ < m → (T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C))
          (S.tube (S.shift x)) < ε := by
    obtain ⟨U, V, -, hV, hU0, hV0, hUV⟩ := generalized_tube_lemma
      (isCompact_Icc (a := (0 : ℝ)) (b := 1)) (isCompact_singleton (x := (0 : ℂ)))
      ((isOpen_lt ((continuous_offWeight _).comp (htc.comp S.shift.continuous)) continuous_const :
        IsOpen {x : ℝ × ℂ | (T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C))
            (S.tube (S.shift x)) < ε}))
      (fun x ⟨_, hx⟩ => by
        show (T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C)) (S.tube (S.shift x)) < ε
        rw [hzero _ ⟨x.1, ?_⟩]
        · exact hε
        · rw [S.shift_apply, mem_singleton_iff.1 hx]
          simp [S.family_zero])
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hV 0 (singleton_subset_iff.1 hV0)
    refine ⟨min r (1 / 4), lt_min hr (by norm_num), min_le_right _ _, fun x hx => ?_⟩
    have hfr : S.tube (S.shift (Int.fract x.1, x.2)) = S.tube (S.shift x) := by
      have hc : Periodic (fun s => S.family (‖x.2‖, s)) 1 := fun s => S.family_periodic _ s
      have ht : ∀ z, Periodic (fun s => S.tube (s, z)) 1 := fun z s => S.tube_periodic s z
      simp only [S.shift_apply, ← Int.self_sub_floor]
      rw [show S.family (‖x.2‖, x.1 - ⌊x.1⌋) = S.family (‖x.2‖, x.1) by
        simpa using hc.sub_int_mul_eq ⌊x.1⌋ (x := x.1)]
      simpa using (ht _).sub_int_mul_eq ⌊x.1⌋ (x := x.1)
    rw [← hfr]
    exact hUV ⟨hU0 ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
      hball (by simpa using hx.trans_le (min_le_left _ _))⟩
  obtain ⟨l₂, hl₂, hdeep⟩ := R.exists_depth S hcore (Real.log m - 1)
  refine ⟨min e₀ l₂, lt_min he₀ hl₂, fun l hl hl' => ?_⟩
  obtain ⟨Γ, hΓ, hΓ1, hΓS⟩ := hlift l ⟨hl'.1, hl'.2.trans (min_le_left _ _)⟩
  let Θ : C((ℝ × ℝ × ℝ), M) := ⟨fun p => S.logTube (p.1, p.2.1, min p.2.2 (Real.log m - 1)),
    S.continuous_logTube.comp (by fun_prop)⟩
  let γ : C(unitInterval, (ℝ × ℝ × ℝ)) := ⟨fun t => Γ t, hΓ.comp continuous_subtype_val⟩
  have hcyc : singularBoundary (ℝ × ℝ × ℝ) 0 (pathSimplex γ).toChain = 0 := by
    rw [singularBoundary_pathSimplex, show γ 1 = γ 0 from hΓ1, sub_self]
  obtain ⟨d, hd⟩ : ∃ d, singularBoundary (ℝ × ℝ × ℝ) 1 d = (pathSimplex γ).toChain := by
    have := subsingleton_reducedHomology_of_contractible (X := (ℝ × ℝ × ℝ)) (n := 1)
    exact reducedClass_eq_zero.1
      (Subsingleton.elim (reducedClass (⟨_, hcyc⟩ : reducedCycles (ℝ × ℝ × ℝ) 1)) 0)
  refine ⟨pushChain Θ 2 d, pushChain_mem Θ (fun p => ?_) d, ?_⟩
  · set p' : (ℝ × ℝ × ℝ) := (p.1, p.2.1, min p.2.2 (Real.log m - 1))
    have hexp : Real.exp p'.2.2 < m := by
      rw [← Real.exp_log hm]
      exact Real.exp_lt_exp.2 ((min_le_right _ _).trans_lt (sub_one_lt _))
    exact ⟨hpos _ ⟨p', hexp.trans_le hm4, rfl⟩,
      hsmall _ (by rw [ShiftedTube.norm_logPolar]; exact hexp)⟩
  · rw [← pushChain_singularBoundary, hd, pushChain_toChain]
    refine congrArg SingularSimplex.toChain (ContinuousMap.ext fun t => ?_)
    set s : unitInterval := ⟨t 1, stdSimplex.zero_le t 1, stdSimplex.le_one t 1⟩
    show S.logTube ((Γ s).1, (Γ s).2.1, min (Γ s).2.2 (Real.log m - 1)) = R.loop l s
    rw [min_eq_left (hdeep l ⟨hl'.1, hl'.2.trans (min_le_right _ _)⟩ s _ (hΓS s).1
      (hΓS s).2).le]
    exact (hΓS s).2

/-- If some weight is strictly between zero and one there is a point of each such weight on no
ribbon: one on an edge that leaves the subcomplex. -/
theorem exists_offWeight_eq_notMem_ribbons (hne : ∃ q,
    (T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C)) q ∈ Ioo (0 : ℝ) 1) {v : ℝ}
    (hv : v ∈ Ioo (0 : ℝ) 1) :
    ∃ q : M, (T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C)) q = v ∧ ∀ δ' ∈ Ioo (0 : ℝ) 1, ∀
        R : RibbonCycle F C δ',
      ∀ l ∈ Icc (0 : ℝ) 1, ∀ t, R.loop l t ≠ q := by
  classical
  obtain ⟨q, hq0, hq1⟩ := hne
  set D := Finset.univ.filter fun u => ¬F u ⊆ C
  set x := T'.homeo.symm q
  obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 x.2
  obtain ⟨b, hbD, hb⟩ : ∃ b ∈ D, x.1 b ≠ 0 := Finset.exists_ne_zero_of_sum_ne_zero hq0.ne'
  have hsum : ∑ u ∈ Dᶜ, x.1 u ≠ 0 := fun h => hq1.ne (by
    show ∑ u ∈ D, x.1 u = 1
    rw [← hxs.1.2, ← Finset.sum_add_sum_compl D x.1, h, add_zero])
  obtain ⟨a, haD, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  rw [Finset.mem_compl] at haD
  have has : a ∈ s := by_contra fun h => ha (hxs.2 a h)
  have hbs : b ∈ s := by_contra fun h => hb (hxs.2 b h)
  have hab : a ≠ b := fun e => haD (e ▸ hbD)
  let y : Fin T'.numVertices → ℝ := (1 - v) • Pi.single a 1 + v • Pi.single b 1
  have hy : y ∈ geometricRealization T'.complex := mem_iUnion₂.2 ⟨s, hs,
    convex_stdSimplex ℝ _ (single_mem_stdSimplex ℝ a) (single_mem_stdSimplex ℝ b)
      (sub_nonneg.2 hv.2.le) hv.1.le (sub_add_cancel 1 v),
    fun u hu => by simp [y, show u ≠ a from fun e => hu (e ▸ has),
      show u ≠ b from fun e => hu (e ▸ hbs)]⟩
  refine ⟨T'.homeo ⟨y, hy⟩, ?_, fun δ' hδ' R l hl t e => ?_⟩
  · rw [offWeight, T'.homeo.symm_apply_apply]
    show ∑ u ∈ D, y u = v
    simp [y, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_pi_single', haD, hbD]
  have hc : R.curve l t = y := by
    rw [← R.homeo_symm_loop hl t, e, T'.homeo.symm_apply_apply]
  have hlv : l = v := by
    rw [← R.sum_off_curve l t, hc]
    show ∑ u ∈ D, y u = v
    simp [y, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_pi_single', haD, hbD]
  have hout : ∀ u ∈ D, R.outerWeight t u = if u = b then 1 else 0 := fun u hu => by
    have h := congrFun hc u
    have hua : u ≠ a := fun e => haD (e ▸ hu)
    have hk : R.coreWeight t u = 0 := R.coreWeight_off t u (Finset.mem_filter.1 hu).2
    simp only [RibbonCycle.curve, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hk, mul_zero,
      zero_add, y, Pi.single_eq_of_ne hua, hlv] at h
    refine mul_left_cancel₀ hv.1.ne' (h.trans ?_)
    by_cases hub : u = b <;> simp [hub]
  have hlow : ∀ u ∈ middleVertices F C \ R.side, u ∈ D := fun u hu => R.lower_subset hu
  have hd := R.sum_outerWeight t
  rw [Finset.sum_congr rfl fun u hu => hout u (hlow u hu), Finset.sum_ite_eq'] at hd
  split_ifs at hd
  exacts [hδ'.2.ne hd.symm, hδ'.1.ne hd]

end Canon.SmoothTriangulation

end
