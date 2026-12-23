import Canon.Other.Proofs.Lemmas.Manifold.Bordism.Signature
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Limits
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SublevelCycles

/-!
# Relative classes are supported in the middle

On a filling with an ordered Morse function only critical points of index at most one lie below
`a`, and only ones of index at least three above `b`. So every relative two-cocycle is, up to the
coboundary of a cochain vanishing on the boundary, zero on the simplices below `a` and on those
above `b`; and what lies between is spanned by one relative cycle for each middle critical point.
-/

noncomputable section

open Set Filter Module
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X] [ChartedSpace H X]

/-- At most as many negative squares of `-f` as are left by those of `f`. -/
theorem hessianIndex_neg_add_le [FiniteDimensional ℝ E] (f : X → ℝ) (x : X) :
    hessianIndex I (fun y ↦ -f y) x + hessianIndex I f x ≤ finrank ℝ E := by
  have e : chartHessian I (fun y ↦ -f y) x = -chartHessian I f x := by
    have e1 : fderiv ℝ ((fun y ↦ -f y) ∘ (extChartAt I x).symm) =
        -fderiv ℝ (f ∘ (extChartAt I x).symm) := funext fun z ↦ fderiv_neg
    rw [chartHessian, chartHessian, e1, fderiv_neg]
  have h := QuadraticForm.sigPos_add_sigNeg_add_radical
    (Q := LinearMap.BilinMap.toQuadraticMap (chartHessian I f x).toLinearMap₁₂)
  have hn : hessianIndex I (fun y ↦ -f y) x =
      sigPos (LinearMap.BilinMap.toQuadraticMap (chartHessian I f x).toLinearMap₁₂) := by
    rw [hessianIndex, e, ← sigNeg_neg]
    congr 1
  rw [hn, hessianIndex]
  omega

namespace Bordism

variable {M : ClosedOrientedManifold 3} (W : Bordism M (ClosedOrientedManifold.empty 3))
  {f : W.carrier → ℝ} {a b : ℝ}

theorem IsOrderedMorse.boundary_eq (hf : W.IsOrderedMorse f a b) :
    (collarModel 3).boundary W.carrier = f ⁻¹' {1} := by
  rw [hf.isAdapted.boundary_eq, hf.isAdapted.preimage_one, empty_union]

theorem IsOrderedMorse.isInteriorPoint (hf : W.IsOrderedMorse f a b) {x : W.carrier}
    (hx : f x < 1) :
    x ∉ (collarModel 3).boundary W.carrier ∧ (collarModel 3).IsInteriorPoint x := by
  have h : x ∉ (collarModel 3).boundary W.carrier := by
    rw [hf.boundary_eq W]; exact hx.ne
  exact ⟨h, by rwa [← (collarModel 3).compl_interior, mem_compl_iff, not_not] at h⟩

/-- Near the boundary relative cycles are null, as the collars retract onto it. -/
theorem exists_collar_vanishing
    (hf : IsAdaptedMorseFunction (collarModel 3) f ∅ W.inBoundary) :
    ∃ ε > 0, ∀ α : SingularSimplex W.carrier 2 → ℝ, IsClosedOn α univ →
      (∀ σ : SingularSimplex W.carrier 2,
        range σ ⊆ (collarModel 3).boundary W.carrier → α σ = 0) →
      VanishesOnRelCycles α ((collarModel 3).boundary W.carrier) {x | -f x < -1 + ε} := by
  obtain ⟨ε, hε, hcollar⟩ : ∃ ε > 0, ∀ x, -f x < -1 + ε → x ∈ range W.collars := by
    set C := (range W.collars)ᶜ
    have hC : IsCompact C := W.isOpenEmbedding_collars.isOpen_range.isClosed_compl.isCompact
    have hlt : ∀ x ∈ C, f x < 1 := fun x hx ↦ (hf.mem_Icc x).2.lt_of_ne fun e ↦ hx <| by
      have hxb : x ∈ f ⁻¹' {1} := e
      rw [hf.preimage_one] at hxb
      obtain ⟨q, hq⟩ := W.exists_collars_zero_eq (w := x) (hf.boundary_eq.ge (Or.inr hxb))
      exact ⟨_, hq⟩
    rcases C.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun x _ ↦
        Classical.byContradiction fun hx ↦ he.le (show x ∈ C from hx)⟩
    obtain ⟨x₀, hx₀, hmax⟩ := hC.exists_isMaxOn hne hf.isMorse.1.continuous.continuousOn
    refine ⟨1 - f x₀, sub_pos.2 (hlt x₀ hx₀), fun x hx ↦ Classical.byContradiction fun h ↦ ?_⟩
    have : f x ≤ f x₀ := hmax h
    linarith
  refine ⟨ε, hε, fun α hα hB z hz hzB ↦ ?_⟩
  obtain ⟨e, v, hv, rfl⟩ := W.exists_eq_boundary_add_of_collars
    (chainsWithin_mono (fun x hx ↦ hcollar x hx) hz) hzB
  rw [map_add, hα e (by simp [chainsWithin_univ]), evalChain_eq_zero_of_mem_chainsWithin hB hv,
    add_zero]

/-- The relative two-cycles of a filling are detected by finitely many. -/
theorem exists_relCycles_univ (hf : IsAdaptedMorseFunction (collarModel 3) f ∅ W.inBoundary) :
    ∃ 𝒟 : Finset (singularChains W.carrier 2),
      ∀ α : SingularSimplex W.carrier 2 → ℝ, IsClosedOn α univ →
        (∀ σ : SingularSimplex W.carrier 2,
          range σ ⊆ (collarModel 3).boundary W.carrier → α σ = 0) →
        (∀ D ∈ 𝒟, evalChain α D = 0) →
        VanishesOnRelCycles α ((collarModel 3).boundary W.carrier) univ := by
  obtain ⟨ε, hε, hstart⟩ := W.exists_collar_vanishing hf
  have hone : ∀ x, f x = 1 ↔ x ∈ (collarModel 3).boundary W.carrier := fun x ↦ by
    rw [hf.boundary_eq, empty_union, ← hf.preimage_one]; rfl
  have hset : {x | IsCriticalPoint (collarModel 3) (fun y ↦ -f y) x} =
      {x | IsCriticalPoint (collarModel 3) f x} := Set.ext fun x ↦ isCriticalPoint_neg_iff
  have hlt : -1 + min ε 1 ≤ 1 := by linarith [min_le_right ε 1]
  obtain ⟨𝒟, -, -, hspan⟩ := exists_relCycles_sublevel (g := fun x ↦ -f x)
    (B := (collarModel 3).boundary W.carrier) (O := univ)
    ⟨hf.isMorse.1.neg, fun x hx ↦ (hf.isMorse.2 x (isCriticalPoint_neg_iff.1 hx)).neg⟩
    (hset ▸ hf.finite_criticalPoints)
    (hset ▸ fun x hx y hy h ↦ hf.injOn_criticalPoints hx hy (neg_injective h))
    ((collarModel 3).isClosed_boundary (n := ∞) (by simp))
    (fun Φ hΦ x hx u ↦ by rwa [hΦ.fixed x hx]) hlt (subset_univ _)
    (fun x hx ↦ by
      have h : x ∉ (collarModel 3).boundary W.carrier := fun h ↦ by
        rw [(hone x).2 h] at hx; linarith [hx.1, lt_min hε one_pos]
      exact ⟨h, by rwa [← (collarModel 3).compl_interior, mem_compl_iff, not_not] at h⟩)
    fun x hx ↦ by
      show -f x < -1 + min ε 1
      rw [(hone x).2 hx]
      linarith [lt_min hε one_pos]
  refine ⟨𝒟, fun α hα hB hzero ↦ (hspan α hα hB ((hstart α hα hB).mono fun x hx ↦
    (show -f x < -1 + min ε 1 from hx).trans_le (by linarith [min_le_left ε 1])) hzero).mono
      fun x _ ↦ show -f x < 1 by linarith [(hf.mem_Icc x).1]⟩

variable {α : SingularSimplex W.carrier 2 → ℝ}

/-- Relative cycles in the part above `b` are null. -/
theorem IsOrderedMorse.vanishesOnRelCycles_above (hf : W.IsOrderedMorse f a b)
    (hα : IsClosedOn α univ)
    (hB : ∀ σ : SingularSimplex W.carrier 2,
      range σ ⊆ (collarModel 3).boundary W.carrier → α σ = 0) :
    VanishesOnRelCycles α ((collarModel 3).boundary W.carrier) {x | b ≤ f x} := by
  have hfc : Continuous f := hf.isAdapted.isMorse.1.continuous
  have hF : IsClosed ((collarModel 3).boundary W.carrier) :=
    (collarModel 3).isClosed_boundary (n := ∞) (by simp)
  -- below `b` nothing critical is reached for a short while
  obtain ⟨δ, hδ, hband⟩ : ∃ δ > 0, ∀ v ∈ Metric.ball b δ,
      ∀ x, IsCriticalPoint (collarModel 3) f x → f x ≠ v := by
    have hc := (hf.isAdapted.finite_criticalPoints.image f).isClosed.isOpen_compl.mem_nhds
      (show b ∉ f '' {x | IsCriticalPoint (collarModel 3) f x} from
        fun ⟨x, hx, h⟩ ↦ (hf.ne_value x hx).2 h)
    obtain ⟨δ, hδ, h⟩ := Metric.mem_nhds_iff.1 hc
    exact ⟨δ, hδ, fun v hv x hx e ↦ h hv ⟨x, hx, e⟩⟩
  obtain ⟨ε, hε, hstart⟩ := W.exists_collar_vanishing hf.isAdapted
  set s := -1 + min ε (1 - b) with hs
  set t := -b + min δ b with ht
  have hb0 : 0 < b := hf.zero_lt.trans hf.lt
  have hst : s ≤ t := by
    rw [hs, ht]; linarith [min_le_right ε (1 - b), le_min hδ.le hb0.le]
  have hgM : IsMorseFunction (collarModel 3) fun x ↦ -f x :=
    ⟨hf.isAdapted.isMorse.1.neg,
      fun x hx ↦ (hf.isAdapted.isMorse.2 x (isCriticalPoint_neg_iff.1 hx)).neg⟩
  have hcrit : {x | IsCriticalPoint (collarModel 3) (fun y ↦ -f y) x} =
      {x | IsCriticalPoint (collarModel 3) f x} := Set.ext fun x ↦ isCriticalPoint_neg_iff
  have hBs : (collarModel 3).boundary W.carrier ⊆ {x | -f x < s} := fun x hx ↦ by
    rw [hf.boundary_eq W] at hx
    show -f x < -1 + min ε (1 - b)
    rw [show f x = 1 from hx]
    linarith [lt_min hε (sub_pos.2 hf.lt_one)]
  obtain ⟨𝒟, hcard, -, hspan⟩ := exists_relCycles_sublevel (g := fun x ↦ -f x) hgM
    (hcrit ▸ hf.isAdapted.finite_criticalPoints)
    (hcrit ▸ fun x hx y hy h ↦ hf.isAdapted.injOn_criticalPoints hx hy (neg_injective h)) hF
    (fun Φ hΦ x hx u ↦ by rwa [hΦ.fixed x hx]) hst (subset_univ _)
    (fun x hx ↦ hf.isInteriorPoint W (by
      linarith [hx.1, lt_min hε (sub_pos.2 hf.lt_one)]))
    hBs
  have hnone : {x | IsCriticalPoint (collarModel 3) (fun y ↦ -f y) x ∧ -f x ∈ Ico s t ∧
      hessianIndex (collarModel 3) (fun y ↦ -f y) x = 2} = ∅ :=
    eq_empty_iff_forall_notMem.2 fun x ⟨hc, hx, hi⟩ ↦ by
      rw [isCriticalPoint_neg_iff] at hc
      rcases le_or_gt (f x) b with h | h
      · refine hband (f x) ?_ x hc rfl
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hx.2, min_le_left δ b]
      · have h1 := hessianIndex_neg_add_le (I := collarModel 3) f x
        have h2 := hf.index_high x hc h
        have h3 : finrank ℝ (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1)) = 4 := by simp
        omega
  rw [hnone, ncard_empty, Nat.le_zero, Finset.card_eq_zero] at hcard
  subst hcard
  refine (hspan α hα hB ?_ fun D hD ↦ absurd hD (Finset.notMem_empty D)).mono fun x hx ↦ ?_
  · exact (hstart α hα hB).mono fun x hx ↦
      (show -f x < s from hx).trans_le (by rw [hs]; linarith [min_le_left ε (1 - b)])
  · show -f x < -b + min δ b
    linarith [show b ≤ f x from hx, lt_min hδ hb0]

/-- Cycles in the part below `a` are null. -/
theorem IsOrderedMorse.vanishesOnRelCycles_below (hf : W.IsOrderedMorse f a b)
    (hα : IsClosedOn α univ) : VanishesOnRelCycles α ∅ {x | f x ≤ a} := by
  have hF : IsClosed ((collarModel 3).boundary W.carrier) :=
    (collarModel 3).isClosed_boundary (n := ∞) (by simp)
  obtain ⟨δ, hδ, hband⟩ : ∃ δ > 0, ∀ v ∈ Metric.ball a δ,
      ∀ x, IsCriticalPoint (collarModel 3) f x → f x ≠ v := by
    have hc := (hf.isAdapted.finite_criticalPoints.image f).isClosed.isOpen_compl.mem_nhds
      (show a ∉ f '' {x | IsCriticalPoint (collarModel 3) f x} from
        fun ⟨x, hx, h⟩ ↦ (hf.ne_value x hx).1 h)
    obtain ⟨δ, hδ, h⟩ := Metric.mem_nhds_iff.1 hc
    exact ⟨δ, hδ, fun v hv x hx e ↦ h hv ⟨x, hx, e⟩⟩
  set t := a + min δ (1 - a) with ht
  have ha1 : a < 1 := hf.lt.trans hf.lt_one
  obtain ⟨𝒟, hcard, -, hspan⟩ := exists_relCycles_sublevel (B := (∅ : Set W.carrier))
    hf.isAdapted.isMorse hf.isAdapted.finite_criticalPoints hf.isAdapted.injOn_criticalPoints hF
    (fun _ _ x hx ↦ hx.elim) (s := 0) (t := t)
    (by rw [ht]; linarith [hf.zero_lt, le_min hδ.le (sub_nonneg.2 ha1.le)]) (subset_univ _)
    (fun x hx ↦ hf.isInteriorPoint W (by linarith [hx.2, min_le_right δ (1 - a)]))
    (empty_subset _)
  have hnone : {x | IsCriticalPoint (collarModel 3) f x ∧ f x ∈ Ico 0 t ∧
      hessianIndex (collarModel 3) f x = 2} = ∅ :=
    eq_empty_iff_forall_notMem.2 fun x ⟨hc, hx, hi⟩ ↦ by
      rcases lt_or_ge (f x) a with h | h
      · have := hf.index_low x hc h
        omega
      · refine hband (f x) ?_ x hc rfl
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hx.2, min_le_left δ (1 - a)]
  rw [hnone, ncard_empty, Nat.le_zero, Finset.card_eq_zero] at hcard
  subst hcard
  refine (hspan α hα (fun σ hσ ↦ absurd (hσ ⟨simplexVertex 0, rfl⟩) (notMem_empty _)) ?_
    fun D hD ↦ absurd hD (Finset.notMem_empty D)).mono fun x hx ↦ ?_
  · intro z hz _
    rw [show {x | f x < 0} = (∅ : Set W.carrier) from eq_empty_iff_forall_notMem.2 fun x hx ↦
      not_lt.2 (hf.isAdapted.mem_Icc x).1 hx, chainsWithin_empty, AddSubgroup.mem_bot] at hz
    rw [hz, map_zero]
  · show f x < a + min δ (1 - a)
    linarith [show f x ≤ a from hx, lt_min hδ (sub_pos.2 ha1)]

/-- Every relative cocycle is, up to a coboundary of a cochain vanishing on the boundary, zero
below `a` and above `b`. -/
theorem IsOrderedMorse.exists_sub_coboundary_eq_zero (hf : W.IsOrderedMorse f a b)
    (hα : α ∈ relativeTwoCocycles ((collarModel 3).boundary W.carrier)) :
    ∃ β : SingularSimplex W.carrier 1 → ℝ,
      (∀ σ : SingularSimplex W.carrier 1,
        range σ ⊆ (collarModel 3).boundary W.carrier → β σ = 0) ∧
      ∀ σ : SingularSimplex W.carrier 2, range σ ⊆ {x | f x ≤ a} ∨ range σ ⊆ {x | b ≤ f x} →
        α σ = evalChain β (singularBoundary W.carrier 1 σ.toChain) := by
  have hclosed : IsClosedOn α univ := fun c _ ↦
    DFunLike.congr_fun (singularChains_addHom_ext (f := (evalChain α).comp
      (singularBoundary W.carrier 2)) (g := 0) fun τ ↦ by
        rw [AddMonoidHom.comp_apply, singularBoundary_toChain, map_sum, AddMonoidHom.zero_apply,
          ← hα.1 τ]
        exact Finset.sum_congr rfl fun i _ ↦ by simp) c
  have hfc : Continuous f := hf.isAdapted.isMorse.1.continuous
  have hsub : (collarModel 3).boundary W.carrier ⊆ {x | b ≤ f x} := fun x hx ↦ by
    rw [hf.boundary_eq W] at hx
    exact hf.lt_one.le.trans_eq (show f x = 1 from hx).symm
  have hd : Disjoint {x | f x ≤ a} {x | b ≤ f x} := disjoint_left.2 fun x h h' ↦
    absurd (le_trans h' h) (not_le.2 hf.lt)
  have hlow : VanishesOnRelCycles α ((collarModel 3).boundary W.carrier) {x | f x ≤ a} := by
    intro z hz hzB
    refine hf.vanishesOnRelCycles_below W hclosed z hz ?_
    have := mem_chainsWithin_inter (singularBoundary_mem_chainsWithin hz)
      (chainsWithin_mono hsub hzB)
    rwa [hd.inter_eq] at this
  obtain ⟨β, hβ, h⟩ := (VanishesOnRelCycles.union_of_isClosed
    (isClosed_le hfc continuous_const) (isClosed_le continuous_const hfc) hd hsub hlow
    (hf.vanishesOnRelCycles_above W hclosed hα.2)).exists_primitive
  exact ⟨β, hβ, fun σ hσ ↦ (h σ (hσ.elim (fun h ↦ h.trans subset_union_left)
    fun h ↦ h.trans subset_union_right)).symm⟩

/-- Between `a` and `t < 1` the relative cycles are spanned by one for each middle critical
point. -/
theorem IsOrderedMorse.exists_middle_cycles (hf : W.IsOrderedMorse f a b) {t : ℝ} (hat : a < t)
    (ht1 : t ≤ 1) (hcrit : ∀ x, IsCriticalPoint (collarModel 3) f x → f x ∉ Ico b t) :
    ∃ 𝒟 : Finset (singularChains W.carrier 2),
      𝒟.card ≤ {x | IsCriticalPoint (collarModel 3) f x ∧ f x ∈ Ioo a b}.ncard ∧
      (∀ D ∈ 𝒟, D ∈ chainsWithin {x | f x < t} 2 ∧
        singularBoundary W.carrier 1 D ∈ chainsWithin {x | f x ≤ a} 1) ∧
      ∀ α : SingularSimplex W.carrier 2 → ℝ, IsClosedOn α {x | f x < t} →
        (∀ σ : SingularSimplex W.carrier 2, range σ ⊆ {x | f x ≤ a} → α σ = 0) →
        (∀ D ∈ 𝒟, evalChain α D = 0) →
        VanishesOnRelCycles α {x | f x ≤ a} {x | f x < t} := by
  have hF : IsClosed ((collarModel 3).boundary W.carrier) :=
    (collarModel 3).isClosed_boundary (n := ∞) (by simp)
  have ha1 : a < 1 := hf.lt.trans hf.lt_one
  have hkeep : ∀ Φ, IsPush f ((collarModel 3).boundary W.carrier) Φ →
      ∀ x ∈ {x | f x ≤ a}, ∀ u, Φ (x, u) ∈ {x | f x ≤ a} :=
    fun Φ hΦ x hx u ↦ (hΦ.le x u).trans hx
  obtain ⟨ε, hε, Φ, hΦ, hlow⟩ := exists_push_below hf.isAdapted.isMorse.1 hF (t := a)
    (Q := ∅) isOpen_empty fun x hx _ ↦
      ⟨(hf.isInteriorPoint W (hx ▸ ha1)).1, (hf.isInteriorPoint W (hx ▸ ha1)).2,
        fun h ↦ (hf.ne_value x h).1 hx⟩
  set s := a + min ε (t - a) with hs
  have has : a < s := by rw [hs]; linarith [lt_min hε (sub_pos.2 hat)]
  have hst : s ≤ t := by rw [hs]; linarith [min_le_right ε (t - a)]
  obtain ⟨𝒟, hcard, hD, hspan⟩ := exists_relCycles_sublevel (B := {x | f x ≤ a})
    hf.isAdapted.isMorse hf.isAdapted.finite_criticalPoints hf.isAdapted.injOn_criticalPoints hF
    hkeep hst subset_rfl (fun x hx ↦ hf.isInteriorPoint W (hx.2.trans_le ht1))
    fun x hx ↦ (show f x ≤ a from hx).trans_lt has
  refine ⟨𝒟, hcard.trans (ncard_le_ncard (fun x hx ↦ ⟨hx.1, ?_, ?_⟩)
    (hf.isAdapted.finite_criticalPoints.subset fun x hx ↦ hx.1)), hD,
    fun α hα hB hzero ↦ hspan α hα hB ?_ hzero⟩
  · exact lt_of_lt_of_le has hx.2.1.1
  · exact not_le.1 fun h ↦ hcrit x hx.1 ⟨h, hx.2.1.2⟩
  · have h0 : VanishesOnRelCycles α {x | f x ≤ a} {x | f x ≤ a} :=
      fun z hz _ ↦ evalChain_eq_zero_of_mem_chainsWithin hB hz
    refine h0.of_deformation hα hB Φ hΦ.apply_zero (fun x hx ↦ ?_)
      (fun x hx u ↦ (hΦ.le x u).trans_lt ((show f x < s from hx).trans_le hst)) (hkeep Φ hΦ)
    exact ((hlow x ((show f x < s from hx).trans_le
      (by rw [hs]; linarith [min_le_left ε (t - a)]))).resolve_right (notMem_empty _)).le

/-- Between `t ≥ 0` and `b` the cycles relative to the part above `b` are spanned by one for each
middle critical point. -/
theorem IsOrderedMorse.exists_middle_cycles_above (hf : W.IsOrderedMorse f a b) {t : ℝ}
    (htb : t < b) (hcrit : ∀ x, IsCriticalPoint (collarModel 3) f x → f x ∉ Ioc t a) :
    ∃ 𝒟 : Finset (singularChains W.carrier 2),
      𝒟.card ≤ {x | IsCriticalPoint (collarModel 3) f x ∧ f x ∈ Ioo a b}.ncard ∧
      (∀ D ∈ 𝒟, D ∈ chainsWithin {x | t < f x} 2 ∧
        singularBoundary W.carrier 1 D ∈ chainsWithin {x | b ≤ f x} 1) ∧
      ∀ α : SingularSimplex W.carrier 2 → ℝ, IsClosedOn α {x | t < f x} →
        (∀ σ : SingularSimplex W.carrier 2, range σ ⊆ {x | b ≤ f x} → α σ = 0) →
        (∀ D ∈ 𝒟, evalChain α D = 0) →
        VanishesOnRelCycles α {x | b ≤ f x} {x | t < f x} := by
  have hF : IsClosed ((collarModel 3).boundary W.carrier) :=
    (collarModel 3).isClosed_boundary (n := ∞) (by simp)
  have hgM : IsMorseFunction (collarModel 3) fun x ↦ -f x :=
    ⟨hf.isAdapted.isMorse.1.neg,
      fun x hx ↦ (hf.isAdapted.isMorse.2 x (isCriticalPoint_neg_iff.1 hx)).neg⟩
  have hset : {x | IsCriticalPoint (collarModel 3) (fun y ↦ -f y) x} =
      {x | IsCriticalPoint (collarModel 3) f x} := Set.ext fun x ↦ isCriticalPoint_neg_iff
  have hkeep : ∀ Φ, IsPush (fun x ↦ -f x) ((collarModel 3).boundary W.carrier) Φ →
      ∀ x ∈ {x | b ≤ f x}, ∀ u, Φ (x, u) ∈ {x | b ≤ f x} :=
    fun Φ hΦ x hx u ↦ le_trans hx (neg_le_neg_iff.1 (hΦ.le x u))
  have hneg : {x | -f x < -t} = {x | t < f x} :=
    Set.ext fun x ↦ show -f x < -t ↔ t < f x from neg_lt_neg_iff
  obtain ⟨ε, hε, Φ, hΦ, hlow⟩ := exists_push_below hgM.1 hF (t := -b) (Q := ∅) isOpen_empty
    fun x hx _ ↦ by
      have hxb : f x = b := neg_injective hx
      exact ⟨(hf.isInteriorPoint W (hxb ▸ hf.lt_one)).1, (hf.isInteriorPoint W (hxb ▸ hf.lt_one)).2,
        fun h ↦ (hf.ne_value x (isCriticalPoint_neg_iff.1 h)).2 hxb⟩
  set s := -b + min ε (b - t) with hs
  have hbs : -b < s := by rw [hs]; linarith [lt_min hε (sub_pos.2 htb)]
  have hst : s ≤ -t := by rw [hs]; linarith [min_le_right ε (b - t)]
  obtain ⟨𝒟, hcard, hD, hspan⟩ := exists_relCycles_sublevel (B := {x | b ≤ f x})
    (O := {x | t < f x}) hgM (hset ▸ hf.isAdapted.finite_criticalPoints)
    (hset ▸ fun x hx y hy h ↦ hf.isAdapted.injOn_criticalPoints hx hy (neg_injective h)) hF
    hkeep hst hneg.le
    (fun x hx ↦ hf.isInteriorPoint W (by linarith [hx.1, hf.lt_one]))
    fun x hx ↦ (neg_le_neg (show b ≤ f x from hx)).trans_lt hbs
  rw [hneg] at hD hspan
  refine ⟨𝒟, hcard.trans (ncard_le_ncard (fun x hx ↦ ?_)
    (hf.isAdapted.finite_criticalPoints.subset fun x hx ↦ hx.1)), hD,
    fun α hα hB hzero ↦ hspan α hα hB ?_ hzero⟩
  · have hc := isCriticalPoint_neg_iff.1 hx.1
    refine ⟨hc, not_le.1 fun h ↦ hcrit x hc ⟨by linarith [hx.2.1.2], h⟩, ?_⟩
    linarith [hx.2.1.1]
  · have h0 : VanishesOnRelCycles α {x | b ≤ f x} {x | b ≤ f x} :=
      fun z hz _ ↦ evalChain_eq_zero_of_mem_chainsWithin hB hz
    refine h0.of_deformation hα hB Φ hΦ.apply_zero (fun x hx ↦ ?_) (fun x hx u ↦ ?_) (hkeep Φ hΦ)
    · exact neg_le_neg_iff.1 (((hlow x ((show -f x < s from hx).trans_le
        (by rw [hs]; linarith [min_le_left ε (b - t)]))).resolve_right (notMem_empty _)).le)
    · exact neg_lt_neg_iff.1 ((hΦ.le x u).trans_lt ((show -f x < s from hx).trans_le hst))

end Bordism

end Canon

end
