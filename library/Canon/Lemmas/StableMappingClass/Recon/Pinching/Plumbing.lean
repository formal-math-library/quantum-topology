/-
Plumbed curves are nearly within a nodal curve.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Compact.Converge
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.OfLe

/-!
# Plumbed curves

A smooth curve `D` is plumbed from nodal data when an almost conformal embedding of the data
minus discs at the pairs of points, carrying marks to marks, is completed by annuli in which the
two coordinates `u`, `v` at a pair satisfy `u v = t`.  Such a curve is nearly within the data.

## Main definitions

* `StableMappingClass.Recon.IsPlumbedBy`: the predicate.

## Main results

* `StableMappingClass.Recon.IsPlumbedBy.isNearlyWithinBy`
-/

open Set Function Metric Filter Topology StableMappingClass.Moduli
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace StableMappingClass.Recon

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {ι : Type*} {g n : ℕ}
  {z : (ι × Bool) ⊕ Fin n → OpenPartialHomeomorph X ℂ} {r ε : ℝ}

/-- The smooth curve `D` is **plumbed** from the data with coordinates `z` by `h`, with the
parameters `t` and the annuli `ψ`: outside the discs of radius `r` at the pairs `h` is an embedding
of dilatation at most `ε` carrying marks to marks, and the rest of `D` are the images of
`‖t k‖ / r ≤ ‖w‖ ≤ r`, on whose boundary `w` is the first and `t k / w` the second coordinate. -/
structure IsPlumbedBy (z : (ι × Bool) ⊕ Fin n → OpenPartialHomeomorph X ℂ) (r ε : ℝ)
    (D : StableNodalCurve g n) (h : X → D.carrier) (t : ι → ℂ) (ψ : ι → ℂ → D.carrier) :
    Prop where
  nodes_eq : D.nodes = 0
  /-- The parameters are not zero and small against the radius. -/
  ne_zero : ∀ k, t k ≠ 0
  norm_lt : ∀ k, ‖t k‖ < r ^ 2
  /-- The embedding is defined outside the discs at the pairs, also at the marks. -/
  exists_nhds : ∃ U, IsOpen U ∧ core (z ∘ Sum.inl) r ⊆ U ∧
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h U ∧ InjOn h U
  dilatation : HasDilatationLE h (core (z ∘ Sum.inl) r) ε
  mark : ∀ i, h ((z (.inr i)).symm 0) = D.mark i
  /-- The annuli are embedded and bounded by the two images of the circles of radius `r`. -/
  continuousOn : ∀ k, ContinuousOn (ψ k) (closedBall 0 r \ ball 0 (‖t k‖ / r))
  injOn : ∀ k, InjOn (ψ k) (closedBall 0 r \ ball 0 (‖t k‖ / r))
  outer : ∀ k, ∀ w : ℂ, ‖w‖ = r → ψ k w = h ((z (.inl (k, false))).symm w)
  inner : ∀ k, ∀ w : ℂ, ‖w‖ = ‖t k‖ / r → ψ k w = h ((z (.inl (k, true))).symm (t k / w))
  inter : ∀ k, ψ k '' (closedBall 0 r \ ball 0 (‖t k‖ / r)) ∩ h '' core (z ∘ Sum.inl) r ⊆
    h '' rim (z (.inl (k, false))) r ∪ h '' rim (z (.inl (k, true))) r
  disjoint : Pairwise (Disjoint on fun k => ψ k '' (closedBall 0 r \ ball 0 (‖t k‖ / r)))
  cover : h '' core (z ∘ Sum.inl) r ∪
    (⋃ k, ψ k '' (closedBall 0 r \ ball 0 (‖t k‖ / r))) = univ

variable {D : StableNodalCurve g n} {h : X → D.carrier} {t : ι → ℂ} {ψ : ι → ℂ → D.carrier}

/-- **A plumbed curve is nearly within the data.** -/
theorem IsPlumbedBy.isNearlyWithinBy (hP : IsPlumbedBy z r ε D h t ψ)
    {p : (ι × Bool) ⊕ Fin n → X} (hz : IsCoordinateSystem p z) (hr : r ∈ Ioc (0 : ℝ) 1) :
    IsNearlyWithinBy z r ε D h := by
  obtain ⟨hr0, hr1⟩ := hr
  obtain ⟨U, hU, hKU, hh, hinj⟩ := hP.exists_nhds
  set K := core (z ∘ Sum.inl) r
  set A : ι → Set ℂ := fun k => closedBall 0 r \ ball 0 (‖t k‖ / r)
  have hcK : core z r ⊆ K := fun x hx p => hx (.inl p)
  have hK : ∀ {v : ℂ} (i : Fin n), ‖v‖ ≤ r → (z (.inr i)).symm v ∈ K := fun {v} i hv p hx => by
    obtain ⟨u, hu, he⟩ := hx
    exact Sum.inl_ne_inr (hz.eq_of_symm_eq ((mem_ball_zero_iff.1 hu).le.trans hr1)
      (hv.trans hr1) he).1
  have hrim : ∀ s, rim (z s) r ⊆ core z r := hz.rim_subset_core hr1
  have hrimA : ∀ k b, h '' rim (z (.inl (k, b))) r ⊆ ψ k '' A k := by
    rintro k b _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hv
    have hle : ‖t k‖ / r < r := (div_lt_iff₀ hr0).2 (by nlinarith [hP.norm_lt k])
    rcases b with _ | _
    · exact ⟨v, ⟨mem_closedBall_zero_iff.2 hv.le, fun hlt =>
        ((mem_ball_zero_iff.1 hlt).trans hle).ne hv⟩, hP.outer k v hv⟩
    · have hn : ‖t k / v‖ = ‖t k‖ / r := by rw [norm_div, hv]
      refine ⟨t k / v, ⟨mem_closedBall_zero_iff.2 (hn.trans_le hle.le), fun hlt =>
        (mem_ball_zero_iff.1 hlt).ne hn⟩, ?_⟩
      rw [hP.inner k _ hn, div_div_cancel₀ (hP.ne_zero k)]
  -- the marks are off the necks
  have hmarkA : ∀ i k, ∀ {v : ℂ}, ‖v‖ ≤ r → h ((z (.inr i)).symm v) ∉ ψ k '' A k := by
    intro i k v hv hmem
    rcases hP.inter k ⟨hmem, mem_image_of_mem h (hK i hv)⟩ with h' | h' <;>
    · obtain ⟨x, hx, he⟩ := h'
      obtain rfl := hinj (hKU (hcK (hrim _ hx))) (hKU (hK i hv)) he
      obtain ⟨u, hu, hue⟩ := hx
      exact Sum.inl_ne_inr (hz.eq_of_symm_eq ((mem_sphere_zero_iff_norm.1 hu).trans_le hr1)
        (hv.trans hr1) hue).1
  have hspecial : D.branchSet = ∅ := by
    have : IsEmpty (Fin D.nodes) := ⟨fun k => (Fin.cast hP.nodes_eq k).elim0⟩
    simpa [StableNodalCurve.branchSet] using this
  refine ⟨U, fun k => ψ k '' A k, fun i => h '' ((z (.inr i)).symm '' closedBall 0 r), hU,
    hcK.trans hKU, hh, hinj, hP.dilatation.mono hcK le_rfl, ?_, fun k => ⟨Or.inl ?_, ?_⟩,
    fun i => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hspecial, empty_union, disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨i, hi⟩
    rw [← hP.mark i] at hi
    obtain rfl := hinj (hKU (hK i (norm_zero.trans_le hr0.le))) (hKU (hcK hx)) hi
    exact hx (.inr i) ⟨0, mem_ball_self hr0, rfl⟩
  · -- the neck
    have hle : ‖t k‖ / r < r := (div_lt_iff₀ hr0).2 (by nlinarith [hP.norm_lt k])
    have hlo : 0 < ‖t k‖ / r := div_pos (norm_pos_iff.2 (hP.ne_zero k)) hr0
    let ρ : Circle × I → ℝ := fun w => r + (w.2 : ℝ) * (‖t k‖ / r - r)
    let q : Circle × I → ℂ := fun w => (ρ w : ℂ) * w.1
    have hρ : ∀ w, ‖t k‖ / r ≤ ρ w ∧ ρ w ≤ r := fun w =>
      ⟨by nlinarith [w.2.2.1, w.2.2.2], by nlinarith [w.2.2.1, w.2.2.2]⟩
    have hn : ∀ w, ‖q w‖ = ρ w := fun w => by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (hlo.le.trans (hρ w).1)]
    have hq : ∀ w, q w ∈ A k := fun w =>
      ⟨mem_closedBall_zero_iff.2 ((hn w).trans_le (hρ w).2), fun hlt =>
        ((hn w).symm.trans_lt (mem_ball_zero_iff.1 hlt)).not_ge (hρ w).1⟩
    have hqc : Continuous q := by fun_prop
    let a : C(Circle × I, D.carrier) :=
      ⟨fun w => ψ k (q w), (hP.continuousOn k).comp_continuous hqc hq⟩
    have hlift : ∀ v : ℂ, ∀ s : I, ‖v‖ = r + (s : ℝ) * (‖t k‖ / r - r) →
        q (Jordan.dir v, s) = v := fun v s hv => by
      simp only [q, ρ, ← hv, norm_mul_dir]
    refine ⟨a, fun v w hvw => ?_, Subset.antisymm (range_subset_iff.2 fun w => ⟨_, hq w, rfl⟩) ?_,
      Subset.antisymm ?_ ?_, Subset.antisymm ?_ ?_, ?_⟩
    · have h1 : q v = q w := hP.injOn k (hq v) (hq w) hvw
      have h2 : ρ v = ρ w := by rw [← hn, ← hn, h1]
      refine Prod.ext (Circle.ext ?_) (Subtype.ext ?_)
      · exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hlo.trans_le (hρ v).1).ne')
          (h1.trans (by simp only [q, h2]))
      · exact mul_right_cancel₀ (sub_neg.2 hle).ne (add_left_cancel h2)
    · rintro _ ⟨v, ⟨hv, hv'⟩, rfl⟩
      rw [mem_closedBall_zero_iff] at hv
      rw [mem_ball_zero_iff, not_lt] at hv'
      have hd : (0 : ℝ) < r - ‖t k‖ / r := sub_pos.2 hle
      exact ⟨(Jordan.dir v, ⟨(r - ‖v‖) / (r - ‖t k‖ / r), div_nonneg (by linarith) hd.le,
        (div_le_one hd).2 (by linarith)⟩), congrArg (ψ k) (hlift v _ (by
          change ‖v‖ = r + (r - ‖v‖) / (r - ‖t k‖ / r) * (‖t k‖ / r - r)
          rw [← neg_sub r (‖t k‖ / r), mul_neg, div_mul_cancel₀ _ hd.ne']
          ring))⟩
    · rintro _ ⟨w, (hw : w.2 = 0), rfl⟩
      have : ‖q w‖ = r := by rw [hn]; simp [ρ, hw]
      exact ⟨_, ⟨q w, mem_sphere_zero_iff_norm.2 this, rfl⟩, (hP.outer k _ this).symm⟩
    · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hv
      refine ⟨(Jordan.dir v, 0), rfl, ?_⟩
      change ψ k (q _) = _
      rw [hlift v 0 (by simp [hv]), hP.outer k v hv]
    · rintro _ ⟨w, (hw : w.2 = 1), rfl⟩
      have : ‖q w‖ = ‖t k‖ / r := by rw [hn]; simp [ρ, hw]
      refine ⟨_, ⟨t k / q w, mem_sphere_zero_iff_norm.2 ?_, rfl⟩, (hP.inner k _ this).symm⟩
      rw [norm_div, this, div_div_cancel₀ (norm_ne_zero_iff.2 (hP.ne_zero k))]
    · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hv
      have hn' : ‖t k / v‖ = ‖t k‖ / r := by rw [norm_div, hv]
      refine ⟨(Jordan.dir (t k / v), 1), rfl, ?_⟩
      change ψ k (q _) = _
      rw [hlift _ 1 (by simp [hv]), hP.inner k _ hn', div_div_cancel₀ (hP.ne_zero k)]
    · rw [hspecial, empty_union, disjoint_left]
      rintro _ hmem ⟨i, rfl⟩
      rw [← hP.mark i] at hmem
      exact hmarkA i k (norm_zero.trans_le hr0.le) hmem
  · exact Subset.antisymm ((inter_subset_inter_right _ (image_mono hcK)).trans (hP.inter k))
      (union_subset (subset_inter (hrimA k false) (image_mono (hrim _)))
        (subset_inter (hrimA k true) (image_mono (hrim _))))
  · -- a marked disc
    have hm : ∀ v ∈ closedBall (0 : ℂ) r, (z (.inr i)).symm v ∈ U :=
      fun v hv => hKU (hK i (mem_closedBall_zero_iff.1 hv))
    have hscale : ∀ w : closedBall (0 : ℂ) 1, (r : ℂ) * w ∈ closedBall (0 : ℂ) r := fun w => by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      exact mul_le_of_le_one_right hr0.le (mem_closedBall_zero_iff.1 w.2)
    have hT : ∀ v ∈ closedBall (0 : ℂ) r, v ∈ (z (.inr i)).target := fun v hv =>
      (hz.1 _).2.2.2 (closedBall_subset_closedBall hr1 hv)
    let a : C(closedBall (0 : ℂ) 1, D.carrier) :=
      ⟨fun w => h ((z (.inr i)).symm (r * w)), hh.continuousOn.comp_continuous
        ((z (.inr i)).continuousOn_symm.comp_continuous (by fun_prop) fun w => hT _ (hscale w))
        fun w => hm _ (hscale w)⟩
    have hdiv : ∀ v : ℂ, ‖v‖ ≤ r → ∃ w : closedBall (0 : ℂ) 1, (r : ℂ) * w = v := fun v hv => by
      refine ⟨⟨v / r, ?_⟩, mul_div_cancel₀ v (Complex.ofReal_ne_zero.2 hr0.ne')⟩
      rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      exact (div_le_one hr0).2 hv
    refine ⟨a, fun v w hvw => ?_, Subset.antisymm
      (range_subset_iff.2 fun w => ⟨_, ⟨_, hscale w, rfl⟩, rfl⟩) ?_, Subset.antisymm ?_ ?_, ?_, ?_⟩
    · exact Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr0.ne')
        ((z (.inr i)).symm.injOn (hT _ (hscale v)) (hT _ (hscale w))
          (hinj (hm _ (hscale v)) (hm _ (hscale w)) hvw)))
    · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      obtain ⟨w, rfl⟩ := hdiv v (mem_closedBall_zero_iff.1 hv)
      exact ⟨w, rfl⟩
    · rintro _ ⟨w, (hw : ‖(w : ℂ)‖ = 1), rfl⟩
      refine ⟨_, ⟨(r : ℂ) * w, mem_sphere_zero_iff_norm.2 ?_, rfl⟩, rfl⟩
      rw [norm_mul, hw, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hv
      obtain ⟨w, rfl⟩ := hdiv v hv.le
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le] at hv
      exact ⟨w, (mul_eq_left₀ hr0.ne').1 hv, rfl⟩
    · change h ((z (.inr i)).symm ((r : ℂ) * 0)) = _
      rw [mul_zero, hP.mark]
    · rw [hspecial, empty_union]
      refine Subset.antisymm ?_ (singleton_subset_iff.2
        ⟨⟨_, ⟨0, mem_closedBall_self hr0.le, rfl⟩, hP.mark i⟩, mem_range_self i⟩)
      rintro _ ⟨⟨_, ⟨v, hv, rfl⟩, rfl⟩, j, hj⟩
      rw [← hP.mark j] at hj
      rw [mem_closedBall_zero_iff] at hv
      obtain ⟨hs, rfl⟩ := hz.eq_of_symm_eq (norm_zero.trans_le zero_le_one) (hv.trans hr1)
        (hinj (hKU (hK j (norm_zero.trans_le hr0.le))) (hKU (hK i hv)) hj)
      exact hP.mark i
  · refine Subset.antisymm ?_ (subset_inter (image_mono (image_mono sphere_subset_closedBall))
      (image_mono (hrim _)))
    rintro _ ⟨⟨_, ⟨v, hv, rfl⟩, rfl⟩, y, hy, he⟩
    rw [mem_closedBall_zero_iff] at hv
    obtain rfl := hinj (hKU (hcK hy)) (hKU (hK i hv)) he
    exact ⟨_, ⟨v, mem_sphere_zero_iff_norm.2
      (le_antisymm hv ((hz.symm_mem_core_iff hr1 (hv.trans hr1)).1 hy)), rfl⟩, rfl⟩
  · rintro (k | i) (k' | j) hne <;> simp only [Function.onFun, Sum.elim_inl, Sum.elim_inr]
    · exact hP.disjoint fun e => hne (congrArg Sum.inl e)
    · rw [disjoint_left]
      rintro _ hmem ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact hmarkA j k (mem_closedBall_zero_iff.1 hv) hmem
    · rw [disjoint_left]
      rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩ hmem
      exact hmarkA i k' (mem_closedBall_zero_iff.1 hv) hmem
    · rw [disjoint_left]
      rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩ ⟨_, ⟨v, hv, rfl⟩, he⟩
      rw [mem_closedBall_zero_iff] at hu hv
      exact hne (congrArg Sum.inr (Sum.inr_injective (hz.eq_of_symm_eq (hv.trans hr1)
        (hu.trans hr1) (hinj (hKU (hK j hv)) (hKU (hK i hu)) he)).1.symm))
  · refine eq_univ_of_univ_subset (hP.cover.symm.subset.trans (union_subset ?_ ?_))
    · rintro _ ⟨x, hx, rfl⟩
      by_cases hc : x ∈ core z r
      · exact Or.inl (Or.inl (mem_image_of_mem h hc))
      · obtain ⟨s, hs⟩ := not_forall.1 hc
        rcases s with p | i
        · exact absurd (not_not.1 hs) (hx p)
        · exact Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem h
            (image_mono ball_subset_closedBall (not_not.1 hs))⟩)
    · exact fun y hy => Or.inl (Or.inr hy)

end StableMappingClass.Recon
