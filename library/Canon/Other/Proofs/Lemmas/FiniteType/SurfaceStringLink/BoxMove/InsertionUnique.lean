import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.InsertionFamily
import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.CurveReparam

/-!
# Tangles with the same points, and uniqueness of insertions

Tangles whose arcs run through the same points differ by a change of parameters, so they are
isotopic. An insertion in a given chart therefore gives one tangle up to isotopy.

## Main results

* `Canon.SlabTangle.isIsotopic_of_image_eq`
* `Canon.SlabTangle.IsInserted.arc_eq`: the components of an inserted tangle;
* `Canon.SlabTangle.IsInserted.isIsotopic`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function

namespace Canon.SlabTangle

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {n h m : ℕ}

/-- Tangles with the same arcs as sets are isotopic. -/
theorem isIsotopic_of_image_eq {γ γ' : SlabTangle n h}
    (heq : ∀ i, γ'.toFun i '' Icc 0 1 = γ.toFun i '' Icc 0 1) : γ.IsIsotopic γ' := by
  obtain ⟨δ, hδ, hv⟩ := γ.vertical
  obtain ⟨δ', hδ', hv'⟩ := γ'.vertical
  have hp : ∀ i, ∃ g : IntervalReparam, ∀ t ∈ Icc (0 : ℝ) 1, γ'.toFun i t = γ.toFun i (g.toFun t) :=
    fun i => by
    obtain ⟨r, g, hg⟩ := exists_intervalReparam (γ'.smooth i) (γ.smooth i) (γ'.deriv_ne_zero i)
      (γ.deriv_ne_zero i) (fun s hs t ht e => (γ.injective i i s hs t ht e).2) (heq i)
    obtain rfl : r = false := by
      by_contra hr
      have h0 := hg 0 (left_mem_Icc.2 zero_le_one)
      simp only [Bool.not_eq_false] at hr
      simp only [hr, if_true, sub_zero, g.map_zero] at h0
      rw [hv' i 1 (Or.inr (by linarith)), hv i 0 (Or.inl hδ)] at h0
      simpa using congrArg (fun x : V => x 2) h0
    exact ⟨g, fun t ht => by simpa using hg t ht⟩
  choose g hg using hp
  have hmono : ∀ i, StrictMono (g i).toFun := fun i => strictMono_of_deriv_pos (g i).deriv_pos
  -- near the ends the parameters agree
  obtain ⟨η, hη, hη'⟩ : ∃ η > (0 : ℝ), ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, t < η ∨ 1 - η < t →
      (g i).toFun t = t := by
    have h0 : ∀ i, ∀ᶠ t in 𝓝 (0 : ℝ), (g i).toFun t < δ ∧ t < δ' := fun i =>
      (((g i).smooth.continuous.tendsto' 0 0 (g i).map_zero).eventually_lt_const hδ).and
        (eventually_lt_nhds hδ')
    have h1 : ∀ i, ∀ᶠ t in 𝓝 (1 : ℝ), 1 - δ < (g i).toFun t ∧ 1 - δ' < t := fun i =>
      (((g i).smooth.continuous.tendsto' 1 1 (g i).map_one).eventually_const_lt (by linarith)).and
        (eventually_gt_nhds (by linarith))
    obtain ⟨a, ha, ha'⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 h0)
    obtain ⟨b, hb, hb'⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 h1)
    refine ⟨min a b, lt_min ha hb, fun i t ht hte => ?_⟩
    have key : t < δ' ∨ 1 - δ' < t → (g i).toFun t < δ ∨ 1 - δ < (g i).toFun t →
        (g i).toFun t = t := fun e1 e2 => by
      have e := hg i t ht
      rw [hv' i t e1, hv i _ e2] at e
      simpa using (congrArg (fun x : V => x 2) e).symm
    rcases hte with hte | hte
    · obtain ⟨c1, c2⟩ := ha' (show dist t 0 < a by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
        exact hte.trans_le (min_le_left _ _)) i
      exact key (Or.inl c2) (Or.inl c1)
    · obtain ⟨c1, c2⟩ := hb' (show dist t 1 < b by
        rw [Real.dist_eq, abs_of_nonpos (by linarith [ht.2])]
        linarith [min_le_right a b]) i
      exact key (Or.inr c2) (Or.inr c1)
  classical
  let G : Fin n → ℝ → ℝ := fun i t => if t ∈ Icc (0 : ℝ) 1 then (g i).toFun t else t
  have hGid : ∀ i t, t < η ∨ 1 - η < t → G i t = t := fun i t ht => by
    by_cases h : t ∈ Icc (0 : ℝ) 1
    · exact (if_pos h).trans (hη' i t h ht)
    · exact if_neg h
  have hGin : ∀ i t, t ∈ Ioo (0 : ℝ) 1 → G i =ᶠ[𝓝 t] (g i).toFun := fun i t ht => by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    exact if_pos (Ioo_subset_Icc_self hu)
  have hGend : ∀ i t, t ∉ Ioo (0 : ℝ) 1 → G i =ᶠ[𝓝 t] id := fun i t ht => by
    simp only [mem_Ioo, not_and_or, not_lt] at ht
    rcases ht with ht | ht
    · filter_upwards [eventually_lt_nhds (ht.trans_lt hη)] with u hu using hGid i u (Or.inl hu)
    · filter_upwards [eventually_gt_nhds (show 1 - η < t by linarith)] with u hu
        using hGid i u (Or.inr hu)
  have hGs : ∀ i, ContDiff ℝ ∞ (G i) := fun i => contDiff_iff_contDiffAt.2 fun t => by
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · exact (g i).smooth.contDiffAt.congr_of_eventuallyEq (hGin i t ht)
    · exact contDiffAt_id.congr_of_eventuallyEq (hGend i t ht)
  have hGd : ∀ i t, 0 < deriv (G i) t := fun i t => by
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · rw [(hGin i t ht).deriv_eq]
      exact (g i).deriv_pos t
    · rw [(hGend i t ht).deriv_eq]
      simp
  let φ : ℝ → Fin n → ℝ → ℝ := fun u i t =>
    (1 - Real.smoothTransition u) * t + Real.smoothTransition u * G i t
  have hφs : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => φ q.1 i q.2 := fun i =>
    ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul contDiff_snd).add
      ((Real.smoothTransition.contDiff.comp contDiff_fst).mul ((hGs i).comp contDiff_snd))
  have hφid : ∀ u i t, t < η ∨ 1 - η < t → φ u i t = t := fun u i t ht => by
    simp only [φ, hGid i t ht]
    ring
  have hφd : ∀ u i t, HasDerivAt (φ u i)
      ((1 - Real.smoothTransition u) * 1 + Real.smoothTransition u * deriv (G i) t) t :=
    fun u i t => ((hasDerivAt_id t).const_mul _).add
      ((((hGs i).differentiable (by simp) t).hasDerivAt).const_mul _)
  have hφpos : ∀ u i t, 0 < deriv (φ u i) t := fun u i t => by
    rw [(hφd u i t).deriv]
    rcases (Real.smoothTransition.nonneg u).eq_or_lt with e | e
    · simp [← e]
    · nlinarith [Real.smoothTransition.le_one u, mul_pos e (hGd i t)]
  have hφm : ∀ u i, StrictMono (φ u i) := fun u i => strictMono_of_deriv_pos (hφpos u i)
  have hφI : ∀ u i, ∀ t ∈ Icc (0 : ℝ) 1, φ u i t ∈ Icc (0 : ℝ) 1 := fun u i t ht =>
    ⟨(hφid u i 0 (Or.inl hη)) ▸ (hφm u i).monotone ht.1,
      (hφid u i 1 (Or.inr (by linarith))) ▸ (hφm u i).monotone ht.2⟩
  have hφO : ∀ u i, ∀ t ∈ Ioo (0 : ℝ) 1, φ u i t ∈ Ioo (0 : ℝ) 1 := fun u i t ht =>
    ⟨(hφid u i 0 (Or.inl hη)) ▸ hφm u i ht.1, (hφid u i 1 (Or.inr (by linarith))) ▸ hφm u i ht.2⟩
  let Ψ : ℝ → SlabTangle n h := fun u =>
    { toFun := fun i t => γ.toFun i (φ u i t)
      smooth := fun i => (γ.smooth i).comp ((hφs i).comp (contDiff_const.prodMk contDiff_id))
      deriv_ne_zero := fun i t ht => by
        have hd : HasDerivAt (fun t => γ.toFun i (φ u i t))
            (deriv (φ u i) t • deriv (γ.toFun i) (φ u i t)) t :=
          (((γ.smooth i).differentiable (by simp) _).hasDerivAt).scomp t
            ((hφd u i t).differentiableAt.hasDerivAt)
        rw [hd.deriv]
        exact smul_ne_zero (hφpos u i t).ne' (γ.deriv_ne_zero i _ (hφI u i t ht))
      vertical := ⟨min δ η, lt_min hδ hη, fun i t ht => by
        have ht' : (t < δ ∨ 1 - δ < t) ∧ (t < η ∨ 1 - η < t) := by
          rcases ht with ht | ht
          · exact ⟨Or.inl (ht.trans_le (min_le_left _ _)), Or.inl (ht.trans_le (min_le_right _ _))⟩
          · exact ⟨Or.inr (by linarith [min_le_left δ η]), Or.inr (by linarith [min_le_right δ η])⟩
        rw [hφid u i t ht'.2]
        exact hv i t ht'.1⟩
      mem_slab := fun i t ht => γ.mem_slab i _ (hφO u i t ht)
      injective := fun i j a ha b hb hab => by
        obtain ⟨rfl, e⟩ := γ.injective i j _ (hφI u i a ha) _ (hφI u j b hb) hab
        exact ⟨rfl, (hφm u i).injective e⟩
      avoids := fun i t ht => γ.avoids i _ (hφI u i t ht) }
  refine .rel _ _ ⟨Ψ, fun i => (γ.smooth i).comp (hφs i), ⟨min δ η, lt_min hδ hη,
    fun u i t ht => ?_⟩, fun i t ht => ⟨?_, ?_⟩⟩
  · show γ.toFun i (φ u i t) = _
    rcases ht with ht | ht
    · rw [hφid u i t (Or.inl (ht.trans_le (min_le_right _ _)))]
      exact hv i t (Or.inl (ht.trans_le (min_le_left _ _)))
    · rw [hφid u i t (Or.inr (by linarith [min_le_right δ η]))]
      exact hv i t (Or.inr (by linarith [min_le_left δ η]))
  · show γ.toFun i (φ 0 i t) = _
    simp [φ, Real.smoothTransition.zero_of_nonpos le_rfl]
  · show γ.toFun i (φ 1 i t) = _
    simp only [φ, Real.smoothTransition.one_of_one_le le_rfl, sub_self, zero_mul, zero_add, one_mul,
      G, if_pos ht]
    exact (hg i t ht).symm

/-- Arbitrarily near the bottom end of a slot the tangle is outside the box. -/
theorem Crosses.frequently_notMem {e : V → V} {obst : Finset (Fin m)} {γ : SlabTangle n h}
    (hc : Crosses e obst γ) {i : Fin n} {t₀ : ℝ} {p : Fin m}
    (ht₀ : γ.toFun i t₀ = e (slotLine p (-1))) :
    ∃ᶠ t in 𝓝 t₀, t ∈ Icc (0 : ℝ) 1 ∧ γ.toFun i t ∉ e '' slotBox m := by
  have hb₀ : γ.toFun i t₀ ∈ e '' slotBox m :=
    ⟨_, slotLine_mem_slotBox p (left_mem_Icc.2 (by norm_num)), ht₀.symm⟩
  have ht := hc.time_mem hb₀
  obtain ⟨Y, hY, hY₀, hev'⟩ := exists_chart (e := fun _ => e) (Ψ := fun _ => γ) (s₀ := 0)
    (hc.contDiff.comp contDiff_snd) (fun j => (γ.smooth j).comp contDiff_snd) (fun _ => hc) ht₀
  set y : ℝ → V := fun t => Y (0, t)
  have hy : ContDiffAt ℝ ∞ y t₀ := hY.comp t₀ (contDiffAt_const.prodMk contDiffAt_id)
  have hev : ∀ᶠ t in 𝓝 t₀, γ.toFun i t = e (y t) ∧
      (y t 2 ∈ Icc (-1 : ℝ) 2 → y t = slotLine p (y t 2)) :=
    (Continuous.prodMk_right (0 : ℝ)).continuousAt.eventually hev'
  intro hn
  have hin : ∀ᶠ t in 𝓝 t₀, y t 2 ∈ Icc (-1 : ℝ) 2 := by
    filter_upwards [hn, hev, Ioo_mem_nhds ht.1 ht.2] with t h1 h2 h3
    obtain ⟨x, hx, hxe⟩ := not_not.1 fun hh => h1 ⟨Ioo_subset_Icc_self h3, hh⟩
    exact hc.injective (hxe.trans h2.1) ▸ hx.2.2
  have hyd : HasDerivAt y (deriv y t₀) t₀ := (hy.differentiableAt (by simp)).hasDerivAt
  have hζd : HasDerivAt (fun t => y t 2) (deriv y t₀ 2) t₀ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t₀ hyd
  have hmin : IsLocalMin (fun t => y t 2) t₀ := hin.mono fun t h => by
    simpa [y, hY₀, slotLine_two] using h.1
  have hline : y =ᶠ[𝓝 t₀] fun t => slotLine p (y t 2) := (hev.and hin).mono fun t h => h.1.2 h.2
  have h0 : deriv y t₀ = 0 := by
    rw [(hyd.congr_of_eventuallyEq hline.symm).unique
      ((hasDerivAt_slotLine p _).scomp t₀ hζd), hmin.hasDerivAt_eq_zero hζd, zero_smul]
  have hcomp := ((hc.contDiff.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t₀ hyd
  rw [h0, map_zero] at hcomp
  exact γ.deriv_ne_zero i t₀ (Ioo_subset_Icc_self ht)
    (hcomp.congr_of_eventuallyEq (hev.mono fun t h => h.1)).deriv

/-- An inserted tangle has, on each component, the old points outside the box and in the box
the arcs that continue the slots on that component. -/
theorem IsInserted.arc_eq {e : V → V} {obst : Finset (Fin m)} {γ z : SlabTangle n h}
    {g : BraidGroup m} (hg : BraidGroup.toPerm g = 1) {X : Fin m → Set V}
    (hX : IsInsertion obst g X) (hz : IsInserted e obst X γ z) (i : Fin n) :
    z.toFun i '' Icc 0 1 = (γ.toFun i '' Icc 0 1 \ e '' slotBox m) ∪ e ''
      ⋃ p ∈ {p | p ∉ obst ∧ e (slotLine p (-1)) ∈ γ.toFun i '' Icc 0 1}, X p := by
  have hc := hz.crosses
  obtain ⟨A, hA, hXA⟩ := hX.exists_arcs hg
  have hclosed : ∀ i, IsClosed (z.toFun i '' Icc 0 1) := fun i =>
    ((isCompact_Icc).image (z.smooth i).continuous).isClosed
  -- the arc from a slot is on the component through its bottom end
  have hfoot : ∀ i, ∀ p ∉ obst, e (slotLine p (-1)) ∈ γ.toFun i '' Icc 0 1 →
      e '' X p ⊆ z.toFun i '' Icc 0 1 := fun i p hp ⟨τ, hτ, hi⟩ => by
    have hsub : e '' X p ⊆ z.image := fun y' hy' =>
      ((subset_of_eq hz.2.2.2.2.1.symm) (image_mono (subset_biUnion_of_mem (u := X) hp) hy')).1
    have hE : e (slotLine p (-1)) ∈ z.toFun i '' Icc 0 1 := by
      rw [← hi]
      exact (hclosed i).mem_of_frequently_of_tendsto
        ((hc.frequently_notMem hi).mono fun t ht =>
          ((subset_of_eq (hz.2.2.2.2.2 i)) ⟨mem_image_of_mem _ ht.1, ht.2⟩).1)
        ((γ.smooth i).continuous.tendsto τ)
    have hmem : e (slotLine p (-1)) ∈ e '' X p := by
      rw [hXA]
      exact ⟨_, ⟨-1, left_mem_Icc.2 (by norm_num), hA.straight p (-1) (by simp)⟩, rfl⟩
    have hconn : IsPreconnected (e '' X p) := by
      rw [hXA]
      exact (isPreconnected_Icc.image _ (hA.contDiff p).continuous.continuousOn).image _
        hc.contDiff.continuous.continuousOn
    refine (isPreconnected_iff_subset_of_disjoint_closed.1 hconn _ _ (hclosed i)
      (isClosed_iUnion_of_finite fun j : {j // j ≠ i} => hclosed j) (fun y' hy' => ?_)
      ?_).resolve_right fun hh => ?_
    · obtain ⟨j, hj⟩ := mem_iUnion.1 (hsub hy')
      by_cases hji : j = i
      · exact Or.inl (hji ▸ hj)
      · exact Or.inr (mem_iUnion.2 ⟨⟨j, hji⟩, hj⟩)
    · refine eq_empty_of_forall_notMem fun y' ⟨_, ⟨a, ha, hae⟩, h2⟩ => ?_
      obtain ⟨⟨j, hji⟩, b, hb, hbe⟩ := mem_iUnion.1 h2
      exact hji (z.injective j i b hb a ha (hbe.trans hae.symm)).1
    · obtain ⟨⟨j, hji⟩, b, hb, hbe⟩ := mem_iUnion.1 (hh hmem)
      obtain ⟨a, ha, hae⟩ := hE
      exact hji (z.injective j i b hb a ha (hbe.trans hae.symm)).1
  refine Subset.antisymm (fun y hy => ?_) (union_subset ?_ ?_)
  · by_cases hb : y ∈ e '' slotBox m
    · obtain ⟨v, hv, rfl⟩ := (subset_of_eq hz.2.2.2.2.1) ⟨mem_iUnion.2 ⟨i, hy⟩, hb⟩
      obtain ⟨p, hp, hvp⟩ := mem_iUnion₂.1 hv
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hc.straight.superset
        ⟨_, mem_iUnion₂.2 ⟨p, hp, -1, left_mem_Icc.2 (by norm_num), rfl⟩, rfl⟩).1
      obtain ⟨a, ha, hae⟩ := hfoot j p hp hj ⟨v, hvp, rfl⟩
      obtain ⟨b, hb', hbe⟩ := hy
      obtain rfl : i = j := (z.injective i j b hb' a ha (hbe.trans hae.symm)).1
      exact Or.inr ⟨v, mem_iUnion₂.2 ⟨p, ⟨hp, hj⟩, hvp⟩, rfl⟩
    · exact Or.inl ((subset_of_eq (hz.2.2.2.2.2 i).symm) ⟨hy, hb⟩)
  · exact fun y hy => ((subset_of_eq (hz.2.2.2.2.2 i)) hy).1
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨p, ⟨hp, hi⟩, hvp⟩ := mem_iUnion₂.1 hv
    exact hfoot i p hp hi ⟨v, hvp, rfl⟩

/-- An insertion gives one tangle up to isotopy. -/
theorem IsInserted.isIsotopic {e : V → V} {obst : Finset (Fin m)} {γ x y : SlabTangle n h}
    {g : BraidGroup m} (hg : BraidGroup.toPerm g = 1) {X : Fin m → Set V}
    (hX : IsInsertion obst g X) (hx : IsInserted e obst X γ x) (hy : IsInserted e obst X γ y) :
    x.IsIsotopic y :=
  isIsotopic_of_image_eq fun i => by rw [hx.arc_eq hg hX i, hy.arc_eq hg hX i]

end Canon.SlabTangle
