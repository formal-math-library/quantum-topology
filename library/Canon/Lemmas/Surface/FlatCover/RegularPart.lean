/-
The regular points of a connected open set of a flat structure.
-/
import Canon.Lemmas.Surface.FlatCover.Star
import Mathlib.Data.Int.SuccPred

/-!
# Regular parts

A punctured star is connected, so the singular points do not disconnect: an open set which is
closed among the regular points of a connected open set and meets it contains all its regular
points.

* `Surface.FlatCover.isPreconnected_puncturedStar`,
  `Surface.FlatCover.mem_of_isClosed_in_regular`.
-/

open Complex Filter Topology Set

namespace Surface

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G] [MulAction G X] {D : FlatCover G X}

namespace FlatCover

/-- A punctured star is connected. -/
theorem isPreconnected_puncturedStar (q : D.Special) {s : ℝ} (hs : 0 < s) (hs' : s ≤ D.radius) :
    IsPreconnected (⋃ k, D.quarter q k '' quarterDisc s) := by
  have hcont : ∀ k, ContinuousOn (D.quarter q k) (quarterDisc s) := fun k => by
    have := (D.quarter_natural q k).continuousOn.comp (f := fun z : ℂ => I ^ k * z)
      (by fun_prop) fun z hz => mem_image_of_mem _ (quarterDisc_mono hs' hz)
    exact this.congr fun z _ => by simp [mul_div_cancel_left₀ _ (zpow_ne_zero k I_ne_zero)]
  refine IsPreconnected.iUnion_of_chain
    (fun k => (convex_quarterDisc s).isPreconnected.image _ (hcont k))
    fun k => ?_
  have hhalf : ‖((s / 2 : ℝ) : ℂ)‖ < s := by
    rw [norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  refine ⟨D.quarter q k ((s / 2 : ℝ) * I), mem_image_of_mem _ ⟨by simp, by simp; linarith, ?_, ?_⟩,
    ((s / 2 : ℝ) : ℂ), ⟨by simp; linarith, by simp, ?_, hhalf⟩, ?_⟩
  · exact mul_ne_zero (ofReal_ne_zero.2 (by linarith)) I_ne_zero
  · rwa [norm_mul, norm_I, mul_one]
  · exact ofReal_ne_zero.2 (by linarith)
  · rw [Order.succ_eq_add_one]
    exact (D.quarter_glue q k (s / 2) (by linarith) (by linarith)).symm

/-- An open set which is closed among the regular points of a connected open set, and meets it,
contains all its regular points. -/
theorem mem_of_isClosed_in_regular {V A : Set X} (hV : IsPreconnected V) (hVo : IsOpen V)
    (hA : IsOpen A) (hne : (V ∩ A).Nonempty)
    (hcl : ∀ x ∈ V, (∀ q, D.point q ≠ some x) → x ∈ closure A → x ∈ A) {x : X} (hx : x ∈ V)
    (hxr : ∀ q, D.point q ≠ some x) : x ∈ A := by
  set B := A ∪ {y | (∃ q, D.point q = some y) ∧ ∀ᶠ w in 𝓝[≠] y, w ∈ A}
  have hBo : IsOpen B := by
    rw [isOpen_iff_mem_nhds]
    rintro y (hy | ⟨hq, hy⟩)
    · exact mem_of_superset (hA.mem_nhds hy) subset_union_left
    · obtain ⟨U, hU, hyU, hsub⟩ := mem_nhdsWithin.1 hy
      refine mem_of_superset (hU.mem_nhds hyU) fun w hw => ?_
      rcases eq_or_ne w y with rfl | hwy
      · exact Or.inr ⟨hq, hy⟩
      · exact Or.inl (hsub ⟨hw, hwy⟩)
  -- the quarters at a singular point show that it is not isolated
  have hnb : ∀ (q : D.Special) (y : X), D.point q = some y → (𝓝[≠] y).NeBot := by
    intro q y hq
    have hmaps : ∀ᶠ t : ℝ in 𝓝[>] 0, (t : ℂ) ∈ quarterDisc D.radius := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds D.radius_pos)]
        with t (ht : 0 < t) (ht' : t < D.radius)
      exact ⟨by simpa using ht.le, by simp, ofReal_ne_zero.2 ht.ne',
        by rwa [norm_real, Real.norm_of_nonneg ht.le]⟩
    have h : Tendsto (fun t : ℝ => D.quarter q 0 t) (𝓝[>] 0) (𝓝[≠] y) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact (D.tendsto_point q y hq 0).comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            ((continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left nhdsWithin_le_nhds) hmaps)
      · filter_upwards [hmaps] with t ht e
        exact D.quarter_ne_point q 0 ht hq (mem_singleton_iff.1 e)
    exact h.neBot
  suffices hVB : V ⊆ B from (hVB hx).resolve_right fun h => h.1.elim hxr
  have hBcl : closure B ⊆ closure A := closure_minimal
    (union_subset subset_closure fun y ⟨⟨q, hq⟩, hy⟩ => by
      have := hnb q y hq
      exact mem_closure_of_tendsto (b := 𝓝[≠] y) (f := id)
        (tendsto_id.mono_left nhdsWithin_le_nhds) hy) isClosed_closure
  refine hV.subset_of_closure_inter_subset hBo (hne.mono (inter_subset_inter_right _
    subset_union_left)) fun y hy => ?_
  obtain ⟨hyc, hyV⟩ := hy
  by_cases hyA : y ∈ A
  · exact Or.inl hyA
  by_cases hys : ∀ q, D.point q ≠ some y
  · exact Or.inl (hcl y hyV hys (hBcl hyc))
  simp only [not_forall, not_not] at hys
  obtain ⟨q, hq⟩ := hys
  -- a small star inside `V`
  have hp : D.period q ≠ 0 := fun h => by
    rw [(D.period_eq_zero_iff q).1 h] at hq
    exact Option.some_ne_none y hq.symm
  have hev : ∀ k : ℤ, ∀ᶠ s in 𝓝[>] (0 : ℝ), D.quarter q k '' quarterDisc s ⊆ V := fun k => by
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1
      ((D.tendsto_point q y hq k) (hVo.mem_nhds hyV))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_min hε D.radius_pos))]
      with s (hs : s < min ε D.radius)
    rintro _ ⟨z, hz, rfl⟩
    exact hsub ⟨mem_ball_zero_iff.2 (hz.2.2.2.trans (hs.trans_le (min_le_left _ _))),
      quarterDisc_mono (hs.le.trans (min_le_right _ _)) hz⟩
  obtain ⟨s, hsV, hs0, hsr⟩ := ((eventually_all.2 fun k : Fin (D.period q) => hev k.val).and
    ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds D.radius_pos)))).exists
  set S := ⋃ k, D.quarter q k '' quarterDisc s
  have hSV : S ⊆ V := iUnion_subset fun k => by
    have hpos : 0 < (D.period q : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hp
    have hm : (k % (D.period q : ℤ)).toNat < D.period q := by
      have h1 := Int.emod_lt_of_pos k hpos
      omega
    have hk : D.quarter q k = D.quarter q ((k % (D.period q : ℤ)).toNat : ℤ) := by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg k hpos.ne')]
      exact quarter_eq_of_dvd q ⟨k / D.period q, by
        have := Int.emod_add_mul_ediv k (D.period q : ℤ); linarith⟩
    rw [hk]
    exact hsV ⟨_, hm⟩
  have hSne : (S ∩ A).Nonempty := by
    obtain ⟨w, hw, hwA⟩ :=
      mem_closure_iff_nhds.1 (hBcl hyc) _ (D.mem_nhds_point q y hq s ⟨hs0, hsr⟩)
    rcases hw with rfl | hw
    exacts [absurd hwA hyA, ⟨w, hw, hwA⟩]
  have hSA : S ⊆ A := (isPreconnected_puncturedStar q hs0 hsr.le).subset_of_closure_inter_subset
    hA hSne fun w hw => by
      obtain ⟨k, z, hz, rfl⟩ := mem_iUnion.1 hw.2
      exact hcl _ (hSV hw.2)
        (fun q' h => D.quarter_ne_point q k (quarterDisc_mono hsr.le hz) h rfl) hw.1
  refine Or.inr ⟨⟨q, hq⟩, ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (D.mem_nhds_point q y hq s ⟨hs0, hsr⟩),
    self_mem_nhdsWithin] with w hw hwy
  exact hSA (hw.resolve_left hwy)

end FlatCover

end Surface
