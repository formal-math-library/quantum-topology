/-
Arcs in a tangle are open in it.
-/
import Canon.Lemmas.Tangle.ArcInCurve
import Canon.Lemmas.Tangle.CarrierReparam

/-!
# Arcs in a tangle

An arc in a tangle without its two ends is an open part of the tangle.

## Main results

* `TangleB.isClosed_carrier_sdiff`: the rest of the tangle is closed.
-/

open Set

namespace TangleB

/-- An arc in a curve without its two ends is an open part of the curve. -/
theorem isClosed_image_sdiff {E : Type*} [TopologicalSpace E] [T2Space E] {γ α : ℝ → E}
    (hγ : ContinuousOn γ (Icc 0 1)) (hinj : InjOn γ (Ioo 0 1)) (hα : ContinuousOn α (Icc 0 1))
    (hαinj : InjOn α (Icc 0 1)) (hsub : α '' Icc 0 1 ⊆ γ '' Ioo 0 1) (h0 : γ 0 ∉ α '' Icc 0 1)
    (h1 : γ 1 ∉ α '' Icc 0 1) : IsClosed (γ '' Icc 0 1 \ α '' Ioo 0 1) := by
  obtain ⟨f, t₀, t₁, ht₀, ht, ht₁, -, hf, himg, hfα⟩ :=
    exists_window hγ hinj hα hαinj hsub h0 h1
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hf' : f '' Ioo 0 1 = Ioo t₀ t₁ := by
    refine Subset.antisymm ?_ fun t ht => ?_
    · rintro _ ⟨s, hs, rfl⟩
      have hs' := Ioo_subset_Icc_self hs
      rcases hf with ⟨hm, rfl, rfl⟩ | ⟨hm, rfl, rfl⟩
      exacts [⟨hm m0 hs' hs.1, hm hs' m1 hs.2⟩, ⟨hm hs' m1 hs.2, hm m0 hs' hs.1⟩]
    · obtain ⟨s, hs, rfl⟩ := himg.symm.subset (Ioo_subset_Icc_self ht)
      refine ⟨s, ⟨hs.1.lt_of_ne ?_, hs.2.lt_of_ne ?_⟩, rfl⟩ <;> rintro rfl <;>
        rcases hf with ⟨-, h0, h1⟩ | ⟨-, h0, h1⟩
      exacts [ht.1.ne' h0, ht.2.ne h0, ht.2.ne h1, ht.1.ne' h1]
  have hα' : α '' Ioo 0 1 = γ '' Ioo t₀ t₁ := by
    rw [← hf', image_image]
    exact (image_congr fun s hs => hfα s (Ioo_subset_Icc_self hs)).symm
  have hend : ∀ t ∈ Icc t₀ t₁, γ t ∈ α '' Icc 0 1 := fun t ht => by
    obtain ⟨s, hs, rfl⟩ := himg.symm.subset ht
    exact ⟨s, hs, (hfα s hs).symm⟩
  have h : γ '' Icc 0 1 \ α '' Ioo 0 1 = γ '' (Icc 0 1 \ Ioo t₀ t₁) := by
    rw [hα']
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨s, hs, rfl⟩, h⟩
      exact ⟨s, ⟨hs, fun h' => h ⟨s, h', rfl⟩⟩, rfl⟩
    · rintro _ ⟨s, ⟨hs, hs'⟩, rfl⟩
      refine ⟨⟨s, hs, rfl⟩, ?_⟩
      rintro ⟨t, ht, e⟩
      have hm := e ▸ hend t (Ioo_subset_Icc_self ht)
      refine hs' (hinj ⟨ht₀.trans ht.1, ht.2.trans ht₁⟩ ⟨hs.1.lt_of_ne ?_, hs.2.lt_of_ne ?_⟩ e ▸ ht)
      exacts [fun h => h0 (h ▸ hm), fun h => h1 (h ▸ hm)]
  rw [h]
  exact ((isCompact_Icc.diff isOpen_Ioo).image_of_continuousOn (hγ.mono sdiff_subset)).isClosed

/-- **An arc in a tangle** without its two ends is an open part of the tangle. -/
theorem isClosed_carrier_sdiff {a c : ℕ} (T : TangleB a c) {γ : ℝ → ℝ × ℝ × ℝ} {u v : ℝ}
    (huv : u < v) (hγ : ContinuousOn γ (Icc u v)) (hinj : InjOn γ (Icc u v))
    (hsub : γ '' Icc u v ⊆ T.carrier) (hbox : MapsTo γ (Icc u v) (openBox T.width T.height)) :
    IsClosed (T.carrier \ γ '' Ioo u v) := by
  -- the arc with the parameters in the unit interval
  let ℓ : ℝ → ℝ := fun s => (v - u) * s + u
  have hI : ℓ '' Icc 0 1 = Icc u v := by
    simpa using image_affine_Icc' (sub_pos.2 huv) u 0 1
  have hJ : ℓ '' Ioo 0 1 = Ioo u v := by
    simpa using image_affine_Ioo (sub_pos.2 huv) u 0 1
  have hℓ : MapsTo ℓ (Icc 0 1) (Icc u v) := fun s hs => hI.subset (mem_image_of_mem ℓ hs)
  have hℓi : Function.Injective ℓ := fun s t h =>
    mul_left_cancel₀ (sub_pos.2 huv).ne' (add_right_cancel h)
  have hα : ContinuousOn (γ ∘ ℓ) (Icc 0 1) :=
    hγ.comp (by fun_prop) hℓ
  have hαi : InjOn (γ ∘ ℓ) (Icc 0 1) := hinj.comp hℓi.injOn hℓ
  have eI : (γ ∘ ℓ) '' Icc 0 1 = γ '' Icc u v := by rw [image_comp, hI]
  have eJ : (γ ∘ ℓ) '' Ioo 0 1 = γ '' Ioo u v := by rw [image_comp, hJ]
  -- it lies in one component
  obtain ⟨m, hm⟩ := exists_subset_of_isPreconnected
    (isPreconnected_Icc.image γ hγ) ((nonempty_Icc.2 huv.le).image γ) T.isClosed_component
    (fun m m' h => disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 fun h' =>
      h (T.eq_of_component_inter_nonempty h')))
    (T.carrier_eq_iUnion_component ▸ hsub)
  have hcl : IsClosed (T.component m \ γ '' Ioo u v) := by
    rw [← eI] at hm
    rw [← eJ]
    rcases m with i | j
    · have hend : ∀ t, (t = 0 ∨ t = 1) → T.arc i t ∉ (γ ∘ ℓ) '' Icc 0 1 := by
        rintro t ht ⟨s, hs, e⟩
        refine notMem_endLines_of_mem_openBox (hbox (hℓ hs)) ?_
        rw [show γ (ℓ s) = T.arc i t from e]
        rcases ht with rfl | rfl
        exacts [T.arc_zero_mem i, T.arc_one_mem i]
      refine isClosed_image_sdiff (T.arc_contDiff i).continuous.continuousOn
        (fun t ht t' ht' h => (T.arc_injective i i t (Ioo_subset_Icc_self ht) t'
          (Ioo_subset_Icc_self ht') h).2) hα hαi (fun x hx => ?_) (hend 0 (Or.inl rfl))
        (hend 1 (Or.inr rfl))
      obtain ⟨t, ht, rfl⟩ := hm hx
      exact ⟨t, ⟨ht.1.lt_of_ne fun h => hend t (Or.inl h.symm) hx,
        ht.2.lt_of_ne fun h => hend t (Or.inr h) hx⟩, rfl⟩
    · obtain ⟨τ, hτ⟩ := exists_notMem_iUnion_image (ι := Unit) (T.circle_contDiff j).continuous
        (T.circle_periodic j) (fun t ht t' ht' h => (T.circle_injective j j t ht t' ht' h).2)
        (fun _ => hα) (fun _ => hαi) fun _ _ h => absurd (Subsingleton.elim _ _) h
      have hcov : ∀ t, ∃ s ∈ Ico (0 : ℝ) 1, T.circle j (τ + s) = T.circle j t := fun t => by
        refine ⟨Int.fract (t - τ), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
        have h := (T.circle_periodic j).sub_int_mul_eq (x := t) ⌊t - τ⌋
        rw [← h]
        congr 1
        rw [Int.fract]
        ring
      have e : T.component (Sum.inr j) = (fun s => T.circle j (τ + s)) '' Icc 0 1 := by
        refine Subset.antisymm ?_ (image_subset_iff.2 fun s _ => mem_range_self _)
        rintro _ ⟨t, rfl⟩
        obtain ⟨s, hs, h⟩ := hcov t
        exact ⟨s, Ico_subset_Icc_self hs, h⟩
      rw [e]
      have h1 : T.circle j (τ + 1) = T.circle j τ := T.circle_periodic j τ
      refine isClosed_image_sdiff ((T.circle_contDiff j).continuous.comp
        (continuous_const.add continuous_id)).continuousOn (fun s hs t ht h => ?_) hα hαi
          (fun x hx => ?_) (by simpa using hτ ()) (by simpa [h1] using hτ ())
      · obtain ⟨n, hn⟩ := (T.circle_eq_imp h).2
        have h2 : |(n : ℝ)| < 1 := by
          rw [← hn, abs_lt]
          constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
        obtain rfl : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
        simpa [sub_eq_zero] using hn
      · obtain ⟨t, rfl⟩ := hm hx
        obtain ⟨s, hs, h⟩ := hcov t
        refine ⟨s, ⟨hs.1.lt_of_ne ?_, hs.2⟩, h⟩
        rintro rfl
        refine hτ () ?_
        rwa [← add_zero τ, h]
  have h : T.carrier \ γ '' Ioo u v =
      (⋃ m' ∈ {m' | m' ≠ m}, T.component m') ∪ T.component m \ γ '' Ioo u v := by
    ext x
    rw [T.carrier_eq_iUnion_component]
    constructor
    · rintro ⟨hx, hx'⟩
      obtain ⟨m', hm'⟩ := mem_iUnion.1 hx
      by_cases h : m' = m
      · exact Or.inr ⟨h ▸ hm', hx'⟩
      · exact Or.inl (mem_iUnion₂.2 ⟨m', h, hm'⟩)
    · rintro (hx | ⟨hx, hx'⟩)
      · obtain ⟨m', h, hm'⟩ := mem_iUnion₂.1 hx
        exact ⟨mem_iUnion.2 ⟨m', hm'⟩, fun h' => h (T.eq_of_component_inter_nonempty
          ⟨x, hm', hm (image_mono Ioo_subset_Icc_self h')⟩)⟩
      · exact ⟨mem_iUnion.2 ⟨m, hx⟩, hx'⟩
  rw [h]
  exact ((Set.toFinite _).isClosed_biUnion fun m' _ => T.isClosed_component m').union hcl

end TangleB
