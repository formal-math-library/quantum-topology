/-
What the map of a body covers.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Compact.Body

/-!
# The image of a body

A map `h` of a surface with coordinate discs at its ends onto the preimage of a body reads `F` in
each disc as the parameter of an end.  Counting sheets, the discs fill the preimages of the ends,
so what is left of the surface goes onto the preimage of the closed body.

## Main definitions

* `StableMappingClass.Moduli.coreSet`: the closed body.

## Main results

* `StableMappingClass.Moduli.exists_eq_of_endValue`: the discs fill the ends.
* `StableMappingClass.Moduli.image_compl_sources`: the rest covers the closed body.
-/

open Set Function Metric Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {ι : Type*} {c : ι → ℂ} {ρ R t : ℝ}

/-- The plane without the open discs of radius `ρ` round the points `c i` and without what lies
further than `R` from zero. -/
def coreSet (c : ι → ℂ) (ρ R : ℝ) : Set ℂ :=
  {w | ‖w‖ ≤ R ∧ ∀ i, ρ ≤ ‖w - c i‖}

/-- The closed body lies in every body. -/
theorem coreSet_subset_bodySet (hρ : 0 < ρ) (hR : 0 < R) (ht : t ∈ Ioo (0 : ℝ) 1) :
    coreSet c ρ R ⊆ bodySet c ρ R t := fun w hw =>
  ⟨hw.1.trans_lt (by rw [lt_div_iff₀ ht.1]; exact mul_lt_of_lt_one_right hR ht.2),
    fun i => (mul_lt_of_lt_one_right hρ ht.2).trans_le (hw.2 i)⟩

/-- The parameters of an end beyond `t` lie in the body. -/
theorem endValue_mem_bodySet (hρ : 0 < ρ) (hR : 0 < R) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hc : Pairwise (Disjoint on fun i => ball (c i) ρ)) (hin : ∀ i, ‖c i‖ + ρ ≤ R)
    (e : Option ι) {w : ℂ} (hw : w ∈ ring t 1) :
    endValue c (fun _ => ρ) R e w ∈ bodySet c ρ R t := by
  have hw0 : 0 < ‖w‖ := ht.1.trans hw.1
  have hRt : R < R / t := by
    rw [lt_div_iff₀ ht.1]
    exact mul_lt_of_lt_one_right hR ht.2
  cases e with
  | none =>
    have hn : ‖endValue c (fun _ => ρ) R none w‖ = R / ‖w‖ := by
      simp [endValue, abs_of_pos hR]
    refine ⟨hn ▸ div_lt_div_of_pos_left hR ht.1 hw.1, fun i => ?_⟩
    have h1 : R < R / ‖w‖ := by
      rw [lt_div_iff₀ hw0]
      exact mul_lt_of_lt_one_right hR hw.2
    linarith [hin i, norm_sub_norm_le (endValue c (fun _ => ρ) R none w) (c i),
      mul_lt_of_lt_one_right hρ ht.2, hn ▸ h1]
  | some i =>
    have hn : ‖endValue c (fun _ => ρ) R (some i) w - c i‖ = ρ * ‖w‖ := by
      simp [endValue, abs_of_pos hρ]
    have hlt : ρ * ‖w‖ < ρ := mul_lt_of_lt_one_right hρ hw.2
    refine ⟨?_, fun j => ?_⟩
    · linarith [hin i, norm_sub_norm_le (endValue c (fun _ => ρ) R (some i) w) (c i)]
    · rcases eq_or_ne j i with rfl | hji
      · exact hn ▸ mul_lt_mul_of_pos_left hw.1 hρ
      · have h1 : endValue c (fun _ => ρ) R (some i) w ∉ ball (c j) ρ :=
          Set.disjoint_left.1 (hc hji.symm) (by rw [mem_ball, dist_eq_norm, hn]; exact hlt)
        rw [mem_ball, dist_eq_norm, not_lt] at h1
        exact (mul_lt_of_lt_one_right hρ ht.2).trans_le h1

/-- A point of the body outside the closed body is the parameter of an end beyond `t`. -/
theorem exists_endValue_of_notMem_coreSet (hρ : 0 < ρ) (hR : 0 < R) (ht : t ∈ Ioo (0 : ℝ) 1)
    {w : ℂ} (hw : w ∈ bodySet c ρ R t) (hw' : w ∉ coreSet c ρ R) :
    ∃ e, ∃ v ∈ ring t 1, endValue c (fun _ => ρ) R e v = w := by
  by_cases h : R < ‖w‖
  · have hw0 : w ≠ 0 := norm_pos_iff.1 (hR.trans h)
    refine ⟨none, R / w, ⟨?_, ?_⟩, by simp [endValue, div_div_cancel₀, hR.ne']⟩
    · have := hw.1
      rw [lt_div_iff₀ ht.1] at this
      simp only [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le]
      rwa [lt_div_iff₀ (norm_pos_iff.2 hw0), mul_comm]
    · simp only [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le]
      exact (div_lt_one (norm_pos_iff.2 hw0)).2 h
  · obtain ⟨i, hi⟩ : ∃ i, ¬ρ ≤ ‖w - c i‖ := not_forall.1 fun H => hw' ⟨not_lt.1 h, H⟩
    refine ⟨some i, (w - c i) / ρ, ⟨?_, ?_⟩, by simp [endValue, mul_div_cancel₀, hρ.ne']⟩
    · simp only [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le]
      rw [lt_div_iff₀ hρ, mul_comm]
      exact hw.2 i
    · simp only [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le]
      exact (div_lt_one hρ).2 (not_le.1 hi)

variable {X E : Type*} [TopologicalSpace X] {F : E → ℂ} {h : X → E} {m : ℕ}
  {o : Fin m → Option ι} {k : Fin m → ℕ} {z : Fin m → OpenPartialHomeomorph X ℂ}

/-- In the coordinate discs the points beyond `t` are off the closed discs `|uᵏ| ≤ t`. -/
theorem symm_mem_compl_of_lt (hz : ∀ a, (z a).target = ball 0 1)
    (hzd : Pairwise (Disjoint on fun a => (z a).source)) {a : Fin m} {u : ℂ} (hu : ‖u‖ < 1)
    (hut : t < ‖u‖ ^ k a) :
    (z a).symm u ∈ (⋃ b, (z b).symm '' {v | ‖v‖ < 1 ∧ ‖v‖ ^ k b ≤ t})ᶜ := by
  rw [mem_compl_iff, mem_iUnion, not_exists]
  rintro b ⟨v, ⟨hv, hvt⟩, hve⟩
  have ha : u ∈ (z a).target := (hz a).symm ▸ mem_ball_zero_iff.2 hu
  have hb : v ∈ (z b).target := (hz b).symm ▸ mem_ball_zero_iff.2 hv
  obtain rfl : b = a := by_contra fun hba =>
    Set.disjoint_left.1 (hzd hba) ((z b).map_target hb) (hve ▸ (z a).map_target ha)
  rw [(z b).symm.injOn hb ha hve] at hvt
  linarith

/-- **The discs fill the ends.** -/
theorem exists_eq_of_endValue (hk : ∀ a, 0 < k a) (hz : ∀ a, (z a).target = ball 0 1)
    (hzd : Pairwise (Disjoint on fun a => (z a).source)) (ht : 0 ≤ t) {d : ℕ} {e : Option ι}
    [DecidableEq ι] (hsum : ∑ a with o a = e, k a = d)
    (hinj : InjOn h (⋃ a, (z a).symm '' {u | ‖u‖ < 1 ∧ ‖u‖ ^ k a ≤ t})ᶜ)
    (hend : ∀ a u, ‖u‖ < 1 → t < ‖u‖ ^ k a →
      F (h ((z a).symm u)) = endValue c (fun _ => ρ) R (o a) (u ^ k a))
    {w : ℂ} (hw : w ∈ ring t 1)
    (hcard : (F ⁻¹' {endValue c (fun _ => ρ) R e w}).encard = d) {y : E}
    (hy : F y = endValue c (fun _ => ρ) R e w) :
    ∃ a u, o a = e ∧ ‖u‖ < 1 ∧ u ^ k a = w ∧ h ((z a).symm u) = y := by
  classical
  have hroot : ∀ a (u : ℂ), u ^ k a = w → ‖u‖ < 1 ∧ t < ‖u‖ ^ k a := fun a u hu => by
    rw [← norm_pow, hu]
    exact ⟨(pow_lt_one_iff_of_nonneg (norm_nonneg u) (hk a).ne').1
      (by rw [← norm_pow, hu]; exact hw.2), hw.1⟩
  have hw0 : w ≠ 0 := norm_pos_iff.1 (ht.trans_lt hw.1)
  set J := {a | o a = e} with hJ
  set S : Fin m → Set E := fun a => (fun u => h ((z a).symm u)) '' {u | u ^ k a = w} with hS
  have hkey : ∀ a b (u v : ℂ), u ^ k a = w → v ^ k b = w →
      h ((z a).symm u) = h ((z b).symm v) → a = b ∧ u = v := fun a b u v hu hv he => by
    obtain ⟨hu1, hu2⟩ := hroot a u hu
    obtain ⟨hv1, hv2⟩ := hroot b v hv
    have h1 := hinj (symm_mem_compl_of_lt hz hzd hu1 hu2) (symm_mem_compl_of_lt hz hzd hv1 hv2) he
    have ha : u ∈ (z a).target := (hz a).symm ▸ mem_ball_zero_iff.2 hu1
    have hb : v ∈ (z b).target := (hz b).symm ▸ mem_ball_zero_iff.2 hv1
    obtain rfl : a = b := by_contra fun hne =>
      Set.disjoint_left.1 (hzd hne) ((z a).map_target ha) (h1 ▸ (z b).map_target hb)
    exact ⟨rfl, (z a).symm.injOn ha hb h1⟩
  have hsub : (⋃ a ∈ J, S a) ⊆ F ⁻¹' {endValue c (fun _ => ρ) R e w} := by
    refine iUnion₂_subset fun a ha => ?_
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨hu1, hu2⟩ := hroot a u hu
    rw [mem_preimage, mem_singleton_iff, hend a u hu1 hu2, show o a = e from ha,
      show u ^ k a = w from hu]
  have hScard : ∀ a, (S a).encard = k a := fun a => by
    refine (InjOn.encard_image ?_).trans (encard_pow_eq (hk a) hw0)
    exact fun u hu v hv he => (hkey a a u v hu hv he).2
  have hSd : J.PairwiseDisjoint S := fun a _ b _ hab => Set.disjoint_left.2 <| by
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, he⟩
    exact hab (hkey a b u v hu hv he.symm).1
  have hfin : (F ⁻¹' {endValue c (fun _ => ρ) R e w}).Finite := finite_of_encard_eq_coe hcard
  have hcount : (⋃ a ∈ J, S a).encard = d := by
    rw [J.toFinite.encard_biUnion hSd, finsum_mem_eq_sum _ (Set.toFinite _)]
    simp only [hScard]
    rw [← hsum, Nat.cast_sum]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext a
    simpa [hJ, Function.mem_support] using fun _ => (hk a).ne'
  have heq := (hfin.subset hsub).eq_of_subset_of_encard_le hsub (by rw [hcount, hcard])
  obtain ⟨a, ha, u, hu, hue⟩ := mem_iUnion₂.1 (heq.symm.subset hy)
  exact ⟨a, u, ha, (hroot a u hu).1, hu, hue⟩

/-- **The rest covers the closed body.** -/
theorem image_compl_sources [DecidableEq ι] (hρ : 0 < ρ) (hR : 0 < R) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hk : ∀ a, 0 < k a) (hz : ∀ a, (z a).target = ball 0 1)
    (hzd : Pairwise (Disjoint on fun a => (z a).source)) {d : ℕ}
    (hsum : ∀ e, ∑ a with o a = e, k a = d)
    (hcard : ∀ w ∈ bodySet c ρ R t, (F ⁻¹' {w}).encard = d)
    (hinj : InjOn h (⋃ a, (z a).symm '' {u | ‖u‖ < 1 ∧ ‖u‖ ^ k a ≤ t})ᶜ)
    (himg : h '' (⋃ a, (z a).symm '' {u | ‖u‖ < 1 ∧ ‖u‖ ^ k a ≤ t})ᶜ = F ⁻¹' bodySet c ρ R t)
    (hend : ∀ a u, ‖u‖ < 1 → t < ‖u‖ ^ k a →
      F (h ((z a).symm u)) = endValue c (fun _ => ρ) R (o a) (u ^ k a)) :
    h '' (⋃ a, (z a).source)ᶜ = F ⁻¹' coreSet c ρ R := by
  have hsub : (⋃ a, (z a).source)ᶜ ⊆
      (⋃ a, (z a).symm '' {u | ‖u‖ < 1 ∧ ‖u‖ ^ k a ≤ t})ᶜ := by
    refine compl_subset_compl.2 (iUnion_mono fun a => ?_)
    rintro _ ⟨u, hu, rfl⟩
    exact (z a).map_target ((hz a).symm ▸ mem_ball_zero_iff.2 hu.1)
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, hx, rfl⟩
    by_contra hne
    have hb : F (h x) ∈ bodySet c ρ R t := himg.subset (mem_image_of_mem h (hsub hx))
    obtain ⟨e, v, hv, hve⟩ := exists_endValue_of_notMem_coreSet hρ hR ht hb hne
    obtain ⟨a, u, -, hu, huv, hue⟩ := exists_eq_of_endValue hk hz hzd ht.1.le (hsum e) hinj hend hv
      (by rw [hve]; exact hcard _ hb) hve.symm
    have hut : t < ‖u‖ ^ k a := by rw [← norm_pow, huv]; exact hv.1
    refine hx (mem_iUnion.2 ⟨a, ?_⟩)
    rw [← hinj (symm_mem_compl_of_lt hz hzd hu hut) (hsub hx) hue]
    exact (z a).map_target ((hz a).symm ▸ mem_ball_zero_iff.2 hu)
  · obtain ⟨x, hx, rfl⟩ := himg.symm.subset (show y ∈ F ⁻¹' bodySet c ρ R t from
      coreSet_subset_bodySet hρ hR ht hy)
    refine ⟨x, fun hxs => ?_, rfl⟩
    obtain ⟨a, ha⟩ := mem_iUnion.1 hxs
    have hu : ‖z a x‖ < 1 := mem_ball_zero_iff.1 (hz a ▸ (z a).map_source ha)
    have hut : t < ‖z a x‖ ^ k a := not_le.1 fun hle =>
      hx (mem_iUnion.2 ⟨a, z a x, ⟨hu, hle⟩, (z a).left_inv ha⟩)
    have hv := hend a _ hu hut
    rw [(z a).left_inv ha] at hv
    have hy' : F (h x) ∈ coreSet c ρ R := hy
    rw [hv] at hy'
    have hw1 : ‖z a x ^ k a‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hu (hk a).ne'
    have hw0 : 0 < ‖z a x ^ k a‖ := by
      rw [norm_pow]
      exact ht.1.trans hut
    cases hoa : o a with
    | none =>
      rw [hoa] at hy'
      have h1 := hy'.1
      simp only [endValue, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le] at h1
      rw [div_le_iff₀ hw0] at h1
      nlinarith
    | some i =>
      rw [hoa] at hy'
      have h1 := hy'.2 i
      simp only [endValue, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hρ.le] at h1
      nlinarith

end StableMappingClass.Moduli
