/-
Moving one collar chart onto another.
-/
import Canon.Lemmas.TopManifold.BoundaryCollar

/-!
# Moving a collar chart onto a collar

A chart along a piece of a compact subset `Y` is moved onto a collar of the whole of `Y` near a
compact set of the piece by a homeomorphism of the space that fixes `Y`: sliding the segments
under `Y` first along the piece and then along the rest of the collar gives a second absorption
of them, and the homeomorphism is the quotient of the two.

Route: the slides of Connelly's proof of the collaring theorem, with the two charts in turn; no
uniqueness of collars is cited.

## Main results

* `TopManifold.IsCollarChart.exists_homeomorph_eq_collar`
-/

open Set Topology Metric

namespace TopManifold

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]

/-- Near a compact part of its piece a collar chart is carried to a collar by a homeomorphism that
fixes the base. -/
theorem IsCollarChart.exists_homeomorph_eq_collar {Y B₁ W₁ C₁ C : Set X} {c₁ c : X × ℝ → X}
    (h₁ : IsCollarChart Y B₁ W₁ C₁ c₁) (h : IsCollarChart Y Y univ C c) (hW₁ : IsOpen W₁)
    {K : Set X} (hK : IsCompact K) (hKW : K ⊆ Y ∩ W₁) :
    ∃ (e : X ≃ₜ X) (δ : ℝ), 0 < δ ∧ δ ≤ 1 ∧ (∀ y ∈ Y, e y = y) ∧
      ∀ y ∈ K, ∀ r ∈ Icc (0 : ℝ) δ, e (c₁ (y, r)) = c (y, r) := by
  have hY : IsClosed Y := h.isCompact.isClosed
  -- a part of the piece round `K`, and the depths of the first slide
  obtain ⟨U, hU, hKU, hUW⟩ := normal_exists_closure_subset hK.isClosed hW₁
    (hKW.trans inter_subset_right)
  obtain ⟨U', hU', hKU', hU'U⟩ := normal_exists_closure_subset hK.isClosed hU hKU
  obtain ⟨φ, hφ0, hφ1, hφI⟩ := exists_continuous_zero_one_of_isClosed hW₁.isClosed_compl
    isClosed_closure (disjoint_compl_left.mono_right hUW)
  let f : X → ℝ := fun x => φ x - 1
  have hfc : Continuous f := φ.continuous.sub continuous_const
  have hf : ∀ x, f x ≤ 0 := fun x => sub_nonpos.2 (hφI x).2
  have hf0 : ∀ x ∈ closure U, f x = 0 := fun x hx => sub_eq_zero.2 (hφ1 hx)
  -- the rest of the collar
  set Z : Set X := c '' ((Y ∩ closure U') ×ˢ Icc 0 1) with hZ
  have hZc : IsClosed Z :=
    (((h.isCompact.inter_right isClosed_closure).prod isCompact_Icc).image_of_continuousOn
      (h.continuousOn.mono (prod_mono inter_subset_left subset_rfl))).isClosed
  have h₂ : IsCollarChart Y (Y \ U') (closure U')ᶜ (C \ Z) c := by
    have hsub : (Y \ U') ×ˢ Icc (0 : ℝ) 1 ⊆ Y ×ˢ Icc (0 : ℝ) 1 :=
      prod_mono sdiff_subset subset_rfl
    refine ⟨h.isCompact.diff hU', sdiff_subset,
      fun y hy => ⟨hy.1, fun hyU => hy.2 (subset_closure hyU)⟩, h.continuousOn.mono hsub,
      h.injOn.mono hsub, fun y hy => h.map_zero y hy.1,
      fun y hy r hr hrY => h.eq_zero y hy.1 r hr hrY, h.isOpen.sdiff hZc, fun x => ⟨?_, ?_⟩⟩
    · rintro ⟨hx, hxZ⟩
      obtain ⟨y, ⟨hy, -⟩, r, hr, rfl⟩ := (h.mem_iff x).1 hx
      have hyU : y ∉ closure U' := fun h' => hxZ ⟨(y, r), ⟨⟨hy, h'⟩, hr.1, hr.2.le⟩, rfl⟩
      exact ⟨y, ⟨⟨hy, fun h' => hyU (subset_closure h')⟩, hyU⟩, r, hr, rfl⟩
    · rintro ⟨y, ⟨⟨hy, -⟩, hyU⟩, r, hr, rfl⟩
      refine ⟨(h.mem_iff _).2 ⟨y, ⟨hy, trivial⟩, r, hr, rfl⟩, ?_⟩
      rintro ⟨⟨y', r'⟩, ⟨⟨hy', hy'U⟩, hr'⟩, he⟩
      obtain ⟨rfl, -⟩ := Prod.mk_inj.1
        (h.injOn (x₁ := (y', r')) ⟨hy', hr'⟩ (x₂ := (y, r)) ⟨hy, hr.1, hr.2.le⟩ he)
      exact hyU hy'U
  -- short segments over `K` avoid the rest
  have hrest : ∀ y ∈ K, ∀ᶠ q in 𝓝 (y, (0 : ℝ)), q ∈ B₁ ×ˢ Icc (0 : ℝ) 1 →
      c₁ q ∉ c '' ((Y \ U') ×ˢ Icc (0 : ℝ) 1) := fun y hy => by
    have hB := h₁.inter_subset (hKW hy)
    have hcl : IsClosed (c '' ((Y \ U') ×ˢ Icc (0 : ℝ) 1)) :=
      ((h₂.isCompact.prod isCompact_Icc).image_of_continuousOn h₂.continuousOn).isClosed
    have h0 : c₁ (y, 0) ∉ c '' ((Y \ U') ×ˢ Icc (0 : ℝ) 1) := by
      rw [h₁.map_zero y hB]
      rintro ⟨⟨y', r⟩, ⟨hy', hr⟩, he⟩
      have hr0 : r = 0 := h.eq_zero y' hy'.1 r hr (he ▸ h₁.subset hB)
      subst hr0
      rw [h.map_zero y' hy'.1] at he
      exact hy'.2 (he ▸ hKU' hy)
    exact eventually_nhdsWithin_iff.1
      ((h₁.continuousOn _ ⟨hB, by simp⟩).eventually_mem (hcl.isOpen_compl.mem_nhds h0))
  obtain ⟨η, hη, hηK⟩ : ∃ η > (0 : ℝ), ∀ y ∈ K, ∀ r ∈ Icc (0 : ℝ) η, r ≤ 1 → c₁ (y, r) ∉ C \ Z := by
    obtain ⟨u, v, hu, hv, huK, hv0, huv⟩ :=
      generalized_tube_lemma hK (isCompact_singleton (x := (0 : ℝ)))
        (n := interior {q | q ∈ B₁ ×ˢ Icc (0 : ℝ) 1 → c₁ q ∉ c '' ((Y \ U') ×ˢ Icc (0 : ℝ) 1)})
        isOpen_interior (by
          rintro ⟨y, r⟩ ⟨hy, rfl : r = 0⟩
          exact mem_interior_iff_mem_nhds.2 (hrest y hy))
    obtain ⟨η, hη, hηv⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hv.mem_nhds (hv0 rfl))
    refine ⟨η, hη, fun y hy r hr hr1 hC => ?_⟩
    have hB := h₁.inter_subset (hKW hy)
    have hrv : r ∈ v := hηv (by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_nonneg hr.1]
      exact hr.2)
    obtain ⟨y', hy', r', hr', he⟩ := (h₂.mem_iff _).1 hC
    exact (interior_subset (huv (show (y, r) ∈ u ×ˢ v from ⟨huK hy, hrv⟩)) ⟨hB, hr.1, hr1⟩)
      ⟨(y', r'), ⟨hy'.1, hr'.1, hr'.2.le⟩, he⟩
  -- the slides
  have hcst : ∀ x : X, (fun _ : X => (-1 : ℝ)) x ≤ 0 := fun _ => by norm_num
  have h00 : ∀ x : X, (fun _ : X => (0 : ℝ)) x ≤ 0 := fun _ => le_rfl
  obtain ⟨e₁, he₁, -, he₁c⟩ := h₁.exists_homeomorph hY (g := fun _ => -1) continuous_const hfc
    hcst hf fun y hy => by simp [f, hφ0 hy.2]
  obtain ⟨e₂, he₂, he₂C, -⟩ := h₂.exists_homeomorph hY (g := f) (f := fun _ => 0) hfc
    continuous_const hf h00 fun y hy => (hf0 y (subset_closure (hU'U (not_not.1 hy.2)))).symm
  obtain ⟨e₀, he₀, -, he₀c⟩ := h.exists_homeomorph hY (g := fun _ => -1) (f := fun _ => 0)
    continuous_const continuous_const hcst h00 fun y hy => absurd trivial hy.2
  have hflat : ∀ z ∈ underGraph Y fun _ => (0 : ℝ), z.2 = 0 := fun z hz =>
    hz.elim id fun h => le_antisymm h.2.2 h.2.1
  let p : underGraph Y (fun _ => (0 : ℝ)) ≃ₜ X :=
    { toFun := fun z => z.1.1
      invFun := fun x => ⟨(x, 0), Or.inl rfl⟩
      left_inv := fun z => Subtype.ext (Prod.ext rfl (hflat _ z.2).symm)
      right_inv := fun _ => rfl
      continuous_toFun := continuous_fst.comp continuous_subtype_val
      continuous_invFun := (continuous_id.prodMk continuous_const).subtype_mk _ }
  let e : X ≃ₜ X := p.symm.trans ((e₁.trans e₂).symm.trans (e₀.trans p))
  have hkey : ∀ z, e (p (e₂ (e₁ z))) = p (e₀ z) := fun z => by
    show p (e₀ (e₁.symm (e₂.symm (p.symm (p (e₂ (e₁ z))))))) = _
    rw [p.symm_apply_apply, e₂.symm_apply_apply, e₁.symm_apply_apply]
  refine ⟨e, min η (1 / 2), lt_min hη (by norm_num), (min_le_right _ _).trans (by norm_num),
    fun y hy => ?_, fun y hy r hr => ?_⟩
  · have hz : (y, (-1 : ℝ)) ∈ underGraph Y fun _ => (-1 : ℝ) := Or.inr ⟨hy, le_rfl, by norm_num⟩
    have h1 := he₁ ⟨_, hz⟩ hy rfl
    have h2 := he₂ (e₁ ⟨_, hz⟩) (by rw [h1]; exact hy) (by rw [h1])
    have h3 := hkey ⟨_, hz⟩
    have h4 : p (e₂ (e₁ ⟨_, hz⟩)) = y := by
      show (e₂ _).1.1 = y
      rw [h2, h1]
    have h5 : p (e₀ ⟨_, hz⟩) = y := congrArg Prod.fst (he₀ ⟨_, hz⟩ hy rfl)
    rwa [h4, h5] at h3
  · have hr2 : r ≤ 1 / 2 := hr.2.trans (min_le_right _ _)
    have hr1 : r ≤ 1 := hr2.trans (by norm_num)
    have ht : 2 * r ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hr.1], by linarith⟩
    have hyY := (hKW hy).1
    have hz : (y, 2 * r - 1) ∈ underGraph Y fun _ => (-1 : ℝ) :=
      Or.inr ⟨hyY, by linarith [ht.1], by linarith [ht.2]⟩
    have h1 : (e₁ ⟨_, hz⟩).1 = (c₁ (y, 2 * r / 2), 0) :=
      he₁c y (h₁.inter_subset (hKW hy)) rfl (hf0 y (subset_closure (hKU hy))) (2 * r) ht hz
    rw [show 2 * r / 2 = r by ring] at h1
    have h2 := he₂C (e₁ ⟨_, hz⟩)
      (by rw [h1]; exact hηK y hy r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩ hr1)
    have h3 := hkey ⟨_, hz⟩
    have h4 : p (e₂ (e₁ ⟨_, hz⟩)) = c₁ (y, r) := by
      show (e₂ _).1.1 = _
      rw [h2, h1]
    have h5 : (e₀ ⟨_, hz⟩).1 = (c (y, 2 * r / 2), 0) := he₀c y hyY rfl rfl (2 * r) ht hz
    rw [show 2 * r / 2 = r by ring] at h5
    rw [h4] at h3
    rw [h3]
    exact congrArg Prod.fst h5

end TopManifold
