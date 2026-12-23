/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Knot.CollarCoordinates
import Canon.Lemmas.TopologicalFour.InfiniteCyclic.RadialChart

/-!
# A pushed surface is homeomorphic to the surface

Half of a collar of the boundary curve is turned up along the radii `[1/2, 1]`, and the other half
is stretched over the whole collar.

## Main results

* `TopologicalFour.InfiniteCyclic.exists_homeomorph_pushedSurface`: the homeomorphism, which
  carries the knot onto its image in the sphere.
-/

open Set Metric Knot Topology Real
open scoped Manifold ContDiff

noncomputable section

namespace TopologicalFour.InfiniteCyclic

/-- **The pushed surface is the surface**, by a homeomorphism that carries the knot to its image in
the sphere, and no other point to the sphere. -/
theorem exists_homeomorph_pushedSurface {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {F : Set (EuclideanSpace ℝ (Fin 3))} (hF : IsCompact F)
    (hedge : ∀ p ∈ K.carrier, IsSurfaceWithEdgeAt F K.carrier p) :
    ∃ e : F ≃ₜ pushedSurface F K.carrier,
      (∀ x : F, (x : EuclideanSpace ℝ (Fin 3)) ∈ K.carrier →
        (e x : EuclideanSpace ℝ (Fin 4)) = (stereoInv x : EuclideanSpace ℝ (Fin 4))) ∧
      ∀ x : F, ‖(e x : EuclideanSpace ℝ (Fin 4))‖ = 1 ↔
        (x : EuclideanSpace ℝ (Fin 3)) ∈ K.carrier := by
  classical
  obtain ⟨ε, β, h, U, hε, hU, hβ, hper, hK, hβmem, hlev, hh, hloc⟩ :=
    exists_collarCoordinates hedge
  obtain ⟨a, ha0, haε⟩ : ∃ a, 0 < a ∧ a < ε := ⟨ε / 2, by linarith, by linarith⟩
  -- a height within the collar and the shifted point over it
  choose hnn hlt V hV θ hθ hβθ using hloc
  let push : ℝ → ℝ := fun s => max 0 (2 * s - a)
  let P : ∀ x ∈ F ∩ U, EuclideanSpace ℝ (Fin 3) := fun x hx => β (push (h x), θ x hx x)
  have hpush : ∀ {s}, s ≤ a → 0 ≤ push s ∧ push s ≤ a := fun {s} hs =>
    ⟨le_max_left _ _, max_le ha0.le (by linarith)⟩
  have hsame : ∀ {s t t' : ℝ} (s' : ℝ), 0 ≤ s → s < ε → β (s, t) = β (s, t') →
      β (s', t) = β (s', t') := by
    intro s t t' s' h0 h1 he
    obtain ⟨k, hk⟩ := hlev s t t' h0 h1 he
    have hp : Function.Periodic (fun t => β (s', t)) (2 * π) := hper s'
    rw [sub_eq_iff_eq_add'.1 hk]
    exact hp.int_mul k t'
  have hP : ∀ s t, 0 ≤ s → s < ε → ∀ hx : β (s, t) ∈ F ∩ U, P _ hx = β (push s, t) := by
    intro s t h0 h1 hx
    show β (push (h _), _) = _
    rw [(hβmem s t h0 h1).2]
    refine hsame _ h0 h1 ?_
    have e := hβθ _ hx _ ⟨hx.1, mem_of_mem_nhds (hV _ hx)⟩
    rwa [(hβmem s t h0 h1).2] at e
  have hA : ∀ {x}, x ∈ F ∩ U → ∃ t, β (h x, t) = x := fun {x} hx =>
    ⟨θ x hx x, hβθ x hx x ⟨hx.1, mem_of_mem_nhds (hV x hx)⟩⟩
  let f : F → EuclideanSpace ℝ (Fin 4) := fun x =>
    if hx : (x : EuclideanSpace ℝ (Fin 3)) ∈ U ∧ h x ≤ a then
      radialChart (P x ⟨x.2, hx.1⟩, max (1 / 2) (1 - h x / a))
    else radialChart (x, 1 / 2)
  have hin : ∀ s t, 0 ≤ s → s ≤ a → ∀ hx : β (s, t) ∈ F,
      f ⟨_, hx⟩ = radialChart (β (push s, t), max (1 / 2) (1 - s / a)) := by
    intro s t h0 h1 hx
    have hm := hβmem s t h0 (by linarith)
    show dite _ _ _ = _
    rw [dif_pos ⟨hm.1.2, hm.2.trans_le h1⟩]
    show radialChart (P (β (s, t)) hm.1, max (1 / 2) (1 - h (β (s, t)) / a)) = _
    rw [hP s t h0 (by linarith), hm.2]
  have hout : ∀ x : F, ((x : EuclideanSpace ℝ (Fin 3)) ∈ U → a ≤ h x) →
      f x = radialChart (x, 1 / 2) := by
    intro x hx
    by_cases hxA : (x : EuclideanSpace ℝ (Fin 3)) ∈ U ∧ h x ≤ a
    · obtain ⟨t, ht⟩ := hA ⟨x.2, hxA.1⟩
      have he : h x = a := le_antisymm hxA.2 (hx hxA.1)
      rw [he] at ht
      obtain ⟨x, hx'⟩ := x
      change β (a, t) = x at ht
      subst ht
      rw [hin a t ha0.le le_rfl hx', show push a = a by simp only [push]; rw [max_eq_right] <;>
        linarith, div_self ha0.ne', max_eq_left (by norm_num)]
    · exact dif_neg hxA
  -- the two closed parts
  let B : Set (EuclideanSpace ℝ (Fin 3)) := β '' (Icc 0 a ×ˢ Icc 0 (2 * π))
  have hBA : ∀ {x}, x ∈ F ∩ U → h x ≤ a → x ∈ B := by
    intro x hx hxa
    obtain ⟨t, ht⟩ := hA hx
    obtain ⟨t', ht', hte⟩ := (show Function.Periodic (fun t => β (h x, t)) (2 * π) from
      hper (h x)).exists_mem_Ico₀ two_pi_pos t
    exact ⟨(h x, t'), ⟨⟨hnn x hx, hxa⟩, Ico_subset_Icc_self ht'⟩, hte.symm.trans ht⟩
  have hAB : ∀ {x}, x ∈ B → x ∈ F ∩ U ∧ h x ≤ a := by
    rintro _ ⟨⟨s, t⟩, ⟨⟨h0, h1⟩, -⟩, rfl⟩
    have := hβmem s t h0 (lt_of_le_of_lt h1 haε)
    exact ⟨this.1, this.2.trans_le h1⟩
  have hBc : IsClosed B := ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    (hβ.continuousOn.mono fun q hq => ⟨⟨hq.1.1, lt_of_le_of_lt hq.1.2 haε⟩, mem_univ _⟩)).isClosed
  let B' : Set F := {x | (x : EuclideanSpace ℝ (Fin 3)) ∈ U → a ≤ h x}
  have hB'c : IsClosed B' := by
    have : IsOpen {x : F | (x : EuclideanSpace ℝ (Fin 3)) ∈ U ∧ h x < a} :=
      (hU.inter (isOpen_lt hh.continuous continuous_const)).preimage continuous_subtype_val
    convert this.isClosed_compl using 1
    ext x
    simp [B']
  have hcov : Subtype.val ⁻¹' B ∪ B' = (univ : Set F) := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : (x : EuclideanSpace ℝ (Fin 3)) ∈ U ∧ h x ≤ a
    · exact Or.inl (hBA ⟨x.2, hx.1⟩ hx.2)
    · exact Or.inr fun hxU => (not_le.1 fun hle => hx ⟨hxU, hle⟩).le
  have hchart : Continuous radialChart :=
    continuous_snd.smul (continuous_subtype_val.comp (continuous_stereoInv.comp continuous_fst))
  have hfc : Continuous f := by
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hBc.preimage continuous_subtype_val) hB'c
    · intro x hx
      obtain ⟨hxU, -⟩ := hAB hx
      have hN : Subtype.val ⁻¹' V x hxU ∈ 𝓝 x :=
        continuous_subtype_val.continuousAt.preimage_mem_nhds (hV x hxU)
      obtain ⟨W, hWV, hWo, hxW⟩ := _root_.mem_nhds_iff.1 hN
      have key : ∀ y : F, y ∈ Subtype.val ⁻¹' B ∩ W →
          f y = radialChart (β (push (h y), θ x hxU y), max (1 / 2) (1 - h y / a)) := by
        rintro y ⟨hyB, hyW⟩
        obtain ⟨hyU, hya⟩ := hAB hyB
        have hy := hβθ x hxU y ⟨y.2, hWV hyW⟩
        have := hin (h y) (θ x hxU y) (hnn y hyU) hya (hy.symm ▸ y.2)
        convert this using 2
        exact Subtype.ext hy.symm
      refine (continuousWithinAt_inter (hWo.mem_nhds hxW)).1
        (ContinuousWithinAt.congr ?_ key (key x ⟨hx, hxW⟩))
      refine hchart.continuousAt.comp_continuousWithinAt (ContinuousWithinAt.prodMk ?_ ?_)
      · refine ((hβ.continuousOn _ ⟨⟨(hpush (hAB hx).2).1,
          lt_of_le_of_lt (hpush (hAB hx).2).2 haε⟩, mem_univ _⟩).comp ?_ ?_)
        · exact (((continuous_const.max ((continuous_const.mul (hh.continuous.comp
            continuous_subtype_val)).sub continuous_const)).continuousWithinAt).prodMk
            (((hθ x hxU).continuousOn.continuousAt (hV x hxU)).comp_continuousWithinAt
              continuous_subtype_val.continuousWithinAt))
        · intro y hy
          exact ⟨⟨(hpush (hAB hy.1).2).1, lt_of_le_of_lt (hpush (hAB hy.1).2).2 haε⟩, mem_univ _⟩
      · exact (continuous_const.max (continuous_const.sub ((hh.continuous.comp
          continuous_subtype_val).div_const a))).continuousWithinAt
    · exact (hchart.comp (continuous_subtype_val.prodMk continuous_const)).continuousOn.congr hout
  -- every point is a collar point or a point left in place
  have hcases : ∀ x : F, (∃ s t, 0 ≤ s ∧ s < a ∧ (x : EuclideanSpace ℝ (Fin 3)) = β (s, t)) ∨
      x ∈ B' := by
    intro x
    by_cases hx : (x : EuclideanSpace ℝ (Fin 3)) ∈ U ∧ h x < a
    · obtain ⟨t, ht⟩ := hA ⟨x.2, hx.1⟩
      exact Or.inl ⟨h x, t, hnn x ⟨x.2, hx.1⟩, hx.2, ht.symm⟩
    · exact Or.inr fun hxU => not_lt.1 fun hlt => hx ⟨hxU, hlt⟩
  have hKF : ∀ t, β (0, t) ∈ K.carrier := fun t => hK t ▸ mem_iUnion.2 ⟨0, mem_range_self t⟩
  have hf1 : ∀ s t : ℝ, 0 ≤ s → s < a → push s < a ∧ 0 < max (1 / 2 : ℝ) (1 - s / a) :=
    fun s _ h0 h1 =>
    ⟨max_lt ha0 (by linarith), lt_of_lt_of_le (by norm_num) (le_max_left _ _)⟩
  have hval : ∀ x : F, ∀ s t, 0 ≤ s → s < a → (x : EuclideanSpace ℝ (Fin 3)) = β (s, t) →
      f x = radialChart (β (push s, t), max (1 / 2) (1 - s / a)) := by
    rintro ⟨_, hx⟩ s t h0 h1 rfl
    exact hin s t h0 h1.le hx
  have hmixed : ∀ x y : F, ∀ s t, 0 ≤ s → s < a → (x : EuclideanSpace ℝ (Fin 3)) = β (s, t) →
      y ∈ B' → f x ≠ f y := by
    intro x y s t h0 h1 hx hy he
    rw [hval x s t h0 h1 hx, hout y hy] at he
    obtain ⟨hyeq, -⟩ := radialChart_injOn (hf1 s t h0 h1).2 (by norm_num) he
    have hm := hβmem (push s) t (le_max_left _ _) ((hf1 s t h0 h1).1.trans haε)
    rw [hyeq] at hm
    exact absurd (hy hm.1.2) (not_le.2 (hm.2.trans_lt (hf1 s t h0 h1).1))
  have hinj : Function.Injective f := by
    intro x y he
    rcases hcases x with ⟨s, t, h0, h1, hx⟩ | hx <;> rcases hcases y with ⟨s', t', h0', h1', hy⟩ | hy
    · rw [hval x s t h0 h1 hx, hval y s' t' h0' h1' hy] at he
      obtain ⟨h2, h3⟩ := radialChart_injOn (hf1 s t h0 h1).2 (hf1 s' t' h0' h1').2 he
      have h4 : push s = push s' := by
        rw [← (hβmem (push s) t (le_max_left _ _) ((hf1 s t h0 h1).1.trans haε)).2, h2,
          (hβmem (push s') t' (le_max_left _ _) ((hf1 s' t' h0' h1').1.trans haε)).2]
      obtain rfl : s = s' := by
        simp only [push] at h4
        have h5 : ∀ u : ℝ, 1 / 2 ≤ 1 - u / a ↔ 2 * u - a ≤ 0 := fun u => by
          rw [le_sub_comm, div_le_iff₀ ha0]
          constructor <;> intro <;> linarith
        rcases le_total (2 * s - a) 0 with hs | hs <;> rcases le_total (2 * s' - a) 0 with hs' | hs'
        · rw [max_eq_right ((h5 s).2 hs), max_eq_right ((h5 s').2 hs')] at h3
          exact (div_left_inj' ha0.ne').1 (by linarith)
        · rw [max_eq_left hs, max_eq_right hs'] at h4
          rw [max_eq_right ((h5 s).2 hs), max_eq_right ((h5 s').2 (by linarith))] at h3
          exact (div_left_inj' ha0.ne').1 (by linarith)
        · rw [max_eq_right hs, max_eq_left hs'] at h4
          rw [max_eq_right ((h5 s).2 (by linarith)), max_eq_right ((h5 s').2 hs')] at h3
          exact (div_left_inj' ha0.ne').1 (by linarith)
        · rw [max_eq_right hs, max_eq_right hs'] at h4
          linarith
      refine Subtype.ext ?_
      rw [hx, hy]
      exact hsame s (le_max_left 0 _) ((hf1 s t h0 h1).1.trans haε) h2
    · exact absurd he (hmixed x y s t h0 h1 hx hy)
    · exact absurd he.symm (hmixed y x s' t' h0' h1' hy hx)
    · rw [hout x hx, hout y hy] at he
      exact Subtype.ext (radialChart_injOn (by norm_num) (by norm_num) he).1
  have hKβ : ∀ p ∈ K.carrier, ∃ t, β (0, t) = p := fun p hp => by
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 hp
    exact ⟨t, by rw [hK, ← ht, Subsingleton.elim i 0]⟩
  have hrange : range f = pushedSurface F K.carrier := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      rcases hcases x with ⟨s, t, h0, h1, hx⟩ | hx
      · rw [hval x s t h0 h1 hx]
        rcases le_total (1 - s / a) (1 / 2) with hr | hr
        · rw [max_eq_left hr]
          exact ⟨(_, 1 / 2), Or.inr
            ⟨(hβmem _ _ (le_max_left _ _) ((hf1 s t h0 h1).1.trans haε)).1.1, rfl⟩, rfl⟩
        · have h2 : 2 * s - a ≤ 0 := by
            rw [le_sub_comm, div_le_iff₀ ha0] at hr
            linarith
          rw [max_eq_right hr, show push s = 0 from max_eq_left h2]
          exact ⟨_, Or.inl ⟨hKF t, hr, by linarith [div_nonneg h0 ha0.le]⟩, rfl⟩
      · rw [hout x hx]
        exact ⟨(_, 1 / 2), Or.inr ⟨x.2, rfl⟩, rfl⟩
    · rintro ⟨⟨p, r⟩, hpr, rfl⟩
      rcases hpr with ⟨hp, hr1, hr2⟩ | ⟨hp, hr : r = 1 / 2⟩
      · obtain ⟨t, rfl⟩ := hKβ p hp
        have h0 : 0 ≤ (1 - r) * a := mul_nonneg (by linarith) ha0.le
        have h1 : (1 - r) * a ≤ a := by nlinarith
        refine ⟨⟨_, (hβmem _ t h0 (lt_of_le_of_lt h1 haε)).1.1⟩, ?_⟩
        rw [hin _ t h0 h1, mul_div_cancel_right₀ _ ha0.ne', sub_sub_cancel, max_eq_right hr1,
          show push ((1 - r) * a) = 0 from max_eq_left (by nlinarith)]
      · subst hr
        by_cases hpB : ∃ s t, 0 ≤ s ∧ s < a ∧ p = β (s, t)
        · obtain ⟨s, t, h0, h1, rfl⟩ := hpB
          refine ⟨⟨_, (hβmem ((s + a) / 2) t (by linarith) (by linarith)).1.1⟩, ?_⟩
          rw [hin _ t (by linarith) (by linarith),
            show push ((s + a) / 2) = s by simp only [push]; rw [max_eq_right] <;> linarith,
            max_eq_left]
          rw [sub_le_comm, le_div_iff₀ ha0]
          linarith
        · exact ⟨⟨p, hp⟩, hout _ ((hcases ⟨p, hp⟩).resolve_left hpB)⟩
  have : CompactSpace F := isCompact_iff_compactSpace.1 hF
  let e : F ≃ₜ pushedSurface F K.carrier :=
    Continuous.homeoOfEquivCompactToT2 (f := (Equiv.ofInjective f hinj).trans
      (Equiv.setCongr hrange)) (hfc.subtype_mk _)
  have he : ∀ x, (e x : EuclideanSpace ℝ (Fin 4)) = f x := fun x => rfl
  have h1 : ∀ x : F, (x : EuclideanSpace ℝ (Fin 3)) ∈ K.carrier →
      (e x : EuclideanSpace ℝ (Fin 4)) = (stereoInv x : EuclideanSpace ℝ (Fin 4)) := by
    intro x hx
    obtain ⟨t, ht⟩ := hKβ _ hx
    rw [he, hval x 0 t le_rfl ha0 ht.symm, show push 0 = 0 from max_eq_left (by linarith), ht,
      zero_div, sub_zero, max_eq_right (by norm_num), radialChart_apply, one_smul]
  refine ⟨e, h1, fun x => ⟨fun hn => ?_, fun hx => by rw [h1 x hx]; exact norm_eq_of_mem_sphere _⟩⟩
  rw [he] at hn
  rcases hcases x with ⟨s, t, h0, h2, hx⟩ | hx
  · rw [hval x s t h0 h2 hx, norm_radialChart _ (hf1 s t h0 h2).2.le] at hn
    rcases le_total (1 - s / a) (1 / 2) with hr | hr
    · rw [max_eq_left hr] at hn
      norm_num at hn
    · rw [max_eq_right hr, sub_eq_self, div_eq_zero_iff, or_iff_left ha0.ne'] at hn
      subst hn
      exact hx ▸ hKF t
  · rw [hout x hx, norm_radialChart _ (by norm_num)] at hn
    norm_num at hn

end TopologicalFour.InfiniteCyclic
