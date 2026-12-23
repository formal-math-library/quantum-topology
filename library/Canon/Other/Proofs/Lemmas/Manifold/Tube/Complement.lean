import Canon.Other.Proofs.Lemmas.Manifold.Tube.Retraction

/-!
# The complement of the core as the interior of the exterior

Pushing the discs of a tube radially outwards carries the complement of its core onto the
complement of the tube, which in a manifold without boundary is the interior of the exterior.
-/

noncomputable section

open Topology Set

namespace Canon

variable {X : Type*} [TopologicalSpace X] [T2Space X] {τ : SolidTorus → X}

/-- A map that is `f ∘ (id × g)` on the range of an open embedding of `S¹ × ℂ` and the identity
elsewhere is continuous away from the bad points of `g`, if `g` is the identity outside the disc of
radius two. -/
private theorem continuousAt_extend_radial {f : Circle × ℂ → X} (hf : IsOpenEmbedding f)
    {g : ℂ → ℂ} (hg : ∀ w, 2 ≤ ‖w‖ → g w = w) {x : X}
    (hx : ∀ q, f q = x → ContinuousAt g q.2) :
    ContinuousAt (Function.extend f (fun q => f (q.1, g q.2)) id) x := by
  by_cases hr : x ∈ range f
  · obtain ⟨q, rfl⟩ := hr
    refine hf.continuousAt_iff.1 ?_
    rw [show Function.extend f (fun q => f (q.1, g q.2)) id ∘ f = fun q => f (q.1, g q.2) from
      funext fun q => hf.injective.extend_apply _ _ q]
    exact hf.continuous.continuousAt.comp
      (continuousAt_fst.prodMk ((hx q rfl).comp continuousAt_snd))
  · have hcl : IsClosed (f '' (univ ×ˢ Metric.closedBall (0 : ℂ) 2)) :=
      ((isCompact_univ.prod (isCompact_closedBall 0 2)).image hf.continuous).isClosed
    have hxc : x ∉ f '' (univ ×ˢ Metric.closedBall (0 : ℂ) 2) := fun h =>
      hr (image_subset_range _ _ h)
    refine (continuousAt_id (x := x)).congr ?_
    filter_upwards [hcl.isOpen_compl.mem_nhds hxc] with y hy
    by_cases hy' : ∃ q, f q = y
    · obtain ⟨⟨z, w⟩, rfl⟩ := hy'
      rw [hf.injective.extend_apply, hg w]
      · rfl
      · by_contra hw
        exact hy ⟨_, ⟨mem_univ _, mem_closedBall_zero_iff.2 (not_le.1 hw).le⟩, rfl⟩
    · rw [Function.extend_apply' _ _ _ hy']

/-- The complement of the core of a tube is homeomorphic to the complement of the tube. -/
theorem IsTube.nonempty_homeomorph_compl_range (hτ : IsTube τ) :
    Nonempty (↥(tubeCore τ)ᶜ ≃ₜ ↥(range τ)ᶜ) := by
  obtain ⟨f, hf, hτf⟩ := hτ
  let g : ℂ → ℂ := fun w => ((max 1 ((1 + ‖w‖ / 2) / ‖w‖) : ℝ) : ℂ) * w
  let g' : ℂ → ℂ := fun u => ((min 1 (2 * (‖u‖ - 1) / ‖u‖) : ℝ) : ℂ) * u
  have hg : ∀ w, 2 ≤ ‖w‖ → g w = w := fun w hw => by
    have : (1 + ‖w‖ / 2) / ‖w‖ ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    simp [g, max_eq_left this]
  have hg' : ∀ u, 2 ≤ ‖u‖ → g' u = u := fun u hu => by
    have : (1 : ℝ) ≤ 2 * (‖u‖ - 1) / ‖u‖ := (one_le_div (by linarith)).2 (by linarith)
    simp [g', min_eq_left this]
  have hgc : ∀ w : ℂ, w ≠ 0 → ContinuousAt g w := fun w hw => by
    have := norm_ne_zero_iff.2 hw
    fun_prop (disch := assumption)
  have hgc' : ∀ u : ℂ, u ≠ 0 → ContinuousAt g' u := fun u hu => by
    have := norm_ne_zero_iff.2 hu
    fun_prop (disch := assumption)
  have key : ∀ w : ℂ, w ≠ 0 → ‖w‖ < 2 → ‖g w‖ = 1 + ‖w‖ / 2 ∧ g' (g w) = w := fun w hw h2 => by
    have hp := norm_pos_iff.2 hw
    have hc : 1 ≤ (1 + ‖w‖ / 2) / ‖w‖ := (one_le_div hp).2 (by linarith)
    have hn : ‖g w‖ = 1 + ‖w‖ / 2 := by
      simp only [g, norm_mul, Complex.norm_real, Real.norm_eq_abs, max_eq_right hc,
        abs_of_pos (zero_lt_one.trans_le hc), div_mul_cancel₀ _ hp.ne']
    refine ⟨hn, ?_⟩
    simp only [g'] at hn ⊢
    rw [hn]
    simp only [g, max_eq_right hc]
    rw [min_eq_right ((div_le_one (by linarith)).2 (by linarith)), ← mul_assoc,
      ← Complex.ofReal_mul,
        show 2 * (1 + ‖w‖ / 2 - 1) / (1 + ‖w‖ / 2) * ((1 + ‖w‖ / 2) / ‖w‖) = 1 by
        field_simp; ring, Complex.ofReal_one, one_mul]
  have key' : ∀ u : ℂ, 1 < ‖u‖ → ‖u‖ < 2 → ‖g' u‖ = 2 * (‖u‖ - 1) ∧ g (g' u) = u :=
    fun u h1 h2 => by
    have hp : (0 : ℝ) < ‖u‖ := by linarith
    have hc : 2 * (‖u‖ - 1) / ‖u‖ ≤ 1 := (div_le_one hp).2 (by linarith)
    have hc0 : 0 < 2 * (‖u‖ - 1) / ‖u‖ := div_pos (by linarith) hp
    have hn : ‖g' u‖ = 2 * (‖u‖ - 1) := by
      simp only [g', norm_mul, Complex.norm_real, Real.norm_eq_abs, min_eq_right hc,
        abs_of_pos hc0, div_mul_cancel₀ _ hp.ne']
    refine ⟨hn, ?_⟩
    simp only [g] at hn ⊢
    rw [hn]
    simp only [g', min_eq_right hc]
    rw [max_eq_right ((one_le_div (by linarith)).2 (by linarith)), ← mul_assoc,
      ← Complex.ofReal_mul,
        show (1 + 2 * (‖u‖ - 1) / 2) / (2 * (‖u‖ - 1)) * (2 * (‖u‖ - 1) / ‖u‖) = 1 by
        field_simp [(sub_pos.2 h1).ne']; ring, Complex.ofReal_one, one_mul]
  have hout : ∀ w : ℂ, w ≠ 0 → 1 < ‖g w‖ := fun w hw => by
    rcases lt_or_ge ‖w‖ 2 with h | h
    · rw [(key w hw h).1]
      linarith [norm_pos_iff.2 hw]
    · rw [hg w h]
      linarith
  have hin : ∀ u : ℂ, 1 < ‖u‖ → g' u ≠ 0 := fun u hu => by
    rw [← norm_pos_iff]
    rcases lt_or_ge ‖u‖ 2 with h | h
    · rw [(key' u hu h).1]
      linarith
    · rw [hg' u h]
      linarith
  have hl : ∀ w : ℂ, w ≠ 0 → g' (g w) = w := fun w hw => by
    rcases lt_or_ge ‖w‖ 2 with h | h
    exacts [(key w hw h).2, by rw [hg w h, hg' w h]]
  have hr : ∀ u : ℂ, 1 < ‖u‖ → g (g' u) = u := fun u hu => by
    rcases lt_or_ge ‖u‖ 2 with h | h
    exacts [(key' u hu h).2, by rw [hg' u h, hg u h]]
  have hcore : ∀ q : Circle × ℂ, f q ∈ tubeCore τ ↔ q.2 = 0 := fun ⟨z, w⟩ => by
    refine ⟨fun ⟨z', hz'⟩ => ?_, fun h => ⟨z, ?_⟩⟩
    · have := hf.injective ((hτf _).symm.trans hz')
      exact (congrArg Prod.snd this).symm
    · obtain rfl : w = 0 := h
      exact hτf _
  have htube : ∀ q : Circle × ℂ, f q ∈ range τ ↔ ‖q.2‖ ≤ 1 := fun ⟨z, w⟩ => by
    refine ⟨fun ⟨p, hp⟩ => ?_, fun h => ⟨(z, ⟨w, mem_closedBall_zero_iff.2 h⟩), hτf _⟩⟩
    rw [← congrArg Prod.snd (hf.injective ((hτf p).symm.trans hp))]
    exact mem_closedBall_zero_iff.1 p.2.2
  let e : X → X := Function.extend f (fun q => f (q.1, g q.2)) id
  let e' : X → X := Function.extend f (fun q => f (q.1, g' q.2)) id
  have he : ∀ q, e (f q) = f (q.1, g q.2) := fun q => hf.injective.extend_apply _ _ q
  have he' : ∀ q, e' (f q) = f (q.1, g' q.2) := fun q => hf.injective.extend_apply _ _ q
  have hid : ∀ x, x ∉ range f → e x = x ∧ e' x = x := fun x hx =>
    ⟨Function.extend_apply' _ _ _ hx, Function.extend_apply' _ _ _ hx⟩
  have hsub : tubeCore τ ⊆ range τ := range_comp_subset_range _ _
  have hne : ∀ x ∈ (range τ)ᶜ, ∀ q, f q = x → 1 < ‖q.2‖ := fun x hx q hq =>
    not_le.1 fun h => hx (hq ▸ (htube q).2 h)
  have hrange : range τ ⊆ range f := range_subset_iff.2 fun p => ⟨_, (hτf p).symm⟩
  have hm : ∀ x ∈ (tubeCore τ)ᶜ, e x ∈ (range τ)ᶜ ∧ e' (e x) = x := fun x hx => by
    by_cases hxf : x ∈ range f
    · obtain ⟨q, rfl⟩ := hxf
      have hw : q.2 ≠ 0 := fun h => hx ((hcore q).2 h)
      rw [he, he', hl _ hw]
      exact ⟨fun h => (hout _ hw).not_ge ((htube _).1 h), rfl⟩
    · rw [(hid x hxf).1, (hid x hxf).2]
      exact ⟨fun h => hxf (hrange h), rfl⟩
  have hm' : ∀ x ∈ (range τ)ᶜ, e' x ∈ (tubeCore τ)ᶜ ∧ e (e' x) = x := fun x hx => by
    by_cases hxf : x ∈ range f
    · obtain ⟨q, rfl⟩ := hxf
      rw [he', he, hr _ (hne _ hx q rfl)]
      exact ⟨fun h => hin _ (hne _ hx q rfl) ((hcore _).1 h), rfl⟩
    · rw [(hid x hxf).2, (hid x hxf).1]
      exact ⟨fun h => hx (hsub h), rfl⟩
  exact ⟨{
    toFun := fun x => ⟨e x, (hm x x.2).1⟩
    invFun := fun x => ⟨e' x, (hm' x x.2).1⟩
    left_inv := fun x => Subtype.ext (hm x x.2).2
    right_inv := fun x => Subtype.ext (hm' x x.2).2
    continuous_toFun := (continuous_iff_continuousAt.2 fun x =>
      (continuousAt_extend_radial hf hg fun q hq => hgc _ fun h =>
        x.2 (hq ▸ (hcore q).2 h)).comp continuous_subtype_val.continuousAt).subtype_mk _
    continuous_invFun := (continuous_iff_continuousAt.2 fun x =>
      (continuousAt_extend_radial hf hg' fun q hq => hgc' _ fun h => by
        have := hne _ x.2 q hq
        rw [h, norm_zero] at this
        linarith).comp continuous_subtype_val.continuousAt).subtype_mk _ }⟩

/-- In a manifold without boundary the interior of the exterior of a tube is homeomorphic to the
complement of its core. -/
theorem IsTube.nonempty_homeomorph_manifoldInterior (hX : manifoldInterior 3 X = univ)
    (hτ : IsTube τ) :
    Nonempty (↥(tubeCore τ)ᶜ ≃ₜ manifoldInterior 3 ↥(knotExterior τ)) := by
  have hint : ∀ x : knotExterior τ, x ∈ manifoldInterior 3 ↥(knotExterior τ) ↔
    (x : X) ∉ range τ := by
    intro x
    rw [← not_iff_not, not_not]
    change x ∈ manifoldBoundary 3 ↥(knotExterior τ) ↔ _
    rw [hτ.manifoldBoundary_knotExterior hX]
    refine ⟨fun ⟨t, ht⟩ => ht ▸ mem_range_self _, fun h => ?_⟩
    have hm : (x : X) ∈ τ '' SolidTorus.boundary := hτ.knotExterior_inter_range ▸ ⟨x.2, h⟩
    obtain ⟨-, ⟨t, rfl⟩, ht⟩ := hm
    exact ⟨t, Subtype.ext ht⟩
  have hsub : ∀ y ∈ (range τ)ᶜ, y ∈ knotExterior τ := fun y hy =>
    (hτ.knotExterior_union_range.symm ▸ mem_univ y : y ∈ knotExterior τ ∪ range τ).resolve_right hy
  obtain ⟨φ⟩ := hτ.nonempty_homeomorph_compl_range
  exact ⟨φ.trans
    { toFun := fun y => ⟨⟨y, hsub y y.2⟩, (hint _).2 y.2⟩
      invFun := fun y => ⟨y.1.1, (hint _).1 y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }⟩

end Canon
