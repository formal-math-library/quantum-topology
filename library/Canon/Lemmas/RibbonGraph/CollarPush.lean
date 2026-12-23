/-
The cube pressed away from its faces without a change of a ribbon diagram in it.
-/
import Canon.Lemmas.RibbonGraph.HeightProfiles
import Canon.Lemmas.RibbonGraph.Surface.DiagramMargin

/-!
# The cube pressed away from its faces

Near the faces of the cube a ribbon diagram consists of vertical segments.  So a map that presses
the cube onto the cube of the points at distance at least `η` from the faces and fixes all points at
distance at least `2 * η` does not change the part of the diagram in the smaller cube.

## Main definitions

* `RibbonGraphB.innerCube`: the points at distance at least `η` from the faces.
* `RibbonGraphB.Figure.IsStraightOff`: a figure consists of vertical segments outside this cube.
* `RibbonGraphB.IsCollarPush`: the map.

## Main results

* `RibbonGraphB.Diagram.exists_isStraightOff`: every diagram is straight near the faces.
* `RibbonGraphB.Diagram.exists_isCollarPush`: the map exists for every diagram.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped Topology ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

/-- The points of the cube at distance at least `η` from its faces. -/
def innerCube (η : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Icc η (1 - η) ×ˢ Icc η (1 - η) ×ˢ Icc η (1 - η)

/-- The interior of the inner cube. -/
theorem interior_innerCube (η : ℝ) :
    interior (innerCube η) = Ioo η (1 - η) ×ˢ Ioo η (1 - η) ×ˢ Ioo η (1 - η) := by
  rw [innerCube, interior_prod_eq, interior_prod_eq, interior_Icc]

/-- The inner cube is compact. -/
theorem isCompact_innerCube (η : ℝ) : IsCompact (innerCube η) :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

/-- The inner cube lies in the open cube. -/
theorem innerCube_subset_openCube {η : ℝ} (hη : 0 < η) : innerCube η ⊆ openCube := fun x hx => by
  have h : Icc η (1 - η) ⊆ Ioo 0 1 := fun t ht => ⟨hη.trans_le ht.1, by linarith [ht.2]⟩
  exact ⟨⟨h hx.1, h hx.2.1⟩, h hx.2.2⟩

/-- The inner cubes get smaller. -/
theorem innerCube_subset_innerCube {η η' : ℝ} (h : η ≤ η') : innerCube η' ⊆ innerCube η := by
  have h1 : Icc η' (1 - η') ⊆ Icc η (1 - η) := Icc_subset_Icc h (by linarith)
  exact prod_mono h1 (prod_mono h1 h1)

/-- A smooth increasing function presses the unit interval onto `[η, 1 - η]` and fixes the points of
`[2 * η, 1 - 2 * η]`. -/
theorem exists_collar_profile {η : ℝ} (h0 : 0 < η) (h : η < 1 / 4) :
    ∃ c : ℝ → ℝ, ContDiff ℝ ∞ c ∧ (∀ t, 0 < deriv c t) ∧ c 0 = η ∧ c 1 = 1 - η ∧
      ∀ t ∈ Icc (2 * η) (1 - 2 * η), c t = t := by
  obtain ⟨f, p, hf, hf', hp, hp', h1, h2⟩ := exists_glue_affine (f := fun t => 1 / 4 * t + η)
    (a := 1) (b := 0) (u := 0) (p := 2 * η) (by fun_prop)
    (fun t => by rw [(hasDerivAt_affine _ _ t).deriv]; norm_num) one_pos (by linarith) (by linarith)
  obtain ⟨c, q, hc, hc', hq, hq', h3, h4⟩ := exists_glue_affine hf hf' (a := 1 / 4) (b := 3 / 4 - η)
    (u := 1 - 2 * η) (p := 1) (by norm_num) (by linarith)
    (by rw [h2 _ (by linarith)]; linarith)
  refine ⟨c, hc, hc', ?_, ?_, fun t ht => ?_⟩
  · rw [h3 0 (by linarith), h1 0 le_rfl]
    ring
  · rw [h4 1 hq'.le]
    ring
  · rw [h3 t ht.2, h2 t (hp'.le.trans ht.1)]
    ring

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- At distance less than `η` from the faces of the cube, the figure `G` consists of vertical
segments over the boundary `A` below and `B` above, and its coupons are further away. -/
def Figure.IsStraightOff (G : Figure C) (A B : Boundary C) (η : ℝ) : Prop :=
  (∀ z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C, z.1 ∈ Icc 0 1 → z.1 ∉ innerCube η →
    (z ∈ G.1 ↔ ∃ top, |z.1.2.2 - level top| ≤ η ∧ z ∈ (if top then B else A).cylinder.1)) ∧
  ∀ w ∈ G.2, ∀ q, w.1 q ∈ interior (innerCube η)

/-- The map `b` presses the cube onto the points at distance at least `η` from its faces and fixes
the points at distance at least `2 * η`, and it does not change the figure `G` there. -/
structure IsCollarPush (G : Figure C) (η : ℝ) (b : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ b
  injective : Function.Injective b
  det_pos (x : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ b x (1, 0, 0)) (fderiv ℝ b x (0, 1, 0)) (fderiv ℝ b x (0, 0, 1))
  image_eq : b '' Icc 0 1 = innerCube η
  apply_eq {x : ℝ × ℝ × ℝ} (hx : x ∈ innerCube (2 * η)) : b x = x
  map_eq : G.map b = ({z | z ∈ G.1 ∧ z.1 ∈ innerCube η}, G.2)

variable {A B : Boundary C}

/-- **A diagram is straight near the faces.** -/
theorem Diagram.exists_isStraightOff (D : Diagram A B) :
    ∃ δ > 0, ∀ η ≤ δ, D.figure.IsStraightOff A B η := by
  obtain ⟨δ, hδ, h1, h2, h3, h4⟩ := D.exists_collar_margin
  refine ⟨δ, hδ, fun η hη => ⟨fun z hz hz' => ⟨fun h => ?_, ?_⟩, ?_⟩⟩
  · obtain ⟨a, b, c⟩ := h1 z h
    have hs : Icc δ (1 - δ) ⊆ Icc η (1 - η) := Icc_subset_Icc hη (by linarith)
    have hc : z.1.2.2 ∉ Icc η (1 - η) := fun hc => hz' ⟨hs a, hs b, hc⟩
    obtain ⟨top, ht⟩ : ∃ top, |z.1.2.2 - level top| ≤ η := by
      by_contra hn
      push Not at hn
      have hf := hn false
      have ht := hn true
      simp only [level, Bool.false_eq_true, if_false, if_true, sub_zero] at hf ht
      rw [abs_of_nonneg c.1] at hf
      rw [abs_of_nonpos (by linarith [c.2])] at ht
      exact hc ⟨hf.le, by linarith⟩
    exact ⟨top, ht, h2 top z h (ht.trans hη)⟩
  · rintro ⟨top, ht, h⟩
    exact h3 top z h (ht.trans hη)
  · rintro _ ⟨c, rfl⟩ q
    obtain ⟨a, b, e⟩ := h4 c q q.2
    have hs : Ioo δ (1 - δ) ⊆ Ioo η (1 - η) := Ioo_subset_Ioo hη (by linarith)
    rw [interior_innerCube]
    exact ⟨hs a, hs b, hs e⟩

/-- A smooth function applied to all coordinates of space. -/
theorem fderiv_coordinates {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (x v : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun x : ℝ × ℝ × ℝ => (c x.1, c x.2.1, c x.2.2)) x v =
      (deriv c x.1 * v.1, deriv c x.2.1 * v.2.1, deriv c x.2.2 * v.2.2) := by
  have h : ∀ {f : ℝ × ℝ × ℝ → ℝ} {f' : (ℝ × ℝ × ℝ) →L[ℝ] ℝ}, HasFDerivAt f f' x →
      HasFDerivAt (fun x => c (f x)) (deriv c (f x) • f') x := fun hf =>
    (hc.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt x hf
  rw [((h hasFDerivAt_fst).prodMk ((h hasFDerivAt_snd.fst).prodMk (h hasFDerivAt_snd.snd))).fderiv]
  rfl

/-- **The cube pressed away from its faces.** -/
theorem Diagram.exists_isCollarPush (D : Diagram A B) :
    ∃ δ > 0, ∀ η ∈ Ioo 0 δ, ∃ b, IsCollarPush D.figure η b := by
  obtain ⟨δ₀, hδ₀, h1, h2, h3, -⟩ := D.exists_collar_margin
  obtain ⟨δ₁, hδ₁, hs⟩ := D.exists_isStraightOff
  refine ⟨min (min (δ₀ / 2) (δ₁ / 2)) (1 / 4), by positivity, fun η ⟨hη, hη'⟩ => ?_⟩
  obtain ⟨⟨hη₀, hη₁⟩, hη4⟩ := (lt_min_iff.1 hη').imp_left lt_min_iff.1
  have hoff := hs (2 * η) (by linarith)
  obtain ⟨c, hc, hc', hc0, hc1, hcid⟩ := exists_collar_profile hη hη4
  have hmono : StrictMono c := strictMono_of_deriv_pos hc'
  have hmem : ∀ t, c t ∈ Icc η (1 - η) ↔ t ∈ Icc (0 : ℝ) 1 := fun t => by
    rw [← hc1, ← hc0]
    exact ⟨fun h => ⟨hmono.le_iff_le.1 h.1, hmono.le_iff_le.1 h.2⟩,
      fun h => ⟨hmono.monotone h.1, hmono.monotone h.2⟩⟩
  have hsurj : ∀ t ∈ Icc η (1 - η), ∃ s ∈ Icc (0 : ℝ) 1, c s = t := fun t ht =>
    intermediate_value_Icc zero_le_one hc.continuous.continuousOn (by rwa [hc0, hc1])
  have hd : ∀ t ∈ Ioo (2 * η) (1 - 2 * η), deriv c t = 1 := fun t ht => by
    have e : c =ᶠ[𝓝 t] id := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using hcid s (Ioo_subset_Icc_self hs)
    rw [e.deriv_eq, deriv_id]
  have hb : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => (c x.1, c x.2.1, c x.2.2) :=
    (hc.comp contDiff_fst).prodMk ((hc.comp contDiff_snd.fst).prodMk (hc.comp contDiff_snd.snd))
  have hlev : ∀ top, ∀ t ∈ Icc (0 : ℝ) 1, |c t - level top| ≤ 2 * η ↔ |t - level top| ≤ 2 * η := by
    intro top t ht
    have ht' := (hmem t).2 ht
    cases top
    · simp only [level, Bool.false_eq_true, if_false, sub_zero]
      rw [abs_of_nonneg (by linarith [ht'.1]), abs_of_nonneg ht.1]
      conv_lhs => rw [← hcid (2 * η) ⟨le_rfl, by linarith⟩]
      exact hmono.le_iff_le
    · simp only [level, if_true]
      rw [abs_of_nonpos (by linarith [ht'.2]), abs_of_nonpos (by linarith [ht.2])]
      have := hmono.le_iff_le (a := 1 - 2 * η) (b := t)
      rw [hcid (1 - 2 * η) ⟨by linarith, le_rfl⟩] at this
      constructor
      · intro h
        linarith [this.1 (by linarith)]
      · intro h
        linarith [this.2 (by linarith)]
  have hout : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Ioo (2 * η) (1 - 2 * η) →
      ∃ top, |t - level top| ≤ 2 * η := by
    intro t ht h
    rcases le_or_gt t (2 * η) with h' | h'
    · exact ⟨false, by simpa [level, abs_of_nonneg ht.1] using h'⟩
    · refine ⟨true, ?_⟩
      rw [level, if_pos rfl, abs_of_nonpos (by linarith [ht.2])]
      by_contra hn
      exact h ⟨h', by linarith⟩
  set b : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x => (c x.1, c x.2.1, c x.2.2) with hbdef
  have himg : b '' Icc 0 1 = innerCube η := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(hmem _).2 ⟨hx.1.1, hx.2.1⟩, (hmem _).2 ⟨hx.1.2.1, hx.2.2.1⟩,
        (hmem _).2 ⟨hx.1.2.2, hx.2.2.2⟩⟩
    · rintro ⟨hx, hy, hz⟩
      obtain ⟨x, hx, ex⟩ := hsurj _ hx
      obtain ⟨y, hy, ey⟩ := hsurj _ hy
      obtain ⟨z, hz, ez⟩ := hsurj _ hz
      exact ⟨(x, y, z), ⟨⟨hx.1, hy.1, hz.1⟩, hx.2, hy.2, hz.2⟩, Prod.ext ex (Prod.ext ey ez)⟩
  have hid : ∀ x ∈ innerCube (2 * η), b x = x := fun x hx =>
    Prod.ext (hcid _ hx.1) (Prod.ext (hcid _ hx.2.1) (hcid _ hx.2.2))
  refine ⟨b, hb, fun x y h => ?_, fun x => ?_, himg, fun {x} => hid x, ?_⟩
  · simp only [hbdef, Prod.mk.injEq] at h
    exact Prod.ext (hmono.injective h.1)
      (Prod.ext (hmono.injective h.2.1) (hmono.injective h.2.2))
  · simp only [hbdef, fderiv_coordinates hc, det3]
    have := mul_pos (hc' x.1) (mul_pos (hc' x.2.1) (hc' x.2.2))
    simpa using this
  have hside : ∀ z ∈ D.figure.1, c z.1.1 = z.1.1 ∧ c z.1.2.1 = z.1.2.1 ∧ deriv c z.1.1 = 1 ∧
      deriv c z.1.2.1 = 1 := fun z hz => by
    obtain ⟨a, b, -⟩ := h1 z hz
    have h : Icc δ₀ (1 - δ₀) ⊆ Ioo (2 * η) (1 - 2 * η) := fun t ht =>
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ⟨hcid _ (Ioo_subset_Icc_self (h a)), hcid _ (Ioo_subset_Icc_self (h b)), hd _ (h a),
      hd _ (h b)⟩
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) ?_
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨e1, e2, e3, e4⟩ := hside z hz
    have hz1 := h1 z hz
    refine ⟨?_, ?_⟩
    · simp only [hbdef, fderiv_coordinates hc, e1, e2, e3, e4, one_mul]
      by_cases h : z.1.2.2 ∈ Ioo (2 * η) (1 - 2 * η)
      · rw [hcid _ (Ioo_subset_Icc_self h), hd _ h, one_mul, one_mul]
        exact hz
      · obtain ⟨top, ht⟩ := hout _ hz1.2.2 h
        obtain ⟨a, ha, t, ht', x, hx, y, hy, w, rfl⟩ := h2 top z hz (by linarith)
        refine h3 top _ ⟨a, ha, c t, ?_, deriv c t * x, mul_pos (hc' t) hx, y, hy,
          deriv c t * w, ?_⟩ ?_
        · have := (hmem t).2 ht'
          exact ⟨by linarith [this.1], by linarith [this.2]⟩
        · simp [mul_assoc]
        · have := (hlev top t ht').2 ht
          dsimp only
          linarith
    · rw [← himg]
      have h := sub_le_self (1 : ℝ) hδ₀.le
      exact ⟨z.1, ⟨⟨hδ₀.le.trans hz1.1.1, hδ₀.le.trans hz1.2.1.1, hz1.2.2.1⟩,
        hz1.1.2.trans h, hz1.2.1.2.trans h, hz1.2.2.2⟩, rfl⟩
  · rintro ⟨hz, hz'⟩
    obtain ⟨e1, e2, e3, e4⟩ := hside z hz
    by_cases h : z.1.2.2 ∈ Ioo (2 * η) (1 - 2 * η)
    · refine ⟨z, hz, ?_⟩
      simp only [hbdef, fderiv_coordinates hc, e1, e2, e3, e4, one_mul,
        hcid _ (Ioo_subset_Icc_self h), hd _ h]
    · obtain ⟨top, ht⟩ := hout _ (h1 z hz).2.2 h
      obtain ⟨a, ha, t, ht', x, hx, y, hy, w, rfl⟩ := h2 top z hz (by linarith)
      obtain ⟨s, hs, rfl⟩ := hsurj t hz'.2.2
      have hs' := (hlev top s hs).1 ht
      have hd0 := (hc' s).ne'
      refine ⟨((a.1.1, a.1.2, s), (0, 0, (deriv c s)⁻¹ * x * outward a.2.2.2),
        (y * a.2.1.1, y * a.2.1.2, (deriv c s)⁻¹ * w), a.2.2.1), h3 top _ ⟨a, ha, s, hs, _,
          mul_pos (inv_pos.2 (hc' s)) hx, y, hy, _, rfl⟩ (by dsimp only; linarith), ?_⟩
      simp only at e1 e2 e3 e4
      simp only [hbdef, fderiv_coordinates hc, e1, e2, e3, e4, one_mul, mul_zero]
      simp only [← mul_assoc, mul_inv_cancel₀ hd0, one_mul]
  · refine (image_congr (g := id) fun w hw => ?_).trans (image_id _)
    exact Prod.ext (funext fun q => hid _ (interior_subset (hoff.2 w hw q))) rfl

end RibbonGraphB

end
