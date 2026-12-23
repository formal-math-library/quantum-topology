/-
The straightening of a free band beside an affine box of a picture, for the soundness of the
value of the disc.
-/
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.AffineBox
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.BandFigure
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.CubeSqueeze
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.SplitLevel
import Canon.Lemmas.RibbonGraph.Surface.Locality.CollarPush

/-!
# Straightening a band beside a box

The diagrams of a picture in an affine box have the same points outside the open box. With the
part in the box squeezed into the lower corner, a band of heights in the upper middle of the box
that is free of the coupons outside meets no coupon and has the points inside the box over a
small square off the centre. A regular level in the band is straightened by a horizontal motion
away from a rectangle about the centre, which carries the points outside the box to vertical
segments.

## Main statements

* `RibbonGraphB.SurfaceDiagram.IsCubePicture.exists_band_motion`
-/

open CategoryTheory MonoidalCategory Set Function Filter TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

/-- **A band straightened away from the axis of a box.** Outside the open box the diagrams
pictured in it are carried by one horizontal motion, supported away from a rectangle about the
axis, to vertical segments near a height in the band. -/
theorem SurfaceDiagram.IsCubePicture.exists_band_motion {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [RightRigidCategory C] {A B X Y : Boundary C} {n : ℕ}
    {c : (ℝ × ℝ) × ℝ} {s l u : ℝ} (T : Fin n → Diagram A B) (E : Fin n → Diagram X Y)
    (h : IsCubePicture (affineBox c s) (fun i => (E i).figure) fun i => (T i).toSurface)
    (i₀ : Fin n) (hs : 0 < s) (hl : c.2 ≤ l) (hlu : l < u) (hu : u ≤ c.2 + s / 4)
    (hfree : ∀ i, ∀ w ∈ ((T i).toSurface.figure.outside (affineBox c s '' Icc 0 1)).2, ∀ q,
      (w.1 q).2 ∉ Ioo l u) :
    ∃ (t e : ℝ) (Q : Boundary C) (G : ℝ → (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ) (K : Set ((ℝ × ℝ) × ℝ)),
      0 < e ∧ l < t - e ∧ t + e < u ∧ IsHorizontalMotion G K ∧
      K ⊆ (openSquareOpens : Set (ℝ × ℝ)) ×ˢ Ioo (0 : ℝ) 1 ∧
      (∀ p ∈ K, ¬(|p.1.1 - c.1.1| ≤ s / 16 ∧ |p.1.2 - c.1.2| ≤ s / 32) ∧ p.2 ∈ Ioo l u) ∧
      (∀ a ∈ Q.pts, a.1 ≠ c.1) ∧
      ∀ i z, |z.1.2 - t| ≤ e → (z ∈ (Q.toSurface.segments (Icc 0 1)).1 ↔
        ∃ z₀ ∈ (T i).toSurface.figure.1, z₀.1 ∉ affineBox c s '' openCube ∧
          (G 1 z₀.1, spaceMapDeriv (G 1) z₀.1 z₀.2.1, spaceMapDeriv (G 1) z₀.1 z₀.2.2.1,
            z₀.2.2.2) = z) := by
  -- the squeeze of the box into its lower corner
  obtain ⟨δ, hδ, hδ8, hm⟩ := Diagram.exists_common_margin E
  set x₀ : ℝ × ℝ × ℝ := (1 / 4, 1 / 4, 1 / 4) with hx₀def
  set sf : ℝ := 3 / 4 with hsfdef
  have hsf : sf ∈ Ico (0 : ℝ) 1 := by constructor <;> norm_num [hsfdef]
  have hx₀ : x₀ ∈ Icc ((δ, δ, δ) : ℝ × ℝ × ℝ) (1 - δ, 1 - δ, 1 - δ) := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp only [hx₀def] <;> linarith
  have hsq : ∀ i p, ∀ q ∈ unitSquare,
      (E i).plaque p q ∈ Icc ((δ, δ, δ) : ℝ × ℝ × ℝ) (1 - δ, 1 - δ, 1 - δ) := fun i p q hq => by
    obtain ⟨a, b, d⟩ := (hm i).2.2.2 p q hq
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp only <;>
      linarith [a.1, a.2, b.1, b.2, d.1, d.2]
  obtain ⟨T', -, hT', -⟩ := h.exists_squeezed T E (δ := δ) (sf := sf) (x₀ := x₀) hδ hδ8 hsf hx₀
    (fun i => (hm i).1) (fun i => (hm i).2.1) (fun i => (hm i).2.2.1) hsq
    (by constructor <;> norm_num [hsfdef, hx₀def] <;> linarith)
    (fun x hx => by
      obtain ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩ := hx
      simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at a1 a2 a3 b1 b2 b3
      refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;>
        simp [homothetyMap, hx₀def, hsfdef] <;> linarith)
    (fun i p q hq => by
      simp only [heightCovector_affineBox, pairing, zero_mul, zero_add]
      exact mul_pos hs ((E i).plaque_upward p q hq))
  set g := mainSqueeze δ x₀ sf 1 with hgdef
  set R := (T' i₀).toSurface with hR
  have hRfig : R.figure = (T i₀).toSurface.figure.mapSpace (cubeMap (affineBox c s) g) := hT' i₀
  have hmem := h.mem_mapSpace_cubeMap_iff (g := g) isCompact_Icc (wideMiddle_subset hδ)
    (contDiff_mainSqueeze_right δ x₀ sf 1) (fun x hx => mainSqueeze_eq_self hδ 1 hx) i₀
  -- the plaques of the squeezed diagram avoid the band
  have havoid : ∀ p, ∀ q ∈ unitSquare, (R.plaque p q).2 ∉ Ioo l u := by
    intro p q hq hI
    have hw : (unitSquare.domRestrict (R.plaque p), Arrow.mk (R.colouring.coupon p)) ∈
        ((T i₀).toSurface.figure.mapSpace (cubeMap (affineBox c s) g)).2 := hRfig ▸ mem_range_self p
    rcases h.cases_of_mem_mapSpace_cubeMap (wideMiddle_subset hδ)
      (fun x hx => mainSqueeze_eq_self hδ 1 hx) i₀ hw with hw' | ⟨p', hp'⟩
    · exact hfree i₀ _ hw' ⟨q, hq⟩ hI
    · have e : R.plaque p q = affineBox c s (g ((E i₀).plaque p' q)) := congrFun hp' ⟨q, hq⟩
      rw [e, hgdef, mainSqueeze_one_eq hδ hsf hx₀ (hsq i₀ p' q hq)] at hI
      have h1 := hI.1
      simp [affineBox, homothetyMap, hx₀def, hsfdef] at h1
      obtain ⟨-, -, d⟩ := (hm i₀).2.2.2 p' q hq
      nlinarith [d.2]
  -- a regular height in the band
  obtain ⟨t, ht, hts⟩ := exists_mem_Ioo_deriv_ne_zero (f := fun r y => (R.strand r y).2)
    (fun r => (R.strand_contMDiff r).2.differentiable (by simp)) hlu
  have hreg : R.IsRegularLevel t :=
    ⟨fun p q hq e => havoid p q hq (e ▸ ht), fun r y _ e => hts r y e⟩
  obtain ⟨e₀, he₀, he₁, he₂⟩ : ∃ e > (0 : ℝ), l < t - e ∧ t + e < u := by
    refine ⟨min (t - l) (u - t) / 2, half_pos (lt_min (sub_pos.2 ht.1) (sub_pos.2 ht.2)), ?_, ?_⟩
    · linarith [min_le_left (t - l) (u - t), ht.1]
    · linarith [min_le_right (t - l) (u - t), ht.2]
  have hbox : ∀ x : ℝ × ℝ × ℝ, x ∈ Icc (0 : ℝ × ℝ × ℝ) 1 → (affineBox c s x).2 ∈ Icc
      (c.2 - s / 2) (c.2 + s / 2) := fun x hx => by
    obtain ⟨⟨-, -, a3⟩, -, -, b3⟩ := hx
    simp only [Prod.snd_zero, Prod.snd_one] at a3 b3
    constructor <;> simp only [affineBox] <;> nlinarith
  have hht : t ∈ Ioo (0 : ℝ) 1 := by
    have h₀ := (h.cube.2.2.2 0 (left_mem_Icc.2 zero_le_one)).2.1
    have h₁ := (h.cube.2.2.2 1 (right_mem_Icc.2 zero_le_one)).2.1
    simp [affineBox] at h₀ h₁
    constructor <;> linarith [ht.1, ht.2, h₀.1, h₁.2]
  -- points near the band
  have hinOpen : ∀ x : (ℝ × ℝ) × ℝ, |x.1.1 - c.1.1| ≤ s / 16 → |x.1.2 - c.1.2| ≤ s / 32 →
      x.2 ∈ Ioo l u → x ∈ affineBox c s '' openCube := fun x h1 h2 h3 => by
    obtain ⟨a1, a2⟩ := abs_le.1 h1
    obtain ⟨b1, b2⟩ := abs_le.1 h2
    refine ⟨((x.1.1 - c.1.1) / (2 * s) + 1 / 2, (x.1.2 - c.1.2) / s + 1 / 2,
      (x.2 - c.2) / s + 1 / 2), ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
    all_goals
      first
        | (field_simp; linarith [h3.1, h3.2])
        | (simp only [affineBox]; ext <;> field_simp <;> ring)
  set K₁ := (affineBox c s '' openCube)ᶜ with hK₁
  set K₂ := affineBox c s '' Icc ((3 / 16, 3 / 16, 3 / 16) : ℝ × ℝ × ℝ) (7 / 16, 7 / 16, 7 / 8)
    with hK₂
  have hK₂sub : Icc ((3 / 16, 3 / 16, 3 / 16) : ℝ × ℝ × ℝ) (7 / 16, 7 / 16, 7 / 8) ⊆ openCube := by
    rintro x ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> simp only at * <;> linarith
  have hpt : ∀ z ∈ R.figure.1, z.1.2 ∈ Ioo l u → z.1 ∈ K₁ ∪ K₂ := by
    intro z hz hzI
    rw [hRfig] at hz
    rcases (hmem z).1 hz with ⟨-, ho⟩ | ⟨d, hd, -, rfl⟩
    · exact Or.inl ho
    · obtain ⟨h1, h2, h3⟩ := (hm i₀).1 d hd
      have h1' : d.1.1 ∈ Icc δ (1 - δ) := ⟨by linarith [h1.1], by linarith [h1.2]⟩
      have h2' : d.1.2.1 ∈ Icc δ (1 - δ) := ⟨by linarith [h2.1], by linarith [h2.2]⟩
      have hgz : (g d.1).2.2 = squeezeLine (δ / 2) δ (1 - δ) x₀.2.2 sf d.1.2.2 := by
        rw [hgdef, mainSqueeze_one, boxSqueeze_height, plateau_eq_one (half_pos hδ) h1'.1 h1'.2,
          plateau_eq_one (half_pos hδ) h2'.1 h2'.2, mul_one, mul_one]
      have hz3 : (g d.1).2.2 ∈ Icc (1 / 2 : ℝ) (3 / 4) := by
        have e : c.2 + s * ((g d.1).2.2 - 1 / 2) ∈ Ioo l u := hzI
        constructor <;> nlinarith [e.1, e.2]
      have hline := mainSqueeze_one_eq_line hδ hsf hx₀ h1' h2'
        (hgz ▸ ⟨by linarith [hz3.1], by linarith [hz3.2]⟩)
      refine Or.inr ⟨g d.1, ?_, rfl⟩
      have e1 : (g d.1).1 = 1 / 4 + 1 / 4 * (d.1.1 - 1 / 4) := by
        rw [hgdef, hline]
        norm_num [homothetyMap, hx₀def, hsfdef]
      have e2 : (g d.1).2.1 = 1 / 4 + 1 / 4 * (d.1.2.1 - 1 / 4) := by
        rw [hgdef, hline]
        norm_num [homothetyMap, hx₀def, hsfdef]
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp only <;>
        linarith [h1'.1, h1'.2, h2'.1, h2'.2, hz3.1, hz3.2]
  have hsupp : ∀ x ∈ R.support, x.2 ∈ Ioo l u → x ∈ K₁ ∪ K₂ := by
    intro x hx hxI
    rw [R.support_eq_figure] at hx
    rcases hx with ⟨z, hz, rfl⟩ | hx
    · exact hpt z hz hxI
    · obtain ⟨w, ⟨p, rfl⟩, q, rfl⟩ := mem_iUnion₂.1 hx
      exact absurd hxI (havoid p q q.2)
  -- the straightening away from the rectangle
  let O : Opens (ℝ × ℝ) := ⟨(Icc (c.1.1 - s / 16) (c.1.1 + s / 16) ×ˢ
    Icc (c.1.2 - s / 32) (c.1.2 + s / 32))ᶜ, (isClosed_Icc.prod isClosed_Icc).isOpen_compl⟩
  have hOmem : ∀ {p : ℝ × ℝ}, p ∈ O ↔ ¬(|p.1 - c.1.1| ≤ s / 16 ∧ |p.2 - c.1.2| ≤ s / 32) :=
    fun {p} => by
      show ¬(_ ∧ _) ↔ _
      simp only [abs_le, mem_Icc]
      constructor <;> intro h' ⟨⟨a, b⟩, c', d⟩ <;>
        exact h' ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  obtain ⟨G, K, Qs, e, hG, hK, hKU, he, hQ⟩ := R.exists_straightening_split hht he₀ hreg O
    (fun x hx hxt => hOmem.2 fun hr => by
      rcases hsupp x hx (hxt ▸ ht) with h1 | ⟨y, ⟨⟨-, -, -⟩, b1, -, -⟩, rfl⟩
      · exact h1 (hinOpen x hr.1 hr.2 (hxt ▸ ht))
      · have := (abs_le.1 hr.1).1
        simp only [affineBox] at this b1
        nlinarith)
    (h.cube.isOpen_image.isClosed_compl)
    ((isCompact_Icc.image h.cube.contMDiff.continuous).isClosed)
    (disjoint_compl_left.mono_right (image_mono hK₂sub))
    fun x hx hxe => hsupp x hx ⟨by linarith [(abs_le.1 hxe).1], by linarith [(abs_le.1 hxe).2]⟩
  obtain ⟨Q, rfl⟩ : ∃ Q : Boundary C, Q.toSurface = Qs :=
    ⟨_, Boundary.surfaceEquiv.right_inv Qs⟩
  have hband : ∀ p ∈ K, ¬(|p.1.1 - c.1.1| ≤ s / 16 ∧ |p.1.2 - c.1.2| ≤ s / 32) ∧ p.2 ∈ Ioo l u :=
    fun p hp => ⟨hOmem.1 (hK hp).1, by linarith [(hK hp).2.1], by linarith [(hK hp).2.2]⟩
  -- the points outside the box are those of the squeezed diagram
  have hout : ∀ z, (z ∈ R.figure.1 ∧ z.1 ∈ K₁) ↔
      (z ∈ (T i₀).toSurface.figure.1 ∧ z.1 ∉ affineBox c s '' openCube) := by
    intro z
    rw [hRfig]
    refine ⟨fun ⟨hz, ho⟩ => ⟨?_, ho⟩, fun ⟨hz, ho⟩ => ⟨(hmem z).2 (Or.inl ⟨hz, ho⟩), ho⟩⟩
    rcases (hmem z).1 hz with ⟨hz', -⟩ | ⟨d, hd, hdo, rfl⟩
    · exact hz'
    · refine absurd (mem_image_of_mem _ ?_) ho
      by_contra hn
      have hfx : g (g d.1) = g d.1 :=
        mainSqueeze_eq_self hδ 1 fun hm' => hn (wideMiddle_subset hδ hm')
      exact hn (by rw [(mainSqueeze_properties hδ hsf hx₀ 1).1 hfx]; exact hdo)
  have hev : ∀ i z, |z.1.2 - t| ≤ e → (z ∈ (Q.toSurface.segments (Icc 0 1)).1 ↔
      ∃ z₀ ∈ (T i).toSurface.figure.1, z₀.1 ∉ affineBox c s '' openCube ∧
        (G 1 z₀.1, spaceMapDeriv (G 1) z₀.1 z₀.2.1, spaceMapDeriv (G 1) z₀.1 z₀.2.2.1,
          z₀.2.2.2) = z) := by
    intro i z hz
    rw [hQ z hz]
    constructor
    · rintro ⟨z₀, h0, h1, e'⟩
      obtain ⟨h2, h3⟩ := (hout z₀).1 ⟨h0, h1⟩
      exact ⟨z₀, h.mem_of_notMem_openCube i₀ i h2 h3, h3, e'⟩
    · rintro ⟨z₀, h0, h1, e'⟩
      obtain ⟨h2, h3⟩ := (hout z₀).2 ⟨h.mem_of_notMem_openCube i i₀ h0 h1, h1⟩
      exact ⟨z₀, h2, h3, e'⟩
  refine ⟨t, e, Q, G, K, he.1, by linarith [he.2], by linarith [he.2], hG, hKU, hband,
    fun a ha hac => ?_, hev⟩
  obtain ⟨z₀, -, ho, hz⟩ := (hev i₀
    ((a.1, t), (0, 0, 1 * outward a.2.2.2), (1 * a.2.1.1, 1 * a.2.1.2, (0 : ℝ)), a.2.2.1)
    (by simp [he.1.le])).1
    ⟨_, ⟨a, ha, rfl⟩, t, Ioo_subset_Icc_self hht, 1, one_pos, 1, one_pos, 0, rfl⟩
  have e₁ : G 1 z₀.1 = (a.1, t) := congrArg Prod.fst hz
  have hc : ((a.1, t) : (ℝ × ℝ) × ℝ) ∉ K := fun hm' => (hband _ hm').1
    (by rw [hac]; simp; constructor <;> linarith)
  have e₂ : z₀.1 = (a.1, t) := hG.injective 1 (e₁.trans (hG.eq_self 1 _ hc).symm)
  exact ho (hinOpen _ (by rw [e₂, hac]; simp; linarith) (by rw [e₂, hac]; simp; linarith)
    (by rw [e₂]; exact ht))

end RibbonGraphB

end
