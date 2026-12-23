/-
A picture over the square squeezed into a straightened band of heights, for the value of skein
relations over the square.
-/
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.BandMotion
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.BoxSlab
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.CubeSqueeze
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.SlabCut
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.SmallCopy
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.SqueezedColumn

/-!
# Slabs of vertical ribbons and a small box

Diagrams over the square pictured in an affine box, with a band of heights inside the box free of
the coupons outside it, deform to composites of fixed morphisms with slabs that consist of
vertical ribbons and of small copies of the parts: a level of the band is straightened by a
horizontal motion that stays away from the column over the centre of the box, and the box is
squeezed into this column at this level.

## Main statements

* `RibbonGraphB.SurfaceDiagram.IsCubePicture.exists_squeezed_band`
* `RibbonGraphB.SurfaceDiagram.IsCubePicture.exists_slab`
-/

open CategoryTheory MonoidalCategory Set Filter TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB.SurfaceDiagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B X Y : Boundary C} {n : ℕ} {c : (ℝ × ℝ) × ℝ} {s : ℝ}

/-- **A box squeezed into a straightened band.** The box of a picture is squeezed over its centre
by the fraction `sf` and a horizontal motion away from the column over the centre follows. The
diagrams obtained are pictured in the small box; at the heights of the band they consist of the
images of the points outside the box and of the squeezed parts. -/
theorem IsCubePicture.exists_squeezed_band {T : Fin n → Diagram A B} {E : Fin n → Diagram X Y}
    (h : IsCubePicture (affineBox c s) (fun i => (E i).figure) fun i => (T i).toSurface)
    (hs : 0 < s) {δ sf ζ t e l u : ℝ} (hδ : 0 < δ) (hδ8 : δ ≤ 1 / 8)
    (hm : ∀ i, (∀ z ∈ (E i).figure.1, z.1.1 ∈ Icc (2 * δ) (1 - 2 * δ) ∧
        z.1.2.1 ∈ Icc (2 * δ) (1 - 2 * δ) ∧ z.1.2.2 ∈ Icc (0 : ℝ) 1) ∧
      (∀ top, ∀ z ∈ (E i).figure.1, |z.1.2.2 - level top| ≤ 2 * δ →
        z ∈ (if top then Y else X).cylinder.1) ∧
      (∀ top, ∀ z ∈ (if top then Y else X).cylinder.1,
        |z.1.2.2 - level top| ≤ 2 * δ → z ∈ (E i).figure.1) ∧
      ∀ c, ∀ q ∈ unitSquare, ((E i).plaque c q).1 ∈ Ioo (2 * δ) (1 - 2 * δ) ∧
        ((E i).plaque c q).2.1 ∈ Ioo (2 * δ) (1 - 2 * δ) ∧
          ((E i).plaque c q).2.2 ∈ Ioo (2 * δ) (1 - 2 * δ))
    (hsf : sf ∈ Ico (31 / 32 : ℝ) 1) (hζ : ζ ∈ Icc (1 / 4 : ℝ) (3 / 4))
    {G : ℝ → (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ} {K : Set ((ℝ × ℝ) × ℝ)} (hG : IsHorizontalMotion G K)
    (hKU : K ⊆ (openSquareOpens : Set (ℝ × ℝ)) ×ˢ Ioo (0 : ℝ) 1)
    (hK : ∀ p ∈ K, ¬(|p.1.1 - c.1.1| ≤ s / 16 ∧ |p.1.2 - c.1.2| ≤ s / 32))
    (hband : ∀ y, |y - t| ≤ e → y ∈ Ioo (c.2 + s * (δ - 1 / 2)) (c.2 + s * (1 / 2 - δ)))
    (hfree : ∀ i, ∀ w ∈ ((T i).toSurface.figure.outside (affineBox c s '' Icc 0 1)).2, ∀ q,
      (w.1 q).2 ∉ Ioo l u) :
    ∃ (T₃ : Fin n → Diagram A B)
      (T' : Fin n → SurfaceDiagram openSquareOpens A.toSurface B.toSurface),
      (∀ i, (T i).IsDeformableTo (T₃ i)) ∧ (∀ i, (T₃ i).toSurface.Isomorphic (T' i)) ∧
      IsCubePicture (affineBox (c.1, c.2 + s * (sf * (ζ - 1 / 2))) (s * (1 - sf)))
        (fun i => (E i).figure) T' ∧
      (∀ i z, |z.1.2 - t| ≤ e → (z ∈ (T' i).figure.1 ↔
        (∃ z₀ ∈ (T i).toSurface.figure.1, z₀.1 ∉ affineBox c s '' openCube ∧
          (G 1 z₀.1, spaceMapDeriv (G 1) z₀.1 z₀.2.1, spaceMapDeriv (G 1) z₀.1 z₀.2.2.1,
            z₀.2.2.2) = z) ∨
          ∃ d ∈ (E i).figure.1, d.1 ∈ openCube ∧
            (affineBox c s (mainSqueeze δ (1 / 2, 1 / 2, ζ) sf 1 d.1),
              spaceDeriv (affineBox c s) (mainSqueeze δ (1 / 2, 1 / 2, ζ) sf 1 d.1)
                (fderiv ℝ (mainSqueeze δ (1 / 2, 1 / 2, ζ) sf 1) d.1 d.2.1),
              spaceDeriv (affineBox c s) (mainSqueeze δ (1 / 2, 1 / 2, ζ) sf 1 d.1)
                (fderiv ℝ (mainSqueeze δ (1 / 2, 1 / 2, ζ) sf 1) d.1 d.2.2.1), d.2.2.2) = z)) ∧
      ∀ i, ∀ w ∈ ((T' i).figure.outside
        (affineBox (c.1, c.2 + s * (sf * (ζ - 1 / 2))) (s * (1 - sf)) '' Icc 0 1)).2, ∀ q,
        (w.1 q).2 ∉ Ioo l u := by
  set x₀ : ℝ × ℝ × ℝ := (1 / 2, 1 / 2, ζ) with hx₀def
  have hsf' : sf ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hsf.1], hsf.2⟩
  have hζ' : ζ ∈ Icc δ (1 - δ) := ⟨by linarith [hζ.1], by linarith [hζ.2]⟩
  have hx₀ : x₀ ∈ Icc ((δ, δ, δ) : ℝ × ℝ × ℝ) (1 - δ, 1 - δ, 1 - δ) := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp only [hx₀def] <;> linarith [hζ'.1, hζ'.2]
  have hm0 : 0 < 1 - sf := sub_pos.2 hsf.2
  have hL : MapsTo (homothetyMap x₀ sf) (Icc 0 1) openCube := by
    rintro x ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩
    simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at a1 a2 a3 b1 b2 b3
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;>
      simp only [homothetyMap, hx₀def, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;>
      nlinarith [hζ.1, hζ.2, hsf.1]
  have hmid : ∀ i c', ∀ q ∈ unitSquare,
      (E i).plaque c' q ∈ Icc ((δ, δ, δ) : ℝ × ℝ × ℝ) (1 - δ, 1 - δ, 1 - δ) := fun i c' q hq => by
    obtain ⟨a, b, d⟩ := (hm i).2.2.2 c' q hq
    exact ⟨⟨by linarith [a.1], by linarith [b.1], by linarith [d.1]⟩, by linarith [a.2],
      by linarith [b.2], by linarith [d.2]⟩
  obtain ⟨T₃, hdef, hfig₃, hpic⟩ := h.exists_squeezed T E hδ hδ8 hsf' hx₀ (fun i => (hm i).1)
    (fun i => (hm i).2.1) (fun i => (hm i).2.2.1) hmid
    ⟨by nlinarith [hζ.1, hsf.1], by nlinarith [hζ.2, hsf.1]⟩ hL fun i c' q hq => by
      rw [heightCovector_affineBox]
      simpa [pairing] using mul_pos hs ((E i).plaque_upward c' q hq)
  -- the small box
  set c₃ : (ℝ × ℝ) × ℝ := (c.1, c.2 + s * (sf * (ζ - 1 / 2))) with hc₃
  have hβ₃ : affineBox c s ∘ homothetyMap x₀ sf = affineBox c₃ (s * (1 - sf)) := by
    rw [affineBox_comp_homothetyMap]
    simp only [hx₀def, hc₃, sub_self, mul_zero, add_zero]
  rw [hβ₃] at hpic
  set g := mainSqueeze δ x₀ sf 1 with hg
  have hgs : ContDiff ℝ ∞ g := contDiff_mainSqueeze_right δ x₀ sf 1
  have hgfix : ∀ x ∉ Icc ((δ / 2, δ / 2, δ / 2) : ℝ × ℝ × ℝ) (1 - δ / 2, 1 - δ / 2, 1 - δ / 2),
      g x = x := fun x hx => mainSqueeze_eq_self hδ 1 hx
  -- the motion fixes the column
  have hGev : ∀ p : (ℝ × ℝ) × ℝ, |p.1.1 - c.1.1| ≤ s * (1 - sf) →
      |p.1.2 - c.1.2| ≤ s * (1 - sf) / 2 → ∀ᶠ y in 𝓝 p, G 1 y = y := fun p e1 e2 =>
    eventually_of_mem (hG.isCompact.isClosed.isOpen_compl.mem_nhds fun hp => hK p hp
      ⟨e1.trans (by nlinarith [hsf.1]), e2.trans (by nlinarith [hsf.1])⟩) fun y hy =>
        hG.eq_self 1 y hy
  choose T' hiso hfig' using fun i =>
    (T₃ i).toSurface.exists_isomorphic_of_horizontalMotion hG hKU
  have hboxev : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
      ∀ᶠ y in 𝓝 (affineBox c₃ (s * (1 - sf)) x), G 1 y = y := fun x hx => by
    obtain ⟨⟨a1, a2, -⟩, b1, b2, -⟩ := hx
    simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at a1 a2 b1 b2
    have hp := mul_pos hs hm0
    refine hGev _ ?_ ?_ <;>
      simp only [affineBox, hc₃, add_sub_cancel_left, abs_le] <;> constructor <;> nlinarith
  have hpic' : IsCubePicture (affineBox c₃ (s * (1 - sf))) (fun i => (E i).figure) T' := by
    have h₀ := hpic.of_figure (W := openSquareOpens) ((hG.contMDiff_apply 1).mdifferentiable
      (by simp)) (hG.injective 1) (subset_univ _) (hpic.cube.comp_space (hG.contMDiff_apply 1)
        (hG.injective 1).injOn (fun y _ => hG.det3_pos 1 y) fun y hy => by
          obtain ⟨x, hx, rfl⟩ := hy
          rw [(hboxev x hx).self_of_nhds]
          exact ⟨(hpic.cube.2.2.2 x hx).1, (hpic.cube.2.2.2 x hx).2.1⟩)
      (T' := T') fun i => by rw [SurfaceFigure.inside_univ, hfig' i]
    exact h₀.congr_of_eventuallyEq hpic.cube
      (fun x hx => hpic.cube.contMDiff.continuous.continuousAt.eventually (hboxev x hx))
      (fun i z hz => (E i).mem_Icc_of_mem_figure.1 z hz)
      fun i w hw q => openCube_subset_Icc ((E i).range_subset_openCube_of_mem_figure hw ⟨q, rfl⟩)
  refine ⟨T₃, T', hdef, fun i => (hiso i).isomorphic, hpic', fun i z hz => ?_, fun i w hw q => ?_⟩
  · have hmem₃ := fun z => h.mem_mapSpace_cubeMap_iff isCompact_Icc (wideMiddle_subset hδ) hgs
      hgfix i z
    rw [← hfig₃ i] at hmem₃
    have hfixed : ∀ d ∈ (E i).figure.1, |(affineBox c s (g d.1)).2 - t| ≤ e →
        ∀ᶠ y in 𝓝 (affineBox c s (g d.1)), G 1 y = y := fun d hd hde => by
      obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, -⟩ := (hm i).1 d hd
      obtain ⟨b1, b2⟩ := hband _ hde
      simp only [affineBox] at b1 b2
      obtain ⟨e1, e2⟩ := affineBox_mainSqueeze_fst (c := c) hs.le hδ (by linarith) hsf' hζ'
        (x := d.1) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        ⟨by nlinarith, by nlinarith⟩
      exact hGev _ e1 e2
    rw [hfig' i]
    constructor
    · rintro ⟨z₁, hz₁, rfl⟩
      rw [hG.snd_eq] at hz
      rcases (hmem₃ z₁).1 hz₁ with ⟨h1, h2⟩ | ⟨d, hd, hdo, rfl⟩
      · exact Or.inl ⟨z₁, h1, h2, rfl⟩
      · have hev := hfixed d hd hz
        refine Or.inr ⟨d, hd, hdo, ?_⟩
        simp only [spaceMapDeriv_of_eventually_eq_id hev, hev.self_of_nhds]
    · rintro (⟨z₀, h1, h2, rfl⟩ | ⟨d, hd, hdo, rfl⟩)
      · exact ⟨z₀, (hmem₃ z₀).2 (Or.inl ⟨h1, h2⟩), rfl⟩
      · have hev := hfixed d hd hz
        refine ⟨_, (hmem₃ _).2 (Or.inr ⟨d, hd, hdo, rfl⟩), ?_⟩
        simp only [spaceMapDeriv_of_eventually_eq_id hev, hev.self_of_nhds]
  · have hw' := hw.1
    rw [hfig' i] at hw'
    obtain ⟨w₁, hw₁, rfl⟩ := hw'
    show (G 1 (w₁.1 q)).2 ∉ Ioo l u
    rw [hG.snd_eq]
    rcases h.cases_of_mem_mapSpace_cubeMap (wideMiddle_subset hδ) hgfix i (hfig₃ i ▸ hw₁) with
      h' | ⟨c', hc'⟩
    · exact hfree i w₁ h' q
    · have hq := openCube_subset_Icc ((E i).plaque_mem_openCube c' q q.2)
      refine absurd ⟨_, hq, ?_⟩ (disjoint_left.1 hw.2 ⟨q, rfl⟩)
      show affineBox c₃ (s * (1 - sf)) ((E i).plaque c' q) = G 1 (w₁.1 q)
      rw [hc']
      beta_reduce
      rw [show affineBox c s (g ((E i).plaque c' q)) =
        affineBox c₃ (s * (1 - sf)) ((E i).plaque c' q) by
          rw [hg, mainSqueeze_one_eq hδ hsf' hx₀ (hmid i c' q q.2), ← hβ₃]
          rfl, (hboxev _ hq).self_of_nhds]

/-- A point over the small square at the heights of the box is a point of the box. -/
theorem mem_affineBox_image {c : ℝ × ℝ} {w σ : ℝ} (hσ : 0 < σ) {y : (ℝ × ℝ) × ℝ}
    (h1 : |y.1.1 - c.1| ≤ σ) (h2 : |y.1.2 - c.2| ≤ σ / 2)
    (h3 : y.2 ∈ Icc (w - σ / 2) (w + σ / 2)) : y ∈ affineBox (c, w) σ '' Icc 0 1 := by
  rw [abs_le] at h1 h2
  refine ⟨((y.1.1 - c.1) / (2 * σ) + 1 / 2, (y.1.2 - c.2) / σ + 1 / 2, (y.2 - w) / σ + 1 / 2),
    ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  iterate 6
    simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one, ← le_sub_iff_add_le,
      ← sub_le_iff_le_add, div_le_iff₀ hσ, le_div_iff₀ hσ,
      div_le_iff₀ (mul_pos two_pos hσ), le_div_iff₀ (mul_pos two_pos hσ)]
    linarith [h3.1, h3.2]
  simp only [affineBox, add_sub_cancel_right]
  refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp only <;> field_simp <;> ring

/-- A squeezed point over the middle square at the heights of the box lies in the box. -/
theorem affineBox_mainSqueeze_mem (hs : 0 < s) {δ sf ζ w : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hsf : sf ∈ Ico (0 : ℝ) 1) (hζ : ζ ∈ Icc δ (1 - δ)) {x : ℝ × ℝ × ℝ}
    (h1 : x.1 ∈ Icc δ (1 - δ)) (h2 : x.2.1 ∈ Icc δ (1 - δ))
    (hm : (affineBox c s (mainSqueeze δ (1 / 2, 1 / 2, ζ) sf 1 x)).2 ∈
      Ioo (c.2 + s * (δ - 1 / 2)) (c.2 + s * (1 / 2 - δ)))
    (hw : (affineBox c s (mainSqueeze δ (1 / 2, 1 / 2, ζ) sf 1 x)).2 ∈
      Icc (w - s * (1 - sf) / 2) (w + s * (1 - sf) / 2)) :
    affineBox c s (mainSqueeze δ (1 / 2, 1 / 2, ζ) sf 1 x) ∈
      affineBox (c.1, w) (s * (1 - sf)) '' Icc 0 1 := by
  obtain ⟨b1, b2⟩ := hm
  simp only [affineBox] at b1 b2
  obtain ⟨e1, e2⟩ := affineBox_mainSqueeze_fst (c := c) hs.le hδ hδ2 hsf hζ h1 h2
    ⟨by nlinarith, by nlinarith⟩
  exact mem_affineBox_image (mul_pos hs (sub_pos.2 hsf.2)) e1 e2 hw

variable {T₃ : Fin n → Diagram A B}
  {T' : Fin n → SurfaceDiagram openSquareOpens A.toSurface B.toSurface} {E : Fin n → Diagram X Y}
  {w₀ σ η : ℝ}

/-- **Cutting out the small box.** Diagrams pictured in a small box, with no coupon outside it
near its heights, that consist there outside the box of vertical ribbons over `Q`, and near its
bottom and its top of vertical ribbons over `A'` and `B'`, are composites of fixed morphisms with
the slabs of vertical ribbons and of the shrunk parts. -/
theorem IsCubePicture.exists_stackHom_of_small_box (k : Type w) [CommRing k]
    (hpic : IsCubePicture (affineBox (c.1, w₀) σ) (fun i => (E i).figure) T')
    (hiso : ∀ i, (T₃ i).toSurface.Isomorphic (T' i)) (i₀ : Fin n) (hσ : 0 < σ) (hη : 0 < η)
    (hI : Icc (w₀ - σ / 2 - η) (w₀ + σ / 2 + η) ⊆ Ioo 0 1)
    (hpl : ∀ i c', ∀ q ∈ unitSquare, η < σ * ((E i).plaque c' q).2.2 ∧
      η < σ * (1 - ((E i).plaque c' q).2.2))
    (hfree : ∀ i, ∀ v ∈ ((T' i).figure.outside (affineBox (c.1, w₀) σ '' Icc 0 1)).2, ∀ q,
      (v.1 q).2 ∉ Icc (w₀ - σ / 2 - η) (w₀ + σ / 2 + η))
    {Q A' B' : Boundary C}
    (hcut : ∀ (top : Bool) i z, |z.1.2 - (w₀ + σ * (level top - 1 / 2))| ≤ η →
      (z ∈ (T' i).figure.1 ↔ z ∈ ((if top then B' else A').toSurface.segments (Icc 0 1)).1))
    (hsplit : ∀ i, ∀ z ∈ (T' i).figure.1, z.1.2 ∈ Icc (w₀ - σ / 2) (w₀ + σ / 2) →
      z ∈ (Q.toSurface.segments (Icc 0 1)).1 ∨ z.1 ∈ affineBox (c.1, w₀) σ '' Icc 0 1)
    (hQ : ∀ i, ∀ z ∈ (Q.toSurface.segments (Icc (w₀ - σ / 2) (w₀ + σ / 2))).1,
      z ∈ (T' i).figure.1) :
    ∃ (p : RibbonCat.Hom k A A') (q : RibbonCat.Hom k B' B) (S : Fin n → Diagram A' B'),
      (∀ i, (S i).figure = Q.cylinder ⊔ (E i).figure.map fun x =>
        (c.1.1 + 2 * σ * (x.1 - 1 / 2), c.1.2 + σ * (x.2.1 - 1 / 2), x.2.2)) ∧
      ∀ i, (T₃ i).toHom k =
        RibbonCat.stackHom k p (RibbonCat.stackHom k ((S i).toHom k) q) := by
  have hlev : ∀ top, (w₀ + σ * (level top - 1 / 2)) ∈ Icc (w₀ - σ / 2) (w₀ + σ / 2) := fun top => by
    cases top <;> simp only [level, Bool.false_eq_true, if_false, if_true] <;>
      constructor <;> linarith
  have hcuts : ∀ (top : Bool) i, (T' i).IsCut (w₀ + σ * (level top - 1 / 2)) := fun top i => by
    refine ⟨(if top then B' else A').toSurface, η, hη, hcut top i, fun v hv q => ?_⟩
    obtain ⟨hl1, hl2⟩ := hlev top
    by_cases hmeet : (range v.1 ∩ affineBox (c.1, w₀) σ '' Icc 0 1).Nonempty
    · have hv' : v ∈ ((T' i).figure.inside (affineBox (c.1, w₀) σ '' Icc 0 1)).2 := ⟨hv, hmeet⟩
      rw [hpic.inside_eq i] at hv'
      obtain ⟨_, ⟨c', rfl⟩, rfl⟩ := hv'
      obtain ⟨e3, e4⟩ := hpl i c' q q.2
      simp only [Function.comp_apply, Set.domRestrict_apply, affineBox, lt_abs]
      cases top <;> simp only [level, Bool.false_eq_true, if_false, if_true]
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · by_contra hn
      rw [not_lt, abs_le] at hn
      exact hfree i v ⟨hv, disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hmeet)⟩ q
        ⟨by linarith, by linarith⟩
  have hsec : ∀ (top : Bool) i, (if top then B' else A').toSurface.IsSection (T' i).figure
      (w₀ + σ * (level top - 1 / 2)) := fun top i => by
    obtain ⟨hl1, hl2⟩ := hlev top
    refine Set.ext fun z => ?_
    rw [SurfaceBoundary.mem_segments_iff _ (J := Icc 0 1) (singleton_subset_iff.2
      (Ioo_subset_Icc_self (hI ⟨by linarith, by linarith⟩)))]
    exact and_congr_left fun hz => hcut top i z (by
      rw [hz, sub_self, abs_zero]
      exact hη.le)
  have ha : w₀ - σ / 2 = w₀ + σ * (level false - 1 / 2) := by simp [level]; ring
  have hb : w₀ + σ / 2 = w₀ + σ * (level true - 1 / 2) := by simp [level]; ring
  obtain ⟨p, q, S, hS, hTS⟩ := Diagram.exists_stackHom_of_slab k T₃ T' hiso i₀
    (hI ⟨by linarith, by linarith⟩ : w₀ - σ / 2 ∈ Ioo (0 : ℝ) 1).1
    (by linarith : w₀ - σ / 2 < w₀ + σ / 2)
    (hI ⟨by linarith, by linarith⟩ : w₀ + σ / 2 ∈ Ioo (0 : ℝ) 1).2 (X' := A') (Y' := B')
    (fun i => ha ▸ hcuts false i) (fun i => hb ▸ hcuts true i) (fun i => ha ▸ hsec false i)
    (fun i => hb ▸ hsec true i)
    (fun i j => congrArg (SurfaceFigure.mapSpace _) (hpic.inside_eq_below hσ i j))
    (fun i j => congrArg (SurfaceFigure.mapSpace _) (hpic.inside_eq_above hσ i j))
  refine ⟨p, q, S, fun i => Figure.toSurface_injective ((hS i).trans ?_), hTS⟩
  exact hpic.slabPart_affineBox hσ Q i
    (fun y hy => Ioo_subset_Icc_self (hI ⟨by linarith [hy.1], by linarith [hy.2]⟩))
    (hsplit i) (hQ i) fun v hv q hq => hfree i v hv q ⟨by linarith [hq.1], by linarith [hq.2]⟩

/-- **Slabs of vertical ribbons and a small box.** Diagrams pictured in an affine box with a band
of heights free of outside coupons deform to composites of fixed morphisms with slabs that
consist of fixed vertical ribbons and of small copies of the parts over the centre of the box. -/
theorem IsCubePicture.exists_slab (k : Type w) [CommRing k] {l u : ℝ} (T : Fin n → Diagram A B)
    (E : Fin n → Diagram X Y)
    (h : IsCubePicture (affineBox c s) (fun i => (E i).figure) fun i => (T i).toSurface)
    (i₀ : Fin n) (hs : 0 < s) (hl : c.2 ≤ l) (hlu : l < u) (hu : u ≤ c.2 + s / 4)
    (hfree : ∀ i, ∀ w ∈ ((T i).toSurface.figure.outside (affineBox c s '' Icc 0 1)).2, ∀ q,
      (w.1 q).2 ∉ Ioo l u) :
    ∃ (Q : Boundary C), c.1 ∈ openSquare ∧ (∀ a ∈ Q.pts, a.1 ≠ c.1) ∧ ∀ s₀ > (0 : ℝ),
      ∃ σ ∈ Ioc (0 : ℝ) s₀, ∃ (A' B' : Boundary C) (p : RibbonCat.Hom k A A')
        (q : RibbonCat.Hom k B' B) (S : Fin n → Diagram A' B'),
        A'.pts = Q.pts ∪ (fun a => ((c.1.1 + 2 * σ * (a.1.1 - 1 / 2),
            c.1.2 + σ * (a.1.2 - 1 / 2)), (2 * σ * a.2.1.1, σ * a.2.1.2), a.2.2)) '' X.pts ∧
        B'.pts = Q.pts ∪ (fun a => ((c.1.1 + 2 * σ * (a.1.1 - 1 / 2),
            c.1.2 + σ * (a.1.2 - 1 / 2)), (2 * σ * a.2.1.1, σ * a.2.1.2), a.2.2)) '' Y.pts ∧
        (∀ i, (S i).figure = Q.cylinder ⊔ (E i).figure.map fun x =>
          (c.1.1 + 2 * σ * (x.1 - 1 / 2), c.1.2 + σ * (x.2.1 - 1 / 2), x.2.2)) ∧
        ∃ T' : Fin n → Diagram A B, (∀ i, (T i).IsDeformableTo (T' i)) ∧ ∀ i, (T' i).toHom k =
          RibbonCat.stackHom k p (RibbonCat.stackHom k ((S i).toHom k) q) := by
  classical
  obtain ⟨t, e, Q, G, K, he, hte, hte', hG, hKU, hKO, hQc, hseg⟩ :=
    h.exists_band_motion T E i₀ hs hl hlu hu hfree
  -- the box in the thickened square
  have hb0 := h.cube.2.2.2 ((0, 0, 0) : ℝ × ℝ × ℝ) ⟨le_rfl, zero_le_one⟩
  have hb1 := h.cube.2.2.2 ((1, 1, 1) : ℝ × ℝ × ℝ) ⟨zero_le_one, le_rfl⟩
  obtain ⟨⟨⟨p1, -⟩, p2, -⟩, ⟨p3, -⟩, -⟩ := hb0
  obtain ⟨⟨⟨-, r1⟩, -, r2⟩, ⟨-, r3⟩, -⟩ := hb1
  simp only [affineBox] at p1 p2 p3 r1 r2 r3
  obtain ⟨δ, hδ, hδ8, hm⟩ := Diagram.exists_common_margin E
  set ζ : ℝ := 1 / 2 + (t - c.2) / s with hζ
  have hζe : s * (ζ - 1 / 2) = t - c.2 := by rw [hζ, add_sub_cancel_left]; field_simp
  have hζ1 : 0 < ζ - 1 / 2 := (mul_pos_iff_of_pos_left hs).1 (by linarith)
  have hζ2 : ζ - 1 / 2 < 1 / 4 := lt_of_mul_lt_mul_left (by linarith) hs.le
  have hζm : ζ ∈ Ioo (1 / 2 : ℝ) (3 / 4) := ⟨by linarith, by linarith⟩
  have hsδ : s * δ ≤ s * (1 / 8) := mul_le_mul_of_nonneg_left hδ8 hs.le
  refine ⟨Q, ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, hQc, fun s₀ hs₀ => ?_⟩
  -- the ratio of the squeeze
  obtain ⟨m, ⟨⟨⟨hm0s, hme⟩, hm32⟩, hmQ⟩, hm0 : 0 < m⟩ : ∃ m : ℝ, (((s * m ≤ s₀ ∧ 4 * (s * m) ≤ e)
      ∧ m ≤ 1 / 32) ∧ ∀ a ∈ Q.pts, ¬(|a.1.1 - c.1.1| < s * m ∧ |a.1.2 - c.1.2| < s * m / 2)) ∧
      0 < m := by
    have hlim : Tendsto (fun m : ℝ => s * m) (𝓝[>] 0) (𝓝 0) := by
      simpa using (Continuous.tendsto (f := fun m : ℝ => s * m) (by fun_prop) 0).mono_left
        nhdsWithin_le_nhds
    refine (((((hlim.eventually_le_const hs₀).and ((hlim.eventually_le_const
      (show (0 : ℝ) < e / 4 by linarith)).mono fun m hm => by linarith)).and ((eventually_le_nhds
      (show (0 : ℝ) < 1 / 32 by norm_num)).filter_mono nhdsWithin_le_nhds)).and
      ((Q.finite.eventually_all).2 fun a ha => ?_)).and self_mem_nhdsWithin).exists
    rcases not_and_or.1 (fun hh : a.1.1 = c.1.1 ∧ a.1.2 = c.1.2 => hQc a ha (Prod.ext hh.1 hh.2))
      with hne | hne
    · exact (hlim.eventually_le_const (abs_pos.2 (sub_ne_zero.2 hne))).mono fun m hm h' =>
        absurd h'.1 (not_lt.2 hm)
    · exact (hlim.eventually_le_const (abs_pos.2 (sub_ne_zero.2 hne))).mono fun m hm h' => by
        linarith [h'.2, abs_nonneg (a.1.2 - c.1.2)]
  have hband : ∀ y, |y - t| ≤ e → y ∈ Ioo (c.2 + s * (δ - 1 / 2)) (c.2 + s * (1 / 2 - δ)) :=
    fun y hy => by
      rw [abs_le] at hy
      exact ⟨by linarith, by linarith⟩
  obtain ⟨T₃, T', hdef, hiso, hpic, hpts, hfree'⟩ := h.exists_squeezed_band hs hδ hδ8 hm
    (sf := 1 - m) ⟨by linarith, by linarith⟩ (ζ := ζ) ⟨by linarith [hζm.1], hζm.2.le⟩ hG hKU
    (fun p hp => (hKO p hp).1) hband hfree
  rw [sub_sub_cancel] at hpic hfree'
  set σ : ℝ := s * m with hσdef
  have hσ : 0 < σ := mul_pos hs hm0
  set w₃ : ℝ := c.2 + s * ((1 - m) * (ζ - 1 / 2)) with hw₃
  have hw₃' : |w₃ - t| ≤ σ / 4 := by
    rw [hw₃, show c.2 + s * ((1 - m) * (ζ - 1 / 2)) - t =
      -(s * m * (ζ - 1 / 2)) by linear_combination hζe, abs_neg, abs_mul, abs_of_pos hσ,
      abs_of_pos hζ1]
    linarith [mul_le_mul_of_nonneg_left hζ2.le hσ.le]
  rw [abs_le] at hw₃'
  have hσδ : σ * δ ≤ σ * (1 / 8) := mul_le_mul_of_nonneg_left hδ8 hσ.le
  have hσδ0 : 0 < σ * δ := mul_pos hσ hδ
  have hσs : σ ≤ s * (1 / 32) := mul_le_mul_of_nonneg_left hm32 hs.le
  have hin : ∀ y ∈ Icc (w₃ - σ / 2 - σ * δ) (w₃ + σ / 2 + σ * δ),
      |y - t| ≤ e ∧ y ∈ Ioo l u ∧ y ∈ Ioo (0 : ℝ) 1 := fun y hy =>
    ⟨abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩,
      ⟨by linarith [hy.1], by linarith [hy.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
  -- the cuts
  have hbox1 : c.1.1 ∈ Icc σ (1 - σ) := ⟨by linarith, by linarith⟩
  have hbox2 : c.1.2 ∈ Icc (σ / 2) (1 - σ / 2) := ⟨by linarith, by linarith⟩
  obtain ⟨A', hA', hA's⟩ := Q.exists_union_smallCopy X hσ hbox1 hbox2 hmQ
  obtain ⟨B', hB', hB's⟩ := Q.exists_union_smallCopy Y hσ hbox1 hbox2 hmQ
  have hlev : ∀ top, (w₃ + σ * (level top - 1 / 2)) ∈ Icc (w₃ - σ / 2) (w₃ + σ / 2) := fun top => by
    cases top <;> simp only [level, Bool.false_eq_true, if_false, if_true] <;>
      constructor <;> linarith
  have hcut : ∀ (top : Bool) i z, |z.1.2 - (w₃ + σ * (level top - 1 / 2))| ≤ σ * δ →
      (z ∈ (T' i).figure.1 ↔
        z ∈ ((if top then B' else A').toSurface.segments (Icc 0 1)).1) := by
    intro top i z hz
    obtain ⟨hl1, hl2⟩ := hlev top
    have hz' := abs_le.1 hz
    obtain ⟨hze, -, hz01⟩ := hin z.1.2 ⟨by linarith, by linarith⟩
    have hcol := mem_squeezed_column_iff (c := c) (E i) hs hδ hδ8 (sf := 1 - m)
      ⟨by linarith, by linarith⟩ (ζ := ζ) ⟨by linarith [hζm.1], by linarith [hζm.2]⟩ (hm i).1
      (hm i).2.1 (hm i).2.2.1 top z (by rwa [sub_sub_cancel]) (hband _ hze)
    rw [sub_sub_cancel] at hcol
    rw [hpts i z hze, ← hseg i z hze, hcol]
    cases top
    · exact (or_congr Iff.rfl ⟨fun hd => ⟨Ioo_subset_Icc_self hz01, hd⟩, And.right⟩).trans
        (hA's z).symm
    · exact (or_congr Iff.rfl ⟨fun hd => ⟨Ioo_subset_Icc_self hz01, hd⟩, And.right⟩).trans
        (hB's z).symm
  have hsplit : ∀ i, ∀ z ∈ (T' i).figure.1, z.1.2 ∈ Icc (w₃ - σ / 2) (w₃ + σ / 2) →
      z ∈ (Q.toSurface.segments (Icc 0 1)).1 ∨
        z.1 ∈ affineBox (c.1, w₃) σ '' Icc 0 1 := fun i z hz hzI => by
    have hze := (hin z.1.2 ⟨by linarith [hzI.1], by linarith [hzI.2]⟩).1
    rcases (hpts i z hze).1 hz with h' | ⟨d, hd, -, rfl⟩
    · exact Or.inl ((hseg i z hze).2 h')
    · refine Or.inr ?_
      obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, -⟩ := (hm i).1 d hd
      have := affineBox_mainSqueeze_mem (c := c) (w := w₃) hs hδ (by linarith) (sf := 1 - m)
        ⟨by linarith, by linarith⟩ (ζ := ζ) ⟨by linarith [hζm.1], by linarith [hζm.2]⟩ (x := d.1)
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (hband _ hze)
        (by rw [sub_sub_cancel]; exact hzI)
      rwa [sub_sub_cancel] at this
  have hQT : ∀ i, ∀ z ∈ (Q.toSurface.segments (Icc (w₃ - σ / 2) (w₃ + σ / 2))).1,
      z ∈ (T' i).figure.1 := fun i z hz => by
    have hzI := (SurfaceBoundary.mem_segments_iff _ (fun y hy => Ioo_subset_Icc_self
      (hin y ⟨by linarith [hy.1], by linarith [hy.2]⟩).2.2)).1 hz
    have hze := (hin z.1.2 ⟨by linarith [hzI.2.1], by linarith [hzI.2.2]⟩).1
    exact (hpts i z hze).2 (Or.inl ((hseg i z hze).1 hzI.1))
  obtain ⟨p, q, S, hS, hTS⟩ := hpic.exists_stackHom_of_small_box k hiso i₀ hσ
    (mul_pos hσ hδ) (fun y hy => (hin y hy).2.2) (fun i c' q hq => by
      obtain ⟨-, -, e3, e4⟩ := (hm i).2.2.2 c' q hq
      exact ⟨mul_lt_mul_of_pos_left (by linarith) hσ, mul_lt_mul_of_pos_left (by linarith) hσ⟩)
    (fun i v hv q hq => hfree' i v hv q (hin _ hq).2.1) (Q := Q) hcut hsplit hQT
  exact ⟨σ, ⟨hσ, hm0s⟩, A', B', p, q, S, hA', hB', hS, T₃, hdef, hTS⟩

end RibbonGraphB.SurfaceDiagram

end
