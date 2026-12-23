/-
Slabs at a level that diagrams meet only inside a box.
-/
import Canon.Lemmas.RibbonGraph.BraidPaths
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.SlabBand
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.SlabTensor

/-!
# Diagrams that meet a level only inside a box

Diagrams over the square are pictured in an affine box.  If they meet the level of the centre of the
box only inside it, then they deform to composites of fixed morphisms with small copies of their
parts in the box, and these are conjugate to the parts themselves.

## Main results

* `RibbonGraphB.exists_conj_of_isRect`: small copies are conjugate to the parts.
* `RibbonGraphB.SurfaceDiagram.IsCubePicture.exists_slab_of_level`: the composites.
-/

open CategoryTheory MonoidalCategory Set Filter TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

/-- The map of the plane of a block has the linear part of the block as derivative. -/
private theorem Block.hasFDerivAt_app (m : Block) (p : ℝ × ℝ) : HasFDerivAt m.app
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight m.2.1 +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight m.2.2) p :=
  ((hasFDerivAt_fst.smul_const _).const_add _).add (hasFDerivAt_snd.smul_const _)

/-- A rectangle is enlarged to the whole square by an isotopy of embeddings of the square. -/
theorem Block.IsRect.isEmbeddingIsotopy {m : Block} (hm : m.IsRect) :
    IsEmbeddingIsotopy
      (fun t => (Block.slide m Block.one t).app) openSquareOpens openSquareOpens := by
  have hr := Block.isRect_slide hm Block.isRect_one
  have hdet : ∀ t, 0 < (Block.slide m Block.one t).det := fun t => by
    obtain ⟨h1, h2, h3, h4, -⟩ := hr t
    rw [Block.det, h1, zero_mul, sub_zero]
    exact mul_pos h3 h4
  refine ⟨(contMDiff_plane_family_iff (σ := fun t => (Block.slide m Block.one t).app)).2
    (Block.contDiff_app ((Block.contDiff_slide m Block.one).comp contDiff_fst) contDiff_snd),
      fun t _ p hp => (hr t).app_mem hp,
      fun t _ => (Block.app_injective (hdet t).ne').injOn, fun t _ p _ => ?_⟩
  rw [mfderiv_eq_fderiv]
  show 0 < (fderiv ℝ (Block.slide m Block.one t).app p).det
  rw [det_plane, (Block.hasFDerivAt_app _ p).fderiv]
  simpa [Block.det, mul_comm] using hdet t

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Diagrams shrunk into a rectangle are conjugate to the diagrams by one pair of morphisms. -/
theorem exists_conj_of_isRect (k : Type w) [CommRing k] {m : Block} (hm : m.IsRect)
    {A B X Y : Boundary C}
    (hA : A.pts = Boundary.movePt m '' X.pts) (hB : B.pts = Boundary.movePt m '' Y.pts) {n : ℕ}
    (E : Fin n → Diagram X Y) (S : Fin n → Diagram A B)
    (hS : ∀ i, (S i).figure = (E i).figure.map (Block.tube fun _ => m)) :
    ∃ (a : RibbonCat.Hom k A X) (b : RibbonCat.Hom k Y B), ∀ i, (S i).toHom k =
      RibbonCat.stackHom k a (RibbonCat.stackHom k ((E i).toHom k) b) := by
  have h0 : Block.slide m Block.one 0 = m := Block.slide_of_le (by norm_num)
  have h1 : Block.slide m Block.one 1 = Block.one := Block.slide_of_ge (by norm_num)
  have hf := hm.isEmbeddingIsotopy
  have himage : ∀ {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (Z D : Boundary C),
      D.pts = Boundary.movePt (Block.slide m Block.one t) '' Z.pts → hf.image ht Z.toSurface =
        D.toSurface := by
    intro t ht Z D hD
    refine SurfaceBoundary.ext_pts ?_
    show _ '' (_ '' Z.pts) = _ '' D.pts
    rw [hD, image_image, image_image]
    refine image_congr fun z hz => Prod.ext (Bundle.TotalSpace.ext rfl (heq_of_eq ?_)) rfl
    show mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) _ z.1 z.2.1 = _
    rw [mfderiv_eq_fderiv, (Block.hasFDerivAt_app _ z.1).fderiv]
    rfl
  have hone : Boundary.movePt (C := C) Block.one = id := funext fun z => by
    simp [Boundary.movePt]
  refine SurfaceRibbonCat.exists_conj_of_isEmbeddingIsotopy k hf (himage _ X A (by rw [h0, hA]))
    (himage _ Y B (by rw [h0, hB])) (himage _ X X (by rw [h1, hone, image_id]))
    (himage _ Y Y (by rw [h1, hone, image_id]))
    (fun i => (E i).toSurface) S E (fun i => ?_) fun i => ?_
  · rw [hS, h0, Figure.toSurface_map_tube_const, Diagram.figure_toSurface]
  · rw [h1, Diagram.figure_toSurface, ← Figure.toSurface_map_tube_const, Block.tube_one,
    Figure.map_id]

end RibbonGraphB

namespace RibbonGraphB.SurfaceDiagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B X Y : Boundary C} {n : ℕ} {c : (ℝ × ℝ) × ℝ} {s : ℝ}

/-- **A box at a level that the rest avoids.** Diagrams pictured in an affine box, which at the
heights near the centre of the box lie inside it, deform to composites of fixed morphisms with small
copies of the parts. -/
theorem IsCubePicture.exists_slab_of_level (k : Type w) [CommRing k] (T : Fin n → Diagram A B)
    (E : Fin n → Diagram X Y)
    (h : IsCubePicture (affineBox c s) (fun i => (E i).figure) fun i => (T i).toSurface)
    (i₀ : Fin n) (hs : 0 < s) {e : ℝ} (he : 0 < e) (hes : e ≤ s / 4)
    (hpts : ∀ i, ∀ z ∈ (T i).toSurface.figure.1, |z.1.2 - c.2| ≤ e → z.1 ∈
      affineBox c s '' openCube)
    (hfree : ∀ i, ∀ w ∈ ((T i).toSurface.figure.outside (affineBox c s '' Icc 0 1)).2, ∀ q,
      e < |(w.1 q).2 - c.2|) :
    ∃ σ ∈ Ioo (0 : ℝ) (1 / 2), ∃ (A' B' : Boundary C) (p : RibbonCat.Hom k A A')
        (q : RibbonCat.Hom k B' B) (S : Fin n → Diagram A' B'),
        A'.pts = (fun a => ((c.1.1 + 2 * σ * (a.1.1 - 1 / 2),
            c.1.2 + σ * (a.1.2 - 1 / 2)), (2 * σ * a.2.1.1, σ * a.2.1.2), a.2.2)) '' X.pts ∧
        B'.pts = (fun a => ((c.1.1 + 2 * σ * (a.1.1 - 1 / 2),
            c.1.2 + σ * (a.1.2 - 1 / 2)), (2 * σ * a.2.1.1, σ * a.2.1.2), a.2.2)) '' Y.pts ∧
        (∀ i, (S i).figure = (E i).figure.map fun x =>
          (c.1.1 + 2 * σ * (x.1 - 1 / 2), c.1.2 + σ * (x.2.1 - 1 / 2), x.2.2)) ∧
        ∃ T' : Fin n → Diagram A B, (∀ i, (T i).IsDeformableTo (T' i)) ∧ ∀ i, (T' i).toHom k =
          RibbonCat.stackHom k p (RibbonCat.stackHom k ((S i).toHom k) q) := by
  classical
  -- the box in the thickened square
  have hb0 := h.cube.2.2.2 ((0, 0, 0) : ℝ × ℝ × ℝ) ⟨le_rfl, zero_le_one⟩
  have hb1 := h.cube.2.2.2 ((1, 1, 1) : ℝ × ℝ × ℝ) ⟨zero_le_one, le_rfl⟩
  obtain ⟨⟨⟨p1, -⟩, p2, -⟩, ⟨p3, -⟩, -⟩ := hb0
  obtain ⟨⟨⟨-, r1⟩, -, r2⟩, ⟨-, r3⟩, -⟩ := hb1
  simp only [affineBox] at p1 p2 p3 r1 r2 r3
  obtain ⟨δ, hδ, hδ8, hm⟩ := Diagram.exists_common_margin E
  have hsδ : s * δ ≤ s * (1 / 8) := mul_le_mul_of_nonneg_left hδ8 hs.le
  -- the ratio of the squeeze
  set m : ℝ := e / (8 * s) with hmdef
  have hσm : s * m = e / 8 := by rw [hmdef]; field_simp
  have hm0 : 0 < m := by positivity
  have hm32 : m ≤ 1 / 32 := by
    rw [hmdef, div_le_iff₀ (by positivity)]
    linarith
  have hband : ∀ y, |y - c.2| ≤ e → y ∈ Ioo (c.2 + s * (δ - 1 / 2)) (c.2 + s * (1 / 2 - δ)) :=
    fun y hy => by
      rw [abs_le] at hy
      exact ⟨by linarith, by linarith⟩
  obtain ⟨T₃, T', hdef, hiso, hpic, hpts', hfree'⟩ := h.exists_squeezed_band hs hδ hδ8 hm
    (sf := 1 - m) ⟨by linarith, by linarith⟩ (ζ := 1 / 2) ⟨by norm_num, by norm_num⟩
    IsHorizontalMotion.refl (empty_subset _)
      (fun _ hp => hp.elim) hband (l := c.2 - e) (u := c.2 + e)
    fun i w hw q hq => by
      refine (hfree i w hw q).not_ge (abs_le.2 ⟨by linarith [hq.1], by linarith [hq.2]⟩)
  rw [sub_sub_cancel, sub_self, mul_zero, mul_zero, add_zero] at hpic hfree'
  set σ : ℝ := s * m with hσdef
  have hσ : 0 < σ := mul_pos hs hm0
  have hσδ : σ * δ ≤ σ * (1 / 8) := mul_le_mul_of_nonneg_left hδ8 hσ.le
  have hσδ0 : 0 < σ * δ := mul_pos hσ hδ
  have hin : ∀ y ∈ Icc (c.2 - σ / 2 - σ * δ) (c.2 + σ / 2 + σ * δ),
      |y - c.2| ≤ e ∧ y ∈ Ioo (c.2 - e) (c.2 + e) ∧ y ∈ Ioo (0 : ℝ) 1 := fun y hy =>
    ⟨abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩,
      ⟨by linarith [hy.1], by linarith [hy.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
  have hpt : ∀ i z, |z.1.2 - c.2| ≤ e →
    (z ∈ (T' i).figure.1 ↔ ∃ d ∈ (E i).figure.1, d.1 ∈ openCube ∧
      (affineBox c s (mainSqueeze δ (1 / 2, 1 / 2, 1 / 2) (1 - m) 1 d.1),
        spaceDeriv (affineBox c s) (mainSqueeze δ (1 / 2, 1 / 2, 1 / 2) (1 - m) 1 d.1)
          (fderiv ℝ (mainSqueeze δ (1 / 2, 1 / 2, 1 / 2) (1 - m) 1) d.1 d.2.1),
        spaceDeriv (affineBox c s) (mainSqueeze δ (1 / 2, 1 / 2, 1 / 2) (1 - m) 1 d.1)
          (fderiv ℝ (mainSqueeze δ (1 / 2, 1 / 2, 1 / 2) (1 - m) 1) d.1 d.2.2.1), d.2.2.2) = z) :=
    fun i z hz => by
      rw [hpts' i z hz]
      refine or_iff_right ?_
      rintro ⟨z₀, hz₀, hz₀', rfl⟩
      exact hz₀' (hpts i z₀ hz₀ hz)
  -- the cuts
  have hempty : ∀ J z, z ∉ ((Boundary.empty : Boundary C).toSurface.segments J).1 := by
    rintro J z ⟨_, ⟨a, ha, rfl⟩, -⟩
    exact ha
  have hbox1 : c.1.1 ∈ Icc σ (1 - σ) := ⟨by linarith, by linarith⟩
  have hbox2 : c.1.2 ∈ Icc (σ / 2) (1 - σ / 2) := ⟨by linarith, by linarith⟩
  have hcopy := fun X : Boundary C =>
    (Boundary.empty : Boundary C).exists_union_smallCopy X hσ hbox1 hbox2
    fun a ha => ha.elim
  obtain ⟨A', hA', hA's⟩ := hcopy X
  obtain ⟨B', hB', hB's⟩ := hcopy Y
  have hlev : ∀ top, (c.2 + σ * (level top - 1 / 2)) ∈ Icc (c.2 - σ / 2) (c.2 + σ / 2) :=
    fun top => by
    cases top <;> simp only [level, Bool.false_eq_true, if_false, if_true] <;>
      constructor <;> linarith
  have hcut : ∀ (top : Bool) i z, |z.1.2 - (c.2 + σ * (level top - 1 / 2))| ≤ σ * δ →
      (z ∈ (T' i).figure.1 ↔
        z ∈ ((if top then B' else A').toSurface.segments (Icc 0 1)).1) := by
    intro top i z hz
    obtain ⟨hl1, hl2⟩ := hlev top
    have hz' := abs_le.1 hz
    obtain ⟨hze, -, hz01⟩ := hin z.1.2 ⟨by linarith, by linarith⟩
    have hcol := mem_squeezed_column_iff (c := c) (E i) hs hδ hδ8 (sf := 1 - m)
      ⟨by linarith, by linarith⟩ (ζ := 1 / 2) ⟨by linarith, by linarith⟩ (hm i).1
      (hm i).2.1 (hm i).2.2.1 top z
        (by rwa [sub_sub_cancel, sub_self, mul_zero, mul_zero, add_zero])
      (hband _ hze)
    rw [sub_sub_cancel] at hcol
    rw [hpt i z hze, hcol]
    cases top
    · exact ((hA's z).trans
      ((or_iff_right (hempty _ z)).trans (and_iff_right (Ioo_subset_Icc_self hz01)))).symm
    · exact ((hB's z).trans
      ((or_iff_right (hempty _ z)).trans (and_iff_right (Ioo_subset_Icc_self hz01)))).symm
  have hsplit : ∀ i, ∀ z ∈ (T' i).figure.1, z.1.2 ∈ Icc (c.2 - σ / 2) (c.2 + σ / 2) →
      z ∈ ((Boundary.empty : Boundary C).toSurface.segments (Icc 0 1)).1 ∨
        z.1 ∈ affineBox (c.1, c.2) σ '' Icc 0 1 := fun i z hz hzI => by
    have hze := (hin z.1.2 ⟨by linarith [hzI.1], by linarith [hzI.2]⟩).1
    obtain ⟨d, hd, -, rfl⟩ := (hpt i z hze).1 hz
    refine Or.inr ?_
    obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, -⟩ := (hm i).1 d hd
    have := affineBox_mainSqueeze_mem (c := c) (w := c.2) hs hδ (by linarith) (sf := 1 - m)
      ⟨by linarith, by linarith⟩ (ζ := 1 / 2) ⟨by linarith, by linarith⟩ (x := d.1)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (hband _ hze)
      (by rw [sub_sub_cancel]; exact hzI)
    rwa [sub_sub_cancel] at this
  obtain ⟨p, q, S, hS, hTS⟩ := hpic.exists_stackHom_of_small_box k hiso i₀ hσ
    (mul_pos hσ hδ) (fun y hy => (hin y hy).2.2) (fun i c' q hq => by
      obtain ⟨-, -, e3, e4⟩ := (hm i).2.2.2 c' q hq
      exact ⟨mul_lt_mul_of_pos_left (by linarith) hσ, mul_lt_mul_of_pos_left (by linarith) hσ⟩)
    (fun i v hv q hq => hfree' i v hv q (hin _ hq).2.1) (Q := Boundary.empty) hcut hsplit
    (fun i z hz => (hempty _ z hz).elim)
  refine ⟨σ, ⟨hσ, by linarith⟩, A', B', p, q, S, ?_, ?_, fun i => (hS i).trans ?_, T₃, hdef, hTS⟩
  · rw [hA']
    exact empty_union _
  · rw [hB']
    exact empty_union _
  · have h0 : (Boundary.empty : Boundary C).cylinder = ⊥ := by
      refine Prod.ext (Set.eq_empty_of_forall_notMem fun z hz => ?_) rfl
      obtain ⟨-, a, ha, -⟩ := (Boundary.mem_cylinder_iff _ z).1 hz
      exact ha
    rw [h0, bot_sup_eq]

end RibbonGraphB.SurfaceDiagram

end
