/-
The slab of a small axis parallel box among vertical ribbons, for the value of skein relations
over the square.
-/
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.AffineBox
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.BandFigure
import Canon.Lemmas.RibbonGraph.Surface.Locality.Section

/-!
# The slab of a box

For a picture in an affine box the parts of the diagrams below and above the box are the same.
If besides the box there are only vertical ribbons between its bottom and its top, the slab
between these consists of the vertical ribbons and of copies of the parts shrunk in the plane.

## Main statements

* `RibbonGraphB.SurfaceDiagram.IsCubePicture.inside_eq_below`
* `RibbonGraphB.SurfaceDiagram.IsCubePicture.inside_eq_above`
* `RibbonGraphB.SurfaceDiagram.IsCubePicture.slabPart_affineBox`
-/

open CategoryTheory MonoidalCategory Set Filter TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] {c : ℝ × ℝ} {σ : ℝ}

/-- Shrinking in the plane, read as a map of space, has the evident differential. -/
theorem fderiv_shrinkPlane (c : ℝ × ℝ) (σ : ℝ) (x v : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun x : ℝ × ℝ × ℝ => (c.1 + 2 * σ * (x.1 - 1 / 2), c.2 + σ * (x.2.1 - 1 / 2), x.2.2))
      x v = (2 * σ * v.1, σ * v.2.1, v.2.2) := by
  have hd : HasFDerivAt
      (fun x : ℝ × ℝ × ℝ => (c.1 + 2 * σ * (x.1 - 1 / 2), c.2 + σ * (x.2.1 - 1 / 2), x.2.2))
      (((2 * σ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        ((σ • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) x :=
    (((hasFDerivAt_fst.sub_const _).const_mul (2 * σ)).const_add _).prodMk
      (((((hasFDerivAt_fst (p := x.2)).comp x hasFDerivAt_snd).sub_const _).const_mul σ).const_add _
        |>.prodMk ((hasFDerivAt_snd (p := x.2)).comp x hasFDerivAt_snd))
  rw [hd.fderiv]
  rfl

variable [MonoidalCategory C] [RightRigidCategory C] {A B : Boundary C} {n : ℕ}
  {E : Fin n → Diagram A B} {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) openSquareOpens C}
  {T : Fin n → SurfaceDiagram openSquareOpens X Y} {z₀ : ℝ}

namespace SurfaceDiagram

/-- A point of the cube goes between the bottom and the top of its affine box. -/
theorem affineBox_snd_mem (hσ : 0 < σ) {x : ℝ × ℝ × ℝ} (hx : x ∈ Icc (0 : ℝ × ℝ × ℝ) 1) :
    (affineBox (c, z₀) σ x).2 ∈ Icc (z₀ - σ / 2) (z₀ + σ / 2) := by
  obtain ⟨⟨-, -, h1⟩, -, -, h2⟩ := hx
  simp only [Prod.snd_zero, Prod.snd_one] at h1 h2
  constructor <;> simp only [affineBox] <;> nlinarith

variable (h : IsCubePicture (affineBox (c, z₀) σ) (fun i => (E i).figure) T) (hσ : 0 < σ)
include h hσ

/-- The coupons of the parts lie strictly between the bottom and the top of the box. -/
theorem IsCubePicture.squares_cases (i : Fin n) {w : (unitSquare → (ℝ × ℝ) × ℝ) × Arrow C}
    (hw : w ∈ (T i).figure.2) :
    (∀ q, (w.1 q).2 ∈ Ioo (z₀ - σ / 2) (z₀ + σ / 2)) ∨
      w ∈ ((T i).figure.outside (affineBox (c, z₀) σ '' Icc 0 1)).2 := by
  by_cases hm : (range w.1 ∩ affineBox (c, z₀) σ '' Icc 0 1).Nonempty
  · have hw' : w ∈ ((T i).figure.inside (affineBox (c, z₀) σ '' Icc 0 1)).2 := ⟨hw, hm⟩
    rw [h.inside_eq i] at hw'
    obtain ⟨v, ⟨c', rfl⟩, rfl⟩ := hw'
    refine Or.inl fun q => ?_
    obtain ⟨-, h1, h2⟩ := (E i).plaque_mem_openCube c' q q.2
    constructor <;> simp only [Function.comp_apply, Set.domRestrict_apply, affineBox] <;> nlinarith
  · exact Or.inr ⟨hw, disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hm)⟩

/-- The diagrams have the same parts below the bottom and above the top of the box. -/
theorem IsCubePicture.inside_le_of_outside (i j : Fin n) {I : Set ℝ}
    (hI : Disjoint I (Ioo (z₀ - σ / 2) (z₀ + σ / 2))) :
    (T i).figure.inside (univ ×ˢ I) ≤ (T j).figure.inside (univ ×ˢ I) := by
  have hnot : ∀ x ∈ I, x ∉ Ioo (z₀ - σ / 2) (z₀ + σ / 2) := fun x hx => disjoint_left.1 hI hx
  refine ⟨fun z hz => ⟨h.mem_of_notMem_openCube i j hz.1 ?_, hz.2⟩, fun w hw => ⟨?_, hw.2⟩⟩
  · rintro ⟨x, ⟨-, h1, h2⟩, hx⟩
    exact hnot _ hz.2.2 (hx ▸ ⟨by simp only [affineBox]; nlinarith,
      by simp only [affineBox]; nlinarith⟩)
  · rcases h.squares_cases hσ i hw.1 with h' | h'
    · obtain ⟨_, ⟨q, rfl⟩, hq⟩ := hw.2
      exact absurd (h' q) (hnot _ hq.2)
    · rw [h.outside_eq i j] at h'
      exact h'.1

/-- The diagrams have the same part below the bottom of the box. -/
theorem IsCubePicture.inside_eq_below (i j : Fin n) :
    (T i).figure.inside (univ ×ˢ Icc 0 (z₀ - σ / 2)) =
      (T j).figure.inside (univ ×ˢ Icc 0 (z₀ - σ / 2)) := by
  have hd : Disjoint (Icc (0 : ℝ) (z₀ - σ / 2)) (Ioo (z₀ - σ / 2) (z₀ + σ / 2)) :=
    disjoint_left.2 fun x hx hx' => not_lt.2 hx.2 hx'.1
  exact le_antisymm (h.inside_le_of_outside hσ i j hd) (h.inside_le_of_outside hσ j i hd)

/-- The diagrams have the same part above the top of the box. -/
theorem IsCubePicture.inside_eq_above (i j : Fin n) :
    (T i).figure.inside (univ ×ˢ Icc (z₀ + σ / 2) 1) =
      (T j).figure.inside (univ ×ˢ Icc (z₀ + σ / 2) 1) := by
  have hd : Disjoint (Icc (z₀ + σ / 2) 1) (Ioo (z₀ - σ / 2) (z₀ + σ / 2)) :=
    disjoint_left.2 fun x hx hx' => not_lt.2 hx.1 hx'.2
  exact le_antisymm (h.inside_le_of_outside hσ i j hd) (h.inside_le_of_outside hσ j i hd)

/-- **The slab of a box among vertical ribbons.** If outside the box the diagram consists of
vertical ribbons over `Q` between the bottom and the top of the box, this slab consists of the
vertical ribbons and the shrunk part. -/
theorem IsCubePicture.slabPart_affineBox (Q : Boundary C) (i : Fin n)
    (hlev : Icc (z₀ - σ / 2) (z₀ + σ / 2) ⊆ Icc (0 : ℝ) 1)
    (hsplit : ∀ z ∈ (T i).figure.1, z.1.2 ∈ Icc (z₀ - σ / 2) (z₀ + σ / 2) →
      z ∈ (Q.toSurface.segments (Icc 0 1)).1 ∨ z.1 ∈ affineBox (c, z₀) σ '' Icc 0 1)
    (hQ : ∀ z ∈ (Q.toSurface.segments (Icc (z₀ - σ / 2) (z₀ + σ / 2))).1, z ∈ (T i).figure.1)
    (hsq : ∀ w ∈ ((T i).figure.outside (affineBox (c, z₀) σ '' Icc 0 1)).2, ∀ q,
      (w.1 q).2 ∉ Icc (z₀ - σ / 2) (z₀ + σ / 2)) :
    (T i).figure.slabPart (z₀ - σ / 2) (z₀ + σ / 2) = (Q.cylinder ⊔ (E i).figure.map fun x =>
      (c.1 + 2 * σ * (x.1 - 1 / 2), c.2 + σ * (x.2.1 - 1 / 2), x.2.2)).toSurface := by
  set a := z₀ - σ / 2 with ha
  set b := z₀ + σ / 2 with hb
  have hab : b - a = σ := by rw [ha, hb]; ring
  have hin : (T i).figure.inside (univ ×ˢ Icc a b) =
      Q.toSurface.segments (Icc a b) ⊔ (E i).figure.push (affineBox (c, z₀) σ) := by
    rw [← h.inside_eq i]
    refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun w => ⟨?_, ?_⟩)
    · rintro ⟨hz, -, hzI⟩
      exact (hsplit z hz hzI).imp
        (fun h' => (SurfaceBoundary.mem_segments_iff _ hlev).2 ⟨h', hzI⟩) fun h' => ⟨hz, h'⟩
    · rintro (hz | ⟨hz, x, hx, e⟩)
      · exact ⟨hQ z hz, trivial, ((SurfaceBoundary.mem_segments_iff _ hlev).1 hz).2⟩
      · exact ⟨hz, trivial, e ▸ affineBox_snd_mem hσ hx⟩
    · rintro ⟨hw, hwI⟩
      refine Or.inr ⟨hw, ?_⟩
      by_contra hm
      obtain ⟨_, ⟨q, rfl⟩, hq⟩ := hwI
      exact hsq w ⟨hw, disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hm)⟩ q hq.2
    · rintro (hw | ⟨hw, _, ⟨q, rfl⟩, x, hx, e⟩)
      · exact absurd hw (notMem_empty _)
      · exact ⟨hw, _, ⟨q, rfl⟩, trivial, e ▸ affineBox_snd_mem hσ hx⟩
  have hlt : a < b := by linarith
  have hseg : (Q.toSurface.segments (Icc a b)).mapSpace (slabMap a b) = Q.cylinder.toSurface := by
    refine Eq.trans (Q.toSurface.segments_across_height (φ := fun t => (t - a) / (b - a))
      (by fun_prop) fun t _ => by simp [div_eq_mul_inv, hab, hσ]) ?_
    rw [← Boundary.cylinder_toSurface, SurfaceBoundary.cylinder_eq_segments,
      ContinuousOn.image_Icc_of_monotoneOn hlt.le (by fun_prop)
        (fun u _ v _ huv => div_le_div_of_nonneg_right (by linarith) (sub_pos.2 hlt).le)]
    simp [(sub_pos.2 hlt).ne']
  have hcopy : ((E i).figure.push (affineBox (c, z₀) σ)).mapSpace (slabMap a b) =
      ((E i).figure.map fun x =>
        (c.1 + 2 * σ * (x.1 - 1 / 2), c.2 + σ * (x.2.1 - 1 / 2), x.2.2)).toSurface := by
    have hp : ∀ x, slabMap a b (affineBox (c, z₀) σ x) =
        ((c.1 + 2 * σ * (x.1 - 1 / 2), c.2 + σ * (x.2.1 - 1 / 2)), x.2.2) := fun x => by
      refine Prod.ext rfl ?_
      simp only [slabMap, affineBox]
      rw [hab, ha]
      field_simp
      ring
    refine Prod.ext ?_ ?_
    · show _ '' (_ '' _) = _ '' (_ '' _)
      rw [image_image, image_image]
      refine image_congr fun z _ => ?_
      simp only [spaceMapDeriv_slabMap, slabDeriv_apply, spaceDeriv_affineBox, hab,
        fderiv_shrinkPlane, hp]
      refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl)) <;>
        simp only [Prod.mk.injEq, true_and] <;> field_simp
    · show _ '' (_ '' _) = _ '' (_ '' _)
      rw [image_image, image_image]
      exact image_congr fun w _ => Prod.ext (funext fun q => hp _) rfl
  rw [SurfaceFigure.slabPart, hin, SurfaceFigure.mapSpace_sup, hseg, hcopy]
  exact Prod.ext (image_union _ _ _).symm (image_union _ _ _).symm

end SurfaceDiagram

end RibbonGraphB

end
