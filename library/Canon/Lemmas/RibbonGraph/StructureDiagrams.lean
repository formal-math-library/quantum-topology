/-
The figures of the structure morphisms of the category of coloured ribbon diagrams over the
square are figures of diagrams, which do not depend on the paths chosen for them up to
isomorphism (Cooke, Excision of skein categories and factorisation homology, Remark 1.7).
-/
import Canon.RibbonGraph.Monoidal
import Canon.Lemmas.RibbonGraph.HeightMaps
import Canon.Lemmas.RibbonGraph.Isotopies
import Canon.Lemmas.RibbonGraph.Juxtaposition
import Canon.Lemmas.RibbonGraph.MovingPoints
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The diagrams of the structure morphisms of ribbon diagrams over the square

This file has five parts: the tubes swept out by objects carried along a path of block
configurations are figures of diagrams; the explicit paths of the associator, the unitors, the
braiding and the twist are paths of block configurations; so the figures that define these
structure morphisms are figures of diagrams between the expected objects, and any two diagrams
have a juxtaposition; the arcs of the unit and the counit of the duality are figures of
diagrams; and the diagrams of tubes along homotopic paths are isomorphic.
-/

/-!
## Tubes of vertical ribbons

An object carried along a path of blocks sweeps out a figure, its tube. This file shows that
the tubes of finitely many objects carried along a path of block configurations form the
figure of a diagram: the diagram of the moving points of the objects.

### Main results

* `RibbonGraphB.Block.fderiv_tube`: the derivative of the map of space given by a path of blocks.
* `RibbonGraphB.exists_diagram_tubeFigure`: the tubes of a family of objects carried along a path
  of block configurations are the figure of a diagram, from the objects at the start of the path
  to the objects at its end.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

namespace Block

/-- The map of space given by a smooth path of blocks is smooth. -/
theorem contDiff_tube {P : ℝ → Block} (hP : ContDiff ℝ ∞ P) : ContDiff ℝ ∞ (tube P) := by
  have hQ : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => P p.2.2) := hP.comp contDiff_snd.snd
  have hx : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => p.1) := contDiff_fst
  have hy : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => p.2.1) := contDiff_snd.fst
  have happ : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => (P p.2.2).app (p.1, p.2.1)) := by
    unfold app
    exact (hQ.fst.add (hx.smul hQ.snd.fst)).add (hy.smul hQ.snd.snd)
  exact happ.fst.prodMk (happ.snd.prodMk contDiff_snd.snd)

/-- The derivative of the map of space given by a smooth path of blocks: a horizontal vector is
moved by the linear part of the block at that height, and the vertical unit vector goes to the
velocity of the world line of the point. -/
theorem fderiv_tube {P : ℝ → Block} (hP : ContDiff ℝ ∞ P) (p d : ℝ × ℝ × ℝ) :
    fderiv ℝ (tube P) p d =
      (((P p.2.2).lin (d.1, d.2.1)).1, ((P p.2.2).lin (d.1, d.2.1)).2, (0 : ℝ)) +
        d.2.2 • deriv (fun s => tube P (p.1, p.2.1, s)) p.2.2 := by
  have hdiff : HasFDerivAt (tube P) (fderiv ℝ (tube P) p) p :=
    ((contDiff_tube hP).differentiable (by simp)).differentiableAt.hasFDerivAt
  -- the vertical direction
  have hv : fderiv ℝ (tube P) p (0, 0, 1) = deriv (fun s => tube P (p.1, p.2.1, s)) p.2.2 := by
    have hγ : HasDerivAt (fun s : ℝ => ((p.1, p.2.1, s) : ℝ × ℝ × ℝ)) (0, 0, 1) p.2.2 :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
    have hp : (p.1, p.2.1, p.2.2) = p := rfl
    have := (hp ▸ hdiff).comp_hasDerivAt p.2.2 hγ
    exact this.deriv.symm
  -- a horizontal direction
  have hh : fderiv ℝ (tube P) p (d.1, d.2.1, 0) =
      (((P p.2.2).lin (d.1, d.2.1)).1, ((P p.2.2).lin (d.1, d.2.1)).2, (0 : ℝ)) := by
    have hγ : HasDerivAt (fun u : ℝ => ((p.1 + u * d.1, p.2.1 + u * d.2.1, p.2.2) : ℝ × ℝ × ℝ))
        (d.1, d.2.1, 0) 0 := by
      have h1 : HasDerivAt (fun u : ℝ => p.1 + u * d.1) d.1 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d.1).const_add p.1
      have h2 : HasDerivAt (fun u : ℝ => p.2.1 + u * d.2.1) d.2.1 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d.2.1).const_add p.2.1
      exact h1.prodMk (h2.prodMk (hasDerivAt_const _ _))
    have hp : ((p.1 + 0 * d.1, p.2.1 + 0 * d.2.1, p.2.2) : ℝ × ℝ × ℝ) = p := by simp
    have hdiff' : HasFDerivAt (tube P) (fderiv ℝ (tube P) p)
        (p.1 + 0 * d.1, p.2.1 + 0 * d.2.1, p.2.2) := by
      rw [hp]
      exact hdiff
    have h3 := hdiff'.comp_hasDerivAt (0 : ℝ) hγ
    have h4 : HasDerivAt (fun u : ℝ => tube P (p.1 + u * d.1, p.2.1 + u * d.2.1, p.2.2))
        (((P p.2.2).lin (d.1, d.2.1)).1, ((P p.2.2).lin (d.1, d.2.1)).2, (0 : ℝ)) 0 := by
      have e : (fun u : ℝ => tube P (p.1 + u * d.1, p.2.1 + u * d.2.1, p.2.2)) =
          fun u : ℝ => tube P p + u • (((P p.2.2).lin (d.1, d.2.1)).1,
            ((P p.2.2).lin (d.1, d.2.1)).2, (0 : ℝ)) := by
        funext u
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · simp only [tube, app_fst, lin_fst, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
        · simp only [tube, app_snd, lin_snd, Prod.snd_add, Prod.fst_add, Prod.smul_snd,
            Prod.smul_fst, smul_eq_mul]; ring
        · simp [tube]
      rw [e]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (((P p.2.2).lin (d.1, d.2.1)).1,
        ((P p.2.2).lin (d.1, d.2.1)).2, (0 : ℝ))).const_add (tube P p)
    exact h3.unique h4
  have hd : d = (d.1, d.2.1, 0) + d.2.2 • ((0, 0, 1) : ℝ × ℝ × ℝ) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
  conv_lhs => rw [hd]
  rw [map_add, map_smul, hh, hv]

/-- The linear part of a block sends the zero vector to the zero vector. -/
@[simp] theorem lin_zero (m : Block) : m.lin 0 = 0 := by
  simp [lin]

/-- The linear part of a block commutes with multiplication by a scalar. -/
theorem lin_smul (m : Block) (y : ℝ) (v : ℝ × ℝ) : m.lin (y • v) = y • m.lin v := by
  ext
  · simp only [lin_fst, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  · simp only [lin_snd, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- The linear part of a block with nonzero determinant is injective. -/
theorem lin_injective {m : Block} (h : m.det ≠ 0) : Function.Injective m.lin := by
  intro p q hpq
  rw [← lin_inv_lin h p, ← lin_inv_lin h q, hpq]

end Block

variable {C : Type u} [Category.{v} C]

/-- The tube of an object carried along a path of blocks has no coupons. -/
theorem Boundary.tubeFigure_snd (A : Boundary C) (P : ℝ → Block) : (A.tubeFigure P).2 = ∅ := by
  simp [Boundary.tubeFigure, Figure.map, Boundary.cylinder]

/-- The points of the tube of an object carried along a smooth path of blocks: over each point
of the object, its world line, directed as the point, with tangent vectors the positive
multiples of the velocity of the world line in that direction, and framed by the framing vector
of the point moved by the linear part of the block. -/
theorem Boundary.mem_tubeFigure_fst (A : Boundary C) {P : ℝ → Block} (hP : ContDiff ℝ ∞ P)
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    z ∈ (A.tubeFigure P).1 ↔ ∃ a ∈ A.pts, ∃ t ∈ Icc (0 : ℝ) 1, ∃ x > 0, ∃ y > (0 : ℝ), ∃ w : ℝ,
      z = (Block.tube P (a.1.1, a.1.2, t),
        (x * outward a.2.2.2) • deriv (fun s => Block.tube P (a.1.1, a.1.2, s)) t,
        y • (((P t).lin a.2.1).1, ((P t).lin a.2.1).2, (0 : ℝ)) +
          w • deriv (fun s => Block.tube P (a.1.1, a.1.2, s)) t, a.2.2.1) := by
  have key : ∀ (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) (t x y w : ℝ),
      ((Block.tube P (a.1.1, a.1.2, t),
        fderiv ℝ (Block.tube P) (a.1.1, a.1.2, t) (0, 0, x * outward a.2.2.2),
        fderiv ℝ (Block.tube P) (a.1.1, a.1.2, t) (y * a.2.1.1, y * a.2.1.2, w), a.2.2.1) :
          (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) =
      (Block.tube P (a.1.1, a.1.2, t),
        (x * outward a.2.2.2) • deriv (fun s => Block.tube P (a.1.1, a.1.2, s)) t,
        y • (((P t).lin a.2.1).1, ((P t).lin a.2.1).2, (0 : ℝ)) +
          w • deriv (fun s => Block.tube P (a.1.1, a.1.2, s)) t, a.2.2.1) := by
    intro a t x y w
    rw [Block.fderiv_tube hP, Block.fderiv_tube hP]
    have e1 : (P t).lin ((0 : ℝ), (0 : ℝ)) = 0 := Block.lin_zero _
    have e2 : (P t).lin (y * a.2.1.1, y * a.2.1.2) = y • (P t).lin a.2.1 := by
      rw [← Block.lin_smul]; rfl
    simp only [e1, e2, Prod.fst_zero, Prod.snd_zero, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
    · simp
    · simp
  simp only [Boundary.tubeFigure, Figure.map, Boundary.cylinder, mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩
    exact ⟨a, ha, t, ht, x, hx, y, hy, w, key a t x y w⟩
  · rintro ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩
    exact ⟨_, ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩, key a t x y w⟩

omit [Category.{v} C] in
/-- The points of an object form a finite type. -/
theorem Boundary.finite_pts (A : Boundary C) : Finite A.pts :=
  A.finite.to_subtype

attribute [local instance] Boundary.finite_pts

/-- The moving points of a finite family of objects carried along a path of block
configurations: the points of the `j`-th object, moved at the time `t` by the `j`-th block of
the configuration at that time. -/
def tubePoints {κ : Type} [Fintype κ] (A : κ → Boundary C) {P : ℝ → κ → Block}
    (hP : Block.IsPath P) : MovingPoints (Σ j, (A j).pts) C where
  pos i t := (P t i.1).app i.2.1.1
  frame i t := (P t i.1).lin i.2.1.2.1
  colour i := i.2.1.2.2.1
  dir i := i.2.1.2.2.2
  pos_contDiff i := by
    have h : ContDiff ℝ ∞ fun t => P t i.1 := contDiff_pi.1 hP.contDiff i.1
    unfold Block.app
    exact (h.fst.add (h.snd.fst.const_smul _)).add (h.snd.snd.const_smul _)
  frame_contDiff i := by
    have h : ContDiff ℝ ∞ fun t => P t i.1 := contDiff_pi.1 hP.contDiff i.1
    unfold Block.lin
    exact (h.snd.fst.const_smul _).add (h.snd.snd.const_smul _)
  pos_mem i t := (hP.isConfig t).2.1 i.1 _ ((A i.1).mem_openSquare _ i.2.2)
  frame_ne_zero i t h := by
    apply (A i.1).framing_ne_zero _ i.2.2
    apply Block.lin_injective (ne_of_gt ((hP.isConfig t).1 i.1))
    rw [h, Block.lin_zero]
  pos_injective := by
    rintro ⟨j, a⟩ ⟨j', a'⟩ t h
    by_cases hj : j = j'
    · subst hj
      have h1 := Block.app_injective (ne_of_gt ((hP.isConfig t).1 j)) h
      have h2 := (A j).position_injective a.1 a.2 a'.1 a'.2 h1
      rw [Subtype.ext h2]
    · exact absurd h ((hP.isConfig t).2.2 j j' hj _ ((A j).mem_openSquare _ a.2) _
        ((A j').mem_openSquare _ a'.2))
  const_near := by
    obtain ⟨δ, hδ, h0, h1⟩ := hP.const_near
    refine ⟨δ, hδ, fun i t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
    · simp only [h0 t ht, and_self]
    · simp only [h1 t ht, and_self]

omit [Category.{v} C] in
/-- The object formed at the time `t` by the moving points of a family of objects carried along
a path of block configurations: the points of all the objects, each moved by its block. -/
theorem tubePoints_boundary {κ : Type} [Fintype κ] (A : κ → Boundary C) {P : ℝ → κ → Block}
    (hP : Block.IsPath P) (t : ℝ) :
    ((tubePoints A hP).boundary t).pts = ⋃ j, Boundary.movePt (P t j) '' (A j).pts := by
  ext z
  simp only [mem_iUnion, mem_image]
  constructor
  · rintro ⟨⟨j, a⟩, rfl⟩
    exact ⟨j, a.1, a.2, rfl⟩
  · rintro ⟨j, a, ha, rfl⟩
    exact ⟨⟨j, ⟨a, ha⟩⟩, rfl⟩

/-- The figure swept out by the moving points of a family of objects carried along a path of
block configurations is the union of the tubes of the objects. -/
theorem tubePoints_figure {κ : Type} [Fintype κ] (A : κ → Boundary C) {P : ℝ → κ → Block}
    (hP : Block.IsPath P) :
    (tubePoints A hP).figure = ⨆ j, (A j).tubeFigure (fun t => P t j) := by
  have hPj : ∀ j, ContDiff ℝ ∞ fun t => P t j := fun j => contDiff_pi.1 hP.contDiff j
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_iSup]
    ext z
    simp only [iSup_eq_iUnion, mem_iUnion, Boundary.mem_tubeFigure_fst _ (hPj _)]
    constructor
    · rintro ⟨⟨j, a⟩, s, hs, x, hx, y, hy, w, rfl⟩
      refine ⟨j, a.1, a.2, s, hs, x, hx, y, hy, w, ?_⟩
      have hv := (tubePoints A hP).deriv_curve ⟨j, a⟩ s
      refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
      · show (x * outward _) • (tubePoints A hP).velocity ⟨j, a⟩ s = _
        rw [← hv]; rfl
      · show y • (tubePoints A hP).normal ⟨j, a⟩ s + w • (tubePoints A hP).velocity ⟨j, a⟩ s = _
        rw [← hv]; rfl
    · rintro ⟨j, a, ha, s, hs, x, hx, y, hy, w, rfl⟩
      refine ⟨⟨j, ⟨a, ha⟩⟩, s, hs, x, hx, y, hy, w, ?_⟩
      have hv := (tubePoints A hP).deriv_curve ⟨j, ⟨a, ha⟩⟩ s
      refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
      · show _ = (x * outward _) • (tubePoints A hP).velocity ⟨j, ⟨a, ha⟩⟩ s
        rw [← hv]; rfl
      · show _ = y • (tubePoints A hP).normal ⟨j, ⟨a, ha⟩⟩ s +
          w • (tubePoints A hP).velocity ⟨j, ⟨a, ha⟩⟩ s
        rw [← hv]; rfl
  · rw [Prod.snd_iSup]
    simp [MovingPoints.figure, Boundary.tubeFigure_snd]

variable [MonoidalCategory C] [RightRigidCategory C]

/-- The tubes of a finite family of objects carried along a path of block configurations form
the figure of a diagram, from any object whose points are the points of the family moved by the
blocks at the time `0` to any object whose points are those points moved by the blocks at the
time `1`. -/
theorem exists_diagram_tubeFigure {κ : Type} [Fintype κ] (A : κ → Boundary C)
    {P : ℝ → κ → Block} (hP : Block.IsPath P) (X Y : Boundary C)
    (hX : X.pts = ⋃ j, Boundary.movePt (P 0 j) '' (A j).pts)
    (hY : Y.pts = ⋃ j, Boundary.movePt (P 1 j) '' (A j).pts) :
    ∃ E : Diagram X Y, E.figure = ⨆ j, (A j).tubeFigure (fun t => P t j) := by
  obtain ⟨E, hE⟩ := (tubePoints A hP).exists_diagram X Y
    (hX.trans (tubePoints_boundary A hP 0).symm) (hY.trans (tubePoints_boundary A hP 1).symm)
  exact ⟨E, hE.trans (tubePoints_figure A hP)⟩

end RibbonGraphB

end

/-!
## The paths of blocks of the structure morphisms

The associator, the unitors, the braiding and the twist of the category of ribbon diagrams over
the square are given by objects carried along explicit paths of blocks. This file shows that
these are paths of block configurations, so that the figures they sweep out are figures of
diagrams between the expected objects.

### Main results

* `RibbonGraphB.Block.isPath_slide`, `RibbonGraphB.Block.isPath_slide3`,
  `RibbonGraphB.Block.isPath_fullTurn`: the paths are paths of block configurations.
* `RibbonGraphB.exists_diagram_associator`, `RibbonGraphB.exists_diagram_leftUnitor`,
  `RibbonGraphB.exists_diagram_rightUnitor`, `RibbonGraphB.exists_diagram_braiding`,
  `RibbonGraphB.exists_diagram_twist`, `RibbonGraphB.exists_diagram_cylinder`: the figures that
  define the structure morphisms are figures of diagrams.
-/

noncomputable section

namespace RibbonGraphB

namespace Block

/-- A straight path of blocks rests at its start up to the height `1 / 3`. -/
theorem slide_of_le {m m' : Block} {t : ℝ} (ht : t ≤ 1 / 3) : slide m m' t = m := by
  rw [slide, smoothStep_of_le (by norm_num) ht]
  simp

/-- A straight path of blocks rests at its end from the height `2 / 3` on. -/
theorem slide_of_ge {m m' : Block} {t : ℝ} (ht : 2 / 3 ≤ t) : slide m m' t = m' := by
  rw [slide, smoothStep_of_ge (by norm_num) ht]
  simp

/-- A straight path of blocks is smooth. -/
theorem contDiff_slide (m m' : Block) : ContDiff ℝ ∞ (slide m m') :=
  ((contDiff_const.sub (contDiff_smoothStep _ _)).smul contDiff_const).add
    ((contDiff_smoothStep _ _).smul contDiff_const)

/-- A family of straight paths of blocks between two families of blocks, all of whose convex
combinations are block configurations, is a path of block configurations. -/
theorem isPath_slide {κ : Type*} [Fintype κ] {c c' : κ → Block}
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsConfig ((1 - u) • c + u • c')) :
    IsPath (fun t j => slide (c j) (c' j) t) where
  contDiff := contDiff_pi.2 fun j => contDiff_slide _ _
  isConfig t := h _ ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩
  const_near := ⟨1 / 3, by norm_num,
    fun t ht => funext fun j => by rw [slide_of_le ht, slide_of_le (by norm_num)],
    fun t ht => funext fun j => by
      rw [slide_of_ge (by linarith), slide_of_ge (by norm_num)]⟩

/-- Up to the height `4 / 9`, a path along three segments is on its first segment. -/
theorem slide3_of_le {m₀ m₁ m₂ m₃ : Block} {t : ℝ} (ht : t ≤ 4 / 9) :
    slide3 m₀ m₁ m₂ m₃ t =
      (1 - smoothStep (1 / 9) (2 / 9) t) • m₀ + smoothStep (1 / 9) (2 / 9) t • m₁ := by
  have e2 : smoothStep (4 / 9) (5 / 9) t = 0 := smoothStep_of_le (by norm_num) ht
  have e3 : smoothStep (7 / 9) (8 / 9) t = 0 := smoothStep_of_le (by norm_num) (by linarith)
  simp only [slide3, e2, e3, zero_smul, add_zero]
  module

/-- Between the heights `2 / 9` and `7 / 9`, a path along three segments is on its second
segment. -/
theorem slide3_of_mem {m₀ m₁ m₂ m₃ : Block} {t : ℝ} (h1 : 2 / 9 ≤ t) (h2 : t ≤ 7 / 9) :
    slide3 m₀ m₁ m₂ m₃ t =
      (1 - smoothStep (4 / 9) (5 / 9) t) • m₁ + smoothStep (4 / 9) (5 / 9) t • m₂ := by
  have e1 : smoothStep (1 / 9) (2 / 9) t = 1 := smoothStep_of_ge (by norm_num) h1
  have e3 : smoothStep (7 / 9) (8 / 9) t = 0 := smoothStep_of_le (by norm_num) h2
  simp only [slide3, e1, e3, zero_smul, add_zero, one_smul]
  module

/-- From the height `5 / 9` on, a path along three segments is on its third segment. -/
theorem slide3_of_ge {m₀ m₁ m₂ m₃ : Block} {t : ℝ} (ht : 5 / 9 ≤ t) :
    slide3 m₀ m₁ m₂ m₃ t =
      (1 - smoothStep (7 / 9) (8 / 9) t) • m₂ + smoothStep (7 / 9) (8 / 9) t • m₃ := by
  have e1 : smoothStep (1 / 9) (2 / 9) t = 1 := smoothStep_of_ge (by norm_num) (by linarith)
  have e2 : smoothStep (4 / 9) (5 / 9) t = 1 := smoothStep_of_ge (by norm_num) ht
  simp only [slide3, e1, e2, one_smul]
  module

/-- A path of blocks along three segments is smooth. -/
theorem contDiff_slide3 (m₀ m₁ m₂ m₃ : Block) : ContDiff ℝ ∞ (slide3 m₀ m₁ m₂ m₃) :=
  ((contDiff_const.add ((contDiff_smoothStep _ _).smul contDiff_const)).add
    ((contDiff_smoothStep _ _).smul contDiff_const)).add
      ((contDiff_smoothStep _ _).smul contDiff_const)

/-- A family of paths of blocks along three segments, through four families of blocks such
that all convex combinations of two successive families are block configurations, is a path of
block configurations. -/
theorem isPath_slide3 {κ : Type*} [Fintype κ] {c₀ c₁ c₂ c₃ : κ → Block}
    (h₀ : ∀ u ∈ Icc (0 : ℝ) 1, IsConfig ((1 - u) • c₀ + u • c₁))
    (h₁ : ∀ u ∈ Icc (0 : ℝ) 1, IsConfig ((1 - u) • c₁ + u • c₂))
    (h₂ : ∀ u ∈ Icc (0 : ℝ) 1, IsConfig ((1 - u) • c₂ + u • c₃)) :
    IsPath (fun t j => slide3 (c₀ j) (c₁ j) (c₂ j) (c₃ j) t) where
  contDiff := contDiff_pi.2 fun j => contDiff_slide3 _ _ _ _
  isConfig t := by
    rcases le_or_gt t (4 / 9) with ht | ht
    · have := h₀ _ ⟨smoothStep_nonneg (1 / 9) (2 / 9) t, smoothStep_le_one _ _ _⟩
      simp only [slide3_of_le ht]
      exact this
    · rcases le_or_gt t (7 / 9) with ht' | ht'
      · have := h₁ _ ⟨smoothStep_nonneg (4 / 9) (5 / 9) t, smoothStep_le_one _ _ _⟩
        simp only [slide3_of_mem (by linarith : (2 : ℝ) / 9 ≤ t) ht']
        exact this
      · have := h₂ _ ⟨smoothStep_nonneg (7 / 9) (8 / 9) t, smoothStep_le_one _ _ _⟩
        simp only [slide3_of_ge (by linarith : (5 : ℝ) / 9 ≤ t)]
        exact this
  const_near := by
    refine ⟨1 / 9, by norm_num, fun t ht => funext fun j => ?_, fun t ht => funext fun j => ?_⟩
    · rw [slide3_of_le (by linarith), slide3_of_le (by norm_num),
        smoothStep_of_le (by norm_num) ht, smoothStep_of_le (by norm_num) (by norm_num)]
    · rw [slide3_of_ge (by linarith), slide3_of_ge (by norm_num),
        smoothStep_of_ge (by norm_num) (by linarith), smoothStep_of_ge (by norm_num) (by norm_num)]

/-- The determinant of a scaled and rotated square is the square of the scaling factor. -/
theorem det_spin (c φ : ℝ) : (spin c φ).det = c ^ 2 := by
  simp only [det, spin]
  linear_combination c ^ 2 * Real.cos_sq_add_sin_sq φ

/-- A product of a number of absolute value less than `1 / 2` with a number of absolute value
at most `1` has absolute value less than `1 / 2`. -/
theorem abs_mul_lt_half {a k : ℝ} (ha : |a| < 1 / 2) (hk : |k| ≤ 1) : |a * k| < 1 / 2 := by
  rw [abs_mul]
  calc |a| * |k| ≤ |a| * 1 := mul_le_mul_of_nonneg_left hk (abs_nonneg a)
    _ = |a| := mul_one _
    _ < 1 / 2 := ha

/-- The square scaled by a factor at most `1 / 2` and rotated, or scaled by a factor at most
`1` and not rotated, is mapped into the open unit square. -/
theorem spin_app_mem {c φ : ℝ} (hc : 0 < c)
    (h : c ≤ 1 / 2 ∨ (c ≤ 1 ∧ Real.cos φ = 1 ∧ Real.sin φ = 0)) {p : ℝ × ℝ}
    (hp : p ∈ openSquare) : (spin c φ).app p ∈ openSquare := by
  simp only [openSquare, mem_prod, mem_Ioo] at hp ⊢
  obtain ⟨⟨p1, p2⟩, p3, p4⟩ := hp
  have ha : |p.1 - 1 / 2| < 1 / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
  have hb : |p.2 - 1 / 2| < 1 / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
  have e1 : ((spin c φ).app p).1 =
      1 / 2 + c * ((p.1 - 1 / 2) * Real.cos φ - (p.2 - 1 / 2) * Real.sin φ) := by
    simp only [app_fst, spin]; ring
  have e2 : ((spin c φ).app p).2 =
      1 / 2 + c * ((p.1 - 1 / 2) * Real.sin φ + (p.2 - 1 / 2) * Real.cos φ) := by
    simp only [app_snd, spin]; ring
  rw [e1, e2]
  rcases h with h | ⟨h1, hcos, hsin⟩
  · have k1 := abs_lt.1 (abs_mul_lt_half ha (Real.abs_cos_le_one φ))
    have k2 := abs_lt.1 (abs_mul_lt_half hb (Real.abs_sin_le_one φ))
    have k3 := abs_lt.1 (abs_mul_lt_half ha (Real.abs_sin_le_one φ))
    have k4 := abs_lt.1 (abs_mul_lt_half hb (Real.abs_cos_le_one φ))
    have b1 : (p.1 - 1 / 2) * Real.cos φ - (p.2 - 1 / 2) * Real.sin φ < 1 := by linarith
    have b2 : -1 < (p.1 - 1 / 2) * Real.cos φ - (p.2 - 1 / 2) * Real.sin φ := by linarith
    have b3 : (p.1 - 1 / 2) * Real.sin φ + (p.2 - 1 / 2) * Real.cos φ < 1 := by linarith
    have b4 : -1 < (p.1 - 1 / 2) * Real.sin φ + (p.2 - 1 / 2) * Real.cos φ := by linarith
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · nlinarith [mul_pos hc (sub_pos.2 b2)]
    · nlinarith [mul_pos hc (sub_pos.2 b1)]
    · nlinarith [mul_pos hc (sub_pos.2 b4)]
    · nlinarith [mul_pos hc (sub_pos.2 b3)]
  · rw [hcos, hsin]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · nlinarith [mul_pos hc p1]
    · nlinarith [mul_pos hc (sub_pos.2 p2)]
    · nlinarith [mul_pos hc p3]
    · nlinarith [mul_pos hc (sub_pos.2 p4)]

/-- The square scaled by a factor at most `1 / 2` and rotated, or scaled by a factor at most
`1` and not rotated, is a block configuration with one block. -/
theorem isConfig_spin {c φ : ℝ} (hc : 0 < c)
    (h : c ≤ 1 / 2 ∨ (c ≤ 1 ∧ Real.cos φ = 1 ∧ Real.sin φ = 0)) :
    IsConfig (fun _ : Fin 1 => spin c φ) :=
  ⟨fun _ => by rw [det_spin]; positivity, fun _ _ hp => spin_app_mem hc h hp,
    fun i j hij => absurd (Subsingleton.elim i j) hij⟩

/-- The path of blocks of a full turn is smooth. -/
theorem contDiff_fullTurn : ContDiff ℝ ∞ fullTurn := by
  have hc : ContDiff ℝ ∞ fun t : ℝ =>
      1 - (smoothStep (1 / 9) (2 / 9) t - smoothStep (7 / 9) (8 / 9) t) / 2 :=
    contDiff_const.sub (((contDiff_smoothStep _ _).sub (contDiff_smoothStep _ _)).div_const 2)
  have hφ : ContDiff ℝ ∞ fun t : ℝ => 2 * Real.pi * smoothStep (4 / 9) (5 / 9) t :=
    contDiff_const.mul (contDiff_smoothStep _ _)
  have hcos := Real.contDiff_cos.comp hφ
  have hsin := Real.contDiff_sin.comp hφ
  exact ((contDiff_const.sub ((hc.mul (hcos.sub hsin)).div_const 2)).prodMk
    (contDiff_const.sub ((hc.mul (hsin.add hcos)).div_const 2))).prodMk
      (((hc.mul hcos).prodMk (hc.mul hsin)).prodMk ((hc.mul hsin).neg.prodMk (hc.mul hcos)))

/-- The path of blocks of a full turn is a path of block configurations with one block. -/
theorem isPath_fullTurn : IsPath (fun t (_ : Fin 1) => fullTurn t) where
  contDiff := contDiff_pi.2 fun _ => contDiff_fullTurn
  isConfig t := by
    have a1 := smoothStep_nonneg (1 / 9) (2 / 9) t
    have a2 := smoothStep_le_one (1 / 9) (2 / 9) t
    have a3 := smoothStep_nonneg (7 / 9) (8 / 9) t
    have a4 := smoothStep_le_one (7 / 9) (8 / 9) t
    rcases le_or_gt t (4 / 9) with ht | ht
    · have e2 : smoothStep (4 / 9) (5 / 9) t = 0 := smoothStep_of_le (by norm_num) ht
      have e3 : smoothStep (7 / 9) (8 / 9) t = 0 := smoothStep_of_le (by norm_num) (by linarith)
      refine isConfig_spin (by linarith) (Or.inr ⟨by linarith, ?_, ?_⟩)
      · simp [e2]
      · simp [e2]
    · rcases le_or_gt t (7 / 9) with ht' | ht'
      · have e1 : smoothStep (1 / 9) (2 / 9) t = 1 := smoothStep_of_ge (by norm_num) (by linarith)
        have e3 : smoothStep (7 / 9) (8 / 9) t = 0 := smoothStep_of_le (by norm_num) ht'
        exact isConfig_spin (by rw [e1, e3]; norm_num) (Or.inl (by rw [e1, e3]; norm_num))
      · have e1 : smoothStep (1 / 9) (2 / 9) t = 1 := smoothStep_of_ge (by norm_num) (by linarith)
        have e2 : smoothStep (4 / 9) (5 / 9) t = 1 := smoothStep_of_ge (by norm_num) (by linarith)
        refine isConfig_spin (by linarith) (Or.inr ⟨by linarith, ?_, ?_⟩)
        · simp [e2]
        · simp [e2]
  const_near := by
    refine ⟨1 / 9, by norm_num, fun t ht => funext fun _ => ?_, fun t ht => funext fun _ => ?_⟩
    · simp only [fullTurn]
      rw [smoothStep_of_le (by norm_num) ht,
        smoothStep_of_le (by norm_num) (by linarith : t ≤ 4 / 9),
        smoothStep_of_le (by norm_num) (by linarith : t ≤ 7 / 9),
        smoothStep_of_le (by norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 9),
        smoothStep_of_le (by norm_num) (by norm_num : (0 : ℝ) ≤ 4 / 9),
        smoothStep_of_le (by norm_num) (by norm_num : (0 : ℝ) ≤ 7 / 9)]
    · simp only [fullTurn]
      rw [smoothStep_of_ge (by norm_num) (by linarith : (2 : ℝ) / 9 ≤ t),
        smoothStep_of_ge (by norm_num) (by linarith : (5 : ℝ) / 9 ≤ t),
        smoothStep_of_ge (by norm_num) (by linarith : (8 : ℝ) / 9 ≤ t),
        smoothStep_of_ge (by norm_num) (by norm_num : (2 : ℝ) / 9 ≤ 1),
        smoothStep_of_ge (by norm_num) (by norm_num : (5 : ℝ) / 9 ≤ 1),
        smoothStep_of_ge (by norm_num) (by norm_num : (8 : ℝ) / 9 ≤ 1)]

end Block

end RibbonGraphB

end

/-!
## The diagrams of the structure morphisms

The figures that define the associator, the unitors, the braiding and the twist of the category
of ribbon diagrams over the square are figures of diagrams between the expected objects, and so
is the figure of vertical ribbons over an object.
-/

noncomputable section

namespace RibbonGraphB

/-- A supremum over three indices is the supremum of the three terms. -/
theorem iSup_fin_three {α : Type*} [CompleteLattice α] (f : Fin 3 → α) :
    ⨆ j, f j = f 0 ⊔ f 1 ⊔ f 2 := by
  apply le_antisymm
  · apply iSup_le
    intro j
    fin_cases j
    · exact le_sup_of_le_left le_sup_left
    · exact le_sup_of_le_left le_sup_right
    · exact le_sup_right
  · exact sup_le (sup_le (le_iSup f 0) (le_iSup f 1)) (le_iSup f 2)

/-- A supremum over two indices is the supremum of the two terms. -/
theorem iSup_fin_two {α : Type*} [CompleteLattice α] (f : Fin 2 → α) :
    ⨆ j, f j = f 0 ⊔ f 1 := by
  apply le_antisymm
  · apply iSup_le
    intro j
    fin_cases j
    · exact le_sup_left
    · exact le_sup_right
  · exact sup_le (le_iSup f 0) (le_iSup f 1)

variable {C : Type u}

/-- Moving a point by a composite block is moving it by the two blocks in succession. -/
theorem Boundary.movePt_comp (m n : Block) (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) :
    Boundary.movePt (m.comp n) a = Boundary.movePt m (Boundary.movePt n a) := by
  simp [Boundary.movePt, Block.app_comp, Block.lin_comp]

/-- Moving a point by the identity block does nothing. -/
theorem Boundary.movePt_one (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) :
    Boundary.movePt Block.one a = a := by
  simp [Boundary.movePt]

/-- The image of a set of points under a composite block. -/
theorem Boundary.image_movePt_comp (m n : Block) (s : Set ((ℝ × ℝ) × (ℝ × ℝ) × C × Bool)) :
    Boundary.movePt (m.comp n) '' s = Boundary.movePt m '' (Boundary.movePt n '' s) := by
  rw [image_image]
  exact image_congr fun a _ => Boundary.movePt_comp m n a

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Block

/-- The places of three tensor factors in `(A ⊗ B) ⊗ D` are rectangles. -/
theorem isRect_assoc_source (j : Fin 3) :
    IsRect (![lHalf.comp lHalf, lHalf.comp rHalf, rHalf] j) := by
  fin_cases j <;> simp only [lHalf, rHalf, comp_rect] <;> norm_num [IsRect, rect]

/-- The places of three tensor factors in `A ⊗ (B ⊗ D)` are rectangles. -/
theorem isRect_assoc_target (j : Fin 3) :
    IsRect (![lHalf, rHalf.comp lHalf, rHalf.comp rHalf] j) := by
  fin_cases j <;> simp only [lHalf, rHalf, comp_rect] <;> norm_num [IsRect, rect]

/-- The places of three tensor factors in `(A ⊗ B) ⊗ D` follow each other in the second
coordinate. -/
theorem yBelow_assoc_source {i j : Fin 3} (h : i < j) :
    YBelow (![lHalf.comp lHalf, lHalf.comp rHalf, rHalf] i)
      (![lHalf.comp lHalf, lHalf.comp rHalf, rHalf] j) := by
  fin_cases i <;> fin_cases j <;> simp at h <;>
    simp only [lHalf, rHalf, comp_rect] <;> norm_num [YBelow, rect]

/-- The places of three tensor factors in `A ⊗ (B ⊗ D)` follow each other in the second
coordinate. -/
theorem yBelow_assoc_target {i j : Fin 3} (h : i < j) :
    YBelow (![lHalf, rHalf.comp lHalf, rHalf.comp rHalf] i)
      (![lHalf, rHalf.comp lHalf, rHalf.comp rHalf] j) := by
  fin_cases i <;> fin_cases j <;> simp at h <;>
    simp only [lHalf, rHalf, comp_rect] <;> norm_num [YBelow, rect]

/-- The three tensor factors sliding from their places in `(A ⊗ B) ⊗ D` to their places in
`A ⊗ (B ⊗ D)` form a path of block configurations. -/
theorem isPath_assoc :
    IsPath (fun t (j : Fin 3) => slide (![lHalf.comp lHalf, lHalf.comp rHalf, rHalf] j)
      (![lHalf, rHalf.comp lHalf, rHalf.comp rHalf] j) t) :=
  isPath_slide fun _ hu => isConfig_segment isRect_assoc_source isRect_assoc_target
    (fun i j hij => by
      rcases lt_or_gt_of_ne hij with h | h
      · exact ⟨0, yBelow_assoc_source h, yBelow_assoc_target h⟩
      · exact ⟨1, yBelow_assoc_source h, yBelow_assoc_target h⟩) hu

end Block

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
open Block in
/-- The points of `(A ⊗ B) ⊗ D` are the points of the three factors moved to their places. -/
theorem Boundary.tensor_tensor_pts (A B D : Boundary C) :
    ((A.tensor B).tensor D).pts = ⋃ j : Fin 3,
      Boundary.movePt (![lHalf.comp lHalf, lHalf.comp rHalf, rHalf] j) '' (![A, B, D] j).pts := by
  rw [← iSup_eq_iUnion, iSup_fin_three]
  simp [Boundary.tensor, image_union, Boundary.image_movePt_comp]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
open Block in
/-- The points of `A ⊗ (B ⊗ D)` are the points of the three factors moved to their places. -/
theorem Boundary.tensor_tensor_pts' (A B D : Boundary C) :
    (A.tensor (B.tensor D)).pts = ⋃ j : Fin 3,
      Boundary.movePt (![lHalf, rHalf.comp lHalf, rHalf.comp rHalf] j) '' (![A, B, D] j).pts := by
  rw [← iSup_eq_iUnion, iSup_fin_three]
  simp [Boundary.tensor, image_union, Boundary.image_movePt_comp, union_assoc]

omit [MonoidalCategory C] [RightRigidCategory C] in
open Block in
/-- The figure of the associator is the union of the tubes of the three factors, each carried
along its straight path. -/
theorem Boundary.assocFigure_eq_iSup (A B D : Boundary C) :
    Boundary.assocFigure A B D = ⨆ j : Fin 3, (![A, B, D] j).tubeFigure
      (fun t => slide (![lHalf.comp lHalf, lHalf.comp rHalf, rHalf] j)
        (![lHalf, rHalf.comp lHalf, rHalf.comp rHalf] j) t) := by
  rw [iSup_fin_three]
  rfl

open Block in
/-- The figure that defines the associator is the figure of a diagram from `(A ⊗ B) ⊗ D` to
`A ⊗ (B ⊗ D)`. -/
theorem exists_diagram_associator (A B D : Boundary C) :
    ∃ E : Diagram ((A.tensor B).tensor D) (A.tensor (B.tensor D)),
      E.figure = Boundary.assocFigure A B D := by
  have hX : ((A.tensor B).tensor D).pts = ⋃ j : Fin 3, Boundary.movePt
      (slide (![lHalf.comp lHalf, lHalf.comp rHalf, rHalf] j)
        (![lHalf, rHalf.comp lHalf, rHalf.comp rHalf] j) 0) '' (![A, B, D] j).pts := by
    simp only [slide_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    exact Boundary.tensor_tensor_pts A B D
  have hY : (A.tensor (B.tensor D)).pts = ⋃ j : Fin 3, Boundary.movePt
      (slide (![lHalf.comp lHalf, lHalf.comp rHalf, rHalf] j)
        (![lHalf, rHalf.comp lHalf, rHalf.comp rHalf] j) 1) '' (![A, B, D] j).pts := by
    simp only [slide_of_ge (by norm_num : (2 : ℝ) / 3 ≤ 1)]
    exact Boundary.tensor_tensor_pts' A B D
  obtain ⟨E, hE⟩ := exists_diagram_tubeFigure ![A, B, D] isPath_assoc _ _ hX hY
  exact ⟨E, hE.trans (Boundary.assocFigure_eq_iSup A B D).symm⟩

/-- One rectangle sliding to another is a path of block configurations with one block. -/
theorem Block.isPath_slide_one {m m' : Block} (h : Block.IsRect m) (h' : Block.IsRect m') :
    Block.IsPath (fun t (_ : Fin 1) => Block.slide m m' t) :=
  Block.isPath_slide (c := fun _ => m) (c' := fun _ => m') fun _ hu =>
    Block.isConfig_segment (fun _ => h) (fun _ => h')
      (fun i j hij => absurd (Subsingleton.elim i j) hij) hu

/-- The identity block is a rectangle. -/
theorem Block.isRect_one : Block.IsRect Block.one := by
  norm_num [Block.IsRect, Block.one]

/-- The retraction onto the half `y < 1 / 2` is a rectangle. -/
theorem Block.isRect_lHalf : Block.IsRect Block.lHalf := by
  norm_num [Block.IsRect, Block.lHalf, Block.rect]

/-- The retraction onto the half `y > 1 / 2` is a rectangle. -/
theorem Block.isRect_rHalf : Block.IsRect Block.rHalf := by
  norm_num [Block.IsRect, Block.rHalf, Block.rect]

open Block in
/-- The figure that defines the left unitor is the figure of a diagram from `𝟙 ⊗ A` to `A`. -/
theorem exists_diagram_leftUnitor (A : Boundary C) :
    ∃ E : Diagram (Boundary.empty.tensor A) A, E.figure = A.tubeFigure (slide rHalf one) := by
  have hP := isPath_slide_one isRect_rHalf isRect_one
  have hX : (Boundary.empty.tensor A).pts =
      ⋃ _ : Fin 1, Boundary.movePt (slide rHalf one 0) '' A.pts := by
    simp [slide_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3), Boundary.tensor, Boundary.empty,
      iUnion_const]
  have hY : A.pts = ⋃ _ : Fin 1, Boundary.movePt (slide rHalf one 1) '' A.pts := by
    simp only [slide_of_ge (by norm_num : (2 : ℝ) / 3 ≤ 1), iUnion_const]
    rw [image_congr fun a _ => Boundary.movePt_one a, image_id']
  obtain ⟨E, hE⟩ := exists_diagram_tubeFigure (fun _ : Fin 1 => A) hP _ _ hX hY
  exact ⟨E, hE.trans (iSup_const)⟩

open Block in
/-- The figure that defines the right unitor is the figure of a diagram from `A ⊗ 𝟙` to `A`. -/
theorem exists_diagram_rightUnitor (A : Boundary C) :
    ∃ E : Diagram (A.tensor Boundary.empty) A, E.figure = A.tubeFigure (slide lHalf one) := by
  have hP := isPath_slide_one isRect_lHalf isRect_one
  have hX : (A.tensor Boundary.empty).pts =
      ⋃ _ : Fin 1, Boundary.movePt (slide lHalf one 0) '' A.pts := by
    simp [slide_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3), Boundary.tensor, Boundary.empty,
      iUnion_const]
  have hY : A.pts = ⋃ _ : Fin 1, Boundary.movePt (slide lHalf one 1) '' A.pts := by
    simp only [slide_of_ge (by norm_num : (2 : ℝ) / 3 ≤ 1), iUnion_const]
    rw [image_congr fun a _ => Boundary.movePt_one a, image_id']
  obtain ⟨E, hE⟩ := exists_diagram_tubeFigure (fun _ : Fin 1 => A) hP _ _ hX hY
  exact ⟨E, hE.trans (iSup_const)⟩

/-- A path of blocks along three segments starts at its first block. -/
theorem Block.slide3_zero (m₀ m₁ m₂ m₃ : Block) : Block.slide3 m₀ m₁ m₂ m₃ 0 = m₀ := by
  rw [Block.slide3_of_le (by norm_num), smoothStep_of_le (by norm_num) (by norm_num)]
  simp

/-- A path of blocks along three segments ends at its last block. -/
theorem Block.slide3_one (m₀ m₁ m₂ m₃ : Block) : Block.slide3 m₀ m₁ m₂ m₃ 1 = m₃ := by
  rw [Block.slide3_of_ge (by norm_num), smoothStep_of_ge (by norm_num) (by norm_num)]
  simp

namespace Block

/-- The two tensor factors crossing, the first through the front half of the square and the
second through the back half, form a path of block configurations. -/
theorem isPath_braid :
    IsPath (fun t (j : Fin 2) => slide3 (![lHalf, rHalf] j)
      (![front.comp lHalf, back.comp rHalf] j) (![front.comp rHalf, back.comp lHalf] j)
      (![rHalf, lHalf] j) t) := by
  have hr₀ : ∀ j : Fin 2, IsRect (![lHalf, rHalf] j) := by
    intro j
    fin_cases j <;> norm_num [IsRect, rect, lHalf, rHalf]
  have hr₁ : ∀ j : Fin 2, IsRect (![front.comp lHalf, back.comp rHalf] j) := by
    intro j
    fin_cases j <;> simp only [lHalf, rHalf, front, back, comp_rect] <;> norm_num [IsRect, rect]
  have hr₂ : ∀ j : Fin 2, IsRect (![front.comp rHalf, back.comp lHalf] j) := by
    intro j
    fin_cases j <;> simp only [lHalf, rHalf, front, back, comp_rect] <;> norm_num [IsRect, rect]
  have hr₃ : ∀ j : Fin 2, IsRect (![rHalf, lHalf] j) := by
    intro j
    fin_cases j <;> norm_num [IsRect, rect, lHalf, rHalf]
  have hs₀ : ∀ i j : Fin 2, i ≠ j → ∃ d, Separated (![lHalf, rHalf] i) (![lHalf, rHalf] j) d ∧
      Separated (![front.comp lHalf, back.comp rHalf] i)
        (![front.comp lHalf, back.comp rHalf] j) d := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    · refine ⟨0, ?_⟩
      simp only [lHalf, rHalf, front, back, comp_rect]
      norm_num [Separated, YBelow, rect]
    · refine ⟨1, ?_⟩
      simp only [lHalf, rHalf, front, back, comp_rect]
      norm_num [Separated, YBelow, rect]
  have hs₁ : ∀ i j : Fin 2, i ≠ j → ∃ d,
      Separated (![front.comp lHalf, back.comp rHalf] i)
        (![front.comp lHalf, back.comp rHalf] j) d ∧
      Separated (![front.comp rHalf, back.comp lHalf] i)
        (![front.comp rHalf, back.comp lHalf] j) d := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    · refine ⟨3, ?_⟩
      simp only [lHalf, rHalf, front, back, comp_rect]
      norm_num [Separated, XBelow, rect]
    · refine ⟨2, ?_⟩
      simp only [lHalf, rHalf, front, back, comp_rect]
      norm_num [Separated, XBelow, rect]
  have hs₂ : ∀ i j : Fin 2, i ≠ j → ∃ d,
      Separated (![front.comp rHalf, back.comp lHalf] i)
        (![front.comp rHalf, back.comp lHalf] j) d ∧
      Separated (![rHalf, lHalf] i) (![rHalf, lHalf] j) d := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    · refine ⟨1, ?_⟩
      simp only [lHalf, rHalf, front, back, comp_rect]
      norm_num [Separated, YBelow, rect]
    · refine ⟨0, ?_⟩
      simp only [lHalf, rHalf, front, back, comp_rect]
      norm_num [Separated, YBelow, rect]
  exact isPath_slide3 (fun u hu => isConfig_segment hr₀ hr₁ hs₀ hu)
    (fun u hu => isConfig_segment hr₁ hr₂ hs₁ hu) (fun u hu => isConfig_segment hr₂ hr₃ hs₂ hu)

end Block

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
open Block in
/-- The points of `A ⊗ B` are the points of the two factors moved to their halves. -/
theorem Boundary.tensor_pts_eq_iUnion (A B : Boundary C) :
    (A.tensor B).pts = ⋃ j : Fin 2, Boundary.movePt (![lHalf, rHalf] j) '' (![A, B] j).pts := by
  rw [← iSup_eq_iUnion, iSup_fin_two]
  simp [Boundary.tensor]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
open Block in
/-- The points of `B ⊗ A` are the points of the two factors moved to the opposite halves. -/
theorem Boundary.tensor_pts_eq_iUnion' (A B : Boundary C) :
    (B.tensor A).pts = ⋃ j : Fin 2, Boundary.movePt (![rHalf, lHalf] j) '' (![A, B] j).pts := by
  rw [← iSup_eq_iUnion, iSup_fin_two]
  simp [Boundary.tensor, union_comm]

omit [MonoidalCategory C] [RightRigidCategory C] in
open Block in
/-- The figure of the braiding is the union of the tubes of the two factors, each carried along
its path of the crossing. -/
theorem Boundary.braidFigure_eq_iSup (A B : Boundary C) :
    Boundary.braidFigure A B = ⨆ j : Fin 2, (![A, B] j).tubeFigure
      (fun t => slide3 (![lHalf, rHalf] j) (![front.comp lHalf, back.comp rHalf] j)
        (![front.comp rHalf, back.comp lHalf] j) (![rHalf, lHalf] j) t) := by
  rw [iSup_fin_two]
  rfl

open Block in
/-- The figure that defines the braiding is the figure of a diagram from `A ⊗ B` to `B ⊗ A`. -/
theorem exists_diagram_braiding (A B : Boundary C) :
    ∃ E : Diagram (A.tensor B) (B.tensor A), E.figure = Boundary.braidFigure A B := by
  have hX : (A.tensor B).pts = ⋃ j : Fin 2, Boundary.movePt
      (slide3 (![lHalf, rHalf] j) (![front.comp lHalf, back.comp rHalf] j)
        (![front.comp rHalf, back.comp lHalf] j) (![rHalf, lHalf] j) 0) '' (![A, B] j).pts := by
    simp only [slide3_zero]
    exact Boundary.tensor_pts_eq_iUnion A B
  have hY : (B.tensor A).pts = ⋃ j : Fin 2, Boundary.movePt
      (slide3 (![lHalf, rHalf] j) (![front.comp lHalf, back.comp rHalf] j)
        (![front.comp rHalf, back.comp lHalf] j) (![rHalf, lHalf] j) 1) '' (![A, B] j).pts := by
    simp only [slide3_one]
    exact Boundary.tensor_pts_eq_iUnion' A B
  obtain ⟨E, hE⟩ := exists_diagram_tubeFigure ![A, B] isPath_braid _ _ hX hY
  exact ⟨E, hE.trans (Boundary.braidFigure_eq_iSup A B).symm⟩

/-- The path of blocks of a full turn starts at the identity block. -/
theorem Block.fullTurn_zero : Block.fullTurn 0 = Block.one := by
  simp only [Block.fullTurn]
  rw [smoothStep_of_le (by norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 9),
    smoothStep_of_le (by norm_num) (by norm_num : (0 : ℝ) ≤ 4 / 9),
    smoothStep_of_le (by norm_num) (by norm_num : (0 : ℝ) ≤ 7 / 9)]
  simp [Block.spin, Block.one]

/-- The path of blocks of a full turn ends at the identity block. -/
theorem Block.fullTurn_one : Block.fullTurn 1 = Block.one := by
  simp only [Block.fullTurn]
  rw [smoothStep_of_ge (by norm_num) (by norm_num : (2 : ℝ) / 9 ≤ 1),
    smoothStep_of_ge (by norm_num) (by norm_num : (5 : ℝ) / 9 ≤ 1),
    smoothStep_of_ge (by norm_num) (by norm_num : (8 : ℝ) / 9 ≤ 1)]
  simp [Block.spin, Block.one]

/-- The map of space given by the constant path at the identity block is the identity. -/
theorem Block.tube_one : Block.tube (fun _ => Block.one) = id := by
  funext p
  simp [Block.tube]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The tube of an object along the constant path at the identity block is the figure of
vertical ribbons over the object. -/
theorem Boundary.tubeFigure_one (A : Boundary C) :
    A.tubeFigure (fun _ => Block.one) = A.cylinder := by
  rw [Boundary.tubeFigure, Block.tube_one, Figure.map_id]

/-- The figure of vertical ribbons over an object is the figure of a diagram from the object to
itself. -/
theorem exists_diagram_cylinder (A : Boundary C) : ∃ E : Diagram A A, E.figure = A.cylinder := by
  have hP : Block.IsPath (fun (_ : ℝ) (_ : Fin 1) => Block.one) :=
    ⟨contDiff_const, fun _ => Block.isConfig_one, 1, one_pos, fun _ _ => rfl, fun _ _ => rfl⟩
  have hX : A.pts = ⋃ _ : Fin 1, Boundary.movePt Block.one '' A.pts := by
    simp only [iUnion_const]
    rw [image_congr fun a _ => Boundary.movePt_one a, image_id']
  obtain ⟨E, hE⟩ := exists_diagram_tubeFigure (fun _ : Fin 1 => A) hP A A hX hX
  exact ⟨E, hE.trans (iSup_const.trans A.tubeFigure_one)⟩

/-- Any two diagrams have a juxtaposition: a diagram between the tensor products of their
bottoms and of their tops whose figure is the union of the figure of the first, retracted into
the half `y < 1 / 2` of the cube, and of the figure of the second, retracted into the half
`y > 1 / 2`. -/
theorem Diagram.exists_isTensor {A B A' B' : Boundary C} (F : Diagram A B) (G : Diagram A' B') :
    ∃ H : Diagram (A.tensor A') (B.tensor B'), F.IsTensor G H := by
  have hl := Block.isRect_lHalf
  have hr := Block.isRect_rHalf
  refine exists_diagram_juxtapose F G ?_ (fun p hp => hl.app_mem hp) ?_
    (fun p hp => hr.app_mem hp) (fun p hp q hq => Block.YBelow.app_ne hl hr ?_ hp hq) rfl rfl
  · norm_num [Block.lHalf]
  · norm_num [Block.rHalf]
  · norm_num [Block.YBelow, Block.lHalf, Block.rHalf, Block.rect]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The object with a single point framed by the first coordinate direction is the boundary
with a single point of the witness library, for that framing. -/
theorem Boundary.point_eq_single (p : ℝ × ℝ) (hp : p ∈ openSquare) (X : C) (d : Bool)
    (hv : ((1 : ℝ), (0 : ℝ)) ≠ 0) :
    Boundary.point p hp X d = Boundary.single p hp (1, 0) hv X d :=
  rfl

/-- The figure that defines the twist is the figure of a diagram from `A` to `A`. -/
theorem exists_diagram_twist (A : Boundary C) :
    ∃ E : Diagram A A, E.figure = A.tubeFigure Block.fullTurn := by
  have hX : A.pts = ⋃ _ : Fin 1, Boundary.movePt (Block.fullTurn 0) '' A.pts := by
    simp only [Block.fullTurn_zero, iUnion_const]
    rw [image_congr fun a _ => Boundary.movePt_one a, image_id']
  have hY : A.pts = ⋃ _ : Fin 1, Boundary.movePt (Block.fullTurn 1) '' A.pts := by
    simp only [Block.fullTurn_one, iUnion_const]
    rw [image_congr fun a _ => Boundary.movePt_one a, image_id']
  obtain ⟨E, hE⟩ := exists_diagram_tubeFigure (fun _ : Fin 1 => A) Block.isPath_fullTurn _ _ hX hY
  exact ⟨E, hE.trans (iSup_const)⟩

end RibbonGraphB

end

/-!
## The arcs of the duality

The figure of the arcs that defines the unit or the counit of the duality of an object, pushed
by an admissible number, is the figure of a diagram, with one ribbon for each point of the
object and no coupon, between the expected objects; and every object has an admissible push.
-/

noncomputable section

namespace RibbonGraphB

/-- The smooth transition function at `1 - x` is one minus its value at `x`. -/
theorem smoothTransition_one_sub (x : ℝ) :
    Real.smoothTransition (1 - x) = 1 - Real.smoothTransition x := by
  have h := Real.smoothTransition.pos_denom x
  have h' : expNegInvGlue (1 - x) + expNegInvGlue x ≠ 0 := by
    rw [add_comm]
    exact h.ne'
  rw [Real.smoothTransition, Real.smoothTransition, sub_sub_cancel, eq_sub_iff_add_eq,
    div_add_div _ _ h' h.ne', div_eq_one_iff_eq (mul_ne_zero h' h.ne')]
  ring

/-- The smooth step between `1 - b` and `1 - a` at `1 - t` is one minus the smooth step between
`a` and `b` at `t`. -/
theorem smoothStep_one_sub {a b : ℝ} (hab : a < b) (t : ℝ) :
    smoothStep (1 - b) (1 - a) (1 - t) = 1 - smoothStep a b t := by
  have hne : b - a ≠ 0 := by linarith
  have h : (1 - t - (1 - b)) / (1 - a - (1 - b)) = 1 - (t - a) / (b - a) := by
    have e : 1 - a - (1 - b) = b - a := by ring
    rw [e, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hne]
    ring
  rw [smoothStep, smoothStep, h, smoothTransition_one_sub]

/-- A smooth step between two levels that are symmetric about `1 / 2` takes the value `1 / 2`
at `1 / 2`. -/
theorem smoothStep_half {a b : ℝ} (hab : a < b) (h : a + b = 1) :
    smoothStep a b (1 / 2) = 1 / 2 := by
  have e := smoothStep_one_sub hab (1 / 2)
  have ha : 1 - b = a := by linarith
  have hb : 1 - a = b := by linarith
  rw [ha, hb] at e
  norm_num at e
  linarith

/-- The smooth step between `1 / 3` and `2 / 3` is the reflection of itself about the middle. -/
theorem smoothStep_third_one_sub (s : ℝ) :
    smoothStep (1 / 3) (2 / 3) (1 - s) = 1 - smoothStep (1 / 3) (2 / 3) s := by
  have h := smoothStep_one_sub (a := 1 / 3) (b := 2 / 3) (by norm_num) s
  norm_num at h
  exact h

/-- The smooth step between `1 / 3` and `2 / 3` is less than `1 / 2` before `1 / 2`. -/
theorem smoothStep_third_lt_half {s : ℝ} (h : s < 1 / 2) :
    smoothStep (1 / 3) (2 / 3) s < 1 / 2 := by
  have hmid := smoothStep_half (a := 1 / 3) (b := 2 / 3) (by norm_num) (by norm_num)
  rcases le_or_gt s (1 / 3) with h1 | h1
  · rw [smoothStep_of_le (by norm_num) h1]
    norm_num
  · rw [← hmid]
    exact strictMonoOn_smoothStep (by norm_num) ⟨h1.le, by linarith⟩
      ⟨by norm_num, by norm_num⟩ h

/-- The smooth step between `1 / 3` and `2 / 3` is greater than `1 / 2` after `1 / 2`. -/
theorem half_lt_smoothStep_third {s : ℝ} (h : 1 / 2 < s) :
    1 / 2 < smoothStep (1 / 3) (2 / 3) s := by
  have h1 := smoothStep_third_lt_half (s := 1 - s) (by linarith)
  rw [smoothStep_third_one_sub] at h1
  linarith

/-- Up to the parameter `1 / 3` the height profile of an arc is the parameter. -/
theorem arcHeight_of_le {s : ℝ} (h : s ≤ 1 / 3) : arcHeight s = s := by
  rw [arcHeight, smoothStep_of_le (by norm_num) h]
  ring

/-- From the parameter `2 / 3` on the height profile of an arc is one minus the parameter. -/
theorem arcHeight_of_ge {s : ℝ} (h : 2 / 3 ≤ s) : arcHeight s = 1 - s := by
  rw [arcHeight, smoothStep_of_ge (by norm_num) h]
  ring

/-- The height profile of an arc is symmetric about the middle. -/
theorem arcHeight_one_sub (s : ℝ) : arcHeight (1 - s) = arcHeight s := by
  rw [arcHeight, arcHeight, smoothStep_third_one_sub]
  ring

/-- The height profile of an arc takes the value `1 / 2` at the middle. -/
theorem arcHeight_half : arcHeight (1 / 2) = 1 / 2 := by
  rw [arcHeight]
  norm_num

/-- The height profile of an arc is strictly increasing up to the middle. -/
theorem arcHeight_lt {s s' : ℝ} (h : s < s') (h' : s' ≤ 1 / 2) : arcHeight s < arcHeight s' := by
  have hmono := monotone_smoothStep (a := 1 / 3) (b := 2 / 3) (by norm_num) h.le
  have key : arcHeight s' - arcHeight s = (s' - s) * (1 - 2 * smoothStep (1 / 3) (2 / 3) s') +
      (1 - 2 * s) * (smoothStep (1 / 3) (2 / 3) s' - smoothStep (1 / 3) (2 / 3) s) := by
    rw [arcHeight, arcHeight]
    ring
  have hs : smoothStep (1 / 3) (2 / 3) s < 1 / 2 := smoothStep_third_lt_half (by linarith)
  rcases h'.eq_or_lt with h1 | h1
  · subst h1
    have hmid := smoothStep_half (a := 1 / 3) (b := 2 / 3) (by norm_num) (by norm_num)
    rw [hmid] at key
    have : 0 < (1 - 2 * s) * (1 / 2 - smoothStep (1 / 3) (2 / 3) s) :=
      mul_pos (by linarith) (by linarith)
    linarith
  · have hs' : smoothStep (1 / 3) (2 / 3) s' < 1 / 2 := smoothStep_third_lt_half h1
    have h2 : 0 < (s' - s) * (1 - 2 * smoothStep (1 / 3) (2 / 3) s') :=
      mul_pos (by linarith) (by linarith)
    have h3 : 0 ≤ (1 - 2 * s) * (smoothStep (1 / 3) (2 / 3) s' - smoothStep (1 / 3) (2 / 3) s) :=
      mul_nonneg (by linarith) (by linarith)
    linarith

/-- Two parameters at which the height profile of an arc takes the same value are equal or
symmetric about the middle. -/
theorem eq_or_eq_one_sub_of_arcHeight_eq {s s' : ℝ} (h : arcHeight s = arcHeight s') :
    s' = s ∨ s' = 1 - s := by
  have key : ∀ {a b : ℝ}, a ≤ 1 / 2 → b ≤ 1 / 2 → arcHeight a = arcHeight b → a = b := by
    intro a b ha hb hab
    rcases lt_trichotomy a b with h1 | h1 | h1
    · exact absurd hab (arcHeight_lt h1 hb).ne
    · exact h1
    · exact absurd hab (arcHeight_lt h1 ha).ne'
  rcases le_total s (1 / 2) with hs | hs <;> rcases le_total s' (1 / 2) with hs' | hs'
  · exact Or.inl (key hs hs' h).symm
  · right
    have := key hs (by linarith : 1 - s' ≤ 1 / 2) (by rw [arcHeight_one_sub]; exact h)
    linarith
  · right
    have := key (by linarith : 1 - s ≤ 1 / 2) hs' (by rw [arcHeight_one_sub]; exact h)
    linarith
  · left
    have := key (by linarith : 1 - s ≤ 1 / 2) (by linarith : 1 - s' ≤ 1 / 2)
      (by rw [arcHeight_one_sub, arcHeight_one_sub]; exact h)
    linarith

/-- The height profile of an arc is at most `1 / 2`. -/
theorem arcHeight_le_half (s : ℝ) : arcHeight s ≤ 1 / 2 := by
  rcases le_total s (1 / 2) with hs | hs
  · rcases hs.eq_or_lt with h | h
    · rw [h, arcHeight_half]
    · rw [← arcHeight_half]
      exact (arcHeight_lt h le_rfl).le
  · rcases hs.eq_or_lt with h | h
    · rw [← h, arcHeight_half]
    · rw [← arcHeight_one_sub, ← arcHeight_half]
      exact (arcHeight_lt (by linarith : 1 - s < 1 / 2) le_rfl).le

/-- The height profile of an arc is positive strictly between the ends. -/
theorem arcHeight_pos {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : 0 < arcHeight s := by
  have h0 : arcHeight 0 = 0 := arcHeight_of_le (by norm_num)
  rcases le_total s (1 / 2) with h | h
  · rw [← h0]
    exact arcHeight_lt hs.1 h
  · rw [← arcHeight_one_sub, ← h0]
    exact arcHeight_lt (by linarith [hs.2]) (by linarith)

/-- The height profile of an arc is not negative between the ends. -/
theorem arcHeight_nonneg {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 ≤ arcHeight s := by
  rcases hs.1.eq_or_lt with h | h
  · rw [← h, arcHeight_of_le (by norm_num)]
  · rcases hs.2.eq_or_lt with h' | h'
    · rw [h', arcHeight_of_ge (by norm_num)]
      norm_num
    · exact (arcHeight_pos ⟨h, h'⟩).le

/-- The height profile of an arc is smooth. -/
theorem contDiff_arcHeight : ContDiff ℝ ∞ arcHeight := by
  unfold arcHeight
  exact contDiff_id.sub (((contDiff_const.mul contDiff_id).sub contDiff_const).mul
    (contDiff_smoothStep _ _))

/-- The derivative of the height profile of an arc. -/
theorem hasDerivAt_arcHeight (s : ℝ) :
    HasDerivAt arcHeight (1 - 2 * smoothStep (1 / 3) (2 / 3) s -
      (2 * s - 1) * deriv (smoothStep (1 / 3) (2 / 3)) s) s := by
  have hS := ((contDiff_smoothStep (1 / 3) (2 / 3)).differentiable
    (by simp)).differentiableAt.hasDerivAt (x := s)
  have h1 : HasDerivAt (fun s : ℝ => 2 * s - 1) 2 s := by
    simpa using ((hasDerivAt_id s).const_mul 2).sub_const 1
  have h := (hasDerivAt_id s).sub (h1.mul hS)
  exact h.congr_deriv (by ring)

/-- Before the parameter `1 / 3` the height profile of an arc has the derivative `1`. -/
theorem deriv_arcHeight_of_lt {s : ℝ} (h : s < 1 / 3) : deriv arcHeight s = 1 := by
  rw [(hasDerivAt_arcHeight s).deriv, smoothStep_of_le (by norm_num) h.le,
    deriv_smoothStep_of_lt (by norm_num) h]
  ring

/-- After the parameter `2 / 3` the height profile of an arc has the derivative `-1`. -/
theorem deriv_arcHeight_of_gt {s : ℝ} (h : 2 / 3 < s) : deriv arcHeight s = -1 := by
  rw [(hasDerivAt_arcHeight s).deriv, smoothStep_of_ge (by norm_num) h.le,
    deriv_smoothStep_of_gt (by norm_num) h]
  ring

/-- The derivative of the height profile of an arc is positive before the middle. -/
theorem deriv_arcHeight_pos {s : ℝ} (h : s < 1 / 2) : 0 < deriv arcHeight s := by
  rw [(hasDerivAt_arcHeight s).deriv]
  have h1 := smoothStep_third_lt_half h
  have h2 := deriv_smoothStep_nonneg (a := 1 / 3) (b := 2 / 3) (by norm_num) s
  nlinarith

/-- The derivative of the height profile of an arc is negative after the middle. -/
theorem deriv_arcHeight_neg {s : ℝ} (h : 1 / 2 < s) : deriv arcHeight s < 0 := by
  rw [(hasDerivAt_arcHeight s).deriv]
  have h1 := half_lt_smoothStep_third h
  have h2 := deriv_smoothStep_nonneg (a := 1 / 3) (b := 2 / 3) (by norm_num) s
  nlinarith

/-- The derivative of the height profile of an arc vanishes at the middle. -/
theorem deriv_arcHeight_half : deriv arcHeight (1 / 2) = 0 := by
  rw [(hasDerivAt_arcHeight (1 / 2)).deriv,
    smoothStep_half (a := 1 / 3) (b := 2 / 3) (by norm_num) (by norm_num)]
  norm_num

/-- The profile of the middle of an arc vanishes up to the parameter `1 / 6`. -/
theorem arcBump_of_le {s : ℝ} (h : s ≤ 1 / 6) : arcBump s = 0 := by
  rw [arcBump, smoothStep_of_le (by norm_num) h, smoothStep_of_le (by norm_num) (by linarith),
    sub_zero]

/-- The profile of the middle of an arc vanishes from the parameter `5 / 6` on. -/
theorem arcBump_of_ge {s : ℝ} (h : 5 / 6 ≤ s) : arcBump s = 0 := by
  rw [arcBump, smoothStep_of_ge (by norm_num) (by linarith), smoothStep_of_ge (by norm_num) h,
    sub_self]

/-- The profile of the middle of an arc is `1` between the parameters `1 / 3` and `2 / 3`. -/
theorem arcBump_of_mem {s : ℝ} (h : s ∈ Icc (1 / 3 : ℝ) (2 / 3)) : arcBump s = 1 := by
  rw [arcBump, smoothStep_of_ge (by norm_num) h.1, smoothStep_of_le (by norm_num) h.2,
    sub_zero]

/-- The profile of the middle of an arc is not negative. -/
theorem arcBump_nonneg (s : ℝ) : 0 ≤ arcBump s := by
  rw [arcBump]
  rcases le_total s (2 / 3) with h | h
  · rw [smoothStep_of_le (by norm_num) h]
    linarith [smoothStep_nonneg (1 / 6) (1 / 3) s]
  · rw [smoothStep_of_ge (by norm_num) (by linarith : (1 : ℝ) / 3 ≤ s)]
    linarith [smoothStep_le_one (2 / 3) (5 / 6) s]

/-- The profile of the middle of an arc is at most `1`. -/
theorem arcBump_le_one (s : ℝ) : arcBump s ≤ 1 := by
  rw [arcBump]
  linarith [smoothStep_le_one (1 / 6) (1 / 3) s, smoothStep_nonneg (2 / 3) (5 / 6) s]

/-- The profile of the middle of an arc is smooth. -/
theorem contDiff_arcBump : ContDiff ℝ ∞ arcBump :=
  (contDiff_smoothStep _ _).sub (contDiff_smoothStep _ _)

/-- The derivative of the profile of the middle of an arc vanishes at the parameter `1 / 2`. -/
theorem deriv_arcBump_half : deriv arcBump (1 / 2) = 0 := by
  have hev : arcBump =ᶠ[𝓝 (1 / 2 : ℝ)] fun _ => 1 := by
    filter_upwards [Icc_mem_nhds (by norm_num : (1 / 3 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 2 / 3)] with s hs
    exact arcBump_of_mem hs
  rw [hev.deriv_eq, deriv_const]

/-- The arc starts over `(x, y / 2)`, on the face of its ends. -/
theorem arc_start (top : Bool) (c : ℝ) (p : ℝ × ℝ) :
    arc top c p 0 = (p.1, p.2 / 2, level top) := by
  rw [arc, smoothStep_of_le (by norm_num) (by norm_num), arcBump_of_le (by norm_num),
    arcHeight_of_le (by norm_num)]
  norm_num

/-- The arc ends over `(x, (1 + y) / 2)`, on the face of its ends. -/
theorem arc_finish (top : Bool) (c : ℝ) (p : ℝ × ℝ) :
    arc top c p 1 = (p.1, (1 + p.2) / 2, level top) := by
  rw [arc, smoothStep_of_ge (by norm_num) (by norm_num), arcBump_of_ge (by norm_num),
    arcHeight_of_ge (by norm_num)]
  refine Prod.ext (by simp) (Prod.ext ?_ ?_)
  · simp only []
    ring
  · simp

/-- Between its ends, the arc over a point of the open square, pushed by a number that is not
negative and keeps it inside the cube, lies in the open cube. -/
theorem arc_mem_openCube_of_mem_Ioo (top : Bool) {c : ℝ} (hc : 0 ≤ c) {p : ℝ × ℝ}
    (hp : p ∈ openSquare) (hlt : p.1 + c * p.2 < 1) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    arc top c p s ∈ openCube := by
  simp only [openSquare, mem_prod, mem_Ioo] at hp
  have h0 := smoothStep_nonneg (1 / 3) (2 / 3) s
  have h1 := smoothStep_le_one (1 / 3) (2 / 3) s
  have hb0 := arcBump_nonneg s
  have hb1 := arcBump_le_one s
  have hq : 0 < arcHeight s := arcHeight_pos hs
  have hq' : arcHeight s ≤ 1 / 2 := arcHeight_le_half s
  have hcp : 0 ≤ c * p.2 := mul_nonneg hc hp.2.1.le
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · show 0 < p.1 + c * p.2 * arcBump s
    nlinarith [mul_nonneg hcp hb0, hp.1.1]
  · show p.1 + c * p.2 * arcBump s < 1
    nlinarith [mul_le_mul_of_nonneg_left hb1 hcp]
  · show 0 < p.2 / 2 + smoothStep (1 / 3) (2 / 3) s / 2
    linarith [hp.2.1]
  · show p.2 / 2 + smoothStep (1 / 3) (2 / 3) s / 2 < 1
    linarith [hp.2.2]
  · show level top - outward top * arcHeight s ∈ Ioo (0 : ℝ) 1
    cases top
    · simp only [level, outward, Bool.false_eq_true, if_false, mem_Ioo]
      constructor <;> linarith
    · simp only [level, outward, if_true, mem_Ioo]
      constructor <;> linarith

/-- The arc is smooth. -/
theorem contDiff_arc (top : Bool) (c : ℝ) (p : ℝ × ℝ) : ContDiff ℝ ∞ (arc top c p) := by
  unfold arc
  refine ContDiff.prodMk ?_ (ContDiff.prodMk ?_ ?_)
  · exact contDiff_const.add (contDiff_const.mul contDiff_arcBump)
  · exact contDiff_const.add ((contDiff_smoothStep _ _).div_const _)
  · exact contDiff_const.sub (contDiff_const.mul contDiff_arcHeight)

/-- The velocity of the arc. -/
theorem hasDerivAt_arc (top : Bool) (c : ℝ) (p : ℝ × ℝ) (s : ℝ) :
    HasDerivAt (arc top c p)
      (c * p.2 * deriv arcBump s, deriv (smoothStep (1 / 3) (2 / 3)) s / 2,
        -(outward top * deriv arcHeight s)) s := by
  have h0 : HasDerivAt (fun s : ℝ => p.1 + c * p.2 * arcBump s) (c * p.2 * deriv arcBump s) s := by
    have h := (contDiff_arcBump.differentiable (by simp)).differentiableAt.hasDerivAt (x := s)
    exact (h.const_mul (c * p.2)).const_add p.1
  have h1 : HasDerivAt (fun s : ℝ => p.2 / 2 + smoothStep (1 / 3) (2 / 3) s / 2)
      (deriv (smoothStep (1 / 3) (2 / 3)) s / 2) s := by
    have h := ((contDiff_smoothStep (1 / 3) (2 / 3)).differentiable
      (by simp)).differentiableAt.hasDerivAt (x := s)
    exact (h.div_const 2).const_add (p.2 / 2)
  have h2 : HasDerivAt (fun s : ℝ => level top - outward top * arcHeight s)
      (-(outward top * deriv arcHeight s)) s := by
    have ha : HasDerivAt arcHeight (deriv arcHeight s) s :=
      (contDiff_arcHeight.differentiable (by simp)).differentiableAt.hasDerivAt
    exact (ha.const_mul (outward top)).const_sub (level top)
  exact h0.prodMk (h1.prodMk h2)

/-- If two arcs with the same push meet, at parameters `s` and `s'`, then the two parameters
are equal or add up to `1`. -/
theorem arc_parameters_of_eq {top : Bool} {c : ℝ} {p q : ℝ × ℝ} {s s' : ℝ}
    (h : arc top c p s = arc top c q s') : s' = s ∨ s' = 1 - s := by
  have ht : arcHeight s = arcHeight s' := by
    have := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) h
    simp only [arc] at this
    have ho : outward top ≠ 0 := by cases top <;> simp [outward]
    have h3 : outward top * arcHeight s = outward top * arcHeight s' := by linarith
    exact mul_left_cancel₀ ho h3
  exact eq_or_eq_one_sub_of_arcHeight_eq ht

/-- The smooth step between `1 / 3` and `2 / 3` takes different values at two parameters on
different sides of `1 / 2`. -/
theorem smoothStep_third_ne {lo hi : ℝ} (hlo : lo < 1 / 2) (hhi : 1 / 2 < hi) :
    smoothStep (1 / 3) (2 / 3) lo ≠ smoothStep (1 / 3) (2 / 3) hi := by
  intro he
  have hmono := monotone_smoothStep (a := 1 / 3) (b := 2 / 3) (by norm_num)
  have hev : smoothStep (1 / 3) (2 / 3) =ᶠ[𝓝 (1 / 2 : ℝ)]
      fun _ => smoothStep (1 / 3) (2 / 3) lo := by
    filter_upwards [Ioo_mem_nhds hlo hhi] with x hx
    exact le_antisymm (he ▸ hmono hx.2.le) (hmono hx.1.le)
  have hd := hev.deriv_eq
  rw [deriv_const] at hd
  have hpos := deriv_smoothStep_midpoint_pos (a := 1 / 3) (b := 2 / 3) (by norm_num)
  norm_num at hpos
  linarith

/-- The arc is injective on `[0, 1]`. -/
theorem arc_injOn (top : Bool) (c : ℝ) (p : ℝ × ℝ) : InjOn (arc top c p) (Icc (0 : ℝ) 1) := by
  intro s hs s' hs' h
  have hy : smoothStep (1 / 3) (2 / 3) s = smoothStep (1 / 3) (2 / 3) s' := by
    have := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) h
    simp only [arc] at this
    linarith
  by_contra hne
  have hsum : s' = 1 - s := by
    rcases arc_parameters_of_eq h with h1 | h1
    · exact absurd h1.symm hne
    · exact h1
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact smoothStep_third_ne (by linarith) (by linarith) hy
  · exact smoothStep_third_ne (by linarith) (by linarith) hy.symm

/-- If the arcs over two points of the open square, with the same push `c`, meet, then the
two points have the same number `x + c * y`. -/
theorem arc_push_eq_of_eq {top : Bool} {c : ℝ} {p q : ℝ × ℝ} (hp : p ∈ openSquare)
    (hq : q ∈ openSquare) {s s' : ℝ} (h : arc top c p s = arc top c q s') :
    p.1 + c * p.2 = q.1 + c * q.2 := by
  simp only [openSquare, mem_prod, mem_Ioo] at hp hq
  have hx : p.1 + c * p.2 * arcBump s = q.1 + c * q.2 * arcBump s' :=
    congrArg (fun q : ℝ × ℝ × ℝ => q.1) h
  have hy : p.2 / 2 + smoothStep (1 / 3) (2 / 3) s / 2 =
      q.2 / 2 + smoothStep (1 / 3) (2 / 3) s' / 2 :=
    congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) h
  rcases arc_parameters_of_eq h with rfl | rfl
  · have e : p.2 = q.2 := by linarith
    rw [e] at hx ⊢
    linarith
  · have hsym := smoothStep_one_sub (a := 1 / 3) (b := 2 / 3) (by norm_num) s
    norm_num at hsym
    rw [hsym] at hy
    have hσ : smoothStep (1 / 3) (2 / 3) s = (q.2 - p.2 + 1) / 2 := by linarith
    have hs1 : 1 / 3 < s := by
      by_contra hle
      rw [smoothStep_of_le (by norm_num) (not_lt.1 hle)] at hσ
      linarith
    have hs2 : s < 2 / 3 := by
      by_contra hle
      rw [smoothStep_of_ge (by norm_num) (not_lt.1 hle)] at hσ
      linarith
    rw [arcBump_of_mem ⟨hs1.le, hs2.le⟩, arcBump_of_mem ⟨by linarith, by linarith⟩] at hx
    linarith

/-- Near its start the framing of an arc is the framing of its point, moved into a half of the
square. -/
theorem arcFraming_of_le (v : ℝ × ℝ) {s : ℝ} (h : s ≤ 1 / 6) :
    arcFraming v s = (v.1, v.2 / 2, 0) := by
  rw [arcFraming, arcBump_of_le h]
  simp

/-- Near its end the framing of an arc is the framing of its point, moved into a half of the
square. -/
theorem arcFraming_of_ge (v : ℝ × ℝ) {s : ℝ} (h : 5 / 6 ≤ s) :
    arcFraming v s = (v.1, v.2 / 2, 0) := by
  rw [arcFraming, arcBump_of_ge h]
  simp

/-- In the middle the framing of an arc is the first coordinate direction or its opposite. -/
theorem arcFraming_of_mem (v : ℝ × ℝ) {s : ℝ} (h : s ∈ Icc (1 / 3 : ℝ) (2 / 3)) :
    arcFraming v s = (if 0 ≤ v.1 then 1 else -1, 0, 0) := by
  rw [arcFraming, arcBump_of_mem h]
  simp

/-- The framing of the arc of a point framed by the first coordinate direction is the first
coordinate direction. -/
theorem arcFraming_one_zero (s : ℝ) : arcFraming (1, 0) s = (1, 0, 0) := by
  rw [arcFraming]
  simp

/-- The framing of an arc is smooth. -/
theorem contDiff_arcFraming (v : ℝ × ℝ) : ContDiff ℝ ∞ (arcFraming v) := by
  unfold arcFraming
  refine ContDiff.prodMk ?_ (ContDiff.prodMk ?_ contDiff_const)
  · exact ((contDiff_const.sub contDiff_arcBump).mul contDiff_const).add
      (contDiff_arcBump.mul contDiff_const)
  · exact (contDiff_const.sub contDiff_arcBump).mul contDiff_const

/-- The framing of the arc of a point with a framing vector that is not zero never vanishes. -/
theorem arcFraming_ne_zero {v : ℝ × ℝ} (hv : v ≠ 0) (s : ℝ) : arcFraming v s ≠ 0 := by
  intro h
  have hb0 := arcBump_nonneg s
  have hb1 := arcBump_le_one s
  have h1 : (1 - arcBump s) * v.1 + arcBump s * (if 0 ≤ v.1 then 1 else -1) = 0 :=
    congrArg (fun q : ℝ × ℝ × ℝ => q.1) h
  have h2 : (1 - arcBump s) * (v.2 / 2) = 0 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) h
  by_cases hβ : arcBump s = 1
  · rw [hβ] at h1
    split_ifs at h1 <;> norm_num at h1
  · have hlt : 0 < 1 - arcBump s := by
      rcases lt_or_eq_of_le hb1 with h3 | h3
      · linarith
      · exact absurd h3 hβ
    have hv2 : v.2 = 0 := by
      rcases mul_eq_zero.1 h2 with h3 | h3
      · linarith
      · linarith
    have hv1 : v.1 ≠ 0 := fun h0 => hv (Prod.ext h0 hv2)
    split_ifs at h1 with hpos
    · have : 0 < v.1 := lt_of_le_of_ne hpos (Ne.symm hv1)
      nlinarith [mul_pos hlt this]
    · have : v.1 < 0 := not_le.1 hpos
      nlinarith [mul_pos hlt (neg_pos.2 this)]

/-- The framing of an arc is nowhere tangent to the arc. -/
theorem linearIndependent_deriv_arc_arcFraming (top : Bool) (c : ℝ) (p : ℝ × ℝ) {v : ℝ × ℝ}
    (hv : v ≠ 0) (s : ℝ) :
    LinearIndependent ℝ ![deriv (arc top c p) s, arcFraming v s] := by
  rw [LinearIndependent.pair_iff]
  intro a b h
  rw [(hasDerivAt_arc top c p s).deriv] at h
  have h3 : a * -(outward top * deriv arcHeight s) = 0 := by
    have := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) h
    simpa [arcFraming] using this
  have ho : outward top ≠ 0 := by cases top <;> simp [outward]
  by_cases hs : s = 1 / 2
  · subst hs
    have h2 : a * (deriv (smoothStep (1 / 3) (2 / 3)) (1 / 2) / 2) = 0 := by
      have := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) h
      rw [arcFraming_of_mem v ⟨by norm_num, by norm_num⟩] at this
      simpa using this
    have hpos := deriv_smoothStep_midpoint_pos (a := 1 / 3) (b := 2 / 3) (by norm_num)
    norm_num at hpos
    have ha : a = 0 := by
      rcases mul_eq_zero.1 h2 with h4 | h4
      · exact h4
      · linarith
    subst ha
    refine ⟨rfl, ?_⟩
    have h1 := congrArg (fun q : ℝ × ℝ × ℝ => q.1) h
    rw [arcFraming_of_mem v ⟨by norm_num, by norm_num⟩] at h1
    simp only [zero_smul, zero_add, Prod.smul_mk, smul_eq_mul, Prod.fst_zero] at h1
    split_ifs at h1 <;> simpa using h1
  · have ha : a = 0 := by
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact h4
      · exfalso
        rcases mul_eq_zero.1 (neg_eq_zero.1 h4) with h5 | h5
        · exact ho h5
        · rcases lt_or_gt_of_ne hs with h6 | h6
          · exact (deriv_arcHeight_pos h6).ne' h5
          · exact (deriv_arcHeight_neg h6).ne h5
    subst ha
    refine ⟨rfl, ?_⟩
    rw [zero_smul, zero_add] at h
    rcases smul_eq_zero.1 h with h4 | h4
    · exact h4
    · exact absurd h4 (arcFraming_ne_zero hv s)

variable {C : Type u}

/-- The points of a tensor product: the points of the first object with second coordinate and
second framing component halved, and the points of the second object treated in the same way
and moved into the half `y > 1 / 2`. -/
theorem Boundary.mem_tensor_pts_iff (A B : Boundary C) (z : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) :
    z ∈ (A.tensor B).pts ↔
      (∃ a ∈ A.pts, z = ((a.1.1, a.1.2 / 2), (a.2.1.1, a.2.1.2 / 2), a.2.2)) ∨
        ∃ b ∈ B.pts, z = ((b.1.1, (1 + b.1.2) / 2), (b.2.1.1, b.2.1.2 / 2), b.2.2) := by
  have hl : ∀ a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool, Boundary.movePt Block.lHalf a =
      ((a.1.1, a.1.2 / 2), (a.2.1.1, a.2.1.2 / 2), a.2.2) := by
    intro a
    rw [Boundary.movePt, Block.lHalf, Block.app_rect, Block.lin_rect]
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) rfl)
    · simp
    · simp only []
      ring
    · simp
    · simp only []
      ring
  have hr : ∀ a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool, Boundary.movePt Block.rHalf a =
      ((a.1.1, (1 + a.1.2) / 2), (a.2.1.1, a.2.1.2 / 2), a.2.2) := by
    intro a
    rw [Boundary.movePt, Block.rHalf, Block.app_rect, Block.lin_rect]
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) rfl)
    · simp
    · simp only []
      ring
    · simp
    · simp only []
      ring
  simp only [Boundary.tensor, mem_union, mem_image, hl, hr]
  constructor
  · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
    · exact Or.inl ⟨a, ha, rfl⟩
    · exact Or.inr ⟨b, hb, rfl⟩
  · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
    · exact Or.inl ⟨a, ha, rfl⟩
    · exact Or.inr ⟨b, hb, rfl⟩

/-- The dual of an object with one point is the object with the same point directed the other
way. -/
theorem Boundary.dual_point_eq (p : ℝ × ℝ) (hp : p ∈ openSquare) (X : C) (d : Bool) :
    (Boundary.point p hp X d).dual = Boundary.point p hp X (!d) := by
  apply Boundary.eq_of_pts_eq
  simp [Boundary.dual, Boundary.point]

/-- The points of the tensor product of two objects with one point each, over the same
position. -/
theorem Boundary.point_tensor_point_pts (p : ℝ × ℝ) (hp : p ∈ openSquare) (X : C)
    (d d' : Bool) :
    ((Boundary.point p hp X d).tensor (Boundary.point p hp X d')).pts =
      {((p.1, p.2 / 2), (1, 0), X, d), ((p.1, (1 + p.2) / 2), (1, 0), X, d')} := by
  ext z
  rw [Boundary.mem_tensor_pts_iff]
  simp only [Boundary.point, mem_singleton_iff, exists_eq_left, mem_insert_iff, zero_div]

/-- Every object has an admissible push for its arcs. -/
theorem Boundary.exists_isPush (A : Boundary C) : ∃ c, A.IsPush c := by
  -- a positive number below all the gaps `1 - x` and `x' - x`
  have key : ∀ S : Set ℝ, S.Finite → (∀ r ∈ S, 0 < r) → ∃ δ > 0, ∀ r ∈ S, δ ≤ r := by
    intro S hS
    refine Set.Finite.induction_on
      (motive := fun S _ => (∀ r ∈ S, 0 < r) → ∃ δ > 0, ∀ r ∈ S, δ ≤ r) S hS ?_ ?_
    · intro _
      exact ⟨1, one_pos, fun r hr => absurd hr (notMem_empty r)⟩
    · intro a S _ _ ih hpos
      obtain ⟨δ, hδ, hle⟩ := ih fun r hr => hpos r (mem_insert_of_mem a hr)
      refine ⟨min δ a, lt_min hδ (hpos a (mem_insert a S)), fun r hr => ?_⟩
      rcases mem_insert_iff.1 hr with rfl | hr
      · exact min_le_right _ _
      · exact le_trans (min_le_left _ _) (hle r hr)
  have hfin : ((fun a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool => 1 - a.1.1) '' A.pts ∪
      (fun ab : ((ℝ × ℝ) × (ℝ × ℝ) × C × Bool) × ((ℝ × ℝ) × (ℝ × ℝ) × C × Bool) =>
        |ab.2.1.1 - ab.1.1.1|) '' ((A.pts ×ˢ A.pts) ∩ {ab | ab.1.1.1 ≠ ab.2.1.1})).Finite :=
    (A.finite.image _).union (((A.finite.prod A.finite).inter_of_left _).image _)
  obtain ⟨δ, hδ, hle⟩ := key _ hfin (by
    rintro r (⟨a, ha, rfl⟩ | ⟨ab, ⟨-, hne⟩, rfl⟩)
    · have := A.mem_openSquare a ha
      simp only [openSquare, mem_prod, mem_Ioo] at this
      linarith [this.1.2]
    · exact abs_pos.2 (sub_ne_zero.2 (Ne.symm hne)))
  have hy : ∀ a ∈ A.pts, 0 < a.1.2 ∧ a.1.2 < 1 := by
    intro a ha
    have := A.mem_openSquare a ha
    simp only [openSquare, mem_prod, mem_Ioo] at this
    exact this.2
  refine ⟨δ / 2, by positivity, fun a ha => ?_, fun a ha b hb hab => ?_⟩
  · have h1 : δ ≤ 1 - a.1.1 := hle _ (Or.inl ⟨a, ha, rfl⟩)
    nlinarith [(hy a ha).1, (hy a ha).2]
  · rcases hab with hlt | ⟨he, hlt⟩
    · have h1 : δ ≤ |b.1.1 - a.1.1| :=
        hle _ (Or.inr ⟨(a, b), ⟨⟨ha, hb⟩, hlt.ne⟩, rfl⟩)
      rw [abs_of_pos (by linarith)] at h1
      nlinarith [(hy a ha).1, (hy a ha).2, (hy b hb).1, (hy b hb).2]
    · rw [he]
      nlinarith [(hy a ha).1, (hy b hb).1]

/-- An admissible push gives different numbers `x + c * y` to different points. -/
theorem Boundary.IsPush.injOn {A : Boundary C} {c : ℝ} (hc : A.IsPush c)
    {a b : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (ha : a ∈ A.pts) (hb : b ∈ A.pts)
    (h : a.1.1 + c * a.1.2 = b.1.1 + c * b.1.2) : a = b := by
  by_contra hne
  have hpos : a.1 ≠ b.1 := fun h' => hne (A.position_injective a ha b hb h')
  have hlex : (a.1.1 < b.1.1 ∨ a.1.1 = b.1.1 ∧ a.1.2 < b.1.2) ∨
      (b.1.1 < a.1.1 ∨ b.1.1 = a.1.1 ∧ b.1.2 < a.1.2) := by
    rcases lt_trichotomy a.1.1 b.1.1 with h1 | h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases lt_trichotomy a.1.2 b.1.2 with h2 | h2 | h2
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact absurd (Prod.ext h1 h2) hpos
      · exact Or.inr (Or.inr ⟨h1.symm, h2⟩)
    · exact Or.inr (Or.inl h1)
  rcases hlex with h1 | h1
  · exact absurd h (hc.2.2 a ha b hb h1).ne
  · exact absurd h.symm (hc.2.2 b hb a ha h1).ne

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The diagram of finitely many arcs with both ends on the face `top`, pushed by `c`: the
`i`-th ribbon has colour `X i`, runs along `arc top c (p i)`, is framed by `arcFraming (v i)`
and is directed against the arc when `d i` is `+`. The object on the face `top` consists of the
ends of the arcs and the other object is empty. -/
def arcsDiagram (top : Bool) {c : ℝ} (hc : 0 ≤ c) {n : ℕ} (p v : Fin n → ℝ × ℝ)
    (hp : ∀ i, p i ∈ openSquare) (hv : ∀ i, v i ≠ 0) (hlt : ∀ i, (p i).1 + c * (p i).2 < 1)
    (hx : ∀ i j, (p i).1 + c * (p i).2 = (p j).1 + c * (p j).2 → i = j) (X : Fin n → C)
    (d : Fin n → Bool) (A B : Boundary C) (hfar : (if top then A else B).pts = ∅)
    (hnear : (if top then B else A).pts = ⋃ i,
      {(((p i).1, (p i).2 / 2), ((v i).1, (v i).2 / 2), X i, d i == top),
        (((p i).1, (1 + (p i).2) / 2), ((v i).1, (v i).2 / 2), X i, !d i == top)}) :
    Diagram A B where
  graph := strands n (fun i => !d i)
  colouring := { ribbon := X, coupon := fun c => c.elim0 }
  strand := fun i => arc top c (p i)
  framing := fun i => arcFraming (v i)
  plaque := fun c => c.elim0
  boundary_covered := by
    intro top' a ha
    have hcase : top' = top := by
      by_contra hne
      have : (if top' then B else A).pts = ∅ := by
        cases top <;> cases top' <;> simp_all
      rw [this] at ha
      exact ha
    subst hcase
    rw [hnear, mem_iUnion] at ha
    obtain ⟨i, rfl | rfl⟩ := ha
    · exact ⟨(i, false), strands_isFree _ _ _, by simp [level, arc_start]⟩
    · exact ⟨(i, true), strands_isFree _ _ _, by simp [level, arc_finish]⟩
  plaque_upward := fun c => c.elim0
  strand_contDiff := fun i => contDiff_arc top c (p i)
  framing_contDiff := fun i => contDiff_arcFraming (v i)
  plaque_contDiff := fun c => c.elim0
  framing_independent := fun r s _ => linearIndependent_deriv_arc_arcFraming top c (p r) (hv r) s
  plaque_immersion := fun c => c.elim0
  annular_periodic := fun r h => by cases h
  strand_injective := by
    intro r r' s s' hs hs' h
    have hr : r = r' := hx r r' (arc_push_eq_of_eq (hp r) (hp r') h)
    subst hr
    exact ⟨rfl, Or.inl (arc_injOn top c (p r) hs hs' h)⟩
  plaque_injective := fun c => c.elim0
  strand_plaque := fun _ c => c.elim0
  legs_attached := fun c => c.elim0
  strand_mem_openCube := by
    intro r s hs hfree
    have h0 : s ≠ 0 := by simpa [level] using hfree false (strands_isFree _ _ _)
    have h1 : s ≠ 1 := by simpa [level] using hfree true (strands_isFree _ _ _)
    exact arc_mem_openCube_of_mem_Ioo top hc (hp r) (hlt r)
      ⟨lt_of_le_of_ne hs.1 (Ne.symm h0), lt_of_le_of_ne hs.2 h1⟩
  plaque_mem_openCube := fun c => c.elim0
  free_end := by
    rintro ⟨r, e⟩ -
    have hnear' : ∀ a, a ∈ ({(((p r).1, (p r).2 / 2), ((v r).1, (v r).2 / 2), X r, d r == top),
        (((p r).1, (1 + (p r).2) / 2), ((v r).1, (v r).2 / 2), X r, !d r == top)} :
          Set ((ℝ × ℝ) × (ℝ × ℝ) × C × Bool)) → a ∈ (if top then B else A).pts := by
      intro a ha
      rw [hnear]
      exact mem_iUnion.2 ⟨r, ha⟩
    refine ⟨top, ?_⟩
    cases e
    · refine ⟨_, hnear' _ (Or.inl rfl), rfl, ?_, ?_, ?_, ?_⟩
      · show (d r == top) = ((false == !d r) == top)
        cases d r <;> cases top <;> rfl
      · simp [level, arc_start]
      · exact arcFraming_of_le (v r) (by norm_num [level])
      · have : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] (0 : ℝ), s < 1 / 6 :=
          nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
        have hl : level false = 0 := rfl
        rw [hl]
        filter_upwards [this] with s hs
        refine ⟨?_, ?_, ?_⟩
        · show (p r).1 + c * (p r).2 * arcBump s = (p r).1
          rw [arcBump_of_le hs.le]
          ring
        · show (p r).2 / 2 + smoothStep (1 / 3) (2 / 3) s / 2 = (p r).2 / 2
          rw [smoothStep_of_le (by norm_num) (by linarith)]
          ring
        · show arcFraming (v r) s = arcFraming (v r) 0
          rw [arcFraming_of_le (v r) hs.le, arcFraming_of_le (v r) (by norm_num)]
    · refine ⟨_, hnear' _ (Or.inr rfl), rfl, ?_, ?_, ?_, ?_⟩
      · show (!d r == top) = ((true == !d r) == top)
        cases d r <;> cases top <;> rfl
      · simp [level, arc_finish]
      · exact arcFraming_of_ge (v r) (by norm_num [level])
      · have : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] (1 : ℝ), 5 / 6 < s :=
          nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num))
        have hl : level true = 1 := rfl
        rw [hl]
        filter_upwards [this] with s hs
        refine ⟨?_, ?_, ?_⟩
        · show (p r).1 + c * (p r).2 * arcBump s = (p r).1
          rw [arcBump_of_ge hs.le]
          ring
        · show (p r).2 / 2 + smoothStep (1 / 3) (2 / 3) s / 2 = (1 + (p r).2) / 2
          rw [smoothStep_of_ge (by norm_num) (by linarith)]
          ring
        · show arcFraming (v r) s = arcFraming (v r) 1
          rw [arcFraming_of_ge (v r) hs.le, arcFraming_of_ge (v r) (by norm_num)]

/-- The figure of the diagram of finitely many arcs is the union of the figures of the arcs. -/
theorem figure_arcsDiagram (top : Bool) {c : ℝ} (hc : 0 ≤ c) {n : ℕ} (p v : Fin n → ℝ × ℝ)
    (hp : ∀ i, p i ∈ openSquare) (hv : ∀ i, v i ≠ 0) (hlt : ∀ i, (p i).1 + c * (p i).2 < 1)
    (hx : ∀ i j, (p i).1 + c * (p i).2 = (p j).1 + c * (p j).2 → i = j) (X : Fin n → C)
    (d : Fin n → Bool) (A B : Boundary C) (hfar : (if top then A else B).pts = ∅)
    (hnear : (if top then B else A).pts = ⋃ i,
      {(((p i).1, (p i).2 / 2), ((v i).1, (v i).2 / 2), X i, d i == top),
        (((p i).1, (1 + (p i).2) / 2), ((v i).1, (v i).2 / 2), X i, !d i == top)}) :
    (arcsDiagram top hc p v hp hv hlt hx X d A B hfar hnear).figure =
      ⨆ i, arcFigure top c (p i) (v i) (-outward (d i)) (X i) := by
  have ho : ∀ i, outward (!d i) = -outward (d i) := fun i => by cases d i <;> simp [outward]
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_iSup, iSup_eq_iUnion]
    ext z
    rw [mem_iUnion]
    constructor
    · rintro ⟨r, s, hs, a, ha, b, hb, e, rfl⟩
      exact ⟨r, s, hs, a, ha, b, hb, e, by rw [← ho r]; rfl⟩
    · rintro ⟨r, s, hs, a, ha, b, hb, e, rfl⟩
      exact ⟨r, s, hs, a, ha, b, hb, e, by rw [← ho r]; rfl⟩
  · rw [Prod.snd_iSup, iSup_eq_iUnion]
    ext z
    simp only [Diagram.figure, Diagram.couponFigure, arcFigure, mem_range, mem_iUnion,
      mem_empty_iff_false, exists_false, iff_false]
    rintro ⟨c, -⟩
    exact c.elim0

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The figure of the arcs over an object with one point is the figure of one arc. -/
theorem Boundary.arcsFigure_point (top : Bool) (c : ℝ) (p : ℝ × ℝ) (hp : p ∈ openSquare)
    (X : C) (d : Bool) :
    (Boundary.point p hp X d).arcsFigure top c = arcFigure top c p (1, 0) (-outward d) X := by
  simp [Boundary.arcsFigure, Boundary.point]

/-- The figure of the arcs over an object, pushed by an admissible number, is the figure of a
diagram: from the unit object to `P ⊗ Pᘁ` when the ends of the arcs are on the top face, and
from `Pᘁ ⊗ P` to the unit object when they are on the bottom face. -/
theorem exists_diagram_arcs (top : Bool) (P : Boundary C) {c : ℝ} (hc : P.IsPush c)
    (A B : Boundary C) (hfar : (if top then A else B).pts = ∅)
    (hnear : (if top then B else A).pts = (if top then P.tensor P.dual else P.dual.tensor P).pts) :
    ∃ E : Diagram A B, E.figure = P.arcsFigure top c := by
  have hfin : Finite P.pts := P.finite.to_subtype
  obtain ⟨n, ⟨e⟩⟩ : ∃ n, Nonempty (Fin n ≃ P.pts) := ⟨_, ⟨(Finite.equivFin P.pts).symm⟩⟩
  have hx' : ∀ i j, (e i).1.1.1 + c * (e i).1.1.2 = (e j).1.1.1 + c * (e j).1.1.2 → i = j := by
    intro i j h
    exact e.injective (Subtype.ext (hc.injOn (e i).2 (e j).2 h))
  have hnear' : (if top then B else A).pts = ⋃ i,
      {((((e i).1.1).1, ((e i).1.1).2 / 2), (((e i).1.2.1).1, ((e i).1.2.1).2 / 2),
          (e i).1.2.2.1, (e i).1.2.2.2 == top),
        ((((e i).1.1).1, (1 + ((e i).1.1).2) / 2), (((e i).1.2.1).1, ((e i).1.2.1).2 / 2),
          (e i).1.2.2.1, !(e i).1.2.2.2 == top)} := by
    rw [hnear]
    ext z
    rw [mem_iUnion]
    cases top
    · simp only [Bool.false_eq_true, if_false]
      rw [Boundary.mem_tensor_pts_iff]
      constructor
      · rintro (⟨a, ⟨a₀, ha₀, rfl⟩, rfl⟩ | ⟨b, hb, rfl⟩)
        · obtain ⟨i, hi⟩ := e.surjective ⟨a₀, ha₀⟩
          refine ⟨i, Or.inl ?_⟩
          rw [hi]
          simp
        · obtain ⟨i, hi⟩ := e.surjective ⟨b, hb⟩
          refine ⟨i, Or.inr ?_⟩
          rw [hi]
          simp
      · rintro ⟨i, rfl | rfl⟩
        · refine Or.inl ⟨_, ⟨(e i).1, (e i).2, rfl⟩, ?_⟩
          simp
        · refine Or.inr ⟨(e i).1, (e i).2, ?_⟩
          simp
    · simp only [if_true]
      rw [Boundary.mem_tensor_pts_iff]
      constructor
      · rintro (⟨a, ha, rfl⟩ | ⟨b, ⟨b₀, hb₀, rfl⟩, rfl⟩)
        · obtain ⟨i, hi⟩ := e.surjective ⟨a, ha⟩
          refine ⟨i, Or.inl ?_⟩
          rw [hi]
          simp
        · obtain ⟨i, hi⟩ := e.surjective ⟨b₀, hb₀⟩
          refine ⟨i, Or.inr ?_⟩
          rw [hi]
          simp
      · rintro ⟨i, rfl | rfl⟩
        · refine Or.inl ⟨(e i).1, (e i).2, ?_⟩
          simp
        · refine Or.inr ⟨_, ⟨(e i).1, (e i).2, rfl⟩, ?_⟩
          simp
  refine ⟨arcsDiagram top hc.1 (fun i => (e i).1.1) (fun i => (e i).1.2.1)
    (fun i => P.mem_openSquare _ (e i).2) (fun i => P.framing_ne_zero _ (e i).2)
    (fun i => hc.2.1 _ (e i).2) hx' (fun i => (e i).1.2.2.1) (fun i => (e i).1.2.2.2) A B hfar
    hnear', ?_⟩
  rw [figure_arcsDiagram]
  unfold Boundary.arcsFigure
  rw [iSup_subtype', ← e.iSup_comp]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The push by `0` is admissible for an object with one point. -/
theorem Boundary.isPush_zero_point (p : ℝ × ℝ) (hp : p ∈ openSquare) (X : C) (d : Bool) :
    (Boundary.point p hp X d).IsPush 0 := by
  refine ⟨le_rfl, fun a ha => ?_, fun a ha b hb hab => ?_⟩
  · rw [show a = (p, ((1 : ℝ), (0 : ℝ)), X, d) from ha]
    simp only [openSquare, mem_prod, mem_Ioo] at hp
    simpa using hp.1.2
  · rw [show a = (p, ((1 : ℝ), (0 : ℝ)), X, d) from ha,
      show b = (p, ((1 : ℝ), (0 : ℝ)), X, d) from hb] at hab
    simp at hab

/-- The figure that defines the unit of the duality of an object `P` with one point is the
figure of a diagram from the unit object to `P ⊗ Pᘁ`. -/
theorem exists_diagram_unitArc {p : ℝ × ℝ} (hp : p ∈ openSquare) (X : C) (d : Bool) :
    ∃ E : Diagram Boundary.empty
        ((Boundary.point p hp X d).tensor (Boundary.point p hp X d).dual),
      E.figure = arcFigure true 0 p (1, 0) (-outward d) X := by
  rw [← Boundary.arcsFigure_point true 0 p hp X d]
  exact exists_diagram_arcs true _ (Boundary.isPush_zero_point p hp X d) _ _ rfl rfl

/-- The figure that defines the counit of the duality of an object `P` with one point is the
figure of a diagram from `Pᘁ ⊗ P` to the unit object. -/
theorem exists_diagram_counitArc {p : ℝ × ℝ} (hp : p ∈ openSquare) (X : C) (d : Bool) :
    ∃ E : Diagram ((Boundary.point p hp X d).dual.tensor (Boundary.point p hp X d))
        Boundary.empty,
      E.figure = arcFigure false 0 p (1, 0) (-outward d) X := by
  rw [← Boundary.arcsFigure_point false 0 p hp X d]
  exact exists_diagram_arcs false _ (Boundary.isPush_zero_point p hp X d) _ _ rfl rfl

end RibbonGraphB

end

/-!
## Isotopies between tubes

Two diagrams whose figures are the tubes of the same objects carried along homotopic paths of
block configurations are isomorphic. A homotopy step is realised by a deformation of space that
moves each tube by the blocks of the homotopy and is cut off away from the tubes. So the
morphism of a diagram of tubes depends only on the homotopy class of its path: the paths chosen
for the structure morphisms may be replaced by any homotopic paths.
-/

noncomputable section

namespace RibbonGraphB

namespace Block

/-- Applying a smooth family of blocks to a smooth family of points gives a smooth family of
points. -/
theorem contDiff_app {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : E → Block}
    {q : E → ℝ × ℝ} (hm : ContDiff ℝ ∞ m) (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (fun x => (m x).app (q x)) := by
  unfold app
  exact (hm.fst.add (hq.fst.smul hm.snd.fst)).add (hq.snd.smul hm.snd.snd)

/-- The inverses of a smooth family of blocks with non-zero determinants form a smooth family
of blocks. -/
theorem contDiff_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : E → Block}
    (hm : ContDiff ℝ ∞ m) (hdet : ∀ x, (m x).det ≠ 0) : ContDiff ℝ ∞ (fun x => (m x).inv) := by
  have h11 : ContDiff ℝ ∞ (fun x => (m x).1.1) := hm.fst.fst
  have h12 : ContDiff ℝ ∞ (fun x => (m x).1.2) := hm.fst.snd
  have h211 : ContDiff ℝ ∞ (fun x => (m x).2.1.1) := hm.snd.fst.fst
  have h212 : ContDiff ℝ ∞ (fun x => (m x).2.1.2) := hm.snd.fst.snd
  have h221 : ContDiff ℝ ∞ (fun x => (m x).2.2.1) := hm.snd.snd.fst
  have h222 : ContDiff ℝ ∞ (fun x => (m x).2.2.2) := hm.snd.snd.snd
  have hd : ContDiff ℝ ∞ (fun x => (m x).det) := by
    unfold det
    exact (h211.mul h222).sub (h212.mul h221)
  unfold inv
  refine ContDiff.prodMk (ContDiff.prodMk ?_ ?_) (ContDiff.prodMk (ContDiff.prodMk ?_ ?_)
    (ContDiff.prodMk ?_ ?_))
  · exact (((h11.mul h222).sub (h12.mul h221)).neg).div hd hdet
  · exact (((h12.mul h211).sub (h11.mul h212)).neg).div hd hdet
  · exact h222.div hd hdet
  · exact h212.neg.div hd hdet
  · exact h221.neg.div hd hdet
  · exact h211.div hd hdet

/-- The map of space given by the inverse blocks undoes the map of space given by a path of
blocks with non-zero determinants. -/
theorem tube_inv_tube {P : ℝ → Block} (hdet : ∀ t, (P t).det ≠ 0) (p : ℝ × ℝ × ℝ) :
    tube (fun t => (P t).inv) (tube P p) = p := by
  simp only [tube, Prod.mk.eta, app_inv_app (hdet _)]

/-- The map of space given by a path of blocks with non-zero determinants undoes the map of
space given by the inverse blocks. -/
theorem tube_tube_inv {P : ℝ → Block} (hdet : ∀ t, (P t).det ≠ 0) (p : ℝ × ℝ × ℝ) :
    tube P (tube (fun t => (P t).inv) p) = p := by
  simp only [tube, Prod.mk.eta, app_app_inv (hdet _)]

variable {κ : Type} [Fintype κ]

/-- The deformation of space that moves the blocks of the path `P` to the blocks of the path
`Q`, cut off by the functions `f`: at the height `t`, a point of the plane is moved towards its
image under the block `Q t j` after the inverse of the block `P t j`, by the fraction given by
the function `f j`. -/
def deform (f : κ → ℝ × ℝ × ℝ → ℝ) (P Q : ℝ → κ → Block) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 + ∑ j, f j p * (((Q p.2.2 j).app ((P p.2.2 j).inv.app (p.1, p.2.1))).1 - p.1),
    p.2.1 + ∑ j, f j p * (((Q p.2.2 j).app ((P p.2.2 j).inv.app (p.1, p.2.1))).2 - p.2.1),
    p.2.2)

/-- The deformation fixes the points at which all cut-off functions vanish. -/
theorem deform_of_zero {f : κ → ℝ × ℝ × ℝ → ℝ} (P Q : ℝ → κ → Block) {p : ℝ × ℝ × ℝ}
    (h : ∀ j, f j p = 0) : deform f P Q p = p := by
  simp [deform, h]

/-- The deformation fixes the points at whose height the two paths agree. -/
theorem deform_of_eq (f : κ → ℝ × ℝ × ℝ → ℝ) {P Q : ℝ → κ → Block} {p : ℝ × ℝ × ℝ}
    (hdet : ∀ j, (P p.2.2 j).det ≠ 0) (h : ∀ j, Q p.2.2 j = P p.2.2 j) : deform f P Q p = p := by
  simp [deform, h, app_app_inv (hdet _)]

/-- Where one cut-off function is `1` and the others vanish, the deformation is the map of
space given by the corresponding blocks of `Q` after the inverse of the map given by the
corresponding blocks of `P`. -/
theorem deform_of_single {f : κ → ℝ × ℝ × ℝ → ℝ} (P Q : ℝ → κ → Block) {p : ℝ × ℝ × ℝ} (j : κ)
    (hj : f j p = 1) (hi : ∀ i, i ≠ j → f i p = 0) :
    deform f P Q p = tube (fun t => Q t j) (tube (fun t => (P t j).inv) p) := by
  have h1 : ∀ g : κ → ℝ, ∑ i, f i p * g i = g j := by
    intro g
    rw [Finset.sum_eq_single j (fun i _ hij => by rw [hi i hij, zero_mul])
      (fun h => absurd (Finset.mem_univ j) h), hj, one_mul]
  simp only [deform, h1, tube, Prod.mk.eta]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · simp
  · simp

/-- The deformation along a smooth family of paths is smooth in the parameter of the family and
the point together. -/
theorem contDiff_deform {f : κ → ℝ × ℝ × ℝ → ℝ} (hf : ∀ j, ContDiff ℝ ∞ (f j))
    {P : ℝ → κ → Block} (hP : ContDiff ℝ ∞ P) (hdet : ∀ t j, (P t j).det ≠ 0)
    {H : ℝ → ℝ → κ → Block} (hH : ContDiff ℝ ∞ (fun z : ℝ × ℝ => H z.1 z.2)) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => deform f P (H z.1) z.2) := by
  have hx : ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => z.2.1) := contDiff_snd.fst
  have hy : ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => z.2.2.1) := contDiff_snd.snd.fst
  have ht : ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => z.2.2.2) := contDiff_snd.snd.snd
  have hM : ∀ j, ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ =>
      (H z.1 z.2.2.2 j).app ((P z.2.2.2 j).inv.app (z.2.1, z.2.2.1))) := by
    intro j
    have hHj : ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => H z.1 z.2.2.2 j) :=
      contDiff_pi.1 (hH.comp (contDiff_fst.prodMk ht)) j
    have hPj : ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => P z.2.2.2 j) :=
      contDiff_pi.1 (hP.comp ht) j
    exact contDiff_app hHj (contDiff_app (contDiff_inv hPj fun z => hdet _ _) (hx.prodMk hy))
  have hfj : ∀ j, ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => f j z.2) :=
    fun j => (hf j).comp contDiff_snd
  unfold deform
  refine ContDiff.prodMk ?_ (ContDiff.prodMk ?_ ht)
  · exact hx.add (ContDiff.sum fun j _ => (hfj j).mul ((hM j).fst.sub hx))
  · exact hy.add (ContDiff.sum fun j _ => (hfj j).mul ((hM j).snd.sub hy))

end Block

variable {C : Type u} [Category.{v} C]

/-- The image of a union of figures under a map of space is the union of the images. -/
theorem Figure.map_iSup {ι : Type*} (h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (T : ι → Figure C) :
    Figure.map h (⨆ i, T i) = ⨆ i, Figure.map h (T i) := by
  refine Prod.ext ?_ ?_
  · simp only [Figure.map, Prod.fst_iSup, iSup_eq_iUnion, image_iUnion]
  · simp only [Figure.map, Prod.snd_iSup, iSup_eq_iUnion, image_iUnion]

/-- A map of space which, near every point of the tube of an object along the path `P`, is the
map given by the path `Q` after the inverse of the map given by `P`, carries the tube along `P`
onto the tube along `Q`. -/
theorem Boundary.tubeFigure_map {A : Boundary C} {P Q : ℝ → Block} (hP : ContDiff ℝ ∞ P)
    (hQ : ContDiff ℝ ∞ Q) (hdet : ∀ t, (P t).det ≠ 0) (Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (hΘ : ∀ a ∈ A.pts, ∀ t ∈ Icc (0 : ℝ) 1, Θ =ᶠ[𝓝 (Block.tube P (a.1.1, a.1.2, t))]
      fun p => Block.tube Q (Block.tube (fun s => (P s).inv) p)) :
    (A.tubeFigure P).map Θ = A.tubeFigure Q := by
  have hPi : ContDiff ℝ ∞ (fun s => (P s).inv) := Block.contDiff_inv hP hdet
  have dP : Differentiable ℝ (Block.tube P) := (Block.contDiff_tube hP).differentiable (by simp)
  have dQ : Differentiable ℝ (Block.tube Q) := (Block.contDiff_tube hQ).differentiable (by simp)
  have dI : Differentiable ℝ (Block.tube fun s => (P s).inv) :=
    (Block.contDiff_tube hPi).differentiable (by simp)
  have key : ∀ a ∈ A.pts, ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : ℝ × ℝ × ℝ,
      fderiv ℝ Θ (Block.tube P (a.1.1, a.1.2, t)) (fderiv ℝ (Block.tube P) (a.1.1, a.1.2, t) v) =
        fderiv ℝ (Block.tube Q) (a.1.1, a.1.2, t) v := by
    intro a ha t ht v
    rw [(hΘ a ha t ht).fderiv_eq]
    have h1 : fderiv ℝ (fun p => Block.tube Q (Block.tube (fun s => (P s).inv) p))
        (Block.tube P (a.1.1, a.1.2, t)) =
        (fderiv ℝ (Block.tube Q) (Block.tube (fun s => (P s).inv)
          (Block.tube P (a.1.1, a.1.2, t)))).comp
          (fderiv ℝ (Block.tube fun s => (P s).inv) (Block.tube P (a.1.1, a.1.2, t))) :=
      fderiv_comp _ (dQ _) (dI _)
    have h2 : (fderiv ℝ (Block.tube fun s => (P s).inv) (Block.tube P (a.1.1, a.1.2, t))).comp
        (fderiv ℝ (Block.tube P) (a.1.1, a.1.2, t)) = ContinuousLinearMap.id ℝ _ := by
      rw [← fderiv_comp _ (dI _) (dP _)]
      have : (Block.tube fun s => (P s).inv) ∘ Block.tube P = id := by
        funext p
        exact Block.tube_inv_tube hdet p
      rw [this, fderiv_id]
    have h3 := congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) => L v) h2
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h3
    rw [h1, ContinuousLinearMap.comp_apply, h3, Block.tube_inv_tube hdet]
  refine Prod.ext ?_ ?_
  · show (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C =>
        (Θ z.1, fderiv ℝ Θ z.1 z.2.1, fderiv ℝ Θ z.1 z.2.2.1, z.2.2.2)) ''
        ((fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C =>
          (Block.tube P z.1, fderiv ℝ (Block.tube P) z.1 z.2.1,
            fderiv ℝ (Block.tube P) z.1 z.2.2.1, z.2.2.2)) '' A.cylinder.1) =
      (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C =>
          (Block.tube Q z.1, fderiv ℝ (Block.tube Q) z.1 z.2.1,
            fderiv ℝ (Block.tube Q) z.1 z.2.2.1, z.2.2.2)) '' A.cylinder.1
    rw [image_image]
    apply image_congr
    rintro _ ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl))
    · show Θ (Block.tube P (a.1.1, a.1.2, t)) = Block.tube Q (a.1.1, a.1.2, t)
      rw [(hΘ a ha t ht).eq_of_nhds, Block.tube_inv_tube hdet]
    · exact key a ha t ht _
    · exact key a ha t ht _
  · rw [Boundary.tubeFigure_snd]
    show (fun w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C => (Θ ∘ w.1, w.2)) '' (A.tubeFigure P).2 = ∅
    rw [Boundary.tubeFigure_snd, image_empty]

/-- The map of space given by a path of blocks keeps heights. -/
theorem Block.tube_height (P : ℝ → Block) (p : ℝ × ℝ × ℝ) : (Block.tube P p).2.2 = p.2.2 :=
  rfl

/-- The positions of the points of the tube of an object along a path of blocks: over each
point of the object, at each height, the point moved by the block of that height. -/
theorem Boundary.image_fst_tubeFigure (A : Boundary C) (P : ℝ → Block) :
    (fun z => z.1) '' (A.tubeFigure P).1 =
      {q | ∃ a ∈ A.pts, ∃ t ∈ Icc (0 : ℝ) 1, q = Block.tube P (a.1.1, a.1.2, t)} := by
  ext q
  simp only [Boundary.tubeFigure, Figure.map, Boundary.cylinder, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨_, ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩, rfl⟩
    exact ⟨a, ha, t, ht, rfl⟩
  · rintro ⟨a, ha, t, ht, rfl⟩
    exact ⟨_, ⟨_, ⟨a, ha, t, ht, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩, rfl⟩

variable [MonoidalCategory C] [RightRigidCategory C]

/-- The points of a diagram without coupons are the positions of the points of its figure. -/
theorem Diagram.support_eq_image_fst {A B : Boundary C} (D : Diagram A B)
    (h : D.figure.2 = ∅) : D.support = (fun z => z.1) '' D.figure.1 := by
  have hc : IsEmpty (Fin D.graph.coupons) := by
    have h' : D.couponFigure = ∅ := h
    rw [Diagram.couponFigure, range_eq_empty_iff] at h'
    exact h'
  have e : (⋃ c, D.plaque c '' unitSquare) = ∅ := iUnion_of_empty _
  rw [Diagram.support, e, union_empty]
  ext q
  simp only [mem_iUnion, mem_image]
  constructor
  · rintro ⟨r, s, hs, rfl⟩
    exact ⟨(D.strand r s, ((1 : ℝ) * outward (D.graph.dir r)) • deriv (D.strand r) s,
      (1 : ℝ) • D.framing r s + (0 : ℝ) • deriv (D.strand r) s, D.colouring.ribbon r),
      ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
    exact ⟨r, s, hs, rfl⟩

/-- The points of a diagram whose figure is the union of the tubes of a family of objects
carried along paths of blocks: the points of the objects moved by the blocks. -/
theorem Diagram.support_of_figure_eq_tubes {κ : Type} {X Y : Boundary C} (D : Diagram X Y)
    (A : κ → Boundary C) (P : ℝ → κ → Block)
    (hD : D.figure = ⨆ j, (A j).tubeFigure (fun t => P t j)) :
    D.support = {q | ∃ j, ∃ a ∈ (A j).pts, ∃ t ∈ Icc (0 : ℝ) 1,
      q = Block.tube (fun s => P s j) (a.1.1, a.1.2, t)} := by
  have h2 : D.figure.2 = ∅ := by
    rw [hD, Prod.snd_iSup]
    simp [Boundary.tubeFigure_snd]
  rw [D.support_eq_image_fst h2, hD, Prod.fst_iSup, iSup_eq_iUnion, image_iUnion]
  ext q
  simp only [mem_iUnion, Boundary.image_fst_tubeFigure, mem_ofPred_eq]

/-- One step of homotopy between two paths of block configurations is realised by an isotopy:
two diagrams whose figures are the tubes of the same objects carried along the two paths are
isotopic. The isotopy moves each tube by the blocks of the homotopy and is cut off away from
the tubes, so it is fixed outside the interior of the cube. -/
theorem isotopic_of_homotopyStep {κ : Type} [Fintype κ] (A : κ → Boundary C)
    {P P' : ℝ → κ → Block} (hP : Block.IsPath P) (hstep : Block.HomotopyStep P P')
    {X Y : Boundary C} (hX : X.pts = ⋃ j, Boundary.movePt (P 0 j) '' (A j).pts)
    (hY : Y.pts = ⋃ j, Boundary.movePt (P 1 j) '' (A j).pts) (D D' : Diagram X Y)
    (hD : D.figure = ⨆ j, (A j).tubeFigure (fun t => P t j))
    (hD' : D'.figure = ⨆ j, (A j).tubeFigure (fun t => P' t j)) : D.IsotopicB D' := by
  classical
  obtain ⟨H, hH, hHc, ⟨δ, hδ, hHe⟩, hH0, hH1⟩ := hstep
  obtain ⟨δ₁, hδ₁, hP0, hP1⟩ := hP.const_near
  have hdet : ∀ t j, (P t j).det ≠ 0 := fun t j => ne_of_gt ((hP.isConfig t).1 j)
  have hPj : ∀ j, ContDiff ℝ ∞ (fun t => P t j) := fun j => contDiff_pi.1 hP.contDiff j
  -- the middle parts of the tubes
  set S : κ → Set (ℝ × ℝ × ℝ) := fun j => ⋃ a ∈ (A j).pts,
    (fun t : ℝ => Block.tube (fun s => P s j) (a.1.1, a.1.2, t)) '' Icc (δ / 2) (1 - δ / 2)
    with hS
  have hScomp : ∀ j, IsCompact (S j) := by
    intro j
    refine (A j).finite.isCompact_biUnion fun a _ => isCompact_Icc.image ?_
    exact (Block.contDiff_tube (hPj j)).continuous.comp
      (by fun_prop : Continuous fun t : ℝ => ((a.1.1, a.1.2, t) : ℝ × ℝ × ℝ))
  have hSmem : ∀ j, ∀ q ∈ S j, ∃ a ∈ (A j).pts, ∃ t ∈ Icc (δ / 2) (1 - δ / 2),
      q = Block.tube (fun s => P s j) (a.1.1, a.1.2, t) := by
    intro j q hq
    simp only [hS, mem_iUnion, mem_image] at hq
    obtain ⟨a, ha, t, ht, rfl⟩ := hq
    exact ⟨a, ha, t, ht, rfl⟩
  have hScube : ∀ j, S j ⊆ interior (Icc (0 : ℝ × ℝ × ℝ) 1) := by
    intro j q hq
    obtain ⟨a, ha, t, ht, rfl⟩ := hSmem j q hq
    apply openCube_subset_interior_cube
    refine ⟨(hP.isConfig t).2.1 j a.1 ((A j).mem_openSquare a ha), ⟨?_, ?_⟩⟩
    · show 0 < t
      linarith [ht.1]
    · show t < 1
      linarith [ht.2]
  have hSdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro q hqi hqj
    obtain ⟨a, ha, t, ht, rfl⟩ := hSmem i q hqi
    obtain ⟨b, hb, s, hs, heq⟩ := hSmem j _ hqj
    have hts : t = s := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) heq
    subst hts
    have hpos : (P t i).app a.1 = (P t j).app b.1 :=
      Prod.ext (congrArg (fun q : ℝ × ℝ × ℝ => q.1) heq)
        (congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) heq)
    exact (hP.isConfig t).2.2 i j hij a.1 ((A i).mem_openSquare a ha) b.1
      ((A j).mem_openSquare b hb) hpos
  -- the sets on which the cut-off functions vanish
  set Z : κ → Set (ℝ × ℝ × ℝ) := fun j =>
    (interior (Icc (0 : ℝ × ℝ × ℝ) 1))ᶜ ∪ ⋃ i, if i = j then ∅ else S i with hZ
  have hZclosed : ∀ j, IsClosed (Z j) := by
    intro j
    refine (isClosed_compl_iff.2 isOpen_interior).union (isClosed_iUnion_of_finite fun i => ?_)
    split_ifs
    · exact isClosed_empty
    · exact (hScomp i).isClosed
  have hSZ : ∀ i j, i ≠ j → S i ⊆ Z j := by
    intro i j hij q hq
    refine Or.inr (mem_iUnion.2 ⟨i, ?_⟩)
    rw [if_neg hij]
    exact hq
  have hdisj : ∀ j, Disjoint (S j) (Z j) := by
    intro j
    refine disjoint_union_right.2 ⟨disjoint_compl_right_iff_subset.2 (hScube j),
      disjoint_iUnion_right.2 fun i => ?_⟩
    split_ifs with h
    · exact disjoint_bot_right
    · exact hSdisj j i (Ne.symm h)
  choose f hf hf1 hf0 using fun j => exists_contDiff_cutoff (hScomp j) (hZclosed j) (hdisj j)
  -- the parameter of the homotopy, kept in `[0, 1]`
  have hc01 : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hc0 : Real.smoothTransition 0 = 0 := Real.smoothTransition.zero
  have hc1 : Real.smoothTransition 1 = 1 := Real.smoothTransition.one
  have hQsmooth : ContDiff ℝ ∞ (fun z : ℝ × ℝ => H (Real.smoothTransition z.1) z.2) :=
    hH.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  have hQpath : ∀ u, Block.IsPath (H (Real.smoothTransition u)) := by
    intro u
    refine ⟨hH.comp (contDiff_const.prodMk contDiff_id), fun t => hHc _ (hc01 u) t,
      ⟨min δ δ₁, lt_min hδ hδ₁, ?_, ?_⟩⟩
    · intro t ht
      rw [hHe _ (hc01 u) t (Or.inl (ht.trans (min_le_left _ _))),
        hHe _ (hc01 u) 0 (Or.inl hδ.le), hP0 t (ht.trans (min_le_right _ _))]
    · intro t ht
      rw [hHe _ (hc01 u) t (Or.inr (by linarith [min_le_left δ δ₁])),
        hHe _ (hc01 u) 1 (Or.inr (by linarith)), hP1 t (by linarith [min_le_right δ δ₁])]
  -- near every point of a tube the deformation is given by the blocks of the homotopy
  have hloc : ∀ u j, ∀ a ∈ (A j).pts, ∀ t ∈ Icc (0 : ℝ) 1,
      Block.deform f P (H (Real.smoothTransition u)) =ᶠ[𝓝 (Block.tube (fun s => P s j)
        (a.1.1, a.1.2, t))] fun p => Block.tube (fun s => H (Real.smoothTransition u) s j)
          (Block.tube (fun s => (P s j).inv) p) := by
    intro u j a ha t ht
    by_cases hmid : t ∈ Icc (δ / 2) (1 - δ / 2)
    · have hx : Block.tube (fun s => P s j) (a.1.1, a.1.2, t) ∈ S j := by
        simp only [hS, mem_iUnion, mem_image]
        exact ⟨a, ha, t, hmid, rfl⟩
      have h0 : ∀ᶠ p in 𝓝 (Block.tube (fun s => P s j) (a.1.1, a.1.2, t)),
          ∀ i, i ≠ j → f i p = 0 := by
        rw [Filter.eventually_all]
        intro i
        by_cases hij : i = j
        · exact Filter.Eventually.of_forall fun p h => absurd hij h
        · filter_upwards [hf0 i _ (hSZ j i (Ne.symm hij) hx)] with p hp _
          exact hp
      filter_upwards [hf1 j _ hx, h0] with p hp1 hp0
      exact Block.deform_of_single P _ j hp1 hp0
    · have hend : t < δ / 2 ∨ 1 - δ / 2 < t := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hmid
        exact hmid
      have hcont : Continuous (fun p : ℝ × ℝ × ℝ => p.2.2) := continuous_snd.snd
      have hopen : ∀ᶠ p in 𝓝 (Block.tube (fun s => P s j) (a.1.1, a.1.2, t)),
          p.2.2 ≤ δ ∨ 1 - δ ≤ p.2.2 := by
        rcases hend with h | h
        · have h1 : ∀ᶠ p in 𝓝 (Block.tube (fun s => P s j) (a.1.1, a.1.2, t)), p.2.2 < δ :=
            hcont.continuousAt.eventually (Iio_mem_nhds (by
              show t < δ
              linarith))
          filter_upwards [h1] with p hp
          exact Or.inl hp.le
        · have h1 : ∀ᶠ p in 𝓝 (Block.tube (fun s => P s j) (a.1.1, a.1.2, t)),
              1 - δ < p.2.2 :=
            hcont.continuousAt.eventually (Ioi_mem_nhds (by
              show 1 - δ < t
              linarith))
          filter_upwards [h1] with p hp
          exact Or.inr hp.le
      filter_upwards [hopen] with p hp
      have hQP : ∀ i, H (Real.smoothTransition u) p.2.2 i = P p.2.2 i := fun i =>
        congrFun (hHe _ (hc01 u) p.2.2 hp) i
      rw [Block.deform_of_eq f (fun i => hdet _ i) hQP]
      have e1 : Block.tube (fun s => H (Real.smoothTransition u) s j)
          (Block.tube (fun s => (P s j).inv) p) =
          Block.tube (fun s => P s j) (Block.tube (fun s => (P s j).inv) p) := by
        simp only [Block.tube, hQP j]
      rw [e1, Block.tube_tube_inv (fun s => hdet s j)]
  have hfig : ∀ u, D.figure.map (Block.deform f P (H (Real.smoothTransition u))) =
      ⨆ j, (A j).tubeFigure (fun t => H (Real.smoothTransition u) t j) := by
    intro u
    rw [hD, Figure.map_iSup]
    refine iSup_congr fun j => ?_
    exact Boundary.tubeFigure_map (hPj j) (contDiff_pi.1 (hQpath u).contDiff j)
      (fun t => hdet t j) _ (fun a ha t ht => hloc u j a ha t ht)
  refine Or.inl ⟨fun u p => Block.deform f P (H (Real.smoothTransition u)) p, ?_, ?_,
    ⟨Icc 0 1, isThreeBall_cube, subset_rfl, ?_⟩, ?_, congrArg _ ?_⟩
  · exact Block.contDiff_deform (H := fun u => H (Real.smoothTransition u)) hf hP.contDiff hdet
      hQsmooth
  · intro p
    show Block.deform f P (H (Real.smoothTransition 0)) p = p
    rw [hc0]
    exact Block.deform_of_eq f (fun j => hdet _ j) (fun j => congrFun (hH0 p.2.2) j)
  · intro u p hp
    apply Block.deform_of_zero
    intro j
    exact (hf0 j p (Or.inl hp)).eq_of_nhds
  · intro u _
    refine ⟨?_, ?_⟩
    · rw [D.support_of_figure_eq_tubes A P hD]
      rintro _ ⟨j, a, ha, t, ht, rfl⟩ _ ⟨i, b, hb, s, hs, rfl⟩ heq
      have heq' : Block.tube (fun r => H (Real.smoothTransition u) r j) (a.1.1, a.1.2, t) =
          Block.tube (fun r => H (Real.smoothTransition u) r i) (b.1.1, b.1.2, s) := by
        have e1 := (hloc u j a ha t ht).eq_of_nhds
        have e2 := (hloc u i b hb s hs).eq_of_nhds
        rw [Block.tube_inv_tube (fun r => hdet r j)] at e1
        rw [Block.tube_inv_tube (fun r => hdet r i)] at e2
        rw [← e1, ← e2]
        exact heq
      have hts : t = s := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) heq'
      subst hts
      have hpos : (H (Real.smoothTransition u) t j).app a.1 =
          (H (Real.smoothTransition u) t i).app b.1 :=
        Prod.ext (congrArg (fun q : ℝ × ℝ × ℝ => q.1) heq')
          (congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) heq')
      have hji : j = i := by
        by_contra hne
        exact (hHc _ (hc01 u) t).2.2 j i hne a.1 ((A j).mem_openSquare a ha) b.1
          ((A i).mem_openSquare b hb) hpos
      subst hji
      have hab : a.1 = b.1 :=
        Block.app_injective (ne_of_gt ((hHc _ (hc01 u) t).1 j)) hpos
      rw [hab]
    · have hX' : X.pts = ⋃ j, Boundary.movePt (H (Real.smoothTransition u) 0 j) '' (A j).pts := by
        rw [hHe _ (hc01 u) 0 (Or.inl hδ.le)]
        exact hX
      have hY' : Y.pts = ⋃ j, Boundary.movePt (H (Real.smoothTransition u) 1 j) '' (A j).pts := by
        rw [hHe _ (hc01 u) 1 (Or.inr (by linarith))]
        exact hY
      obtain ⟨E, hE⟩ := exists_diagram_tubeFigure A (hQpath u) X Y hX' hY'
      exact ⟨E, hE.trans (hfig u).symm⟩
  · show D'.figure = D.figure.map (Block.deform f P (H (Real.smoothTransition 1)))
    rw [hfig 1, hD', hc1]
    refine iSup_congr fun j => ?_
    congr 1
    funext t
    rw [hH1 t]

/-- Homotopic paths of block configurations give isomorphic diagrams: two diagrams whose figures
are the tubes of the same objects carried along two homotopic paths are isomorphic. So the
morphism of such a diagram depends only on the homotopy class of the path. -/
theorem isomorphic_of_homotopic {κ : Type} [Fintype κ] (A : κ → Boundary C)
    {P P' : ℝ → κ → Block} (hP : Block.IsPath P) (h : Block.Homotopic P P')
    {X Y : Boundary C} (hX : X.pts = ⋃ j, Boundary.movePt (P 0 j) '' (A j).pts)
    (hY : Y.pts = ⋃ j, Boundary.movePt (P 1 j) '' (A j).pts) (D D' : Diagram X Y)
    (hD : D.figure = ⨆ j, (A j).tubeFigure (fun t => P t j))
    (hD' : D'.figure = ⨆ j, (A j).tubeFigure (fun t => P' t j)) : D.Isomorphic D' := by
  induction h generalizing D D' with
  | rel P P' hstep =>
    exact Relation.EqvGen.rel _ _ (isotopic_of_homotopyStep A hP hstep hX hY D D' hD hD')
  | refl P =>
    exact Relation.EqvGen.rel _ _
      (isotopic_of_homotopyStep A hP (Block.homotopyStep_refl hP) hX hY D D' hD hD')
  | symm P P' h ih =>
    have hh := Block.Homotopic.isPath_iff_and_ends h
    exact Relation.EqvGen.symm _ _ (ih (hh.1.2 hP) (by rw [← hh.2.1]; exact hX)
      (by rw [← hh.2.2]; exact hY) D' D hD' hD)
  | trans P Q R h1 _ ih1 ih2 =>
    have hh := Block.Homotopic.isPath_iff_and_ends h1
    have hQ : Block.IsPath Q := hh.1.1 hP
    have hXQ : X.pts = ⋃ j, Boundary.movePt (Q 0 j) '' (A j).pts := by
      rw [hh.2.1]
      exact hX
    have hYQ : Y.pts = ⋃ j, Boundary.movePt (Q 1 j) '' (A j).pts := by
      rw [hh.2.2]
      exact hY
    obtain ⟨E, hE⟩ := exists_diagram_tubeFigure A hQ X Y hXQ hYQ
    exact Relation.EqvGen.trans _ _ _ (ih1 hP hX hY D E hD hE) (ih2 hQ hXQ hYQ E D' hE hD')

end RibbonGraphB

end
