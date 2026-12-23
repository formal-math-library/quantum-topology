/-
Ribbon diagrams carried along paths of blocks: the image of a diagram under the map of space
given by a path of blocks, and families of diagrams inside the tubes of a path of block
configurations (Cooke, Excision of skein categories and factorisation homology, Remark 1.7).
-/
import Canon.Lemmas.RibbonGraph.StackIsotopy
import Canon.Lemmas.RibbonGraph.StructureDiagrams

/-!
# Diagrams carried along paths of blocks

The map of space given by a path of blocks moves the horizontal plane at each height by the
block of that height. This file shows that it carries a ribbon diagram onto a ribbon diagram
when the blocks preserve orientation, carry the open square into itself and rest near the
heights `0` and `1`.

## Main definitions

* `RibbonGraphB.Diagram.moveAlong`: the image of a diagram under the map of space given by a
  path of blocks, with figure the image of the figure
  (`RibbonGraphB.Diagram.figure_moveAlong`).
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

namespace Block

/-- The image of a fixed point of the plane under a block, as a continuous linear function of
the block. -/
def appL (q : ℝ × ℝ) : Block →L[ℝ] ℝ × ℝ :=
  ContinuousLinearMap.fst ℝ (ℝ × ℝ) ((ℝ × ℝ) × (ℝ × ℝ)) +
    q.1 • (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).comp
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ((ℝ × ℝ) × (ℝ × ℝ))) +
    q.2 • (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)).comp
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ((ℝ × ℝ) × (ℝ × ℝ)))

/-- The continuous linear function of the block is the image of the point under the block. -/
theorem appL_apply (q : ℝ × ℝ) (m : Block) : appL q m = m.app q :=
  rfl

/-- The velocity of the world line of a point of the plane carried by a smooth path of blocks:
its horizontal part is the image of the point under the derivative of the path. -/
theorem hasDerivAt_tube_height {P : ℝ → Block} (hP : ContDiff ℝ ∞ P) (x y t : ℝ) :
    HasDerivAt (fun s => tube P (x, y, s))
      (((deriv P t).app (x, y)).1, ((deriv P t).app (x, y)).2, 1) t := by
  have hd : HasDerivAt P (deriv P t) t :=
    (hP.differentiable (by simp)).differentiableAt.hasDerivAt
  have h1 : HasDerivAt (fun s => appL (x, y) (P s)) (appL (x, y) (deriv P t)) t :=
    (appL (x, y)).hasFDerivAt.comp_hasDerivAt t hd
  have h2 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h1
  have h3 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h1
  exact h2.prodMk (h3.prodMk (hasDerivAt_id t))

/-- The derivative of the map of space given by a smooth path of blocks, in closed form: the
linear part of the block of that height, plus the vertical component times the image of the
point under the derivative of the path. -/
theorem fderiv_tube_eq {P : ℝ → Block} (hP : ContDiff ℝ ∞ P) (p d : ℝ × ℝ × ℝ) :
    fderiv ℝ (tube P) p d = (P p.2.2).linTube d +
      d.2.2 • (((deriv P p.2.2).app (p.1, p.2.1)).1, ((deriv P p.2.2).app (p.1, p.2.1)).2,
        (0 : ℝ)) := by
  rw [fderiv_tube hP, (hasDerivAt_tube_height hP p.1 p.2.1 p.2.2).deriv]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [linTube_apply]

/-- The derivative of the map of space given by a smooth path of blocks keeps the vertical
component of a vector. -/
theorem fderiv_tube_height {P : ℝ → Block} (hP : ContDiff ℝ ∞ P) (p d : ℝ × ℝ × ℝ) :
    (fderiv ℝ (tube P) p d).2.2 = d.2.2 := by
  rw [fderiv_tube_eq hP]
  simp [linTube_apply]

/-- The derivative of the map of space given by a smooth path of blocks with non-zero
determinants is injective. -/
theorem fderiv_tube_injective {P : ℝ → Block} (hP : ContDiff ℝ ∞ P)
    (hdet : ∀ t, (P t).det ≠ 0) (p : ℝ × ℝ × ℝ) :
    Function.Injective (fderiv ℝ (tube P) p) := by
  intro a b hab
  have h3 : a.2.2 = b.2.2 := by
    have := congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) hab
    simpa only [fderiv_tube_height hP] using this
  rw [fderiv_tube_eq hP, fderiv_tube_eq hP, h3] at hab
  exact linTube_injective (hdet p.2.2) (add_right_cancel hab)

/-- The derivative of the map of space given by a smooth path of blocks multiplies the
determinant of three vectors by the determinant of the block of that height. -/
theorem det3_fderiv_tube {P : ℝ → Block} (hP : ContDiff ℝ ∞ P) (p a b c : ℝ × ℝ × ℝ) :
    det3 (fderiv ℝ (tube P) p a) (fderiv ℝ (tube P) p b) (fderiv ℝ (tube P) p c) =
      (P p.2.2).det * det3 a b c := by
  simp only [fderiv_tube_eq hP, det3, linTube_apply, lin_fst, lin_snd, det, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- The map of space given by a path of blocks with non-zero determinants is injective. -/
theorem tube_injective {P : ℝ → Block} (hdet : ∀ t, (P t).det ≠ 0) :
    Function.Injective (tube P) :=
  Function.LeftInverse.injective (g := tube fun t => (P t).inv) (tube_inv_tube hdet)

/-- The map of space given by a path of blocks that carry the open square into itself carries
the open cube into itself. -/
theorem tube_mem_openCube {P : ℝ → Block} (hm : ∀ t, ∀ p ∈ openSquare, (P t).app p ∈ openSquare)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ openCube) : tube P p ∈ openCube :=
  ⟨hm _ _ hp.1, hp.2⟩

/-- The velocity of a curve followed by the map of space given by a smooth path of blocks. -/
theorem deriv_tube_comp {P : ℝ → Block} (hP : ContDiff ℝ ∞ P) {γ : ℝ → ℝ × ℝ × ℝ} {s : ℝ}
    (hγ : DifferentiableAt ℝ γ s) :
    deriv (fun s => tube P (γ s)) s = fderiv ℝ (tube P) (γ s) (deriv γ s) :=
  ((((contDiff_tube hP).differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt
    s hγ.hasDerivAt).deriv

/-- The derivative of a map followed by the map of space given by a smooth path of blocks. -/
theorem fderiv_tube_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : ℝ → Block}
    (hP : ContDiff ℝ ∞ P) {f : E → ℝ × ℝ × ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (d : E) :
    fderiv ℝ (fun y => tube P (f y)) x d = fderiv ℝ (tube P) (f x) (fderiv ℝ f x d) := by
  have h := (((contDiff_tube hP).differentiable (by simp)).differentiableAt.hasFDerivAt).comp x
    hf.hasFDerivAt
  show fderiv ℝ (tube P ∘ f) x d = _
  rw [h.fderiv]
  rfl

/-- Applying the linear parts of a smooth family of blocks to a smooth family of vectors gives
a smooth family of vectors. -/
theorem contDiff_lin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : E → Block}
    {w : E → ℝ × ℝ} (hm : ContDiff ℝ ∞ m) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (fun x => (m x).lin (w x)) := by
  unfold lin
  exact (hw.fst.smul hm.snd.fst).add (hw.snd.smul hm.snd.snd)

/-- A smooth vector field along a smooth curve, carried by the derivative of the map of space
given by a smooth path of blocks, is smooth. -/
theorem contDiff_fderiv_tube_comp {P : ℝ → Block} (hP : ContDiff ℝ ∞ P) {γ ν : ℝ → ℝ × ℝ × ℝ}
    (hγ : ContDiff ℝ ∞ γ) (hν : ContDiff ℝ ∞ ν) :
    ContDiff ℝ ∞ (fun s => fderiv ℝ (tube P) (γ s) (ν s)) := by
  have hP' : ContDiff ℝ ∞ (deriv P) := (contDiff_infty_iff_deriv.1 hP).2
  have hh : ContDiff ℝ ∞ (fun s => (γ s).2.2) := hγ.snd.snd
  have h1 : ContDiff ℝ ∞ (fun s => (P (γ s).2.2).lin ((ν s).1, (ν s).2.1)) :=
    contDiff_lin (hP.comp hh) (hν.fst.prodMk hν.snd.fst)
  have h2 : ContDiff ℝ ∞ (fun s => (deriv P (γ s).2.2).app ((γ s).1, (γ s).2.1)) :=
    contDiff_app (hP'.comp hh) (hγ.fst.prodMk hγ.snd.fst)
  have e : (fun s => fderiv ℝ (tube P) (γ s) (ν s)) = fun s =>
      ((((P (γ s).2.2).lin ((ν s).1, (ν s).2.1)).1, ((P (γ s).2.2).lin ((ν s).1, (ν s).2.1)).2,
        (ν s).2.2) : ℝ × ℝ × ℝ) + (ν s).2.2 •
        ((((deriv P (γ s).2.2).app ((γ s).1, (γ s).2.1)).1,
          ((deriv P (γ s).2.2).app ((γ s).1, (γ s).2.1)).2, (0 : ℝ)) : ℝ × ℝ × ℝ) :=
    funext fun s => fderiv_tube_eq hP _ _
  rw [e]
  exact (h1.fst.prodMk (h1.snd.prodMk hν.snd.snd)).add
    (hν.snd.snd.smul (h2.fst.prodMk (h2.snd.prodMk contDiff_const)))

end Block

/-- A curve attached to a base of a square stays attached when both are moved by the map of
space given by a smooth path of blocks that preserve orientation. -/
theorem IsLegAt.tube {γ ν : ℝ → ℝ × ℝ × ℝ} {κ : ℝ × ℝ → ℝ × ℝ × ℝ} {e top : Bool} {x : ℝ}
    {P : ℝ → Block} (hP : ContDiff ℝ ∞ P) (hdet : ∀ t, 0 < (P t).det)
    (hγ : Differentiable ℝ γ) (hκ : Differentiable ℝ κ) (h : IsLegAt γ ν κ e top x) :
    IsLegAt (fun s => Block.tube P (γ s)) (fun s => fderiv ℝ (Block.tube P) (γ s) (ν s))
      (fun q => Block.tube P (κ q)) e top x := by
  obtain ⟨h1, ⟨a, b, hb, h2⟩, h3⟩ := h
  refine ⟨by simp only [h1], ⟨a, b, hb, ?_⟩, ?_⟩
  · rw [Block.deriv_tube_comp hP (hγ _), Block.fderiv_tube_comp hP (hκ _),
      Block.fderiv_tube_comp hP (hκ _), ← map_smul, h2, h1, map_add, map_smul, map_smul]
  · show 0 < det3 (fderiv ℝ (fun q => Block.tube P (κ q)) (x, level top) (1, 0))
      (fderiv ℝ (fun q => Block.tube P (κ q)) (x, level top) (0, 1))
      (fderiv ℝ (Block.tube P) (γ (level e)) (ν (level e)))
    rw [Block.fderiv_tube_comp hP (hκ _), Block.fderiv_tube_comp hP (hκ _), h1,
      Block.det3_fderiv_tube hP]
    exact mul_pos (hdet _) h3

/-- A curve that ends vertically at a point of a face of the cube still does so when it is
moved by the map of space given by a smooth path of blocks that rests near the height of the
face, at the moved point with the moved framing. -/
theorem IsVerticalEnd.tube {γ ν : ℝ → ℝ × ℝ × ℝ} {e top : Bool} {p v : ℝ × ℝ} {P : ℝ → Block}
    (hP : ContDiff ℝ ∞ P) (hc : ∀ᶠ t in 𝓝 (level top), P t = P (level top))
    (hγ : Continuous γ) (h : IsVerticalEnd γ ν e top p v) :
    IsVerticalEnd (fun s => Block.tube P (γ s)) (fun s => fderiv ℝ (Block.tube P) (γ s) (ν s))
      e top ((P (level top)).app p) ((P (level top)).lin v) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hfr : ∀ q : ℝ × ℝ × ℝ, P q.2.2 = P (level top) → ∀ w : ℝ × ℝ,
      fderiv ℝ (Block.tube P) q (w.1, w.2, 0) =
        (((P (level top)).lin w).1, ((P (level top)).lin w).2, 0) := by
    intro q hq w
    rw [Block.fderiv_tube_eq hP, hq]
    simp [Block.linTube_apply]
  have hh : (γ (level e)).2.2 = level top := by rw [h1]
  refine ⟨?_, ?_, ?_⟩
  · simp only [h1]
    rfl
  · show fderiv ℝ (Block.tube P) (γ (level e)) (ν (level e)) = _
    rw [h2, hfr _ (by rw [hh])]
  · have hheight : ∀ᶠ s in 𝓝[Icc 0 1] (level e), P (γ s).2.2 = P (level top) := by
      have hlim : Filter.Tendsto (fun s => (γ s).2.2) (𝓝 (level e)) (𝓝 (level top)) := by
        have hcont : Continuous fun s => (γ s).2.2 := continuous_snd.snd.comp hγ
        have := hcont.continuousAt (x := level e)
        rwa [ContinuousAt, hh] at this
      exact (hlim.eventually hc).filter_mono nhdsWithin_le_nhds
    filter_upwards [h3, hheight] with s hs hPs
    refine ⟨?_, ?_, ?_⟩
    · show ((P (γ s).2.2).app ((γ s).1, (γ s).2.1)).1 = _
      rw [hPs, hs.1, hs.2.1]
    · show ((P (γ s).2.2).app ((γ s).1, (γ s).2.1)).2 = _
      rw [hPs, hs.1, hs.2.1]
    · show fderiv ℝ (Block.tube P) (γ s) (ν s) =
        fderiv ℝ (Block.tube P) (γ (level e)) (ν (level e))
      rw [hs.2.2, h2, hfr _ hPs, hfr _ (by rw [hh])]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

/-- A diagram moved by the map of space given by a smooth path of blocks that preserve
orientation, carry the open square into itself and rest near the heights `0` and `1`: a diagram
from the bottom moved by the block of height `0` to the top moved by the block of height `1`. -/
def moveAlong (F : Diagram A B) {P : ℝ → Block} (hP : ContDiff ℝ ∞ P)
    (hdet : ∀ t, 0 < (P t).det) (hm : ∀ t, ∀ p ∈ openSquare, (P t).app p ∈ openSquare)
    (hc : ∀ top, ∀ᶠ t in 𝓝 (level top), P t = P (level top)) :
    Diagram (A.moveBy (P 0) (hdet 0) (hm 0)) (B.moveBy (P 1) (hdet 1) (hm 1)) where
  graph := F.graph
  colouring := F.colouring
  strand r s := Block.tube P (F.strand r s)
  framing r s := fderiv ℝ (Block.tube P) (F.strand r s) (F.framing r s)
  plaque c q := Block.tube P (F.plaque c q)
  boundary_covered top a ha := by
    have ha' : ∃ a₀ ∈ (if top then B else A).pts,
        a = ((P (level top)).app a₀.1, (P (level top)).lin a₀.2.1, a₀.2.2) := by
      cases top
      · obtain ⟨a₀, h₀, rfl⟩ := ha
        exact ⟨a₀, h₀, by simp [level]⟩
      · obtain ⟨a₀, h₀, rfl⟩ := ha
        exact ⟨a₀, h₀, by simp [level]⟩
    obtain ⟨a₀, h₀, rfl⟩ := ha'
    obtain ⟨b, hb, hb'⟩ := F.boundary_covered top a₀ h₀
    exact ⟨b, hb, by rw [hb']; rfl⟩
  plaque_upward c q hq := by
    rw [Block.fderiv_tube_comp hP
      (((F.plaque_contDiff c).differentiable (by simp)).differentiableAt),
      Block.fderiv_tube_height hP]
    exact F.plaque_upward c q hq
  strand_contDiff r := (Block.contDiff_tube hP).comp (F.strand_contDiff r)
  framing_contDiff r :=
    Block.contDiff_fderiv_tube_comp hP (F.strand_contDiff r) (F.framing_contDiff r)
  plaque_contDiff c := (Block.contDiff_tube hP).comp (F.plaque_contDiff c)
  framing_independent r s hs := by
    rw [Block.deriv_tube_comp hP
      (((F.strand_contDiff r).differentiable (by simp)).differentiableAt)]
    have h := LinearIndependent.pair_iff.1 (F.framing_independent r s hs)
    refine LinearIndependent.pair_iff.2 fun a b hab => h a b ?_
    apply Block.fderiv_tube_injective hP (fun t => (hdet t).ne') (F.strand r s)
    rw [map_add, map_smul, map_smul, map_zero]
    exact hab
  plaque_immersion c q hq := by
    intro x y hxy
    rw [Block.fderiv_tube_comp hP
      (((F.plaque_contDiff c).differentiable (by simp)).differentiableAt),
      Block.fderiv_tube_comp hP
      (((F.plaque_contDiff c).differentiable (by simp)).differentiableAt)] at hxy
    exact F.plaque_immersion c q hq
      (Block.fderiv_tube_injective hP (fun t => (hdet t).ne') _ hxy)
  annular_periodic r hr :=
    ⟨fun s => by simp only [(F.annular_periodic r hr).1 s],
      fun s => by simp only [(F.annular_periodic r hr).1 s, (F.annular_periodic r hr).2 s]⟩
  strand_injective r r' s s' hs hs' h :=
    F.strand_injective r r' s s' hs hs' (Block.tube_injective (fun t => (hdet t).ne') h)
  plaque_injective c c' q q' hq hq' h :=
    F.plaque_injective c c' q q' hq hq' (Block.tube_injective (fun t => (hdet t).ne') h)
  strand_plaque r c s q hs hq h :=
    F.strand_plaque r c s q hs hq (Block.tube_injective (fun t => (hdet t).ne') h)
  legs_attached c top := by
    obtain ⟨xs, h1, h2, h3⟩ := F.legs_attached c top
    exact ⟨xs, h1, h2, h3.imp fun b x hb => hb.tube hP hdet
      ((F.strand_contDiff b.1).differentiable (by simp))
      ((F.plaque_contDiff c).differentiable (by simp))⟩
  strand_mem_openCube r s hs h := Block.tube_mem_openCube hm (F.strand_mem_openCube r s hs h)
  plaque_mem_openCube c q hq := Block.tube_mem_openCube hm (F.plaque_mem_openCube c q hq)
  free_end b hb := by
    obtain ⟨top, a, ha, h1, h2, h3⟩ := F.free_end b hb
    refine ⟨top, ((P (level top)).app a.1, (P (level top)).lin a.2.1, a.2.2), ?_, h1, h2,
      h3.tube hP (hc top) (F.strand_contDiff b.1).continuous⟩
    cases top
    · exact ⟨a, ha, by simp [level]⟩
    · exact ⟨a, ha, by simp [level]⟩

/-- The figure of a diagram moved along a path of blocks is the image of the figure of the
diagram under the map of space given by the path. -/
theorem figure_moveAlong (F : Diagram A B) {P : ℝ → Block} (hP : ContDiff ℝ ∞ P)
    (hdet : ∀ t, 0 < (P t).det) (hm : ∀ t, ∀ p ∈ openSquare, (P t).app p ∈ openSquare)
    (hc : ∀ top, ∀ᶠ t in 𝓝 (level top), P t = P (level top)) :
    (F.moveAlong hP hdet hm hc).figure = F.figure.map (Block.tube P) := by
  refine Prod.ext ?_ ?_
  · ext z
    simp only [figure, Figure.map, strandFigure, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
      refine ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, ?_⟩
      simp only [moveAlong, map_add, map_smul]
      rw [Block.deriv_tube_comp hP
        (((F.strand_contDiff r).differentiable (by simp)).differentiableAt)]
    · rintro ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
      refine ⟨r, s, hs, a, ha, b, hb, c, ?_⟩
      simp only [moveAlong, map_add, map_smul]
      rw [Block.deriv_tube_comp hP
        (((F.strand_contDiff r).differentiable (by simp)).differentiableAt)]
  · show (F.moveAlong hP hdet hm hc).couponFigure = _
    simp only [figure, Figure.map, couponFigure]
    rw [← range_comp]
    rfl

end Diagram

/-!
## Families of diagrams inside the tubes of a path of block configurations
-/

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of finitely many objects, each moved by one block of a block configuration, form
an object. -/
theorem Boundary.exists_pts_eq_biUnion_movePt {κ : Type*} (A : κ → Boundary C) {c : κ → Block}
    (hc : Block.IsConfig c) (s : Finset κ) :
    ∃ X : Boundary C, X.pts = ⋃ j ∈ s, Boundary.movePt (c j) '' (A j).pts := by
  refine ⟨{ pts := ⋃ j ∈ s, Boundary.movePt (c j) '' (A j).pts
            finite := s.finite_toSet.biUnion fun j _ => (A j).finite.image _
            mem_openSquare := ?_
            framing_ne_zero := ?_
            position_injective := ?_ }, rfl⟩
  · intro a ha
    simp only [mem_iUnion, mem_image] at ha
    obtain ⟨j, -, a₀, h₀, rfl⟩ := ha
    exact hc.2.1 j _ ((A j).mem_openSquare a₀ h₀)
  · intro a ha
    simp only [mem_iUnion, mem_image] at ha
    obtain ⟨j, -, a₀, h₀, rfl⟩ := ha
    intro h
    refine (A j).framing_ne_zero a₀ h₀ (Block.lin_injective (hc.1 j).ne' ?_)
    rw [Block.lin_zero]
    exact h
  · intro a ha b hb hab
    simp only [mem_iUnion, mem_image] at ha hb
    obtain ⟨j, -, a₀, h₀, rfl⟩ := ha
    obtain ⟨j', -, b₀, h₀', rfl⟩ := hb
    by_cases hj : j = j'
    · subst hj
      have h1 : a₀.1 = b₀.1 := Block.app_injective (hc.1 j).ne' hab
      rw [(A j).position_injective a₀ h₀ b₀ h₀' h1]
    · exact absurd hab (hc.2.2 j j' hj _ ((A j).mem_openSquare a₀ h₀) _
        ((A j').mem_openSquare b₀ h₀'))

/-- A path of block configurations rests near the heights `0` and `1`. -/
theorem Block.IsPath.eventually_eq {κ : Type*} [Fintype κ] {P : ℝ → κ → Block}
    (hP : Block.IsPath P) (top : Bool) : ∀ᶠ t in 𝓝 (level top), P t = P (level top) := by
  obtain ⟨δ, hδ, h0, h1⟩ := hP.const_near
  cases top
  · have h : ∀ᶠ t : ℝ in 𝓝 (level false), t < δ := Iio_mem_nhds (by simpa [level] using hδ)
    filter_upwards [h] with t ht
    rw [h0 t ht.le]
    simp [level]
  · have h : ∀ᶠ t : ℝ in 𝓝 (level true), 1 - δ < t :=
      Ioi_mem_nhds (by simp only [level, if_true]; exact sub_lt_self _ hδ)
    filter_upwards [h] with t ht
    rw [h1 t ht.le]
    simp [level]

/-- The points of a diagram whose figure is the union of the images of the figures of a family
of diagrams under maps of space are images of points of the diagrams of the family. -/
theorem Diagram.exists_of_mem_support_of_figure_eq_biSup {κ : Type*} {A B : κ → Boundary C}
    (D : ∀ j, Diagram (A j) (B j)) (f : κ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (s : Finset κ)
    {X Y : Boundary C} (E : Diagram X Y) (hE : E.figure = ⨆ j ∈ s, (D j).figure.map (f j))
    {p : ℝ × ℝ × ℝ} (hp : p ∈ E.support) : ∃ j ∈ s, ∃ q ∈ (D j).support, p = f j q := by
  rw [Diagram.mem_support_iff_figure, hE] at hp
  rcases hp with ⟨z, hz, rfl⟩ | ⟨w, hw, q, rfl⟩
  · simp only [Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion] at hz
    obtain ⟨j, hj, z₀, hz₀, rfl⟩ := hz
    exact ⟨j, hj, _, (D j).fst_mem_support_of_mem_figure hz₀, rfl⟩
  · simp only [Prod.snd_iSup, iSup_eq_iUnion, mem_iUnion] at hw
    obtain ⟨j, hj, w₀, hw₀, rfl⟩ := hw
    exact ⟨j, hj, _, (D j).apply_mem_support_of_mem_figure hw₀ q, rfl⟩

/-- A diagram inside the tube of one block of a path of block configurations has no point in common
with a diagram formed by diagrams inside the tubes of other blocks. -/
theorem Diagram.disjoint_support_of_tubes {κ : Type} [Fintype κ] {A B : κ → Boundary C}
    (D : ∀ j, Diagram (A j) (B j)) {P : ℝ → κ → Block} (hP : Block.IsPath P) {s : Finset κ} {a : κ}
    (ha : a ∉ s) {X Y X' Y' : Boundary C} (E : Diagram X Y)
    (hE : E.figure = ⨆ j ∈ s, (D j).figure.map (Block.tube fun t => P t j))
    (F : Diagram (A a) (B a)) (G : Diagram X' Y')
    (hG : G.figure = F.figure.map (Block.tube fun t => P t a)) : Disjoint E.support G.support := by
  refine disjoint_left.2 fun p hp hp' => ?_
  obtain ⟨j, hj, q, hq, rfl⟩ := Diagram.exists_of_mem_support_of_figure_eq_biSup D _ s E hE hp
  rw [Diagram.support_eq_image_of_figure_eq F G hG] at hp'
  obtain ⟨q', hq', heq⟩ := hp'
  have hja : j ≠ a := fun h => ha (h ▸ hj)
  have ht : q'.2.2 = q.2.2 := by
    have h3 : (Block.tube (fun t => P t a) q').2.2 = (Block.tube (fun t => P t j) q).2.2 :=
      congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) heq
    exact h3
  have hpos : (P q.2.2 j).app (q.1, q.2.1) = (P q.2.2 a).app (q'.1, q'.2.1) := by
    have h1 : ((P q'.2.2 a).app (q'.1, q'.2.1)).1 = ((P q.2.2 j).app (q.1, q.2.1)).1 :=
      congrArg (fun z : ℝ × ℝ × ℝ => z.1) heq
    have h2 : ((P q'.2.2 a).app (q'.1, q'.2.1)).2 = ((P q.2.2 j).app (q.1, q.2.1)).2 :=
      congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) heq
    rw [ht] at h1 h2
    exact Prod.ext h1.symm h2.symm
  exact (hP.isConfig q.2.2).2.2 j a hja _
    ((D j).mem_openSquare_and_mem_Icc_of_mem_support hq).1 _
    (F.mem_openSquare_and_mem_Icc_of_mem_support hq').1 hpos

/-- Finitely many diagrams, each carried along the path of one block of a path of block
configurations, form one diagram: its figure is the union of the images of their figures. This
is the version for the blocks of a finite set of indices. -/
theorem exists_diagram_tubes_finset {κ : Type} [Fintype κ] {A B : κ → Boundary C}
    (D : ∀ j, Diagram (A j) (B j)) {P : ℝ → κ → Block} (hP : Block.IsPath P) (s : Finset κ)
    (X Y : Boundary C) (hX : X.pts = ⋃ j ∈ s, Boundary.movePt (P 0 j) '' (A j).pts)
    (hY : Y.pts = ⋃ j ∈ s, Boundary.movePt (P 1 j) '' (B j).pts) :
    ∃ E : Diagram X Y, E.figure = ⨆ j ∈ s, (D j).figure.map (Block.tube fun t => P t j) := by
  classical
  induction s using Finset.induction_on generalizing X Y with
  | empty =>
    have hQ : Block.IsPath (fun (_ : ℝ) (_ : Empty) => Block.one) :=
      ⟨contDiff_const, fun _ => ⟨fun i => i.elim, fun i => i.elim, fun i => i.elim⟩,
        ⟨1, one_pos, fun _ _ => rfl, fun _ _ => rfl⟩⟩
    obtain ⟨E, hE⟩ := exists_diagram_tubeFigure (fun i : Empty => i.elim) hQ X Y
      (by simpa using hX) (by simpa using hY)
    refine ⟨E, hE.trans ?_⟩
    simp
  | insert a s ha ih =>
    obtain ⟨X₁, hX₁⟩ := Boundary.exists_pts_eq_biUnion_movePt A (hP.isConfig 0) s
    obtain ⟨Y₁, hY₁⟩ := Boundary.exists_pts_eq_biUnion_movePt B (hP.isConfig 1) s
    obtain ⟨E₁, hE₁⟩ := ih X₁ Y₁ hX₁ hY₁
    have hPa : ContDiff ℝ ∞ fun t => P t a := contDiff_pi.1 hP.contDiff a
    have hdet : ∀ t, 0 < (P t a).det := fun t => (hP.isConfig t).1 a
    have hm : ∀ t, ∀ p ∈ openSquare, (P t a).app p ∈ openSquare := fun t => (hP.isConfig t).2.1 a
    have hc : ∀ top, ∀ᶠ t in 𝓝 (level top), P t a = P (level top) a := fun top => by
      filter_upwards [hP.eventually_eq top] with t ht
      rw [ht]
    set G := (D a).moveAlong hPa hdet hm hc with hG
    have hGfig : G.figure = (D a).figure.map (Block.tube fun t => P t a) :=
      (D a).figure_moveAlong hPa hdet hm hc
    have hdisj : Disjoint E₁.support G.support :=
      Diagram.disjoint_support_of_tubes D hP ha E₁ hE₁ (D a) G hGfig
    have hX' : X.pts = X₁.pts ∪ ((A a).moveBy (P 0 a) (hdet 0) (hm 0)).pts := by
      rw [hX, hX₁, Finset.set_biUnion_insert, union_comm]
      rfl
    have hY' : Y.pts = Y₁.pts ∪ ((B a).moveBy (P 1 a) (hdet 1) (hm 1)).pts := by
      rw [hY, hY₁, Finset.set_biUnion_insert, union_comm]
      rfl
    refine ⟨E₁.union G hdisj hX' hY', ?_⟩
    rw [Diagram.figure_union, hE₁, hGfig, Finset.iSup_insert, sup_comm]

/-- Finitely many diagrams, each carried along the path of one block of a path of block
configurations, form one diagram: its figure is the union of the images of their figures, its
bottom consists of their bottoms moved by the blocks of height `0`, and its top of their tops
moved by the blocks of height `1`. -/
theorem exists_diagram_tubes {κ : Type} [Fintype κ] {A B : κ → Boundary C}
    (D : ∀ j, Diagram (A j) (B j)) {P : ℝ → κ → Block} (hP : Block.IsPath P)
    (X Y : Boundary C) (hX : X.pts = ⋃ j, Boundary.movePt (P 0 j) '' (A j).pts)
    (hY : Y.pts = ⋃ j, Boundary.movePt (P 1 j) '' (B j).pts) :
    ∃ E : Diagram X Y, E.figure = ⨆ j, (D j).figure.map (Block.tube fun t => P t j) := by
  obtain ⟨E, hE⟩ := exists_diagram_tubes_finset D hP Finset.univ X Y (by simpa using hX)
    (by simpa using hY)
  exact ⟨E, by simpa using hE⟩

end RibbonGraphB

end
