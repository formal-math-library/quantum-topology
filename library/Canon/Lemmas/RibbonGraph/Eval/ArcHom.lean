/-
Morphisms of the category of ribbon diagrams over the square that are classes of diagrams
without coupons and without annular ribbons, and the induction on the points of a centred object
along isomorphisms of this kind.
-/
import Canon.Lemmas.RibbonGraph.BraidHom
import Canon.Lemmas.RibbonGraph.Eval.Slides
import Canon.Lemmas.RibbonGraph.TubePoints

/-!
# Morphisms given by arcs

A morphism of the category of ribbon diagrams over the square *consists of arcs* when it is the
class of a diagram without coupons and without annular ribbons. A diagram whose figure has no
coupon and whose ribbons are nowhere horizontal is of this kind: along an annular ribbon the
height returns to its value, so the ribbon is horizontal somewhere. The diagrams swept out by
moving points and the crossings are such diagrams. Hence the isomorphism that splits a lowest
point off an object and the braidings consist of arcs, and the induction on the points of a
centred object needs isomorphisms of this kind only.

## Main definitions and results

* `RibbonGraphB.Diagram.annular_eq_false_of_figure`: a diagram whose ribbons are nowhere
  horizontal has no annular ribbon.
* `RibbonGraphB.RibbonCat.IsArcHom`: a morphism consists of arcs.
* `RibbonGraphB.RibbonCat.isArcHom_braidHom`: the braidings consist of arcs.
* `RibbonGraphB.RibbonCat.induction_points_centred_of_arcs`,
  `RibbonGraphB.RibbonCat.induction_points_centred`: induction on the points of a centred
  object.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe w v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A diagram whose ribbons are nowhere horizontal has no annular ribbon: along an annular
ribbon the height takes the same value at the parameters `0` and `1`, so its derivative
vanishes in between. -/
theorem Diagram.annular_eq_false_of_figure {A B : Boundary C} (E : Diagram A B)
    (h : ∀ z ∈ E.figure.1, z.2.1.2.2 ≠ 0) (r : Fin E.graph.ribbons) :
    E.graph.annular r = false := by
  by_contra hr
  have hr' : E.graph.annular r = true := by simpa using hr
  have hd : ∀ s, HasDerivAt (fun s => (E.strand r s).2.2) (deriv (E.strand r) s).2.2 s :=
    fun s => (((E.strand_contDiff r).differentiable (by simp)).differentiableAt.hasDerivAt).snd.snd
  have h01 : (E.strand r 0).2.2 = (E.strand r 1).2.2 := by
    have := (E.annular_periodic r hr').1 0
    rw [zero_add] at this
    rw [this]
  obtain ⟨c, hc, hc0⟩ := exists_hasDerivAt_eq_zero (f := fun s => (E.strand r s).2.2)
    (f' := fun s => (deriv (E.strand r) s).2.2) zero_lt_one
    (continuous_snd.comp (continuous_snd.comp (E.strand_contDiff r).continuous)).continuousOn
    h01 fun s _ => hd s
  have hz : (E.strand r c, (1 * outward (E.graph.dir r)) • deriv (E.strand r) c,
      (1 : ℝ) • E.framing r c + (0 : ℝ) • deriv (E.strand r) c, E.colouring.ribbon r) ∈
      E.figure.1 := ⟨r, c, Ioo_subset_Icc_self hc, 1, one_pos, 1, one_pos, 0, rfl⟩
  apply h _ hz
  show ((1 * outward (E.graph.dir r)) • deriv (E.strand r) c).2.2 = 0
  rw [Prod.smul_snd, Prod.smul_snd, smul_eq_mul, hc0, mul_zero]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The world lines of moving points are nowhere horizontal. -/
theorem MovingPoints.ne_zero_of_mem_figure {ι : Type w} (W : MovingPoints ι C) :
    ∀ z ∈ W.figure.1, z.2.1.2.2 ≠ 0 := by
  rintro _ ⟨i, s, -, a, ha, b, -, c, rfl⟩
  show a * outward (W.dir i) * 1 ≠ 0
  cases W.dir i <;> simp [outward, ha.ne']

namespace Boundary

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The vertical ribbons over an object, carried along a smooth path of blocks, are nowhere
horizontal. -/
theorem ne_zero_of_mem_tubeFigure (A : Boundary C) {P : ℝ → Block} (hP : ContDiff ℝ ∞ P) :
    ∀ z ∈ (A.tubeFigure P).1, z.2.1.2.2 ≠ 0 := by
  rintro _ ⟨_, ⟨a, -, t, -, x, hx, y, -, w, rfl⟩, rfl⟩
  show (fderiv ℝ (Block.tube P) _ (0, 0, x * outward a.2.2.2)).2.2 ≠ 0
  rw [Block.fderiv_tube_height hP]
  show x * outward a.2.2.2 ≠ 0
  cases a.2.2.2 <;> simp [outward, hx.ne']

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The ribbons of the crossing of two objects are nowhere horizontal. -/
theorem ne_zero_of_mem_braidFigure (A B : Boundary C) :
    ∀ z ∈ (Boundary.braidFigure A B).1, z.2.1.2.2 ≠ 0 := by
  rintro z (hz | hz)
  · exact A.ne_zero_of_mem_tubeFigure (Block.contDiff_cross _ _ _) z hz
  · exact B.ne_zero_of_mem_tubeFigure (Block.contDiff_cross _ _ _) z hz

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The figure of the crossing of two objects has no coupon. -/
theorem braidFigure_snd (A B : Boundary C) : (Boundary.braidFigure A B).2 = ∅ := by
  show (A.tubeFigure _).2 ∪ (B.tubeFigure _).2 = ∅
  rw [tubeFigure_snd, tubeFigure_snd, Set.union_empty]

end Boundary

namespace RibbonCat

variable (k : Type w) [CommRing k]

/-- A morphism of the category of ribbon diagrams over the square *consists of arcs* when it is
the class of a diagram without coupons and without annular ribbons. -/
def IsArcHom {A B : Boundary C} (f : RibbonCat.Hom k A B) : Prop :=
  ∃ D : Diagram A B, D.graph.coupons = 0 ∧ (∀ r, D.graph.annular r = false) ∧ f = D.toHom k

/-- The class of a diagram whose figure has no coupon and whose ribbons are nowhere horizontal
consists of arcs. -/
theorem isArcHom_toHom_of_figure {A B : Boundary C} (E : Diagram A B) (h0 : E.figure.2 = ∅)
    (h : ∀ z ∈ E.figure.1, z.2.1.2.2 ≠ 0) : IsArcHom k (E.toHom k) :=
  ⟨E, E.coupons_eq_zero_of_figure h0, E.annular_eq_false_of_figure h, rfl⟩

/-- The braiding of two objects consists of arcs. -/
theorem isArcHom_braidHom (A B : Boundary C) : IsArcHom k (braidHom k A B) := by
  obtain ⟨E, hE⟩ := exists_diagram_braiding A B
  rw [braidHom_eq k A B hE]
  refine isArcHom_toHom_of_figure k E ?_ ?_
  · rw [hE, Boundary.braidFigure_snd]
  · rw [hE]
    exact Boundary.ne_zero_of_mem_braidFigure A B

/-- **Splitting off a lowest point, by arcs.** The two mutually inverse morphisms between an
object and the juxtaposition of a single point at the centre of the square with the object
without one of its lowest points consist of arcs. -/
theorem exists_isArcHom_point_tensor_erase (A : Boundary C)
    {a₀ : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (ha₀ : a₀ ∈ A.pts) (hmin : ∀ b ∈ A.pts, a₀.1.2 ≤ b.1.2)
    {P : Boundary C} (hP : P.pts = {((1 / 2, 1 / 2), (1, 0), a₀.2.2.1, a₀.2.2.2)}) :
    ∃ (f : RibbonCat.Hom k A (P.tensor (A.erase a₀)))
      (g : RibbonCat.Hom k (P.tensor (A.erase a₀)) A), IsArcHom k f ∧ IsArcHom k g ∧
      stackHom k f g = idHom k A ∧ stackHom k g f = idHom k (P.tensor (A.erase a₀)) := by
  obtain ⟨W, E, E', hE, hE', h, h'⟩ := exists_movingPoints_point_tensor_erase k A ha₀ hmin hP
  refine ⟨E.toHom k, E'.toHom k, isArcHom_toHom_of_figure k E ?_ ?_,
    isArcHom_toHom_of_figure k E' ?_ ?_, h, h'⟩
  · rw [hE]
    rfl
  · rw [hE]
    exact W.ne_zero_of_mem_figure
  · rw [hE']
    rfl
  · rw [hE']
    exact W.rev.ne_zero_of_mem_figure

attribute [local instance] RibbonCat.monoidalCategory

/-- **Induction on the points of a centred object, along arcs.** A property of the centred
objects of the category of ribbon diagrams over the square holds for every centred object as
soon as it holds for the empty object, passes from a centred object `B` to the juxtaposition of
`B` with an object that has a single point, at the centre of the square and framed by the first
coordinate direction, on its left, and passes along the isomorphisms of centred objects that
consist, with their inverses, of arcs. -/
theorem induction_points_centred_of_arcs {motive : (centred k C).FullSubcategory → Prop}
    (empty : motive (𝟙_ _))
    (tensor : ∀ (P B : (centred k C).FullSubcategory) (X : C) (d : Bool),
      Boundary.pts P.obj = {((1 / 2, 1 / 2), (1, 0), X, d)} → motive B → motive (P ⊗ B))
    (iso : ∀ (A B : (centred k C).FullSubcategory) (i : A ≅ B), IsArcHom k i.hom.hom →
      IsArcHom k i.inv.hom → motive A → motive B)
    (A : (centred k C).FullSubcategory) : motive A := by
  suffices h : ∀ (n : ℕ) (A : Boundary C) (hA : A.IsCentred), A.pts.ncard = n →
      motive ⟨A, hA⟩ from h _ A.obj A.property rfl
  intro n
  induction n with
  | zero =>
    intro A hA h0
    have hA0 : A = Boundary.empty :=
      Boundary.eq_of_pts_eq ((Set.ncard_eq_zero A.finite).1 h0)
    subst hA0
    exact empty
  | succ n ih =>
    intro A hA hn
    have hne : A.pts.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨a₀, ha₀, hmin⟩ := Set.exists_min_image A.pts (fun a => a.1.2) A.finite hne
    have hP : (Boundary.point (1 / 2, 1 / 2) half_mem_openSquare a₀.2.2.1 a₀.2.2.2).pts =
        {((1 / 2, 1 / 2), (1, 0), a₀.2.2.1, a₀.2.2.2)} := rfl
    obtain ⟨f, g, hf, hg, hfg, hgf⟩ := exists_isArcHom_point_tensor_erase k A ha₀ hmin hP
    have hB : motive ⟨A.erase a₀, hA.erase a₀⟩ := ih _ _ (by
      show (A.pts \ {a₀}).ncard = n
      rw [Set.ncard_sdiff_singleton_of_mem ha₀, hn]
      rfl)
    let P' : (centred k C).FullSubcategory := ⟨_, Boundary.isCentred_of_pts_eq_singleton hP⟩
    let B' : (centred k C).FullSubcategory := ⟨A.erase a₀, hA.erase a₀⟩
    have hPB : motive (P' ⊗ B') := tensor P' B' _ _ hP hB
    let e : (P' ⊗ B').obj ≅ (⟨A, hA⟩ : (centred k C).FullSubcategory).obj :=
      ⟨g, f, hgf, hfg⟩
    exact iso _ _ ((centred k C).isoMk e) hg hf hPB

/-- **Induction on the points of a centred object.** A property of the centred objects of the
category of ribbon diagrams over the square holds for every centred object as soon as it holds
for the empty object, passes from a centred object `B` to the juxtaposition of `B` with an
object that has a single point, at the centre of the square and framed by the first coordinate
direction, on its left, and passes to isomorphic centred objects. -/
theorem induction_points_centred {motive : (centred k C).FullSubcategory → Prop}
    (empty : motive (𝟙_ _))
    (tensor : ∀ (P B : (centred k C).FullSubcategory) (X : C) (d : Bool),
      Boundary.pts P.obj = {((1 / 2, 1 / 2), (1, 0), X, d)} → motive B → motive (P ⊗ B))
    (iso : ∀ A B : (centred k C).FullSubcategory, Nonempty (A ≅ B) → motive A → motive B)
    (A : (centred k C).FullSubcategory) : motive A :=
  induction_points_centred_of_arcs k empty tensor (fun A B i _ _ => iso A B ⟨i⟩) A

end RibbonCat

end RibbonGraphB

end
