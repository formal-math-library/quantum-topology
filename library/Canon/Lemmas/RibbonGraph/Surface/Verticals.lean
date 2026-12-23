/-
The diagram of vertical ribbons over every boundary of a surface.
-/
import Canon.Lemmas.RibbonGraph.Surface.Category

/-!
# Vertical ribbons over a boundary

Over every open subset of an oriented surface, every boundary is the bottom and the top of a
diagram of vertical ribbons: one ribbon over each point, framed, coloured and directed as the
point. So the identities of the category of ribbon diagrams are morphisms of diagrams, and
wherever every two composable diagrams have a stack, every morphism of the category presented
by the diagrams is the morphism of one diagram.

## Main definitions

* `RibbonGraphB.strandsGraph`: the ribbon graph of finitely many ribbons and no coupon.
* `RibbonGraphB.SurfaceDiagram.verticals`: the diagram of vertical ribbons over a boundary.

## Main statements

* `RibbonGraphB.SurfaceDiagram.isVertical_verticals`: it consists of vertical ribbons.
* `RibbonGraphB.SurfaceDiagram.exists_isVertical`: every boundary has a diagram of vertical
  ribbons.
* `RibbonGraphB.SurfaceRibbonCat.mem_span_range_toHom`: where composable diagrams have stacks,
  the morphisms of the category of ribbon diagrams are the linear combinations of the morphisms
  of single diagrams.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

/-- The ribbon graph with `n` ribbons of directions `d`, with all bases free, and no coupon. -/
abbrev strandsGraph (n : ℕ) (d : Fin n → Bool) : RibbonGraphB where
  ribbons := n
  coupons := 0
  dir := d
  annular := fun _ => false
  legs := fun c => c.elim0
  legs_nodup := fun c => c.elim0
  legs_disjoint := fun c => c.elim0
  annular_not_leg := fun _ _ c => c.elim0

/-- All bases of the ribbon graph of finitely many ribbons are free. -/
theorem strandsGraph_isFree (n : ℕ) (d : Fin n → Bool)
    (b : Fin (strandsGraph n d).ribbons × Bool) : (strandsGraph n d).IsFree b :=
  ⟨rfl, fun c => c.elim0⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] {U : Opens M}

/-- An enumeration of the points of a boundary over a surface. -/
def SurfaceBoundary.enum (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) :
    Fin (Nat.card X.pts) ≃ X.pts :=
  haveI : Finite X.pts := X.finite.to_subtype
  (Finite.equivFin X.pts).symm

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]

/-- The diagram of the vertical ribbons over the points of a boundary of the surface `U`: one
ribbon over each point, framed and coloured as the point and directed upwards exactly when the
direction of the point is `+`. -/
def SurfaceDiagram.verticals (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) : SurfaceDiagram U X X where
  graph := strandsGraph (Nat.card X.pts) fun r => (X.enum r).1.2.2
  colouring := ⟨fun r => (X.enum r).1.2.1, fun c => c.elim0⟩
  strand := fun r s => ((X.enum r).1.1.proj, s)
  framing := fun r _ => (((X.enum r).1.1.snd : ℝ × ℝ).1, ((X.enum r).1.1.snd : ℝ × ℝ).2, 0)
  plaque := fun c => c.elim0
  boundary_covered := by
    intro top a ha
    have ha' : a ∈ X.pts := by cases top <;> exact ha
    refine ⟨(X.enum.symm ⟨a, ha'⟩, top), strandsGraph_isFree _ _ _, ?_⟩
    change ((X.enum (X.enum.symm ⟨a, ha'⟩)).1.1.proj, level top) = (a.1.proj, level top)
    rw [Equiv.apply_symm_apply]
  plaque_upward := fun c => c.elim0
  strand_contMDiff := fun _ => ⟨contMDiff_const, contDiff_id⟩
  framing_contMDiff := fun r =>
    ⟨(contMDiff_const : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞
      fun _ : ℝ => (X.enum r).1.1), contDiff_const⟩
  plaque_contMDiff := fun c => c.elim0
  framing_independent := by
    intro r s _
    have e : spaceDeriv (fun s : ℝ => (((X.enum r).1.1.proj, s) : M × ℝ)) s 1 = (0, 0, 1) := by
      unfold spaceDeriv
      rw [mfderiv_const]
      exact Prod.ext rfl (Prod.ext rfl (by simp))
    rw [e]
    have hv' : ((X.enum r).1.1.snd : ℝ × ℝ) ≠ 0 := X.framing_ne_zero _ (X.enum r).2
    exact linearIndependent_vertical hv' one_ne_zero
  plaque_immersion := fun c => c.elim0
  annular_periodic := by
    intro r hr
    exact absurd hr (by simp)
  strand_injective := by
    intro r r' s s' _ _ h
    have h1 : (X.enum r).1.1.proj = (X.enum r').1.1.proj := congrArg Prod.fst h
    have h2 : (X.enum r).1 = (X.enum r').1 :=
      X.position_injective _ (X.enum r).2 _ (X.enum r').2 h1
    exact ⟨X.enum.injective (Subtype.ext h2), Or.inl (congrArg Prod.snd h)⟩
  plaque_injective := fun c => c.elim0
  strand_plaque := fun _ c => c.elim0
  legs_attached := fun c => c.elim0
  strand_mem := by
    intro r s hs h
    have h0 : s ≠ 0 := h false (strandsGraph_isFree _ _ _)
    have h1 : s ≠ 1 := h true (strandsGraph_isFree _ _ _)
    exact ⟨X.mem_surface _ (X.enum r).2, lt_of_le_of_ne hs.1 (Ne.symm h0),
      lt_of_le_of_ne hs.2 h1⟩
  plaque_mem := fun c => c.elim0
  free_end := by
    rintro ⟨r, e⟩ -
    refine ⟨e, (X.enum r).1, by cases e <;> exact (X.enum r).2, rfl, ?_, rfl, rfl, ?_⟩
    · change (X.enum r).1.2.2 = ((e == (X.enum r).1.2.2) == e)
      generalize (X.enum r).1.2.2 = d
      cases e <;> cases d <;> rfl
    · exact Filter.Eventually.of_forall fun s => ⟨rfl, rfl⟩

/-- The diagram of the vertical ribbons over the points of a boundary consists of vertical
ribbons. -/
theorem SurfaceDiagram.isVertical_verticals (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) :
    (SurfaceDiagram.verticals X).IsVertical := by
  have e : ∀ (p : M) (s : ℝ), spaceDeriv (fun s : ℝ => ((p, s) : M × ℝ)) s 1 = (0, 0, 1) := by
    intro p s
    unfold spaceDeriv
    rw [mfderiv_const]
    exact Prod.ext rfl (Prod.ext rfl (by simp))
  refine Prod.ext ?_ ?_
  · ext z
    simp only [SurfaceDiagram.figure, SurfaceDiagram.verticals, SurfaceBoundary.cylinder,
      mem_ofPred_eq, e]
    constructor
    · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
      refine ⟨(X.enum r).1, (X.enum r).2, s, hs, a, ha, b, hb, c, ?_⟩
      simp
    · rintro ⟨a', ha', s, hs, a, ha, b, hb, c, rfl⟩
      obtain ⟨r, hr⟩ : ∃ r, (X.enum r).1 = a' :=
        ⟨_, congrArg Subtype.val (X.enum.apply_symm_apply ⟨a', ha'⟩)⟩
      subst hr
      refine ⟨r, s, hs, a, ha, b, hb, c, ?_⟩
      simp
  · ext w
    simp only [SurfaceDiagram.figure, SurfaceBoundary.cylinder, mem_range, mem_empty_iff_false,
      iff_false]
    rintro ⟨c, -⟩
    exact c.elim0

/-- Over every surface, every boundary is the bottom and the top of a diagram of vertical
ribbons. -/
theorem SurfaceDiagram.exists_isVertical (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) :
    ∃ E : SurfaceDiagram U X X, E.IsVertical :=
  ⟨SurfaceDiagram.verticals X, SurfaceDiagram.isVertical_verticals X⟩

/-- Over a surface on which every two composable diagrams have a stack, every morphism of the
category presented by the diagrams is the morphism of one diagram. -/
theorem surfaceSystem_exists_eq_homMk
    (hs : ∀ {X B Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (F : SurfaceDiagram U X B)
      (G : SurfaceDiagram U B Y), ∃ H, F.IsStack G H)
    {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    (f : (surfaceSystem U C).obj X ⟶ (surfaceSystem U C).obj Y) :
    ∃ T : SurfaceDiagram U X Y, f = (surfaceSystem U C).homMk T :=
  StackSystem.exists_eq_homMk (S := surfaceSystem U C) hs
    (fun A => SurfaceDiagram.exists_isVertical A) f

/-- Over a surface on which every two composable diagrams have a stack, every morphism of the
category of ribbon diagrams is a linear combination of morphisms of single diagrams. -/
theorem SurfaceRibbonCat.mem_span_range_toHom (k : Type w) [CommRing k]
    (hs : ∀ {X B Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (F : SurfaceDiagram U X B)
      (G : SurfaceDiagram U B Y), ∃ H, F.IsStack G H)
    {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    (f : SurfaceRibbonCat.of k X ⟶ SurfaceRibbonCat.of k Y) :
    f ∈ Submodule.span k (range fun T : SurfaceDiagram U X Y => T.toHom k) := by
  induction f using Finsupp.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add f g hf hg => exact Submodule.add_mem _ hf hg
  | single p r =>
    obtain ⟨T, rfl⟩ := surfaceSystem_exists_eq_homMk hs p
    have e : (Finsupp.single ((surfaceSystem U C).homMk T) r :
        SurfaceRibbonCat.of k X ⟶ SurfaceRibbonCat.of k Y) = r • T.toHom k :=
      (Finsupp.smul_single_one ((surfaceSystem U C).homMk T) r).symm
    rw [e]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨T, rfl⟩)

end RibbonGraphB

end
