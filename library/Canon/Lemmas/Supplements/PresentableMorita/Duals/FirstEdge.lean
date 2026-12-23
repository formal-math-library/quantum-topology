import Canon.Lemmas.Supplements.PresentableMorita.Duals.SideBySide

/-!
# Triangles with a given last edge

In a simplicial infinity-category with the Segal condition a triangle with a given last edge is
given by its first edge.

## Main definitions and results

* `Supplements.firstEdgeBefore a g`: the first edge of the triangles that begin at `a` and end
  with `g`.
* `Supplements.IsSegalFamily.rlp_firstEdgeBefore`: it lifts against monomorphisms.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat

noncomputable section

namespace Supplements

variable {Φ : SimplicialObject SSet.{u}}

/-- Triangles extend along their short edges. -/
theorem IsSegalFamily.exists_triangle (hΦ : IsSegalFamily Φ) {K L : SSet.{u}} (i : K ⟶ L) [Mono i]
    (u : K ⟶ Φ _⦋2⦌) (f g : L ⟶ Φ _⦋1⦌) (hf : i ≫ f = u ≫ Φ.δ 2) (hg : i ≫ g = u ≫ Φ.δ 0)
    (hfg : f ≫ Φ.δ 0 = g ≫ Φ.δ 1) :
    ∃ w : L ⟶ Φ _⦋2⦌, i ≫ w = u ∧ w ≫ Φ.δ 2 = f ∧ w ≫ Φ.δ 0 = g := by
  have e : Φ.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op = Φ.δ 1 :=
    congrArg (fun t => Φ.map (Quiver.Hom.op t)) (by decide)
  obtain ⟨w, hw, h₂, h₀⟩ := hΦ.exists_extension i u f g (hfg.trans (congrArg (g ≫ ·) e.symm))
    ((congrArg (u ≫ ·) firstEdge_zero).trans hf.symm) hg.symm
  exact ⟨w, hw, (congrArg (w ≫ ·) firstEdge_zero).symm.trans h₂, h₀⟩

section Fibres

variable {X S T : SSet.{u}} {f : X ⟶ S} {g : X ⟶ T} (s : S _⦋0⦌) (t : T _⦋0⦌)

/-- The first component is constant on the fibres of a pair of maps. -/
@[reassoc]
theorem fibre_lift_ι_fst : (fibre (lift f g) ((s, t) : (S ⊗ T : SSet.{u}) _⦋0⦌)).ι ≫ f =
    SSet.const s :=
  (congrArg (_ ≫ ·) (lift_fst f g).symm).trans
    (congrArg (· ≫ fst S T) (fibre_ι_comp (lift f g) ((s, t) : (S ⊗ T : SSet.{u}) _⦋0⦌)))

/-- The second component is constant on the fibres of a pair of maps. -/
@[reassoc]
theorem fibre_lift_ι_snd : (fibre (lift f g) ((s, t) : (S ⊗ T : SSet.{u}) _⦋0⦌)).ι ≫ g =
    SSet.const t :=
  (congrArg (_ ≫ ·) (lift_snd f g).symm).trans
    (congrArg (· ≫ snd S T) (fibre_ι_comp (lift f g) ((s, t) : (S ⊗ T : SSet.{u}) _⦋0⦌)))

/-- A map whose components are constant lands in the fibre. -/
theorem range_le_fibre_lift {K : SSet.{u}} {w : K ⟶ X} (hf : w ≫ f = SSet.const s)
    (hg : w ≫ g = SSet.const t) :
    SSet.Subcomplex.range w ≤ fibre (lift f g) ((s, t) : (S ⊗ T : SSet.{u}) _⦋0⦌) :=
  range_le_fibre _ _ _ (by
    rw [comp_lift, hf, hg]
    rfl)

end Fibres

variable (a : Φ _⦋0⦌ _⦋0⦌) (g : Φ _⦋1⦌ _⦋0⦌)

/-- The first edges of the triangles with last edge `g`. -/
def firstEdgeBefore :
    (trianglesBefore Φ a g : SSet.{u}) ⟶ (arrowsBetween Φ a ((Φ.δ 1).app _ g) : SSet.{u}) :=
  fibreMapOver (Φ _⦋0⦌ ◁ Φ.δ 1) (Φ.δ 2) (by
    rw [comp_lift, lift_whiskerLeft]
    refine congrArg₂ lift ((Φ.map_comp _ _).symm.trans
      (congrArg (fun t => Φ.map (Quiver.Hom.op t)) ?_)) ((Φ.map_comp _ _).symm.trans (Eq.trans
      (congrArg (fun t => Φ.map (Quiver.Hom.op t)) ?_) (Φ.map_comp _ _)))
    · ext i : 3
      fin_cases i
      rfl
    · ext i : 3
      fin_cases i
      rfl) (a, g)

/-- The first vertex of a triangle is that of its first edge. -/
theorem firstVertex_eq :
    Φ.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op = Φ.δ (2 : Fin 3) ≫ Φ.δ (1 : Fin 2) := by
  refine Eq.trans (congrArg (fun t => Φ.map (Quiver.Hom.op t)) ?_) (Φ.map_comp _ _)
  ext i : 3
  fin_cases i
  rfl

/-- The first edge, as an arrow of level `1`. -/
@[reassoc]
theorem firstEdgeBefore_ι : firstEdgeBefore a g ≫ (arrowsBetween Φ a ((Φ.δ 1).app _ g)).ι =
    (trianglesBefore Φ a g).ι ≫ Φ.δ 2 :=
  rfl

/-- A triangle with last edge `g` is given by its first edge. -/
theorem IsSegalFamily.rlp_firstEdgeBefore (hΦ : IsSegalFamily Φ) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (firstEdgeBefore a g) := fun K L i hi => by
  have : Mono i := hi
  refine ⟨fun {u v} sq => ?_⟩
  obtain ⟨w, hw, hw₂, hw₀⟩ := hΦ.exists_triangle i (u ≫ (trianglesBefore Φ a g).ι)
    (v ≫ (arrowsBetween Φ a _).ι) (SSet.const g)
    (by rw [← Category.assoc, ← sq.w, Category.assoc, Category.assoc, firstEdgeBefore_ι])
    (by rw [Category.assoc, fibre_lift_ι_snd, SSet.comp_const, SSet.comp_const])
    (by rw [Category.assoc, fibre_lift_ι_snd, SSet.comp_const, SSet.const_comp])
  refine ⟨⟨SSet.Subcomplex.lift w (range_le_fibre_lift _ _ ?_ hw₀), ?_, ?_⟩⟩
  · rw [firstVertex_eq, ← Category.assoc, hw₂, Category.assoc, fibre_lift_ι_fst, SSet.comp_const]
  · rw [← cancel_mono (trianglesBefore Φ a g).ι, Category.assoc, SSet.Subcomplex.lift_ι, hw]
  · rw [← cancel_mono (arrowsBetween Φ a _).ι, Category.assoc, firstEdgeBefore_ι,
      SSet.Subcomplex.lift_ι_assoc, hw₂]

end Supplements

end
