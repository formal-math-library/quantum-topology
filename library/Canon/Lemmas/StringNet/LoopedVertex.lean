import Canon.Lemmas.StringNet.CylinderCells
import Canon.Lemmas.StringNet.LoopAdditive
import Canon.Lemmas.StringNet.LoopUnit
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# A loop around a plaquette at the vertices of its boundary

A loop around a plaquette of a graph on a surface is merged into the links on the boundary of the
plaquette by dual bases for the trace pairing. This changes the morphisms at the vertices that the
boundary passes through, and nothing else.

## Main definitions

* `StringNet.PlaquetteHasVertex`, `StringNet.PlaquetteHasLink`: the boundary of a plaquette.
* `StringNet.loopedVertex`: the morphism at a vertex after the loop has been merged into the links.
-/

universe v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat

section Local

variable {D V E F : Type t} [Finite D]

/-- The boundary of the plaquette `p` passes through the vertex `v`. -/
def PlaquetteHasVertex (Γ : CombinatorialMapB D V E F) (p : F) (v : V) : Prop :=
  ∃ h, Γ.face h = p ∧ Γ.vert h = v

/-- The boundary of the plaquette `p` runs along the link `e`. -/
def PlaquetteHasLink (Γ : CombinatorialMapB D V E F) (p : F) (e : E) : Prop :=
  ∃ h, Γ.face h = p ∧ Γ.edge h = e

/-- A half of a link on the boundary of a plaquette starts at a vertex of the boundary. -/
theorem plaquetteHasVertex_of_plaquetteHasLink {Γ : CombinatorialMapB D V E F} {p : F} (h : D)
    (he : PlaquetteHasLink Γ p (Γ.edge h)) : PlaquetteHasVertex Γ p (Γ.vert h) := by
  obtain ⟨h', hp, he'⟩ := he
  rcases (Γ.edge_eq_iff h' h).1 he' with rfl | rfl
  · exact ⟨h, hp, rfl⟩
  · refine ⟨(Γ.rot⁻¹ * Γ.flip) h', ?_, (vert_flip_eq_vert_next Γ h').symm⟩
    rw [← hp]
    exact ((Γ.face_eq_iff _ _).2 ⟨1, by rw [zpow_one]⟩).symm

/-- The sides of the cell of a vertex away from a plaquette do not cross its boundary. -/
theorem not_plaquetteHasLink_of_face {Γ : CombinatorialMapB D V E F} {p : F} {v : V}
    (hv : ¬ PlaquetteHasVertex Γ p v) {d : D} (hd : Γ.dual.face d = v) :
    ¬ PlaquetteHasLink Γ p (Γ.edge d) := fun h => by
  refine hv (hd ▸ ?_)
  exact plaquetteHasVertex_of_plaquetteHasLink (Γ.flip d)
    ((Γ.edge_flip_eq d).symm ▸ h : PlaquetteHasLink Γ p (Γ.edge (Γ.flip d)))

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {Γ : CombinatorialMapB D V E F} {o : Orientation Γ.dual}

/-- A loop around a plaquette is the unit object next to a link that is not on its boundary. -/
theorem loopColour_eq_of_not_plaquetteHasLink [PivotalCategoryB C] {p : F} {e : E}
    (he : ¬ PlaquetteHasLink Γ p e) (A : C) (X : E → C) :
    loopColour o (loopAt p A) X e = (unitDual C ⊗ X e) ⊗ 𝟙_ C := by
  have hd : Γ.edge (posDart Γ.dual o e) = e := by
    have h := Classical.choose_spec (Γ.dual.edge_surjective e)
    unfold posDart
    split_ifs
    · exact h
    · exact (Γ.edge_flip_eq _).trans h
  have h₁ : Γ.dual.vert (posDart Γ.dual o e) ≠ p := fun h => he ⟨_, h, hd⟩
  have h₂ : Γ.dual.vert ((Γ.dual.rot⁻¹ * Γ.dual.flip) (posDart Γ.dual o e)) ≠ p := by
    rw [← vert_flip_eq_vert_next]
    exact fun h => he ⟨_, h, (Γ.edge_flip_eq _).trans hd⟩
  rw [loopColour, loopAt_of_ne h₁, loopAt_of_ne h₂]

end Local

section Merge

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsFusion ℂ C] {D V E F : Type t} [Fintype D] (Γ : CombinatorialMapB D V E F)
  (o : Orientation Γ.dual)
  (first : {a : V → D // ∀ v, Γ.vert (a v) = v})

open Classical in
/-- The two morphisms at the ends of the link `e` by which a strand of colour `X` is merged into
one of colour `Y` next to the plaquette `p`: on the boundary of `p` the member `s` of the dual
bases of the trace pairing, elsewhere the identification `u`. -/
noncomputable def linkChange (p : F) (e : E) {X Y : C} (u : ¬ PlaquetteHasLink Γ p e → (X ≅ Y))
    (s : Fin (Module.finrank ℂ (X ⟶ Y))) : (X ⟶ Y) × (Y ⟶ X) :=
  if he : PlaquetteHasLink Γ p e then (traceBasis ℂ X Y s, traceDualBasis ℂ X Y s)
  else ((u he).hom, (u he).inv)

/-- The vertex `v` after a loop coloured `A` has been put into the plaquette `p` and merged into
the links by the members `s` of the dual bases. -/
noncomputable def loopedVertex (p : F) (A : C) (l l' : E → SimpleClass C)
    (hl : ∀ e, ¬ PlaquetteHasLink Γ p e → l' e = l e)
    (s : ∀ e, Fin (Module.finrank ℂ
      (loopColour o (loopAt p A) (fun e => (l e).out) e ⟶ (l' e).out)))
    (v : V) (ψ : 𝟙_ C ⟶
      boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v)) (fun e => (l e).out) v) :
    𝟙_ C ⟶ boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v)) (fun e => (l' e).out) v :=
  cornerVertex o (fun v => Γ.flip (first.1 v)) (loopAt p A) (fun _ => η_ _ _)
      (fun e => (l e).out) v ψ ≫
    listMap (fun d =>
      let m := linkChange Γ p (Γ.edge d) (fun he => eqToIso (loopColour_eq_of_not_plaquetteHasLink
          he A fun e => (l e).out) ≪≫ (unitLegIso C _).symm ≪≫
        eqToIso (congrArg (fun x : SimpleClass C => x.out) (hl _ he).symm)) (s (Γ.edge d))
      signedMap (o.1 d) m.1 m.2)
      (walk Γ.dual (Γ.flip (first.1 v)))

end Merge

end StringNet
