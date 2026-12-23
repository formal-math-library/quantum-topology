/-
Charts and intersections with an open.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.MapIdentities
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PushforwardContraction
import Canon.Lemmas.StatementNotions.EquivariantSheaf.ImageTensor

/-!
# Charts and intersections with an open

For a diagram of graded rings whose opens have intersections, the intersections `f S` of finitely
many charts are those of another diagram, and `(S, T) ↦ f S ⊔ T` is an affine morphism to the
product of the two diagrams.

## Main definitions

* `StatementNotions.EquivariantSheaf.reindex`
* `StatementNotions.EquivariantSheaf.joinComorphism`
-/

open CategoryTheory AlgebraicGeometry GradedRingDiagram
open scoped TensorProduct

noncomputable section

namespace StatementNotions.EquivariantSheaf

section Reindex

variable {P Q : Type} [Preorder P] [Preorder Q] (V : GradedRingDiagram Q) {f : P → Q}
  (hf : Monotone f)

/-- The diagram of the opens `f S`. -/
def reindex : GradedRingDiagram P where
  ring S := V.ring (f S)
  res h := V.res (hf h)
  res_self S := V.res_self (f S)
  res_trans h h' := V.res_trans (hf h) (hf h')
  coaction S := V.coaction (f S)
  isCoaction S := V.isCoaction (f S)
  res_equivariant h := V.res_equivariant (hf h)

/-- Restriction of functions from the opens `f (b S)` to smaller ones. -/
def restrictionMap {R : Type} [Preorder R] {g : R → Q} (hg : Monotone g) {b : R → P}
    (hb : Monotone b) (h : ∀ S, f (b S) ≤ g S) : Map (reindex V hg) (reindex V hf) where
  base := b
  base_monotone := hb
  app S := V.res (h S)
  natural _ a := (V.res_trans _ _ a).trans (V.res_trans _ _ a).symm
  equivariant S := V.res_equivariant (h S)

end Reindex

variable {P Q : Type} [Preorder P] [SemilatticeSup Q] (V : GradedRingDiagram Q) {f : P → Q}
  (hf : Monotone f)

variable (f) in
/-- The open `f S ⊔ T`. -/
def joinOpen (U : P × Q) : Q :=
  f U.1 ⊔ U.2

include hf in
theorem monotone_joinOpen : Monotone (joinOpen f) := fun _ _ h =>
  sup_le_sup (hf h.1) h.2

/-- Restriction from the opens `f S` to `f S ⊔ T`. -/
def joinLeft : Map (reindex V (monotone_joinOpen hf)) (reindex V hf) :=
  restrictionMap V hf (monotone_joinOpen hf) (b := Prod.fst) (fun _ _ h => h.1)
    fun _ => le_sup_left

/-- Restriction from the opens `T` to `f S ⊔ T`. -/
def joinRight : Map (reindex V (monotone_joinOpen hf)) V :=
  restrictionMap V monotone_id (monotone_joinOpen hf) (b := Prod.snd) (fun _ _ h => h.2)
    fun _ => le_sup_right

/-- **Intersecting the opens `f S` with the opens of the diagram**, an affine morphism. -/
def joinComorphism : Comorphism ((reindex V hf).prod V) V where
  base := joinOpen f
  base_monotone := monotone_joinOpen hf
  app U := (Map.lift (joinLeft V hf) (joinRight V hf)).app U
  natural h := (Map.lift (joinLeft V hf) (joinRight V hf)).natural h
  app_mem_piece := (Map.lift (joinLeft V hf) (joinRight V hf)).app_mem_piece

/-- The projection to the opens `f S`. -/
def chartMap : Map ((reindex V hf).prod V) V :=
  (Map.fst (reindex V hf) V).comp (restrictionMap V monotone_id hf hf fun _ => le_rfl)

theorem joinComorphism_tmul (U : P × Q) (a : V.ring (f U.1)) (b : V.ring U.2) :
    (joinComorphism V hf).app U (a ⊗ₜ[ℂ] b) =
      V.res (le_sup_left (a := f U.1) (b := U.2)) a *
        V.res (le_sup_right (a := f U.1) (b := U.2)) b :=
  Map.lift_app_tmul (joinLeft V hf) (joinRight V hf) U a b

theorem isSectionOf_chartMap : (joinComorphism V hf).IsSectionOf (chartMap V hf) where
  base_le _ := le_sup_left
  app_app U a := by
    refine (joinComorphism_tmul V hf U (V.res (le_refl (f U.1)) a) 1).trans ?_
    rw [map_one, mul_one]
    exact congrArg (V.res _) (V.res_self _ a)

theorem isSectionOf_snd :
    (joinComorphism V hf).IsSectionOf (Map.snd (reindex V hf) V) where
  base_le _ := le_sup_right
  app_app U b := by
    refine (joinComorphism_tmul V hf U 1 b).trans ?_
    rw [map_one, one_mul]
    rfl

end StatementNotions.EquivariantSheaf

end
