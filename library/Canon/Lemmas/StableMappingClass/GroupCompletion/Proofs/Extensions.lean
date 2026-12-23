import Canon.Lemmas.StableMappingClass.GroupCompletion.Proofs.UniqueLifts
import Mathlib.AlgebraicTopology.SimplicialSet.StrictSegal

/-!
# Extending chains by one edge

In a bisimplicial set that is the nerve of a category in each degree of the second index a chain
extends uniquely by an edge that starts at its last vertex.

## Main definitions

* `StableMappingClass.GroupCompletion.extendLast`: an operator extended by the last vertex.
* `StableMappingClass.GroupCompletion.HasExtensions`: unique extensions by edges.

## Main results

* `StableMappingClass.GroupCompletion.hasExtensions_nerve`: nerves of simplicial categories.
-/

universe u

open CategoryTheory Simplicial Opposite
open CobordismProgram.Bisimplicial

namespace StableMappingClass.GroupCompletion

/-- An operator extended by the last vertex. -/
def extendLast {m n : ℕ} (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) :
    (⦋m + 1⦌ : SimplexCategory) ⟶ ⦋n + 1⦌ :=
  SimplexCategory.mkHom
    { toFun := Fin.lastCases (Fin.last (n + 1)) fun i => (θ.toOrderHom i).castSucc
      monotone' := fun i j h => by
        dsimp only
        induction j using Fin.lastCases with
        | last => rw [Fin.lastCases_last]; exact Fin.le_last _
        | cast j =>
          induction i using Fin.lastCases with
          | last => exact absurd h (not_le.2 (Fin.castSucc_lt_last j))
          | cast i =>
            simp only [Fin.lastCases_castSucc]
            exact Fin.castSucc_le_castSucc_iff.2
              (θ.toOrderHom.monotone (Fin.castSucc_le_castSucc_iff.1 h)) }

/-- The values of an extended operator. -/
theorem extendLast_castSucc {m n : ℕ} (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) (i : Fin (m + 1)) :
    (extendLast θ).toOrderHom i.castSucc = (θ.toOrderHom i).castSucc :=
  Fin.lastCases_castSucc (motive := fun _ => Fin (n + 2)) (last := Fin.last (n + 1))
    (cast := fun i => (θ.toOrderHom i).castSucc) i

/-- An extended operator keeps the last vertex. -/
theorem extendLast_last {m n : ℕ} (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) :
    (extendLast θ).toOrderHom (Fin.last (m + 1)) = Fin.last (n + 1) :=
  Fin.lastCases_last (motive := fun _ => Fin (n + 2)) (last := Fin.last (n + 1))
    (cast := fun i => (θ.toOrderHom i).castSucc)

/-- The extension of the identity. -/
theorem extendLast_id (n : ℕ) : extendLast (𝟙 (⦋n⦌ : SimplexCategory)) = 𝟙 _ := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
  induction i using Fin.lastCases with
  | last => exact extendLast_last _
  | cast i => exact extendLast_castSucc _ i

/-- The extension of a composite. -/
theorem extendLast_comp {l m n : ℕ} (θ : (⦋l⦌ : SimplexCategory) ⟶ ⦋m⦌)
    (θ' : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) :
    extendLast (θ ≫ θ') = extendLast θ ≫ extendLast θ' := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
  change (extendLast (θ ≫ θ')).toOrderHom i =
    (extendLast θ').toOrderHom ((extendLast θ).toOrderHom i)
  induction i using Fin.lastCases with
  | last => rw [extendLast_last, extendLast_last, extendLast_last]
  | cast i => rw [extendLast_castSucc, extendLast_castSucc, extendLast_castSucc]; rfl

/-- The face missing the last vertex. -/
abbrev front (n : ℕ) : (⦋n⦌ : SimplexCategory) ⟶ ⦋n + 1⦌ :=
  SimplexCategory.δ (Fin.last (n + 1))

/-- The edge from the last vertex but one to the last. -/
abbrev lastEdge (n : ℕ) : (⦋1⦌ : SimplexCategory) ⟶ ⦋n + 1⦌ :=
  SimplexCategory.mkOfSucc (Fin.last n)

/-- The face missing the last vertex is natural. -/
theorem front_extendLast {m n : ℕ} (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) :
    front m ≫ extendLast θ = θ ≫ front n := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
  change (extendLast θ).toOrderHom ((Fin.last (m + 1)).succAbove i) =
    (Fin.last (n + 1)).succAbove (θ.toOrderHom i)
  rw [Fin.succAbove_last_apply, Fin.succAbove_last_apply, extendLast_castSucc]

/-- An extended operator keeps the last vertex. -/
theorem lastVertex_extendLast {m n : ℕ} (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) :
    lastVertex (m + 1) ≫ extendLast θ = lastVertex (n + 1) := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
  exact extendLast_last θ

/-- A twice extended operator keeps the last edge. -/
theorem lastEdge_extendLast {m n : ℕ} (θ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) :
    lastEdge (m + 1) ≫ extendLast (extendLast θ) = lastEdge (n + 1) := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
  fin_cases i
  · exact (extendLast_castSucc _ _).trans (congrArg Fin.castSucc (extendLast_last θ))
  · exact extendLast_last _

/-- The last vertex is the end of the last edge. -/
theorem δ_lastEdge (n : ℕ) : SimplexCategory.δ 0 ≫ lastEdge n = lastVertex (n + 1) := by
  ext i
  fin_cases i
  rfl

/-- The beginning of the last edge is the last vertex of the face missing the last. -/
theorem δ_one_lastEdge (n : ℕ) :
    SimplexCategory.δ 1 ≫ lastEdge n = lastVertex n ≫ front n := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
  fin_cases i
  exact (Fin.succAbove_last_apply (Fin.last n)).symm

variable (Z : SimplexCategoryᵒᵖ ⥤ SSet.{u})

/-- A chain extends uniquely by an edge that starts at its last vertex. -/
def HasExtensions : Prop :=
  ∀ (n : ℕ) l (z : (Z.obj (op ⦋n⦌)).obj l) (e : (Z.obj (op ⦋1⦌)).obj l),
    act Z (SimplexCategory.δ 1) e = act Z (lastVertex n) z →
      ∃! y, act Z (front n) y = z ∧ act Z (lastEdge n) y = e

variable {Z}

/-- An extension is determined by the face missing the last vertex and the last edge. -/
theorem HasExtensions.ext (hZ : HasExtensions Z) {n : ℕ} {l : SimplexCategoryᵒᵖ}
    {y y' : (Z.obj (op ⦋n + 1⦌)).obj l} (h : act Z (front n) y = act Z (front n) y')
    (h' : act Z (lastEdge n) y = act Z (lastEdge n) y') : y = y' :=
  (hZ n l (act Z (front n) y') (act Z (lastEdge n) y') (by
    rw [← act_comp, ← act_comp, δ_one_lastEdge])).unique ⟨h, h'⟩ ⟨rfl, rfl⟩

/-- In a simplicial set with the strict Segal property a simplex extends uniquely by an edge. -/
theorem existsUnique_of_strictSegal {X : SSet.{u}} (sx : X.StrictSegal) (n : ℕ) (z : X _⦋n⦌)
    (e : X _⦋1⦌)
    (h : X.map (SimplexCategory.δ 1).op e = X.map (lastVertex n).op z) :
    ∃! y, X.map (front n).op y = z ∧ X.map (lastEdge n).op y = e := by
  have hfront : ∀ i : Fin n,
      SimplexCategory.mkOfSucc i ≫ front n = SimplexCategory.mkOfSucc i.castSucc := fun i => by
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => ?_))
    fin_cases j
    · exact Fin.succAbove_last_apply i.castSucc
    · exact (Fin.succAbove_last_apply i.succ).trans (Fin.succ_castSucc i).symm
  have hv : ∀ i : Fin (n + 1),
      SimplexCategory.const ⦋0⦌ ⦋n⦌ i ≫ front n = SimplexCategory.const _ _ i.castSucc :=
    fun i => by
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => ?_))
      exact Fin.succAbove_last_apply i
  let V : Fin (n + 2) → X _⦋0⦌ :=
    Fin.lastCases (X.map (SimplexCategory.δ 0).op e) (X.spine n z).vertex
  let A : Fin (n + 1) → X _⦋1⦌ := Fin.lastCases e (X.spine n z).arrow
  have hV : ∀ i : Fin (n + 1), V i.castSucc = (X.spine n z).vertex i := fun i =>
    Fin.lastCases_castSucc (motive := fun _ => X _⦋0⦌)
      (last := X.map (SimplexCategory.δ 0).op e) (cast := (X.spine n z).vertex) i
  have hA : ∀ i : Fin n, A i.castSucc = (X.spine n z).arrow i := fun i =>
    Fin.lastCases_castSucc (motive := fun _ => X _⦋1⦌) (last := e)
      (cast := (X.spine n z).arrow) i
  have hVl : V (Fin.last (n + 1)) = X.map (SimplexCategory.δ 0).op e :=
    Fin.lastCases_last (motive := fun _ => X _⦋0⦌) (cast := (X.spine n z).vertex)
  have hAl : A (Fin.last n) = e :=
    Fin.lastCases_last (motive := fun _ => X _⦋1⦌) (cast := (X.spine n z).arrow)
  have hsrc : ∀ i, X.map (SimplexCategory.δ 1).op (A i) = V i.castSucc := fun i => by
    induction i using Fin.lastCases with
    | last => rw [hAl, hV]; exact h
    | cast i => rw [hA, hV]; exact (X.spine n z).arrow_src i
  have htgt : ∀ i, X.map (SimplexCategory.δ 0).op (A i) = V i.succ := fun i => by
    induction i using Fin.lastCases with
    | last => rw [hAl, Fin.succ_last, hVl]
    | cast i => rw [hA, Fin.succ_castSucc, hV]; exact (X.spine n z).arrow_tgt i
  let P : X.Path (n + 1) := { vertex := V, arrow := A, arrow_src := hsrc, arrow_tgt := htgt }
  have hP : ∀ y, (X.map (front n).op y = z ∧ X.map (lastEdge n).op y = e) →
      X.spine (n + 1) y = P := fun y ⟨h₁, h₂⟩ => SSet.Path.ext' fun i => by
    induction i using Fin.lastCases with
    | last => exact h₂.trans hAl.symm
    | cast i =>
      refine Eq.trans ?_ (hA i).symm
      rw [SSet.spine_arrow, SSet.spine_arrow, ← h₁, ← hfront, op_comp, Functor.map_comp_apply]
  refine ⟨sx.spineToSimplex P, ⟨?_, ?_⟩, fun y hy => by
    rw [← hP y hy, sx.spineToSimplex_spine_apply]⟩
  · cases n with
    | zero =>
      refine sx.spineInjective (SSet.Path.ext₀ ?_)
      change X.map (SimplexCategory.const _ _ 0).op (X.map (front 0).op _) =
        X.map (SimplexCategory.const _ _ 0).op z
      rw [← Functor.map_comp_apply, ← op_comp, hv, sx.spineToSimplex_vertex]
      exact hV 0
    | succ n =>
      refine sx.spineInjective (SSet.Path.ext' fun i => ?_)
      change X.map (SimplexCategory.mkOfSucc i).op (X.map (front _).op _) =
        X.map (SimplexCategory.mkOfSucc i).op z
      rw [← Functor.map_comp_apply, ← op_comp, hfront, sx.spineToSimplex_arrow]
      exact hA i
  · rw [sx.spineToSimplex_arrow]
    exact hAl

/-- The nerves of a simplicial category have unique extensions by edges. -/
theorem hasExtensions_nerve (C : SimplexCategoryᵒᵖ ⥤ Cat.{u, u}) :
    HasExtensions (C ⋙ nerveFunctor).flip :=
  fun n l => existsUnique_of_strictSegal (Nerve.strictSegal (C.obj l)) n

end StableMappingClass.GroupCompletion
