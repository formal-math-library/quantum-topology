/-
The rotation of a vertex depends only on its letters.
-/
import Canon.Lemmas.StringNet.EdgeMoveChoices

/-!
# Turning a vertex and its letters

The colour of a vertex that is turned to another side of its face depends only on the colours of its
legs and on the number of legs that pass to the end.

## Main results

* `StringNet.walkIndex_congr`: the number of steps between two sides depends on the letters.
* `StringNet.heq_turnWalk`: vertices with the same legs turn alike.
-/

universe v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

section Walk

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] {L : Type*}
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D → L} {ι' : D' → L}
  {d e : D} {d' e' : D'} (h : M.face d = M.face e) (h' : M'.face d' = M'.face e')
  (hw : (walk M d).map ι = (walk M' d').map ι')

include hw in
/-- Walks with the same letters start with the same letter. -/
theorem apply_eq_of_map_walk_eq : ι d = ι' d' := by
  have h := List.getElem_of_eq hw (i := 0) (by
    simpa [walk] using Function.minimalPeriod_pos_of_mem_periodicPts
      (Function.Injective.mem_periodicPts (M.rot⁻¹ * M.flip).injective d))
  simpa [walk] using h

include h h' hw in
/-- Sides with the same letter are as many steps away if the letters of a walk are distinct. -/
theorem walkIndex_congr (hι : Function.Injective ι') (he : ι e = ι' e') :
    walkIndex M d e = walkIndex M' d' e' := by
  have hl := congrArg List.length hw
  simp only [walk, List.length_map, List.length_iterate] at hl
  have hlt := walkIndex_lt h
  refine (walkIndex_eq h' (hl ▸ hlt) (hι ?_)).symm
  rw [← he, ← congrArg ι (iterate_walkIndex h)]
  have hg := List.getElem_of_eq hw (i := walkIndex M d e) (by simpa [walk] using hlt)
  simpa [walk] using hg.symm

variable (hi : walkIndex M d e = walkIndex M' d' e')
include hw hi h h'

/-- The sides that pass to the end, and the other ones, have the same letters. -/
theorem map_iterate_eq :
    (List.iterate (⇑(M.rot⁻¹ * M.flip)) d (walkIndex M d e)).map ι =
        (List.iterate (⇑(M'.rot⁻¹ * M'.flip)) d' (walkIndex M' d' e')).map ι' ∧
      (List.iterate (⇑(M.rot⁻¹ * M.flip)) e
          (Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) d - walkIndex M d e)).map ι =
        (List.iterate (⇑(M'.rot⁻¹ * M'.flip)) e'
          (Function.minimalPeriod (⇑(M'.rot⁻¹ * M'.flip)) d' - walkIndex M' d' e')).map ι' := by
  have hc := (congrArg (List.map ι) (walk_eq_append h)).symm.trans
    (hw.trans (congrArg (List.map ι') (walk_eq_append h')))
  rw [List.map_append, List.map_append] at hc
  exact List.append_inj hc (by simp [hi])

/-- Walks with the same letters have the same letters from the sides to which they are turned. -/
theorem map_walk_eq : (walk M e).map ι = (walk M' e').map ι' := by
  obtain ⟨r₁, r₂⟩ := map_iterate_eq h h' hw hi
  rw [walk_eq_append' h, walk_eq_append' h', List.map_append, List.map_append, r₁, r₂]

end Walk

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {D D' L : Type t} (B : L → C) {ι : D → L} {ι' : D' → L}

/-- Turning the legs of a vertex depends only on their colours. -/
theorem heq_turnList {K₁ K₂ P Q : List D} {K₁' K₂' P' Q' : List D'} (e₁ : K₁ = P ++ Q)
    (e₂ : K₂ = Q ++ P) (e₁' : K₁' = P' ++ Q') (e₂' : K₂' = Q' ++ P') (hP : P.map ι = P'.map ι')
    (hQ : Q.map ι = Q'.map ι') {ψ : 𝟙_ C ⟶ listObj (fun x => B (ι x)) K₁}
    {ψ' : 𝟙_ C ⟶ listObj (fun x => B (ι' x)) K₁'} (hψ : HEq ψ ψ') :
    HEq (turnList (fun x => B (ι x)) P Q e₁ e₂ ψ)
      (turnList (fun x => B (ι' x)) P' Q' e₁' e₂' ψ') := by
  have key : ∀ {A A' : C} (e : A = A') (f : 𝟙_ C ⟶ A), HEq (f ≫ eqToHom e) f := by
    rintro A A' rfl f
    simp
  subst e₁ e₂ e₁' e₂'
  have t := turnList_map (B := B) (fun _ => rfl) P Q List.map_append List.map_append rfl rfl rfl
    rfl ψ
  have t' := turnList_map (B := B) (fun _ => rfl) P' Q' List.map_append List.map_append rfl rfl rfl
    rfl ψ'
  refine (key _ _).symm.trans ((heq_of_eq t.symm).trans (HEq.trans ?_
    ((heq_of_eq t').trans (key _ _))))
  have key' : ∀ {l₁ l₂ l₁' l₂' : List L} (_ : l₁ = l₁') (_ : l₂ = l₂')
      {χ : 𝟙_ C ⟶ listObj B (l₁ ++ l₂)} {χ' : 𝟙_ C ⟶ listObj B (l₁' ++ l₂')} (_ : HEq χ χ'),
      HEq (turnList B l₁ l₂ rfl rfl χ) (turnList B l₁' l₂' rfl rfl χ') := by
    rintro l₁ l₂ _ _ rfl rfl χ χ' h
    rw [eq_of_heq h]
  exact key' hP hQ ((key _ ψ).trans (hψ.trans (key _ ψ').symm))

variable {V E F V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}

/-- A vertex with the legs of another one turns like the other one. -/
theorem heq_turnWalk {d e : D} {d' e' : D'} (h : M.face d = M.face e) (h' : M'.face d' = M'.face e')
    (hw : (walk M d).map ι = (walk M' d').map ι') (hi : walkIndex M d e = walkIndex M' d' e')
    {ψ : 𝟙_ C ⟶ listObj (fun x => B (ι x)) (walk M d)}
    {ψ' : 𝟙_ C ⟶ listObj (fun x => B (ι' x)) (walk M' d')} (hψ : HEq ψ ψ') :
    HEq (turnWalk M (fun x => B (ι x)) h ψ) (turnWalk M' (fun x => B (ι' x)) h' ψ') := by
  obtain ⟨r₁, r₂⟩ := map_iterate_eq h h' hw hi
  exact heq_turnList B _ _ _ _ r₁ r₂ hψ

end StringNet
