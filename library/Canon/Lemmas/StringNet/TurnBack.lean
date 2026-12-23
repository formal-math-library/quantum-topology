/-
A vertex that is turned back.
-/
import Canon.Lemmas.StringNet.RebaseTrans

/-!
# A vertex that is turned back

The colour of a vertex is written with a first leg.  When it is turned to another first leg and the
two are the same, or there are four legs and it is turned by one leg, the colour before the turn
depends only on the colours of the legs.

## Main results

* `StringNet.heq_turnWalk_symm`: a turn to the same side.
* `StringNet.heq_turnWalk_symm_four`: a turn by one of four legs.
-/

universe v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous Function

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- A vertex with four legs that is turned by one leg depends only on the colours of the legs. -/
theorem heq_turnList_four {ι : Type t} {A : ι → C} {K K' : List ι} {x y z w : ι}
    (e₁ : K = [x] ++ [y, z, w]) (e₂ : K' = [y, z, w] ++ [x]) {ψ : 𝟙_ C ⟶ listObj A K}
    {ψ' : 𝟙_ C ⟶ listObj (fun c : C => c) [A x, A y, A z, A w]} (h : HEq ψ ψ') :
    HEq (turnList A [x] [y, z, w] e₁ e₂ ψ)
      (turnList (fun c : C => c) [A x] [A y, A z, A w] rfl rfl ψ') := by
  subst e₁ e₂
  obtain rfl := eq_of_heq h
  rfl

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (A : D → C) {d d' : D}
  (h : M.face d = M.face d')

include h

/-- A vertex turned back to the same side. -/
theorem heq_turnWalk_symm (hd : d = d') (ψ : 𝟙_ C ⟶ listObj A (walk M d')) :
    HEq ((turnWalk M A h).symm ψ) ψ := by
  subst hd
  exact heq_of_eq ((Equiv.symm_apply_eq _).2 (turnWalk_self A h ψ).symm)

/-- A vertex with four legs turned back by one leg. -/
theorem heq_turnWalk_symm_four {d₂ d₃ d₄ : D} (hw : walk M d = [d, d₂, d₃, d₄]) (hd : d' = d₂)
    {ψ : 𝟙_ C ⟶ listObj A (walk M d')}
    {ψ' : 𝟙_ C ⟶ listObj (fun c : C => c) [A d, A d₂, A d₃, A d₄]}
    (hψ : HEq ψ (turnList (fun c : C => c) [A d] [A d₂, A d₃, A d₄] rfl rfl ψ')) :
    HEq ((turnWalk M A h).symm ψ) ψ' := by
  have hn : minimalPeriod (⇑(M.rot⁻¹ * M.flip)) d = 4 := by
    simpa [walk] using congrArg List.length hw
  have h0 : List.iterate (⇑(M.rot⁻¹ * M.flip)) d 4 = [d, d₂, d₃, d₄] :=
    (congrArg (List.iterate _ d) hn).symm.trans hw
  obtain ⟨rfl, rfl, rfl⟩ : (M.rot⁻¹ * M.flip) d = d₂ ∧
      (M.rot⁻¹ * M.flip) ((M.rot⁻¹ * M.flip) d) = d₃ ∧
        (M.rot⁻¹ * M.flip) ((M.rot⁻¹ * M.flip) ((M.rot⁻¹ * M.flip) d)) = d₄ := by
    simpa [List.iterate] using h0
  subst hd
  have h4 : (⇑(M.rot⁻¹ * M.flip))^[4] d = d :=
    (congrArg (fun n => (⇑(M.rot⁻¹ * M.flip))^[n] d) hn).symm.trans iterate_minimalPeriod
  have e₂ : walk M ((M.rot⁻¹ * M.flip) d) = [_, _, _] ++ [d] :=
    (congrArg (List.iterate _ _) ((minimalPeriod_eq_of_face_eq h).trans hn)).trans
      (congrArg (fun e => [_, _, _, e]) h4)
  obtain ⟨χ, rfl⟩ := (turnWalk M A h).surjective ψ
  rw [Equiv.symm_apply_apply]
  rw [turnWalk_eq A h hn (by decide : 1 < 4) rfl rfl rfl hw e₂] at hψ
  have key : ∀ {B B' : C} (_ : B = B') (χ : 𝟙_ C ⟶ B), ∃ χ' : 𝟙_ C ⟶ B', HEq χ χ' := by
    rintro B _ rfl χ
    exact ⟨χ, .rfl⟩
  obtain ⟨χ', hχ⟩ := key (B' := listObj (fun c : C => c) [A d, A _, A _, A _])
    (congrArg (listObj A) hw) χ
  have h6 := (heq_turnList_four hw e₂ hχ).symm.trans hψ
  exact hχ.trans (heq_of_eq ((turnList _ _ _ _ _).injective (eq_of_heq h6)))

end StringNet
