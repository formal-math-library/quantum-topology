/-
The conjugation of the link of a vertex by a loop.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.StarComap
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.StarFamilies
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.WalkConjugation

/-!
# A loop conjugates the link of its vertex

The families that absorb a loop at the vertices of a link conjugate the vector of a state of a
triangle to a combination of the vectors of its states with the new colours, whose coefficients
are the scalars of the triangle.

## Main definitions

* `ShortProofs.TuraevViroExtended.starCoeff`: the coefficient of a state in a conjugated one.
* `ShortProofs.TuraevViroExtended.starConjugation`: the conjugation of `starLink`.

## Main results

* `ShortProofs.TuraevViroExtended.starConjugation_coeff`: its coefficients.
* `ShortProofs.TuraevViroExtended.starCoeff_eq_comap`: the coefficients through an increasing
  map of vertices.
-/

universe w v u uT

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory TensorCat StateSum
open ShortProofs.TuraevViroRelative (StateIndex)

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {V : Type} [LinearOrder V] (p : V) (κ : C) (χ₀ : V → V → SimpleClass C)
  (σ₀ : V → V → V → StateIndex k C)

/-- The coefficient of the state `i'` in the vector of the state `i` of the triangle on `p`, `u`
and `x`, conjugated by members of the families at its two ends. -/
def starCoeff {u x : V} {c b c' b' : SimpleClass C} (β : StarIdx k p κ x b b')
    (α : StarIdx k p κ u c c') (i i' : StateIndex k C) : k :=
  scalarTraceForm k _ (starProj k p κ x b b' β ≫ starNode k p χ₀ σ₀ u x c b i ▷ κ ≫
    (α_ _ _ _).hom ≫ (modelEdges k χ₀).obj u x ◁ starInj k p κ u c c' α ≫
    starCovec k p χ₀ σ₀ u x c' b' i')

section Conjugation

variable [Fintype (SimpleClass C)] {T : Type uT} (corners : T → Fin 3 → V) (R : Finset T)
  (hR : ∀ t ∈ R, Function.Injective ![p, corners t 0, corners t 1, corners t 2])

open Classical in
/-- **The conjugation of the link of `p` by a loop.** -/
def starConjugation : (starLink k p χ₀ σ₀ corners R hR).Conjugation κ where
  Idx := StarIdx k p κ
  inj {u c c'} := starInj k p κ u c c'
  proj {u c c'} := starProj k p κ u c c'
  complete u c := sum_scalarDim_smul_starInj_comp_starProj k p κ u c
  proj_inj {u c c'} β α := by
    refine (starProj_comp_starInj k p κ β α).trans ?_
    by_cases h : β = α
    · rw [if_pos h]
      exact (if_pos h).symm
    · rw [if_neg h]
      exact (if_neg h).symm
  proj_inj_of_ne β α h := starProj_comp_starInj_of_ne k p κ β α h
  coeff β α i i' := starCoeff k p κ χ₀ σ₀ β α i i'
  conj_node := by
    intro u x c b c' b' β α i hi
    have hne : ¬(u = x ∨ p = u ∨ p = x) := fun h => by
      rw [show (starLink k p χ₀ σ₀ corners R hR).states u x c b = starStateSet k p χ₀ u x c b
        from rfl, starStateSet, if_pos h] at hi
      exact absurd hi (Finset.notMem_empty i)
    simp only [not_or] at hne
    refine ((starNode_span k p χ₀ σ₀ hne.2.1 hne.2.2 hne.1 c' b').1 _).symm.trans ?_
    refine Eq.trans ?_ (Finset.sum_coe_sort _ _)
    refine Finset.sum_congr rfl fun i' _ => ?_
    simp only [starLink, starCoeff, tracePairing_apply, Category.assoc]
    rfl

open Classical in
@[simp]
theorem starConjugation_coeff {u x : V} {c b c' b' : SimpleClass C} (β : StarIdx k p κ x b b')
    (α : StarIdx k p κ u c c') (i i' : StateIndex k C) :
    (starConjugation k p κ χ₀ σ₀ corners R hR).coeff β α i i' =
      starCoeff k p κ χ₀ σ₀ β α i i' :=
  rfl

end Conjugation

/-- **The coefficients through an increasing map of vertices**, with the members of the families
carried along the equal objects. -/
theorem starCoeff_eq_comap {n : ℕ} {f : Fin n → V} (hf : StrictMono f) (q : Fin n) (hp : f q = p)
    {u x : Fin n} {c b c' b' : SimpleClass C} (β : StarIdx k p κ (f x) b b')
    (α : StarIdx k p κ (f u) c c') (i i' : StateIndex k C)
    (ex : starObj p (f x) b = starObj q x b) (ex' : starObj p (f x) b' = starObj q x b')
    (eu : starObj p (f u) c = starObj q u c) (eu' : starObj p (f u) c' = starObj q u c') :
    scalarTraceForm k _ ((eqToHom ex'.symm ≫ starProj k p κ (f x) b b' β ≫ eqToHom ex ▷ κ) ≫
        starNode k q (fun a b => χ₀ (f a) (f b)) (fun a b c => σ₀ (f a) (f b) (f c))
          u x c b i ▷ κ ≫ (α_ _ _ _).hom ≫
        (modelEdges k fun a b => χ₀ (f a) (f b)).obj u x ◁
          (eqToHom eu.symm ▷ κ ≫ starInj k p κ (f u) c c' α ≫ eqToHom eu') ≫
        starCovec k q (fun a b => χ₀ (f a) (f b)) (fun a b c => σ₀ (f a) (f b) (f c))
          u x c' b' i') =
      starCoeff k p κ χ₀ σ₀ β α i i' := by
  subst hp
  have key : ∀ {X X' A A' E : C} {Y Y' B B' F : C} (hX : X = Y) (hX' : X' = Y') (hA : A = B)
      (hA' : A' = B') (hE : E = F) (P : X' ⟶ X ⊗ κ) (N : X ⟶ E ⊗ A) (I : A ⊗ κ ⟶ A')
      (O : E ⊗ A' ⟶ X') (N₀ : Y ⟶ F ⊗ B) (O₀ : F ⊗ B' ⟶ Y'), HEq N N₀ → HEq O O₀ →
      scalarTraceForm k Y' ((eqToHom hX'.symm ≫ P ≫ eqToHom hX ▷ κ) ≫ N₀ ▷ κ ≫ (α_ F B κ).hom ≫
          F ◁ (eqToHom hA.symm ▷ κ ≫ I ≫ eqToHom hA') ≫ O₀) =
        scalarTraceForm k X' (P ≫ N ▷ κ ≫ (α_ E A κ).hom ≫ E ◁ I ≫ O) := by
    intro X X' A A' E Y Y' B B' F hX hX' hA hA' hE P N I O N₀ O₀ hN hO
    subst hX hX' hA hA' hE
    obtain rfl := eq_of_heq hN
    obtain rfl := eq_of_heq hO
    simp
  exact key ex ex' eu eu' (modelObj_comap k hf χ₀ u x).symm _ _ _ _ _ _
    (starNode_map k hf q χ₀ σ₀ u x c b i) (starCovec_map k hf q χ₀ σ₀ u x c' b' i')

end ShortProofs.TuraevViroExtended
