/-
A∞ categories and modules whose complexes do not depend on the interval.
-/
import Canon.Lemmas.StatementNotions.AInfinityCategory.Existence

/-!
# Differential graded categories and modules

A differential graded category gives an A∞ `1`-category whose complexes of morphisms do not depend
on the interval, and its modules give modules over it.

## Main results

* `PLBlob.AInfinityCategory.exists_const`, `PLBlob.AInfinityCategory.exists_rightModule_const`,
  `PLBlob.AInfinityCategory.exists_leftModule_const`.
-/

open CategoryTheory MonoidalCategory

universe w

noncomputable section

namespace PLBlob.AInfinityCategory

variable {K : Type w} [CommRing K] {Obj : Type} {hom : Obj → Obj → ChainComplex (ModuleCat.{w} K) ℕ}
  {comp : ∀ x y z, hom x y ⊗ hom y z ⟶ hom x z} {one : ∀ x, 𝟙_ _ ⟶ hom x x}

/-- A differential graded category gives an A∞ `1`-category. -/
theorem exists_const
    (comp_assoc : ∀ x y z t,
      comp x y z ▷ _ ≫ comp x z t = (α_ _ _ _).hom ≫ _ ◁ comp y z t ≫ comp x y t)
    (one_comp : ∀ x y, (λ_ _).inv ≫ one x ▷ _ ≫ comp x x y = 𝟙 _)
    (comp_one : ∀ x y, (ρ_ _).inv ≫ _ ◁ one y ≫ comp x y y = 𝟙 _) :
    ∃ A : AInfinityCategory fun x y => (Functor.const OneBall).obj (hom x y),
      (A.comp = fun x y z _ _ _ _ _ => comp x y z) ∧ A.product = fun x _ => one x := by
  refine exists_of_homotopy _ (fun x y z => ?_) (fun x y z t _ _ _ _ _ _ _ => ?_) _
    (fun _ _ _ _ => Category.comp_id _) (fun x _ _ _ _ _ => ?_) fun x y a b ha hab hb f => ?_
  · intro a b c a' b' c' hab hbc hab' hbc' f g h _ _
    exact (Category.comp_id _).trans (by simp)
  · exact comp_assoc x y z t
  · rw [tensorHom_def', Category.assoc, ← leftUnitor_inv_naturality_assoc]
    exact (congrArg _ (one_comp x x)).trans (Category.comp_id _)
  · refine ⟨.ofEq ((Category.id_comp _).trans ?_)⟩
    have h1 : GluingMap.padAbove (F := (Functor.const OneBall).obj _)
        (G := (Functor.const OneBall).obj _) (fun _ _ _ _ _ => comp x y y) (fun _ => one y) hab hb =
          𝟙 _ := by
      rw [GluingMap.padAbove]
      split_ifs
      exacts [comp_one x y, rfl]
    have h2 : GluingMap.padBelow (F := (Functor.const OneBall).obj _)
        (G := (Functor.const OneBall).obj _) (fun _ _ _ _ _ => comp x x y) (fun _ => one x) ha
          (hab.trans_le hb) = 𝟙 _ := by
      rw [GluingMap.padBelow]
      split_ifs
      exacts [one_comp x y, rfl]
    exact (congrArg₂ _ h1 h2).trans (Category.comp_id _)

variable {A : AInfinityCategory fun x y => (Functor.const OneBall).obj (hom x y)}
  (hA : A.comp = fun x y z _ _ _ _ _ => comp x y z) (hA' : A.product = fun x _ => one x)
  {P : Obj → ChainComplex (ModuleCat.{w} K) ℕ}
include hA hA'

/-- A differential graded right module gives a right module over the A∞ `1`-category. -/
theorem exists_rightModule_const (act : ∀ x y, P x ⊗ hom x y ⟶ P y)
    (act_assoc : ∀ x y z, act x y ▷ _ ≫ act y z = (α_ _ _ _).hom ≫ _ ◁ comp x y z ≫ act x z)
    (act_one : ∀ x, (ρ_ _).inv ≫ _ ◁ one x ≫ act x x = 𝟙 _) :
    ∃ M : A.RightModule fun x => (Functor.const OneBall).obj (P x),
      M.act = fun x y _ _ _ _ _ => act x y := by
  refine exists_rightModule_of_homotopy A _ (fun x y => ?_) (fun x y z _ _ _ _ _ _ _ => ?_)
    fun x b hb hb' f => ⟨.ofEq ((Category.id_comp _).trans ?_)⟩
  · intro a b c a' b' c' hab hbc hab' hbc' f g h _ _
    exact (Category.comp_id _).trans (by simp)
  · rw [hA]
    exact act_assoc x y z
  · rw [GluingMap.padAbove, hA']
    split_ifs
    exacts [act_one x, rfl]

/-- A differential graded left module gives a left module over the A∞ `1`-category. -/
theorem exists_leftModule_const (act : ∀ x y, hom x y ⊗ P y ⟶ P x)
    (act_assoc : ∀ x y z, comp x y z ▷ _ ≫ act x z = (α_ _ _ _).hom ≫ _ ◁ act y z ≫ act x y)
    (one_act : ∀ x, (λ_ _).inv ≫ one x ▷ _ ≫ act x x = 𝟙 _) :
    ∃ N : A.LeftModule fun x => (Functor.const OneBall).obj (P x),
      N.act = fun x y _ _ _ _ _ => act x y := by
  refine exists_leftModule_of_homotopy A _ (fun x y => ?_) (fun x y z _ _ _ _ _ _ _ => ?_)
    fun x b hb hb' f => ⟨.ofEq ((Category.id_comp _).trans ?_)⟩
  · intro a b c a' b' c' hab hbc hab' hbc' f g h _ _
    exact (Category.comp_id _).trans (by simp)
  · rw [hA]
    exact act_assoc x y z
  · rw [GluingMap.padBelow, hA']
    split_ifs
    exacts [one_act x, rfl]

end PLBlob.AInfinityCategory

end
