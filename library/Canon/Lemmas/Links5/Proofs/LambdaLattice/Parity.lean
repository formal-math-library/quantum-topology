import Canon.Lemmas.Links5.Proofs.LambdaLattice.FirstFactor

/-!
# The alternating products with an even and with an odd number of factors
-/

universe v u

namespace Links5

open TensorCat CategoryTheory MonoidalCategory MonoidalLeftAction DaggerCategory
open Functor.LaxLeftLinear Functor.OplaxLeftLinear

section Stage

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] {M : Type u} [Category.{v} M]
  [MonoidalLeftAction C M] (X : M) (conj : M ⥤ C) [conj.LeftLinear C]

/-- Two neighbouring factors of an alternating product with the solution of their conjugate
equations, and the product of the factors before them. -/
structure Stage where
  /-- The side before the two factors. -/
  side : Bool
  /-- The side between the two factors. -/
  side' : Bool
  /-- The first of the two factors. -/
  fst : Side C M side ⥤ Side C M side'
  /-- The second of the two factors. -/
  snd : Side C M side' ⥤ Side C M side
  /-- The module structure of the first factor. -/
  fstIso : ∀ (c : C) (y : Side C M side), fst.obj (c ⊙ₗ y) ≅ c ⊙ₗ fst.obj y
  /-- The module structure of the second factor. -/
  sndIso : ∀ (c : C) (y : Side C M side'), snd.obj (c ⊙ₗ y) ≅ c ⊙ₗ snd.obj y
  /-- The solution for the two factors. -/
  cup : 𝟭 (Side C M side) ⟶ fst ⋙ snd
  /-- The solution for the second factor and the next. -/
  cup' : 𝟭 (Side C M side') ⟶ snd ⋙ fst
  /-- The product of the factors before. -/
  obj : Side C M side
  /-- The product with the two factors, with its first two factors split off. -/
  left : snd.obj (fst.obj obj) ≅ conj.obj X ⊙ₗ obj

variable {C X conj}

/-- The two factors after the next two. -/
noncomputable def Stage.next (S : Stage C X conj) : Stage C X conj :=
  { S with
    obj := S.snd.obj (S.fst.obj S.obj)
    left := S.snd.mapIso (S.fst.mapIso S.left ≪≫ S.fstIso (conj.obj X) S.obj) ≪≫
      S.sndIso (conj.obj X) (S.fst.obj S.obj) }

variable (rbar : 𝟭 C ⟶ actionRight C X ⋙ conj) (r : 𝟭 M ⟶ conj ⋙ actionRight C X)

/-- The factors in positions `2 n + 1` and `2 n + 2` of the alternating product. -/
noncomputable def altStage (n : ℕ) : Stage C X conj where
  side := altSide (2 * n)
  side' := altSide (2 * n + 1)
  fst := altFactor C X conj (2 * n)
  snd := altFactor C X conj (2 * n + 1)
  fstIso := factorIso C X conj (2 * n)
  sndIso := factorIso C X conj (2 * n + 1)
  cup := altCup rbar r (2 * n)
  cup' := altCup rbar r (2 * n + 1)
  obj := altObj C X conj (2 * n)
  left := leftIso C X conj (2 * n)

theorem altStage_succ (n : ℕ) : altStage rbar r (n + 1) = (altStage rbar r n).next :=
  rfl

variable (C X conj) in
/-- The alternating product of `2 n` factors, as an object of `C`. -/
@[reducible]
def evenObj : ℕ → C
  | 0 => 𝟙_ C
  | n + 1 => conj.obj (evenObj n ⊙ₗ X)

variable (C X conj) in
/-- The first two factors of an alternating product with an even number of factors. -/
noncomputable def evenLeft : ∀ n : ℕ, evenObj C X conj (n + 1) ≅ conj.obj X ⊗ evenObj C X conj n
  | 0 => conj.mapIso (λₗ X) ≪≫ (ρ_ (conj.obj X)).symm
  | n + 1 => conj.mapIso ((actionRight C X).mapIso (evenLeft n) ≪≫
      factorIso C X conj 0 (conj.obj X) (evenObj C X conj n)) ≪≫
        factorIso C X conj 1 (conj.obj X) (evenObj C X conj n ⊙ₗ X)

/-- The factors `X` and `X̄` in positions `2 n + 1` and `2 n + 2`. -/
noncomputable def evenStage (n : ℕ) : Stage C X conj where
  side := false
  side' := true
  fst := actionRight C X
  snd := conj
  fstIso := factorIso C X conj 0
  sndIso := factorIso C X conj 1
  cup := rbar
  cup' := r
  obj := evenObj C X conj n
  left := evenLeft C X conj n

theorem evenStage_succ (n : ℕ) : evenStage rbar r (n + 1) = (evenStage rbar r n).next :=
  rfl

theorem altStage_eq_evenStage (n : ℕ) : altStage rbar r n = evenStage rbar r n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [altStage_succ, ih, evenStage_succ]

end Stage

section Equiv

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M]
  {X : M} {conj : M ⥤ C} [conj.LeftLinear C]
  (rbar : 𝟭 C ⟶ actionRight C X ⋙ conj) (r : 𝟭 M ⟶ conj ⋙ actionRight C X)

/-- The endomorphisms of the product before the two factors of a stage. -/
noncomputable def objEquiv {n : ℕ} {S : Stage C X conj} (h : altStage rbar r n = S) :
    End S.obj ≃ₐ[ℂ] End (altObj C X conj (2 * n)) :=
  Eq.rec (motive := fun S _ => End S.obj ≃ₐ[ℂ] End (altObj C X conj (2 * n))) AlgEquiv.refl h

/-- The endomorphisms of the product with the first factor of a stage. -/
noncomputable def fstEquiv {n : ℕ} {S : Stage C X conj} (h : altStage rbar r n = S) :
    End (S.fst.obj S.obj) ≃ₐ[ℂ] End (altObj C X conj (2 * n + 1)) :=
  Eq.rec (motive := fun S _ => End (S.fst.obj S.obj) ≃ₐ[ℂ] End (altObj C X conj (2 * n + 1)))
    AlgEquiv.refl h

/-- The endomorphisms of the alternating product of `2 n` factors. -/
noncomputable def evenEquiv (n : ℕ) :
    End (evenObj C X conj n) ≃ₐ[ℂ] End (altObj C X conj (2 * n)) :=
  objEquiv rbar r (altStage_eq_evenStage rbar r n)

/-- The endomorphisms of the alternating product of `2 n + 1` factors. -/
noncomputable def oddEquiv (n : ℕ) :
    End (evenObj C X conj n ⊙ₗ X) ≃ₐ[ℂ] End (altObj C X conj (2 * n + 1)) :=
  fstEquiv rbar r (altStage_eq_evenStage rbar r n)

theorem oddEquiv_action (n : ℕ) (f : End (evenObj C X conj n)) :
    oddEquiv rbar r n ((f : evenObj C X conj n ⟶ evenObj C X conj n) ⊵ₗ X) =
      (altFactor C X conj (2 * n)).map (evenEquiv rbar r n f) := by
  have key : ∀ (S : Stage C X conj) (h : altStage rbar r n = S) (f : End S.obj),
      fstEquiv rbar r h (S.fst.map f) = (altFactor C X conj (2 * n)).map (objEquiv rbar r h f) := by
    rintro _ rfl f
    rfl
  exact key _ (altStage_eq_evenStage rbar r n) f

theorem evenEquiv_map (n : ℕ) (f : End (evenObj C X conj n ⊙ₗ X)) :
    evenEquiv rbar r (n + 1) (conj.map f) =
      (altFactor C X conj (2 * n + 1)).map (oddEquiv rbar r n f) := by
  have key : ∀ (S : Stage C X conj) (h : altStage rbar r n = S)
      (h' : altStage rbar r (n + 1) = S.next) (f : End (S.fst.obj S.obj)),
      objEquiv rbar r h' (S.snd.map f) =
        (altFactor C X conj (2 * n + 1)).map (fstEquiv rbar r h f) := by
    rintro _ rfl h' f
    rfl
  exact key _ (altStage_eq_evenStage rbar r n) (altStage_eq_evenStage rbar r (n + 1)) f

/-- Through `evenEquiv`, tensoring on the left with `conj.obj X = X ⊗ X̄` is the same on both
sides. -/
theorem evenEquiv_left (n : ℕ) (f : End (evenObj C X conj n)) :
    evenEquiv rbar r (n + 1) ((evenLeft C X conj n).hom ≫
        conj.obj X ◁ (f : evenObj C X conj n ⟶ evenObj C X conj n) ≫ (evenLeft C X conj n).inv) =
      leftEnd C X conj (2 * n) (evenEquiv rbar r n f) := by
  have key : ∀ (S : Stage C X conj) (h : altStage rbar r n = S)
      (h' : altStage rbar r (n + 1) = S.next) (f : End S.obj),
      objEquiv rbar r h' (S.left.hom ≫ conj.obj X ⊴ₗ (f : S.obj ⟶ S.obj) ≫ S.left.inv :
          S.snd.obj (S.fst.obj S.obj) ⟶ S.snd.obj (S.fst.obj S.obj)) =
        leftEnd C X conj (2 * n) (objEquiv rbar r h f) := by
    rintro _ rfl h' f
    rfl
  exact key _ (altStage_eq_evenStage rbar r n) (altStage_eq_evenStage rbar r (n + 1)) f

/-- The action of `conj.obj X = X ⊗ X̄` on the product of `2 n + 2` factors, in `C`. -/
noncomputable def evenAct (ev : conj.obj X ⊙ₗ X ⟶ X) (n : ℕ) :
    conj.obj X ⊗ evenObj C X conj (n + 1) ⟶ evenObj C X conj (n + 1) :=
  conj.obj X ◁ (evenLeft C X conj n).hom ≫
    (α_ (conj.obj X) (conj.obj X) (evenObj C X conj n)).inv ≫
      altMul ev ▷ evenObj C X conj n ≫ (evenLeft C X conj n).inv

theorem evenEquiv_act (ev : conj.obj X ⊙ₗ X ⟶ X) (n : ℕ) (g : End (evenObj C X conj (n + 1))) :
    conj.obj X ⊴ₗ (evenEquiv rbar r (n + 1) g : altObj C X conj (2 * n + 2) ⟶
        altObj C X conj (2 * n + 2)) ≫ altAct ev (2 * n + 1) =
      altAct ev (2 * n + 1) ≫ evenEquiv rbar r (n + 1) g ↔
    conj.obj X ◁ (g : evenObj C X conj (n + 1) ⟶ evenObj C X conj (n + 1)) ≫ evenAct ev n =
      evenAct ev n ≫ g := by
  have key : ∀ (S : Stage C X conj) (_ : altStage rbar r n = S)
      (h' : altStage rbar r (n + 1) = S.next) (g : End (S.snd.obj (S.fst.obj S.obj))),
      conj.obj X ⊴ₗ (objEquiv rbar r h' g : altObj C X conj (2 * n + 2) ⟶
          altObj C X conj (2 * n + 2)) ≫ altAct ev (2 * n + 1) =
        altAct ev (2 * n + 1) ≫ objEquiv rbar r h' g ↔
      conj.obj X ⊴ₗ (g : S.snd.obj (S.fst.obj S.obj) ⟶ S.snd.obj (S.fst.obj S.obj)) ≫
          (conj.obj X ⊴ₗ S.left.hom ≫ (αₗ (conj.obj X) (conj.obj X) S.obj).inv ≫
            altMul ev ⊵ₗ S.obj ≫ S.left.inv) =
        (conj.obj X ⊴ₗ S.left.hom ≫ (αₗ (conj.obj X) (conj.obj X) S.obj).inv ≫
            altMul ev ⊵ₗ S.obj ≫ S.left.inv) ≫ g := by
    rintro _ rfl h' f
    rw [altAct_succ]
    rfl
  exact key _ (altStage_eq_evenStage rbar r n) (altStage_eq_evenStage rbar r (n + 1)) g

variable [DaggerCategory C] [DaggerCategory M]

theorem evenEquiv_dagger (n : ℕ) (f : evenObj C X conj n ⟶ evenObj C X conj n) :
    evenEquiv rbar r n (dagger f) =
      dagger (evenEquiv rbar r n f : altObj C X conj (2 * n) ⟶ altObj C X conj (2 * n)) := by
  have key : ∀ (S : Stage C X conj) (h : altStage rbar r n = S) (f : S.obj ⟶ S.obj),
      objEquiv rbar r h (dagger f) =
        dagger (objEquiv rbar r h f : altObj C X conj (2 * n) ⟶ altObj C X conj (2 * n)) := by
    rintro _ rfl f
    rfl
  exact key _ (altStage_eq_evenStage rbar r n) f

theorem oddEquiv_dagger (n : ℕ) (f : evenObj C X conj n ⊙ₗ X ⟶ evenObj C X conj n ⊙ₗ X) :
    oddEquiv rbar r n (dagger f) = dagger (oddEquiv rbar r n f :
      altObj C X conj (2 * n + 1) ⟶ altObj C X conj (2 * n + 1)) := by
  have key : ∀ (S : Stage C X conj) (h : altStage rbar r n = S)
      (f : S.fst.obj S.obj ⟶ S.fst.obj S.obj), fstEquiv rbar r h (dagger f) =
        dagger (fstEquiv rbar r h f : altObj C X conj (2 * n + 1) ⟶
          altObj C X conj (2 * n + 1)) := by
    rintro _ rfl f
    rfl
  exact key _ (altStage_eq_evenStage rbar r n) f

theorem evenEquiv_cup (n : ℕ) : evenEquiv rbar r (n + 1)
      (dagger (rbar.app (evenObj C X conj n)) ≫ rbar.app (evenObj C X conj n)) =
    dagger ((altCup rbar r (2 * n)).app (altObj C X conj (2 * n))) ≫
      (altCup rbar r (2 * n)).app (altObj C X conj (2 * n)) := by
  have key : ∀ (S : Stage C X conj) (_ : altStage rbar r n = S)
      (h' : altStage rbar r (n + 1) = S.next),
      objEquiv rbar r h' (dagger (S.cup.app S.obj) ≫ S.cup.app S.obj) =
        dagger ((altCup rbar r (2 * n)).app (altObj C X conj (2 * n))) ≫
          (altCup rbar r (2 * n)).app (altObj C X conj (2 * n)) := by
    rintro _ rfl h'
    rfl
  exact key _ (altStage_eq_evenStage rbar r n) (altStage_eq_evenStage rbar r (n + 1))

theorem oddEquiv_cup (n : ℕ) : oddEquiv rbar r (n + 1)
      (dagger (r.app (evenObj C X conj n ⊙ₗ X)) ≫ r.app (evenObj C X conj n ⊙ₗ X)) =
    dagger ((altCup rbar r (2 * n + 1)).app (altObj C X conj (2 * n + 1))) ≫
      (altCup rbar r (2 * n + 1)).app (altObj C X conj (2 * n + 1)) := by
  have key : ∀ (S : Stage C X conj) (_ : altStage rbar r n = S)
      (h' : altStage rbar r (n + 1) = S.next),
      fstEquiv rbar r h' (dagger (S.cup'.app (S.fst.obj S.obj)) ≫ S.cup'.app (S.fst.obj S.obj)) =
        dagger ((altCup rbar r (2 * n + 1)).app (altObj C X conj (2 * n + 1))) ≫
          (altCup rbar r (2 * n + 1)).app (altObj C X conj (2 * n + 1)) := by
    rintro _ rfl h'
    rfl
  exact key _ (altStage_eq_evenStage rbar r n) (altStage_eq_evenStage rbar r (n + 1))

end Equiv

end Links5
