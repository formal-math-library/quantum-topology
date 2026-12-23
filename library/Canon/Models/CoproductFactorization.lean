import Canon.CategoryTheory.Endofunctor.Pointed
import Mathlib.CategoryTheory.MorphismProperty.Retract
import Mathlib.CategoryTheory.Types.Basic

universe u

namespace CategoryTheory.Models.CoproductFactorization

open MorphismProperty

/-- Splits every equation between maps of types, or between squares of such maps, into equations
of values and checks them summand by summand. -/
local macro "sum_cases" : tactic => `(tactic|
  (ext x <;> (repeat' (first | rfl | (rcases x with x | x)))))

/-- The functorial factorisation of `f : A → B` as `Sum.inl : A → A ⊕ B` followed by
`Sum.elim f id : A ⊕ B → B`; a square `(u, v)` acts on `A ⊕ B` by `Sum.map u v`. -/
def fact : FunctorialFactorizationData (⊤ : MorphismProperty (Type u)) ⊤ where
  Z :=
    { obj f := f.left ⊕ f.right
      map φ := TypeCat.ofHom (Sum.map φ.left φ.right)
      map_id _ := by sum_cases
      map_comp _ _ := by sum_cases }
  i := { app f := TypeCat.ofHom (Sum.inl : f.left → f.left ⊕ f.right) }
  p :=
    { app f := TypeCat.ofHom (Sum.elim f.hom id : f.left ⊕ f.right → f.right)
      naturality _ _ φ := by
        ext x
        rcases x with x | x
        · exact types_congr_hom φ.w x
        · rfl }
  fac := by ext f x; rfl
  hi _ := trivial
  hp _ := trivial

/-- The comultiplication `Lf ⟶ LLf`: the identity on `A` and `A ⊕ B → A ⊕ (A ⊕ B)`,
`inl a ↦ inl a`, `inr b ↦ inr (inr b)`. -/
def δ : fact.{u}.L ⟶ fact.L ⋙ fact.L where
  app f := Arrow.homMk (𝟙 _)
    (TypeCat.ofHom (X := f.left ⊕ f.right) (Y := f.left ⊕ (f.left ⊕ f.right))
      (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))) (by sum_cases)
  naturality _ _ _ := by sum_cases

/-- The multiplication `RRf ⟶ Rf`: the map `(A ⊕ B) ⊕ B → A ⊕ B`, `inl x ↦ x`, `inr b ↦ inr b`,
and the identity on `B`. -/
def μ : fact.{u}.R ⋙ fact.R ⟶ fact.R where
  app f := Arrow.homMk
    (TypeCat.ofHom (X := (f.left ⊕ f.right) ⊕ f.right) (Y := f.left ⊕ f.right)
      (Sum.elim id Sum.inr)) (𝟙 _) (by sum_cases)
  naturality _ _ _ := by sum_cases

/-- Coassociativity of `δ`. -/
theorem coassoc : ∀ f, δ.{u}.app f ≫ fact.L.map (δ.app f) = δ.app f ≫ δ.app (fact.L.obj f) := by
  intro f; sum_cases

/-- The left counit law of `δ`. -/
theorem left_counit : ∀ f, δ.{u}.app f ≫ fact.copointedL.ε.app (fact.L.obj f) = 𝟙 _ := by
  intro f; sum_cases

/-- The right counit law of `δ`. -/
theorem right_counit : ∀ f, δ.{u}.app f ≫ fact.L.map (fact.copointedL.ε.app f) = 𝟙 _ := by
  intro f; sum_cases

/-- Associativity of `μ`. -/
theorem assoc : ∀ f, fact.{u}.R.map (μ.app f) ≫ μ.app f = μ.app (fact.R.obj f) ≫ μ.app f := by
  intro f; sum_cases

/-- The left unit law of `μ`. -/
theorem left_unit : ∀ f, fact.{u}.pointedR.η.app (fact.R.obj f) ≫ μ.app f = 𝟙 _ := by
  intro f; sum_cases

/-- The right unit law of `μ`. -/
theorem right_unit : ∀ f, fact.{u}.R.map (fact.pointedR.η.app f) ≫ μ.app f = 𝟙 _ := by
  intro f; sum_cases

/-- The distributivity equation of maps `E(Rf) ⟶ E(Lf)` for `δ` and `μ`. -/
theorem distrib : ∀ f, (μ.{u}.app f).left ≫ (δ.app f).right = (δ.app (fact.R.obj f)).right ≫
    fact.Z.map (Arrow.homMk (f := fact.L.obj (fact.R.obj f)) (g := fact.R.obj (fact.L.obj f))
      (δ.app f).right (μ.app f).left ((congrArg Arrow.Hom.right (left_counit f)).trans
        (congrArg Arrow.Hom.left (left_unit f)).symm)) ≫ (μ.app (fact.L.obj f)).left := by
  intro f; sum_cases

/-- The comonad `(L, ε, δ)` on arrows of types: `Lf = Sum.inl`, `ε_f = (1, Sum.elim f id)`. -/
def comonad : Comonad (Arrow (Type u)) where
  toFunctor := fact.L
  ε := fact.copointedL.ε
  δ := δ
  coassoc := coassoc
  left_counit := left_counit
  right_counit := right_counit

/-- The monad `(R, η, μ)` on arrows of types: `Rf = Sum.elim f id`, `η_f = (Sum.inl, 1)`. -/
def monad : Monad (Arrow (Type u)) where
  toFunctor := fact.R
  η := fact.pointedR.η
  μ := μ
  assoc := assoc
  left_unit := left_unit
  right_unit := right_unit

/-- The underlying map of a coalgebra of `comonad` is injective: the structure map sends `g x` to
`inl x`. -/
theorem injective_of_coalgebra (c : comonad.{u}.Coalgebra) : Function.Injective c.A.hom := by
  intro x y h
  have e : ∀ z, c.a.left z = z := fun z ↦ types_congr_hom (congrArg Arrow.Hom.left c.counit) z
  have w : ∀ z, (Sum.inl (c.a.left z) : c.A.left ⊕ c.A.right) = c.a.right (c.A.hom z) :=
    fun z ↦ types_congr_hom (Arrow.w c.a) z
  have := Sum.inl_injective ((w x).trans ((congrArg c.a.right h).trans (w y).symm))
  exact (e x).symm.trans (this.trans (e y))

open Classical in
/-- For a map `g : X → Y`, the map `Y → X ⊕ Y` sending a point `y` of the image to `inl x` for a
chosen `x` with `g x = y`, and every other point `y` to `inr y`: a section of `Sum.elim g id`,
and the structure map of the coalgebra on `g` when `g` is injective. -/
noncomputable def coalgebraMap {X Y : Type u} (g : X → Y) (y : Y) : X ⊕ Y :=
  if h : ∃ x, g x = y then Sum.inl h.choose else Sum.inr y

/-- `coalgebraMap` on a point of the image. -/
theorem coalgebraMap_of_mem {X Y : Type u} (g : X → Y) {y : Y} (h : ∃ x, g x = y) :
    coalgebraMap g y = Sum.inl h.choose := dif_pos h

/-- `coalgebraMap` on a point outside the image. -/
theorem coalgebraMap_of_not_mem {X Y : Type u} (g : X → Y) {y : Y} (h : ¬∃ x, g x = y) :
    coalgebraMap g y = Sum.inr y := dif_neg h

/-- An injective map of types carries a coalgebra structure of `comonad`, with structure map
`(1, coalgebraMap g)`. -/
noncomputable def coalgebraOfInjective {X Y : Type u} (g : X ⟶ Y) (hg : Function.Injective g) :
    comonad.{u}.Coalgebra where
  A := Arrow.mk g
  a := Arrow.homMk (𝟙 _) (TypeCat.ofHom (X := Y) (Y := X ⊕ Y) (coalgebraMap g)) (by
    ext x
    have h : ∃ x', g x' = g x := ⟨x, rfl⟩
    exact (congrArg Sum.inl (hg h.choose_spec)).symm.trans (coalgebraMap_of_mem g h).symm)
  counit := by
    ext y
    · rfl
    · by_cases h : ∃ x, g x = y
      · exact (congrArg (Sum.elim g id) (coalgebraMap_of_mem g h)).trans h.choose_spec
      · exact congrArg (Sum.elim g id) (coalgebraMap_of_not_mem g h)
  coassoc := by
    ext y
    · rfl
    · by_cases h : ∃ x, g x = y
      · exact (congrArg (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)) (coalgebraMap_of_mem g h)).trans
          (congrArg (Sum.map id (coalgebraMap g)) (coalgebraMap_of_mem g h)).symm
      · refine (congrArg (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)) (coalgebraMap_of_not_mem g h)).trans
          ((congrArg Sum.inr (coalgebraMap_of_not_mem g h)).symm.trans ?_)
        exact (congrArg (Sum.map id (coalgebraMap g)) (coalgebraMap_of_not_mem g h)).symm

/-- The underlying map of an algebra of `monad` is surjective: `y` is the image of the structure
map's value at `inr y`. -/
theorem surjective_of_algebra (a : monad.{u}.Algebra) : Function.Surjective a.A.hom := by
  intro y
  have e : ∀ z, a.a.right z = z := fun z ↦ types_congr_hom (congrArg Arrow.Hom.right a.unit) z
  exact ⟨a.a.left (Sum.inr y), (types_congr_hom (Arrow.w a.a) (Sum.inr y)).trans (e y)⟩

/-- A map of types `g` with a section `s` carries an algebra structure of `monad`, with structure
map `(Sum.elim id s, 1)`, whose value at `inr y` is `s y`: different sections, different maps. -/
def algebraOfSection {X Y : Type u} (g : X ⟶ Y) (s : Y → X) (hs : ∀ y, g (s y) = y) :
    monad.{u}.Algebra where
  A := Arrow.mk g
  a := Arrow.homMk (TypeCat.ofHom (X := X ⊕ Y) (Y := X) (Sum.elim id s))
    (𝟙 _) (by
      ext x
      rcases x with x | y
      · rfl
      · exact hs y)
  unit := by sum_cases
  assoc := by sum_cases

/-- A surjective map of types carries an algebra structure of `monad`, with structure map
`(Sum.elim id s, 1)` for a section `s` chosen by `Function.surjInv`. -/
noncomputable def algebraOfSurjective {X Y : Type u} (g : X ⟶ Y) (hg : Function.Surjective g) :
    monad.{u}.Algebra :=
  algebraOfSection g (Function.surjInv hg) (Function.surjInv_eq hg)

/-- The maps of types carrying a coalgebra structure of `comonad` are the monomorphisms. -/
theorem coalgebraMaps_eq :
    (fun _ _ g ↦ ∃ c : comonad.{u}.Coalgebra, c.A = Arrow.mk g : MorphismProperty (Type u)) =
      monomorphisms (Type u) := by
  ext X Y g
  rw [monomorphisms.iff, mono_iff_injective]
  constructor
  · rintro ⟨c, hc⟩
    have := injective_of_coalgebra c
    rw [hc] at this
    exact this
  · intro hg
    exact ⟨coalgebraOfInjective g hg, rfl⟩

/-- The maps of types carrying an algebra structure of `monad` are the epimorphisms. -/
theorem algebraMaps_eq :
    (fun _ _ g ↦ ∃ a : monad.{u}.Algebra, a.A = Arrow.mk g : MorphismProperty (Type u)) =
      epimorphisms (Type u) := by
  ext X Y g
  rw [epimorphisms.iff, epi_iff_surjective]
  constructor
  · rintro ⟨a, ha⟩
    have := surjective_of_algebra a
    rw [ha] at this
    exact this
  · intro hg
    exact ⟨algebraOfSurjective g hg, rfl⟩

/-- The retracts of maps carrying a coalgebra structure of `comonad` are the monomorphisms. -/
theorem retracts_coalgebraMaps_eq :
    MorphismProperty.retracts (fun _ _ g ↦ ∃ c : comonad.{u}.Coalgebra, c.A = Arrow.mk g :
      MorphismProperty (Type u)) = monomorphisms (Type u) := by
  rw [coalgebraMaps_eq]
  exact le_antisymm (retracts_le _) (le_retracts _)

/-- The retracts of maps carrying an algebra structure of `monad` are the epimorphisms. -/
theorem retracts_algebraMaps_eq :
    MorphismProperty.retracts (fun _ _ g ↦ ∃ a : monad.{u}.Algebra, a.A = Arrow.mk g :
      MorphismProperty (Type u)) = epimorphisms (Type u) := by
  rw [algebraMaps_eq]
  exact le_antisymm (retracts_le _) (le_retracts _)

end CategoryTheory.Models.CoproductFactorization
