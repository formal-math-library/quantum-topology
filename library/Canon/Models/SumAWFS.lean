import Canon.CategoryTheory.MorphismProperty.AlgebraicWeakFactorizationSystem
import Mathlib.CategoryTheory.PUnit

namespace Canon.Models.SumAWFS

open CategoryTheory CategoryTheory.MorphismProperty

/-- The functorial factorization `f = [f, 1] ∘ inl` through `Ef = X ⊕ Y` on `Type`. -/
def sumFact : FunctorialFactorizationData (⊤ : MorphismProperty Type) ⊤ where
  Z :=
    { obj f := f.left ⊕ f.right
      map φ := TypeCat.ofHom (Sum.map φ.left φ.right)
      map_id _ := by ext s; cases s <;> rfl
      map_comp _ _ := by ext s; cases s <;> rfl }
  i := { app f := TypeCat.ofHom (Sum.inl : f.left → f.left ⊕ f.right) }
  p :=
    { app f := TypeCat.ofHom (Sum.elim f.hom id : f.left ⊕ f.right → f.right)
      naturality _ _ φ := by
        ext s
        cases s with
        | inl x => exact types_congr_hom φ.w x
        | inr y => rfl }
  fac := rfl
  hi _ := top_apply _
  hp _ := top_apply _

/-- An awfs on `Type`: `Lf = inl : X ⟶ X ⊕ Y`, `Rf = [f, 1] : X ⊕ Y ⟶ Y`,
`δ_f = [inl, inr ∘ inr]`, `μ_f = [1, inr]`; its `F`-algebras are the maps with a chosen
section. -/
def sumAWFS : AlgebraicWeakFactorizationSystem Type where
  fact := sumFact
  δ :=
    { app f := Arrow.homMk (𝟙 _)
        (TypeCat.ofHom (Sum.elim Sum.inl (fun y ↦ Sum.inr (Sum.inr y)) :
          f.left ⊕ f.right → f.left ⊕ (f.left ⊕ f.right))) rfl
      naturality _ _ φ := by
        ext : 1
        · rfl
        · ext s; cases s <;> rfl }
  μ :=
    { app f := Arrow.homMk
        (TypeCat.ofHom (Sum.elim id Sum.inr : (f.left ⊕ f.right) ⊕ f.right → f.left ⊕ f.right))
        (𝟙 _) (by ext s; rcases s with (_ | _) | _ <;> rfl)
      naturality _ _ φ := by
        ext : 1
        · ext s; rcases s with (_ | _) | _ <;> rfl
        · rfl }
  coassoc _ := by
    ext : 1
    · rfl
    · ext s; cases s <;> rfl
  left_counit _ := by
    ext : 1
    · rfl
    · ext s; cases s <;> rfl
  right_counit _ := by
    ext : 1
    · rfl
    · ext s; cases s <;> rfl
  assoc _ := by
    ext : 1
    · ext s; rcases s with ((_ | _) | _) | _ <;> rfl
    · rfl
  left_unit _ := by
    ext : 1
    · rfl
    · rfl
  right_unit _ := by
    ext : 1
    · ext s; cases s <;> rfl
    · rfl
  distrib _ := by ext s; rcases s with (_ | _) | _ <;> rfl

/-- The generating arrow `PEmpty ⟶ PUnit` (`∅ → 1`), as a category of arrows indexed by the
one-object discrete category. -/
abbrev emptyToPUnit : Discrete PUnit.{1} ⥤ Arrow Type :=
  Functor.fromPUnit (Arrow.mk (TypeCat.ofHom (PEmpty.elim : PEmpty.{1} → PUnit.{1})))

/-- The square from `∅ → 1` to `f` picking the point `y` of the codomain. -/
def pointSq {X Y : Type} (f : X ⟶ Y) (y : Y) (d : Discrete PUnit.{1}) :
    emptyToPUnit.obj d ⟶ Arrow.mk f :=
  Arrow.homMk (TypeCat.ofHom fun e ↦ PEmpty.elim e) (TypeCat.ofHom fun _ ↦ y)
    (by ext e; exact PEmpty.elim e)

/-- Every square from `∅ → 1` to `f` is the one picking its bottom point. -/
theorem sq_eq_pointSq {X Y : Type} (f : X ⟶ Y) (d : Discrete PUnit.{1})
    (sq : emptyToPUnit.obj d ⟶ Arrow.mk f) : sq = pointSq f (sq.right PUnit.unit) d := by
  ext : 1
  · ext e; exact PEmpty.elim e
  · ext u; rfl

/-- The structure map of an `F`-algebra has identity codomain component. -/
theorem alg_right (B : sumAWFS.toMonad.Algebra) : B.a.right = 𝟙 _ :=
  (Category.id_comp _).symm.trans (congrArg Arrow.Hom.right B.unit)

/-- The structure map of an `F`-algebra restricts to the identity on the left summand. -/
theorem alg_left_inl (B : sumAWFS.toMonad.Algebra) (x : B.A.left) :
    B.a.left (Sum.inl x) = x :=
  types_congr_hom (congrArg Arrow.Hom.left B.unit) x

/-- The structure map of an `F`-algebra restricted to the right summand is a section. -/
theorem hom_alg_left_inr (B : sumAWFS.toMonad.Algebra) (y : B.A.right) :
    B.A.hom (B.a.left (Sum.inr y)) = y :=
  (types_congr_hom (Arrow.w B.a) (Sum.inr y)).trans (types_congr_hom (alg_right B) y)

/-- The coherent lifts against `∅ → 1` of the carrier of an `F`-algebra: `y ↦ a(inr y)`. -/
def algLifts (B : sumAWFS.toMonad.Algebra) : emptyToPUnit.CoherentLifts B.A.hom where
  lift _ sq := TypeCat.ofHom fun _ ↦ B.a.left (Sum.inr (sq.right PUnit.unit))
  fac_left _ _ := by ext e; exact PEmpty.elim e
  fac_right _ sq := by
    ext u
    exact hom_alg_left_inr B _
  naturality _ _ := rfl

/-- `F-Alg ⥤ J⧄` for `J = (∅ → 1)`. -/
def toRlp : sumAWFS.toMonad.Algebra ⥤ emptyToPUnit.CoherentRlpCat where
  obj B := ⟨B.A, algLifts B⟩
  map φ := ⟨φ.f, fun _ sq ↦ by
    ext u
    exact types_congr_hom (congrArg Arrow.Hom.left φ.h) (Sum.inr (sq.right PUnit.unit))⟩

/-- The section `y ↦ lift(y)` of an arrow with coherent lifts against `∅ → 1`. -/
def sec (P : emptyToPUnit.CoherentRlpCat) (y : P.arrow.right) : P.arrow.left :=
  P.lifts.lift ⟨PUnit.unit⟩ (pointSq P.arrow.hom y ⟨PUnit.unit⟩) PUnit.unit

/-- The map `sec P` is a section of the underlying arrow of `P`. -/
theorem hom_sec (P : emptyToPUnit.CoherentRlpCat) (y : P.arrow.right) :
    P.arrow.hom (sec P y) = y :=
  types_congr_hom (P.lifts.fac_right _ _) PUnit.unit

/-- `J⧄ ⥤ F-Alg` for `J = (∅ → 1)`: an arrow with its section `s` has structure map `[1, s]`. -/
def fromRlp : emptyToPUnit.CoherentRlpCat ⥤ sumAWFS.toMonad.Algebra where
  obj P :=
    { A := P.arrow
      a := Arrow.homMk (f := sumAWFS.toMonad.obj P.arrow) (g := P.arrow)
        (TypeCat.ofHom (Sum.elim id (sec P) : P.arrow.left ⊕ P.arrow.right → P.arrow.left))
        (𝟙 _) (by
          ext s
          cases s with
          | inl x => rfl
          | inr y => exact hom_sec P y)
      unit := by ext <;> rfl
      assoc := by
        ext : 1
        · ext s; rcases s with (_ | _) | _ <;> rfl
        · rfl }
  map {P Q} α :=
    { f := α.hom
      h := by
        ext : 1
        · ext s
          cases s with
          | inl x => rfl
          | inr y =>
            have c := types_congr_hom
              (α.comm ⟨PUnit.unit⟩ (pointSq P.arrow.hom y ⟨PUnit.unit⟩)) PUnit.unit
            refine Eq.trans ?_ c
            exact congrArg (fun t ↦ Q.lifts.lift ⟨PUnit.unit⟩ t PUnit.unit)
              (sq_eq_pointSq _ _ (pointSq P.arrow.hom y ⟨PUnit.unit⟩ ≫ α.hom)).symm
        · rfl }

/-- The equivalence `F-Alg ≌ J⧄` for `sumAWFS` and `J = (∅ → 1)`: an algebra structure is the
same as a coherent choice of lifts against `∅ → 1`, that is, a section. -/
def algEquivRlp : sumAWFS.toMonad.Algebra ≌ emptyToPUnit.CoherentRlpCat :=
  CategoryTheory.Equivalence.mk toRlp fromRlp
    (NatIso.ofComponents (fun B ↦ Monad.Algebra.isoMk (Iso.refl _) (by
      ext : 1
      · ext s
        cases s with
        | inl x => exact (alg_left_inl B x).symm
        | inr y => rfl
      · ext y; exact (types_congr_hom (alg_right B) y).symm))
      (fun _ ↦ Monad.Algebra.Hom.ext rfl))
    (NatIso.ofComponents (fun P ↦
      { hom := ⟨𝟙 _, fun d sq ↦ by
          ext u
          rcases d with ⟨⟨⟩⟩
          exact congrArg (fun t ↦ P.lifts.lift ⟨PUnit.unit⟩ t u) (sq_eq_pointSq _ _ _)⟩
        inv := ⟨𝟙 _, fun d sq ↦ by
          ext u
          rcases d with ⟨⟨⟩⟩
          exact congrArg (fun t ↦ P.lifts.lift ⟨PUnit.unit⟩ t PUnit.unit)
            (sq_eq_pointSq _ _ _).symm⟩
        hom_inv_id := Functor.CoherentRlpCat.Hom.ext rfl
        inv_hom_id := Functor.CoherentRlpCat.Hom.ext rfl })
      (fun _ ↦ Functor.CoherentRlpCat.Hom.ext rfl))

/-- The equivalence `algEquivRlp` commutes with the forgetful functors to `Arrow Type`. -/
def algEquivRlpOverArrow :
    algEquivRlp.functor ⋙ Functor.CoherentRlpCat.forget ≅ sumAWFS.toMonad.forget :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)

/-- The right factor of `f : X ⟶ Y` is `[f, 1] : X ⊕ Y ⟶ Y`. -/
theorem rightFactor_apply {X Y : Type} (f : X ⟶ Y) (s : X ⊕ Y) :
    (sumAWFS.toMonad.obj (Arrow.mk f)).hom s = Sum.elim f id s := rfl

/-- A retract of a split epimorphism is a split epimorphism. -/
theorem isSplitEpi_of_retract {X Y Z W : Type} {f : X ⟶ Y} {g : Z ⟶ W}
    (h : RetractArrow f g) (hg : IsSplitEpi g) : IsSplitEpi f :=
  IsSplitEpi.mk' ⟨h.i.right ≫ section_ g ≫ h.r.left, by
    rw [Category.assoc, Category.assoc, h.r_w, ← Category.assoc (section_ g),
      IsSplitEpi.id, Category.id_comp, h.retract_right]⟩

/-- The carrier of an `F`-algebra of `sumAWFS` is a split epimorphism. -/
theorem isSplitEpi_algebra (B : sumAWFS.toMonad.Algebra) : IsSplitEpi B.A.hom :=
  IsSplitEpi.mk' ⟨TypeCat.ofHom fun y ↦ B.a.left (Sum.inr y), by
    ext y; exact hom_alg_left_inr B y⟩

/-- The `F`-algebra of `sumAWFS` on a map `f` with section `s`: structure map `[1, s]`. -/
def algOfSection {X Y : Type} (f : X ⟶ Y) (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y) :
    sumAWFS.toMonad.Algebra where
  A := Arrow.mk f
  a := Arrow.homMk (f := sumAWFS.toMonad.obj (Arrow.mk f)) (g := Arrow.mk f)
    (TypeCat.ofHom (Sum.elim id s : X ⊕ Y → X)) (𝟙 _) (by
      ext t
      cases t with
      | inl x => rfl
      | inr y => exact types_congr_hom hs y)
  unit := by ext <;> rfl
  assoc := by
    ext : 1
    · ext t; rcases t with (_ | _) | _ <;> rfl
    · rfl

/-- The right class of `sumAWFS` is the class of split epimorphisms (Exercise 12.6.8, `D = 1`,
printed p. 166, pdf p. 182: "epimorphisms admitting a section"). -/
theorem rightClass_iff {X Y : Type} (f : X ⟶ Y) : sumAWFS.rightClass f ↔ IsSplitEpi f := by
  constructor
  · rintro ⟨Z, W, g, h, B, hB⟩
    refine isSplitEpi_of_retract h ?_
    exact isSplitEpi_of_retract (Retract.ofIso (eqToIso hB.symm)) (isSplitEpi_algebra B)
  · intro hf
    exact MorphismProperty.le_retracts _ _
      ⟨algOfSection f (section_ f) (IsSplitEpi.id f), rfl⟩

/-- The generating arrow `∅ → 1` has no section, so it is not in the right class of `sumAWFS`. -/
theorem not_rightClass_pemptyElim :
    ¬ sumAWFS.rightClass (TypeCat.ofHom (PEmpty.elim : PEmpty.{1} → PUnit.{1})) := by
  rw [rightClass_iff]
  intro h
  exact (section_ (TypeCat.ofHom (PEmpty.elim : PEmpty.{1} → PUnit.{1})) PUnit.unit).elim

end Canon.Models.SumAWFS
