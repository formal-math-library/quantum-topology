import Canon.Bridge.Proofs.InfinityCat.StableTriangulated
import Canon.Lemmas.InfinityCat.Operators.ColourExact
import Canon.Lemmas.InfinityCat.Operators.UnderlyingFunctor
import Canon.Lemmas.IntegralTransform.AffineMonadSplit
import Canon.Lemmas.IntegralTransform.SplittingTransfer
import Canon.Lemmas.IntegralTransform.UnitSplittingBaseChange
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.IndProper.QCohHomotopy
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.Proofs.QuotientRegular
import Canon.Lemmas.SatakeTheory.RankOne.InfinityCat.Proofs.InvolutionColimit

/-!
# The monad of a product with a derived point splits

Let `O` be an affine prestack whose pushforward of the structure sheaf to the point is the sum of
the unit and its shift by one, as for the self-intersection of the origin of the affine line.  For
every prestack `X` the unit of the monad of `X × O ⟶ X` is then pointwise the first map of a split
short sequence whose quotient is a self-equivalence of the homotopy category of sheaves on `X`,
pointwise the shift by one: this is the forgetful side of the comparison of split comonads.

See more: Ben-Zvi, Francis and Nadler, Proposition 3.10 (projection formula and base change).

## Main results

* `DerivedGeometry.Prestack.UnitPushforwardSplits`: the condition on the derived point.
* `DerivedGeometry.Prestack.exists_splitting_colours_of_isPullback`: monoidal homotopy categories.
* `DerivedGeometry.Prestack.exists_splitting_unit_of_isPullback`: sheaves.
* `DerivedGeometry.Prestack.exists_splitting_unit_derivedPoint`: sheaves on `X × O`.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial MonoidalCategory
  Opposite SSet InfinityCat SatakeTheory.RankOne.InfinityCat InfinityCat.Operators InfinityFoundations
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

open _root_.DerivedGeometry _root_.DerivedGeometry.Prestack

attribute [local instance] InfinityCat.TwoCells.homCategoryQCat

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k))

/-- The pushforward of the structure sheaf of a derived point `O` is the coproduct of the unit,
by the unit map, and a shift by one of a unit. -/
def UnitPushforwardSplits (O : Prestack k) : Prop :=
  ∀ {Γ : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm O)) ⥤
      Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm (Prestack.point k)))}
    (adj : pullbackColourMap hm (toPoint O) ⊣ Γ),
    ∃ (z y : (QCoh (Prestack.point k) : SSet.{u + 1}) _⦋0⦌)
      (ι : colourAt (qcohMonoidal hm (Prestack.point k)) y ⟶ Γ.obj (𝟙_ _)),
      (qcohMonoidal hm (Prestack.point k)).IsUnitObject z ∧
      IsShift (QCoh (Prestack.point k) : SSet.{u + 1}) 1 z y ∧
      Nonempty (IsColimit (BinaryCofan.mk
        (adj.unit.app (𝟙_ _) ≫ Γ.map (Functor.OplaxMonoidal.η _)) ι))

variable {X O W : Prestack k}

/-- The product with `O`, as the strict pullback along the point. -/
abbrev pointProduct (X O : Prestack k) : Prestack k :=
  strictPullback (toPoint X) (toPoint O) O.2

variable (j : W ⟶ X) (v : W ⟶ O) (hsq : IsPullback (Hom.points j) (Hom.points v) X.proj O.proj)

include hsq

/-- **The splitting in monoidal homotopy categories.** -/
theorem exists_splitting_colours_of_isPullback (haff : IsAffineMorphism O.proj)
    (hO : UnitPushforwardSplits hm O)
    [HasShift (hoFunctor.obj (underlyingSSet (qcohMonoidal hm X))) ℤ]
    [HasZeroObject (hoFunctor.obj (underlyingSSet (qcohMonoidal hm X)))]
    [Preadditive (hoFunctor.obj (underlyingSSet (qcohMonoidal hm X)))]
    [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (underlyingSSet (qcohMonoidal hm X))) n).Additive]
    [Pretriangulated (hoFunctor.obj (underlyingSSet (qcohMonoidal hm X)))]
    [Preadditive (Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm X)))]
    [HasShift (Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm X))) ℤ]
    [HasZeroObject (Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm X)))]
    [∀ n : ℤ,
      (shiftFunctor (Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm X))) n).Additive]
    [Pretriangulated (Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm X)))]
    [MonoidalPreadditive (Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm X)))]
    (LX : hoFunctor.obj (underlyingSSet (qcohMonoidal hm X)) ⥤
      Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm X)))
    [LX.CommShift ℤ] [LX.IsTriangulated] (hLX : LX = underlyingToColours (qcohMonoidal hm X))
    (φ : SuspensionIso (underlyingSSet (qcohMonoidal hm X))
      (shiftFunctor (hoFunctor.obj (underlyingSSet (qcohMonoidal hm X))) (1 : ℤ)))
    (hd : ∀ T : Triangle (hoFunctor.obj (underlyingSSet (qcohMonoidal hm X))),
      T ∈ distTriang _ ↔ IsCofiberTriangle φ T) :
    ∃ (Γ : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm W)) ⥤
        Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm X)))
      (adj : pullbackColourMap hm j ⊣ Γ)
      (q : pullbackColourMap hm j ⋙ Γ ⟶
        tensorLeft ((𝟙_ (Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm X))))⟦(1 : ℤ)⟧))
      (w : ∀ M, adj.unit.app M ≫ q.app M = 0),
      ∀ M, Nonempty (ShortComplex.mk _ _ (w M)).Splitting := by
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  have := animatedAlgebras.quasicategory k
  let P := Prestack.point k
  have hw : v ≫ toPoint O = j ≫ toPoint X := ObjectProperty.hom_ext _
    (Over.OverMorphism.ext ((Hom.points_proj v).trans (Hom.points_proj j).symm))
  have hsq' : IsPullback (Hom.points v) (Hom.points j) (Hom.points (toPoint O))
      (Hom.points (toPoint X)) := hsq.flip
  have hjl : leftFibrations (Hom.points j) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp) hsq' O.2
  have : Quasicategory P.points := inferInstanceAs (Quasicategory (animatedAlgebras k : SSet.{u+1}))
  have := (X.2 : leftFibrations X.proj).innerFibration
  have : Quasicategory X.points := SSet.quasicategory_of_innerFibration X.proj
  have hja : IsAffineMorphism (Hom.points j) :=
    IsAffineMorphism.of_isPullback (f := Hom.points (toPoint O)) haff hsq' X.2
  obtain ⟨Γ, adj, hproj⟩ := exists_affineProjection hm j hjl hja
  obtain ⟨Γ₀, adj₀, -⟩ := exists_affineProjection hm (toPoint O) O.2 haff
  obtain ⟨e, hex⟩ := exists_isIso_exchangeMap_unit_of_isPullback hm (toPoint O) O.2 haff
    (toPoint X) (a := v) (p' := j) hw hsq' adj₀ adj
  -- the monoidal homotopy category of sheaves on the point
  have hstP : IsStableCategory (underlyingSSet (qcohMonoidal hm P)) := isStableCategory_qcoh P
  have := hstP.quasicategory
  have := (isStableCategory_qcoh X).quasicategory
  have hcoP : SSet.IsCocomplete.{u} (underlyingSSet (qcohMonoidal hm P)) := isCocomplete_qcoh P
  obtain ⟨_, _, _, _, _, φP, -, hdP⟩ :=
    exists_isTriangulated_hoFunctor (underlyingSSet (qcohMonoidal hm P)) hstP
  obtain ⟨_, _, _, _, _, _, _, LP, _, hLP, _, -, -, -, -⟩ :=
    exists_triangulated_monoidal_of_cocomplete hcoP
      (fun _ hT => preservesColimitsInEachVariable_qcoh_of_field hm P hT)
      hstP.exists_zero φP hdP
  let Q := pullbackColourMap hm (toPoint X)
  obtain ⟨_, hQt, -⟩ := exists_isTriangulated_colourMap.{u} (C := qcohMonoidal hm P)
    (D := qcohMonoidal hm X) LP hLP LX hLX (isSymMonFunctor_pullback hm (toPoint X)) φP hdP φ hd
    hstP.exists_zero (isStableCategory_qcoh X).exists_zero hcoP
    (preservesSmallColimits_underlyingPullback_field (toPoint X))
  have : Q.IsTriangulated := hQt
  obtain ⟨z, y, ι₀, hz, hy, ⟨hc⟩⟩ := hO adj₀
  obtain ⟨iy⟩ := (isShift_iff φP hstP 1 z y).1 hy
  obtain ⟨iz⟩ := nonempty_objColour_iso_unit hz
  let iz' : LP.obj (hoObj z) ≅ 𝟙_ _ :=
    eqToIso (congrArg (fun F => F.obj (hoObj z)) hLP) ≪≫ iz
  let iy' : colourAt (qcohMonoidal hm P) y ≅ LP.obj (hoObj y) :=
    eqToIso (congrArg (fun F => F.obj (hoObj y)) hLP.symm)
  -- the quotient is the shifted unit
  let iL : Q.obj (colourAt (qcohMonoidal hm P) y) ≅
      (𝟙_ (Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm X))))⟦(1 : ℤ)⟧ :=
    Q.mapIso (iy' ≪≫ (LP.mapIso iy).symm ≪≫ (LP.commShiftIso (1 : ℤ)).app _ ≪≫
        (shiftFunctor _ (1 : ℤ)).mapIso iz') ≪≫
      (Q.commShiftIso (1 : ℤ)).app _ ≪≫
        (shiftFunctor _ (1 : ℤ)).mapIso (Functor.Monoidal.εIso Q).symm
  let _ := adj₀.rightAdjointLaxMonoidal
  have : adj₀.IsMonoidal := inferInstance
  let _ := adj.rightAdjointLaxMonoidal
  have : adj.IsMonoidal := inferInstance
  rw [adj₀.unit_app_unit_comp_map_η] at hc
  -- the two projections of the coproduct
  let p₀ : Γ₀.obj (𝟙_ _) ⟶ colourAt (qcohMonoidal hm P) y :=
    hc.desc (BinaryCofan.mk 0 (𝟙 _))
  let r₀ : Γ₀.obj (𝟙_ _) ⟶ 𝟙_ _ := hc.desc (BinaryCofan.mk (𝟙 _) 0)
  have hp : Functor.LaxMonoidal.ε Γ₀ ≫ p₀ = 0 ∧ ι₀ ≫ p₀ = 𝟙 _ :=
    ⟨hc.fac (BinaryCofan.mk 0 (𝟙 _)) ⟨WalkingPair.left⟩,
      hc.fac (BinaryCofan.mk 0 (𝟙 _)) ⟨WalkingPair.right⟩⟩
  have hr : Functor.LaxMonoidal.ε Γ₀ ≫ r₀ = 𝟙 _ ∧ ι₀ ≫ r₀ = 0 :=
    ⟨hc.fac (BinaryCofan.mk (𝟙 _) 0) ⟨WalkingPair.left⟩,
      hc.fac (BinaryCofan.mk (𝟙 _) 0) ⟨WalkingPair.right⟩⟩
  have w₁ := hp.1
  let S₁ : (ShortComplex.mk _ _ w₁).Splitting :=
    { r := r₀
      s := ι₀
      f_r := hr.1
      s_g := hp.2
      id := by
        refine BinaryCofan.IsColimit.hom_ext hc ?_ ?_
        · show Functor.LaxMonoidal.ε Γ₀ ≫ (r₀ ≫ _ + p₀ ≫ ι₀) = Functor.LaxMonoidal.ε Γ₀ ≫ 𝟙 _
          simp [reassoc_of% hr.1, reassoc_of% hp.1]
        · show ι₀ ≫ (r₀ ≫ _ + p₀ ≫ ι₀) = ι₀ ≫ 𝟙 _
          simp [reassoc_of% hr.2, reassoc_of% hp.2] }
  obtain ⟨p₁, w₂, ⟨S₂⟩⟩ := IntegralTransform.exists_splitting_ε_of_baseChange adj₀ adj e.hom
    p₀ w₁ S₁
  have w₃ : Functor.LaxMonoidal.ε Γ ≫ p₁ ≫ iL.hom = 0 := by
    rw [reassoc_of% w₂, zero_comp]
  let S₃ : (ShortComplex.mk _ _ w₃).Splitting :=
    S₂.ofIso (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) iL (by simp) (by simp))
  have : ∀ B, IsIso (IntegralTransform.AffineMonad.comparison adj B) := fun B => by
    have := hproj B (𝟙_ _)
    have : IsIso (adj.projectionMapRight (𝟙_ _) B) := by
      rw [adj.projectionMapRight_eq]; infer_instance
    unfold IntegralTransform.AffineMonad.comparison
    infer_instance
  exact ⟨Γ, adj, IntegralTransform.AffineMonad.exists_splitting_unit adj (p₁ ≫ iL.hom) w₃ S₃⟩

/-- **The monad of a product with `O` splits.**  For every adjunction of pullback to a product
with the derived point, the unit of the monad on the homotopy category of sheaves on `X` is
pointwise the first map of a split short sequence with quotient a self-equivalence, pointwise the
shift by one. -/
theorem exists_splitting_unit_of_isPullback (haff : IsAffineMorphism O.proj)
    (hO : UnitPushforwardSplits hm O) {hX : Quasicategory (QCoh X : SSet.{u + 1})}
    {hU : Quasicategory (QCoh W : SSet.{u + 1})}
    {G : (⟨_, hU⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hX⟩}
    (adj₀ : Bicategory.Adjunction (a := (⟨_, hX⟩ : SSet.QCat.{u + 1}))
      (b := (⟨_, hU⟩ : SSet.QCat.{u + 1})) (ObjectProperty.homMk
        (underlyingPullback j)) G) :
    letI : Preadditive (((truncation 2).obj (QCoh X : SSet.{u + 1})).HomotopyCategory) :=
      hoPreadditive (isStableCategory_qcoh X)
    let h : (⟨_, hX⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hU⟩ := ObjectProperty.homMk
      (underlyingPullback j)
    ∃ (E : ((truncation 2).obj (QCoh X : SSet.{u + 1})).HomotopyCategory ≌
        ((truncation 2).obj (QCoh X : SSet.{u + 1})).HomotopyCategory)
      (_ : E.functor.Additive) (_ : (HoCat.functor (h ≫ G)).Additive)
      (q : TwoCells.toHo.obj (h ≫ G) ⟶ E.functor)
      (w : ∀ a, (TwoCells.toHo.map adj₀.unit).app a ≫ q.app a = 0),
      (∀ a, Nonempty (ShortComplex.mk _ _ (w a)).Splitting) ∧
      ∀ x, ∃ y, IsShift (QCoh X : SSet.{u + 1}) 1 x y ∧
        Nonempty (E.functor.obj (Truncated.HomotopyCategory.mk x) ≅
          Truncated.HomotopyCategory.mk y) := by
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  have hst : IsStableCategory (underlyingSSet (qcohMonoidal hm X)) := isStableCategory_qcoh X
  have := hst.quasicategory
  have hco : SSet.IsCocomplete.{u} (underlyingSSet (qcohMonoidal hm X)) := isCocomplete_qcoh X
  let _ : Preadditive (hoFunctor.obj (underlyingSSet (qcohMonoidal hm X))) := hoPreadditive hst
  let _ : HasShift (hoFunctor.obj (underlyingSSet (qcohMonoidal hm X))) ℤ := suspensionHasShift hst
  have := hasZeroObject_hoFunctor hst.exists_zero
  have : ∀ n : ℤ, (shiftFunctor
      (hoFunctor.obj (underlyingSSet (qcohMonoidal hm X))) n).Additive :=
    fun n => additive_shiftFunctor_hoFunctor hst n
  let φ := suspensionShiftIso hst
  let _ : Pretriangulated (hoFunctor.obj (underlyingSSet (qcohMonoidal hm X))) :=
    cofiberPretriangulated hst φ
  obtain ⟨_, _, _, _, _, _, hcs, LX, _, hLX, _, hXt, -, -, -⟩ :=
    exists_triangulated_monoidal_of_cocomplete hco
      (fun _ hT => preservesColimitsInEachVariable_qcoh_of_field hm X hT)
      hst.exists_zero φ fun _ => Iff.rfl
  obtain ⟨Γ, adj, q, w, hS⟩ := exists_splitting_colours_of_isPullback hm j v hsq haff hO LX hLX φ
    fun _ => Iff.rfl
  let C := Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hm X))
  -- tensoring with the shifted unit
  let c : ∀ (n : ℤ) (B : C), ((𝟙_ C)⟦n⟧) ⊗ B ≅ B⟦n⟧ := fun n B =>
    ((MonoidalCategory.tensorRight B).commShiftIso n).app (𝟙_ C) ≪≫ (shiftFunctor C n).mapIso (λ_ B)
  let E₀ := IntegralTransform.tensorLeftEquivalence
    (L := (𝟙_ C)⟦(1 : ℤ)⟧) (L' := (𝟙_ C)⟦(-1 : ℤ)⟧)
    (c (-1) _ ≪≫ (shiftFunctorCompIsoId C (1 : ℤ) (-1) (by omega)).app _)
    (c 1 _ ≪≫ (shiftFunctorCompIsoId C (-1 : ℤ) 1 (by omega)).app _)
  have := isEquivalence_underlyingToColours (qcohMonoidal hm X)
  have := isEquivalence_underlyingToColours (qcohMonoidal hm W)
  let _ : Preadditive (((truncation 2).obj
      (underlying (qcohMonoidal hm X).proj).toSSet).HomotopyCategory) := hoPreadditive hst
  let e := (underlyingToColours (qcohMonoidal hm X)).asEquivalence
  let e' := (underlyingToColours (qcohMonoidal hm W)).asEquivalence
  have : e.functor.Additive := by
    show (underlyingToColours (qcohMonoidal hm X)).Additive
    exact hLX ▸ (inferInstance : LX.Additive)
  have : e.inverse.Additive := inferInstance
  let hF := isSymMonFunctor_pullback hm j
  obtain ⟨q₁, w₁, hS₁⟩ := IntegralTransform.exists_splitting_unit_of_equivalence e e' adj
    (TwoCells.homotopyAdjunction adj₀) (underlyingColoursIso (C := qcohMonoidal hm X)
      (D := qcohMonoidal hm W) hF) q w hS
  let E := e.trans (E₀.trans e.symm)
  have : E₀.functor.Additive := inferInstanceAs (tensorLeft ((𝟙_ C)⟦(1 : ℤ)⟧)).Additive
  have hEa : E.functor.Additive :=
    inferInstanceAs (e.functor ⋙ E₀.functor ⋙ e.inverse).Additive
  let h : (⟨_, hX⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hU⟩ := ObjectProperty.homMk (underlyingPullback j)
  let q₂ : TwoCells.toHo.obj (h ≫ G) ⟶ E.functor :=
    { app := fun a => q₁.app a
      naturality := fun a b m => by
        obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective a
        obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective b
        exact (congrArg (· ≫ q₁.app _) (TwoCells.functor_comp_map h G m)).trans
          (q₁.naturality m) }
  have w₂ : ∀ a, (TwoCells.toHo.map adj₀.unit).app a ≫ q₂.app a = 0 := fun a => by
    obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective a
    exact w₁ _
  refine ⟨E, hEa, ?_, q₂, w₂, fun a => ?_, fun x => ?_⟩
  · let _ : Preadditive (hoFunctor.obj (QCoh W : SSet.{u + 1})) :=
      hoPreadditive (isStableCategory_qcoh _)
    let _ : Preadditive (((truncation 2).obj (QCoh W :
        SSet.{u + 1})).HomotopyCategory) := hoPreadditive (isStableCategory_qcoh _)
    have : (HoCat.functor h).Additive :=
      additive_hoFunctor_map.{u} hst (isStableCategory_qcoh W) hco
        (preservesSmallColimits_underlyingPullback_field j)
    have : (HoCat.functor G).Additive := (TwoCells.homotopyAdjunction adj₀).right_adjoint_additive
    refine ⟨fun {a b} {m n} => ?_⟩
    obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective a
    obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective b
    rw [TwoCells.functor_comp_map, TwoCells.functor_comp_map, TwoCells.functor_comp_map,
      (HoCat.functor h).map_add, (HoCat.functor G).map_add]
    rfl
  · obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective a
    exact hS₁ (Truncated.HomotopyCategory.mk x)
  · let x₁ : hoFunctor.obj (underlyingSSet (qcohMonoidal hm X)) := hoObj x
    let y₁ := x₁⟦(1 : ℤ)⟧
    obtain ⟨y, hy⟩ : ∃ y, hoObj y = y₁ := Truncated.HomotopyCategory.mk_surjective y₁
    refine ⟨y, (isShift_iff φ hst 1 x y).2
      ⟨eqToIso (C := hoFunctor.obj (underlyingSSet (qcohMonoidal hm X))) hy.symm⟩, ⟨?_⟩⟩
    refine e.inverse.mapIso (c 1 _) ≪≫ ?_
    refine e.inverse.mapIso ?_ ≪≫ (e.unitIso.app _).symm
    exact (shiftFunctor C (1 : ℤ)).mapIso
        (eqToIso (congrArg (fun F => F.obj (hoObj x)) hLX.symm)) ≪≫
      ((LX.commShiftIso (1 : ℤ)).app _).symm ≪≫ LX.mapIso (eqToIso hy.symm) ≪≫
        eqToIso (congrArg (fun F => F.obj (hoObj y)) hLX)

omit hsq

/-- **The monad of `X × O ⟶ X` splits.**  For every adjunction of pullback to the product with
the derived point, the unit of the monad on the homotopy category of sheaves on `X` is pointwise
the first map of a split short sequence with quotient a self-equivalence, pointwise the shift by
one. -/
theorem exists_splitting_unit_derivedPoint (haff : IsAffineMorphism O.proj)
    (hO : UnitPushforwardSplits hm O) {hX : Quasicategory (QCoh X : SSet.{u + 1})}
    {hU : Quasicategory (QCoh (pointProduct X O) : SSet.{u + 1})}
    {G : (⟨_, hU⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hX⟩}
    (adj₀ : Bicategory.Adjunction (a := (⟨_, hX⟩ : SSet.QCat.{u + 1}))
      (b := (⟨_, hU⟩ : SSet.QCat.{u + 1})) (ObjectProperty.homMk
        (underlyingPullback (strictPullback.fst (toPoint X) (toPoint O) O.2))) G) :
    letI : Preadditive (((truncation 2).obj (QCoh X : SSet.{u + 1})).HomotopyCategory) :=
      hoPreadditive (isStableCategory_qcoh X)
    let h : (⟨_, hX⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hU⟩ := ObjectProperty.homMk
      (underlyingPullback (strictPullback.fst (toPoint X) (toPoint O) O.2))
    ∃ (E : ((truncation 2).obj (QCoh X : SSet.{u + 1})).HomotopyCategory ≌
        ((truncation 2).obj (QCoh X : SSet.{u + 1})).HomotopyCategory)
      (_ : E.functor.Additive) (_ : (HoCat.functor (h ≫ G)).Additive)
      (q : TwoCells.toHo.obj (h ≫ G) ⟶ E.functor)
      (w : ∀ a, (TwoCells.toHo.map adj₀.unit).app a ≫ q.app a = 0),
      (∀ a, Nonempty (ShortComplex.mk _ _ (w a)).Splitting) ∧
      ∀ x, ∃ y, IsShift (QCoh X : SSet.{u + 1}) 1 x y ∧
        Nonempty (E.functor.obj (Truncated.HomotopyCategory.mk x) ≅
          Truncated.HomotopyCategory.mk y) := by
  exact exists_splitting_unit_of_isPullback hm _ _
    (strictPullback.isPullback_points (toPoint X) (toPoint O) O.2) haff hO adj₀

end SatakeTheory.RankOne.DerivedGeometry.Prestack

end
