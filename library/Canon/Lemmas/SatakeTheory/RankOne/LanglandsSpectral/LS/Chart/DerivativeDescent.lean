import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.SeriesLevels.Descent
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Chart.ConeEdges
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Chart.DerivativeEdges
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Chart.PointEdges

/-!
# Injectivity on split extensions of all points from the chart

A left fibration that is injective on split extensions in all nonnegative degrees and local along
the squares of split sequences is injective along the extensions `zT ⊕ zN[n] → zT` of all points
`z` with sheets at once, for `n ≥ 1`: descend from the chart to the levels along the thickenings,
pass the squares of the thickened sequences and of the derivative, and descend to the points.

## Main results

* `LanglandsSpectral.edgeInjective_extensionEdges`
-/

universe u

open CategoryTheory Limits MonoidalCategory Opposite Simplicial
open InfinityCat DerivedGeometry DerivedGeometry.DeRhamLine LanglandsStatement.FormalLine
open CommDGAlgCat TrivSqZeroExt
open SSet (leftFibrations)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

open _root_.LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] {Q : ObjectProperty (LinePoint k)}
  {J : Q.FullSubcategory ⥤ Type u} (hQ : ∀ z, Q z → ∀ m, Q (z.thickening m))
  (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module T N]
  (t : SheetsOf J) {p : ∀ (z : SheetsOf J) (m : ℕ), t ⟶ thickPoint hQ z m}
  (hp : ∀ z m, ((sheetsIncl J).map (p z m)).toAlgHom (coord k ((sheetsIncl J).obj t).alg) =
    coord k (((sheetsIncl J).obj z).thickening m).alg)
  (hext : ∀ {w : SheetsOf J} (f g : t ⟶ w),
    ((sheetsIncl J).map f).toAlgHom (coord k ((sheetsIncl J).obj t).alg) =
      ((sheetsIncl J).map g).toAlgHom (coord k ((sheetsIncl J).obj t).alg) → f = g)

/-- The zero section `z[m+i]T ⊕ 0 → z[m+i]T ⊕ z[m+i]N[n]`. -/
abbrev thickenedZero (i : ℕ) (n : ℤ) (a : SeriesLevel J) :
    squareZeroShift k (sheetTensor T (thickened hQ i a)) PUnit.{u + 1} n ⟶
      squareZeroShift k (sheetTensor T (thickened hQ i a))
        (SheetModule T N (thickened hQ i a)) n :=
  shiftNat (AlgHom.id k _) (0 : PUnit.{u + 1} →+ SheetModule T N (thickened hQ i a))
    (fun _ _ => (smul_zero _).symm) n

/-- The thickened extensions split over their bases. -/
def thickenedChains (i : ℕ) (n : ℤ) : SeriesLevel J ⥤ ComposableArrows (CommDGAlgCat.{u} k) 2 where
  obj a := ComposableArrows.mk₂ (thickenedZero hQ T N i n a)
    (((thickenedCones hQ T N i t hp hext n).obj a).map
      (WithInitial.incl.map WalkingCospan.Hom.inl))
  map {a b} f := ComposableArrows.homMk₂
    (((thickenedCones hQ T N i t hp hext n).map f).app (WithInitial.of WalkingCospan.one))
    (((thickenedCones hQ T N i t hp hext n).map f).app (WithInitial.of WalkingCospan.left))
    (((thickenedCones hQ T N i t hp hext n).map f).app (WithInitial.of WalkingCospan.one))
    (hom_ext_apply fun (x : TrivSqZeroExt (sheetTensor T (thickened hQ i a)) PUnit.{u + 1}) => by
      show extensionMap (sheetTensorMap T (thickenedMap hQ i t hp hext f))
          (sheetModuleMap T N (thickenedMap hQ i t hp hext f)) (ExtendedModule.map_smul _ _)
          (extensionMap (AlgHom.id k _) (0 : PUnit.{u + 1} →+ _) (fun _ _ => (smul_zero _).symm)
            x) =
        extensionMap (AlgHom.id k _) (0 : PUnit.{u + 1} →+ _) (fun _ _ => (smul_zero _).symm)
          (extensionMap (sheetTensorMap T (thickenedMap hQ i t hp hext f))
            (0 : PUnit.{u + 1} →+ PUnit.{u + 1}) (fun _ _ => rfl) x)
      exact TrivSqZeroExt.ext (by simp) (by simp))
    (((thickenedCones hQ T N i t hp hext n).map f).naturality
      (WithInitial.incl.map WalkingCospan.Hom.inl))
  map_id a := by
    have h := (thickenedCones hQ T N i t hp hext n).map_id a
    exact ComposableArrows.hom_ext₂ (congr_app h (WithInitial.of WalkingCospan.one))
      (congr_app h (WithInitial.of WalkingCospan.left))
      (congr_app h (WithInitial.of WalkingCospan.one))
  map_comp f g := by
    have h := (thickenedCones hQ T N i t hp hext n).map_comp f g
    exact ComposableArrows.hom_ext₂ (congr_app h (WithInitial.of WalkingCospan.one))
      (congr_app h (WithInitial.of WalkingCospan.left))
      (congr_app h (WithInitial.of WalkingCospan.one))

/-- The extensions of the points through those of the thickenings of offset two. -/
def derivativeChains (n : ℤ) : SeriesLevel J ⥤ ComposableArrows (CommDGAlgCat.{u} k) 2 where
  obj a := ComposableArrows.mk₂
    (((derivativeCones hQ T N t hp hext n).obj a).map
      (WithInitial.starInitial.to (WithInitial.of WalkingCospan.left)))
    (((thickenedCones hQ T N 2 t hp hext n).obj a).map
      (WithInitial.starInitial.to (WithInitial.of WalkingCospan.right)))
  map {a b} f := ComposableArrows.homMk₂
    (((derivativeCones hQ T N t hp hext n).map f).app WithInitial.star)
    (((thickenedCones hQ T N 2 t hp hext n).map f).app WithInitial.star)
    (((thickenedCones hQ T N 2 t hp hext n).map f).app (WithInitial.of WalkingCospan.right))
    (((derivativeCones hQ T N t hp hext n).map f).naturality
      (WithInitial.starInitial.to (WithInitial.of WalkingCospan.left)))
    (((thickenedCones hQ T N 2 t hp hext n).map f).naturality
      (WithInitial.starInitial.to (WithInitial.of WalkingCospan.right)))
  map_id a := by
    have h := (thickenedCones hQ T N 2 t hp hext n).map_id a
    exact ComposableArrows.hom_ext₂
      (congr_app ((derivativeCones hQ T N t hp hext n).map_id a) WithInitial.star)
      (congr_app h WithInitial.star) (congr_app h (WithInitial.of WalkingCospan.right))
  map_comp f g := by
    have h := (thickenedCones hQ T N 2 t hp hext n).map_comp f g
    exact ComposableArrows.hom_ext₂
      (congr_app ((derivativeCones hQ T N t hp hext n).map_comp f g) WithInitial.star)
      (congr_app h WithInitial.star) (congr_app h (WithInitial.of WalkingCospan.right))

omit [CharZero k] in
/-- Around a square of split extensions from its discrete corner is its bottom. -/
theorem splitSection_incl_toBase (R : Type u) [CommRing R] [Algebra k R] (M : Type u)
    [AddCommGroup M] [Module k M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]
    [IsScalarTower k R M] (j : ℤ) :
    (splitSection k R M j ≫ (splitSquareZero k R M j).incl) ≫ (splitSquareZero k R M j).toBase =
      (splitSquareZero k R M j).bottom := by
  rw [Category.assoc, SquareZeroIdeals.incl_toBase, ← Category.assoc]
  erw [splitSection_commQuotientMap k R M j, Category.id_comp]

omit [CharZero k] in
/-- The cospan of the chain around a square of split extensions is that of the square. -/
theorem cospanToChain_splitChain (R : Type u) [CommRing R] [Algebra k R] (M : Type u)
    [AddCommGroup M] [Module k M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]
    [IsScalarTower k R M] (j : ℤ) :
    cospanToChain ⋙ splitChain k R M j =
      WithInitial.incl ⋙ coneFunctor (splitSquareZero k R M j).squareCone := by
  refine CategoryTheory.Functor.ext (fun x => ?_) fun x y f => ?_
  · rcases x with _ | _ | _ <;> rfl
  · change WidePullbackShape.Hom x y at f
    cases f with
    | id =>
      rw [show WidePullbackShape.Hom.id x = 𝟙 x from rfl, CategoryTheory.Functor.map_id,
        CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
    | term w =>
      cases w
      · exact ((Category.id_comp _).trans (Category.comp_id _)).symm
      · exact (splitSection_incl_toBase R M j).trans
          ((Category.id_comp _).trans (Category.comp_id _)).symm

omit [CharZero k] in
/-- The cospan of a chain is that of the square of split extensions. -/
theorem splitChains_cospanToChain (i : ℕ) (j : ℤ) :
    splitChains hQ T N i t hp hext j ⋙ (Functor.whiskeringLeft _ _ _).obj cospanToChain =
      splitCones hQ T N i t hp hext j ⋙
        (Functor.whiskeringLeft _ _ _).obj WithInitial.incl := by
  have hobj : ∀ a, cospanToChain ⋙ (splitChains hQ T N i t hp hext j).obj a =
      WithInitial.incl ⋙ (splitCones hQ T N i t hp hext j).obj a := fun a =>
    cospanToChain_splitChain (k := k) (sheetTensor T a.point) (ThickenedModule hQ T N i a) j
  refine CategoryTheory.Functor.ext hobj fun a b f => NatTrans.ext (funext fun x => ?_)
  rcases x with _ | _ | _ <;>
    simp only [NatTrans.comp_app, eqToHom_app] <;>
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm

variable {W : Over (animatedAlgebras k : SSet.{u + 1})} (hW : leftFibrations W.hom)
  (hinj : ∀ n : ℕ, InjectiveOnShift W n)
  (hthick : ∀ (i m : ℕ) (a : SeriesLevel J),
    SSet.IsLocalAlong (coneInclusion ((thickenedSequence hQ T N i a).cone (m : ℤ))) W)
  (hder : ∀ m : ℕ, m ≠ 0 → ∀ a : SeriesLevel J,
    SSet.IsLocalAlong (coneInclusion ((derivativeSequence hQ T N a).cone (m : ℤ))) W)
  (hpost : IsPostnikovLocal W)

include hW hinj hthick

/-- **Injectivity at the edges from the apexes of the thickened squares to the points.** -/
theorem edgeInjective_thickenedCones (i m : ℕ) :
    EdgeInjective W (edgeOf (thickenedCones hQ T N i t hp hext (m : ℤ))
      (WithInitial.starInitial.to (WithInitial.of WalkingCospan.right))) := by
  have := animatedAlgebras.quasicategory k
  let F := thickenedCones hQ T N i t hp hext (m : ℤ)
  let e := WithInitial.incl.map (WalkingCospan.Hom.inl :
    WalkingCospan.left ⟶ WalkingCospan.one)
  have hm : (0 : ℤ) ≤ m := Int.natCast_nonneg m
  have hdeg := thickenedCones_connective hQ T N i t hp hext hm
  have h₀ : EdgeInjective W (Under.forget t ⋙ extensionEdges J T N (m : ℤ)) :=
    edgeInjective_under_of_transports hW _ fun x x' y hx hx' =>
      π₀_mk_eq_of_splitAugment hW (hinj m) _ _ x x' y hx hx'
  have h₁ := (edgeInjective_iff_of_isLocalOver hW (levelThickening t hQ hp hext i)
    (fun G => isLocalOver_whiskerRight_levelThickening t hQ hp hext hW i G) _).1 h₀
  have h₂ : EdgeInjective W (edgeOf F e) :=
    (injectiveAlong_iff_of_isHomologyBijective hW _ (thickeningToLeft hQ T N i t hp hext m)
      (fun l j => extensionEdges_connective J T N hm _ j) (fun l j => hdeg l _)
      (isHomologyBijective_thickeningToLeft hQ T N i t hp hext m)).1 h₁
  let C := thickenedChains hQ T N t hp hext i (m : ℤ)
  let η : edgeOf C (homOfLE (show (1 : Fin 3) ≤ 2 by decide)) ⟶ edgeOf F e :=
    { app a := ComposableArrows.homMk₁ (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans (Category.id_comp _).symm)
      naturality _ _ _ := ComposableArrows.hom_ext₁
        ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm) }
  have hη : ∀ l j, IsHomologyBijective ((η.app l).app j) := fun l j => by
    fin_cases j <;> exact isHomologyBijective_id _
  have hC : ∀ l j, ∀ q < 0, ((C.obj l).obj j).obj.deg q = ⊥ := fun l j => by
    match j with
    | 0 => exact hdeg l (WithInitial.of WalkingCospan.one)
    | 1 => exact hdeg l (WithInitial.of WalkingCospan.left)
    | 2 => exact hdeg l (WithInitial.of WalkingCospan.one)
  have h₃ : EdgeConnected W (edgeOf F e) := by
    refine (connectedAlong_iff_of_isHomologyBijective hW _ η (fun l j => hC l _)
      (fun l j => hdeg l _) hη).1 (edgeConnected_of_chain hW C hC (fun l => ?_) ?_)
    · have h : (C.obj l).map (homOfLE (Fin.zero_le (2 : Fin 3))) = 𝟙 _ :=
        hom_ext_apply fun
          (x : TrivSqZeroExt (sheetTensor T (thickened hQ i l)) PUnit.{u + 1}) => by
          show extensionMap (AlgHom.id k _) _ (thickenedSequence hQ T N i l).proj_smul
            (extensionMap (AlgHom.id k _) (0 : PUnit.{u + 1} →+ _)
              (fun _ _ => (smul_zero _).symm) x) = x
          exact TrivSqZeroExt.ext (by simp) (Subsingleton.elim _ _)
      rw [h]
      exact isHomologyBijective_id _
    · exact (injectiveAlong_iff_of_isHomologyBijective hW _ η (fun l j => hC l _)
        (fun l j => hdeg l _) hη).2 h₂
  exact edgeInjective_starRight_of_edgeConnected hW F (fun l => hthick i m l) h₃

include t hp hext hder hpost in
/-- **Injectivity along the extensions of all points with sheets**, in positive degrees. -/
theorem edgeInjective_extensionEdges (m : ℕ) :
    EdgeInjective W (extensionEdges J T N ((m : ℤ) + 1)) := by
  have := animatedAlgebras.quasicategory k
  let n : ℤ := (m : ℤ) + 1
  have hm : (0 : ℤ) ≤ m := Int.natCast_nonneg m
  have hn : (0 : ℤ) ≤ n := by omega
  let S := splitCones hQ T N 1 t hp hext (m : ℤ)
  let D := derivativeCones hQ T N t hp hext n
  have hS := splitCones_connective hQ T N 1 t hp hext hm
  have hD := derivativeCones_connective hQ T N t hp hext hn
  have hq : ∀ a : SeriesLevel J, IsHomologyBijective
      ((splitChains hQ T N 1 t hp hext (m : ℤ)).obj a |>.map
        (homOfLE (Fin.zero_le (1 : Fin 3)))) := fun a => by
    let s := splitSquareZero k (sheetTensor T a.point) (ThickenedModule hQ T N 1 a) (m : ℤ)
    show IsHomologyBijective (splitSection k (sheetTensor T a.point)
      (ThickenedModule hQ T N 1 a) (m : ℤ) ≫ s.incl)
    refine IsHomologyBijective.of_trans (g := s.toQuot) (isHomologyBijective_of_surjective _
      s.toQuot_surjective fun _ ha hda => SquareZeroIdeals.exists_toQuot_primitive' _ ha hda) ?_
    rw [Category.assoc, SquareZeroIdeals.incl_toQuot]
    erw [splitSection_commQuotientMap]
    exact isHomologyBijective_id _
  have h₁ : EdgeInjective W (edgeOf S
      (WithInitial.starInitial.to (WithInitial.of WalkingCospan.right))) :=
    (injectiveAlong_iff_of_isHomologyBijective hW _ (splitToThickened hQ T N 1 t hp hext m)
      (fun l j => hS l _) (fun l j => thickenedCones_connective hQ T N 1 t hp hext hm l _)
      (isHomologyBijective_splitToThickened hQ T N 1 t hp hext m)).2
        (edgeInjective_thickenedCones hQ T N t hp hext hW hinj hthick 1 m)
  have h₂ : EdgeConnected W (edgeOf D (WithInitial.incl.map WalkingCospan.Hom.inr)) :=
    (connectedAlong_iff_of_isHomologyBijective hW _ (splitToDerivative hQ T N t hp hext m)
      (fun l j => hS l _) (fun l j => hD l _)
      (isHomologyBijective_splitToDerivative hQ T N t hp hext m)).1
      (edgeConnected_of_edgeInjective hW S (fun l => hpost.split _ _ m)
        (splitChains hQ T N 1 t hp hext m) (splitChains_cospanToChain hQ T N t hp hext 1 m)
        (splitChains_connective hQ T N 1 t hp hext hm) hq h₁)
  have hloc : ∀ a, SSet.IsLocalAlong
      (coneInclusion ((derivativeSequence hQ T N a).cone n)) W := fun a => by
    have := hder (m + 1) (Nat.succ_ne_zero m) a
    rwa [Nat.cast_add, Nat.cast_one] at this
  have h₃ := edgeInjective_starLeft_of_edgeConnected hW D hloc h₂
  have h₄ : EdgeInjective W (edgeOf (thickenedCones hQ T N 2 t hp hext n)
      (WithInitial.starInitial.to (WithInitial.of WalkingCospan.right))) := by
    have := edgeInjective_thickenedCones hQ T N t hp hext hW hinj hthick 2 (m + 1)
    rwa [Nat.cast_add, Nat.cast_one] at this
  let C := derivativeChains hQ T N t hp hext n
  have hC : ∀ l j, ∀ q < 0, ((C.obj l).obj j).obj.deg q = ⊥ := fun l j => by
    match j with
    | 0 => exact hD l WithInitial.star
    | 1 => exact thickenedCones_connective hQ T N 2 t hp hext hn l WithInitial.star
    | 2 =>
      exact thickenedCones_connective hQ T N 2 t hp hext hn l
        (WithInitial.of WalkingCospan.right)
  have key : ∀ (G : SeriesLevel J ⥤ ComposableArrows (CommDGAlgCat.{u} k) 1)
      (G' : SeriesLevel J ⥤ ComposableArrows (CommDGAlgCat.{u} k) 1) (η : G ⟶ G'),
      (∀ l j, IsHomologyBijective ((η.app l).app j)) →
      (∀ l j, ∀ q < 0, ((G.obj l).obj j).obj.deg q = ⊥) →
      (∀ l j, ∀ q < 0, ((G'.obj l).obj j).obj.deg q = ⊥) →
      (EdgeInjective W G ↔ EdgeInjective W G') := fun G G' η h h' h'' =>
    injectiveAlong_iff_of_isHomologyBijective hW _ η h' h'' h
  let η₀ : edgeOf C (homOfLE (show (0 : Fin 3) ≤ 1 by decide)) ⟶ edgeOf D
      (WithInitial.starInitial.to (WithInitial.of WalkingCospan.left)) :=
    { app a := ComposableArrows.homMk₁ (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans (Category.id_comp _).symm)
      naturality _ _ _ := ComposableArrows.hom_ext₁
        ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm) }
  let η₁ : edgeOf C (homOfLE (show (1 : Fin 3) ≤ 2 by decide)) ⟶
      edgeOf (thickenedCones hQ T N 2 t hp hext n)
        (WithInitial.starInitial.to (WithInitial.of WalkingCospan.right)) :=
    { app a := ComposableArrows.homMk₁ (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans (Category.id_comp _).symm)
      naturality _ _ _ := ComposableArrows.hom_ext₁
        ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm) }
  let η₂ : edgeOf C (homOfLE (Fin.zero_le (2 : Fin 3))) ⟶ edgeOf D
      (WithInitial.starInitial.to (WithInitial.of WalkingCospan.right)) :=
    { app a := ComposableArrows.homMk₁ (𝟙 _) (𝟙 _)
        (Eq.trans (Category.comp_id _) (Eq.trans (hom_ext_apply fun
            (x : TrivSqZeroExt (sheetTensor T a.point) (SheetModule T N a.point)) => by
          show ((((derivativeCones hQ T N t hp hext n).obj a).map
              (WithInitial.starInitial.to (WithInitial.of WalkingCospan.left)) ≫
            ((thickenedCones hQ T N 2 t hp hext n).obj a).map
              (WithInitial.starInitial.to (WithInitial.of WalkingCospan.right)))).hom.toAlgHom x =
            (((derivativeCones hQ T N t hp hext n).obj a).map
              (WithInitial.starInitial.to (WithInitial.of WalkingCospan.right))).hom.toAlgHom x
          exact fst_extensionMap (AlgHom.id k (sheetTensor T a.point))
            (derivativeSequence hQ T N a).incl (derivativeSequence hQ T N a).incl_smul x)
          (Category.id_comp _).symm))
      naturality _ _ _ := ComposableArrows.hom_ext₁
        ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm) }
  have h₅ := edgeInjective_trans hW C
    ((key _ _ η₀ (fun l j => by fin_cases j <;> exact isHomologyBijective_id _)
      (fun l j => hC l _) (fun l j => hD l _)).2 h₃)
    ((key _ _ η₁ (fun l j => by fin_cases j <;> exact isHomologyBijective_id _)
      (fun l j => hC l _) (fun l j => thickenedCones_connective hQ T N 2 t hp hext hn l _)).2 h₄)
  have h₆ := (key _ _ η₂ (fun l j => by fin_cases j <;> exact isHomologyBijective_id _)
    (fun l j => hC l _) (fun l j => hD l _)).1 h₅
  have h₇ := (key _ _ (pointToApex hQ T N t hp hext n)
    (isHomologyBijective_pointToApex hQ T N t hp hext n)
    (fun l j => extensionEdges_connective J T N hn _ j) (fun l j => hD l _)).2 h₆
  exact (edgeInjective_iff_of_isLocalOver hW (levelPoint J)
    (fun G => isLocalOver_whiskerRight_levelPoint hW G) _).2 h₇

end SatakeTheory.RankOne.LanglandsSpectral

end
