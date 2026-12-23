import Canon.Lemmas.LanglandsSpectral.LS.Chart.DerivativeSquares
import Canon.Lemmas.LanglandsSpectral.LS.Chart.SplitConeFunctoriality
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Chart.EdgeFamilies

/-!
# Comparisons of the edges of the squares on the levels

The squares of the split extensions of `z[m+i]N` over `zT`, with the comparisons on homology
between the edges of these squares, of the thickened squares and of the squares of the derivative
and the split extensions of the points and of their thickenings.

## Main definitions

* `LanglandsSpectral.splitCones`, `LanglandsSpectral.splitChains`: the squares and their chains.
* `LanglandsSpectral.thickeningToLeft`, `LanglandsSpectral.pointToApex`,
  `LanglandsSpectral.splitToDerivative`, `LanglandsSpectral.splitToThickened`: the comparisons,
  each bijective on homology at every level.
-/

universe u

open CategoryTheory Limits TrivSqZeroExt
open DerivedGeometry DerivedGeometry.DeRhamLine LanglandsStatement.FormalLine CommDGAlgCat
open scoped TensorProduct

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

open _root_.LanglandsSpectral

section Split

variable {k : Type u} [CommRing k] {Q : ObjectProperty (LinePoint k)}
  {J : Q.FullSubcategory ⥤ Type u} (hQ : ∀ z, Q z → ∀ m, Q (z.thickening m))
  (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module T N]
  (i : ℕ) (t : SheetsOf J) {p : ∀ (z : SheetsOf J) (m : ℕ), t ⟶ thickPoint hQ z m}
  (hp : ∀ z m, ((sheetsIncl J).map (p z m)).toAlgHom (coord k ((sheetsIncl J).obj t).alg) =
    coord k (((sheetsIncl J).obj z).thickening m).alg)
  (hext : ∀ {w : SheetsOf J} (f g : t ⟶ w),
    ((sheetsIncl J).map f).toAlgHom (coord k ((sheetsIncl J).obj t).alg) =
      ((sheetsIncl J).map g).toAlgHom (coord k ((sheetsIncl J).obj t).alg) → f = g)

/-- **The squares of the split extensions `zT ⊕ z[m+i]N[j]`.** -/
def splitCones (j : ℤ) : SeriesLevel J ⥤ (WithInitial WalkingCospan ⥤ CommDGAlgCat.{u} k) where
  obj a := coneFunctor
    (splitSquareZero k (sheetTensor T a.point) (ThickenedModule hQ T N i a) j).squareCone
  map f := splitConeNat (sheetTensorMap T f.hom) (thickenedModuleMap hQ T N i t hp hext f)
    (thickenedModuleMap_smul hQ T N i t hp hext f) j
  map_id a := splitConeNat_eq_id _ _ _ (sheetTensorMap_id a.point)
    (thickenedModuleMap_id hQ T N i t hp hext a) j
  map_comp f g := splitConeNat_eq_comp (thickenedModuleMap_smul hQ T N i t hp hext f)
    (thickenedModuleMap_smul hQ T N i t hp hext g) _ (sheetTensorMap_comp f.hom g.hom)
    (thickenedModuleMap_comp hQ T N i t hp hext f g) j

/-- **The chains from the discrete corners around the squares to their bases.** -/
def splitChains (j : ℤ) : SeriesLevel J ⥤ ComposableArrows (CommDGAlgCat.{u} k) 2 where
  obj a := splitChain k (sheetTensor T a.point) (ThickenedModule hQ T N i a) j
  map f := splitChainNat (sheetTensorMap T f.hom) (thickenedModuleMap hQ T N i t hp hext f)
    (thickenedModuleMap_smul hQ T N i t hp hext f) j
  map_id a := splitChainNat_eq_id _ _ _ (sheetTensorMap_id a.point)
    (thickenedModuleMap_id hQ T N i t hp hext a) j
  map_comp f g := splitChainNat_eq_comp (thickenedModuleMap_smul hQ T N i t hp hext f)
    (thickenedModuleMap_smul hQ T N i t hp hext g) _ (sheetTensorMap_comp f.hom g.hom)
    (thickenedModuleMap_comp hQ T N i t hp hext f g) j

/-- The squares of the split extensions are connective. -/
theorem splitCones_connective {j : ℤ} (hj : 0 ≤ j) (a : SeriesLevel J)
    (l : WithInitial WalkingCospan) :
    ∀ q < 0, (((splitCones hQ T N i t hp hext j).obj a).obj l).obj.deg q = ⊥ :=
  splitCone_connective (sheetTensor T a.point) (ThickenedModule hQ T N i a) hj l

/-- The chains are connective. -/
theorem splitChains_connective {j : ℤ} (hj : 0 ≤ j) (a : SeriesLevel J) (l : Fin 3) :
    ∀ q < 0, (((splitChains hQ T N i t hp hext j).obj a).obj l).obj.deg q = ⊥ := by
  match l with
  | 0 => exact splitCones_connective hQ T N i t hp hext hj a (WithInitial.of WalkingCospan.right)
  | 1 => exact splitCones_connective hQ T N i t hp hext hj a (WithInitial.of WalkingCospan.left)
  | 2 => exact splitCones_connective hQ T N i t hp hext hj a (WithInitial.of WalkingCospan.one)

/-- **The extensions of the thickenings, to the left edges of the thickened squares.** -/
def thickeningToLeft (n : ℤ) :
    levelThickening t hQ hp hext i ⋙ Under.forget t ⋙ extensionEdges J T N n ⟶
      edgeOf (thickenedCones hQ T N i t hp hext n)
        (WithInitial.incl.map WalkingCospan.Hom.inl) where
  app a := ComposableArrows.homMk₁ (𝟙 _)
    (SplitSemilinearSequence.rightLeg (AlgHom.id k (sheetTensor T (thickened hQ i a)))
      PUnit.{u + 1} n)
    (hom_ext_apply fun (x : TrivSqZeroExt (sheetTensor T (thickened hQ i a))
        (SheetModule T N (thickened hQ i a))) => by
      show (inl x.fst : TrivSqZeroExt (sheetTensor T (thickened hQ i a)) PUnit.{u + 1}) =
        extensionMap (AlgHom.id k _) (thickenedSequence hQ T N i a).proj
          (thickenedSequence hQ T N i a).proj_smul x
      exact TrivSqZeroExt.ext (by simp) (Subsingleton.elim _ _))
  naturality a b f := ComposableArrows.hom_ext₁
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    (hom_ext_apply fun (r : sheetTensor T (thickened hQ i a)) => by
      show (inl (sheetTensorMap T (thickenedMap hQ i t hp hext f) r) :
          TrivSqZeroExt (sheetTensor T (thickened hQ i b)) PUnit.{u + 1}) =
        extensionMap (sheetTensorMap T (thickenedMap hQ i t hp hext f))
          (0 : PUnit.{u + 1} →+ PUnit.{u + 1}) (fun _ _ => rfl)
          (inl r : TrivSqZeroExt (sheetTensor T (thickened hQ i a)) PUnit.{u + 1})
      exact TrivSqZeroExt.ext (by simp) (Subsingleton.elim _ _))

/-- The comparison is bijective on homology at every level. -/
theorem isHomologyBijective_thickeningToLeft (n : ℤ) (a : SeriesLevel J) (l : Fin 2) :
    IsHomologyBijective (((thickeningToLeft hQ T N i t hp hext n).app a).app l) := by
  match l with
  | 0 => exact isHomologyBijective_id _
  | 1 =>
    refine isHomologyBijective_of_surjective _
      (fun (y : TrivSqZeroExt (sheetTensor T (thickened hQ i a)) PUnit.{u + 1}) =>
        ⟨y.fst, TrivSqZeroExt.ext (TrivSqZeroExt.fst_inl _ _) (Subsingleton.elim _ _)⟩)
      fun r hr _ => ⟨0, map_zero _, ?_⟩
    have h : r = 0 := congrArg TrivSqZeroExt.fst hr
    rw [h, map_zero]

end Split

section Derivative

variable {k : Type u} [Field k] [CharZero k] {Q : ObjectProperty (LinePoint k)}
  {J : Q.FullSubcategory ⥤ Type u} (hQ : ∀ z, Q z → ∀ m, Q (z.thickening m))
  (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module T N]
  (t : SheetsOf J) {p : ∀ (z : SheetsOf J) (m : ℕ), t ⟶ thickPoint hQ z m}
  (hp : ∀ z m, ((sheetsIncl J).map (p z m)).toAlgHom (coord k ((sheetsIncl J).obj t).alg) =
    coord k (((sheetsIncl J).obj z).thickening m).alg)
  (hext : ∀ {w : SheetsOf J} (f g : t ⟶ w),
    ((sheetsIncl J).map f).toAlgHom (coord k ((sheetsIncl J).obj t).alg) =
      ((sheetsIncl J).map g).toAlgHom (coord k ((sheetsIncl J).obj t).alg) → f = g)

/-- **The extensions of the points, as the edges from the apexes of the derivative squares.** -/
def pointToApex (n : ℤ) : levelPoint J ⋙ extensionEdges J T N n ⟶
    edgeOf (derivativeCones hQ T N t hp hext n)
      (WithInitial.starInitial.to (WithInitial.of WalkingCospan.right)) where
  app _ := ComposableArrows.homMk₁ (𝟙 _) (𝟙 _) (hom_ext_apply fun _ => rfl)
  naturality _ _ _ := ComposableArrows.hom_ext₁
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The comparison is bijective on homology at every level. -/
theorem isHomologyBijective_pointToApex (n : ℤ) (a : SeriesLevel J) (l : Fin 2) :
    IsHomologyBijective (((pointToApex hQ T N t hp hext n).app a).app l) := by
  match l with
  | 0 => exact isHomologyBijective_id _
  | 1 => exact isHomologyBijective_id _

/-- **The right edges of the split squares, to those of the derivative squares one degree up.** -/
def splitToDerivative (j : ℤ) :
    edgeOf (splitCones hQ T N 1 t hp hext j) (WithInitial.incl.map WalkingCospan.Hom.inr) ⟶
      edgeOf (derivativeCones hQ T N t hp hext (j + 1))
        (WithInitial.incl.map WalkingCospan.Hom.inr) where
  app a := ComposableArrows.homMk₁
    (quotientAugment k (sheetTensor T a.point) (ThickenedModule hQ T N 1 a) j)
    (splitBaseMap k (sheetTensor T a.point) (ThickenedModule hQ T N 1 a) j)
    (DGQuotient.hom_ext (hom_ext_apply fun
        (x : TrivSqZeroExt (sheetTensor T a.point) (ThickenedModule hQ T N 1 a)) => by
      show (inl x.fst + inr (TrivSqZeroExt.snd
          (0 : TrivSqZeroExt (sheetTensor T a.point) (ThickenedModule hQ T N 1 a))) :
            TrivSqZeroExt (sheetTensor T a.point) (ThickenedModule hQ T N 1 a)) = inl x.fst
      rw [TrivSqZeroExt.snd_zero, inr_zero, add_zero]))
  naturality a _ f := ComposableArrows.hom_ext₁
    (splitConeNat_cornerAugment (sheetTensorMap T f.hom) (thickenedModuleMap hQ T N 1 t hp hext f)
      (thickenedModuleMap_smul hQ T N 1 t hp hext f) j (WithInitial.of WalkingCospan.right))
    (splitBaseNat_splitBaseMap (sheetTensorMap T f.hom) (thickenedModuleMap hQ T N 1 t hp hext f)
      (thickenedModuleMap_smul hQ T N 1 t hp hext f) j)

/-- The comparison is bijective on homology at every level. -/
theorem isHomologyBijective_splitToDerivative (j : ℤ) (a : SeriesLevel J) (l : Fin 2) :
    IsHomologyBijective (((splitToDerivative hQ T N t hp hext j).app a).app l) := by
  have hq := quotientAugment_bijective k (sheetTensor T a.point) (ThickenedModule hQ T N 1 a) j
  have hb := splitBaseMap_bijective k (sheetTensor T a.point) (ThickenedModule hQ T N 1 a) j
  match l with
  | 0 =>
    exact isHomologyBijective_of_surjective _ hq.2 fun x hx _ =>
      ⟨0, map_zero _, (map_zero _).trans (hq.1 (hx.trans (map_zero _).symm)).symm⟩
  | 1 =>
    exact isHomologyBijective_of_surjective _ hb.2 fun x hx _ =>
      ⟨0, map_zero _, (map_zero _).trans (hb.1 (hx.trans (map_zero _).symm)).symm⟩

end Derivative

section Thickened

variable {k : Type u} [CommRing k] {Q : ObjectProperty (LinePoint k)}
  {J : Q.FullSubcategory ⥤ Type u} (hQ : ∀ z, Q z → ∀ m, Q (z.thickening m))
  (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module T N]
  (i : ℕ) (t : SheetsOf J) {p : ∀ (z : SheetsOf J) (m : ℕ), t ⟶ thickPoint hQ z m}
  (hp : ∀ z m, ((sheetsIncl J).map (p z m)).toAlgHom (coord k ((sheetsIncl J).obj t).alg) =
    coord k (((sheetsIncl J).obj z).thickening m).alg)
  (hext : ∀ {w : SheetsOf J} (f g : t ⟶ w),
    ((sheetsIncl J).map f).toAlgHom (coord k ((sheetsIncl J).obj t).alg) =
      ((sheetsIncl J).map g).toAlgHom (coord k ((sheetsIncl J).obj t).alg) → f = g)

/-- **The edges from the apexes of the split squares, to those of the thickened squares.** -/
def splitToThickened (n : ℤ) :
    edgeOf (splitCones hQ T N i t hp hext n)
        (WithInitial.starInitial.to (WithInitial.of WalkingCospan.right)) ⟶
      edgeOf (thickenedCones hQ T N i t hp hext n)
        (WithInitial.starInitial.to (WithInitial.of WalkingCospan.right)) where
  app a := ComposableArrows.homMk₁ (𝟙 _)
    (quotientAugment k (sheetTensor T a.point) (ThickenedModule hQ T N i a) n)
    (hom_ext_apply fun _ => rfl)
  naturality _ _ f := ComposableArrows.hom_ext₁
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    (splitConeNat_cornerAugment (sheetTensorMap T f.hom) (thickenedModuleMap hQ T N i t hp hext f)
      (thickenedModuleMap_smul hQ T N i t hp hext f) n (WithInitial.of WalkingCospan.right))

/-- The comparison is bijective on homology at every level. -/
theorem isHomologyBijective_splitToThickened (n : ℤ) (a : SeriesLevel J) (l : Fin 2) :
    IsHomologyBijective (((splitToThickened hQ T N i t hp hext n).app a).app l) := by
  have hq := quotientAugment_bijective k (sheetTensor T a.point) (ThickenedModule hQ T N i a) n
  match l with
  | 0 => exact isHomologyBijective_id _
  | 1 =>
    exact isHomologyBijective_of_surjective _ hq.2 fun x hx _ =>
      ⟨0, map_zero _, (map_zero _).trans (hq.1 (hx.trans (map_zero _).symm)).symm⟩

end Thickened

end SatakeTheory.RankOne.LanglandsSpectral

end
