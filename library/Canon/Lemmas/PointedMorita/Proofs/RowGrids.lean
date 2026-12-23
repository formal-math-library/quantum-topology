import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Segal
import Canon.Lemmas.Checks.Proofs.PointedMorita.GridAlgebras
import Canon.Lemmas.InfinityCat.Proofs.MapsToPowers
import Canon.Lemmas.PointedMorita.Proofs.GridDiagrams

/-!
# Composite algebras are maps from grids

The algebras of a row of the pointed Morita category over the shape of a stratification restrict to
the grids of boxes over the stratification.  As the objects over the shape are a localization of the
grids, this restriction is an equivalence from the infinity-category of algebras of the row to the
infinity-category of the maps from copies of grids that come from such algebras, up to equivalence.

## Main results

* `FactorizationHomology.Stratification.isEquivalence_of_rowAlg_grids`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite HigherCat
  HigherCat.Bridge InfinityCat

noncomputable section

namespace FactorizationHomology.Stratification

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} {k : SegalGamma} {X : Stratification n m}
  {l : Fin m → SimplexCategory}

/-- Copies of grids lie over pointed finite sets in two equal ways. -/
theorem toOver_comp_deltaPowerBase (k : SegalGamma) (X : Stratification n m) :
    gammaUnder.{u}.obj (op k) ◁ nerveMap Grid.toOver ≫
      deltaPowerBase k (NDelta.overProj.{u} X.shape) =
        (gridsToOpens n m).app (op (k, X)) ≫ OpenFam.proj _ :=
  rfl

/-- The restriction of maps to a power to grids is the restriction of maps of two variables. -/
theorem rowHom_ι_comp_grids : (rowHom π n k X.shape l).ι ≫ rowIncl π n k X.shape l ≫
    ihomMap (nerveMap (Grid.toOver (a := X.leftEnd) (b := X.rightEnd))) (𝟙 _) ≫
      (ihom _).map (fst _ _) ≫ (ihomTensorIso _ _).hom.app _ =
    deltaPowerHom (π.app (op l)) k (NDelta.overProj.{u} X.shape) ≫ Subcomplex.ι _ ≫
      ihomMap (gammaUnder.{u}.obj (op k) ◁ nerveMap Grid.toOver) (𝟙 (𝒱.obj (op l))) := by
  rw [← Category.assoc (deltaPowerHom _ _ _), deltaPowerHom_ι, deltaPowerValues, ihomMap, ihomMap,
    CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id,
    Category.comp_id, Category.assoc, Category.assoc, ihomTensorIso_comp_pre,
    ← NatTrans.naturality_assoc, Functor.map_comp, Category.assoc]

/-- **The composite algebras over the shape of a stratification are the maps from grids**: let `A`
be a set of maps from copies of grids to a row such that every map of `A` over pointed finite sets
is equivalent to the restriction of an algebra of the row.  If the restriction gives a map from the
infinity-category of algebras of the row to that of the maps in `A`, then this is an equivalence. -/
theorem isEquivalence_of_rowAlg_grids (hq : IsSymmetricMonoidal (π.app (op l)))
    {A : Set (gammaUnder.{u}.obj (op k) ⊗ nerve (Grids.{u} X) ⟶ 𝒱.obj (op l))}
    {κ : (rowAlg π n k X.shape l : SSet.{u}) ⟶ (mapsOver
      ((gridsToOpens n m).app (op (k, X)) ≫ OpenFam.proj _) (π.app (op l)) A : SSet.{u})}
    (hκ : κ ≫ Subcomplex.ι _ = (rowAlg π n k X.shape l).ι ≫ rowIncl π n k X.shape l ≫
      ihomMap (nerveMap Grid.toOver) (𝟙 _) ≫ (ihom _).map (fst _ _) ≫
        (ihomTensorIso _ _).hom.app _)
    (hA : ∀ a ∈ A, a ≫ π.app (op l) = (gridsToOpens n m).app (op (k, X)) ≫ OpenFam.proj _ →
      ∃ x, AreNaturallyEquivalentOver (π.app (op l)) ((homVertexEquiv _ _).symm (κ.app _ x).1) a) :
    InfinityCat.IsEquivalence κ := by
  let t := NDelta.overProj.{u} X.shape
  let q : 𝒱.obj (op l) ⟶ NFin.{u} := π.app (op l)
  let L := gammaUnder.{u}.obj (op k) ◁ nerveMap (Grid.toOver (a := X.leftEnd) (b := X.rightEnd))
  let A₁ : Set (gammaUnder.{u}.obj (op k) ⊗ nerve (Grids.{u} X) ⟶ 𝒱.obj (op l)) :=
    {a' | ∃ a ∈ deltaPowerMaps q k t, AreNaturallyEquivalentOver q (L ≫ a) a'}
  have hqc := hq.isCoCartesianFibration
  have := hqc.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (𝒱.obj (op l)) := quasicategory_of_innerFibration q
  have : Quasicategory (gammaUnder.{u}.obj (op k)) := inferInstanceAs (Quasicategory (nerve _))
  have := quasicategory_tensorObj (gammaUnder.{u}.obj (op k)) (nerve (Grids.{u} X))
  have := quasicategory_tensorObj (gammaUnder.{u}.obj (op k)) (NDelta.over.{u} X.shape)
  have := innerFibration_deltaPower_proj hq (n := n) k
  have hA₁ : ∀ a ∈ deltaPowerMaps q k t, L ≫ a ≫ 𝟙 _ ∈ A₁ := fun a ha =>
    ⟨a, ha, (Category.comp_id a).symm ▸ AreNaturallyEquivalentOver.refl_of_quasicategory q _⟩
  have := isIso_deltaPowerHom q k t
  have hE := (isEquivalence_of_isIso (deltaPowerHom q k t)).comp
    (isEquivalence_mapsOverMap_of_isLocalizationAt (h := hA₁) (isLocalizationAt_whiskerLeft
      (Grid.isLocalizationAt_toOver X.leftEnd_lt_rightEnd X.monotone_leftEnd X.monotone_rightEnd))
        hqc (toOver_comp_deltaPowerBase k X) fun a' ⟨a, ha, h⟩ _ => ⟨a, ha, ha.1, h⟩)
  have hκ' := hκ.trans (congrArg (Subcomplex.homOfLE (rowAlg_le_rowHom π k X.shape l) ≫ ·)
    rowHom_ι_comp_grids)
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app hκ' (op ⦋0⦌))
  refine isEquivalence_of_inf_fullSubcomplex hE (rowAlg_eq_inf_fullSubcomplex k X.shape l).symm
    (mapsOver_inf_fullSubcomplex fun a ha hap => ?_) hκ' fun b hb => ?_
  · obtain ⟨x, hx⟩ := hA a ha hap
    let y := (deltaPowerHom q k t).app _ ⟨x.1, rowAlg_le_rowHom π k X.shape l _ x.2⟩
    refine ⟨(homVertexEquiv _ _).symm y.1, (vertex_mem_fullSubcomplex_iff _).1 y.2.2, ?_⟩
    exact cast (congrArg (fun b => AreNaturallyEquivalentOver q ((homVertexEquiv _ _).symm b) a)
      (h x)) hx
  · obtain ⟨x, hx⟩ := hA _ hb (comp_eq_of_mem_mapsOver b)
    obtain ⟨e, he⟩ := exists_edge_mapsOver (x := (deltaPowerHom q k t ≫ mapsOverMap L (𝟙 _)
      (toOver_comp_deltaPowerBase k X) (Category.id_comp q) hA₁).app _
        ⟨x.1, rowAlg_le_rowHom π k X.shape l _ x.2⟩) (y := b)
          (cast (congrArg (fun a => AreNaturallyEquivalentOver q ((homVertexEquiv _ _).symm a) _)
            (h x)) hx)
    exact ⟨_, e, x.2, he⟩

end FactorizationHomology.Stratification
