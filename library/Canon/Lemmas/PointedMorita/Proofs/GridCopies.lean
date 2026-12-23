import Canon.Lemmas.InfinityCat.Proofs.PowerComponents
import Canon.Lemmas.PointedMorita.Proofs.ChainSpaces
import Canon.Lemmas.PointedMorita.Proofs.RowGrids

/-!
# Maps out of several copies of grids

Restriction of composite algebras to grids is compatible with the maps between sets of copies.  A
map out of `r` copies of grids that belongs to a map to the `r`-th power is determined, up to
equivalence, by its restrictions to single copies.

## Main definitions

* `FactorizationHomology.Stratification.rowAlgToMaps`: restriction of the composite algebras in the
  rows to grids, as maps that belong to maps to a power.
* `FactorizationHomology.Stratification.onGrids`: the map out of grids of a composite algebra.

## Main results

* `FactorizationHomology.Stratification.rowAlgMap_comp_rowAlgToGrids`: restriction to grids is
  natural for maps between sets of copies.
* `FactorizationHomology.Stratification.areNaturallyEquivalentOver_of_copies`: maps out of copies of
  grids are determined by their restrictions to single copies.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat MonoidalCategory HigherCat
open HigherCat.SegalGamma (segalMorphism)

noncomputable section

namespace InfinityCat

variable {O O' V V' : SSet.{u}}

theorem ihomMap_id_left (g : V ⟶ V') : ihomMap (𝟙 O) g = (ihom O).map g := by
  rw [ihomMap, MonoidalClosed.pre_id, NatTrans.id_app, Category.id_comp]

theorem ihomMap_id_right (f : O' ⟶ O) : ihomMap f (𝟙 V) = (MonoidalClosed.pre f).app V := by
  rw [ihomMap, CategoryTheory.Functor.map_id, Category.comp_id]

theorem homVertexEquiv_symm_ihomMap (f : O' ⟶ O) (g : V ⟶ V') (v : ((ihom O).obj V) _⦋0⦌) :
    (homVertexEquiv O' V').symm ((ihomMap f g).app _ v) = f ≫ (homVertexEquiv O V).symm v ≫ g :=
  rfl

/-- Maps of two variables that give maps to a power are preserved by restriction in the second
variable. -/
theorem whiskerLeft_comp_mem_deltaPowerMaps {n : ℕ} {q : V ⟶ NFin.{u}} {k : SegalGamma}
    {t : O ⟶ NDelta.{u} n} (G : O' ⟶ O) {a : gammaUnder.{u}.obj (op k) ⊗ O ⟶ V}
    (ha : a ∈ deltaPowerMaps q k t) :
    gammaUnder.{u}.obj (op k) ◁ G ≫ a ≫ 𝟙 V ∈ deltaPowerMaps q k (G ≫ t) := by
  refine ⟨?_, fun e o => ?_⟩
  · rw [Category.comp_id, Category.assoc, ha.1]
    rfl
  · have h := ha.2 e (G.app _ o)
    rw [← σ_naturality_apply] at h
    exact h

end InfinityCat

namespace FactorizationHomology.Stratification

variable {m n : ℕ} (X : Stratification n m) {k k' : SegalGamma} (f : k ⟶ k')

/-- The map from the nerve of the category of grids over a stratification to that of the opposite of
`Δⁿ`. -/
abbrev gridsBase : nerve (Grids.{u} X) ⟶ NDelta.{u} n :=
  nerveMap Grid.toOver ≫ NDelta.overProj.{u} X.shape

/-- A map between sets of copies acts on copies of grids in the first variable. -/
theorem grids_map_mkHom : (grids.{u} n m).map (Prod.mkHom f (𝟙 X)).op =
    (gammaUnder.{u}.map f.op ▷ nerve (Grids.{u} X) : _ ⟶ _) :=
  (congrArg (gammaUnder.{u}.map f.op ⊗ₘ ·) ((gridNerve.{u} n m).map_id (op X))).trans
    (tensorHom_id _ _)

theorem overShapeMap_id : overShapeMap.{u} (𝟙 X) = 𝟙 _ := by
  have e : shapeMap.{u} (𝟙 X) = 𝟙 _ := CategoryTheory.Functor.map_id _ _
  have e' : Over.map (shapeMap.{u} (𝟙 X)) = 𝟭 _ := e ▸ Over.mapId_eq _
  exact (congrArg (fun F => nerveMap (Functor.op F)) e').trans rfl

variable {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}} {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}}
  {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)}

/-- A map between sets of copies does not change the rows. -/
theorem rowIndex_comp_map_mkHom : (rowIndex n m ⋙ 𝒱).map (Prod.mkHom f (𝟙 X)) = 𝟙 _ :=
  (congrArg 𝒱.map ((toIndex n m ⋙ (dropFunctor (n + 1) m).op).map_id X)).trans (𝒱.map_id _)

/-- **Restriction of composite algebras to grids is natural** for maps between sets of copies. -/
theorem rowAlgMap_comp_rowAlgToGrids (hY : IsAlgRows π n Y) :
    Bridge.rowAlgMap hY ((rowIndex n m).obj (k, X)).unop X.shape f ≫ rowAlgToGrids π (k', X) =
      rowAlgToGrids π (k, X) ≫ ihomMap ((grids n m).map (Prod.mkHom f (𝟙 X)).op)
        ((rowIndex n m ⋙ 𝒱).map (Prod.mkHom f (𝟙 X))) := by
  let j := (rowAlg π n k X.shape ((rowIndex n m).obj (k, X)).unop).ι ≫
    Bridge.rowIncl π n k X.shape ((rowIndex n m).obj (k, X)).unop
  have e : ihomMap (overShapeMap.{u} (𝟙 X)) (ihomMap (gammaUnder.{u}.map f.op)
      ((rowIndex n m ⋙ 𝒱).map (Prod.mkHom f (𝟙 X))) ▷ NDelta.{u} n) =
        (ihom (NDelta.over.{u} X.shape)).map
          ((MonoidalClosed.pre (gammaUnder.{u}.map f.op)).app _ ▷ NDelta.{u} n) := by
    rw [rowIndex_comp_map_mkHom, overShapeMap_id, ihomMap_id_left]
    exact congrArg (fun g => (ihom (NDelta.over.{u} X.shape)).map (g ▷ NDelta.{u} n))
      (ihomMap_id_right _)
  exact (congrArg (fun g => j ≫ g ≫ toGrids (k', X) _) e.symm).trans
    (congrArg (j ≫ ·) (toGrids_naturality (Prod.mkHom f (𝟙 X)) _))

variable (π) in
/-- Restriction of the composite algebras in the rows to grids gives maps of two variables that
belong to maps to a power. -/
def rowAlgToMaps (x : SegalGamma × Stratification n m) :
    (rowAlg π n x.1 x.2.shape ((rowIndex n m).obj x).unop : SSet.{u}) ⟶
      (mapsOver (deltaPowerBase x.1 (gridsBase x.2)) (π.app ((rowIndex n m).obj x))
        (deltaPowerMaps (π.app ((rowIndex n m).obj x)) x.1 (gridsBase x.2)) : SSet.{u}) :=
  Subcomplex.homOfLE (Bridge.rowAlg_le_rowHom π x.1 x.2.shape _) ≫
    deltaPowerHom _ _ _ ≫ mapsOverMap (gammaUnder.{u}.obj (op x.1) ◁ nerveMap Grid.toOver) (𝟙 _)
      rfl (Category.id_comp _) fun _ => whiskerLeft_comp_mem_deltaPowerMaps _

theorem rowAlgToMaps_ι (x : SegalGamma × Stratification n m) :
    rowAlgToMaps π x ≫ Subcomplex.ι _ = rowAlgToGrids π x :=
  (congrArg (Subcomplex.homOfLE (Bridge.rowAlg_le_rowHom π x.1 x.2.shape _) ≫ ·)
    rowHom_ι_comp_grids).symm

variable {x : SegalGamma × Stratification n m}
  {M M' : (rowAlg π n x.1 x.2.shape ((rowIndex n m).obj x).unop : SSet.{u}) _⦋0⦌}

theorem rowAlgToMaps_app
    (M : (rowAlg π n x.1 x.2.shape ((rowIndex n m).obj x).unop : SSet.{u}) _⦋0⦌) :
    ((rowAlgToMaps π x).app (op ⦋0⦌) M).1 = (rowAlgToGrids π x).app (op ⦋0⦌) M :=
  congrArg (fun φ => φ.app (op ⦋0⦌) M) (rowAlgToMaps_ι x)

/-- The map out of copies of grids that a composite algebra of a row gives. -/
def onGrids (M : (rowAlg π n x.1 x.2.shape ((rowIndex n m).obj x).unop : SSet.{u}) _⦋0⦌) :
    (grids n m).obj (op x) ⟶ (rowIndex n m ⋙ 𝒱).obj x :=
  (homVertexEquiv _ _).symm ((rowAlgToGrids π x).app _ M)

/-- The maps out of grids that composite algebras give are natural for maps between sets of
copies. -/
theorem onGrids_rowAlgMap (hY : IsAlgRows π n Y)
    (M : (rowAlg π n k X.shape ((rowIndex n m).obj (k, X)).unop : SSet.{u}) _⦋0⦌) :
    onGrids (x := (k', X))
        ((Bridge.rowAlgMap hY ((rowIndex n m).obj (k, X)).unop X.shape f).app _ M) =
      (grids n m).map (Prod.mkHom f (𝟙 X)).op ≫ onGrids (x := (k, X)) M ≫
        (rowIndex n m ⋙ 𝒱).map (Prod.mkHom f (𝟙 X)) := by
  have h := rowAlgMap_comp_rowAlgToGrids X f hY
  have h' {A A' B' C : SSet.{u}} {a : A ⟶ A'} {b : A' ⟶ C} {a' : A ⟶ B'} {b' : B' ⟶ C}
      (h : a ≫ b = a' ≫ b') (x : A _⦋0⦌) : b.app _ (a.app _ x) = b'.app _ (a'.app _ x) :=
    congrArg (fun φ => φ.app (op ⦋0⦌) x) h
  exact (congrArg (homVertexEquiv ((grids n m).obj (op (k', X)))
    ((rowIndex n m ⋙ 𝒱).obj (k', X))).symm (h' h M)).trans (homVertexEquiv_symm_ihomMap _ _ _)

theorem onGrids_mem_deltaPowerMaps :
    onGrids M ∈ deltaPowerMaps (π.app ((rowIndex n m).obj x)) x.1 (gridsBase x.2) := by
  have h := (vertex_mem_fullSubcomplex_iff _).1 ((rowAlgToMaps π x).app _ M).2.2
  rw [rowAlgToMaps_app] at h
  exact h

/-- Equivalent composite algebras give equivalent maps out of grids. -/
theorem areNaturallyEquivalentOver_onGrids
    (hπ : InfinityCat.IsSymmetricMonoidal (π.app ((rowIndex n m).obj x))) {e : Edge M M'}
    (he : InfinityCat.IsInvertibleEdge e) :
    AreNaturallyEquivalentOver (π.app ((rowIndex n m).obj x)) (onGrids M) (onGrids M') := by
  have := hπ.isCoCartesianFibration.1
  have h := areNaturallyEquivalentOver_of_edge (he.map (rowAlgToMaps π x))
  rw [rowAlgToMaps_app, rowAlgToMaps_app] at h
  exact h

variable {X} in
/-- **Maps out of `r` copies of grids are determined by their restrictions to single copies**, up to
equivalence, if they belong to maps to the `r`-th power. -/
theorem areNaturallyEquivalentOver_of_copies {r : ℕ}
    (hπ : InfinityCat.IsSymmetricMonoidal (π.app ((rowIndex n m).obj ((r : SegalGamma), X))))
    {a a' : (grids n m).obj (op ((r : SegalGamma), X)) ⟶
      (rowIndex n m ⋙ 𝒱).obj ((r : SegalGamma), X)}
    (ha : a ∈ deltaPowerMaps (π.app ((rowIndex n m).obj ((r : SegalGamma), X))) (r : SegalGamma)
      (gridsBase X))
    (ha' : a' ∈ deltaPowerMaps (π.app ((rowIndex n m).obj ((r : SegalGamma), X))) (r : SegalGamma)
      (gridsBase X))
    (h : ∀ β : Fin r, AreNaturallyEquivalentOver
      (π.app ((rowIndex n m).obj (((1 : ℕ) : SegalGamma), X)))
      ((grids n m).map (Prod.mkHom (segalMorphism r β) (𝟙 X)).op ≫ a ≫
        (rowIndex n m ⋙ 𝒱).map (Prod.mkHom (segalMorphism r β) (𝟙 X)))
      ((grids n m).map (Prod.mkHom (segalMorphism r β) (𝟙 X)).op ≫ a' ≫
        (rowIndex n m ⋙ 𝒱).map (Prod.mkHom (segalMorphism r β) (𝟙 X)))) :
    AreNaturallyEquivalentOver (π.app ((rowIndex n m).obj ((r : SegalGamma), X))) a a' := by
  refine areNaturallyEquivalentOver_of_components hπ ha ha' fun β => ?_
  have key (b : (grids n m).obj (op ((r : SegalGamma), X)) ⟶
      (rowIndex n m ⋙ 𝒱).obj ((r : SegalGamma), X)) :
      (grids n m).map (Prod.mkHom (segalMorphism r β) (𝟙 X)).op ≫ b ≫
          (rowIndex n m ⋙ 𝒱).map (Prod.mkHom (segalMorphism r β) (𝟙 X)) =
        (gammaUnder.{u}.map (segalMorphism r β).op ▷ nerve (Grids.{u} X) : _ ⟶ _) ≫ b := by
    rw [grids_map_mkHom, rowIndex_comp_map_mkHom]
    exact congrArg (_ ≫ ·) (Category.comp_id b)
  have h' := h β
  rw [key, key] at h'
  exact h'

end FactorizationHomology.Stratification
