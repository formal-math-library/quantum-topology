import Canon.Lemmas.InfinityCat.CoproductPairing
import Canon.Lemmas.Supplements.LiftedAlgebras.Proofs.Evaluation
import Canon.Lemmas.Supplements.LiftedAlgebras.Proofs.InertValues
import Canon.Lemmas.Supplements.LiftedAlgebras.Proofs.StarSquares

/-!
# The parts of a lifted algebra

The points of a lifted algebra are the tuples of points of the parts into which its cells are
divided.

## Main results

* `Supplements.isCartesianSquare_pointAt_place`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open HigherCat HigherCat.Bridge InfinityCat

noncomputable section

namespace Supplements

/-- The map of a star to the nerve of a category that belongs to a diagram. -/
def starMap {C : Type u} [Category.{0} C] {r : ℕ} (F : WidePushoutShape (ULift.{u} (Fin r)) ⥤ C) :
    Star.{u} r ⟶ nerve C where
  app _ := ↾fun x => (x : ComposableArrows _ _) ⋙ F

/-- The rays of the star of a diagram are its arrows. -/
theorem starMap_rayEdge {C : Type u} [Category.{0} C] {r : ℕ}
    (F : WidePushoutShape (ULift.{u} (Fin r)) ⥤ C) (i : Fin r) :
    (starMap F).app (op ⦋1⦌) (Star.rayEdge i).edge =
      ComposableArrows.mk₁ (F.map (WidePushoutShape.Hom.init ⟨i⟩)) := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact congrArg F.map (Subsingleton.elim _ _)

variable {n : ℕ} {k : SegalGamma} {I : Fin n → SimplexCategory}

/-- The vertex of the shape of algebras at the identities. -/
def identityPlace (k : SegalGamma) (I : Fin n → SimplexCategory) :
    (gammaUnder.{u}.obj (op k) ⊗ NDelta.over.{u} I) _⦋0⦌ :=
  (nerveEquiv.symm (Under.mk (𝟙 (FinPtd.ofGamma.{u}.obj k))),
    nerveEquiv.symm (op (Over.mk (𝟙 (DeltaN.of.{u} I)))))

/-- The identities are initial. -/
theorem isStronglyInitial_identityPlace (k : SegalGamma) (I : Fin n → SimplexCategory) :
    IsStronglyInitial (identityPlace.{u} k I) := by
  have hU := nerve_boundary_extension_of_isInitial
    (Under.mkIdInitial (X := FinPtd.ofGamma.{u}.obj k))
  have hO := nerve_boundary_extension_of_isInitial
    (initialOpOfTerminal (Over.mkIdTerminal (X := DeltaN.of.{u} I)))
  exact isStronglyInitial_pair hU hO

/-- The vertex of the shape of algebras at a map of `Γ` and a map of shapes. -/
def place {k' : SegalGamma} (f : k ⟶ k') {I' : Fin n → SimplexCategory} (g : I' ⟶ I) :
    (gammaUnder.{u}.obj (op k) ⊗ NDelta.over.{u} I) _⦋0⦌ :=
  (nerveEquiv.symm (Under.mk (FinPtd.ofGamma.{u}.map f)),
    nerveEquiv.symm (op (Over.mk ((DeltaN.lift.{u} n).map g))))

variable {r : ℕ} {k' : Fin r → SegalGamma} (f : ∀ i, k ⟶ k' i)
  {I' : Fin r → Fin n → SimplexCategory} (g : ∀ i, I' i ⟶ I)

/-- The star of maps of `Γ` and maps of shapes in the shape of algebras. -/
def partStar : Star.{u} r ⟶ gammaUnder.{u}.obj (op k) ⊗ NDelta.over.{u} I :=
  lift
    (starMap (WidePushoutShape.wideSpan (Under.mk (𝟙 (FinPtd.ofGamma.{u}.obj k)))
      (fun i => Under.mk (FinPtd.ofGamma.map (f i.down)))
      fun i => Under.homMk (FinPtd.ofGamma.map (f i.down)) (Category.id_comp _)))
    (starMap (WidePushoutShape.wideSpan (op (Over.mk (𝟙 (DeltaN.of.{u} I))))
      (fun i => op (Over.mk ((DeltaN.lift.{u} n).map (g i.down))))
      fun i => (Over.homMk ((DeltaN.lift.{u} n).map (g i.down)) (Category.comp_id _)).op))

/-- The centre of the star is at the identities. -/
theorem partStar_centre : (partStar.{u} f g).app _ (Star.centre r) = identityPlace k I :=
  Prod.ext (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)

/-- The leaves of the star are at the given maps. -/
theorem partStar_leaf (i : Fin r) :
    (partStar.{u} f g).app _ (Star.leaf i) = place (f i) (g i) :=
  Prod.ext (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)

/-- The centre of the star lies over the set of cells. -/
theorem partStar_comp_centre : (partStar.{u} f g ≫ deltaPowerBase k (NDelta.overProj I)).app _
    (Star.centre r) = NFin.pt ((FinPtd.ofGamma.{u}.obj k).card * DeltaN.numCells I) :=
  ComposableArrows.ext₀ rfl

/-- The leaves of the star lie over the sets of cells of the parts. -/
theorem partStar_comp_leaf (i : Fin r) :
    (partStar.{u} f g ≫ deltaPowerBase k (NDelta.overProj I)).app _ (Star.leaf i) =
      NFin.pt ((FinPtd.ofGamma.{u}.obj (k' i)).card * DeltaN.numCells (I' i)) :=
  ComposableArrows.ext₀ rfl

/-- The rays of the star are the given maps. -/
theorem partStar_rayEdge (i : Fin r) :
    (partStar.{u} f g).app (op ⦋1⦌) (Star.rayEdge i).edge = (ComposableArrows.mk₁
      (Under.homMk (FinPtd.ofGamma.map (f i)) (Category.id_comp _) :
        Under.mk (𝟙 _) ⟶ Under.mk (FinPtd.ofGamma.map (f i))), ComposableArrows.mk₁
      (Over.homMk ((DeltaN.lift.{u} n).map (g i)) (Category.comp_id _) :
        Over.mk ((DeltaN.lift.{u} n).map (g i)) ⟶ Over.mk (𝟙 _)).op) :=
  Prod.ext (starMap_rayEdge _ i) (starMap_rayEdge _ i)

/-- The rays of the star lie over the maps of cells. -/
theorem partStar_comp_ray (i : Fin r) : ((Star.rayEdge i).map
    (partStar.{u} f g ≫ deltaPowerBase k (NDelta.overProj I))).edge =
      ComposableArrows.mk₁ (cellsMap.{u} (f i) (g i)) := by
  refine (congrArg ((deltaPowerBase k (NDelta.overProj I)).app (op ⦋1⦌))
    (partStar_rayEdge f g i)).trans ?_
  refine ComposableArrows.ext₁ rfl rfl ?_
  exact Eq.trans rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The value of the universal family of algebras at a vertex of the star. -/
theorem lift_const_comp_whiskerRight_algFamily {X P : SSet.{u}} {p : X ⟶ NFin.{u}}
    {Q : ∀ I : Fin n → SimplexCategory, (NDelta.over.{u} I ⟶ (deltaPower p n k : SSet.{u})) → Prop}
    (σ : P ⟶ gammaUnder.{u}.obj (op k) ⊗ NDelta.over.{u} I) (x : P _⦋0⦌) :
    lift (SSet.const x) (𝟙 _) ≫ σ ▷ _ ≫
        algFamily (𝟙 (predAlg (deltaPower.proj p n k) Q I : SSet.{u})) = pointAt (σ.app _ x) := by
  rw [lift_whiskerRight_assoc, SSet.const_comp, pointAt]

variable {V W : SSet.{u}} {q : V ⟶ NFin.{u}} {w : W ⟶ V} (h : IsMonoidalFibration q w)

variable {f g} in
/-- The values of composite algebras along the star are coCartesian. -/
theorem isCoCartesianEdge_algFamily_partStar (hq : IsCoCartesianFibration q)
    (hg : ∀ i, DeltaN.IsInert ((DeltaN.lift.{u} n).map (g i))) (e : (Star.{u} r) _⦋1⦌)
    (x : (composite q k I) _⦋0⦌) : IsCoCartesianEdge q ((algFamily (𝟙 (composite q k I))).app
      (op ⦋1⦌) ((partStar f g).app _ e, (composite q k I).σ 0 x)) := by
  have hM := (lift_const_comp_uncurry_predAlg (𝟙 (composite q k I)) x).2.2.1
  refine (congrArg (fun z => IsCoCartesianEdge q ((algFamily (𝟙 (composite q k I))).app (op ⦋1⦌) z))
    (lift_id_const_app_one x _)).mp ?_
  have hx := lift_const_comp_algFamily (𝟙 (composite q k I)) x
  refine (congrArg (fun F => IsCoCartesianEdge q (F.app (op ⦋1⦌) ((partStar f g).app _ e)))
    hx).mpr ?_
  have := hq.1
  have : SSet.Quasicategory NFin.{u} := inferInstanceAs (SSet.Quasicategory (nerve FinPtd.{u}))
  rcases Star.edge_cases e with ⟨y, rfl⟩ | ⟨i, rfl⟩
  · rw [SSet.σ_naturality_apply, SSet.σ_naturality_apply]
    exact isCoCartesianEdge_σ hq.1 _
  · refine (congrArg (fun z => IsCoCartesianEdge q ((powerValues q k _).app (op ⦋1⦌) z))
      (partStar_rayEdge f g i)).mpr ?_
    exact isCoCartesianEdge_powerValues_of_isInert hq hM _ _ (hg i)

/-- **The points of a lifted algebra are the tuples of points of its parts.** -/
theorem isCartesianSquare_pointAt_place
    (hg : ∀ i, DeltaN.IsInert ((DeltaN.lift.{u} n).map (g i)))
    (hfg : IsInertPartition fun i => cellsMap.{u} (f i) (g i)) :
    IsCartesianSquare (Pi.lift fun i => (pointAt (place (f i) (g i)) : h.lifted k I ⟶ W))
      (h.forgetAlg k I) (Limits.Pi.map fun _ => w)
      (Pi.lift fun i => (pointAt (place (f i) (g i)) : composite q k I ⟶ V)) := by
  have hw : algFamily (𝟙 (h.lifted k I)) ≫ w =
      _ ◁ h.forgetAlg k I ≫ algFamily (𝟙 (composite q k I)) := by
    rw [← algFamily_comp, ← h.algFamily_comp_forgetAlg, Category.id_comp, Category.comp_id]
  have := isCartesianSquare_leaves h (u := partStar f g ≫ deltaPowerBase k (NDelta.overProj I))
    (φ := partStar f g ▷ _ ≫ algFamily (𝟙 (h.lifted k I)))
    (φ' := partStar f g ▷ _ ≫ algFamily (𝟙 (composite q k I))) (b := h.forgetAlg k I) hfg
    (partStar_comp_centre f g) (partStar_comp_leaf f g) (partStar_comp_ray f g) ?_ ?_ ?_ ?_ ?_
  · simp only [lift_const_comp_whiskerRight_algFamily, partStar_leaf] at this
    exact this
  · rw [Category.assoc, hw, whisker_exchange_assoc]
  · rw [Category.assoc, algFamily_comp_base, whiskerRight_fst_assoc]
  · intro e x
    refine (h.isCoCartesianEdge_algFamily k I (𝟙 _) _ x).comp_of_app ?_
    have hx := isCoCartesianEdge_algFamily_partStar (f := f) h.base.isCoCartesianFibration hg e
      ((h.forgetAlg k I).app _ x)
    rw [← SSet.σ_naturality_apply] at hx
    let z : ((gammaUnder.{u}.obj (op k) ⊗ NDelta.over.{u} I) ⊗ h.lifted k I : SSet.{u}) _⦋1⦌ :=
      ((partStar f g).app _ e, (h.lifted k I).σ 0 x)
    exact (congrArg (fun F => IsCoCartesianEdge q (F.app (op ⦋1⦌) z)) hw).mpr hx
  · exact isCoCartesianEdge_algFamily_partStar h.base.isCoCartesianFibration hg
  · rw [lift_const_comp_whiskerRight_algFamily, lift_const_comp_whiskerRight_algFamily,
      partStar_centre]
    exact h.isCartesianSquare_pointAt k I (isStronglyInitial_identityPlace k I)

end Supplements

end
