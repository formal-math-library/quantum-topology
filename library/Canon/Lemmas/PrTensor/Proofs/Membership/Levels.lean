import Canon.Lemmas.PrTensor.Proofs.LineReadings.LevelReading
import Canon.Lemmas.PrTensor.Proofs.Membership.Values
import Canon.PrTensor.Presentation.Proofs.LevelPoints.StringPoints

/-!
# Strings of level diagrams of the Morita 3-category are points of the space of composite algebras

The algebras of a level diagram of the Morita 3-category at the points of a pointed finite set are
written by its collages, so they are composite.  Hence the point of a vertex of the space of normal
strings of such level diagrams is a point of the `Γ`-object of composite algebras.

## Main results

* `BraidedDualizability.TensModel.isUniversalHom_placeArrows`: universal restrictions.
* `BraidedDualizability.TensModel.exists_eq_stringPoint`: the points of normal strings.
* `BraidedDualizability.TensModel.vertexPoint_mem_range`: the points of vertices.
-/

universe u

open CategoryTheory Bicategory Simplicial MonoidalCategory Opposite
open SSet hiding spine
open CartesianMonoidalCategory (fst snd lift)
open InfinityCat HigherCat Published2.DuskinNerve PrTensor
open ComparisonTheorems.TCPresentation
open ComparisonTheorems.TCPresentation.Points (Place pointedColour singleColour)

noncomputable section

namespace BraidedDualizability.TensModel

/-- A property of the morphism of an edge of a nerve. -/
private theorem homEquiv_iff {T : Type u} [Category.{0} T] (Q : ∀ ⦃p q : T⦄, (p ⟶ q) → Prop)
    {x y : (nerve T) _⦋0⦌} (e : Edge x y) :
    Q (nerve.homEquiv e) ↔ Q (ComposableArrows.hom e.edge) := by
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
  rw [nerve.homEquiv_edgeMk]
  rfl

variable {k : Type u} [Field k]

section

variable {m a : ℕ} {L M : LevelData k m (Fin (a + 1))} {p q : Place.{u + 2} m a}

/-- **The restrictions of a level diagram of the Morita 3-category that keep steps are
universal.** -/
theorem isUniversalHom_placeArrows (hL : L.IsMoritaLevel) (u : p ⟶ q)
    (h : ∀ s : Fin q.steps, Fin.val (u.index s.succ) = u.index s.castSucc + 1) :
    PrOp2.IsUniversalHom (PrOp2.Chart.realization ((placeArrows L L u).obj (𝟙 L))).hom := by
  induction u using Place.Hom.ind with
  | _ φ f e α hα =>
  exact (PrOp2.Chart.realization _).reading.isUniversalHom (PrOp2.Chart.realization _).index_eq
    fun c' => (isUniversalWord_cell (hL.pullback (levelColour p.colourMap) p.index)
      (φ.toFun (singleColour (e c').1)) (f.monotone (Fin.castSucc_lt_succ (i := (e c').2)).le)
        (h _)).congr fun c => (hα c c').symm

/-- The 1-cells of the families of categories of level diagrams lie over the maps between the
cells. -/
theorem mk₁_baseMap_levelFamilies (F : L ⟶ M) (u : p ⟶ q) :
    ComposableArrows.mk₁ (baseMap (PrOp2.proj k)
      ((valueMap (levelFamilies k m a) L M u).obj F)) =
        .mk₁ ((Points.Place.cellsFunctor m a).map u) :=
  congrArg ComposableArrows.mk₁ (PrOp2.Chart.realization ((placeArrows L M u).obj F)).index_eq

end

section

variable {m : SegalGamma} {I : Fin 1 → SimplexCategory}
  {L : LevelData k (FinPtd.ofGamma.{u + 2}.obj m).card (Fin ((I 0).len + 1))} (hL : L.IsMoritaLevel)
include hL

/-- The 1-cells of the families of categories of a level diagram of the Morita 3-category are
universal over inert restrictions. -/
theorem isUniversalHom_levelFamilies {x y} (e : Edge x y)
    (he : NDelta.IsInertEdge ((snd (gammaUnder.{u + 2}.obj (op m)) _ ≫
      NDelta.overProj.{u + 2} I).app _ e.edge)) :
    PrOp2.IsUniversalHom ((valuesAt (levelFamilies k _ (I 0).len)
      (allPlaces (FinPtd.ofGamma.obj m) I) L).as.map e) :=
  isUniversalHom_placeArrows hL _
    ((homEquiv_iff (fun _ q (u : Place.Hom _ q) => ∀ s : Fin q.steps,
      Fin.val (u.index s.succ) = u.index s.castSucc + 1) (e.map (allPlaces _ I))).2 fun s =>
        (he 0 s.succ).trans (congrArg (· + 1) (he 0 s.castSucc)).symm)

variable {C : SSet.{u + 2}} {t : C ⟶ (rows (PrOp2.{u} k)).obj (op (zeroIndex 1))}
  {p : C ⟶ NDelta.{u + 2} 1}

/-- The algebras of the families of categories of a level diagram of the Morita 3-category are
composite. -/
theorem isComposite_levelFamilies
    (sq : IsPullback t p ((rowsProj (PrOp2.proj k)).app (op (zeroIndex 1))) (NDelta.cut 1))
    (f : FinPtd.ofGamma.{u + 2}.obj m ⟶ FinPtd.ofGamma.obj (1 : ℕ)) {M : NDelta.over.{u + 2} I ⟶ C}
    (hM : IsDeltaAlg (NDelta.overProj I) p M)
    (ht : M ≫ t = (valuesAt (levelFamilies k _ (I 0).len)
      (lift (SSet.const (gammaVertex f)) (𝟙 _) ≫ allPlaces _ I) L).as.toHom ≫ firstRow _) :
    DeltaAlg.IsComposite p I M := by
  obtain ⟨a, rfl⟩ : ∃ a, I = fun _ => ⦋a⦌ :=
    ⟨(I 0).len, funext fun i => by rw [Subsingleton.elim i 0]⟩
  exact PointReading.isComposite sq (hL.isMoritaDiagram _) (levelReading f L) hM ht

end

variable {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u + 2} (1 + 1 + 1)}
  {ι : Y ⟶ rowsAmbient (rows (PrOp2.{u} k)) 1} (hι : IsAlgRowsEmbedding (rowsProj (PrOp2.proj k)) ι)
  {K : Fin (1 + 1 + 1) → SimplexCategory}
include hι

/-- The point of a normal string of level diagrams of the Morita 3-category is a point of the
`Γ`-object of composite algebras. -/
theorem exists_eq_stringPoint {m : ℕ}
    {V : Fin ((K 1).len + 1) → LevelData k m (Fin ((K 0).len + 1))}
    (X : Fin ((K 2).len + 1) ⥤ LevelString V) (hX : ∀ q, (LevelString.core V).IsNormal (X.obj q))
    (hV : ∀ v, (V v).IsMoritaLevel) :
    ∃ y, ((ι.app (m : ℕ)).app (op K)).app _ y = stringPoint X hX :=
  exists_eq_valuePoint hι le_rfl (IsPullback.of_hasPullback _ _)
    (G := Points.Place.cellsFunctor m _) (fun F _ _ => mk₁_baseMap_levelFamilies F) rfl
    (fun _ => isUniversalHom_levelFamilies (hV _))
    fun _ _ _ => isComposite_levelFamilies (hV _) (IsPullback.of_hasPullback _ _) _

/-- **The point of a vertex of the space of normal strings is a point of the `Γ`-object of composite
algebras.** -/
theorem vertexPoint_mem_range {γ : Canon.SegalGamma}
    (z : ((normalStrings k).stringSpace.obj (γ, op K)) _⦋0⦌) :
    vertexPoint z ∈ Set.range (((ι.app γ.card).app (op K)).app (op ⦋0⦌)) := by
  obtain ⟨V, X, h⟩ := exists_comp_stringIncl_eq (stringChain z)
  obtain ⟨y, hy⟩ := exists_eq_stringPoint hι X (isNormal_of_comp_eq h) fun v => (V v).2.1
  exact ⟨y, hy.trans (vertexPoint_eq h (isNormal_of_comp_eq h)).symm⟩

end BraidedDualizability.TensModel
