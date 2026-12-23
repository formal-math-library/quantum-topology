import Canon.Lemmas.PrTensor.Proofs.GridReadings.Lines
import Canon.Lemmas.PrTensor.Proofs.GridReadings.OneColour
import Canon.Lemmas.PrTensor.Proofs.Membership.Values
import Canon.Lemmas.PrTensor.Proofs.NormalGrids.GridChains
import Canon.PrTensor.Presentation.Proofs.GridPoints.GridUniversal

/-!
# Strings of grids of the Morita 4-category are points of the space of composite algebras

The algebras of a grid of the Morita 4-category at the points of a pointed finite set are read by
its planes, so they are composite.  Hence the point of a vertex of the space of normal strings of
such grids is a point of the `Γ`-object of composite algebras.

## Main results

* `BraidedDualizability.BrTensModel.GridPlace.isUniversalHom_arrow`: universal restrictions.
* `BraidedDualizability.BrTensModel.exists_eq_stringPoint`: the points of normal strings.
* `BraidedDualizability.BrTensModel.vertexPoint_mem_range`: the points of vertices.
-/

universe u

open CategoryTheory Bicategory Simplicial MonoidalCategory Opposite
open SSet hiding spine
open CartesianMonoidalCategory (fst snd lift)
open InfinityCat HigherCat Published2.DuskinNerve
open ComparisonTheorems.TCPresentation
open ComparisonTheorems.TCPresentation.Points (singleColour)
open BraidedDualizability.BrTensModel
open BraidedDualizability.TensModel (ColourMap)

noncomputable section

namespace BraidedDualizability.BrTensModel.GridPlace

open PrTensor

variable {k : Type u} [Field k] {m a b : ℕ} {L : GridData k m (Fin (a + 1)) (Fin (b + 1))}
  {p q : GridPlace.{u + 2} m a b}

/-- **The restrictions of a grid of the Morita 4-category that send unit boxes to unit boxes are
universal.** -/
theorem isUniversalHom_arrow (hL : L.IsMorita) (u : p ⟶ q)
    (hf : ∀ s : Fin q.rows, Fin.val (u.row s.succ) = u.row s.castSucc + 1)
    (hg : ∀ s : Fin q.cols, Fin.val (u.col s.succ) = u.col s.castSucc + 1) :
    PrOp2.IsUniversalHom (PrOp2.Chart.realization (arrow (GridHom.id L) u)).hom := by
  induction u using Hom.ind with
  | _ φ f g e α hα =>
  exact (PrOp2.Chart.realization _).reading.isUniversalHom (PrOp2.Chart.realization _).index_eq
    fun c' => (isUniversalWord_cell (hL.pullback p.colourMap p.row p.col)
      (φ.toFun (singleColour (e c').1)) (f.monotone (Fin.castSucc_lt_succ (i := (e c').2.1)).le)
      (g.monotone (Fin.castSucc_lt_succ (i := (e c').2.2)).le) (hf _) (hg _)).congr
        fun c => (hα c c').symm

end BraidedDualizability.BrTensModel.GridPlace

namespace PrTensor

variable {k : Type u} [Field k]

/-- The 1-cells of the families of categories of grids lie over the maps between the boxes. -/
theorem mk₁_baseMap_gridFamilies {m a b : ℕ} {L M : GridData k m (Fin (a + 1)) (Fin (b + 1))}
    (F : L ⟶ M) {p q : GridPlace.{u + 2} m a b} (u : p ⟶ q) :
    ComposableArrows.mk₁ (baseMap (PrOp2.proj k) ((valueMap (gridFamilies k m a b) L M u).obj F)) =
      .mk₁ ((GridPlace.boxFunctor m a b).map u) :=
  congrArg ComposableArrows.mk₁ (PrOp2.Chart.realization (GridPlace.arrow F u)).index_eq

section

variable {m : SegalGamma} {I : Fin 2 → SimplexCategory}
  {L : GridData k (FinPtd.ofGamma.{u + 2}.obj m).card (Fin ((I 0).len + 1)) (Fin ((I 1).len + 1))}
  (hL : L.IsMorita)
include hL

/-- The 1-cells of the families of categories of a grid of the Morita 4-category are universal over
inert restrictions. -/
theorem isUniversalHom_gridFamilies {x y} (e : Edge x y)
    (he : NDelta.IsInertEdge ((snd (gammaUnder.{u + 2}.obj (op m)) _ ≫
      NDelta.overProj.{u + 2} I).app _ e.edge)) :
    PrOp2.IsUniversalHom ((valuesAt (gridFamilies k _ (I 0).len (I 1).len)
      (placesOver (FinPtd.ofGamma.obj m) I) L).as.map e) :=
  GridPlace.isUniversalHom_arrow hL _
    ((homEquiv_iff (fun _ q (u : GridPlace.Hom _ q) => ∀ s : Fin q.rows,
      Fin.val (u.row s.succ) = u.row s.castSucc + 1) (e.map (placesOver _ I))).2 fun s =>
        (he 0 s.succ).trans (congrArg (· + 1) (he 0 s.castSucc)).symm)
    ((homEquiv_iff (fun _ q (u : GridPlace.Hom _ q) => ∀ s : Fin q.cols,
      Fin.val (u.col s.succ) = u.col s.castSucc + 1) (e.map (placesOver _ I))).2 fun s =>
        (he 1 s.succ).trans (congrArg (· + 1) (he 1 s.castSucc)).symm)

variable {C : SSet.{u + 2}} {t : C ⟶ (rows (PrOp2.{u} k)).obj (op (zeroIndex 1))}
  {p : C ⟶ NDelta.{u + 2} 2}

/-- The algebras of the families of categories of a grid of the Morita 4-category are composite. -/
theorem isComposite_gridFamilies
    (sq : IsPullback t p ((rowsProj (PrOp2.proj k)).app (op (zeroIndex 1))) (NDelta.cut 2))
    (f : FinPtd.ofGamma.{u + 2}.obj m ⟶ FinPtd.ofGamma.obj (1 : ℕ)) {M : NDelta.over.{u + 2} I ⟶ C}
    (hM : IsDeltaAlg (NDelta.overProj I) p M)
    (ht : M ≫ t = (valuesAt (gridFamilies k _ (I 0).len (I 1).len)
      (lift (SSet.const (gammaVertex f)) (𝟙 _) ≫ placesOver _ I) L).as.toHom ≫ firstRow _) :
    DeltaAlg.IsComposite p I M :=
  PlaneReading.isComposite sq (hL.plane _) (planeReading f L) hM ht

end

end PrTensor

namespace BraidedDualizability.BrTensModel

open PrTensor

variable {k : Type u} [Field k] {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u + 2} (2 + 1 + 1)}
  {ι : Y ⟶ rowsAmbient (rows (PrOp2.{u} k)) 2} (hι : IsAlgRowsEmbedding (rowsProj (PrOp2.proj k)) ι)
  {K : Fin (2 + 1 + 1) → SimplexCategory}
include hι

/-- The point of a normal string of grids of the Morita 4-category is a point of the `Γ`-object of
composite algebras. -/
theorem exists_eq_stringPoint {m : ℕ}
    {V : Fin ((K 2).len + 1) → GridData k m (Fin ((K 0).len + 1)) (Fin ((K 1).len + 1))}
    (X : Fin ((K 3).len + 1) ⥤ GridString V) (hX : ∀ q, (GridString.core V).IsNormal (X.obj q))
    (hV : ∀ v, (V v).IsMorita) :
    ∃ y, ((ι.app (m : ℕ)).app (op K)).app _ y = stringPoint X hX :=
  exists_eq_valuePoint hι one_le_two (IsPullback.of_hasPullback _ _) mk₁_baseMap_gridFamilies rfl
    (fun _ => isUniversalHom_gridFamilies (hV _))
    fun _ _ _ => isComposite_gridFamilies (hV _) (IsPullback.of_hasPullback _ _) _

/-- **The point of a vertex of the space of normal strings is a point of the `Γ`-object of composite
algebras.** -/
theorem vertexPoint_mem_range {γ : Canon.SegalGamma}
    (z : ((normalGrids k).stringSpace.obj (γ, op K)) _⦋0⦌) :
    vertexPoint z ∈ Set.range (((ι.app γ.card).app (op K)).app (op ⦋0⦌)) := by
  obtain ⟨V, X, h⟩ := exists_comp_stringIncl_eq (stringChain z)
  obtain ⟨y, hy⟩ := exists_eq_stringPoint hι X (isNormal_of_comp_eq h) fun v => (V v).2.1
  exact ⟨y, hy.trans (vertexPoint_eq h (isNormal_of_comp_eq h)).symm⟩

end BraidedDualizability.BrTensModel
