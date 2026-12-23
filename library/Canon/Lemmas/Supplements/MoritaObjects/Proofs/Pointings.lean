import Canon.Lemmas.HigherCat.HoPullbackFibrationComponents
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.InitialModels
import Canon.Lemmas.InfinityCat.TrivialSquares
import Canon.Lemmas.Supplements.MoritaObjects.ChainStart
import Canon.Lemmas.Supplements.MoritaObjects.Composites
import Canon.Lemmas.Supplements.MoritaObjects.FirstAlgebra
import Canon.Lemmas.Supplements.MoritaObjects.Proofs.ForgetFibration
import Canon.Lemmas.PointedMorita.Proofs.CompositePointings

/-!
# Pointed composites of bimodules

A pointing of a composite of bimodules in spaces comes, up to a path, from pointings of the
bimodules.  So the cells of pointed algebras and bimodules map onto the path components of the pairs
of a cell in spaces and a pointing of its composite side.

## Main results

* `Supplements.isTrivialSquare_firstAlgebra`: lifts of chains of algebras are lifts of their first
  members.
* `Supplements.MoritaPair.exists_pointing`
* `Supplements.MoritaPair.surjective_lift_forgetCells`
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherCat InfinityCat

namespace Supplements

/-- Lifts of chains of algebras along a left fibration are lifts of their first members. -/
theorem isTrivialSquare_firstAlgebra {V V' : SSet.{u}} {U : V' ⟶ V} (hU : SSet.leftFibrations U)
    (n : ℕ) (K : Fin (n + 1) → SimplexCategory) :
    IsTrivialSquare (firstAlgebra V' n K) (((gammaAmbientMap U n).app (1 : ℕ)).app (op K))
      ((ihom _).map U) (firstAlgebra V n K) := by
  refine (IsTrivialSquare.evalAt (SSet.leftFibrations_ihom_map
    (FoundationalLemmas.SigmaInfinity.leftFibrations_whiskerRight
      (SSet.leftFibrations_ihom_map hU _) _) _) _ (leftAnodyne_vertexZero _)).comp
    (((IsTrivialSquare.of_isPullback (isPullback_fst_whiskerRight _ _)).comp
      (.evalAt hU _ ?_)).ihom _)
  exact SSet.yonedaEquiv_symm_zero _ ▸
    sectionArrows.leftAnodyne_vertex_of_isInitial Under.mkIdInitial

/-- The first algebra of a chain is natural in the shape. -/
theorem map_comp_firstAlgebra (V : SSet.{u}) (n : ℕ) {K K' : Fin (n + 1) → SimplexCategory}
    (g : K' ⟶ K) (h : (SSet.stdSimplex.map (g (Fin.last n))).app _ (firstMember n K') =
      firstMember.{u} n K) :
    ((gammaAmbient V n).obj (1 : ℕ)).map g.op ≫ firstAlgebra V n K' = firstAlgebra V n K ≫
      (MonoidalClosed.pre ((NDelta.overFunctor n).map ((initFunctor n).map g))).app V := by
  have e := map_comp_pre_comp_evalAt ((MonoidalClosed.pre ((NDelta.overFunctor n).map
    ((initFunctor n).map g))).app ((ihom (gammaUnder.{u}.obj (op (1 : ℕ)))).obj V ⊗ NDelta n)) _ h
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) ((MonoidalClosed.pre _).naturality _).symm).trans
      (Category.assoc _ _ _).symm)))

section

variable {n : ℕ} {V V' : SSet.{u}} {q : V ⟶ NFin.{u}} {q' : V' ⟶ NFin.{u}} {U : V' ⟶ V}
  {Y Y' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (ι : Y ⟶ gammaAmbient V n)
  {ι' : Y' ⟶ gammaAmbient V' n} {F : Y' ⟶ Y}

/-- The first algebra of a chain of composite algebras. -/
noncomputable abbrev algebraOfCell (K : Fin (n + 1) → SimplexCategory) :
    (Y.obj (1 : ℕ)).obj (op K) ⟶ (ihom (NDelta.over ((initFunctor n).obj K))).obj V :=
  (ι.app (1 : ℕ)).app (op K) ≫ firstAlgebra V n K

/-- The first algebra of a chain of composite algebras is natural in the shape. -/
theorem map_comp_algebraOfCell {K K' : Fin (n + 1) → SimplexCategory} (g : K' ⟶ K)
    (h : (SSet.stdSimplex.map (g (Fin.last n))).app _ (firstMember n K') = firstMember.{u} n K) :
    (Y.obj (1 : ℕ)).map g.op ≫ algebraOfCell ι K' = algebraOfCell ι K ≫
      (MonoidalClosed.pre ((NDelta.overFunctor n).map ((initFunctor n).map g))).app V :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((ι.app (1 : ℕ)).naturality g.op)).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (map_comp_firstAlgebra V n g h)).trans
      (Category.assoc _ _ _).symm)))

variable {ι}

/-- A pointing of the restriction of a cell comes, up to a path, from a pointing of the cell, if the
pointings of the value of its algebra at the restriction come from the whole shape. -/
theorem exists_pointing_of_liftsToTarget (h : IsPointedObjects q q' U) (hq : IsSymmetricMonoidal q)
    (sq : ∀ K, IsTrivialSquare (algebraOfCell ι' K) ((F.app (1 : ℕ)).app (op K)) ((ihom _).map U)
      (algebraOfCell ι K)) {K K' : Fin (n + 1) → SimplexCategory} (g : K' ⟶ K)
    (hg : (SSet.stdSimplex.map (g (Fin.last n))).app _ (firstMember n K') = firstMember.{u} n K)
    {y : ((Y.obj (1 : ℕ)).obj (op K)) _⦋0⦌} {x' : ((Y'.obj (1 : ℕ)).obj (op K')) _⦋0⦌}
    (w : ((F.app (1 : ℕ)).app (op K')).app _ x' = ((Y.obj (1 : ℕ)).map g.op).app _ y)
    (hA : LiftsToTarget U (((homVertexEquiv _ _).symm ((algebraOfCell ι K).app _ y)).app _
      (NDelta.overEdge ((DeltaN.lift n).map ((initFunctor n).map g)) (Category.comp_id _)))) :
    ∃ x : ((Y'.obj (1 : ℕ)).obj (op K)) _⦋0⦌, ((F.app (1 : ℕ)).app (op K)).app _ x = y ∧
      ∃ e : SSet.Edge (((Y'.obj (1 : ℕ)).map g.op).app _ x) x',
        ((F.app (1 : ℕ)).app (op K')).app _ e.edge =
          ((Y.obj (1 : ℕ)).obj (op K')).σ 0 (((Y.obj (1 : ℕ)).map g.op).app _ y) :=
  exists_lift_of_isTrivialSquare (sq K) (sq K') ((F.app (1 : ℕ)).naturality g.op)
    (map_comp_algebraOfCell ι' g hg) (map_comp_algebraOfCell ι g hg) w fun {A B} hA' hB => by
      subst hA'
      obtain ⟨A', h₁, -, h₂⟩ := h.exists_lift_restriction hq ((initFunctor n).map g) _ hB hA
      exact ⟨A', h₁, h₂⟩

end

/-- The pointings of the value of a composite algebra in spaces at an active map from a shape with
sides of length one come from its value at the whole shape. -/
theorem liftsToTarget_of_forall_eq {n : ℕ} {I J : Fin n → SimplexCategory} {V' C : SSet.{u + 1}}
    {q' : V' ⟶ NFin.{u + 1}} {U : V' ⟶ SpacesTimes.{u}} {p : C ⟶ NDelta.{u + 1} n}
    {t : C ⟶ SpacesTimes.{u}} (h : IsPointedObjects SpacesTimes.proj q' U)
    (ht : IsCutPullback SpacesTimes.proj p t) {M : NDelta.over.{u + 1} I ⟶ C}
    (hM : DeltaAlg.IsComposite p I M) (hJ : ∀ k, J k = ⦋1⦌) (hI : ∀ k, 0 < (I k).len) {f : J ⟶ I}
    (hf : ∀ k, IsActiveMap (f k)) :
    LiftsToTarget U ((M ≫ t).app _
      (NDelta.overEdge ((DeltaN.lift n).map f) (Category.comp_id _))) := by
  obtain rfl : J = fun _ => ⦋1⦌ := funext hJ
  exact hM.liftsToTarget_of_isActive ht h hI hf

namespace MoritaPair

/-- **A pointing of a composite of bimodules comes from pointings of the bimodules**: for a cell in
spaces whose shape has sides of positive length, a pointing of its restriction along an active map
from the shape with sides of length one is, up to a path, the restriction of a pointing. -/
theorem exists_pointing {n : ℕ} (P : MoritaPair n) (hn : 1 ≤ n)
    {K K' : Fin (n + 1) → SimplexCategory} (g : K' ⟶ K)
    (hg₀ : (SSet.stdSimplex.map (g (Fin.last n))).app _ (firstMember n K') = firstMember.{1} n K)
    (hK' : ∀ k, (initFunctor n).obj K' k = ⦋1⦌) (hK : ∀ k, 0 < ((initFunctor n).obj K k).len)
    (hg : ∀ k, IsActiveMap ((initFunctor n).map g k))
    {y : ((P.plain.obj (1 : ℕ)).obj (op K)) _⦋0⦌} {x' : ((P.pointed.obj (1 : ℕ)).obj (op K')) _⦋0⦌}
    (w : ((P.forget.app (1 : ℕ)).app (op K')).app _ x' =
      ((P.plain.obj (1 : ℕ)).map g.op).app _ y) :
    ∃ x : ((P.pointed.obj (1 : ℕ)).obj (op K)) _⦋0⦌,
      ((P.forget.app (1 : ℕ)).app (op K)).app _ x = y ∧
      ∃ e : SSet.Edge (((P.pointed.obj (1 : ℕ)).map g.op).app _ x) x',
        ((P.forget.app (1 : ℕ)).app (op K')).app _ e.edge =
          ((P.plain.obj (1 : ℕ)).obj (op K')).σ 0 (((P.plain.obj (1 : ℕ)).map g.op).app _ y) := by
  have hq := SpacesTimes.isSymmetricMonoidal_proj.{0}
  have hU := SpacesTimes.isPointedObjects_memberProduct.{0}
  obtain ⟨M, hM, hMy⟩ := P.isEmbedding_plainι.exists_isComposite hq
    (fun _ _ => hasGoodRelativeTensorProducts_of_isDeltaOfSymmetric
      (SpacesTimes.isCompatibleWithColimitsOfShape_proj small_nDelta_one))
    (IsPullback.of_hasPullback SpacesTimes.proj (NDelta.cut n)) K y
  refine exists_pointing_of_liftsToTarget hU hq (fun K => (IsTrivialSquare.of_isPullback
    (P.isPullback_forget hn _ _)).comp (isTrivialSquare_firstAlgebra
      (SatakeTheory.ClassifiedFibration.leftFibrations_proj _) n K)) g hg₀ w ?_
  exact hMy ▸ liftsToTarget_of_forall_eq hU (IsPullback.of_hasPullback _ _) hM hK' hK hg

/-- **Pointed composites of bimodules come from pointed bimodules.**  The pairs of composable
3-morphisms of algebras in pointed spaces meet all path components of the pairs in spaces with a
pointing of the composite. -/
theorem surjective_lift_forgetCells (P : MoritaPair 3) :
    Function.Surjective
      (SSet.mapπ₀ (hoPullback.lift (P.forgetCells.naturality lastComposite))) := by
  have := P.fibration_forgetCells (by omega)
  have : ∀ K, SSet.KanComplex (P.pointedCells.obj K) := fun K => P.kanComplex_pointed _ _
  have : ∀ K, SSet.KanComplex (P.plainCells.obj K) := fun K => P.kanComplex_plain _ _
  refine surjective_mapπ₀_hoPullback_lift _ fun x' y w =>
    P.exists_pointing (by omega) ((appendZeroFunctor 3 1).map lastComposite.unop)
      (eq_firstMember 3 _) (fun k => ?_) (fun k => ?_) (fun k => ?_) w
  · fin_cases k <;> rfl
  · fin_cases k <;> exact Nat.succ_pos _
  · fin_cases k <;> exact ⟨rfl, rfl⟩

end MoritaPair

end Supplements
