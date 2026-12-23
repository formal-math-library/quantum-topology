import Canon.Lemmas.LanglandsStatement.SquareRootGerbe.Covectors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.CovectorTransport
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.ModifiedValues
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.TuplePoints

/-!
# Covectors that are constant along the curve

A covector of a half-twisted crystal on the product of the stack of bundles and the curve may come
from the stack of bundles.  Then its inverse image to the parameters of a versal bundle has the
values of a covector at the source of the trivial modification.

## Main definitions and results

* `SatakeTheory.HeckeSlices.trivialModification`: the trivial modification.
* `SatakeTheory.HeckeSlices.exists_hasModifiedValues_one`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor HopfAlgebra ClassicalLanglands LanglandsStatement
open LanglandsStatement.PuncturedDiscData DerivedGeometry
open DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor
open SatakeTheory.Transforms (schemePoints universalPoint universalHom exists_hom_pointPrestack
  universalHom_comp universalHom_universalPoint)
open LanglandsTheory.RanTuples (Labels)

namespace DerivedGeometry.ClassicalPrestack.Covector

/-- Covectors extend along isomorphisms. -/
theorem exists_isExtension_of_isIso {k : Type u} [CommRing k] {X : ClassicalPrestack k}
    {x y : X.obj} (m : x ⟶ y) [IsIso m] (ξ : Covector x) :
    ∃ ζ : Covector y, ξ.IsExtension m ζ := by
  have hm (a : X.p.obj y) : (X.p.map m).hom ((X.p.map (inv m)).hom a) = a := by simp
  have hm' (a : X.p.obj x) : (X.p.map (inv m)).hom ((X.p.map m).hom a) = a := by simp
  let T {w : X.obj} (g : w ⟶ y) (D : tangentVectors (X.p.map g).hom) :
      tangentVectors (X.p.map (g ≫ inv m)).hom :=
    ⟨(X.p.map (inv m)).hom.toLinearMap ∘ₗ D.1, fun a b => by
      rw [Functor.map_comp]
      simp [D.2 a b]⟩
  refine ⟨{ toFun := fun w g =>
              { toFun := fun D => (X.p.map m).hom (ξ.toFun (g ≫ inv m) (T g D))
                map_add' := fun D D' => ?_
                map_smul' := fun c D => ?_ }
            map_comp := fun w w' n g D => ?_ }, fun w g D E h => ?_⟩
  · rw [← map_add, ← map_add]
    exact congrArg (fun D => (X.p.map m).hom (ξ.toFun (g ≫ inv m) D))
      (Subtype.ext (LinearMap.ext fun a => map_add (X.p.map (inv m)).hom _ _))
  · have h1 : T g (c • D) = (X.p.map (inv m)).hom c • T g D :=
      Subtype.ext (LinearMap.ext fun a => map_mul (X.p.map (inv m)).hom _ _)
    rw [h1, map_smul, smul_eq_mul, map_mul, hm]
    rfl
  · refine congrArg (X.p.map m).hom (Eq.trans (toFun_congr ξ (Category.assoc _ _ _) rfl)
      (ξ.map_comp n (g ≫ inv m) (T g D)))
  · refine congrArg (X.p.map m).hom (toFun_congr ξ (by simp) (LinearMap.ext fun a => ?_))
    exact (congrArg (X.p.map (inv m)).hom (h a)).trans (hm' _)

end DerivedGeometry.ClassicalPrestack.Covector

namespace SatakeTheory.HeckeSlices

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens} {s : Γ(X.left, V)} {hV : IsAffineOpen V}
  {hs : IsCoordinate X.hom s} {R A : CommAlgCat.{u} k} {x : specOver R ⟶ X}
  {hx : ⊤ ≤ x.left ⁻¹ᵁ V} {P : SchemeTorsor (hopfGroup k H) (X ⊗ specOver R)}

/-- The trivial modification of a bundle over an algebra under the parameters. -/
def trivialModification (P : SchemeTorsor (hopfGroup k H) (X ⊗ specOver R))
    (f : (R : Type u) →ₐ[k] A) : Modification A (oneTuple x) P where
  map := f
  source := P.pullback (X ◁ algHomEquivSpec f)
  off := (MapOver.ofPullback P _).lift (.ofPullback P _) _ rfl

omit [IsAlgClosed k] [Algebra.FinitePresentation k H] [IsSmoothProjectiveCurve X.hom] in
theorem trivialModification_off_fst (f : (R : Type u) →ₐ[k] A) :
    (trivialModification (x := x) P f).off.hom ≫ P.pullbackFst (X ◁ algHomEquivSpec f) =
      P.pullbackFst (offToBase (oneTuple x) f) :=
  MapOver.lift_hom_fst (.ofPullback P _) (.ofPullback P _) _ rfl

open scoped MonObj in
/-- The class of the trivial modification. -/
theorem modificationClass_trivialModification (σ : DiscFrame hV hs hx P)
    (f : (R : Type u) →ₐ[k] A) :
    modificationClass σ (trivialModification P f) = loopTorsorClass k H A 1 := by
  let Q := P.pullback (X ◁ algHomEquivSpec f)
  let τ : discOver k A ⟶ Q.tot := (P.isPullback_pullbackFst _).lift
    (discOverMap (CommAlgCat.ofHom f) ≫ σ.hom) (seriesDisc hV hs (le_preimage_paramTuple hx f)) (by
      rw [Category.assoc, σ.hom_proj]
      exact (seriesDisc_comp hV hs hx (le_preimage_paramTuple hx f) (CommAlgCat.ofHom f) rfl).symm)
  have hone : loopSection k H A 1 = 1 :=
    map_one (MonoidHom.mk' (loopSection k H A) (loopSection_mul k H A))
  refine (exists_isLoopFrame_iff σ _).1 ⟨τ, IsPullback.lift_snd _ _ _ _, ?_⟩
  rw [hone]
  refine Eq.trans ?_ (GrpObj.RightAction.act_one_point _ _).symm
  refine (P.isPullback_pullbackFst (X ◁ algHomEquivSpec f)).hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (IsPullback.lift_fst _ _ _ _)).trans ?_)
    refine (offFrame_fst σ (trivialModification P f)).symm.trans (Eq.trans ?_
      (Category.assoc _ _ _).symm)
    exact congrArg (_ ≫ ·) (trivialModification_off_fst f).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (IsPullback.lift_snd _ _ _ _)).trans ?_)
    exact (sourceFrame_proj σ (trivialModification P f)).symm

omit [IsAlgClosed k] in
private theorem map_loopTorsorClass_one {B : CommAlgCat.{u} k} (φ : A ⟶ B) :
    (torsorGrassmannian (hopfGroup k H)).map φ (loopTorsorClass k H A 1) =
      loopTorsorClass k H B 1 :=
  (map_loopTorsorClass k H φ 1).trans (congrArg _ (map_one ((loopGroupPresheaf k H).map φ).hom))

/-- A modification of trivial class maps to the bundle. -/
theorem exists_mapOver_of_class_eq_one (σ : DiscFrame hV hs hx P)
    {M : Modification A (oneTuple x) P}
    (hM : modificationClass σ M = loopTorsorClass k H A 1) :
    ∃ N : MapOver (X ◁ algHomEquivSpec M.map) M.source P,
      M.off.hom ≫ N.hom = P.pullbackFst (offToBase (oneTuple x) M.map) := by
  obtain ⟨hg, N, hN⟩ := isPush_of_map_modificationClass σ (M := trivialModification P (.id k R))
    (M' := M) (CommAlgCat.ofHom M.map) (AlgHom.comp_id _)
    ((congrArg _ (modificationClass_trivialModification σ (.id k R))).trans
      ((map_loopTorsorClass_one _).trans hM.symm))
  refine ⟨N.compOver (.ofPullback P _) ((congrArg (_ ≫ ·)
    Modification.whiskerLeft_algHomEquivSpec_id).trans (Category.comp_id _)), ?_⟩
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hN).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans (offMap_hom_fst hg))))
  exact trivialModification_off_fst _

/-- The values at the source of the trivial modification. -/
theorem deformationValue_trivialModification (σ : DiscFrame hV hs hx P) {q : R ⟶ A}
    (η : Covector (X := bunStack X (hopfGroup k H))
      (bunPoint A (trivialModification P q.hom).source))
    {M : Modification (dual A) (oneTuple x) P}
    (hM : modificationClass σ M = loopTorsorClass k H (dual A) 1)
    (hd : CommAlgCat.ofHom M.map ≫ dualπ A = q)
    (hp : (dualπ A).hom.comp M.map = (trivialModification P q.hom).map)
    (n : MapOver (X ◁ testHom (dualπ A)) (trivialModification P q.hom).source M.source)
    (hn : (trivialModification P q.hom).off.hom ≫ n.hom =
      (offMap (oneTuple x) P hp).hom ≫ M.off.hom) :
    deformationValue η n =
      η.toFun (bunHom q (.ofPullback P _)) (dualTangent (CommAlgCat.ofHom M.map) hd) := by
  obtain ⟨N, hN⟩ := exists_mapOver_of_class_eq_one σ hM
  refine deformationValue_eq η n (CommAlgCat.ofHom M.map) N hd ?_
  have hw : X ◁ testHom (dualπ A) ≫ X ◁ algHomEquivSpec M.map = X ◁ testHom q :=
    (MonoidalCategory.whiskerLeft_comp X _ _).symm.trans (congrArg (X ◁ ·)
      ((algHomEquivSpec_comp (dualπ A).hom M.map).symm.trans (congrArg algHomEquivSpec hp)))
  refine congrArg MapOver.hom (LanglandsSpectral.mapOver_eq_of_hasGlueCharts
    (isPullback_puncturedOff hV hs (le_preimage_paramTuple hx q.hom)).2
    (trivialModification P q.hom).off (m := n.compOver N hw) (m' := .ofPullback P _) ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ N.hom) hn).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hN).trans ((offMap_hom_fst hp).trans ?_))))
  exact (trivialModification_off_fst _).symm

variable {L : StackLine (bunStack X (hopfGroup k H))}

/-- **Covectors that are constant along the curve** are those of the trivial modification. -/
theorem exists_hasModifiedValues_one [CharZero k] {e : (squareRootGerbe L).obj}
    {x : specOver (BunPoint.algebra ((squareRootGerbeProj L).obj e)) ⟶ X} {hx : ⊤ ≤ x.left ⁻¹ᵁ V}
    (σ : DiscFrame hV hs hx (BunPoint.torsor ((squareRootGerbeProj L).obj e)))
    {y : (schemePoints (testScheme (BunPoint.algebra ((squareRootGerbeProj L).obj e)))).obj}
    (hy : IsField y.1) {ζ : Covector ((tupleFunctor e x).obj y)}
    {ξ : Covector ((tupleFunctor e x).obj y).fst}
    (h : ∀ ⦃w : ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).obj⦄
      (g : w ⟶ (tupleFunctor e x).obj y)
      (D : tangentVectors ((squareRootGerbe L).p.map g.fst).hom), ζ.toFun g D = ξ.toFun g.fst D) :
    ∃ (M : Modification y.1 (oneTuple x) (BunPoint.torsor ((squareRootGerbeProj L).obj e)))
      (η : Covector (X := bunStack X (hopfGroup k H)) (bunPoint y.1 M.source)),
      testHom (CommAlgCat.ofHom M.map) = y.2 ∧ modificationClass σ M = loopTorsorClass k H y.1 1 ∧
        HasModifiedValues σ (ζ.pullback (tupleFunctor e x)) η := by
  let R := BunPoint.algebra ((squareRootGerbeProj L).obj e)
  let P := BunPoint.torsor ((squareRootGerbeProj L).obj e)
  let F := tupleFunctor e x
  let q : R ⟶ y.1 := (universalHom y).1
  let M : Modification y.1 (oneTuple x) P := trivialModification P q.hom
  let n₀ : MapOver (X ◁ testHom q) M.source P := .ofPullback P _
  obtain ⟨m, hm⟩ := exists_hom_pointPrestack (tuplePoint e x) (universalPoint R)
  let m' : tuplePoint e x ⟶ F.obj y := m ≫ F.map (universalHom y)
  let μ : e ⟶ (F.obj y).fst := FiberProductPoint.Hom.fst m'
  have hμ : (bunStack X (hopfGroup k H)).p.map μ.point ≫ eqToHom (F.w_obj y) = q := by
    have h1 : ClassicalPrestack.imageMap F m' = ClassicalPrestack.imageMap F m ≫ q :=
      ClassicalPrestack.imageMap_map F m (universalHom y)
    exact h1.trans ((congrArg (· ≫ q) (hm.trans (universalHom_universalPoint R))).trans
      (Category.id_comp q))
  obtain ⟨i, hi, hi'⟩ := (bunStack X (hopfGroup k H)).exists_factor μ.point (bunHom q n₀)
    (eqToHom (F.w_obj y)) hμ.symm
  have : IsIso ((bunStack X (hopfGroup k H)).p.map i) := hi ▸ (eqToIso (F.w_obj y)).isIso_hom
  have := isIso_of_isIso_map i
  have hF : IsField ((squareRootGerbe L).p.obj (F.obj y).fst) := by
    have h1 : (squareRootGerbe L).p.obj (F.obj y).fst = y.1 := F.w_obj y
    rw [h1]
    exact hy
  obtain ⟨η₀, hη₀⟩ := exists_covector_point hF ξ
  obtain ⟨η, hη⟩ := Covector.exists_isExtension_of_isIso i η₀
  refine ⟨M, η, ?_, modificationClass_trivialModification σ q.hom, ?_⟩
  · exact (Category.comp_id _).symm.trans (universalHom y).2
  intro g d hd M' hM' hc hp n hn
  have hu : universalHom (universalPoint R) = 𝟙 _ :=
    CategoryOfElements.ext _ _ _ (universalHom_universalPoint R)
  obtain rfl : g = universalHom y := by rw [← universalHom_comp g, hu, Category.id_comp]
  subst hM'
  refine Eq.trans ?_ (deformationValue_trivialModification σ η (hc.trans
    ((congrArg _ (modificationClass_trivialModification σ q.hom)).trans
      (map_loopTorsorClass_one _))) hd hp n hn).symm
  let D := dualTangent (CommAlgCat.ofHom M'.map) hd
  let E : tangentVectors (((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).p.map m').hom :=
    ⟨_, comp_mem_tangentVectors m (F.map (universalHom y))
      (Covector.pushTangent F (universalHom y) D).2⟩
  have hE (a) : algebraIso F y (E.1 a) = D.1 ((ClassicalPrestack.imageMap F m).hom a) :=
    (algebraIso F y).apply_symm_apply _
  have hm' : ClassicalPrestack.imageMap F m = 𝟙 R := hm.trans (universalHom_universalPoint R)
  have hi₀ (a) : ((bunStack X (hopfGroup k H)).p.map i).hom a = algebraIso F y a :=
    AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom hi) a
  refine (Covector.toFun_pullback F (universalHom y) m ζ D E hE).trans ?_
  refine (congrArg (algebraIso F y) ((h m' E).trans (hη₀ μ E).symm)).trans
    ((hi₀ _).symm.trans (Eq.trans ?_ (Covector.toFun_congr η hi' (D := ⟨D.1, ?_⟩) rfl)))
  · refine (hη μ.point E _ fun a => ?_).symm
    refine Eq.trans ?_ (hi₀ _).symm
    refine Eq.trans ?_ (hE a).symm
    exact congrArg D.1 (AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom hm') a).symm
  · rw [hi']
    exact D.2

end SatakeTheory.HeckeSlices

end
