import Canon.Lemmas.AlgebraicGeometry.SubalgebraPoints
import Canon.Lemmas.DerivedGeometry.IndProper.ProperScheme
import Canon.Lemmas.DerivedGeometry.IndProper.PullbackConservative
import Canon.Lemmas.DerivedGeometry.IndProper.SurjectionConservative
import Canon.Lemmas.InfinityCat.Stable.Additive.ZeroObject
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.CoherentStable

/-!
# Pullback of crystals along surjections detects zero sheaves

When colimits of sheaves are detected by the evaluations, a sheaf is zero exactly when it is
acyclic at all dg points.  So on the fibre product with any prestack of the de Rham prestack of
a functor of points, pullbacks along de Rham maps jointly detect zero sheaves in homotopy
categories when elements in fields lift along one of the maps up to extension, as they do for
jointly surjective families of schemes; this is the conservativity asked by descent of universal
left adjointability.

## Main results

* `DerivedGeometry.Prestack.isZero_hoObj_iff_forall_homologyVanishes`.
* `DerivedGeometry.Prestack.isZero_of_pullback_mapLeft`.
* `DerivedGeometry.Prestack.isZero_of_pullback_mapLeft_schemeDeRham`: for schemes.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial MonoidalCategory
  CartesianMonoidalCategory SSet InfinityCat

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

/-- An object of modules with acyclic entries is a zero object. -/
theorem isZeroVertex_of_forall_homologyVanishes {v : (DGAlgebra k) _⦋0⦌}
    {x : (underlying (modProj v) : SSet.{u + 1}) _⦋0⦌}
    (hx : ∀ a n, ((tupleOf x.1.1).obj a).toDGModule.HomologyVanishes n) :
    IsZeroVertex (underlying (modProj v) : SSet.{u + 1}) x := by
  obtain ⟨R, rfl⟩ : ∃ R, v = algebraVertex R := ⟨_, CoherentNerve.eq_ofNerve_zero v⟩
  obtain ⟨M, rfl⟩ := exists_eq_moduleObject (R := R) x
  have hM : ∀ n, M.toDGModule.HomologyVanishes n := fun n =>
    (forall_tupleOf_iff_of_iso (Iso.refl _) (fun N => N.HomologyVanishes n)
      (fun g h hg hN => hN.of_maps g h hg)).1 fun a => hx a n
  let Z : SemifreeModule R.1.obj :=
    SemifreeModule.sigma fun j : PEmpty.{u + 1} => (j.elim : SemifreeModule R.1.obj)
  have : IsEmpty Z.basis := ⟨fun y => (y : Σ _ : PEmpty.{u + 1}, _).1.elim⟩
  have : Subsingleton Z.toDGModule.carrier :=
    inferInstanceAs (Subsingleton (Z.basis →₀ R.1.obj.carrier))
  exact isZeroVertex_moduleObject_of_quasiIso (Z := Z)
    (r := (0 : M.toDGModule ⟶ Z.toDGModule)) fun n =>
      ⟨fun y _ => ⟨0, zero_mem _, Subsingleton.elim 0 (_ - y) ▸ zero_mem _⟩,
        fun z hz _ => hM n hz⟩

namespace Prestack

open _root_.DerivedGeometry.Prestack

variable {Y : Prestack k} (hS : IsStableCategory (QCoh Y : SSet.{u + 1}))
  (hdet : ∀ (K : SSet.{u + 1}) (_ : ∀ n, Small.{u} (K.obj n))
    (d : K ⊗ Δ[1] ⟶ (QCoh Y : SSet.{u + 1})) (x : (QCoh Y : SSet.{u + 1}) _⦋0⦌),
    ι₁ ≫ d = const x → (InfinityCat.IsColimitCocone d x ↔
      ∀ y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌,
        InfinityCat.IsColimitCocone (d ≫ underlyingEvaluation Y y)
          ((underlyingEvaluation Y y).app _ x)))

include hS hdet

/-- **A sheaf is a zero object exactly when it is acyclic at all dg points**, when colimits of
sheaves are detected by the evaluations. -/
theorem isZeroVertex_iff_forall_homologyVanishes (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    IsZeroVertex (QCoh Y : SSet.{u + 1}) F ↔
      ∀ y n a, ((valueTuple Y F y).obj a).toDGModule.HomologyVanishes n := by
  refine ⟨fun hF y n a => (homologyVanishes_and_isCoherent_of_isZeroVertex
    (isZeroVertex_underlyingEvaluation hS hdet hF y)).1 a n, fun h => ?_⟩
  have := hS.quasicategory
  obtain ⟨o, ho⟩ := hS.exists_zero
  obtain ⟨ε⟩ := (isStronglyInitial_of_isHomInitial ho.1).nonempty_edge F
  have : InnerFibration (moduleFamilyProj k) := innerFibration_moduleFamilyProj k
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory NFin.{u + 1} :=
    inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) :=
    InfinityCat.quasicategory_tensorObj _ _
  have hc : InnerFibration (qcohProj Y) :=
    innerFibration_familiesProj (innerFibration_moduleFamilyProj k)
  suffices he : (QCohTensor Y : SSet.{u + 1}).IsInvertibleEdge (ε.edge).1 by
    obtain ⟨I⟩ := IsCoCartesianEdge.invStruct_fibre ε
      (isCoCartesianEdge_of_isInvertibleEdge hc (SSet.Edge.mk' ε.edge.1) he)
    exact isZeroVertex_of_iso
      (@asIso _ _ _ _ (Truncated.HomotopyCategory.homMk ε.toTruncated)
        (SSet.isIso_homMk_of_invStruct I)) ho
  refine isInvertibleEdge_coCartesianSections_of_forall (ε.map (QCoh Y).ι)
    (z := NFin.pt.{u + 1} 1) ?_ fun y => ?_
  · exact (congrArg (fun φ : (QCoh Y : SSet.{u + 1}) ⟶ NFin.{u + 1} => φ.app _ ε.edge)
      (InfinityCat.fibre_ι_comp (qcohProj Y) (NFin.pt.{u + 1} 1))).trans
        (SSet.const_app_one_eq_σ _ _)
  have hM := isStableCategory_underlying_modProj (k := k) (v := (dgPoints.algebra Y).app _ y)
  have := hM.quasicategory
  have : Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
  have hinv := IsStronglyInitial.isInvertibleEdge
    (isStronglyInitial_of_isHomInitial (isZeroVertex_underlyingEvaluation hS hdet ho y).1)
    (isStronglyInitial_of_isHomInitial
      (isZeroVertex_of_forall_homologyVanishes (x := (underlyingEvaluation Y y).app _ F)
        fun a n => h y n a).1) (ε.map (underlyingEvaluation Y y))
  obtain ⟨I⟩ := hinv.nonempty_invStruct
  exact ⟨(I.map ((underlying (modProj _)).ι ≫ (DerivedGeometry.Mod _).ι)).ofEq
    (congrArg (fun φ : (QCohTensor Y : SSet.{u + 1}) ⟶ moduleFamily k => φ.app _ ε.edge.1)
      (show Prestack.evaluation Y y ≫ (DerivedGeometry.Mod _).ι =
        coCartesianSectionsEval (moduleFamilyProj k)
        (dgPoints.algebra Y ▷ NFin.{u + 1}) y from Subcomplex.lift_ι _ _))⟩

/-- **A sheaf is zero in the homotopy category exactly when it is acyclic at all dg points.** -/
theorem isZero_hoObj_iff_forall_homologyVanishes
    (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    IsZero (hoObj F) ↔ ∀ y n a, ((valueTuple Y F y).obj a).toDGModule.HomologyVanishes n := by
  rw [← isZeroVertex_iff_forall_homologyVanishes hS hdet]
  have := hS.quasicategory
  refine ⟨fun h => ?_, InfinityCat.isZero_hoObj⟩
  obtain ⟨o, ho⟩ := hS.exists_zero
  exact isZeroVertex_of_iso ((InfinityCat.isZero_hoObj ho).iso h) ho

end Prestack

namespace Prestack

open _root_.DerivedGeometry.Prestack
open ReducedPoints

/-- **Pullbacks to fibre products of crystals along maps with lifts of field points detect zero
sheaves.** -/
theorem isZero_of_pullback_mapLeft {G : CommAlgCat.{u} k ⥤ Type u} {ι₀ : Type*}
    {H : ι₀ → CommAlgCat.{u} k ⥤ Type u} (α : ∀ i, H i ⟶ G)
    (hG : ∀ (A : CommAlgCat.{u} k) [IsReduced A] (b : G.obj A), ∃ (S : FGSubalgebra A)
      (c : G.obj (CommAlgCat.of k S.1)), G.map (CommAlgCat.ofHom S.1.val) c = b)
    (hα : ∀ (L : Type u) [Field L] [Algebra k L] (a : G.obj (CommAlgCat.of k L)),
      ∃ (i : ι₀) (L' : Type u) (_ : Field L') (_ : Algebra k L') (g : L →ₐ[k] L')
        (w : (H i).obj (CommAlgCat.of k L')), (α i).app _ w = G.map (CommAlgCat.ofHom g) a)
    {V S : Prestack k} (h : (functorDeRham k).obj G ⟶ V) (t : S ⟶ V)
    (hS : ∀ T : Prestack k, IsStableCategory (QCoh T : SSet.{u + 1}))
    (hdet : ∀ (T : Prestack k) (K : SSet.{u + 1}) (_ : ∀ n, Small.{u} (K.obj n))
      (d : K ⊗ Δ[1] ⟶ (QCoh T : SSet.{u + 1})) (x : (QCoh T : SSet.{u + 1}) _⦋0⦌),
      ι₁ ≫ d = const x → (InfinityCat.IsColimitCocone d x ↔
        ∀ y : (dgPoints T : SSet.{u + 1}) _⦋0⦌,
          InfinityCat.IsColimitCocone (d ≫ underlyingEvaluation T y)
            ((underlyingEvaluation T y).app _ x)))
    (M : qcohHo.obj (op (Prestack.fibreProduct h t)))
    (hM : ∀ i, IsZero ((sheafPullback (fibreProduct.mapLeft (g := t)
      ((functorDeRham k).map (α i)) rfl :
      Prestack.fibreProduct ((functorDeRham k).map (α i) ≫ h) t ⟶ Prestack.fibreProduct h t)).obj
        M)) :
    IsZero M := by
  obtain ⟨F, rfl⟩ := Truncated.HomotopyCategory.mk_surjective M
  exact (isZero_hoObj_iff_forall_homologyVanishes (hS _) (hdet _) F).2
    (forall_homologyVanishes_of_pullback_mapLeft α hG hα h t F
      fun i => (isZero_hoObj_iff_forall_homologyVanishes (hS _) (hdet _) _).1 (hM i))

open AlgebraicGeometry in
/-- **Pullbacks to fibre products of crystals along a jointly surjective family of schemes over
a scheme locally of finite presentation detect zero sheaves.** -/
theorem isZero_of_pullback_mapLeft_schemeDeRham
    {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
    [LocallyOfFinitePresentation X.hom] {ι₀ : Type*}
    {Z : ι₀ → Over (AlgebraicGeometry.Spec (CommRingCat.of k))} (g : ∀ i, Z i ⟶ X)
    (hg : ∀ x : X.left, ∃ i z, (g i).left z = x) {V S : Prestack k}
    (h : (schemeDeRham k).obj X ⟶ V) (t : S ⟶ V)
    (hS : ∀ T : Prestack k, IsStableCategory (QCoh T : SSet.{u + 1}))
    (hdet : ∀ (T : Prestack k) (K : SSet.{u + 1}) (_ : ∀ n, Small.{u} (K.obj n))
      (d : K ⊗ Δ[1] ⟶ (QCoh T : SSet.{u + 1})) (x : (QCoh T : SSet.{u + 1}) _⦋0⦌),
      ι₁ ≫ d = const x → (InfinityCat.IsColimitCocone d x ↔
        ∀ y : (dgPoints T : SSet.{u + 1}) _⦋0⦌,
          InfinityCat.IsColimitCocone (d ≫ underlyingEvaluation T y)
            ((underlyingEvaluation T y).app _ x)))
    (M : qcohHo.obj (op (Prestack.fibreProduct h t)))
    (hM : ∀ i, IsZero ((sheafPullback (fibreProduct.mapLeft
      (f := (schemeDeRham k).map (g i) ≫ h) ((schemeDeRham k).map (g i)) rfl)).obj M)) :
    IsZero M :=
  isZero_of_pullback_mapLeft (k := k) (fun i => (Scheme.schemePoints (CommRingCat.of k)).map (g i))
    (fun _ _ b => Scheme.exists_subalgebra_point b)
    (fun L _ _ a => Scheme.exists_schemePoints_extension g hg L a) h t hS hdet M hM

end Prestack

end SatakeTheory.RankOne.DerivedGeometry

end
