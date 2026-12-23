import Canon.Lemmas.DerivedGeometry.AnimatedDG.GroundInitial
import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct
import Canon.Lemmas.MainEquivalence.CentralCharacters.Proofs.LiftedCharacters
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.PointMaps
import Canon.Lemmas.MainEquivalence.Doubled.Proofs.PointSheaf
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.GraphPerfect

/-!
# Sheaves at the images of local systems

Let `q` be a map from the stack of local systems.  The image of a local system over the ground field
is a point over the ground field, and it has a sheaf.

## Main results

* `SatakeTheory.MainEquivalence.isStronglyInitial_proj_app`: images of local systems.
* `DerivedGeometry.Prestack.IsPerfectArtinStack.exists_isPointSheaf`: points have sheaves.
* `SatakeTheory.MainEquivalence.LanglandsDatum.ComesFrom.of_homotopy`: homotopic maps.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite SSet DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsSpectral DerivedGeometry.Prestack HopfAlgebra SatakeTheory.CoarseFunctor
open InfinityCat (IsStronglyInitial AreNaturallyEquivalentOver)

/-- Universal maps along a composite. -/
theorem CategoryTheory.exists_forall_bijective_comp {A B C : Type*} [Category* A] [Category* B]
    [Category* C] {F : A ⥤ B} {G : B ⥤ C} {K : A ⥤ C} (i : F ⋙ G ≅ K) {U : C} {W : B}
    {w : G.obj W ⟶ U} (hw : ∀ V, Function.Bijective fun a : V ⟶ W => G.map a ≫ w) {N : A}
    {n : K.obj N ⟶ U} (hn : ∀ V, Function.Bijective fun a : V ⟶ N => K.map a ≫ n) :
    ∃ v : F.obj N ⟶ W, ∀ V, Function.Bijective fun a : V ⟶ N => F.map a ≫ v := by
  obtain ⟨v, hv⟩ := (hw (F.obj N)).2 (i.hom.app N ≫ n)
  refine ⟨v, fun V => ?_⟩
  refine ((hw (F.obj V)).of_comp_iff' _).1 ?_
  have h := (i.app V).symm.homFromEquiv.bijective.comp (hn V)
  refine (congrArg Function.Bijective (funext fun a => ?_)).mp h
  have hv : G.map v ≫ w = i.hom.app N ≫ n := hv
  have hi : G.map (F.map a) ≫ i.hom.app N = i.hom.app V ≫ K.map a := i.hom.naturality a
  simp [hv, reassoc_of% hi]

/-- The ground field is initial, as a discrete animated algebra. -/
theorem DerivedGeometry.isStronglyInitial_ofAlgebraFunctor {k : Type u} [Field k]
    {R : CommAlgCat.{u} k} (hR : Function.Bijective (algebraMap k R)) :
    IsStronglyInitial ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ R)) := by
  have := animatedAlgebras.quasicategory k
  let f : CommAlgCat.of k k ⟶ R := CommAlgCat.ofHom (Algebra.ofId k R)
  have : IsIso f := (CommAlgCat.isoMk (.ofBijective (Algebra.ofId k R) hR)).isIso_hom
  obtain ⟨I⟩ := SSet.isInvertibleEdge_nerve_mk₁ f
  let I' : (nerve.edgeMk f).InvStruct := SSet.Edge.InvStruct.ofEq I rfl
  exact (isStronglyInitial_ofAlgebraFunctor_ground (k := k)).of_invStruct
    (I'.map (animatedAlgebras.ofAlgebraFunctor k))

/-- **Points of perfect stacks have sheaves.** -/
theorem DerivedGeometry.Prestack.IsPerfectArtinStack.exists_isPointSheaf {k : Type u} [Field k]
    [CharZero k] {Y : Prestack k} (hY : IsPerfectArtinStack Y) (y : Y.points _⦋0⦌) :
    ∃ N, SatakeTheory.MainEquivalence.IsPointSheaf Y y N :=
  have ⟨G, ⟨adj⟩⟩ := SatakeTheory.MainEquivalence.exists_hoPull_adjunction hY
    (isPerfectArtinStack_pointSlice Y y) (pointSlice.toBase Y y)
  ⟨_, G, adj, ⟨Iso.refl _⟩⟩

namespace SatakeTheory.MainEquivalence

section

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {B : Prestack k}
  {f : Over.mk (nerveMap (localSystemAlgebras X Hd) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ B.obj}
  {A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))}

/-- The images of a local system over the ground field lie over the ground field. -/
theorem isStronglyInitial_proj_app (hA : Function.Bijective (algebraMap k A.toBunPoint.algebra))
    {Y : Prestack k} (q : B ⟶ Y) :
    IsStronglyInitial (Y.proj.app (op ⦋0⦌) ((Hom.points q).app (op ⦋0⦌)
      (f.left.app (op ⦋0⦌) (nerveEquiv.symm ⟨A, trivial⟩)))) := by
  have h : Y.proj.app (op ⦋0⦌) ((Hom.points q).app (op ⦋0⦌)
      (f.left.app (op ⦋0⦌) (nerveEquiv.symm ⟨A, trivial⟩))) =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ A.toBunPoint.algebra) :=
    congrArg (fun g => g.app (op ⦋0⦌) (nerveEquiv.symm ⟨A, trivial⟩)) (Over.w (f ≫ q.hom))
  rw [h]
  exact isStronglyInitial_ofAlgebraFunctor hA

end

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)} {D : LanglandsDatum X P Pd}

/-- **The images of local systems have sheaves.** -/
theorem exists_isPointSheaf_app {Hd' : Type u} [CommRing Hd'] [HopfAlgebra k Hd']
    [ConnectedSpace (PrimeSpectrum Hd)] (hGd : IsReductive k Hd) {Y : Prestack k}
    {f : Over.mk (nerveMap (localSystemAlgebras X Hd') ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
      Y.obj} (q : Y ⟶ D.LS)
    (A : LocalSystemPoint X ((Spec (.of Hd')).asOver (Spec (.of k)))) :
    ∃ N, IsPointSheaf D.LS
      ((Hom.points q).app _ (f.left.app _ (nerveEquiv.symm ⟨A, trivial⟩))) N :=
  have : Algebra.Smooth k Hd := hGd.1
  (isPerfectArtinStack_localSystems hGd D.isClassifyingStack).exists_isPointSheaf _

/-- **Homotopic maps give the same values.** -/
theorem LanglandsDatum.ComesFrom.of_homotopy {Y : Prestack k} {q q' : D.LS ⟶ Y}
    (h : AreNaturallyEquivalentOver Y.proj (Hom.points q) (Hom.points q')) {W : D.Sheaves} {i : ℤ}
    {x : D.Value W i} (hx : LanglandsDatum.ComesFrom q x) : LanglandsDatum.ComesFrom q' x := by
  obtain ⟨a⟩ := nonempty_hoPull_iso_of_homotopy h
  obtain ⟨N, y, t, rfl⟩ := hx
  refine ⟨N, y ≫ (D.e.map (a.hom.app N))⟦i⟧' , a.inv.app N ≫ t, ?_⟩
  rw [Category.assoc, ← Functor.map_comp, ← D.e.map_comp, Iso.hom_inv_id_app_assoc]

end SatakeTheory.MainEquivalence

end
