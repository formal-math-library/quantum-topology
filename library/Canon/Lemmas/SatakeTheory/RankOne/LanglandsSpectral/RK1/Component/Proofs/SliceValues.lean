import Canon.Lemmas.LanglandsSpectral.RK1.Component.RepresentedTwist
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Component.Proofs.PointTriangle
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.ProductUnit
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.AffineDiagonalPoints
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.SkyscraperExists

/-!
# Values of a kernel functor at pushforwards along slices

Pulled back to `W × A`, the sheaf pushed forward to `U × O` from `O` at a point `σ` of `U` is the
value at the unit of a right adjoint of pullback along the slice at `σ`, and likewise for a
skyscraper.  So a kernel functor takes such a sheaf to the pushforward of the restriction of the
kernel to the slice.

See more: Ben-Zvi, Francis and Nadler, Proposition 3.10.

## Main results

* `LanglandsSpectral.RankOne.exists_representableBy_prod_unitSheaf`
* `LanglandsSpectral.RankOne.nonempty_kernel_value_iso`
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
  InfinityCat.Operators InfinityFoundations DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne

open SatakeTheory.RankOne

attribute [local instance] DivisionRing.toRatAlgebra RK1.quasicategory_hoSheaves

/-- The homotopy category sees a functor through its values. -/
theorem hoFunctor_map_obj_hoObj {C D : SSet.{u}} (F : C ⟶ D) (x : C _⦋0⦌) :
    (hoFunctor.map F).toFunctor.obj (hoObj x) = hoObj (F.app (op ⦋0⦌) x) :=
  rfl

variable {k : Type u} [Field k] [CharZero k]

/-- The pullback to `Y × A` of an object that is the value at the unit of a right adjoint of
pullback along a point is one for the slice at the point. -/
theorem exists_representableBy_prod_unitSheaf {Y : Prestack k}
    (hY : HasAffineDiagonal Y.proj) (hYp : InfinityCat.IsPresentable.{u} (QCoh Y : SSet.{u + 1}))
    {σ : Prestack.point k ⟶ Y} {x : hoFunctor.obj (QCoh Y : SSet.{u + 1})}
    (e : ((hoPullback σ).op ⋙ yoneda.obj (unitSheaf (Prestack.point k))).RepresentableBy x)
    (A : Prestack k) :
    Nonempty (((hoPullback (prod.lift (toPoint A ≫ σ) (𝟙 A))).op ⋙
      yoneda.obj (unitSheaf A)).RepresentableBy ((hoPullback (prod.fst Y A)).obj x)) := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨s, hs⟩ := exists_isSkyscraper_of_presentable hYp σ
  have hunit : ∀ Z : Prestack k, IsTensorOf (qcohProj Z) ![] (structureSheaf Z).1 := fun Z =>
    (congrArg (fun v => IsTensorOf (qcohProj Z) v _) (funext fun i => i.elim0)).mp
      ((isUnitVertex_structureSheaf Z).isTensorOf_const
        (isSymmetricMonoidal_qcohProj hm Z).isCoCartesianFibration 0)
  obtain ⟨o, ho, ⟨er⟩⟩ := hs.exists_representableBy_prod
    (isAffineMorphism_pathReplacement_proj_point hY σ) A
  obtain ⟨o₁, ho₁, hso⟩ := hs
  obtain ⟨es⟩ := hso.nonempty_representableBy
  obtain ⟨i⟩ := nonempty_iso_of_isTensorOf_nil ho₁ (hunit _)
  obtain ⟨i'⟩ := nonempty_iso_of_isTensorOf_nil ho (hunit A)
  let ex := (es.ofIso (Functor.isoWhiskerLeft _ (yoneda.mapIso i))).uniqueUpToIso e
  exact ⟨(er.ofIso (Functor.isoWhiskerLeft _ (yoneda.mapIso i'))).ofIsoObj
    ((hoPullback (prod.fst Y A)).mapIso ex.symm ≪≫
      eqToIso (hoFunctor_map_obj_hoObj (underlyingPullback (prod.fst Y A)) s))⟩

/-- A representation on sheaves is one on monoidal homotopy categories. -/
theorem nonempty_representableBy_colours [Quasicategory (DGAlgebra k)]
    (hm : IsCoCartesianFamily (moduleFamilyProj k)) {X Y : Prestack k} (f : X ⟶ Y)
    {x : hoFunctor.obj (QCoh Y : SSet.{u + 1})}
    (e : ((hoPullback f).op ⋙ yoneda.obj (unitSheaf X)).RepresentableBy x) :
    Nonempty (((pullbackColourMap hm f).op ⋙
      yoneda.obj (𝟙_ (ColoursQCoh hm X))).RepresentableBy ((hoToColours hm Y).obj x)) := by
  let LX : hoFunctor.obj (QCoh X : SSet.{u + 1}) ⥤ ColoursQCoh hm X := hoToColours hm X
  let LY : hoFunctor.obj (QCoh Y : SSet.{u + 1}) ⥤ ColoursQCoh hm Y := hoToColours hm Y
  have : LX.IsEquivalence := isEquivalence_underlyingToColours _
  have : LY.IsEquivalence := isEquivalence_underlyingToColours _
  obtain ⟨uX⟩ := nonempty_objColour_structureSheaf_iso hm X
  obtain ⟨e'⟩ := Functor.RepresentableBy.nonempty_of_square (A := LY) (B := LX)
    (G' := pullbackColourMap hm f)
    (underlyingToColoursIso (C := qcohMonoidal hm Y) (D := qcohMonoidal hm X)
      (isSymMonFunctor_pullback hm f)) e
  exact ⟨e'.ofIso (Functor.isoWhiskerLeft _ (yoneda.mapIso uX))⟩

/-- Pullback along an identity is the identity on monoidal homotopy categories. -/
theorem nonempty_pullbackColourMap_id_iso [Quasicategory (DGAlgebra k)]
    (hm : IsCoCartesianFamily (moduleFamilyProj k)) (X : Prestack k) :
    Nonempty (pullbackColourMap hm (𝟙 X) ≅ 𝟭 (ColoursQCoh hm X)) := by
  let L : hoFunctor.obj (QCoh X : SSet.{u + 1}) ⥤ ColoursQCoh hm X := hoToColours hm X
  have : L.IsEquivalence := isEquivalence_underlyingToColours _
  let i : L ⋙ pullbackColourMap hm (𝟙 X) ≅ L :=
    underlyingToColoursIso (C := qcohMonoidal hm X) (D := qcohMonoidal hm X)
      (isSymMonFunctor_pullback hm (𝟙 X)) ≪≫
      eqToIso (by
        change hoPullback (𝟙 X) ⋙ L = L
        simp [hoPullback, underlyingPullback_id, hoFunctor.map_id]
        rfl)
  exact ⟨(Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight L.asEquivalence.counitIso.symm (pullbackColourMap hm (𝟙 X)) ≪≫
      Functor.isoWhiskerLeft L.asEquivalence.inverse i ≪≫ L.asEquivalence.counitIso⟩

/-- **The value of a kernel functor** is the pushforward of the tensor product with the kernel. -/
theorem nonempty_kernel_value_iso [Quasicategory (DGAlgebra k)]
    (hm : IsCoCartesianFamily (moduleFamilyProj k)) {W A : Prestack k}
    {S : underlyingQCat (qcohMonoidal hm (Prestack.prod W A)) ⟶ underlyingQCat (qcohMonoidal hm A)}
    (adjS : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hm A)
      (D := qcohMonoidal hm (Prestack.prod W A)) (isSymMonFunctor_pullback hm (prod.snd W A))) S)
    {T : (QCoh (Prestack.prod W A) : SSet.{u + 1}) ⊗ (QCoh (Prestack.prod W A) : SSet.{u + 1}) ⟶
      (QCoh (Prestack.prod W A) : SSet.{u + 1})} (hT :
      (qcohMonoidal hm (Prestack.prod W A)).IsTensorProduct T)
    (K : (QCoh (Prestack.prod W A) : SSet.{u + 1}) _⦋0⦌) :
    ∃ (Γ : ColoursQCoh hm (Prestack.prod W A) ⥤ ColoursQCoh hm A)
      (_ : pullbackColourMap hm (prod.snd W A) ⊣ Γ),
      ∀ x : hoFunctor.obj (QCoh W : SSet.{u + 1}),
        Nonempty ((hoToColours hm A).obj ((hoFunctor.map (underlyingPullback (prod.fst W A) ≫
            (lift (𝟙 _) (SSet.const K) ≫ T) ≫ S.hom)).toFunctor.obj x) ≅
          Γ.obj ((hoToColours hm (Prestack.prod W A)).obj ((hoPullback (prod.fst W A)).obj x) ⊗
            (hoToColours hm (Prestack.prod W A)).obj (hoObj K))) := by
  obtain ⟨Γ, adjΓ, hΓ⟩ := RK1.exists_colourAdjunction (C := qcohMonoidal hm A)
    (D := qcohMonoidal hm (Prestack.prod W A)) (isSymMonFunctor_pullback hm (prod.snd W A)) adjS
  refine ⟨Γ, adjΓ, fun x => ?_⟩
  obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective x
  let y := (underlyingPullback (prod.fst W A)).app (op ⦋0⦌) x
  obtain ⟨i⟩ := nonempty_tensor_objColour_iso (C := qcohMonoidal hm (Prestack.prod W A))
    (K := underlyingSSet (qcohMonoidal hm (Prestack.prod W A))) hT (𝟙 _) (SSet.const K) y
  obtain ⟨j⟩ := hΓ ((lift (𝟙 _) (SSet.const K) ≫ T).app _ y)
  refine ⟨eqToIso (congrArg (hoToColours hm A).obj (hoFunctor_map_obj_hoObj
      (underlyingPullback (prod.fst W A) ≫ (lift (𝟙 _) (SSet.const K) ≫ T) ≫ S.hom) x)) ≪≫ ?_⟩
  exact (Γ.mapIso i ≪≫ j).symm ≪≫ Γ.mapIso (eqToIso (congrArg₂ (fun a b =>
    (hoToColours hm (Prestack.prod W A)).obj a ⊗ (hoToColours hm (Prestack.prod W A)).obj b)
      (hoFunctor_map_obj_hoObj (underlyingPullback (prod.fst W A)) x).symm
      (congrArg hoObj (InfinityCat.const_app_vertex K y))))

end SatakeTheory.RankOne.LanglandsSpectral.RankOne

end
