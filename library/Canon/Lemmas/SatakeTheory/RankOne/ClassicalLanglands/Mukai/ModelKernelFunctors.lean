import Canon.Lemmas.ClassicalLanglands.Mukai.SchemeCategory
import Canon.Lemmas.ClassicalLanglands.SchemeFamily
import Canon.Lemmas.InfinityCat.KernelTheoryOfFunctors
import Canon.Lemmas.InfinityCat.TransportTensor
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.ModelBaseChange

/-!
# The calculus of kernels in the derived categories of quasi-coherent sheaves

In a family of derived categories of quasi-coherent sheaves over quasi-compact separated schemes,
derived pullback has a right adjoint, and pullback, pushforward, tensor product and unit satisfy
the axioms of a calculus of kernels with base change along flat morphisms, as soon as the fibres
satisfy the Segal conditions, the pullback restricts to the inverse image of K-flat complexes and
the projection formula holds.

## Main results

* `AlgebraicGeometry.Scheme.IsFamilyPullback.exists_isDerivedPushforward`.
* `AlgebraicGeometry.Scheme.isPullback_left`: cartesian squares of quasi-compact separated schemes.
* `AlgebraicGeometry.Scheme.exists_kernelFunctors`: the calculus.
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat CobordismGeneral.Localisation

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open _root_.AlgebraicGeometry.Scheme.Modules SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

variable {S : Scheme.{u}}

/-- Morphisms of quasi-compact separated schemes over the base are quasi-compact and separated. -/
theorem quasiCompact_isSeparated_hom_left {X Y : (quasicompactSeparated S).FullSubcategory}
    (f : X ⟶ Y) : QuasiCompact f.hom.left ∧ IsSeparated f.hom.left := by
  have := X.property.1
  have := X.property.2
  have := Y.property.2
  have : QuasiCompact (f.hom.left ≫ Y.obj.hom) := (Over.w f.hom).symm ▸ X.property.1
  have : IsSeparated (f.hom.left ≫ Y.obj.hom) := (Over.w f.hom).symm ▸ X.property.2
  exact ⟨QuasiCompact.of_comp f.hom.left Y.obj.hom,
    IsSeparated.of_comp f.hom.left Y.obj.hom⟩

/-- A cartesian square of quasi-compact separated schemes over the base is cartesian as a square
of schemes. -/
theorem isPullback_left {W X Z Z' : (quasicompactSeparated S).FullSubcategory} {a : W ⟶ X}
    {b : W ⟶ Z'} {f : X ⟶ Z} {g : Z' ⟶ Z} (h : IsPullback a b f g) :
    IsPullback a.hom.left b.hom.left f.hom.left g.hom.left := by
  have := X.property.1
  have := X.property.2
  obtain ⟨_, _⟩ := quasiCompact_isSeparated_hom_left g
  have e : (pullback.fst f.hom g.hom).left ≫ X.obj.hom = (Limits.pullback f.hom g.hom).hom :=
    Over.w (pullback.fst f.hom g.hom)
  have hp := ((IsPullback.of_hasPullback f.hom g.hom).map (Over.forget S))
  have : QuasiCompact (pullback.fst f.hom g.hom).left :=
    MorphismProperty.of_isPullback hp.flip ‹QuasiCompact g.hom.left›
  have : IsSeparated (pullback.fst f.hom g.hom).left :=
    MorphismProperty.of_isPullback hp.flip ‹IsSeparated g.hom.left›
  let P' : (quasicompactSeparated S).FullSubcategory :=
    ⟨Limits.pullback f.hom g.hom, e ▸ inferInstanceAs (QuasiCompact (_ ≫ X.obj.hom)),
      e ▸ inferInstanceAs (IsSeparated (_ ≫ X.obj.hom))⟩
  let c₁ : P' ⟶ X := ObjectProperty.homMk (pullback.fst f.hom g.hom)
  let c₂ : P' ⟶ Z' := ObjectProperty.homMk (pullback.snd f.hom g.hom)
  have hP : IsPullback c₁ c₂ f g := IsPullback.of_map (quasicompactSeparated S).ι
    (ObjectProperty.hom_ext _ pullback.condition) (IsPullback.of_hasPullback f.hom g.hom)
  exact hp.of_iso ((Over.forget S).mapIso
    ((quasicompactSeparated S).ι.mapIso (h.isoIsPullback _ _ hP)).symm) (Iso.refl _) (Iso.refl _)
      (Iso.refl _)
    (congrArg (fun m : P' ⟶ X => m.hom.left) (h.isoIsPullback_inv_fst _ _ hP)).symm
    (congrArg (fun m : P' ⟶ Z' => m.hom.left) (h.isoIsPullback_inv_snd _ _ hP)).symm
    (by simp) (by simp)

/-- A scheme separated over a separated base is separated. -/
theorem isSeparated_left [S.IsSeparated] (X : Over S) [IsSeparated X.hom] : X.left.IsSeparated :=
  ⟨by rw [terminal.hom_ext (terminal.from X.left) (X.hom ≫ terminal.from S)]; infer_instance⟩

variable {E : SSet.{u + 1}} {q : E ⟶ operatorBase (quasicompactSeparated S)}

/-- The derived category of quasi-coherent sheaves as a quasicategory. -/
abbrev derivedQCat [InnerFibration q] (X : (quasicompactSeparated S).FullSubcategory) :
    SSet.QCat.{u + 1} :=
  ⟨(familyValue q X : SSet.{u + 1}), quasicategory_fibre q _⟩

variable [InnerFibration q]
  (loc : ∀ X : (quasicompactSeparated S).FullSubcategory,
    nerve (isKFlatQuasicoherent X.obj.left).FullSubcategory ⟶ (familyValue q X : SSet.{u + 1}))
  (hloc : ∀ X, IsLocalizationAt (nerveEdges (kFlatQuasiIso X.obj.left)) (loc X))
  (hpull : ∀ {X Y : (quasicompactSeparated S).FullSubcategory} (f : Y ⟶ X)
    (F : (familyValue q X : SSet.{u + 1}) ⟶ familyValue q Y), IsFamilyPullback q f F →
      AreNaturallyEquivalent (loc X ≫ F) (nerveMap (kFlatPullback f.hom.left) ≫ loc Y))

include hloc hpull in
/-- **Derived pullback has a right adjoint.** -/
theorem IsFamilyPullback.exists_isDerivedPushforward [S.IsSeparated] [CompactSpace S]
    {X Y : (quasicompactSeparated S).FullSubcategory} {f : Y ⟶ X}
    {F : derivedQCat (q := q) X ⟶ derivedQCat Y} (hF : IsFamilyPullback q f F.hom) :
    ∃ R : derivedQCat (q := q) Y ⟶ derivedQCat X, Nonempty (InfinityCat.Adjunction F R) := by
  obtain ⟨_, _⟩ := quasiCompact_isSeparated_hom_left f
  have := X.property.2
  have := Y.property.2
  have := X.property.1
  have := Y.property.1
  have : X.obj.left.IsSeparated := isSeparated_left X.obj
  have : Y.obj.left.IsSeparated := isSeparated_left Y.obj
  have : CompactSpace X.obj.left := QuasiCompact.compactSpace_of_compactSpace X.obj.hom
  have : CompactSpace Y.obj.left := QuasiCompact.compactSpace_of_compactSpace Y.obj.hom
  obtain ⟨nX, UX, hUX, hUXc⟩ := exists_finite_affine_cover X.obj.left
  obtain ⟨nY, UY, hUY, hUYc⟩ := exists_finite_affine_cover Y.obj.left
  let hX (i : ULift.{u} (Fin nX)) : IsAffineOpen (UX i.down) := hUX i.down
  let hY (i : ULift.{u} (Fin nY)) : IsAffineOpen (UY i.down) := hUY i.down
  have hXc : ⨆ i : ULift.{u} (Fin nX), UX i.down = ⊤ := Equiv.ulift.iSup_comp.trans hUXc
  have hYc : ⨆ i : ULift.{u} (Fin nY), UY i.down = ⊤ := Equiv.ulift.iSup_comp.trans hUYc
  have hqc := quasiCompact_finsetInf_ι UY hUY
  let lX : nerveQCat (isKFlatQuasicoherent X.obj.left).FullSubcategory ⟶ derivedQCat (q := q) X :=
    ObjectProperty.homMk (loc X)
  let lY : nerveQCat (isKFlatQuasicoherent Y.obj.left).FullSubcategory ⟶ derivedQCat (q := q) Y :=
    ObjectProperty.homMk (loc Y)
  obtain ⟨L, R, hL, -, adj⟩ := exists_derivedAdjunction hY hX hXc hYc f.hom.left UY
    (isAffineOpen_finsetInf_inf_preimage UY f.hom.left hUY) hUYc (locX := lY) (locY := lX)
    (hloc Y) (hloc X)
  have := (derivedQCat (q := q) X).property
  have := (derivedQCat (q := q) Y).property
  have := (nerveQCat (isKFlatQuasicoherent X.obj.left).FullSubcategory).property
  have e : AreNaturallyEquivalent L.hom F.hom :=
    areNaturallyEquivalent_of_natEquiv (natEquiv_of_comp (hloc X) inferInstance
      (natEquiv_of_areNaturallyEquivalent (hL.trans (hpull f F.hom hF).symm)))
  obtain ⟨i⟩ := nonempty_iso_of_areNaturallyEquivalent e
  obtain ⟨adj'⟩ := (Adjunction.nonempty_iff_bicategory L R).1 adj
  exact ⟨R, (Adjunction.nonempty_iff_bicategory F R).2 (adj'.nonempty_of_isoLeft i)⟩

include hloc hpull in
/-- **The calculus of kernels** in the derived categories of quasi-coherent sheaves. -/
theorem exists_kernelFunctors [S.IsSeparated] [CompactSpace S] (hq : IsCoCartesianFibration q)
    (h₀ : ∀ X : (quasicompactSeparated S).FullSubcategory,
      IsEquivalence (toUnit (transportFibre.{u, u + 1} q (op X) 0)))
    (h₂ : ∀ (X : (quasicompactSeparated S).FullSubcategory)
      (G : Fin 2 → (transportFibre.{u, u + 1} q (op X) 2 ⟶ transportFibre.{u, u + 1} q (op X) 1)),
      (∀ i, IsAssociatedFunctor q (transportEdge.{u, u + 1} (𝟙 (op X)) (FinPtd.rho 2 i)) (G i)) →
        IsEquivalence (lift (G 0) (G 1)))
    (h₃ : ∀ (X : (quasicompactSeparated S).FullSubcategory)
      (G : Fin 3 → (transportFibre.{u, u + 1} q (op X) 3 ⟶ transportFibre.{u, u + 1} q (op X) 1)),
      (∀ i, IsAssociatedFunctor q (transportEdge.{u, u + 1} (𝟙 (op X)) (FinPtd.rho 3 i)) (G i)) →
        IsEquivalence (lift (lift (G 0) (G 1)) (G 2)))
    (hproj : ∀ {X Y : (quasicompactSeparated S).FullSubcategory} (f : X ⟶ Y)
      (F : derivedQCat (q := q) Y ⟶ derivedQCat X) (R : derivedQCat (q := q) X ⟶ derivedQCat Y)
      (_ : InfinityCat.Adjunction F R), IsFamilyPullback q f F.hom →
      ∀ (T : (familyValue q X : SSet.{u + 1}) ⊗ (familyValue q X : SSet.{u + 1}) ⟶
          familyValue q X)
        (T' : (familyValue q Y : SSet.{u + 1}) ⊗ (familyValue q Y : SSet.{u + 1}) ⟶
          familyValue q Y), IsFamilyTensor q X T → IsFamilyTensor q Y T' →
        AreNaturallyEquivalent (F.hom ▷ (familyValue q X : SSet.{u + 1}) ≫ T ≫ R.hom)
          ((familyValue q Y : SSet.{u + 1}) ◁ R.hom ≫ T')) :
    ∃ T : KernelFunctors
        (fun (X Y : (quasicompactSeparated S).FullSubcategory) (f : X ⟶ Y) => Flat f.hom.left)
        (fun X : (quasicompactSeparated S).FullSubcategory => (familyValue q X : SSet.{u + 1})),
      (∀ {X Y : (quasicompactSeparated S).FullSubcategory} (f : X ⟶ Y),
          IsFamilyPullback q f (T.pull f) ∧ IsFamilyPushforward q f (T.push f)) ∧
        ∀ X, IsFamilyTensor q X (T.tensor X) ∧ IsTransportUnit.{u, u + 1} q (op X) (T.unit X) := by
  have hF : ∀ {X Y : (quasicompactSeparated S).FullSubcategory} (f : X ⟶ Y),
      ∃ (F : derivedQCat (q := q) Y ⟶ derivedQCat X) (R : derivedQCat (q := q) X ⟶ derivedQCat Y),
        IsFamilyPullback q f F.hom ∧ Nonempty (InfinityCat.Adjunction F R) := fun {X Y} f => by
    obtain ⟨F, hF⟩ := exists_transport.{u, u + 1} hq (Quiver.Hom.op f) (𝟙 (FinPtd.of.{u + 1} 1))
    exact ⟨ObjectProperty.homMk F, ((IsFamilyPullback.exists_isDerivedPushforward loc hloc hpull
      (F := ObjectProperty.homMk F) hF).elim fun R hR => ⟨R, hF, hR⟩)⟩
  choose F R hpb hadj using @hF
  choose T hT using fun X => IsTransportTensor.exists_isTransportTensor.{u, u + 1} hq (h₂ X)
  choose e he using fun X : (quasicompactSeparated S).FullSubcategory =>
    exists_isTransportUnit.{u, u + 1} hq (h₀ X)
  have pullId : ∀ X, AreNaturallyEquivalent (F (𝟙 X)).hom
      (𝟙 (familyValue q X : SSet.{u + 1})) := fun X =>
    IsAssociatedFunctor.areNaturallyEquivalent_edgeMk_id.{u, u + 1} hq (hpb (𝟙 X))
  have pullComp : ∀ {X Y Z : (quasicompactSeparated S).FullSubcategory} (f : X ⟶ Y) (g : Y ⟶ Z),
      AreNaturallyEquivalent ((F g).hom ≫ (F f).hom) (F (f ≫ g)).hom := fun f g =>
    areNaturallyEquivalent_transport_comp.{u, u + 1} hq (op_comp (f := f) (g := g)).symm
      (Category.id_comp _) (hpb g) (hpb f) (hpb (f ≫ g))
  have hD : ∀ X, Quasicategory (familyValue q X : SSet.{u + 1}) := fun X =>
    (derivedQCat (q := q) X).property
  refine ⟨{
    pull := fun f => (F f).hom
    push := fun f => (R f).hom
    tensor := T
    unit := e
    pullId := pullId
    pullComp := pullComp
    pushId := fun X => (hadj (𝟙 X)).some.areNaturallyEquivalent_right_id (pullId X)
    pushComp := fun f g => (hadj g).some.areNaturallyEquivalent_right_comp (hadj f).some
      (hadj (f ≫ g)).some (pullComp f g)
    assoc := fun X => IsTransportTensor.assoc.{u, u + 1} hq (h₃ X) (hT X)
    comm := fun X => IsTransportTensor.comm.{u, u + 1} hq (h₂ X) (hT X)
    leftUnit := fun X => IsTransportTensor.unit_left.{u, u + 1} hq (h₀ X) (hT X) (he X)
    pullTensor := fun {X Y} f => IsTransportTensor.pullback.{u, u + 1} hq (h₂ Y) f.op
      (hT Y) (hT X) (hpb f)
    pullUnit := fun {X Y} f => IsTransportUnit.pullback.{u, u + 1} hq (h₀ X) f.op
      (he Y) (he X) (hpb f)
    projection := fun {X Y} f =>
      hproj f (F f) (R f) (hadj f).some (hpb f) (T X) (T Y) (hT X) (hT Y)
    baseChange := ?_ },
    fun f => ⟨hpb f, (F f).hom, hD _, hD _, hpb f, hadj f⟩, fun X => ⟨hT X, he X⟩⟩
  intro W X Z Z' a b f g h hg
  have H := (isPullback_left h).flip
  obtain ⟨_, _⟩ := quasiCompact_isSeparated_hom_left f
  have : ∀ V : (quasicompactSeparated S).FullSubcategory,
      V.obj.left.IsSeparated ∧ CompactSpace V.obj.left := fun V => by
    have := V.property.1
    have := V.property.2
    exact ⟨isSeparated_left V.obj, QuasiCompact.compactSpace_of_compactSpace V.obj.hom⟩
  obtain ⟨_, _⟩ := this W
  obtain ⟨_, _⟩ := this X
  obtain ⟨_, _⟩ := this Z
  obtain ⟨_, _⟩ := this Z'
  have : Flat g.hom.left := hg
  exact areNaturallyEquivalent_baseChange H (DX := derivedQCat X) (DY := derivedQCat Z)
    (DX' := derivedQCat W) (DY' := derivedQCat Z') (locX := ObjectProperty.homMk (loc X))
    (locY := ObjectProperty.homMk (loc Z)) (locX' := ObjectProperty.homMk (loc W))
    (locY' := ObjectProperty.homMk (loc Z')) (hloc X) (hloc Z) (hloc W) (hloc Z')
    (Lf := F f) (Rf := R f) (Lf' := F b) (Rf' := R b) (Lg := F g) (Lg' := F a)
    (hpull f _ (hpb f)) (hpull b _ (hpb b)) (hpull g _ (hpb g)) (hpull a _ (hpb a))
    (hadj f).some (hadj b).some

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme
