import Canon.LanglandsStatement.RankOne.Transform
import Canon.Lemmas.DerivedGeometry.BaseChange.AffinePushforward
import Canon.Lemmas.DerivedGeometry.BaseChange.FibreProductExtensions
import Canon.Lemmas.DerivedGeometry.UnitSheaf
import Canon.Lemmas.InfinityCat.Operators.TensorUnique
import Canon.Lemmas.InfinityCat.RightAdjointValueRetract
import Canon.Lemmas.InfinityCat.TensorOfUnit
import Canon.Lemmas.SatakeTheory.RankOne.InfinityCat.PrLLimits.ColimitClause

/-!
# Base change for the skyscraper at a point

Let `σ : pt ⟶ Y` be a point whose path replacement is affine over `Y`, and `s` the skyscraper at
`σ`.  For every prestack `D` the pullback of `s` to `Y × D` is, in the homotopy category, the
pushforward of a unit along the slice `D ⟶ Y × D` at `σ`: pushforward along the path replacement
is pointwise, and the replacement of `σ` times `D` has the sheaves of `D`.

## Main results

* `DerivedGeometry.Prestack.trivialFibrations_fst_snd`: the replaced slice over `D`.
* `DerivedGeometry.Prestack.IsSkyscraper.exists_representableBy_prod`: base change.
* `DerivedGeometry.Prestack.exists_isSkyscraper_of_isAffineMorphism`: the skyscraper.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite Limits SSet InfinityCat SatakeTheory.RankOne.InfinityCat

namespace SatakeTheory.RankOne

/-- Values of a right adjoint of `f` give those of a composite of `f` with an equivalence. -/
theorem InfinityCat.nonempty_representableBy_of_comp_equivalence {C D E : SSet.{u}} {f : C ⟶ D}
    {g : D ⟶ E} (hg : InfinityCat.IsEquivalence g) {l : C ⟶ E} (h : f ≫ g = l) {c : C _⦋0⦌}
    {d : D _⦋0⦌}
    (e : ((hoFunctor.map f).toFunctor.op ⋙ yoneda.obj (hoObj d)).RepresentableBy (hoObj c)) :
    Nonempty (((hoFunctor.map l).toFunctor.op ⋙
      yoneda.obj (hoObj (g.app _ d))).RepresentableBy (hoObj c)) := by
  subst h
  have : (hoFunctor.map g).toFunctor.IsEquivalence := InfinityCat.isEquivalence_hoFunctor_map hg
  exact Functor.RepresentableBy.nonempty_of_square (A := 𝟭 _)
    (G' := (hoFunctor.map (f ≫ g)).toFunctor) (B := (hoFunctor.map g).toFunctor)
    (Functor.leftUnitor _ ≪≫ eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp f g))) e

/-- A right adjoint gives values of a right adjoint. -/
theorem InfinityCat.Adjunction.isRightAdjointValueAt {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}
    (adj : InfinityCat.Adjunction F G) (d : D.obj _⦋0⦌) :
    IsRightAdjointValueAt F.hom d (G.hom.app _ d) := by
  have := C.property
  have := D.property
  have := quasicategory_overObjects F.hom d
  refine ⟨adj.counitObject d,
    (isStronglyFinal_iff_isHomTerminal _).1 (adj.isStronglyFinal_counitObject d), ?_⟩
  exact (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv (overObjects.mk_base _ _ _ _)).trans
      (by rw [← SSet.yonedaEquiv_symm_zero, Equiv.apply_symm_apply]))

/-- Objects representing the arrows to isomorphic objects have isomorphic images. -/
theorem InfinityCat.nonempty_iso_map_of_representableBy {C D E : SSet.{u}} {f : C ⟶ D} (g : C ⟶ E)
    {d d' : D _⦋0⦌} (i : hoObj d ≅ hoObj d') {c c' : C _⦋0⦌}
    (e : ((hoFunctor.map f).toFunctor.op ⋙ yoneda.obj (hoObj d)).RepresentableBy (hoObj c))
    (e' : ((hoFunctor.map f).toFunctor.op ⋙ yoneda.obj (hoObj d')).RepresentableBy (hoObj c')) :
    Nonempty (hoObj (g.app _ c) ≅ hoObj (g.app _ c')) :=
  ⟨(hoFunctor.map g).toFunctor.mapIso
    ((e.ofIso (Functor.isoWhiskerLeft _ (yoneda.mapIso i))).uniqueUpToIso e')⟩

end SatakeTheory.RankOne

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

open SatakeTheory.RankOne _root_.DerivedGeometry _root_.DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {Y : Prestack k} (σ : Prestack.point k ⟶ Y) (D : Prestack k)

/-- Units of the sheaves on a prestack are isomorphic. -/
theorem nonempty_iso_of_isTensorOf_nil {k : Type u} [CommRing k] [Algebra ℚ k] {V : Prestack k}
    {o o' : (QCoh V : SSet.{u + 1}) _⦋0⦌} (h : IsTensorOf (qcohProj V) ![] o.1)
    (h' : IsTensorOf (qcohProj V) ![] o'.1) : Nonempty (hoObj o ≅ hoObj o') := by
  have := quasicategory_dgAlgebra k
  let C : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨_, qcohProj V, isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) V⟩
  have := Operators.isEquivalence_underlyingToColours C
  obtain ⟨e⟩ := Operators.nonempty_iso_of_isTensorOf (C := C) h h'
    (Operators.underlyingColour (C := C) o).2 (Operators.underlyingColour (C := C) o').2
  exact ⟨(Operators.underlyingToColours C).preimageIso e⟩

/-- The paths to a point, times `D`, are trivially fibred over `D`. -/
theorem trivialFibrations_fst_snd :
    (MorphismProperty.monomorphisms SSet.{u + 1}).rlp
      (Hom.points (fibreProduct.fst (Prestack.prod.fst Y D) σ ≫ Prestack.prod.snd Y D)) := by
  have h₁ : IsPullback (Hom.points (Prestack.prod.fst Y D)) (Hom.points (Prestack.prod.snd Y D))
    Y.proj D.proj :=
    IsPullback.of_hasPullback Y.proj D.proj
  have h := (isPullback_points_toPathReplacement (Prestack.prod.fst Y D) σ).paste_vert h₁
  rw [Hom.points_proj] at h
  refine MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u + 1}).rlp)
    h ?_
  rw [show (pathReplacement σ).proj = Hom.points (fibreProduct.snd (𝟙 Y) σ) ≫
    (Prestack.point k).proj from
    (Hom.points_proj _).symm]
  exact MorphismProperty.comp_mem _ _ _
    (InfinityCat.pathFibreProduct.trivialFibrations_snd_id σ.hom Y.property)
    (MorphismProperty.rlp_of_isIso _ (𝟙 _))

/-- A map of prestacks that is a trivial fibration on points gives an equivalence of sheaves. -/
theorem isEquivalence_underlyingPullback_of_rlp [Algebra ℚ k] [InnerFibration (moduleFamilyProj k)]
    [Quasicategory (moduleFamily k)] {U V : Prestack k} (f : U ⟶ V)
    (hf : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp (Hom.points f)) :
    InfinityCat.IsEquivalence (underlyingPullback f) := by
  refine isEquivalence_underlying_pullback_of_fibrewise f fun A =>
    HigherCat.isWeakEquivalence_of_rlp_monomorphisms
      (MorphismProperty.of_isPullback
        (f := pullback.fst V.proj (SSet.const (X := Δ[0]) A))
        (f' := pullback.fst U.proj (SSet.const (X := Δ[0]) A)) ?_ hf)
  refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ _).symm
    (IsPullback.of_hasPullback V.proj (SSet.const A))
  convert IsPullback.of_hasPullback U.proj (SSet.const (X := Δ[0]) A) using 1
  · exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  · exact Hom.points_proj f

/-- The slice of `Y × D` at `σ` factors through the fibre product with `σ`, by a section of the
projection to `D`. -/
theorem exists_slice :
    ∃ j : D ⟶ Prestack.fibreProduct (Prestack.prod.fst Y D) σ,
      j ≫ fibreProduct.fst (Prestack.prod.fst Y D) σ = Prestack.prod.lift (toPoint D ≫ σ) (𝟙 D) ∧
        j ≫ fibreProduct.fst (Prestack.prod.fst Y D) σ ≫ Prestack.prod.snd Y D = 𝟙 D := by
  have h : (Prestack.prod.lift (toPoint D ≫ σ) (𝟙 D)).hom ≫ (Prestack.prod.fst Y D).hom =
    (toPoint D).hom ≫ σ.hom :=
    Over.OverMorphism.ext (pullback.lift_fst _ _ _)
  let j : D ⟶ Prestack.fibreProduct (Prestack.prod.fst Y D) σ :=
    ObjectProperty.homMk (InfinityCat.pathFibreProduct.lift
      (Prestack.prod.lift (toPoint D ≫ σ) (𝟙 D)).hom (toPoint D).hom h)
  have hj : j ≫ fibreProduct.fst (Prestack.prod.fst Y D) σ =
    Prestack.prod.lift (toPoint D ≫ σ) (𝟙 D) :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext ((pullback.lift_fst_assoc _ _ _ _).trans
      (pullback.lift_fst _ _ _)))
  refine ⟨j, hj, ?_⟩
  rw [reassoc_of% hj]
  exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.lift_snd _ _ _))

variable {σ} {D}

/-- Values along `f` give values along a composite with a map whose pullback is an equivalence. -/
theorem nonempty_representableBy_of_comp [Algebra ℚ k] {W U V : Prestack k} {j : W ⟶ U}
    {f : U ⟶ V} {l : W ⟶ V} (h : j ≫ f = l)
    (hj : InfinityCat.IsEquivalence (underlyingPullback j))
    {w : (QCoh V : SSet.{u + 1}) _⦋0⦌} {v : (QCoh U : SSet.{u + 1}) _⦋0⦌}
    (e : ((hoFunctor.map (underlyingPullback f)).toFunctor.op ⋙
      yoneda.obj (hoObj v)).RepresentableBy (hoObj w)) :
    Nonempty (((hoFunctor.map (underlyingPullback l)).toFunctor.op ⋙
      yoneda.obj (hoObj ((underlyingPullback j).app _ v))).RepresentableBy (hoObj w)) := by
  exact nonempty_representableBy_of_comp_equivalence hj
    (by rw [← underlyingPullback_comp, h]) e

/-- A section of a map with an equivalence of sheaves gives one. -/
theorem isEquivalence_underlyingPullback_of_retraction [Algebra ℚ k] {W U : Prestack k}
    [Quasicategory (QCoh W : SSet.{u + 1})] {j : W ⟶ U} {r : U ⟶ W} (h : j ≫ r = 𝟙 W)
    (hr : InfinityCat.IsEquivalence (underlyingPullback r)) :
    InfinityCat.IsEquivalence (underlyingPullback j) := by
  refine InfinityCat.IsEquivalence.of_comp_left hr ?_
  rw [← underlyingPullback_comp, h, underlyingPullback_id]
  exact InfinityCat.isEquivalence_of_isIso _

/-- Pushforward along an affine path replacement and its pullback along any map. -/
theorem exists_representableBy_pathReplacement {k : Type u} [Field k] [CharZero k]
    {X Y Y' : Prestack k} (f : X ⟶ Y) (g : Y' ⟶ Y)
    (haff : IsAffineMorphism (dgPointsMap (pathReplacement.proj f)))
    (v : (QCoh (pathReplacement f) : SSet.{u + 1}) _⦋0⦌) :
    ∃ w : (QCoh Y : SSet.{u + 1}) _⦋0⦌,
      Nonempty (((hoFunctor.map (underlyingPullback (pathReplacement.proj f))).toFunctor.op ⋙
        yoneda.obj (hoObj v)).RepresentableBy (hoObj w)) ∧
      Nonempty (((hoFunctor.map (underlyingPullback (fibreProduct.fst g f))).toFunctor.op ⋙
        yoneda.obj (hoObj ((underlyingPullback
          (fibreProduct.toPathReplacement g f)).app _ v))).RepresentableBy
            (hoObj ((underlyingPullback g).app _ w))) := by
  have := quasicategory_dgAlgebra k
  have hM := isCoCartesianFamily_moduleFamilyProj k
  have hC : ∀ V : Prestack k, Quasicategory (QCoh V : SSet.{u + 1}) := fun V => by
    have := (isSymmetricMonoidal_qcohProj hM V).isCoCartesianFibration.1
    exact quasicategory_fibre (qcohProj V) _
  obtain ⟨G, adj, -, hP, -⟩ := exists_affinePushforward (pathReplacement.proj f)
    (pathReplacement.leftFibrations_dgPoints f) haff (hC Y) (hC _)
  have hQ : underlyingPullback (pathReplacement.proj f) ≫
      underlyingPullback (fibreProduct.toPathReplacement g f) =
        underlyingPullback g ≫ underlyingPullback (fibreProduct.fst g f) := by
    rw [← underlyingPullback_comp, ← underlyingPullback_comp,
      fibreProduct.toPathReplacement_proj]
  let c := adj.counitObject v
  have hcb : (overObjects.base (underlyingPullback (pathReplacement.proj f)) v).app _ c =
      G.hom.app _ v :=
    (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (overObjects.mk_base _ _ _ _)).trans
        (by rw [← SSet.yonedaEquiv_symm_zero, Equiv.apply_symm_apply]))
  have := hC Y
  have := hC (pathReplacement f)
  have := hC Y'
  have := hC (Prestack.fibreProduct g f)
  have hπ : IsRightAdjointValueAt (underlyingPullback (pathReplacement.proj f)) v (G.hom.app _ v) :=
    adj.isRightAdjointValueAt v
  have := quasicategory_overObjects (underlyingPullback (fibreProduct.fst g f))
    ((underlyingPullback (fibreProduct.toPathReplacement g f)).app _ v)
  let c' := (overObjects.mapSquare (underlyingPullback g)
    (underlyingPullback (fibreProduct.toPathReplacement g f)) hQ rfl).app _ c
  have hφ : IsRightAdjointValueAt (underlyingPullback (fibreProduct.fst g f))
      ((underlyingPullback (fibreProduct.toPathReplacement g f)).app _ v)
      ((underlyingPullback g).app _ (G.hom.app _ v)) := by
    refine ⟨c', (isStronglyFinal_iff_isHomTerminal c').1
      (isStronglyFinal_mapSquare_toPathReplacement f g hM.1
        (hM.1.of_isPullback isPullback_moduleOneProj) hP adj hQ v), ?_⟩
    rw [← NatTrans.comp_app_apply, overObjects.mapSquare, overObjects.mk_base,
      NatTrans.comp_app_apply, hcb]
  exact ⟨G.hom.app _ v, hπ.nonempty_representableBy, hφ.nonempty_representableBy⟩

/-- **Base change for a skyscraper**: if the path replacement of `σ` is affine over `Y`, the
pullback of the skyscraper to `Y × D` represents the arrows from pullbacks along the slice at `σ`
to a unit. -/
theorem IsSkyscraper.exists_representableBy_prod {k : Type u} [Field k] [CharZero k]
    {Y : Prestack k} {σ : Prestack.point k ⟶ Y}
    (haff : IsAffineMorphism (dgPointsMap (pathReplacement.proj σ)))
    {s : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (hs : IsSkyscraper σ s) (D : Prestack k) :
    ∃ o : (QCoh D : SSet.{u + 1}) _⦋0⦌, IsTensorOf (qcohProj D) ![] o.1 ∧
      Nonempty (((hoFunctor.map (underlyingPullback (Prestack.prod.lift (toPoint D ≫ σ)
        (𝟙 D)))).toFunctor.op ⋙ yoneda.obj (hoObj o)).RepresentableBy
          (hoObj ((underlyingPullback (Prestack.prod.fst Y D)).app _ s))) := by
  have := quasicategory_dgAlgebra k
  have hM := isCoCartesianFamily_moduleFamilyProj k
  have := hM.1.1
  have := quasicategory_moduleFamily k
  have hC : ∀ V : Prestack k, Quasicategory (QCoh V : SSet.{u + 1}) := fun V => by
    have := (isSymmetricMonoidal_qcohProj hM V).isCoCartesianFibration.1
    exact quasicategory_fibre (qcohProj V) _
  let v := structureSheaf (pathReplacement σ)
  have hv : IsTensorOf (qcohProj (pathReplacement σ)) ![] v.1 :=
    (congrArg (fun w => IsTensorOf (qcohProj (pathReplacement σ)) w _)
      (funext fun i => i.elim0)).mp
      ((isUnitVertex_structureSheaf (pathReplacement σ)).isTensorOf_const
        (isSymmetricMonoidal_qcohProj hM _).isCoCartesianFibration 0)
  have hmap : ∀ {U V : Prestack k} (l : U ⟶ V) {o : (QCoh V : SSet.{u + 1}) _⦋0⦌},
      IsTensorOf (qcohProj V) ![] o.1 →
        IsTensorOf (qcohProj U) ![] ((underlyingPullback l).app _ o).1 := fun l _ ho =>
    (congrArg (fun w => IsTensorOf (qcohProj _) w _) (funext fun i => i.elim0)).mp
      (ho.map (isSymMonFunctor_pullback hM l))
  obtain ⟨w, ⟨eπ⟩, ⟨eφ⟩⟩ := exists_representableBy_pathReplacement σ (Prestack.prod.fst Y D) haff v
  obtain ⟨o₁, ho₁, hso⟩ := hs
  have := hC Y
  have := hC (Prestack.point k)
  have := hC D
  obtain ⟨es⟩ := hso.nonempty_representableBy
  obtain ⟨e₁⟩ := nonempty_representableBy_of_comp (pathReplacement.incl_proj σ)
    (pathReplacement.isEquivalence_underlyingPullback_incl σ) eπ
  obtain ⟨i⟩ := nonempty_iso_of_isTensorOf_nil (hmap _ hv) ho₁
  obtain ⟨iw⟩ := nonempty_iso_map_of_representableBy (underlyingPullback (Prestack.prod.fst Y D)) i
    e₁ es
  obtain ⟨j, hjφ, hjr⟩ := exists_slice σ D
  have hr : InfinityCat.IsEquivalence
      (underlyingPullback (fibreProduct.fst (Prestack.prod.fst Y D) σ ≫ Prestack.prod.snd Y D)) :=
    isEquivalence_underlyingPullback_of_rlp (fibreProduct.fst (Prestack.prod.fst Y D) σ ≫
      Prestack.prod.snd Y D)
      (trivialFibrations_fst_snd σ D)
  have hj : InfinityCat.IsEquivalence (underlyingPullback j) :=
    isEquivalence_underlyingPullback_of_retraction hjr hr
  obtain ⟨e₂⟩ := nonempty_representableBy_of_comp hjφ hj eφ
  exact ⟨_, hmap j (hmap _ hv), ⟨e₂.ofIsoObj iw.symm⟩⟩

/-- A point with affine path replacement has a skyscraper. -/
theorem exists_isSkyscraper_of_isAffineMorphism {k : Type u} [Field k] [CharZero k]
    {Y : Prestack k} {σ : Prestack.point k ⟶ Y}
    (haff : IsAffineMorphism (dgPointsMap (pathReplacement.proj σ))) :
    ∃ s, IsSkyscraper σ s := by
  have := quasicategory_dgAlgebra k
  have hM := isCoCartesianFamily_moduleFamilyProj k
  have := hM.1.1
  have := quasicategory_moduleFamily k
  have hC : ∀ V : Prestack k, Quasicategory (QCoh V : SSet.{u + 1}) := fun V => by
    have := (isSymmetricMonoidal_qcohProj hM V).isCoCartesianFibration.1
    exact quasicategory_fibre (qcohProj V) _
  obtain ⟨G, adj, -⟩ := exists_affinePushforward (pathReplacement.proj σ)
    (pathReplacement.leftFibrations_dgPoints σ) haff (hC Y) (hC _)
  obtain ⟨G', ⟨adj'⟩, -⟩ := exists_rightAdjoint_isEquivalence
    (C := (⟨_, hC (pathReplacement σ)⟩ : SSet.QCat.{u + 1})) (D := ⟨_, hC (Prestack.point k)⟩)
    (F := ObjectProperty.homMk (underlyingPullback (pathReplacement.incl σ)))
    (pathReplacement.isEquivalence_underlyingPullback_incl σ)
  obtain ⟨adjσ⟩ := Adjunction.nonempty_comp adj adj'
  have hσ : underlyingPullback (pathReplacement.proj σ) ≫
      underlyingPullback (pathReplacement.incl σ) = underlyingPullback σ := by
    rw [← underlyingPullback_comp, pathReplacement.incl_proj]
  have ho : IsTensorOf (qcohProj (Prestack.point k)) ![] (structureSheaf (Prestack.point k)).1 :=
    (congrArg (fun w => IsTensorOf (qcohProj (Prestack.point k)) w _) (funext fun i => i.elim0)).mp
      ((isUnitVertex_structureSheaf_point k).isTensorOf_const
        (isSymmetricMonoidal_qcohProj hM _).isCoCartesianFibration 0)
  refine ⟨(G' ≫ G).hom.app _ (structureSheaf (Prestack.point k)), structureSheaf (Prestack.point k),
    ho, ?_⟩
  rw [← hσ]
  exact adjσ.isRightAdjointValueAt (structureSheaf (Prestack.point k))

end SatakeTheory.RankOne.DerivedGeometry.Prestack

end
