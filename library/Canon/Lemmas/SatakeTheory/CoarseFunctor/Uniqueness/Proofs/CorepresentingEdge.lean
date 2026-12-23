import Canon.Lemmas.InfinityCat.FinalObjectsBijective
import Canon.Lemmas.InfinityCat.FreeSections.Reflection
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.Seesaw
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.CorepresentedLinear

/-!
# The structure sheaf corepresents the coefficient

Let a functor from half-twisted crystals to complexes be corepresented by an object `A`, and let it
be the global sections of the values of a functor `c` to sheaves on a prestack.  Then maps out of
`A` are the maps out of the structure sheaf to the values of `c`: both are the points of the
complexes.  So there is an arrow from the structure sheaf to `c A` through which every arrow from
the structure sheaf to a value of `c` factors in one way.

## Main results

* `SatakeTheory.CoarseFunctor.exists_bijective_of_isRightAdjointOn`: values of a right adjoint in the
  homotopy category.
* `SatakeTheory.CoarseFunctor.exists_corepresentingEdge`: the arrow.
-/

noncomputable section

universe w u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat
  DerivedGeometry ClassicalLanglands LanglandsStatement DerivedGeometry.Prestack
open InfinityCat.SegalFibration (mapHo homotopyHo mapHo_comp)
open InfinityCat.FreeSections (mapHo_id)
open SSet.Truncated (HomotopyCategory)

namespace SatakeTheory.CoarseFunctor

section Categories

variable {C D P M N : Type*} [Category* C] [Category* D] [Category* P] [Category* M] [Category* N]

/-- If `R` gives the values of a right adjoint of `Ψ`, and those of a right adjoint of `π` at the
values of `T`, then `Ψ z` corepresents the maps from `π z` to values of `T`. -/
theorem exists_corepresentingArrow {Ψ : C ⥤ P} {π : C ⥤ D} {R : P ⥤ C} {T : P ⥤ D}
    (ε : R ⋙ π ⟶ T) (δ : R ⋙ Ψ ⟶ 𝟭 P)
    (hε : ∀ v x, Function.Bijective fun h : v ⟶ R.obj x => π.map h ≫ ε.app x)
    (hδ : ∀ v x, Function.Bijective fun h : v ⟶ R.obj x => Ψ.map h ≫ δ.app x) (z : C) :
    ∃ u : π.obj z ⟶ T.obj (Ψ.obj z), ∀ y, Function.Bijective fun g : Ψ.obj z ⟶ y =>
      u ≫ T.map g := by
  obtain ⟨η, hη⟩ := (hδ z (Ψ.obj z)).2 (𝟙 _)
  refine ⟨π.map η ≫ ε.app (Ψ.obj z), fun y => ?_⟩
  have h : Function.Bijective fun g : Ψ.obj z ⟶ y => η ≫ R.map g := by
    refine (Function.Bijective.of_comp_iff' (hδ z y) _).1 ?_
    convert Function.bijective_id using 1
    funext g
    have := δ.naturality g
    dsimp at this hη ⊢
    rw [Functor.map_comp, Category.assoc, this, ← Category.assoc, hη, Category.id_comp]
  convert (hε z y).comp h using 1
  funext g
  have := ε.naturality g
  dsimp at this ⊢
  rw [Functor.map_comp, Category.assoc, Category.assoc, this]

/-- Corepresenting arrows pass to isomorphic objects and across equivalences. -/
theorem bijective_corepresentingArrow_of_iso {T : P ⥤ D} {I : P ⥤ M} {J : D ⥤ N} {F : M ⥤ N}
    [I.IsEquivalence] [J.Full] [J.Faithful] (θ : I ⋙ F ≅ T ⋙ J) {o o' : D} (e : o' ≅ o) {a a' : P}
    (e' : a ≅ a') {u : o ⟶ T.obj a} (hu : ∀ y, Function.Bijective fun g : a ⟶ y => u ≫ T.map g)
    (y : M) : Function.Bijective fun g : I.obj a' ⟶ y =>
      (J.map (e.hom ≫ u ≫ T.map e'.hom) ≫ θ.inv.app a') ≫ F.map g := by
  let r : I.obj (I.objPreimage y) ≅ y := I.objObjPreimageIso y
  have h₁ : Function.Bijective fun g : a' ⟶ I.objPreimage y =>
      J.map (e.hom ≫ u ≫ T.map (e'.hom ≫ g)) ≫ θ.inv.app _ ≫ F.map r.hom :=
    ((θ.symm.app _) ≪≫ F.mapIso r).homToEquiv.bijective.comp
      (((Functor.FullyFaithful.ofFullyFaithful J).map_bijective _ _).comp
        (e.symm.homFromEquiv.bijective.comp ((hu _).comp e'.symm.homFromEquiv.bijective)))
  have h₂ : Function.Bijective fun g : a' ⟶ I.objPreimage y => I.map g ≫ r.hom :=
    r.homToEquiv.bijective.comp ((Functor.FullyFaithful.ofFullyFaithful I).map_bijective _ _)
  refine (Function.Bijective.of_comp_iff _ h₂).1 ?_
  convert h₁ using 1
  funext g
  have := θ.inv.naturality g
  dsimp at this ⊢
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% this]

end Categories

/-- **Values of a right adjoint** are values of one in the homotopy category, naturally. -/
theorem exists_bijective_of_isRightAdjointOn {C D Z : SSet.{w}} [Quasicategory C] [Quasicategory D]
    {π : C ⟶ D} {T : Z ⟶ D} {R : Z ⟶ C} (h : IsRightAdjointOn π T R) :
    ∃ ε : mapHo R ⋙ mapHo π ⟶ mapHo T, ∀ v z, Function.Bijective fun g : v ⟶ (mapHo R).obj z =>
      (mapHo π).map g ≫ ε.app z := by
  obtain ⟨ε, ε₀, ε₁, hε⟩ := h
  refine ⟨eqToHom (mapHo_comp R π).symm ≫ homotopyHo ε ε₀ ε₁, fun v z => ?_⟩
  obtain ⟨v, rfl⟩ := HomotopyCategory.mk_surjective v
  obtain ⟨z, rfl⟩ := HomotopyCategory.mk_surjective z
  obtain ⟨p, hp, hbase, hhom⟩ := hε z
  have := quasicategory_overObjects π (T.app _ z)
  have hfin := (isStronglyFinal_iff_isHomTerminal p).2 hp
  let e : Edge (π.app _ (R.app _ z)) (T.app _ z) := MapEdge.component ε ε₀ ε₁ z
  have hpe : p = SSet.yonedaEquiv (overObjects.pointOfEdge e) := by
    refine overObjects.eq_yonedaEquiv_pointOfEdge e hbase ?_
    rw [hhom, lift_whiskerRight_assoc, const_comp]
    refine Eq.trans ?_ (Equiv.symm_apply_apply _ _).symm
    exact congrArg (fun w => lift (SSet.const w) (𝟙 Δ[1]) ≫ ε)
      (InitialVertex.const_app_zero z _)
  rw [hpe] at hfin
  have key : (eqToHom (mapHo_comp R π).symm ≫ homotopyHo ε ε₀ ε₁).app (HomotopyCategory.mk z) =
      HomotopyCategory.homMk e.toTruncated := by
    rw [NatTrans.comp_app, eqToHom_app]
    exact Category.id_comp _
  rw [key]
  exact overObjects.bijective_map_comp_of_isStronglyFinal hfin v

variable {k : Type u} [Field k] [CharZero k]

/-- A sheaf of class one is the pullback of the complex of rank one. -/
theorem nonempty_iso_of_sheafClass_eq_one {Z : Prestack k} {O : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
    (hO : sheafClass O = 1) :
    Nonempty (hoObj O ≅ (mapHo (underlyingPullback (toPoint Z))).obj
      (hoObj (structureSheaf (point k)))) := by
  have hz : (underlyingPullback (toPoint Z)).app _ (structureSheaf (point k)) =
      structureSheaf Z := Subtype.ext (pullback_structureSheaf (toPoint Z))
  obtain ⟨o⟩ := sheafClass_eq_iff.1 (hO.trans (sheafClass_structureSheaf Z).symm)
  exact ⟨o ≪≫ eqToIso (congrArg hoObj hz.symm)⟩

variable {X : ClassicalPrestack k} {L : StackLine X} {A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌}
  {Ψ : (QCoh (point k) : SSet.{u + 1}) ⟶ halfTwisted L}
  (hΨ : IsTensorWith A.1 (underlyingPullback (toPoint (squareRootGerbe L).deRham))
    (Ψ ≫ (halfTwisted L).ι))

include hΨ

/-- The tensor product of `A` with the complex of rank one is `A`. -/
theorem nonempty_iso_of_isTensorWith :
    Nonempty ((mapHo Ψ).obj (hoObj (structureSheaf (point k))) ≅ hoObj A) := by
  have := quasicategory_qcoh (squareRootGerbe L).deRham
  have : Quasicategory (halfTwisted L : SSet.{u + 1}) := quasicategory_fullSubcomplex _
  obtain ⟨e, he⟩ := exists_invertibleEdge_of_isTensorWith hΨ
  let a := Ψ.app _ (structureSheaf (point k))
  let e' : (halfTwisted L : SSet.{u + 1}) _⦋1⦌ := ⟨e.edge, mem_fullSubcomplex_of_edge e
    ((vertex_mem_fullSubcomplex_iff _).1 a.2) ((vertex_mem_fullSubcomplex_iff _).1 A.2)⟩
  have he' : IsInvertibleEdge (Edge.mk' e') :=
    isInvertibleEdge_fullSubcomplex e' (isInvertibleEdge_of_edge_eq (f := e) rfl he)
  let f : Edge a A := Edge.mk e' (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)
  have : IsIso (HomotopyCategory.homMk f.toTruncated) :=
    (isInvertibleEdge_iff_isIso_class f).1 (isInvertibleEdge_of_edge_eq (f := Edge.mk' e') rfl he')
  let i := asIso (HomotopyCategory.homMk f.toTruncated)
  exact ⟨i⟩

/-- **The structure sheaf corepresents the coefficient**: if `coeff` is corepresented by `A` and is
the global sections of the values of `c`, then arrows out of `A` are arrows from the structure sheaf
to the values of `c`.  The functor `c` is read as a functor `F` between equivalent categories. -/
theorem exists_corepresentingEdge {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
    (hΨc : IsRightAdjointOn Ψ (𝟙 _) coeff) {Z : Prestack k}
    {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh Z}
    (hc : IsRightAdjointOn (underlyingPullback (toPoint Z)) c coeff)
    {O : (QCoh Z : SSet.{u + 1}) _⦋0⦌} (hO : sheafClass O = 1) {M N : SSet.{u + 1}}
    {i : (halfTwisted L : SSet.{u + 1}) ⟶ M} (hi : InfinityCat.IsEquivalence i)
    {j : (QCoh Z : SSet.{u + 1}) ⟶ N} (hj : InfinityCat.IsEquivalence j) {F : M ⟶ N}
    (hF : AreNaturallyEquivalent (i ≫ F) (c ≫ j)) :
    ∃ u : Edge (j.app _ O) (F.app _ (i.app _ A)), ∀ y : M _⦋0⦌, Function.Bijective
      fun g : HomotopyCategory.mk (V := (truncation 2).obj M) (i.app (op ⦋0⦌) A) ⟶
          HomotopyCategory.mk y => HomotopyCategory.homMk u.toTruncated ≫ (mapHo F).map g := by
  have := hi.1
  have := hi.2.1
  have := hj.1
  have := hj.2.1
  have := quasicategory_qcoh (point k)
  obtain ⟨ε, hε⟩ := exists_bijective_of_isRightAdjointOn hc
  obtain ⟨δ, hδ⟩ : ∃ δ : mapHo coeff ⋙ mapHo Ψ ⟶ 𝟭 _, ∀ v z, Function.Bijective
      fun g : v ⟶ (mapHo coeff).obj z => (mapHo Ψ).map g ≫ δ.app z :=
    mapHo_id (halfTwisted L : SSet.{u + 1}) ▸ exists_bijective_of_isRightAdjointOn hΨc
  obtain ⟨u, hu⟩ := exists_corepresentingArrow ε δ hε hδ (hoObj (structureSheaf (point k)))
  obtain ⟨a⟩ := nonempty_iso_of_isTensorWith hΨ
  obtain ⟨o⟩ := nonempty_iso_of_sheafClass_eq_one hO
  have : (mapHo i).IsEquivalence := isEquivalence_hoFunctor_map hi
  have : (mapHo j).IsEquivalence := isEquivalence_hoFunctor_map hj
  obtain ⟨θ⟩ : Nonempty (mapHo i ⋙ mapHo F ≅ mapHo c ⋙ mapHo j) := by
    rw [← mapHo_comp, ← mapHo_comp]
    exact hF.nonempty_iso_hoFunctor
  obtain ⟨w, hw⟩ := TwoCells.exists_homMk_eq (E := N) (x := j.app _ O) (y := F.app _ (i.app _ A))
    ((mapHo j).map (o.hom ≫ u ≫ (mapHo c).map a.hom) ≫ θ.inv.app (hoObj A))
  refine ⟨w, fun y => ?_⟩
  rw [hw]
  exact bijective_corepresentingArrow_of_iso θ o a hu _

end SatakeTheory.CoarseFunctor

end
