import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.SmoothDirectImage
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.ChartBaseChange
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.MiddlePush

/-!
# Base change for direct images along smooth maps

Pushforward of crystals along a smooth map of affine schemes is pointwise, so it commutes with the
inverse images along every change of the base.  On smooth affine schemes crystals are complexes of
modules over the operators, so the same holds for direct images of these.

## Main results

* `CategoryTheory.Adjunction.isIso_mateEquiv_of_couniversal`: the criterion.
* `SatakeTheory.CoarseFunctor.nonempty_pushforward_comp_sheafPullback`: pointwise pushforward.
* `SatakeTheory.CoarseFunctor.Joint.nonempty_pushforward_comp_algHomPullback`: crystals.
* `SatakeTheory.CoarseFunctor.Joint.nonempty_directImage_comp_derivedPullback`: direct images.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Prestack Limits Opposite

namespace CategoryTheory.Adjunction

variable {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B'] {L : A ⥤ B}
  {R : B ⥤ A} (adj : L ⊣ R)

/-- The adjunct of a couniversal arrow is an isomorphism. -/
theorem isIso_homEquiv_of_bijective {M : A} {W : B} {ε : L.obj M ⟶ W}
    (h : ∀ N, Function.Bijective fun φ : N ⟶ M => L.map φ ≫ ε) : IsIso (adj.homEquiv M W ε) :=
  isIso_of_yoneda_map_bijective _ fun N =>
    (funext fun φ => adj.homEquiv_naturality_left φ ε :
      adj.homEquiv N W ∘ (fun φ : N ⟶ M => L.map φ ≫ ε) = fun φ => φ ≫ adj.homEquiv M W ε) ▸
        (adj.homEquiv N W).bijective.comp (h N)

/-- **Right adjoints commute with functors** that keep couniversal arrows: the mate is an
isomorphism. -/
theorem isIso_mateEquiv_of_couniversal {L' : A' ⥤ B'} {R' : B' ⥤ A'} (adj' : L' ⊣ R')
    {U : A ⥤ A'} {V : B ⥤ B'} (e : U ⋙ L' ⟶ L ⋙ V) (h : ∀ W : B, ∃ (M : A) (ε : L.obj M ⟶ W),
      (∀ N, Function.Bijective fun φ : N ⟶ M => L.map φ ≫ ε) ∧
      ∀ N, Function.Bijective fun φ : N ⟶ U.obj M => L'.map φ ≫ e.app M ≫ V.map ε) :
    IsIso (show R ⋙ U ⟶ V ⋙ R' from mateEquiv adj adj' e) := by
  let α : R ⋙ U ⟶ V ⋙ R' := mateEquiv adj adj' e
  have (W : B) : IsIso (α.app W) := by
    obtain ⟨M, ε, h₁, h₂⟩ := h W
    have := adj.isIso_homEquiv_of_bijective h₁
    have := adj'.isIso_homEquiv_of_bijective h₂
    have h₃ : U.map (adj.homEquiv _ _ ε) ≫ α.app W =
        adj'.homEquiv _ _ (e.app M ≫ V.map ε) := by
      have h₄ : α.app W = adj'.homEquiv _ _ (e.app (R.obj W) ≫ V.map (adj.counit.app W)) := by
        simp [α, Adjunction.homEquiv_unit, mateEquiv]
      have h₅ : L.map (adj.homEquiv _ _ ε) ≫ adj.counit.app W = ε :=
        (adj.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)
      rw [h₄, ← adj'.homEquiv_naturality_left]
      refine congrArg (adj'.homEquiv _ _) ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ V.map (adj.counit.app W)) (e.naturality (adj.homEquiv _ _ ε))).trans
          ((Category.assoc _ _ _).trans (congrArg (e.app M ≫ ·) ?_))))
      exact (V.map_comp _ _).symm.trans (congrArg V.map h₅)
    exact (IsIso.eq_inv_comp _).2 h₃ ▸ inferInstance
  exact NatIso.isIso_of_isIso_app α

end CategoryTheory.Adjunction

/-- A square of functors commutes if its translation under equivalences does. -/
theorem CategoryTheory.Functor.nonempty_comp_iso_of_equivalences {A B A' B' C D C' D' : Type*}
    [Category* A] [Category* B] [Category* A'] [Category* B'] [Category* C] [Category* D]
    [Category* C'] [Category* D'] {a : A ⥤ C} {b : B ⥤ D} [b.IsEquivalence] {a' : A' ⥤ C'}
    [a'.IsEquivalence] {b' : B' ⥤ D'} [b'.IsEquivalence] {R : B ⥤ A} {R' : B' ⥤ A'} {U : A ⥤ A'}
    {V : B ⥤ B'} {P : C ⥤ C'} {Q : D ⥤ D'} (hU : U ⋙ a' ≅ a ⋙ P) (hV : V ⋙ b' ≅ b ⋙ Q)
    (h : Nonempty (((b.inv ⋙ R) ⋙ a) ⋙ P ≅ Q ⋙ (b'.inv ⋙ R') ⋙ a')) :
    Nonempty (R ⋙ U ≅ V ⋙ R') := by
  obtain ⟨e⟩ := h
  let i : (R ⋙ U) ⋙ a' ≅ b ⋙ ((b.inv ⋙ R) ⋙ a) ⋙ P :=
    Functor.isoWhiskerLeft R hU ≪≫ Functor.isoWhiskerRight b.asEquivalence.unitIso (R ⋙ a ⋙ P)
  let j : (V ⋙ R') ⋙ a' ≅ b ⋙ Q ⋙ (b'.inv ⋙ R') ⋙ a' :=
    Functor.isoWhiskerLeft V (Functor.isoWhiskerRight b'.asEquivalence.unitIso (R' ⋙ a')) ≪≫
      Functor.isoWhiskerRight hV ((b'.inv ⋙ R') ⋙ a')
  exact ⟨Functor.fullyFaithfulCancelRight a' (i ≪≫ Functor.isoWhiskerLeft b e ≪≫ j.symm)⟩

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {X Y X' Y' : Prestack k} {p : X ⟶ Y} (hp : SSet.leftFibrations (Hom.points p))
  (hP : HasPointwisePushforward p) {g : Y' ⟶ Y} {a : X' ⟶ X} {p' : X' ⟶ Y'}
  (hsq : CategoryTheory.IsPullback (dgPointsMap a) (dgPointsMap p') (dgPointsMap p) (dgPointsMap g))

include hp hP hsq in
/-- **Pointwise pushforward along a left fibration** commutes with changes of the base. -/
theorem nonempty_pushforward_comp_sheafPullback (w : a ≫ p = p' ≫ g)
    {G : qcohHo.obj (op X) ⥤ qcohHo.obj (op Y)} (adj : sheafPullback p ⊣ G)
    {G' : qcohHo.obj (op X') ⥤ qcohHo.obj (op Y')} (adj' : sheafPullback p' ⊣ G') :
    Nonempty (G ⋙ sheafPullback g ≅ sheafPullback a ⋙ G') := by
  refine ⟨@asIso _ _ _ _ _ (adj.isIso_mateEquiv_of_couniversal adj'
    (eqToHom (sheafPullback_square w).symm) fun W => ?_)⟩
  obtain ⟨M, ε, h₁, h₂⟩ := exists_couniversal_of_leftFibration hp hP hsq w W
  refine ⟨M, ε, h₁, fun N => ?_⟩
  rw [eqToHom_app]
  exact h₂ N

end SatakeTheory.CoarseFunctor

namespace SatakeTheory.CoarseFunctor.Joint

open SatakeTheory.CoarseFunctor.Frame

variable {k : Type u} [Field k] [CharZero k] {A B A' B' : Type u} [CommRing A] [Algebra k A]
  [CommRing B] [Algebra k B] [CommRing A'] [Algebra k A'] [CommRing B'] [Algebra k B']

section

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  [Algebra.Smooth k A] [Algebra.Smooth k B] (f : A →ₐ[k] B)

/-- The pushforward of crystals that is the direct image of complexes. -/
def crystalAdjunction : algHomPullback (deRhamSpec k) f ⊣
    ((crystal k B).inv ⋙ directImage f) ⋙ crystal k A :=
  ((crystal k A).asEquivalence.symm.toAdjunction.comp ((directImageAdjunction f).comp
    (crystal k B).asEquivalence.toAdjunction)).ofNatIsoLeft
      (Functor.isoWhiskerLeft (crystal k A).inv (derivedPullbackCompCrystal f) ≪≫
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (crystal k A).asEquivalence.counitIso _ ≪≫ Functor.leftUnitor _)

end

variable {f : A →ₐ[k] B} (hf : f.toRingHom.Smooth) {g : A →ₐ[k] A'} {g' : B →ₐ[k] B'}
  {f' : A' →ₐ[k] B'} (h : IsPushout (CommAlgCat.ofHom f) (CommAlgCat.ofHom g) (CommAlgCat.ofHom g')
    (CommAlgCat.ofHom f'))

include hf in
/-- Pushforward of sheaves on de Rham prestacks along smooth maps is pointwise. -/
theorem hasPointwisePushforward_of_smooth [SSet.Quasicategory (DGAlgebra k)] :
    HasPointwisePushforward ((deRhamSpec k).map (CommAlgCat.ofHom f).op) :=
  (exists_pushforward_of_hasCompactUnits ((deRhamSpec k).map (CommAlgCat.ofHom f).op)
    (leftFibrations_dgPointsMap _ (leftFibrations_points_functorDeRham _))
      (Vanishing.hasCompactUnits_of_smooth _ hf)).1

include hf h in
/-- **Pushforward of crystals** along smooth maps commutes with changes of the base. -/
theorem nonempty_pushforward_comp_algHomPullback
    {G : AlgSheaves (deRhamSpec k) B ⥤ AlgSheaves (deRhamSpec k) A}
    (adj : algHomPullback (deRhamSpec k) f ⊣ G)
    {G' : AlgSheaves (deRhamSpec k) B' ⥤ AlgSheaves (deRhamSpec k) A'}
    (adj' : algHomPullback (deRhamSpec k) f' ⊣ G') :
    Nonempty (G ⋙ algHomPullback (deRhamSpec k) g ≅ algHomPullback (deRhamSpec k) g' ⋙ G') := by
  have := quasicategory_dgAlgebra k
  have w := congrArg (fun m => (deRhamSpec k).map m.op) h.w.symm
  simp only [op_comp, Functor.map_comp] at w
  exact nonempty_pushforward_comp_sheafPullback (p := (deRhamSpec k).map (CommAlgCat.ofHom f).op)
    (p' := (deRhamSpec k).map (CommAlgCat.ofHom f').op)
    (a := (deRhamSpec k).map (CommAlgCat.ofHom g').op)
    (g := (deRhamSpec k).map (CommAlgCat.ofHom g).op) (leftFibrations_points_functorDeRham _)
    (hasPointwisePushforward_of_smooth hf) (isPullback_dgPointsMap_of_points
      (isPullback_functorDeRham (isPullback_schemePoints h)) w.symm) w.symm adj adj'

include hf h in
/-- **Direct images along smooth maps** commute with changes of the base. -/
theorem nonempty_directImage_comp_derivedPullback [Algebra.Smooth k A] [Algebra.Smooth k B]
    [Algebra.Smooth k A'] [Algebra.Smooth k B']
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] :
    Nonempty (directImage f ⋙ derivedPullback g ≅ derivedPullback g' ⋙ directImage f') :=
  Functor.nonempty_comp_iso_of_equivalences (derivedPullbackCompCrystal g)
    (derivedPullbackCompCrystal g')
    (nonempty_pushforward_comp_algHomPullback hf h (crystalAdjunction f) (crystalAdjunction f'))

end SatakeTheory.CoarseFunctor.Joint

end
