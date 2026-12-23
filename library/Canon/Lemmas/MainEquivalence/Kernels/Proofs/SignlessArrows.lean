import Canon.Lemmas.MainEquivalence.Kernels.Proofs.SignlessCrystals
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.RootedSection

/-!
# Universal arrows on points with canonical roots

Let the points of the affine Grassmannian change bundles into given ones.  A crystal on these chains
that does not see the root of the first bundle has no sign, because the sign of a point moves no
other root.  So its universal arrow to pullbacks from the last bundles stays universal on the points
with their canonical roots.

## Main results

* `CategoryTheory.Functor.IsUniversalArrowTo.comp_of_bijective`: images of universal arrows.
* `SatakeTheory.MainEquivalence.toRootedTarget_map_eq`: the last root determines a morphism up to the
  other roots.
* `SatakeTheory.MainEquivalence.isUniversalArrowTo_canonicalFibreι`: universal arrows on points with
  canonical roots.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry HopfAlgebra
  InfinityCat.Operators LanglandsTheory.Hecke LanglandsSpectral LanglandsStatement Opposite
  SatakeTheory.CoarseFunctor SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre SatakeTheory.OneLabel
  SatakeTheory.OpenWindow SatakeTheory.Tori
open DerivedGeometry.ClassicalPrestack (FiberProductPoint deRhamMap deRham)
open DerivedGeometry.Prestack (sheafPullback qcohHo)

/-- A universal arrow stays so after a functor that is bijective on the maps from its source to the
values. -/
theorem CategoryTheory.Functor.IsUniversalArrowTo.comp_of_bijective {C D C' : Type*} [Category* C]
    [Category* D] [Category* C'] {G : D ⥤ C} {K : C ⥤ C'} {M : C} {N : D} {u : M ⟶ G.obj N}
    (hu : G.IsUniversalArrowTo u)
    (hK : ∀ N', Function.Bijective (K.map : (M ⟶ G.obj N') → _)) :
    (G ⋙ K).IsUniversalArrowTo (K.map u) := fun N' => by
  have e : (fun φ : N ⟶ N' => K.map u ≫ (G ⋙ K).map φ) = K.map ∘ fun φ => u ≫ G.map φ :=
    funext fun φ => (K.map_comp _ _).symm
  exact e ▸ (hK N').comp (hu N')

namespace SatakeTheory.MainEquivalence

/-- Maps of sheaves are maps of their pullbacks in both homotopy categories. -/
theorem bijective_map_colourPullback {k : Type u} [Field k] [CharZero k] {U V : Prestack k}
    (φ : U ⟶ V) {A B : sheafColours V} {A₀ B₀ : qcohHo.obj (op V)}
    (i : A ≅ (toSheafColours V).obj A₀) (j : B ≅ (toSheafColours V).obj B₀)
    (h : Function.Bijective ((sheafPullback φ).map : (A₀ ⟶ B₀) → _)) :
    Function.Bijective ((colourPullback φ).map : (A ⟶ B) → _) := by
  have : (toSheafColours V).IsEquivalence := isEquivalence_underlyingToColours _
  have : (toSheafColours U).IsEquivalence := isEquivalence_underlyingToColours _
  let I : toSheafColours V ⋙ colourPullback φ ≅ sheafPullback φ ⋙ toSheafColours U :=
    underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback φ)
  refine bijective_map_of_isos i j ((Function.Bijective.of_comp_iff _
    ((Functor.FullyFaithful.ofFullyFaithful (toSheafColours V)).map_bijective A₀ B₀)).1 ?_)
  have e : (colourPullback φ).map ∘ ((toSheafColours V).map : (A₀ ⟶ B₀) → _) =
      Iso.homCongr (I.app A₀).symm (I.app B₀).symm ∘ (toSheafColours U).map ∘
        (sheafPullback φ).map := funext fun f => by
    have := I.hom.naturality f
    dsimp at this
    simp [Iso.homCongr, ← reassoc_of% this]
  rw [e]
  exact (Equiv.bijective _).comp
    (((Functor.FullyFaithful.ofFullyFaithful (toSheafColours U)).map_bijective _ _).comp h)

section Roots

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (L : StackLine (bunStack X (hopfGroup k H))) {Y W : HeckeActionOperad.{u + 1}} (h : Y ⟶ W)

/-- On the chains with a root of the last bundle alone, morphisms are determined by that root. -/
theorem toRootedTarget_map_eq {a b : (rootedCurveFibre L (mapOperation h)).obj} {φ ψ : a ⟶ b}
    (e : (Tori.endTuple L h).map φ = (Tori.endTuple L h).map ψ) :
    (toRootedTarget (toEnd h)).map φ = (toRootedTarget (toEnd h)).map ψ := by
  have := (isIdle_identityOperation W).subsingleton_globalCut
  have hr : rootHom φ (finish (mapOperation h)) = rootHom ψ (finish (mapOperation h)) :=
    congrArg FiberProductPoint.Hom.fst e
  have hc : (forgetCurveRoots L _).map φ = (forgetCurveRoots L _).map ψ :=
    Subtype.ext (chainHom_ext_cut ((hom_operation _).trans (hom_operation _).symm)
      (congrArg Subtype.val (cutAt_lift ((forgetCurveRoots L _).map φ) (finish _))).le
      (congrArg Subtype.val (cutAt_lift ((forgetCurveRoots L _).map ψ) (finish _))).le
      ((rootHom_point φ _).symm.trans ((congrArg SquareRootPoint.Hom.point hr).trans
        (rootHom_point ψ _))))
  let c := GlobalCut.start (identityOperation W)
  have hT := isIso_transportRoot (toEnd h) c a
  have hr' : rootHom φ (c.lift (toEnd h)) = rootHom ψ (c.lift (toEnd h)) := by
    rw [Tori.start_lift_toEnd]
    exact hr
  refine FiberProductPoint.Hom.ext hc (hom_ext_rootHom_at c (forget_snd_eq (toEnd h) hc) ?_)
  refine (cancel_epi (transportRoot (toEnd h) c a)).1
    ((transportRoot_naturality (toEnd h) c φ).trans
      (Eq.trans ?_ (transportRoot_naturality (toEnd h) c ψ).symm))
  rw [hr']

variable {L h}

/-- Automorphisms of the parameters of a family of chains that do not move the last bundles do not
move the chains with the root of the last bundle alone. -/
theorem toRootedTarget_map_eq_id {T Z : ClassicalPrestack k}
    {c : T.toBasedCategory ⥤ᵇ (rootedCurveFibre L (mapOperation h)).toBasedCategory}
    {p : T.toBasedCategory ⥤ᵇ Z.toBasedCategory}
    {y : Z.toBasedCategory ⥤ᵇ (rootedTuples L W.size).toBasedCategory}
    (β : c.comp (Tori.endTuple L h) ⟶ p.comp y) {a : T.obj} {φ : a ⟶ a} (hφ : p.map φ = 𝟙 _) :
    (c.comp (toRootedTarget (toEnd h))).map φ = 𝟙 _ := by
  have hβ := isIso_transformation_app β a
  have e : (Tori.endTuple L h).map (c.map φ) = (Tori.endTuple L h).map (𝟙 (c.obj a)) := by
    refine (cancel_mono (β.toNatTrans.app a)).1 ((β.toNatTrans.naturality φ).trans ?_)
    have h₁ : (p.comp y).map φ = 𝟙 _ := (congrArg y.map hφ).trans (y.map_id _)
    rw [h₁, (Tori.endTuple L h).map_id]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  exact (toRootedTarget_map_eq L h e).trans ((toRootedTarget (toEnd h)).map_id _)

end Roots

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) {x : testScheme (CommAlgCat.of k k) ⟶ X} {Z : ClassicalPrestack k}
  {L : StackLine (bunStack X (hopfGroup k H))} {Y W : HeckeActionOperad.{u + 1}} {h : Y ⟶ W}

/-- **Universal arrows from crystals without sign** stay universal on the points with canonical
roots. -/
theorem isUniversalArrowTo_canonicalFibreι
    {c : ((grassmannianGerbeAt (H := H) x).prod Z).toBasedCategory ⥤ᵇ
      (rootedCurveFibre L (mapOperation h)).toBasedCategory}
    {y : Z.toBasedCategory ⥤ᵇ (rootedTuples L W.size).toBasedCategory}
    (β : c.comp (Tori.endTuple L h) ⟶ (prodSnd (grassmannianGerbeAt (H := H) x) Z).comp y)
    {M : qcohHo.obj (op (deRham (rootedTarget (toEnd h) L)))} {A : sheafColours (deRham _)}
    (i : A ≅ (colourPullback (deRhamMap c)).obj ((toSheafColours _).obj
      ((sheafPullback (deRhamMap (toRootedTarget (toEnd h)))).obj M))) {N : sheafColours (deRham Z)}
    {u : A ⟶ (colourPullback (deRhamMap (prodSnd (grassmannianGerbeAt (H := H) x) Z))).obj N}
    (hu : (colourPullback _).IsUniversalArrowTo u) :
    (colourPullback (deRhamMap (prodSnd (grassmannianGerbeAt (H := H) x) Z)) ⋙
      colourPullback (deRhamMap (timesMap (canonicalFibreι hH 𝒜 F x) Z))).IsUniversalArrowTo
        ((colourPullback (deRhamMap (timesMap (canonicalFibreι hH 𝒜 F x) Z))).map u) := by
  refine hu.comp_of_bijective fun N' => ?_
  have : (toSheafColours (deRham Z)).IsEquivalence := isEquivalence_underlyingToColours _
  let I {U V : Prestack k} (φ : U ⟶ V) :
      toSheafColours V ⋙ colourPullback φ ≅ sheafPullback φ ⋙ toSheafColours U :=
    underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback φ)
  exact bijective_map_colourPullback _ (i ≪≫ (I _).app _)
    ((colourPullback _).mapIso ((toSheafColours _).objObjPreimageIso N').symm ≪≫ (I _).app _)
    (bijective_map_canonicalFibreι hH 𝒜 F (c.comp (toRootedTarget (toEnd h))) (prodSnd _ Z)
      (fun _ _ _ h => toRootedTarget_map_eq_id β h) (fun _ _ _ h => h) M _)

end SatakeTheory.MainEquivalence

end
