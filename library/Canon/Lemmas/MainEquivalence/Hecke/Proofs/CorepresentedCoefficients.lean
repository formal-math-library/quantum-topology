import Canon.Lemmas.MainEquivalence.CasselmanShalika.DualRepresentations
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.ConstantPoints
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.OppositeWeights
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.CharacterCoefficients
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.CurveIntegrals
import Canon.Lemmas.MainEquivalence.StepActions.Proofs.LinearLanglands
import Canon.Lemmas.MainEquivalence.Vacuum.Proofs.DetectedMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.LanglandsValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.DualRepresentations
import Canon.Lemmas.TensorCat.SimpleDual

/-!
# The left adjoint of a Langlands functor and Hecke functors at points

A Langlands functor carries the values of a representation at a point of the curve to the tensor
product with the fibre of the representation at the local systems. So the vacuum coefficients of
these values are the maps from a value of the left adjoint: that at the fibre of the dual
representation.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_actionAtPoint_comp_tensor_iso`: Langlands functors and values
  at points.
* `SatakeTheory.MainEquivalence.exists_corepresentableBy_satakeAtPoints`: several points.
* `SatakeTheory.MainEquivalence.exists_corepresentableBy_satakeAt`: representations of given weight.
-/

noncomputable section

universe w u

open CategoryTheory AlgebraicGeometry Simplicial SSet InfinityCat DerivedGeometry MonoidalCategory
  LanglandsStatement LanglandsTheory ClassicalLanglands DerivedGeometry.Prestack Opposite
open LanglandsSpectral SatakeTheory.CoarseFunctor SatakeTheory.Tori LanglandsSpectral.RankOne
open LanglandsTheory.RanTuples (Labels)
open DerivedGeometry.ClassicalPrestack (deRhamMap)

/-- Let a functor become one with a left adjoint under a right adjoint. Then it keeps functors that
are corepresented by values of the left adjoint. -/
def CategoryTheory.Adjunction.corepresentableByComp {𝒞 𝒮 : Type*} [Category* 𝒞] [Category* 𝒮]
    {e : 𝒮 ⥤ 𝒞} {c : 𝒞 ⥤ 𝒮} (adj : e ⊣ c) {F F' : 𝒮 ⥤ 𝒮} (adjF : F' ⊣ F) {W : 𝒞 ⥤ 𝒞}
    (w : W ⋙ c ≅ c ⋙ F) {K : 𝒮} {G : 𝒞 ⥤ Type*} (h : G.CorepresentableBy (e.obj K)) :
    (W ⋙ G).CorepresentableBy (e.obj (F'.obj K)) where
  homEquiv {T} := (((adjF.comp adj).ofNatIsoRight w.symm).homEquiv K T).trans
    ((adj.homEquiv K (W.obj T)).symm.trans h.homEquiv)
  homEquiv_comp g f := (congrArg (fun r => h.homEquiv ((adj.homEquiv _ _).symm r))
    (((adjF.comp adj).ofNatIsoRight w.symm).homEquiv_naturality_right f g)).trans
      ((congrArg h.homEquiv (adj.homEquiv_naturality_right_symm _ _)).trans (h.homEquiv_comp _ _))

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.Pinning k H Λ} {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hG : HopfAlgebra.IsReductive k H) (hGd : HopfAlgebra.IsReductive k Hd)
  (hη : IsClassifyingStack k Hd η) (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
  {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
  (hc : SSet.PreservesSmallColimits.{u} c) (hc' : HasLanglandsLaws η S coeff c)
  {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
    StableHomotopy (isStableCategory_halfTwisted L)}
  (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (localSystems X BG)) c)
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hG' : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {a : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}
  (ha : IsColourValue hS.1 hG' a)

include hG hGd hη hc' adj ha

omit adj in
/-- **Langlands functors take the value of a sheaf at a point** to the tensor product with its
fibre. -/
theorem nonempty_actionAtPoint_comp_tensor_iso
    {p : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X)}
    {z : point k ⟶ tuplesDeRham X (Labels.{u} 0)}
    (hp : deRhamMap (withConstant p (squareRootGerbe L)) ≫ Tori.tuplePart _ _ = toPoint _ ≫ z)
    {o' : sheafColours BG}
    {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
    (hO : sheafClass O = pullbackClass (entryValue X BG (⟨0⟩ : Labels.{u} 0)) (toSkeleton o')) :
    Nonempty (StableHomotopy.map _ _ (actionAtPoint a p O) ⋙
      StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) c ⋙
        toSheafColours (localSystems X BG) ≅
      (StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) c ⋙
        toSheafColours (localSystems X BG)) ⋙
          tensorLeft ((colourPullback (evaluationAt (z ≫ entryPoint X ⟨0⟩) BG)).obj o')) := by
  have : Algebra.Smooth k Hd := hGd.1
  have := quasicategory_dgAlgebra k
  let Y := localSystems X BG
  let hm := isCoCartesianFamily_moduleFamilyProj k
  choose N hN using exists_hoToColours_eq (hm := hm) (T := spreadPrestack X BG (Labels.{u} 0))
  classical
  let V := (toColours hm (spreadPrestack X BG (Labels.{u} 0))).obj (hoObj O)
  obtain ⟨w, -⟩ := exists_isLinearOver_actionAtPoint hG hS
    (isPerfectArtinStack_localSystems (X := X) hGd hη) hc' hG' (hm := hm)
    (O := Function.update N V O) (fun U => by
      by_cases h : U = V
      · rw [h, Function.update_self]
      · rw [Function.update_of_ne h, hN]) ha hp (s := atPoint Y z) (prod.lift_fst _ _)
      (prod.lift_snd _ _)
  let x := z ≫ entryPoint X (⟨0⟩ : Labels.{u} 0)
  have h' : toSkeleton ((pullbackColourMap hm (restrictToTuple X BG (Labels.{u} 0)) ⋙
      pullbackColourMap hm (atPoint Y z)).obj V) =
        toSkeleton ((colourPullback (evaluationAt x BG)).obj o') := by
    rw [toSkeleton_colourPullback, ← pullbackClass_atPoint_entryValue, ← hO]
    refine (RK1.toSkeleton_pullbackColourMap hm (atPoint Y z) _).trans ((congrArg _
      (RK1.toSkeleton_pullbackColourMap hm (restrictToTuple X BG (Labels.{u} 0)) V)).trans ?_)
    exact pullbackClass_pullbackClass _ _ _
  obtain ⟨j⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 h'
  have hw := w V
  rw [Function.update_self] at hw
  exact ⟨hw ≪≫ Functor.isoWhiskerLeft _ ((curriedTensor _).mapIso j)⟩

/-- **The value of a sheaf at a point** keeps functors that are corepresented by values of the left
adjoint: the sheaf becomes multiplied with the fibre of the dual sheaf. -/
theorem nonempty_corepresentableBy_actionAtPoint
    {p : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X)}
    {z : point k ⟶ tuplesDeRham X (Labels.{u} 0)}
    (hp : deRhamMap (withConstant p (squareRootGerbe L)) ≫ Tori.tuplePart _ _ = toPoint _ ≫ z)
    {o o' : sheafColours BG} [ExactPairing o' o]
    {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
    (hO : sheafClass O = pullbackClass (entryValue X BG (⟨0⟩ : Labels.{u} 0)) (toSkeleton o'))
    {K : sheafColours (localSystems X BG)}
    {G : StableHomotopy (isStableCategory_halfTwisted L) ⥤ Type w}
    (h : G.CorepresentableBy (e.obj ((ofSheafColours _).obj K))) :
    Nonempty ((StableHomotopy.map _ _ (actionAtPoint a p O) ⋙ G).CorepresentableBy (e.obj
      ((ofSheafColours _).obj ((colourPullback (evaluationAt (z ≫ entryPoint X ⟨0⟩) BG)).obj o ⊗
        K)))) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨w⟩ := nonempty_actionAtPoint_comp_tensor_iso hG hGd hη hS hc' ha hp hO
  have : (toSheafColours (localSystems X BG)).IsEquivalence := isEquivalence_toSheafColours _
  let adj₁ : ofSheafColours (localSystems X BG) ⋙ e ⊣ StableHomotopy.map
      (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) c ⋙ toSheafColours _ :=
    (toSheafColours (localSystems X BG)).asEquivalence.symm.toAdjunction.comp adj
  let x := z ≫ entryPoint X (⟨0⟩ : Labels.{u} 0)
  have : ExactPairing ((colourPullback (evaluationAt x BG)).obj o')
    ((colourPullback (evaluationAt x BG)).obj o) := Functor.Monoidal.mapExactPairing _ o' o
  exact ⟨adj₁.corepresentableByComp (tensorLeftAdjunction _ _) w h⟩

omit [ConnectedSpace (PrimeSpectrum H)] hG ha in
include hc in
/-- **The vacuum coefficient** is corepresented by the vacuum object. -/
theorem nonempty_corepresentableBy_coeff :
    Nonempty ((StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) coeff ⋙
      coyoneda.obj (op (unitObject (point k)))).CorepresentableBy
        (e.obj ((ofSheafColours _).obj (𝟙_ _)))) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨l, -, ⟨A⟩, hl⟩ := exists_leftAdjoint_coeff hGd hη hc hc' adj
  have : (toSheafColours (localSystems X BG)).IsEquivalence := isEquivalence_toSheafColours _
  obtain ⟨i⟩ := nonempty_toColours_unitObject_iso (isCoCartesianFamily_moduleFamilyProj k)
    (localSystems X BG)
  exact ⟨(A.corepresentableBy _).ofIsoObj (e.mapIso ((ofSheafColours _).mapIso i.symm ≪≫
    (toSheafColours (localSystems X BG)).asEquivalence.unitIso.symm.app _) ≪≫ eqToIso hl.symm)⟩

include hc in
/-- **Hecke functors at several points**: the coefficients of the values of a representation at
several points are the maps from a value of the left adjoint. -/
theorem exists_corepresentableBy_satakeAtPoints (O : RepresentationSheaf X η)
    (ys : List (testScheme (CommAlgCat.of k k) ⟶ X)) : ∃ D : sheafColours (localSystems X BG),
      Nonempty ((satakeAtPoints (P := P) η a O ys ⋙ StableHomotopy.map
        (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) coeff ⋙
          coyoneda.obj (op (unitObject (point k)))).CorepresentableBy
            (e.obj ((ofSheafColours _).obj D))) := by
  induction ys with
  | nil => exact ⟨_, nonempty_corepresentableBy_coeff hGd hη hc hc' adj⟩
  | cons y ys ih =>
    obtain ⟨D, ⟨h⟩⟩ := ih
    obtain ⟨V, v, hv, hO⟩ := O.2
    obtain ⟨o', rfl⟩ := v.exists_rep
    obtain ⟨V', -, hV'⟩ := exists_exactPairing_of_isRepresentationClass hη V
    obtain ⟨r, hr, -⟩ := exists_isRepresentationClass hη
    obtain ⟨o, ho⟩ := (r (degreeZero V')).exists_rep
    obtain ⟨_⟩ := hV' hv (x' := o) ((congrArg _ ho).mpr (hr _))
    obtain ⟨z, hz⟩ := exists_point_withConstant fun _ : Labels.{u} 0 => y
    exact ⟨_, nonempty_corepresentableBy_actionAtPoint hG hGd hη hS hc' adj ha (hz _) (o := o) hO h⟩

include hc in
/-- **Irreducible representations at a point**: the maps from the value of the left adjoint at the
fibre of a representation of highest weight `κ` are the coefficients of the values of weight
opposite to `κ`. -/
theorem exists_corepresentableBy_satakeAt (hdual : P.IsDual Pd) {ι : Type u} [Fintype ι]
    {D : HopfAlgebra.CellDatum k H ι Λ (Λ →+ ℤ)} (hDt : D.torus = P.torus)
    (hDl : ∀ x l, D.P.toLinearMap x l = l x) {U : FDComod.{u, u} k Hd} [Simple U]
    {κ : Module.Dual ℤ Λ} (hκ : Pd.toBorelTorus.IsHighestWeight U κ) {o : sheafColours BG}
    (ho : IsRepresentationClass η (degreeZero U) (toSkeleton o)) :
    ∃ O : RepresentationSheaf X η, (∀ y, IsOppositeWeight S P D y O.1 κ.toAddMonoidHom) ∧
      ∀ {p : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X)}
        {z : point k ⟶ tuplesDeRham X (Labels.{u} 0)},
        deRhamMap (withConstant p (squareRootGerbe L)) ≫ Tori.tuplePart _ _ = toPoint _ ≫ z →
        Nonempty ((satakeAt η a p O ⋙ StableHomotopy.map (isStableCategory_halfTwisted L)
          (isStableCategory_qcoh _) coeff ⋙
            coyoneda.obj (op (unitObject (point k)))).CorepresentableBy
              (e.obj ((ofSheafColours _).obj
                ((colourPullback (evaluationAt (z ≫ entryPoint X ⟨0⟩) BG)).obj o)))) := by
  have hr (Z : FDComod k Hd) : ∃ Z', Nonempty (ExactPairing Z Z') :=
    let ⟨h⟩ := FDComod.nonempty_hasRightDual Z
    ⟨h.rightDual, ⟨h.exact⟩⟩
  obtain ⟨U', ⟨_⟩, hU'⟩ := exists_exactPairing_of_isRepresentationClass hη U
  have : Simple U' := TensorCat.simple_of_exactPairing U U' hr fun Z =>
    let ⟨Z', ⟨_⟩⟩ := hr Z
    ⟨Z', ⟨BraidedCategory.exactPairing_swap Z Z'⟩⟩
  obtain ⟨l, hl, -⟩ := ((representationsOfReductiveGroups_proved k Hd _ hGd Pd.toBorelTorus).2.1 U'
    inferInstance).2.1
  obtain ⟨r, hr', -⟩ := exists_isRepresentationClass hη
  obtain ⟨o', ho'⟩ := (r (degreeZero U')).exists_rep
  have h' : IsRepresentationClass η (degreeZero U') (toSkeleton o') := (congrArg _ ho').mpr (hr' _)
  obtain ⟨_⟩ := hU' ho h'
  obtain ⟨O, hO⟩ := exists_sheafClass_eq
    (pullbackClass (entryValue X BG (⟨0⟩ : Labels.{u} 0)) (toSkeleton o'))
  refine ⟨⟨O, U', _, h', hO⟩, fun y => ⟨l.toAddMonoidHom, fun hM => hS.2.2.2.1 U' l _ inferInstance
    hl (isGivenByRepresentation_ofComodule h' hO) hM y, ?_⟩, fun hp => ?_⟩
  · obtain ⟨g, hg⟩ := hdual.exists_loopPoint_neg_eq hG hGd hκ hl
    rw [P.toBorelTorus.loopPoint_eq_tpow hDl hDt, P.toBorelTorus.loopPoint_eq_tpow hDl hDt] at hg
    exact ⟨g, g⁻¹, hg.trans (by rw [map_inv])⟩
  · have : ExactPairing o' o := BraidedCategory.exactPairing_swap o o'
    obtain ⟨h⟩ := nonempty_corepresentableBy_coeff hGd hη hc hc' adj
    obtain ⟨h⟩ := nonempty_corepresentableBy_actionAtPoint hG hGd hη hS hc' adj ha hp (o := o) hO h
    exact ⟨h.ofIsoObj (e.mapIso ((ofSheafColours _).mapIso (ρ_ _).symm))⟩

end SatakeTheory.MainEquivalence

end
