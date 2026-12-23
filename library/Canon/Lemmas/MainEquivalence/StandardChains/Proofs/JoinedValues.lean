import Canon.Lemmas.MainEquivalence.Covectors.SmoothLocal
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ChainSheafClasses
import Canon.Lemmas.MainEquivalence.StandardChains.Proofs.JoinLabels
import Canon.Lemmas.MainEquivalence.StandardChains.Proofs.MemberPoles
import Canon.Lemmas.MainEquivalence.StandardChains.Proofs.MemberValues
import Canon.Lemmas.MainEquivalence.StandardChains.Proofs.RootedLifts
import Canon.Lemmas.MainEquivalence.StandardChains.Proofs.WindowPoles

/-!
# The value of a join of half-twisted sheaves at a standard modification

Let half-twisted sheaves be products of a sheaf `l` on the curve and a crystal with the windows of a
dominant cocharacter `κ`.  At a modification of a bundle by `κ` along sections `x 0, .., x n` their
join is, smooth locally, the product of the pullbacks of `l` along the sections, in the degree
`(n + 1) • ⟨2ρ, κ⟩`.

## Main results

* `MainEquivalence.agreeLocally_toLabel`: one step of a standard join.
* `MainEquivalence.pullbackClass_join_eq_prod`: the join is the product of its steps.
* `MainEquivalence.agreeLocally_join`: the value of the join.
-/

noncomputable section

universe w u

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement DerivedGeometry InfinityCat
open ClassicalLanglands hiding schemePrestack
open LanglandsTheory.CrystalPoint (smooth_of_fullSubcategory isSeparated_of_fullSubcategory
  schemePrestack)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (SheafClasses sheafClass pullbackClass schemeDeRham structureSheaf
  underlyingPullback)
open LanglandsStatement.FactorisationOperation (identity)
open LanglandsSpectral LanglandsTheory.Hecke
open LanglandsTheory.UnitAssociative (steps)
open SatakeTheory SatakeTheory.OneLabel SatakeTheory.OpenWindow SatakeTheory.MainEquivalence
open SatakeTheory.LocalHecke
open SSet

namespace MainEquivalence

attribute [local instance high] containsZero_isQuasicoherentDModule
attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : IsReductive k H) (𝒜 : HalfFormAtlas X) (F : AdjointForm k H)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {T : BorelTorus k H Λ}
  {σ : MatrixRealisation k H} (hσ : IsSelfDual σ)
  {hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    HoCrystals (schemePrestack Y.obj)} (hE : ∀ Y, IsCrystalComparison Y (E Y))
  (hloc : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    (SmoothCrystals.fromKFlat Y.obj ⋙ DerivedCategory.Q).IsLocalization
      ((SmoothCrystals.qcQuasiIso Y.obj).inverseImage (SmoothCrystals.fromKFlat Y.obj)))
  (hpull : ∀ {Y Z : (smoothSeparatedFiniteType k).FullSubcategory} (f : Z ⟶ Y),
    Nonempty (transferKFlat f.hom ⋙ (SmoothCrystals.fromKFlat Z.obj ⋙ DerivedCategory.Q) ⋙ E Z ≅
      ((SmoothCrystals.fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y) ⋙
        (SSet.hoFunctor.map (underlyingPullback ((schemeDeRham k).map f.hom))).toFunctor))
  (hE₀ : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    Nonempty ((E Y).obj ((DerivedCategory.singleFunctor _ 0).obj (DModule.structureSheaf Y.obj)) ≅
      hoObj (structureSheaf (schemePrestack Y.obj).deRham)))
  {J : HoCrystals (localFibre hL (identity (heckeColour.{u} 0)))} {κ : Λ →+ ℤ}

include hE in
/-- The chains at which a product with a crystal with the windows of a weight does not vanish have
small poles. -/
theorem hasSmallPoles_of_not_vanishesAt_mul (hκ : T.IsDominant κ)
    (hJ : ∀ {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V)
      (hs : IsCoordinate X.hom s), HasWeightWindows hV hs hH 𝒜 F hL T hσ E J κ)
    {c : SheafClasses (localFibre hL (identity (heckeColour.{u} 0))).deRham} {K : Type u} [Field K]
    [Algebra k K] [IsAlgClosed K] {z : (localFibre hL (identity (heckeColour.{u} 0))).obj}
    (e : z.1.chain.algebra ≅ CommAlgCat.of k K)
    (hz : ¬ MainEquivalence.VanishesAt (c * sheafClass J.as.as) z) :
    HasSmallPoles T κ z.1.chain :=
  hasSmallPoles_of_hasWeightWindows hH 𝒜 F T hσ hE hκ hJ e fun h => hz <| by
    have h' : MainEquivalence.VanishesAt (sheafClass J.as.as) z :=
      ⟨z, (CommAlgCat.algEquivOfIso e).toMulEquiv.isField (Field.toIsField K), ⟨𝟙 z⟩, fun N hN =>
        (vanishesAt_iff_zeroOver.1 h).of_iso (Prestack.sheafClass_eq_iff.1 hN.symm).some⟩
    exact Fin.prod_univ_two ![c, _] ▸ MainEquivalence.VanishesAt.prod (i := 1) h'

variable [LocallyOfFinitePresentation (hopfGroup k H).hom]
  [InnerFibration (automorphicFamily.proj k H X)]

include hE hloc hpull hE₀ in
/-- **The step with a label in a standard join** has the value of the weight, smooth locally. -/
theorem agreeLocally_toLabel (hκ : T.IsDominant κ)
    (hJ : ∀ {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V)
      (hs : IsCoordinate X.hom s), HasWeightWindows hV hs hH 𝒜 F hL T hσ E J κ)
    {l : SheafClasses (schemePrestack X).deRham} {n : ℕ} {x z : TwistedHo k H X}
    {j : Fin (n + 1)} {χ : x ⟶ z}
    (hχ : (twistedIndex k H X).IsStronglyCocartesian (SatakeTheory.positionMap (steps (n + 1)) j) χ)
    (hx : (twistedIndex k H X).obj x = steps (n + 1))
    (hz : (twistedIndex k H X).obj z = FactorisationOperad.single (heckeColour.{u} 0))
    (hzl : pullbackClass (chainsIso hL (identity (heckeColour.{u} 0))).hom
      (crystalClass hL hz (alone (heckeColour.{u} 0))) =
        pullbackClass (deRhamMap (stepPoint hL)) l * sheafClass J.as.as)
    {w : (localFibre hL (joinOperation.{u} n)).obj}
    (hw : IsStandard hL T κ (ownLabel n) (reaches_ownLabel n) w)
    [Algebra.Smooth k ((localFibre hL _).p.obj w)] :
    AgreeLocally
      (pullbackClass (deRhamMap ((pointsTo w).comp (localTransport hL (toLabel.{u} n j))))
        (pullbackClass (chainsIso hL (colourIdentity (steps (n + 1)) j)).hom
          (crystalClass hL hx j)))
      (weightValue T κ l (labelPoint hL (j : Fin (n + 1)) w)) := by
  refine .of_smooth fun p => ?_
  obtain ⟨B, f, q, V, s, hf, rfl, hV, hs, hl⟩ :=
    exists_smooth_le_preimage (labelPoint hL (j : Fin (n + 1)) w) p
  obtain ⟨w', m, e', hm', hm, hp⟩ :=
    exists_smooth_map (X := localFibre hL (joinOperation.{u} n)) w f hf q
  have h₁ : testHom ((localFibre hL _).p.map m) ≫ labelPoint hL (j : Fin (n + 1)) w =
      labelPoint hL (j : Fin (n + 1)) w' :=
    labelPoint_map hL (ρ := joinOperation.{u} n) (j : Fin (n + 1)) m
  refine ⟨_, _, hm, hp, ?_⟩
  rw [alongMap_map_comp, alongMap_weightValue, h₁]
  have hu := (hw.of_hom m).isCocharacterStep_toLabel (j := j) (V := V) (by
    rw [← h₁, hm', PuncturedDiscData.testHom_comp, Category.assoc]
    exact le_preimage_comp _ hl)
  have := ClassicalPrestack.smooth_of_smooth_map (X := localFibre hL (joinOperation.{u} n))
    (m := m) hm
  have e := (localTransport hL (toLabel.{u} n j)).w_obj w'
  have : Algebra.Smooth k
      ((localFibre hL _).p.obj ((localTransport hL (toLabel.{u} n j)).obj w')) := e ▸ this
  refine AgreeLocally.of_points (G := localTransport hL (toLabel.{u} n j)) (a := w') ?_
  intro q
  obtain ⟨v, μ, hμ, hq, hv⟩ := exists_class_eq_of_member hH 𝒜 F hσ hE hloc hpull hE₀ hκ hJ hχ hx hz
    hzl hV hs hu q
  have h₂ := labelPoint_of_hom (toLabel.{u} n j) (0 : Fin 1) μ
  exact ⟨v, μ, hμ, hq, hv.trans ((congrArg (weightValue T κ l) h₂.symm).trans
    (alongMap_weightValue T κ l _ _).symm)⟩

variable [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]
  (hA : IsCoCartesianFibration (automorphicFamily.proj k H X))

include hH hE hA in
/-- **The join at a standard chain** is the product of its steps. -/
theorem pullbackClass_join_eq_prod (hκ : T.IsDominant κ)
    (hJ : ∀ {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V)
      (hs : IsCoordinate X.hom s), HasWeightWindows hV hs hH 𝒜 F hL T hσ E J κ)
    {c : SheafClasses (localFibre hL (identity (heckeColour.{u} 0))).deRham} {n : ℕ}
    {x y : TwistedHo k H X} {θ : x ⟶ y}
    (hθ : (twistedIndex k H X).IsStronglyCocartesian (joinSteps.{u + 1} n (Equiv.refl _)) θ)
    (hx : (twistedIndex k H X).obj x = steps (n + 1))
    (hy : (twistedIndex k H X).obj y = FactorisationOperad.single (heckeColour.{u} n))
    (hz : ∀ j : Fin (n + 1), ∃ (z : TwistedHo k H X) (χ : x ⟶ z)
      (hz : (twistedIndex k H X).obj z = FactorisationOperad.single (heckeColour.{u} 0)),
        (twistedIndex k H X).IsStronglyCocartesian (SatakeTheory.positionMap (steps (n + 1)) j) χ ∧
          pullbackClass (chainsIso hL (identity (heckeColour.{u} 0))).hom
            (crystalClass hL hz (alone (heckeColour.{u} 0))) = c * sheafClass J.as.as)
    {w : (localFibre hL (joinOperation.{u} n)).obj}
    (hw : IsStandard hL T κ (ownLabel n) (reaches_ownLabel n) w)
    [Algebra.Smooth k ((localFibre hL _).p.obj w)] :
    pullbackClass (deRhamMap ((pointsTo w).comp (localTransport hL
      (toOutputIdentity (0 : Fin 1) (joinSteps.{u + 1} n (Equiv.refl _))))))
        (pullbackClass (chainsIso hL (colourIdentity (FactorisationOperad.single
          (heckeColour.{u} n)) (0 : Fin 1))).hom (crystalClass hL hy (0 : Fin 1))) =
      ∏ j : Fin (n + 1), pullbackClass (deRhamMap
        ((pointsTo w).comp (localTransport hL (toLabel.{u} n j))))
          (pullbackClass (chainsIso hL (colourIdentity (steps (n + 1)) j)).hom
            (crystalClass hL hx j)) := by
  have hr : _root_.IsReduced ((localFibre hL _).p.obj w) := isReduced_of_smooth k _
  refine pullbackClass_pointsTo_of_isStandard hL hH (Y := steps.{u + 1} (n + 1))
    (Z := FactorisationOperad.single (heckeColour.{u} n)) (f := joinSteps.{u + 1} n (Equiv.refl _))
    (c := (0 : Fin 1)) (positionMap_joinSteps.{u} n) rfl
    (j := fun a => (a : Fin (n + 1))) (fun a _ i h => ?_) hθ hx hy (w := w)
    (inferInstanceAs (Algebra.FiniteType k ((localFibre hL _).p.obj w)))
    hr (fun m _ => hw.of_hom m) (fun a {K} _ _ _ {v} e hv => ?_) fun a _ i => rfl
  · obtain ⟨h, i, rfl⟩ := h
    rfl
  · obtain ⟨z, χ, hz, hχ, h⟩ := hz a
    refine hasSmallPoles_of_member hL hH hA (S := steps.{u + 1} (n + 1)) (r := a) rfl hχ hx hz
      (fun {v} e hv => ?_) e hv
    exact hasSmallPoles_of_not_vanishesAt_mul hH 𝒜 F hσ hE hκ hJ e (h ▸ hv)

include hloc hpull hE₀ hE hA in
/-- **The join at the image of a standard chain** is the product of the values of the weight at the
labels, smooth locally. -/
theorem agreeLocally_of_isStandard (hκ : T.IsDominant κ)
    (hJ : ∀ {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V)
      (hs : IsCoordinate X.hom s), HasWeightWindows hV hs hH 𝒜 F hL T hσ E J κ)
    {l : SheafClasses (schemePrestack X).deRham} {n : ℕ} {x y : TwistedHo k H X} {θ : x ⟶ y}
    (hθ : (twistedIndex k H X).IsStronglyCocartesian (joinSteps.{u + 1} n (Equiv.refl _)) θ)
    (hx : (twistedIndex k H X).obj x = steps (n + 1))
    (hy : (twistedIndex k H X).obj y = FactorisationOperad.single (heckeColour.{u} n))
    (hz : ∀ j : Fin (n + 1), ∃ (z : TwistedHo k H X) (χ : x ⟶ z)
      (hz : (twistedIndex k H X).obj z = FactorisationOperad.single (heckeColour.{u} 0)),
        (twistedIndex k H X).IsStronglyCocartesian (SatakeTheory.positionMap (steps (n + 1)) j) χ ∧
          pullbackClass (chainsIso hL (identity (heckeColour.{u} 0))).hom
            (crystalClass hL hz (alone (heckeColour.{u} 0))) =
              pullbackClass (deRhamMap (stepPoint hL)) l * sheafClass J.as.as)
    {w : (localFibre hL (joinOperation.{u} n)).obj}
    (hw : IsStandard hL T κ (ownLabel n) (reaches_ownLabel n) w)
    {v : (localFibre hL (outputPart (joinOperation.{u} n))).obj}
    (i : (localTransport hL (toOutputPart (joinOperation.{u} n))).obj w ≅ v)
    [Algebra.Smooth k ((localFibre hL _).p.obj v)] :
    AgreeLocally (pullbackClass (deRhamMap (pointsTo v))
      (pullbackClass (chainsIso hL (colourIdentity (FactorisationOperad.single
        (heckeColour.{u} n)) (0 : Fin 1))).hom (crystalClass hL hy (0 : Fin 1))))
      (∏ i : Fin (n + 1), weightValue T κ l (labelPoint hL (i : Fin (n + 1)) v)) := by
  have := smooth_of_localTransport_iso i
  have h := AgreeLocally.prod (s := Finset.univ) fun j _ =>
    let ⟨z, χ, hz, hχ, h⟩ := hz j
    agreeLocally_toLabel hH 𝒜 F hσ hE hloc hpull hE₀ hκ hJ hχ hx hz h hw
  rw [← pullbackClass_join_eq_prod hH 𝒜 F hσ hE hA hκ hJ hθ hx hy hz hw] at h
  let o := toOutputPart (joinOperation.{u} n)
  have h' := h.map (eqToHom ((localTransport hL o).w_obj w).symm ≫ (localFibre hL _).p.map i.hom)
  refine (congrArg₂ AgreeLocally (alongMap_of_hom (G := localTransport hL o) i.hom _)
    ((map_prod _ _ _).trans (Finset.prod_congr rfl fun j _ => ?_))).mp h'
  exact (alongMap_weightValue T κ l _ _).trans
    (congrArg (weightValue T κ l) (labelPoint_of_hom o (j : Fin (n + 1)) i.hom))

include hloc hpull hE₀ hE hA in
/-- **The join at the outer part of a standard chain** is the product of the values of the weight at
the labels, smooth locally. -/
theorem agreeLocally_join (hκ : T.IsDominant κ)
    (hJ : ∀ {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V)
      (hs : IsCoordinate X.hom s), HasWeightWindows hV hs hH 𝒜 F hL T hσ E J κ)
    {l : SheafClasses (schemePrestack X).deRham} {n : ℕ} {x y : TwistedHo k H X} {θ : x ⟶ y}
    (hθ : (twistedIndex k H X).IsStronglyCocartesian (joinSteps.{u + 1} n (Equiv.refl _)) θ)
    (hx : (twistedIndex k H X).obj x = steps (n + 1))
    (hy : (twistedIndex k H X).obj y = FactorisationOperad.single (heckeColour.{u} n))
    (hz : ∀ j : Fin (n + 1), ∃ (z : TwistedHo k H X) (χ : x ⟶ z)
      (hz : (twistedIndex k H X).obj z = FactorisationOperad.single (heckeColour.{u} 0)),
        (twistedIndex k H X).IsStronglyCocartesian (SatakeTheory.positionMap (steps (n + 1)) j) χ ∧
          pullbackClass (chainsIso hL (identity (heckeColour.{u} 0))).hom
            (crystalClass hL hz (alone (heckeColour.{u} 0))) =
              pullbackClass (deRhamMap (stepPoint hL)) l * sheafClass J.as.as)
    {v : (localFibre hL (outputPart (joinOperation.{u} n))).obj}
    (hv : IsStandardEnd hL T κ (ownLabel n) (reaches_ownLabel n) v)
    [Algebra.Smooth k ((localFibre hL _).p.obj v)] :
    AgreeLocally (pullbackClass (deRhamMap (pointsTo v))
      (pullbackClass (chainsIso hL (colourIdentity (FactorisationOperad.single
        (heckeColour.{u} n)) (0 : Fin 1))).hom (crystalClass hL hy (0 : Fin 1))))
      (∏ i : Fin (n + 1), weightValue T κ l (labelPoint hL (i : Fin (n + 1)) v)) := by
  refine .of_smooth fun p => ?_
  obtain ⟨R, x', hx', f, μ, hμ, hf⟩ := hv
  obtain ⟨v', m, w, μ', hμ', ⟨i⟩, hm, hp⟩ := exists_smooth_rooted hL hH rfl
    (C := (f.units (ownLabel n) (reaches_ownLabel n)).chain T κ) rfl μ
      (hμ.trans (Category.id_comp _).symm) p
  have hw : IsStandard hL T κ (ownLabel n) (reaches_ownLabel n) w := ⟨R, x', hx', f, μ', hμ', hf⟩
  refine ⟨_, (localFibre hL (outputPart (joinOperation.{u} n))).p.map m, hm, hp, ?_⟩
  have := ClassicalPrestack.smooth_of_smooth_map
    (X := localFibre hL (outputPart (joinOperation.{u} n))) (m := m) hm
  refine (congrArg₂ AgreeLocally (alongMap_map m _)
    ((map_prod _ _ _).trans (Finset.prod_congr rfl fun j _ => ?_))).mpr
      (agreeLocally_of_isStandard hH 𝒜 F hσ hE hloc hpull hE₀ hA hκ hJ hθ hx hy hz hw i)
  exact (alongMap_weightValue T κ l _ _).trans (congrArg (weightValue T κ l)
    (labelPoint_map hL (ρ := outputPart (joinOperation.{u} n)) (j : Fin (n + 1)) m))

end MainEquivalence

end
