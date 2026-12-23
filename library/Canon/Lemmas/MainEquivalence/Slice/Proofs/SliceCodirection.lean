import Canon.Lemmas.LanglandsSatake.Convolution.LiftLinear
import Canon.Lemmas.MainEquivalence.Action.Proofs.KernelFunctors
import Canon.Lemmas.MainEquivalence.Action.Proofs.LinearLanglands
import Canon.Lemmas.MainEquivalence.DirectImage.Proofs.ProductImages
import Canon.Lemmas.MainEquivalence.Eigenobjects.Proofs.AffineFamilies
import Canon.Lemmas.MainEquivalence.Eigenobjects.Proofs.Linear
import Canon.Lemmas.MainEquivalence.Slice.FamilyWeights
import Canon.Lemmas.MainEquivalence.Slice.Proofs.OrbitCrystals
import Canon.Lemmas.MainEquivalence.Slice.Proofs.SliceFixedFunctions

/-!
# Values at slice families do not vary along the curve

A torus acts on the maps from a family of local systems.  The left adjoint of a Langlands functor
takes the structure sheaf of the family to a half-twisted crystal, whose values at representations
are finite along the curve over the functions on the family.  The torus acts on these values.  So
they are finite over the invariant functions, if each weight has one generator over these.  This
applies to slice families, over their invariant parameters.

## Main results

* `SatakeTheory.MainEquivalence.hasNoCodirectionFor_of_mapAction`: families with a torus action.
* `SatakeTheory.MainEquivalence.hasNoCodirection_of_sliceFamily`: slice families.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Simplicial SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsTheory ClassicalLanglands MonoidalCategory
  LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor MainEquivalence
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj} {L : StackLine (bunStack X (hopfGroup k H))}
  {b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hC : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  (hG : HopfAlgebra.IsReductive k H)

section

variable {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
  (automorphicFamily.proj k H X) S} (hb : IsColourValue hS hC b)

include hG hb

/-- Values of colours preserve coproducts. -/
theorem preservesCoproducts_valuesAlong
    (O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌) (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (valuesAlong b O) :=
  FurtherTheory.StableHomotopy.preservesCoproducts.{u, u + 1} (hC := isStableCategory_halfTwisted L)
    (hD := isStableCategory_qcoh _) (isCocomplete_halfTwisted L)
    (PresentableObj.preservesSmallColimits_comp ((hb.preservesColimitsInEachVariable hG).2 O)
      (preservesSmallColimits_negatedSheaves_ι (prodNegCentre (k := .of k) L _)
        (prodNegCentre_mul_self L _))) J

/-- **Crystals that do not vary along the curve** are closed under isomorphisms. -/
theorem HasNoCodirectionFor.of_iso [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    {A : Type u} [CommRing A] [Algebra k A]
    {N N' : StableHomotopy (isStableCategory_halfTwisted L)} (e : N ≅ N')
    {α : A →ₐ[k] End ((ofHalfTwisted L).obj N)} {α' : A →ₐ[k] End ((ofHalfTwisted L).obj N')}
    (h : ∀ a, α a ≫ (ofHalfTwisted L).map e.hom = (ofHalfTwisted L).map e.hom ≫ α' a)
    (hα' : HasNoCodirectionFor η b α') : HasNoCodirectionFor η b α := by
  intro V c hV O hO β hβ z _ χ ξ hξ v g D w m hD
  obtain ⟨β', hβ'⟩ := exists_valuesAction hG hb O α'
  refine hα' hV hO β' hβ' ((Joint.isCharacteristic_iff_of_iso ((valuesAlong b O).mapIso e)
    fun a => ?_).1 hξ) g D m hD
  obtain ⟨f, hf⟩ := (ofHalfTwisted L).map_surjective (α a)
  obtain ⟨f', hf'⟩ := (ofHalfTwisted L).map_surjective (α' a)
  rw [hβ a f hf, hβ' a f' hf', Functor.mapIso_hom, ← Functor.map_comp, ← Functor.map_comp]
  refine congrArg _ ((ofHalfTwisted L).map_injective ?_)
  rw [Functor.map_comp, Functor.map_comp, hf, hf', h]

end

variable {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  [ConnectedSpace (PrimeSpectrum Hd)] {B : HopfAlgebra.BorelTorus k H Λ}
  (hGd : HopfAlgebra.IsReductive k Hd) {B' : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  (hη : IsClassifyingStack k Hd η) (hL : IsDetLine L) (hS : IsSatakeMap B B' η S)
  {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (Prestack.point k)}
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
  (hc : SSet.PreservesSmallColimits.{u} c) (hc' : HasLanglandsLaws η S coeff c)
  {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
    StableHomotopy (isStableCategory_halfTwisted L)}
  (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (localSystems X BG)) c)
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

include hG hGd hη hL hS hc hc' adj

/-- **Values at families of local systems on which a torus acts** do not vary along the curve, over
the invariants. -/
theorem exists_hasNoCodirectionFor_of_mapAction {P : ClassicalPrestack k}
    (f : P.animatedPoints ⟶ (localSystems X BG).obj) {A : P.obj} {M : Type u} [AddCommGroup M]
    (T : MapAction P A M) {A₀ : Type u} [CommRing A₀] [IsNoetherianRing A₀] [Algebra k A₀]
    [Algebra A₀ (P.p.obj A)] [IsScalarTower k A₀ (P.p.obj A)]
    (hA₀ : ∀ {C : P.obj} (t : Multiplicative M →* P.p.obj C) (m : A ⟶ C) a,
      (P.p.map (T.move t m)).hom (algebraMap A₀ (P.p.obj A) a) =
        (P.p.map m).hom (algebraMap A₀ (P.p.obj A) a)) {y : M → P.p.obj A}
    (hy : ∀ w, ∀ {C : P.obj} (t : Multiplicative M →* P.p.obj C) (m : A ⟶ C),
      (P.p.map (T.move t m)).hom (y w) = t (.ofAdd w) * (P.p.map m).hom (y w))
    (hy' : Submodule.span A₀ (Set.range y) = ⊤) (hb : IsColourValue hS.1 hC b) :
    ∃ (Q : StableHomotopy (isStableCategory_qcoh (pointSlice _ (imagePoint f A))) ⥤
        StableHomotopy (isStableCategory_qcoh (localSystems X BG)))
      (_ : hoPull (pointSlice.toBase _ (imagePoint f A)) ⊣ Q),
      ∀ α : A₀ →ₐ[k] End ((ofHalfTwisted L).obj (e.obj (Q.obj (CoarseFunctor.unitObject _)))),
        (∀ a, α a = (ofHalfTwisted L).map (e.map (Q.map ((functionValues (initialPoint f A)
          (isStronglyInitial_initialPoint f A)).symm (algebraMap A₀ (P.p.obj A) a))))) →
            HasNoCodirectionFor η b α := by
  have : Algebra.Smooth k Hd := hGd.1
  have hLS := isPerfectArtinStack_localSystems (X := X) hGd hη
  obtain ⟨D, ψ, hψ, hD, hQ⟩ := exists_classicalImages hLS.1.2.1 f
  obtain ⟨Q, adjQ, u, hu⟩ := hQ A
  refine ⟨Q, adjQ, fun α hα {V c} hV => hasNoCodirectionFor_of_isFiniteAlong hG
    (fun hV O hO β hβ => ?_) hV⟩
  have : e.Linear k := linear_leftAdjoint_of_hasLanglandsLaws hG hGd hη hL hS hc' adj
  have : Q.Additive := adjQ.right_adjoint_additive
  have : Q.Linear k := adjQ.linear_rightAdjoint
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_halfTwisted L) (hD := isStableCategory_qcoh (localSystems X BG)) hc
  have : e.Additive := adj.left_adjoint_additive
  have := linear_valuesAlong hG hb O
  obtain ⟨_, _⟩ := exists_isTriangulated_valuesAlong hG hb O
  let Φ := e ⋙ valuesAlong b O
  let φ := functionValues (initialPoint f A) (isStronglyInitial_initialPoint f A)
  let δ := ((Q ⋙ Φ).mapEndAlgHom (CoarseFunctor.unitObject _)).comp φ.symm.toAlgHom
  obtain ⟨w, -, -, hw, -⟩ := exists_chart_of_discretePoint (isStronglyInitial_initialPoint f A)
  obtain ⟨c₁, e₁, adj₁, hc₁, hP⟩ := exists_labelledAdjoint hG hGd hη hL hS hc hc' adj hC 0
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} 0)))
    (hD := isStableCategory_qcoh (localSystemsWithTuples X BG (Labels.{u} 0)))
    hc₁.preservesSmallColimits
  let P₁ : StableHomotopy (isStableCategory_qcoh (prod (localSystems X BG)
    (tuplesDeRham X (Labels.{u} 0)))) ⥤ _ := e₁
  have : P₁.Additive := adj₁.left_adjoint_additive
  obtain ⟨Q₁, _, hP'⟩ := exists_isLabelledPair_pushforward (P₁ := P₁) hP hLS hw adjQ
  have hδ : Joint.IsFiniteAlong δ (openTuples X (Labels.{u} 0)) :=
    isFiniteAlong_of_isLabelledPair hG hη (hS := hS) hP' hw hb (Iso.refl _) hV hO fun g => ⟨φ g,
      congrArg (valuesAlong b O).map ((congrArg (Q ⋙ e).map (φ.symm_apply_apply g)).trans
        ((Category.id_comp _).trans (Category.comp_id _)).symm)⟩
  have := adj.leftAdjoint_preservesColimits.1 (J := Discrete M)
  have := preservesCoproducts_valuesAlong hG hb O M
  have h := hδ.of_mapAction T (D := D ⋙ Φ) (α := fun C => (Φ.mapEnd _).comp (ψ C))
    (fun m b => (Φ.map_comp _ _).symm.trans ((congrArg Φ.map (hψ m b)).trans (Φ.map_comp _ _)))
    (fun {C} m {t} ht => (hD m ht).map fun c => (isColimitCofanMkObjOfIsColimit Φ _
      (fun l => D.map m ≫ ψ C (t l)) c).ofIsoColimit
        (Cofan.ext (Iso.refl _) fun l => (Category.comp_id _).trans (Φ.map_comp _ _)))
    (Φ.mapIso u)
    (fun a => (Φ.map_comp _ _).symm.trans ((congrArg Φ.map (hu a)).trans (Φ.map_comp _ _)))
    hA₀ hy hy'
  exact (congrArg (fun β => Joint.IsFiniteAlong β _)
    (AlgHom.ext fun a => hβ a _ (hα a).symm)).mpr h

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours linearColours
  monoidalLinearColours

/-- **Values at families of local systems on which a torus acts** do not vary along the curve, over
an affine of invariants. -/
theorem hasNoCodirectionFor_of_mapAction [Quasicategory (DGAlgebra k)]
    {hm : IsCoCartesianFamily (moduleFamilyProj k)} {P : ClassicalPrestack k}
    (f : P.animatedPoints ⟶ (localSystems X BG).obj) {A : P.obj} {M : Type u} [AddCommGroup M]
    (T : MapAction P A M) {S₀ : Prestack k} {x₀ : DiscretePoint S₀.proj}
    (hx₀ : IsStronglyInitial x₀.pt) [IsNoetherianRing x₀.R] {r : x₀.R ⟶ P.p.obj A}
    (hr : ∀ {C : P.obj} (t : Multiplicative M →* P.p.obj C) (m : A ⟶ C) a,
      (P.p.map (T.move t m)).hom (r.hom a) = (P.p.map m).hom (r.hom a)) {y : M → P.p.obj A}
    (hy : ∀ w, ∀ {C : P.obj} (t : Multiplicative M →* P.p.obj C) (m : A ⟶ C),
      (P.p.map (T.move t m)).hom (y w) = t (.ofAdd w) * (P.p.map m).hom (y w))
    (hy' : ∀ a, ∃ c : M →₀ x₀.R, (c.sum fun w b => r.hom b * y w) = a)
    {v : (Prestack.prod S₀ (localSystems X BG)).points _⦋0⦌}
    (hv : (Hom.points (Prestack.prod.snd S₀ (localSystems X BG))).app _ v = imagePoint f A)
    {a : Edge x₀.pt ((Hom.points (Prestack.prod.fst S₀ (localSystems X BG))).app _ v)}
    (ha : S₀.proj.app _ a.edge = (discreteEdge r).edge)
    {G : ColoursQCoh hm (pointSlice _ v) ⥤ ColoursQCoh hm (Prestack.prod S₀ (localSystems X BG))}
    (adjG : pullbackColourMap hm (pointSlice.toBase _ v) ⊣ G)
    {F : ColoursQCoh hm (Prestack.prod S₀ (localSystems X BG)) ⥤ ColoursQCoh hm (localSystems X BG)}
    (adjF : pullbackColourMap hm (Prestack.prod.snd S₀ (localSystems X BG)) ⊣ F)
    {ρ : x₀.R →ₐ[k] End (𝟙_ (ColoursQCoh hm S₀))} (hρ : Function.Surjective ρ)
    {β : x₀.R →ₐ[k] End ((ofHalfTwisted L).obj (e.obj ((toColours hm _).inv.obj
      (F.obj (G.obj (𝟙_ _))))))}
    (hβ : ∀ r, β r = (ofHalfTwisted L).map (e.map ((toColours hm _).inv.map
      (F.map ((fstAction ρ _ r).app (G.obj (𝟙_ _)))))))
    (hb : IsColourValue hS.1 hC b) : HasNoCodirectionFor η b β := by
  let σ := (functionsAt hm x₀ hx₀).symm.toAlgHom.comp ρ
  have hσ : Function.Surjective σ := (functionsAt hm x₀ hx₀).symm.surjective.comp hρ
  let _ : Algebra x₀.R (P.p.obj A) := (r.hom.comp σ).toRingHom.toAlgebra
  have : IsScalarTower k x₀.R (P.p.obj A) :=
    .of_algebraMap_eq fun c => ((r.hom.comp σ).commutes c).symm
  obtain ⟨Q, adjQ, hQ⟩ := exists_hasNoCodirectionFor_of_mapAction hG hGd hη hL hS hc hc' adj f T
    (A₀ := x₀.R) (fun t m a => hr t m (σ a)) hy (eq_top_iff.2 fun a _ => by
      obtain ⟨c, rfl⟩ := hy' a
      refine Submodule.sum_mem _ fun w _ => ?_
      obtain ⟨d, hd⟩ := hσ (c w)
      rw [← hd]
      exact Submodule.smul_mem _ d (Submodule.subset_span ⟨w, rfl⟩)) hb
  obtain ⟨κ, hκ⟩ := exists_image_iso_of_edge hx₀ f hv ha adjG adjF adjQ ρ
  have : e.Linear k := linear_leftAdjoint_of_hasLanglandsLaws hG hGd hη hL hS hc' adj
  have : e.Additive := by
    obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
      (hC := isStableCategory_halfTwisted L) (hD := isStableCategory_qcoh (localSystems X BG)) hc
    exact adj.left_adjoint_additive
  have : Q.Additive := adjQ.right_adjoint_additive
  have : Q.Linear k := adjQ.linear_rightAdjoint
  let φ := functionValues (initialPoint f A) (isStronglyInitial_initialPoint f A)
  let E := Q ⋙ e ⋙ ofHalfTwisted L
  exact fun {_ _} hV => HasNoCodirectionFor.of_iso hG hb (e.mapIso κ) (fun c => by
    rw [hβ]
    exact ((e ⋙ ofHalfTwisted L).map_comp _ _).symm.trans ((congrArg (e ⋙ ofHalfTwisted L).map
      (hκ c)).trans ((e ⋙ ofHalfTwisted L).map_comp _ _))) (hQ ((E.mapEndAlgHom _).comp
        (φ.symm.toAlgHom.comp (IsScalarTower.toAlgHom k x₀.R (P.p.obj A)))) fun _ => rfl) hV

/-- **Values at slice families** do not vary along the curve, over the invariant parameters. -/
theorem hasNoCodirection_of_sliceFamily [Quasicategory (DGAlgebra k)]
    {hm : IsCoCartesianFamily (moduleFamilyProj k)}
    (f : (classicalLocalSystems X Hd).animatedPoints ⟶ (localSystems X BG).obj) {S₀ : Prestack k}
    {x₀ : DiscretePoint S₀.proj} (hx₀ : IsStronglyInitial x₀.pt) [IsNoetherianRing x₀.R] {s : x₀.R}
    (Y : SliceFamily Hd X s) {v : (Prestack.prod S₀ (localSystems X BG)).points _⦋0⦌}
    (hv : (Hom.points (Prestack.prod.snd S₀ (localSystems X BG))).app _ v =
      (localSystemPoint f Y.family).pt)
    {a : Edge x₀.pt ((Hom.points (Prestack.prod.fst S₀ (localSystems X BG))).app _ v)}
    (ha : S₀.proj.app _ a.edge = (discreteEdge (CommAlgCat.ofHom Y.param)).edge)
    {G : ColoursQCoh hm (pointSlice _ v) ⥤ ColoursQCoh hm (Prestack.prod S₀ (localSystems X BG))}
    (adjG : pullbackColourMap hm (pointSlice.toBase _ v) ⊣ G)
    {F : ColoursQCoh hm (Prestack.prod S₀ (localSystems X BG)) ⥤ ColoursQCoh hm (localSystems X BG)}
    (adjF : pullbackColourMap hm (Prestack.prod.snd S₀ (localSystems X BG)) ⊣ F)
    {ρ : x₀.R →ₐ[k] End (𝟙_ (ColoursQCoh hm S₀))} (hρ : Function.Surjective ρ)
    {β : x₀.R →ₐ[k] End ((ofHalfTwisted L).obj (e.obj ((toColours hm _).inv.obj
      (F.obj (G.obj (𝟙_ _))))))}
    (hβ : ∀ r, β r = (ofHalfTwisted L).map (e.map ((toColours hm _).inv.map
      (F.map ((fstAction ρ _ r).app (G.obj (𝟙_ _)))))))
    (hb : IsColourValue hS.1 hC b) : HasNoCodirectionFor η b β :=
  fun {_ _} hV => hasNoCodirectionFor_of_mapAction hG hGd hη hL hS hc hc' adj
    (P := classicalLocalSystems X Hd) f (A := ⟨Y.family, trivial⟩) Y.mapAction hx₀
    (r := CommAlgCat.ofHom Y.param) (fun t m c => Y.move_param t m.hom c) (y := Y.monomial)
    (fun w _ t m => Y.move_monomial t m.hom w) Y.exists_sum_monomial hv ha adjG adjF hρ hβ hb hV

end SatakeTheory.MainEquivalence
