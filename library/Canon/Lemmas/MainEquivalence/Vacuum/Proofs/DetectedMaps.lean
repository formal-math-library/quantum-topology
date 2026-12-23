import Canon.Lemmas.MainEquivalence.Coefficients.ConstantType
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.ConstantCoefficient
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ColourCoefficient
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.HalfTwistedRetracts
import Canon.Lemmas.MainEquivalence.UnitMaps.KilledMaps
import Canon.Lemmas.MainEquivalence.Vacuum.Proofs.VacuumMaps
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.AdditiveSheaves

/-!
# The vacuum coefficient sees the maps from the vacuum object

The left adjoint of a Langlands functor takes the structure sheaf to the vacuum object, which
corepresents the vacuum coefficient.  So maps from the vacuum object are the homology of the
coefficient for the bundles of constant type, whose roots can be chosen freely, and a map of sheaves
on the bundles with a root kills them if it vanishes in this coefficient.

## Main results

* `SatakeTheory.MainEquivalence.exists_vacuumObject_equiv`: the maps from the vacuum object.
* `SatakeTheory.MainEquivalence.comp_eq_zero_of_vacuumObject`: maps that kill them.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite SSet InfinityCat DerivedGeometry
  LanglandsStatement LanglandsTheory ClassicalLanglands HopfAlgebra DerivedGeometry.Prestack Limits
open LanglandsSpectral TensorProduct MainEquivalence SatakeTheory.CoarseFunctor
open LanglandsTheory.BunPicard (inducedFunctor)
open BunUnipotent (IsFreeExtension)
open SatakeTheory.CoarseFunctor.Joint (coefficient)

namespace SatakeTheory.MainEquivalence

attribute [local instance] additiveColours StatementNotions.isAffineHom_asOver
  StatementNotions.flat_asOver StatementNotions.locallyOfFinitePresentation_asOver
  HopfAlgebra.finiteType_addMonoidAlgebra

/-- A composite that factors through retracts is zero if it is zero between them. -/
theorem comp_eq_zero_of_retracts {C : Type*} [Category* C] [HasZeroMorphisms C] {Q N N' G G' : C}
    {f : Q ⟶ N} {r : N ⟶ N'} {i : G ⟶ N} {p : N ⟶ G} {i' : G' ⟶ N'} {p' : N' ⟶ G'}
    (h : f ≫ p ≫ i = f) (h' : (i ≫ r) ≫ p' ≫ i' = i ≫ r) (hz : (f ≫ p) ≫ i ≫ r ≫ p' = 0) :
    f ≫ r = 0 := by
  rw [← h, Category.assoc, Category.assoc, ← h', ← Category.assoc, ← Category.assoc]
  simpa using hz =≫ i'

/-- A map of crystals that kills the maps from a half-twisted crystal if it comes from half-twisted
crystals kills them in any case. -/
theorem comp_eq_zero_of_halfTwisted {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k}
    {L : StackLine X} {Q : StableHomotopy (isStableCategory_halfTwisted L)} {D : Type*}
    [Category* D] [HasZeroMorphisms D]
    {T : StableHomotopy (isStableCategory_qcoh (squareRootGerbe L).deRham) ⥤ D}
    (h : ∀ {G G' : StableHomotopy (isStableCategory_halfTwisted L)} (g : Q ⟶ G) (s : G ⟶ G'),
      T.map ((ofHalfTwisted L).map s) = 0 → g ≫ s = 0)
    {N N' : StableHomotopy (isStableCategory_qcoh (squareRootGerbe L).deRham)}
    (f : (ofHalfTwisted L).obj Q ⟶ N) (r : N ⟶ N') (hr : T.map r = 0) : f ≫ r = 0 := by
  have hst := isStableCategory_qcoh (squareRootGerbe L).deRham
  let : Preadditive (SSet.hoFunctor.obj (Prestack.QCoh (squareRootGerbe L).deRham :
    SSet.{u + 1})) := inferInstanceAs (Preadditive (StableHomotopy hst))
  have : IsIdempotentComplete (StableHomotopy hst) :=
    InfinityCat.isIdempotentComplete_of_stable.{u, u + 1} hst (Prestack.isCocomplete_qcoh _)
  have key (Z : StableHomotopy hst) := exists_negatedPart (C := StableHomotopy hst)
    (t := fun F => involutionClass L F.as.as) (fun f => involutionClass_naturality L f)
    (fun F => involutionClass_comp_self L F.as.as) (Prestack.isIso_id_add_id _) Z
  have neg {Z : StableHomotopy hst} {G : StableHomotopy (isStableCategory_halfTwisted L)}
      (f : (ofHalfTwisted L).obj G ⟶ Z) : f ≫ involutionClass L Z.as.as = -f :=
    (involutionClass_naturality L f).trans ((congrArg (· ≫ f)
      ((mem_halfTwisted_iff_eq_neg L ((ofHalfTwisted L).obj G)).1 G.as.as.2)).trans
        ((Preadditive.neg_comp _ f).trans (congrArg _ (Category.id_comp f))))
  obtain ⟨G, i, p, -, hG, h₁⟩ := key N
  obtain ⟨G', i', p', -, hG', h₂⟩ := key N'
  let M : StableHomotopy (isStableCategory_halfTwisted L) :=
    SSet.hoObj ⟨G.as.as, (mem_halfTwisted_iff_eq_neg L G).2 hG⟩
  let M' : StableHomotopy (isStableCategory_halfTwisted L) :=
    SSet.hoObj ⟨G'.as.as, (mem_halfTwisted_iff_eq_neg L G').2 hG'⟩
  obtain ⟨g, hg⟩ := (ofHalfTwisted L).map_surjective (Y := M) (f ≫ p)
  obtain ⟨s, hs⟩ := (ofHalfTwisted L).map_surjective (X := M) (Y := M') (i ≫ r ≫ p')
  have hz : g ≫ s = 0 := h g s ((congrArg T.map hs).trans ((T.map_comp i (r ≫ p')).trans
    ((congrArg (T.map i ≫ ·) ((T.map_comp r p').trans ((congrArg (· ≫ T.map p') hr).trans
      zero_comp))).trans comp_zero)))
  refine comp_eq_zero_of_retracts (h₁ f (neg f)) (h₂ (i ≫ r) (neg (G := M) (i ≫ r))) ?_
  exact (congrArg₂ (· ≫ ·) hg hs).symm.trans (((ofHalfTwisted L).map_comp g s).symm.trans
    ((congrArg (ofHalfTwisted L).map hz).trans ((ofHalfTwisted L).map_zero _ _)))

/-- Maps from an object that are seen by a functor are seen by it after an equivalence. -/
theorem comp_eq_zero_of_isEquivalence {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [HasZeroMorphisms C] [HasZeroMorphisms D] [HasZeroMorphisms E] (W : C ⥤ D) [W.IsEquivalence]
    {T : C ⥤ E} {Q : C} (h : ∀ {N N' : C} (f : Q ⟶ N) (g : N ⟶ N'), T.map g = 0 → f ≫ g = 0)
    {N N' : D} (f : W.obj Q ⟶ N) (g : N ⟶ N') (hg : (W.inv ⋙ T).map g = 0) : f ≫ g = 0 := by
  have h₁ : W.asEquivalence.unit.app Q ≫ W.inv.map f ≫ W.inv.map g = 0 :=
    (Category.assoc _ _ _).symm.trans (h _ _ hg)
  exact W.inv.map_injective ((W.inv.map_comp f g).trans
    ((((cancel_epi _).1 (h₁.trans comp_zero.symm))).trans (W.inv.map_zero _ _).symm))

section Corepresented

universe w

variable {Z C W D : Type*} [Category* Z] [Preadditive Z] [Category* C] [Preadditive C] [Category* W]
  [Category* D] {R : Type*} [Ring R] {J : Z ⥤ W} {K : W ⥤ D} {T : D ⥤ ModuleCat.{w} R}

/-- A left adjoint carries corepresenting objects to such. -/
theorem exists_addEquiv_of_adjunction {r : Z ⥤ C} {l : C ⥤ Z} [l.Additive] (A : l ⊣ r) {O : C}
    (h : ∃ φ : ∀ N, (O ⟶ r.obj N) ≃+ (J ⋙ K ⋙ T ⋙ forget₂ _ AddCommGrpCat.{w}).obj N,
      ∀ {N N'} (f : N ⟶ N') (x), φ N' (x ≫ r.map f) =
        (J ⋙ K ⋙ T ⋙ forget₂ _ AddCommGrpCat.{w}).map f (φ N x)) :
    ∃ θ : ∀ N, (l.obj O ⟶ N) ≃+ T.obj (K.obj (J.obj N)), ∀ {N N'} (f : N ⟶ N') (x : l.obj O ⟶ N),
      θ N' (x ≫ f) = T.map (K.map (J.map f)) (θ N x) := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨fun N => (A.homAddEquiv _ N).trans (φ N), fun f x =>
    (congrArg (φ _) (A.homEquiv_naturality_right x f)).trans (hφ f _)⟩

/-- The functor sees the maps from the object that corepresents it. -/
theorem comp_eq_zero_of_addEquiv [HasZeroMorphisms D] [T.PreservesZeroMorphisms] {y : Z}
    (h : ∃ θ : ∀ N, (y ⟶ N) ≃+ T.obj (K.obj (J.obj N)), ∀ {N N'} (f : N ⟶ N') (x : y ⟶ N),
      θ N' (x ≫ f) = T.map (K.map (J.map f)) (θ N x)) {N N' : Z} (f : y ⟶ N) (g : N ⟶ N')
    (hg : K.map (J.map g) = 0) : f ≫ g = 0 := by
  obtain ⟨θ, hθ⟩ := h
  refine (θ N').injective ?_
  rw [hθ, hg, T.map_zero, map_zero]
  rfl

end Corepresented

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  (hGd : HopfAlgebra.IsReductive k Hd) (hη : IsClassifyingStack k Hd η)
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
  (hc : SSet.PreservesSmallColimits.{u} c) (hc' : HasLanglandsLaws η S coeff c)
  {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
    StableHomotopy (isStableCategory_halfTwisted L)}
  (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (localSystems X BG)) c)

include hGd hη hc hc' adj in
/-- The vacuum object is the image of the unit under a left adjoint of the vacuum coefficient. -/
theorem exists_leftAdjoint_coeff :
    ∃ (l : StableHomotopy (isStableCategory_qcoh (point k)) ⥤
        StableHomotopy (isStableCategory_halfTwisted L)) (_ : l.Additive),
      Nonempty (l ⊣ StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _)
        coeff) ∧ l.obj (unitObject (point k)) = e.obj (unitObject (localSystems X BG)) := by
  have : Algebra.Smooth k Hd := hGd.1
  obtain ⟨Γ, -, ⟨adjΓ⟩, hΓ⟩ := exists_areNaturallyEquivalent_sections
    (isPerfectArtinStack_localSystems (X := X) hGd hη) hc'
  obtain ⟨j⟩ := StableHomotopy.nonempty_iso (hC := isStableCategory_halfTwisted L)
    (hD := isStableCategory_qcoh _) hΓ
  rw [StableHomotopy.map_comp (hD := isStableCategory_qcoh (localSystems X BG))] at j
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_halfTwisted L) (hD := isStableCategory_qcoh (localSystems X BG)) hc
  have : e.Additive := adj.left_adjoint_additive
  exact ⟨hoPull (toPoint (localSystems X BG)) ⋙ e, inferInstance,
    ⟨(adjΓ.comp adj).ofNatIsoRight j.symm⟩,
    congrArg e.obj (hoPull_obj_unitObject (toPoint (localSystems X BG)))⟩

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.Pinning k H Λ} {F : SchemeTorsor P.toBorelTorus.torusGroup X}
  -- the data of the vacuum coefficient
  {M : ModuleCat.{u} k} [Module.Invertible k M]
  (i₀ : StackLine.Iso ((StackLine.constant (bunUnipotentStack P.toBorelTorus X F) M).tensor
    (StackLine.constant (bunUnipotentStack P.toBorelTorus X F) M))
      (L.pullback (bunUnipotentToBunGroup P.toBorelTorus X F)))
  {χ : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.affineLine k).toBasedCategory}
  {E : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} {δ : ℤ}
  (hE : IsExponentialCrystal E)
  (hcoeff : IsTwistedCohomology ((halfTwisted L).ι ≫ Prestack.underlyingPullback
    (ClassicalPrestack.deRhamMap (rootSection (bunUnipotentToBunGroup P.toBorelTorus X F) i₀)))
      ((Prestack.underlyingPullback (ClassicalPrestack.deRhamMap χ)).app _ E) (2 * δ) coeff)
  -- an atlas of the bundles of constant type, and roots
  {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.toBorelTorus.borel}
  (hinj : Function.Injective P.toBorelTorus.productHom)
  (hr : ∀ f, P.toBorelTorus.productHom (r f) = f ⊗ₜ[k] 1)
  {R : BunPoint X P.toBorelTorus.borelGroup ⥤ (squareRootGerbe L).obj}
  (i : R ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X P.toBorelTorus.borelInclusion)
  {b : BundlesOfType X (groupMap r) (constantType F)}
  (hb : IsFreeAtlas (BundlesOfType.toAlgebra X (groupMap r) (constantType F)) b)
  {n : ℕ} {x : Fin n → b.right.algebra} (hx : IsFreeExtension b.hom.map x)
  [Algebra.Smooth k ((squareRootGerbe L).p.obj (R.obj b.right))]

include hG hE hcoeff hb hx in
/-- **The vacuum coefficient** is the homology of the coefficient for the bundles of constant type,
naturally. -/
theorem exists_constantType_addEquiv :
    ∃ φ : ∀ N : StableHomotopy (isStableCategory_halfTwisted L), (unitObject (point k) ⟶
        (StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) coeff).obj
          N) ≃+ (ofHalfTwisted L ⋙ coefficient (X := squareRootGerbe L) (R.obj b.right)
            (Algebra.ofId k _) ((i.inv.app b.right).map (lineValue χ
              ((constantTypeFunctor hinj hr F).obj b))) ⋙ DerivedCategory.homologyFunctor
                (ModuleCat.{u} (differentialOperators k k)) (2 * δ) ⋙
                  forget₂ _ AddCommGrpCat.{u}).obj N,
      ∀ {N N'} (f : N ⟶ N') (x), φ N' (x ≫ (StableHomotopy.map (isStableCategory_halfTwisted L)
        (isStableCategory_qcoh _) coeff).map f) =
          (ofHalfTwisted L ⋙ coefficient (X := squareRootGerbe L) (R.obj b.right)
            (Algebra.ofId k _) ((i.inv.app b.right).map (lineValue χ
              ((constantTypeFunctor hinj hr F).obj b))) ⋙ DerivedCategory.homologyFunctor
                (ModuleCat.{u} (differentialOperators k k)) (2 * δ) ⋙
                  forget₂ _ AddCommGrpCat.{u}).map f (φ N x) := by
  let a := (constantTypeFunctor hinj hr F).obj b
  have := isEquivalence_constantTypeFunctor hinj hr F
  have ha : IsFreeAtlas (BunUnipotentPoint.toAlgebra P.toBorelTorus X F) a :=
    hb.map_of_isEquivalence (F := constantTypeFunctor hinj hr F)
      (show _ ≅ BundlesOfType.toAlgebra X (groupMap r) (constantType F) from Iso.refl _)
  have h := bunUnipotent_points_small_contractible hG P.toBorelTorus X F
  let θ : (R.obj b.right).point ≅ (unipotentRoot i₀ a).point := i.app b.right
  have h' : Algebra.Smooth k ((squareRootGerbe L).p.obj (R.obj b.right)) := inferInstance
  have : Algebra.Smooth k ((bunUnipotentStack P.toBorelTorus X F).p.obj a) :=
    @Algebra.Smooth.of_equiv _ _ _ _ _ _ _ _ h'
      (CommAlgCat.algEquivOfIso ((bunStack X (hopfGroup k H)).p.mapIso θ))
  let T := DerivedCategory.homologyFunctor (ModuleCat.{u} (differentialOperators k k)) (2 * δ) ⋙
    forget₂ _ AddCommGrpCat.{u}
  have hφ := Joint.exists_twistedCohomology_equiv (Y := bunUnipotentStack P.toBorelTorus X F) hE
    (a₀ := a) ha h.1 h.2 (isStableCategory_halfTwisted L) hcoeff
  let p := rootSection (bunUnipotentToBunGroup P.toBorelTorus X F) i₀
  let C := coefficient (X := bunUnipotentStack P.toBorelTorus X F) a (Algebra.ofId k _)
    (lineValue χ a)
  refine exists_natural_addEquiv_of_iso (O := unitObject (point k))
    (c := StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) coeff)
    (S := StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _)
      ((halfTwisted L).ι ≫ underlyingPullback (ClassicalPrestack.deRhamMap p)) ⋙ C ⋙ T) hφ ?_
  obtain ⟨σ, -⟩ := hx.exists_iso_mvPolynomial (A := (constantType F).algebra)
  obtain ⟨m, hm⟩ := exists_rootIso ((bunStack X (hopfGroup k H)).p.mapIso θ ≪≫ σ.symm) θ
  have hp : (squareRootGerbe L).p.map m = (i.hom.app b.right).map :=
    congrArg (bunStack X (hopfGroup k H)).p.map hm
  have : IsIso ((squareRootGerbe L).p.map m) :=
    hp ▸ ((bunStack X (hopfGroup k H)).p.mapIso θ).isIso_hom
  obtain ⟨Ψ⟩ := Joint.nonempty_hoPull_coefficient_iso p (x := a) (y := R.obj b.right) m
    (φ := (squareRootGerbe L).p.map m) (hφ := IsHomLift.map (squareRootGerbe L).p m)
    (CommAlgCat.algEquivOfIso (asIso ((squareRootGerbe L).p.map m))).bijective
    (f := Algebra.ofId k _) (f' := Algebra.ofId k _) (AlgHom.ext fun t => AlgHom.commutes _ t)
    (ψ := (i.inv.app b.right).map (lineValue χ a)) (ψ' := lineValue χ a) (by
      rw [hp]
      exact ConcreteCategory.congr_hom (congrArg BunPoint.Hom.map (i.inv_hom_id_app b.right))
        (lineValue χ a))
  have e := StableHomotopy.map_comp (hC := isStableCategory_halfTwisted L)
    (hD := isStableCategory_qcoh _) (hE := isStableCategory_qcoh _) (halfTwisted L).ι
      (underlyingPullback (ClassicalPrestack.deRhamMap p))
  exact ⟨Functor.isoWhiskerRight (eqToIso e) (C ⋙ T) ≪≫
    Functor.isoWhiskerLeft (ofHalfTwisted L) (Functor.isoWhiskerRight Ψ T)⟩

include hG hGd hη hE hcoeff hc hc' adj hb hx in
/-- **Maps from the vacuum object** are the homology of the coefficient for the bundles of constant
type, naturally. -/
theorem exists_vacuumObject_equiv :
    ∃ θ : ∀ N : StableHomotopy (isStableCategory_halfTwisted L),
      (e.obj (unitObject (localSystems X BG)) ⟶ N) ≃+
        (DerivedCategory.homologyFunctor (ModuleCat.{u} (differentialOperators k k)) (2 * δ)).obj
          ((coefficient (X := squareRootGerbe L) (R.obj b.right) (Algebra.ofId k _)
            ((i.inv.app b.right).map (lineValue χ ((constantTypeFunctor hinj hr F).obj b)))).obj
              ((ofHalfTwisted L).obj N)),
      ∀ {N N'} (f : N ⟶ N') (x : e.obj (unitObject (localSystems X BG)) ⟶ N), θ N' (x ≫ f) =
        (DerivedCategory.homologyFunctor (ModuleCat.{u} (differentialOperators k k)) (2 * δ)).map
          ((coefficient (X := squareRootGerbe L) (R.obj b.right) (Algebra.ofId k _)
            ((i.inv.app b.right).map (lineValue χ ((constantTypeFunctor hinj hr F).obj b)))).map
              ((ofHalfTwisted L).map f)) (θ N x) := by
  obtain ⟨l, _, ⟨A⟩, hl⟩ := exists_leftAdjoint_coeff hGd hη hc hc' adj
  rw [← hl]
  exact exists_addEquiv_of_adjunction (J := ofHalfTwisted L) A
    (exists_constantType_addEquiv hG i₀ hE hcoeff hinj hr i hb hx)

include hG hGd hη hE hcoeff hc hc' adj hb hx in
/-- The vacuum coefficient sees the maps from the vacuum object to half-twisted crystals. -/
theorem comp_eq_zero_of_map_coefficient {N N' : StableHomotopy (isStableCategory_halfTwisted L)}
    (f : e.obj (unitObject (localSystems X BG)) ⟶ N) (g : N ⟶ N')
    (hg : (coefficient (X := squareRootGerbe L) (R.obj b.right) (Algebra.ofId k _)
      ((i.inv.app b.right).map (lineValue χ ((constantTypeFunctor hinj hr F).obj b)))).map
        ((ofHalfTwisted L).map g) = 0) : f ≫ g = 0 := by
  exact comp_eq_zero_of_addEquiv (J := ofHalfTwisted L)
    (exists_vacuumObject_equiv hGd hη hc hc' adj hG i₀ hE hcoeff hinj hr i hb hx) f g hg

include hG hGd hη hE hcoeff hc hc' adj hb hx in
/-- **The vacuum coefficient sees the maps from the vacuum object.** -/
theorem comp_eq_zero_of_vacuumObject {N N' : sheafColours (squareRootGerbe L).deRham}
    (f : (toSheafColours (squareRootGerbe L).deRham).obj ((ofHalfTwisted L).obj
      (e.obj (hoObj (structureSheaf (localSystems X BG))))) ⟶ N) (g : N ⟶ N')
    (hg : (colourCoefficient (S := .of k k) (R.obj b.right) (CommAlgCat.ofHom (Algebra.ofId k _))
      ((i.inv.app b.right).map (lineValue χ ((constantTypeFunctor hinj hr F).obj b)))).map g = 0) :
    f ≫ g = 0 := by
  let W : StableHomotopy (isStableCategory_qcoh (squareRootGerbe L).deRham) ⥤
    sheafColours (squareRootGerbe L).deRham := toSheafColours _
  have : W.IsEquivalence := isEquivalence_toSheafColours (squareRootGerbe L).deRham
  exact comp_eq_zero_of_isEquivalence W
    (T := coefficient (X := squareRootGerbe L) (R.obj b.right) (Algebra.ofId k _)
      ((i.inv.app b.right).map (lineValue χ ((constantTypeFunctor hinj hr F).obj b))))
    (comp_eq_zero_of_halfTwisted fun g s => comp_eq_zero_of_map_coefficient hGd hη hc hc' adj hG
      i₀ hE hcoeff hinj hr i hb hx g s) f g hg

end SatakeTheory.MainEquivalence
