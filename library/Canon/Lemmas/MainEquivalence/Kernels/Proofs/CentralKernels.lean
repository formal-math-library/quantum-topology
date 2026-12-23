import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.GroundCrystals
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.SatakeSupport
import Canon.Lemmas.MainEquivalence.HighestParts.SchubertPoles
import Canon.Lemmas.MainEquivalence.Kernels.CentralLoops
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.LinearKernels
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.SectionKernels
import Canon.Lemmas.MainEquivalence.Kernels.TranslatedPairs

/-!
# Convolutions with central coweights

The kernel of the intersection cohomology object of a central coweight `κ` lives on the pairs of a
point of the affine Grassmannian and its translate by `t ^ κ`, and it is the unit there.  So
convolution with this object is the inverse image along the translation.

## Main results

* `SatakeTheory.MainEquivalence.zeroColours_satakeKernel_of_central`: the support of the kernel.
* `SatakeTheory.MainEquivalence.nonempty_satakeKernel_iso_of_central`: its value.
* `SatakeTheory.MainEquivalence.HasKernel.nonempty_iso_of_central`: the convolution.
-/

noncomputable section

universe w u

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry DerivedGeometry LanglandsStatement
  LanglandsSatake LanglandsSpectral HopfAlgebra SatakeTheory.OneLabel LanglandsTheory
open ClassicalLanglands (pushforwardDModule)
open DerivedCategory (singleFunctor)
open DerivedGeometry.ClassicalPrestack (deRhamMap ofFunctor toFinal)
open DerivedGeometry.Prestack (QCoh schemeDeRham structureSheaf underlyingPullback)
open DerivedGeometry.SmoothCrystals (fromKFlat qcQuasiIso)
open LanglandsTheory.Kashiwara (avoiding)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)
open LaurentSeries (mapCoeffAlgHom)

namespace SatakeTheory.MainEquivalence

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory
  zariskiTopologyPoints

private theorem eq_inv_mul_mul_of_commute {G : Type*} [Group G] {x y c c' a : G} (h : Commute x c)
    (hc : c' = c⁻¹) (e : x⁻¹ * y = c * a) : a = x⁻¹ * (c' * y) := by
  rw [hc, ← mul_assoc, h.inv_inv.eq, mul_assoc, e, inv_mul_cancel_left]

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {ρ : MatrixRealisation k H} {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X} {κ : X →+ ℤ}
  (hκ : ∀ α ∈ P.positiveRoots, κ α = 0) (hH : IsReductive k H)

include hκ hH

/-- **Pairs of points that are not translates** by a central coweight have lattices off its Schubert
variety. -/
theorem range_windowPoint_subset_of_translatePair {N : ℕ} (hb : ρ.IsBounded N (P.loopPoint κ))
    {Q : FramedChain k H 2} (hQ : Q ∈ avoiding (framedChains k H 2)
      {Q | ∃ S, Nonempty ((translatePair (P.loopPoint κ)⁻¹).obj S ⟶ Q)})
    (h : OneLabel.HasLevel ρ N ((Q.loop 0)⁻¹ * Q.loop 1)) :
    Set.range (windowPoint h) ⊆ (closure (ρ.levelPoints N (closure (P.arcOrbit κ))))ᶜ := by
  rintro _ ⟨p, rfl⟩ hp
  let K := (show PrimeSpectrum Q.base from p).asIdeal.ResidueField
  let f : Q.base ⟶ CommAlgCat.of k K := CommAlgCat.ofHom (IsScalarTower.toAlgHom k Q.base K)
  let g : LoopGroup k H K := pointsMap k H (mapCoeffAlgHom f.hom) ((Q.loop 0)⁻¹ * Q.loop 1)
  have hq : Spec.map (CommRingCat.ofHom f.hom.toRingHom) (IsLocalRing.closedPoint K) = p :=
    PrimeSpectrum.ext ((congrArg (Ideal.comap (algebraMap Q.base K))
      (Ideal.eq_bot_of_prime (K := K) (IsLocalRing.closedPoint K).asIdeal)).trans
        (Ideal.ker_algebraMap_residueField _))
  have hw : (ρ.loopPoint N g).left (IsLocalRing.closedPoint K) = windowPoint h p := by
    rw [← windowPoint_eq_loopPoint_of_field (h.map f.hom), ← map_windowPoint h f.hom]
    exact congrArg (windowPoint h) hq
  have hZ : closure (ρ.levelPoints N (closure (P.arcOrbit κ))) ⊆ ρ.schubertVariety P N κ :=
    closure_minimal (fun x hx => ((ρ.schubertVariety_inter_closedPoints hH P
      ⟨_, P.loopPoint κ, ⟨hb, 1, by simp⟩, rfl⟩).ge hx).1) isClosed_closure
  obtain ⟨a, ha⟩ := exists_eq_of_mem_schubertVariety hκ hH hb (h.map f.hom).isBounded (hw ▸ hZ hp)
  refine hQ (FramedChain.push Q f) (FramedChain.toPush Q f) (inferInstanceAs (Nontrivial K))
    ((nonempty_translatePair_hom_iff _).2 ⟨a, ?_⟩)
  have e (i) : (FramedChain.push Q f).loop i = pointsMap k H (mapCoeffAlgHom f.hom) (Q.loop i) :=
    DiscChange.loops_ofUnit_one f _
  rw [e, e]
  have hg : (pointsMap k H (mapCoeffAlgHom f.hom) (Q.loop 0))⁻¹ *
      pointsMap k H (mapCoeffAlgHom f.hom) (Q.loop 1) =
        constantLoop k H (.of k K) (P.loopPoint κ) * ArcGroup.toLoopGroup k H K a := by
    rw [← map_inv, ← map_mul]
    exact ha
  exact eq_inv_mul_mul_of_commute (commute_constantLoop hκ hH (R := .of k K) _) (map_inv _ _) hg

/-- The pair of `1` and a central translation at the translates of a point. -/
theorem exists_groundPairAt_hom (Q : FramedChain k H 1) {R : CommAlgCat.{u} k}
    (h : (framedChains k H 1).p.obj Q = R) :
    ∃ α : (groundPairAt (P.loopPoint κ) 0).obj R ⟶
      ((translatePair (P.loopPoint κ)⁻¹).comp (lastPair k H)).obj Q,
        (loopPrestack k H (Fin 2)).p.IsHomLift (𝟙 R) α := by
  subst h
  let φ : LoopGroup k H k →* LoopGroup k H Q.base :=
    (DiscChange.ofUnit (CommAlgCat.ofHom (Algebra.ofId k Q.base)) 1).loops H
  have hφ (l) : (DiscChange.ofUnit (𝟙 Q.base) 1).loops H (φ l) = constantLoop k H Q.base l := by
    rw [DiscChange.ofUnit_id_one, DiscChange.loops_id]
    exact DiscChange.loops_ofUnit_one _ _
  have h₁ : constantLoop k H Q.base (P.loopPoint κ)⁻¹ = (constantLoop k H Q.base _)⁻¹ :=
    map_inv _ _
  let v := constantLoop k H Q.base (P.loopPoint κ)⁻¹ * Q.loop 0
  have h₂ : v⁻¹ * v * (DiscChange.ofUnit (𝟙 Q.base) 1).loops H (φ 1) = 1 := by
    have h : constantLoop k H Q.base 1 = 1 := map_one _
    rw [hφ, h, mul_one, inv_mul_cancel]
  have h₃ : (Q.loop 0)⁻¹ * v *
      (DiscChange.ofUnit (𝟙 Q.base) 1).loops H (φ (P.loopPoint κ)) = 1 := by
    rw [hφ, mul_assoc, mul_assoc, (commute_constantLoop hκ hH (Q.loop 0)).eq, h₁,
      inv_mul_cancel_left, inv_mul_cancel]
  let α : (groundPairAt (P.loopPoint κ) 0).obj Q.base ⟶
      ((translatePair (P.loopPoint κ)⁻¹).comp (lastPair k H)).obj Q :=
    (⟨DiscChange.ofUnit (𝟙 Q.base) 1, v, Fin.forall_fin_two.2 ⟨h₂ ▸ one_mem _, h₃ ▸ one_mem _⟩⟩ :
      LoopChain.Hom (show LoopChain k H (Fin 2) from (groundPairAt (P.loopPoint κ) 0).obj Q.base)
        (show LoopChain k H (Fin 2) from
          ((translatePair (P.loopPoint κ)⁻¹).comp (lastPair k H)).obj Q))
  exact ⟨α, IsHomLift.map (loopPrestack k H (Fin 2)).p α⟩

theorem nonempty_groundPairAt_natTrans {Z : ClassicalPrestack k}
    (v : ((framedChains k H 1).prod Z).obj) :
    Nonempty ((toFinal (ofFunctor (coyoneda.obj (op (((framedChains k H 1).prod Z).p.obj v))))).comp
      (groundPairAt (P.loopPoint κ) 0) ⟶
        ((pointsTo v).comp ((prodFst _ Z).comp (translatePair (P.loopPoint κ)⁻¹))).comp
          (lastPair k H)) := by
  let e : (coyoneda.obj (op (((framedChains k H 1).prod Z).p.obj v))).Elements := ⟨_, 𝟙 _⟩
  let F := (toFinal (ofFunctor (coyoneda.obj (op (((framedChains k H 1).prod Z).p.obj v))))).comp
    (groundPairAt (P.loopPoint κ) 0)
  let G := ((pointsTo v).comp ((prodFst _ Z).comp (translatePair (P.loopPoint κ)⁻¹))).comp
    (lastPair k H)
  obtain ⟨α, hα⟩ := exists_groundPairAt_hom hκ hH (((pointsTo v).comp (prodFst _ Z)).obj e)
    (R := ((framedChains k H 1).prod Z).p.obj v) (Functor.congr_obj
      ((pointsTo v).comp (prodFst _ Z)).w e)
  let α' : F.obj e ⟶ G.obj e := α
  have : (loopPrestack k H (Fin 2)).p.IsHomLift
    (𝟙 ((ofFunctor (coyoneda.obj (op (((framedChains k H 1).prod Z).p.obj v)))).p.obj e)) α' := hα
  exact ClassicalPrestack.nonempty_natTrans_of_isInitial
    (Functor.Elements.isInitialOfCorepresentableBy (.coyoneda (op _))) F G α'

variable
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    SSet.hoFunctor.obj (QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}
  (hE : ∀ Y, IsCrystalComparison Y (E Y))
  {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  {L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP}
  (hLE : L.crystal = levelCrystal ρ P E) {V : ρ.SatakeCategory P}
  (hV : ρ.IsIntersectionCohomologySystem P κ V)

include hE hLE hV

/-- **The kernel of a central coweight** vanishes off the pairs of translates. -/
theorem zeroColours_satakeKernel_of_central : zeroColours (avoiding (framedChains k H 2)
    {Q | ∃ S, Nonempty ((translatePair (P.loopPoint κ)⁻¹).obj S ⟶ Q)}) (satakeKernel L V) := by
  obtain ⟨N₀, hN₀⟩ := exists_hasLevel ρ (P.loopPoint κ)
  have h : zeroColours _ ((toSheafColours _).obj ((satakeCrystal L).obj V)) :=
    ⟨_, zeroOver_satakeCrystal hE hLE hV, ⟨Iso.refl _⟩⟩
  refine zeroColours_pullback _ (fun Q hQ => ?_) h
  exact ⟨N₀, fun N hN h => range_windowPoint_subset_of_translatePair hκ hH
    (OneLabel.hasLevel_iff_isBounded.1 (hN₀ N hN)) hQ h⟩

variable (hloc : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    (fromKFlat Y.obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso Y.obj).inverseImage (fromKFlat Y.obj)))
  (hpull : ∀ {Y Z : (smoothSeparatedFiniteType k).FullSubcategory} (f : Z ⟶ Y),
    Nonempty (transferKFlat f.hom ⋙ (fromKFlat Z.obj ⋙ DerivedCategory.Q) ⋙ E Z ≅
      ((fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y) ⋙
        (SSet.hoFunctor.map (underlyingPullback ((schemeDeRham k).map f.hom))).toFunctor))
  (hE₀ : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    Nonempty ((E Y).obj ((singleFunctor _ 0).obj (DModule.structureSheaf Y.obj)) ≅
      SSet.hoObj (structureSheaf (schemePrestack Y.obj).deRham)))
  (hρ : IsSelfDual ρ)

include hloc hpull hE₀ hρ

/-- The crystal of a central coweight at the pair of `1` and its translation. -/
theorem nonempty_groundPairAt_iso_of_central :
    Nonempty ((colourPullback (deRhamMap (groundPairAt (P.loopPoint κ) 0))).obj
      ((toSheafColours _).obj ((satakeCrystal L).obj V)) ≅ 𝟙_ _) := by
  obtain ⟨d⟩ := nonempty_groundPairAt_unitObject_iso hH hE hloc hpull hE₀ hρ hLE
    (fun α hα => (hκ α hα).ge) hV (g := P.loopPoint κ) (i := 0) (P.grassmannianPoint_mem_arcOrbit κ)
  obtain ⟨u⟩ := InfinityCat.Operators.nonempty_objColour_iso_unit
    (C := sheafTensor (ClassicalPrestack.base k).deRham)
    ((Prestack.isUnitVertex_structureSheaf _).isUnitObject (sheafTensor _).isSymmetricMonoidal)
  rw [map_twoRho_eq_zero hκ, neg_zero] at d
  exact ⟨((toSheafColoursIso (deRhamMap (groundPairAt (P.loopPoint κ) 0))).app
    ((satakeCrystal L).obj V)).symm ≪≫ (toSheafColours _).mapIso
      (d ≪≫ (shiftFunctorZero (StableHomotopy _) ℤ).app _) ≪≫ u⟩

/-- **The kernel of a central coweight** is the unit at the translates of a loop. -/
theorem nonempty_satakeKernel_iso_of_central {Z : ClassicalPrestack k}
    (v : ((framedChains k H 1).prod Z).obj) :
    Nonempty ((colourPullback (deRhamMap ((pointsTo v).comp ((prodFst _ Z).comp
      (translatePair (P.loopPoint κ)⁻¹))))).obj (satakeKernel L V) ≅ 𝟙_ _) := by
  obtain ⟨d⟩ := nonempty_groundPairAt_iso_of_central hκ hH hE hLE hV hloc hpull hE₀ hρ
  obtain ⟨t⟩ := nonempty_groundPairAt_natTrans hκ hH v
  obtain ⟨j⟩ := nonempty_colourPullback_iso t
  have j := j.symm.app ((toSheafColours _).obj ((satakeCrystal L).obj V))
  rw [colourPullback_deRhamMap_comp_obj _ (lastPair k H),
    colourPullback_deRhamMap_comp_obj (toFinal _)] at j
  exact ⟨j ≪≫ (colourPullback (deRhamMap (toFinal _))).mapIso d ≪≫ (Functor.Monoidal.εIso _).symm⟩

variable {Z : ClassicalPrestack k} {Φ : sheafColours ((framedChains k H 1).prod Z).deRham ⥤
    sheafColours ((framedChains k H 1).prod Z).deRham}
  (hΦ : HasKernel (deRhamMap (timesMap (framedRestrict k H ![(0 : Fin 2)]) Z))
    (deRhamMap (timesMap (framedRestrict k H ![(1 : Fin 2)]) Z))
    ((colourPullback (deRhamMap (prodFst _ Z))).obj (satakeKernel L V)) Φ)

include hΦ

/-- **Convolution with a central coweight** is translation, at each point. -/
theorem HasKernel.nonempty_iso_of_central (v : ((framedChains k H 1).prod Z).obj) :
    Nonempty (Φ ⋙ colourPullback (deRhamMap (pointsTo v)) ≅
      colourPullback (deRhamMap ((pointsTo v).comp
        (timesMap (groundTranslate fun _ => (P.loopPoint κ)⁻¹) Z)))) := by
  let S : Set (framedChains k H 2).obj :=
    {Q | ∃ R, Nonempty ((translatePair (P.loopPoint κ)⁻¹).obj R ⟶ Q)}
  obtain ⟨i⟩ := nonempty_satakeKernel_iso_of_central hκ hH hE hLE hV hloc hpull hE₀ hρ v
  refine hΦ.nonempty_iso_of_section
    (deRhamMap_translatePair_second (P.loopPoint κ)⁻¹ Z) (fun A B => ?_)
    (v := deRhamMap ((pointsTo v).comp (timesMap (translatePair (P.loopPoint κ)⁻¹) Z)))
    (LanglandsTheory.deRhamMap_comp_eq _ _) ?_ ?_
  · have h : zeroColours ((prodFst (framedChains k H 2) Z).obj ⁻¹' avoiding _ S) _ :=
      zeroColours_tensor_right (O := (prodFst (framedChains k H 2) Z).obj ⁻¹' avoiding _ S)
        (fun f h => mem_avoiding_of_hom ((prodFst _ Z).map f) h)
        (zeroColours_pullback (prodFst (framedChains k H 2) Z) (fun _ h => h)
          (zeroColours_satakeKernel_of_central hκ hH hE hLE hV))
        ((colourPullback (deRhamMap (timesMap (framedRestrict k H ![(0 : Fin 2)]) Z))).obj A)
    exact CoversLocus.bijective_colourPullback_map
      (coversLocus_of_forall (S := (prodFst (framedChains k H 2) Z).obj ⁻¹' S)
        fun _ _ => nonempty_hom_timesMap_iff.symm)
      (fun _ _ _ => bijective_map_timesMap (bijective_translatePair_map _ _ _))
      ((cutOut_translatePair ρ _).preimage (prodFst _ Z)) h _
  · exact eqToIso (colourPullback_deRhamMap_comp_obj ((pointsTo v).comp
      (timesMap (translatePair (P.loopPoint κ)⁻¹) Z)) (prodFst _ Z) _).symm ≪≫ i
  · rw [← LanglandsTheory.deRhamMap_comp_eq, ← LanglandsTheory.deRhamMap_comp_eq, Category.assoc,
      deRhamMap_translatePair_first]

end SatakeTheory.MainEquivalence

end
