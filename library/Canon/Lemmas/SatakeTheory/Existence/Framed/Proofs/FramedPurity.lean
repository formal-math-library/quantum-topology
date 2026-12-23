import Canon.Lemmas.SatakeTheory.Existence.Duals.MappedUnits
import Canon.Lemmas.SatakeTheory.Existence.Framed.Proofs.FramedClass
import Canon.Lemmas.SatakeTheory.Existence.Framed.Proofs.FramedMembers
import Canon.Lemmas.SatakeTheory.Existence.Framed.Proofs.FramedVanishing
import Canon.Lemmas.SatakeTheory.Existence.Framed.Proofs.GrassmannianSigns
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.SeenPurity

/-!
# Purity of joins of values on the Grassmannians

The restriction of a sheaf on the local Hecke spaces to the Grassmannian is its pullback to the
chains with a frame of the first bundle.  In the family of sheaves on chains with an optional frame
joining a value after a sheaf is an exact functor of the sheaf.  So the restrictions of joins of
values of a functor of one label are pure along the diagonals as soon as those of joins of units
are.

## Main results

* `SatakeTheory.isExactFunctor_elementCrystalHo`: sheaves over one colour are crystals.
* `SatakeTheory.exists_framedSheaf`: the restriction to the Grassmannian on framed chains.
* `SatakeTheory.isDiagonallyPure_of_isValueJoin`: joins of values.
-/

universe u v₁ u₁

open CategoryTheory AlgebraicGeometry Simplicial MonoidalCategory DerivedGeometry
  DerivedGeometry.Prestack InfinityCat ClassicalLanglands LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory LanglandsTheory.Hecke SatakeTheory.LocalHecke
open LanglandsTheory.UnitAssociative (steps)
open LanglandsStatement.FactorisationOperad (single)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory

section Equivalence

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (F : RootedChainPoint.{u, u + 1} k H X ⥤ Type (u + 1))
  [InnerFibration (sheafFamily.proj (elementOperation F) (elementAlgebras F))]
  {Y : FactorisationOperad.{u + 1}} {r : Fin Y.index.card} (hr : ∀ r', r' = r)

include hr

/-- **Sheaves on chains with an element over one colour** are the crystals there. -/
theorem isEquivalence_elementCrystal : InfinityCat.IsEquivalence (elementCrystal hL F Y r) := by
  have := quasicategory_qcoh (elementFibre hL F (colourIdentity Y r)).deRham
  have h := isEquivalence_colourSheaf (leftFibrations_elementPoints hL F) hr
  have := h.2.1
  let e := elementIso hL F (colourIdentity Y r)
  have : IsIso (underlyingPullback e.hom) := ⟨underlyingPullback e.inv, by
    rw [← underlyingPullback_comp, e.inv_hom_id, underlyingPullback_id], by
      rw [← underlyingPullback_comp, e.hom_inv_id, underlyingPullback_id]⟩
  have := quasicategory_qcoh (operationPrestack (elementOperation F) (elementAlgebras F)
    (leftFibrations_elementPoints hL F) (colourIdentity Y r))
  exact h.comp (InfinityCat.isEquivalence_of_isIso (underlyingPullback e.hom))

/-- They are so as triangulated categories. -/
theorem isExactFunctor_elementCrystalHo :
    (elementCrystalHo hL F Y r).IsEquivalence ∧ IsExactFunctor (elementCrystalHo hL F Y r) := by
  have h := isEquivalence_elementCrystal hL F hr
  have := h.1
  have := quasicategory_qcoh (elementFibre hL F (colourIdentity Y r)).deRham
  exact ⟨StableHomotopy.isEquivalence_map h,
    StableHomotopy.isExactFunctor_map.{u, u + 1} h.preservesSmallColimits⟩

end Equivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H)
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]
  [InnerFibration (datumSheaves.proj (framedSpace k H X).hom)] {n : ℕ}

variable (n) in
/-- The crystal on the framed chains of a sheaf over a colour with one cluster. -/
@[reducible] def framedCrystalHo :
    StableHomotopy (isStableCategory_fibreQCat (elementOperation (startFrames k H X))
      (elementAlgebras (startFrames k H X)) (single (heckeColour.{u} n))) ⥤
    StableHomotopy (isStableCategory_qcoh
      (framedFibre hL (FactorisationOperation.identity (heckeColour.{u} n))).deRham) :=
  elementCrystalHo hL (startFrames k H X) (single (heckeColour.{u} n)) (0 : Fin 1)

include hH in
/-- **The restriction to the Grassmannian on framed chains.** -/
theorem exists_framedSheaf {N : (localHeckeSheaves k H X) _⦋0⦌}
    (hN : N.1 = ComposableArrows.mk₀ (single (heckeColour.{u} n))) :
    ∃ J, (fibreHo (datumSheaves.proj (framedSpace k H X).hom) (single (heckeColour.{u} n))).obj J =
      (SSet.Truncated.mapHomotopyCategory ((truncation 2).map
        (datumSheaves.fromChains (framedSpace k H X).hom))).obj (HomotopyCategory.mk N) ∧
          Nonempty ((hoPullback (grassmannianToFramed hL)).obj ((framedCrystalHo hL n).obj J) ≅
            hoObj (grassmannianRestriction N hN)) := by
  let x : (fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)) (nerveEquiv.symm (single (heckeColour.{u} n))) :
      SSet.{u + 1}) _⦋0⦌ := ⟨N, (vertex_mem_fibre_iff _ _ _).2 hN⟩
  refine ⟨hoObj ((fibreMap (sheafFamily.pullback (framedSpace k H X).hom rfl rfl)
    (sheafFamily.pullback_proj _ _ _) (nerveEquiv.symm _)).app _ x), rfl, ?_⟩
  exact nonempty_grassmannianToFramed_iso hL hH x hN

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C]
  [LeftRigidCategory C]
  {F : OneLabelFunctor C (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)))}

/-- **Joins of values are pure along the diagonals** of the Grassmannian when joins of units are. -/
theorem isDiagonallyPure_of_isValueJoin
    (hF : ∀ V, halfTwisted k H X (F.toFunctor.obj V))
    (hu : ((isChainDatum_framedSpace k H X).functor hH F).KeepsUnitsIn (framedTwisted hL)
      ((isChainDatum_framedSpace k H X).hasTuples hH))
    (hu' : F.KeepsUnitsFirst (hasTuples_localHeckeSheaves hH))
    (h₀ : ∀ {m : ℕ} {f : steps m ⟶ single (heckeColour.{u} n)}
      {M : (localHeckeSheaves k H X) _⦋0⦌} (_ : F.IsValueJoin (fun _ => 𝟙_ C) f
        (HomotopyCategory.mk M)) (hM : M.1 = ComposableArrows.mk₀ (single (heckeColour.{u} n))),
        IsDiagonallyPure k H X n (hoObj (grassmannianRestriction M hM)))
    {p : ℕ} {V : Fin p → C} {f : steps p ⟶ single (heckeColour.{u} n)}
    {M : (localHeckeSheaves k H X) _⦋0⦌} (hJ : F.IsValueJoin V f (HomotopyCategory.mk M))
    (hM : M.1 = ComposableArrows.mk₀ (single (heckeColour.{u} n))) :
    IsDiagonallyPure k H X n (hoObj (grassmannianRestriction M hM)) := by
  intro a b hab
  let hg := isChainDatum_framedSpace k H X
  let S := hg.functor hH F
  let T := SSet.Truncated.mapHomotopyCategory ((truncation 2).map
    (datumSheaves.fromChains (framedSpace k H X).hom))
  let P := framedFibre hL (FactorisationOperation.identity (heckeColour.{u} n))
  have hP := hasTuples_localHeckeSheaves (X := X) hH
  have hQ := hg.hasTuples hH
  have hk : ∀ ⦃R T : FactorisationOperad.{u + 1}⦄ (f : R ⟶ T) x, KeepsAt _ _ _ f x :=
    fun _ _ => hg.keepsAt_fromChains hH
  have hmap : ∀ V, ∃ i : S.toFunctor.obj V ≅ T.obj (F.toFunctor.obj V),
      (indexFunctor (datumSheaves.proj (framedSpace k H X).hom)).IsHomLift (𝟙 (steps 1)) i.hom :=
    fun V => ⟨Iso.refl _, IsHomLift.id (S.obj_toFunctor V)⟩
  have hF' (V) : framedTwisted hL (S.toFunctor.obj V) :=
    framedTwisted_of_halfTwisted (x := F.toFunctor.obj V) hH (hF V)
  have hι := isFibreModel_fibreHo (p := datumSheaves.proj (framedSpace k H X).hom)
    (single (heckeColour.{u} n))
  obtain ⟨hΘ, hΘ'⟩ := isExactFunctor_elementCrystalHo hL (startFrames k H X)
    (Y := single (heckeColour.{u} n)) (r := (0 : Fin 1)) fun _ => Subsingleton.elim (α := Fin 1) _ _
  have : (framedCrystalHo (X := X) hL n).IsEquivalence := hΘ
  have hS := cutOut_clopen (W := P) (S := framedLocus hL _) fun φ => mem_framedLocus_iff_of_hom hL φ
  have hO := cutOut_clopen (W := P) (S := (framedLocus hL _)ᶜ) fun φ =>
    not_congr (mem_framedLocus_iff_of_hom hL φ)
  obtain ⟨J, eJ, ⟨e⟩⟩ := exists_framedSheaf hL hH hM
  have hJ' : S.IsValueJoin V f ((fibreHo (datumSheaves.proj (framedSpace k H X).hom)
    (single (heckeColour.{u} n))).obj J) := eJ ▸ hJ.map hk hmap
  refine IsPure.of_iso e (hJ'.isPure_hoPullback (coversLocus_grassmannianToFramed hH hL)
    (fun A B _ => bijective_map_grassmannianToFramed hL A B) (fun A hA => ?_) hS ?_ (fun φ h => ?_)
    (fun A => grassmannianToFramed_map_grassmannianSign hL A) rfl hι hΘ'
    (isTupleClass_framedTwisted hH) hF' hu (hu'.of_map hP hQ hk hmap)
    (fun N => framedTwisted_single_iff rfl) (mem_zeroCrystals_framedOff hL hH rfl a b)
    (fun V j => exists_functor_framedAttach hL hH rfl j V) fun {m g J'} hJ' => ?_)
  · exact or_iff_not_imp_left.2 fun h => exists_grassmannianToFramed_of_mem hH hL
      (hA (Classical.not_imp.1 h).1)
  · simpa using hO
  · exact h.of_hom ((elementForget hL (startFrames k H X) _).map φ)
  · obtain ⟨N, hN, i, hi⟩ := hJ'.exists_map hP hQ hk hmap
    obtain ⟨N, rfl⟩ := HomotopyCategory.mk_surjective N
    have hN' : N.1 = ComposableArrows.mk₀ (single (heckeColour.{u} n)) :=
      ComposableArrows.ext₀ hN.obj_eq
    obtain ⟨J₁, e₁, ⟨e'⟩⟩ := exists_framedSheaf hL hH hN'
    obtain ⟨i'⟩ := hι.nonempty_iso (eqToIso e₁ ≪≫ i) (IsHomLift.comp_eqToHom_lift _ _ i.hom e₁)
    exact IsPure.of_iso (e'.symm ≪≫ (hoPullback (grassmannianToFramed hL)).mapIso
      ((framedCrystalHo hL n).mapIso i')) (h₀ hN hN' hab)

end SatakeTheory

end
