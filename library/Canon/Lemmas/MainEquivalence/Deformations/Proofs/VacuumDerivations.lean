import Canon.Lemmas.LanglandsTheory.DetRatio.Exists
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.KilledClasses
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.UnitBijective
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.VacuumSections

/-!
# Derivations whose operators kill the maps from the vacuum object

The vacuum object is the value at the structure sheaf of the left adjoint of a Langlands functor.
For a semisimple group there is a natural derivation of the representations of the dual group that
reaches the Lie algebra, and whose operators on products of representations at moving points kill
all maps from the vacuum object.  The operators have coefficients in a sheaf that is large enough
for the classes of first-order deformations of local systems.

## Main result

* `SatakeTheory.MainEquivalence.exists_derivation`
-/

noncomputable section

universe u

open DerivedGeometry.Prestack hiding colourPullback
open CategoryTheory AlgebraicGeometry LanglandsStatement SSet DerivedGeometry
  InfinityCat MonoidalCategory LanglandsSpectral SatakeTheory.Tori
  SatakeTheory.CoarseFunctor Simplicial LanglandsTheory HopfAlgebra ClassicalLanglands
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.RanTuples (Labels wholeObj)
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

attribute [local instance] additiveColours quasicategory_dgAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- Sections over the curve that kill the maps that vanish over an open part are seen over it. -/
theorem isSeenOver_entryPoint {W : X.left.Opens} {J : Type u} (j : J)
    {E : sheafColours (CrystalPoint.schemePrestack X).deRham} {u : 𝟙_ _ ⟶ E}
    (h : ∀ {Z Z' : Prestack k} {p : Z ⟶ (CrystalPoint.schemePrestack X).deRham} {a : Z' ⟶ _}
      {i : Z' ⟶ Z}, IsPullback (Hom.points a) (Hom.points i)
        (Hom.points (CrystalPoint.openDeRham W)) (Hom.points p) →
          ∀ {F G : sheafColours Z} {g : F ⟶ G}, (colourPullback i).map g = 0 →
            g ≫ (ρ_ G).inv ≫ G ◁ (ε (colourPullback p) ≫ (colourPullback p).map u) = 0) :
    IsSeenOver W j
      (ε (colourPullback (entryPoint X j)) ≫ (colourPullback (entryPoint X j)).map u) := by
  intro Z Z' p a i sq F G g hg
  obtain ⟨v, _, -⟩ := areIdentified_colourPullback (φ := p) (ψ := entryPoint X j)
    (χ := p ≫ entryPoint X j) rfl
  have h₁ := (congrArg (fun x => g ≫ (ρ_ G).inv ≫ G ◁ x) (map_unit_comp_app v u)).trans (h sq hg)
  refine (cancel_mono (whiskerLeftIso G (v.app E)).hom).1 (Eq.trans ?_ (h₁.trans
    Limits.zero_comp.symm))
  simp only [whiskerLeftIso_hom, Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
  rfl

omit [IsAlgClosed k] in
/-- Forgetting a point of the curve has a left adjoint on sheaves. -/
theorem isRightAdjoint_forgetTuple_pUnit {W : Prestack k} :
    (colourPullback (forgetTuple X W PUnit.{u + 1})).IsRightAdjoint :=
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  isRightAdjoint_colourPullback (isCoCartesianFamily_moduleFamilyProj k)
    ((isUniversallyLeftAdjointable_toPoint_tuplesDeRham X
      isUniversallyLeftAdjointable_projectiveLine PUnit).of_isPullback
        (a := withTuplesTuple X W _) (g := toPoint (localSystems X W))
          (tuplesDeRham X PUnit).property (isPullback_forgetTuple X W _).flip)

/-- A natural derivation that reaches the commutators of a semisimple Lie algebra reaches
everything. -/
theorem NaturalDerivation.reachesLieAlgebra_of_forall_lie {k A : Type u} [Field k] [CharZero k]
    [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
    [LieAlgebra.IsKilling k (PointDerivation k A)] {Q : FDComod.{u, u} k A}
    {w : NaturalDerivation (𝟭 (FDComod.{u, u} k A)) Q}
    (h : ∀ ξ ξ' : PointDerivation k A, w.Reaches ⁅ξ, ξ'⁆) : w.ReachesLieAlgebra := by
  have h₁ := LieAlgebra.isCompl_center_derivedSeries_of_radical_eq_center (k := k)
    (g := PointDerivation k A) ((LieAlgebra.HasTrivialRadical.radical_eq_bot).trans
      (LieAlgebra.center_eq_bot k _).symm)
  rw [LieAlgebra.center_eq_bot] at h₁
  have h₂ : LieAlgebra.derivedSeries k (PointDerivation k A) 1 ≤ w.valueIdeal := by
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero, LieSubmodule.lie_le_iff]
    exact fun ξ _ ξ' _ => h ξ ξ'
  exact fun ξ => h₂ (eq_top_of_bot_isCompl h₁ ▸ LieSubmodule.mem_top ξ)

variable {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {θ : X.left.Modules} (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
  (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
  (hG : HopfAlgebra.IsReductive k H) {P : HopfAlgebra.Pinning k H Λ}
  (hGd : HopfAlgebra.IsReductive k Hd) {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
  (hdual : P.IsDual Pd) (hη : IsClassifyingStack k Hd η) (hL : IsDetLine L)
  (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
  {coeff : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
  (hcoeff : CoarseFunctor.IsVacuumCoefficient P θ coeff)
  {c : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG)}
  (hc : SSet.PreservesSmallColimits.{u} c) (hc' : HasLanglandsLaws η S coeff c)
  {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤ HoHalfTwisted L}
  (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (localSystems X BG)) c)
  {V : FDComod.{u, u} k Hd ⥤ sheafColours BG} [V.Braided] [V.Additive] [V.Full]
  (hV : ∀ U, IsRepresentationClass η (SatakeTheory.degreeZero U) (toSkeleton (V.obj U)))
  {f : Over.mk (nerveMap (localSystemAlgebras X Hd) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    (localSystems X BG).obj}

include hθ hθω hG hGd hdual hη hL hS hcoeff hc hc' adj hV

/-- **The operators of a derivation** that reaches the Lie algebra kill the maps from the vacuum
object to products.  The coefficients are in a sheaf that is large enough for the classes of
deformations. -/
theorem exists_derivation [LieAlgebra.IsKilling k (PointDerivation k Hd)] :
    ∃ (Q : FDComod.{u, u} k Hd) (w : NaturalDerivation (𝟭 (FDComod.{u, u} k Hd)) Q)
      (T T' : sheafColours (localSystems X BG)) (r : T ⟶ T')
      (t : (ColourProduct.pointValues X V).obj Q ⟶
        (colourPullback (forgetTuple X BG PUnit)).obj T),
      w.ReachesLieAlgebra ∧ Functor.IsUniversalArrowTo _ t ∧
        (∀ {N N'} (g : N ⟶ N'), IsProductOperator (fun U => withCoefficients
            (ColourProduct.pointValues X V) (w.app U) (t ≫ (colourPullback _).map r)) g →
          ∀ {i : ℤ} (a : (e.obj (hoObj (structureSheaf (localSystems X BG))))⟦i⟧ ⟶ e.obj N),
            a ≫ e.map g = 0) ∧
        ∀ {s} (h : IsResolvedLift (nerveMap (localSystemAlgebras X Hd)) f.left s)
          {A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))}
          {G : StableHomotopy
            (isStableCategory_moduleCategory (resolvedObj k A.toBunPoint.algebra)) ⥤
              StableHomotopy (isStableCategory_qcoh (localSystems X BG))},
          (h.value ⟨A, trivial⟩ ⊣ G) → ∀ (M : ModuleCat A.toBunPoint.algebra)
            (κ : T ⟶ (toColours _).obj (G.obj (((ordinaryModules _).obj M)⟦(1 : ℤ)⟧))),
              ∃ κ', κ = r ≫ κ' := by
  have : Algebra.Smooth k Hd := hGd.1
  have hA := isCoCartesianFibration_automorphicFamily X hG
  have := hA.1
  have := quasicategory_of_innerFibration (automorphicFamily.proj k H X)
  have hΦ := keepsOperations_mapHo hG hS.1
  have _ (n : ℕ) : Preadditive
      ((indexFunctor (automorphicFamily.proj k H X)).Fiber (wholeObj.{u} n)) :=
    (nonempty_preadditive_fiber (isStableCategory_fibre_automorphicFamily (X := X) hG
      (nerveEquiv.symm (wholeObj.{u} n)))).some
  obtain ⟨χ, hχ⟩ := exists_isDetRatio.{u, u + 1} hG hL
  obtain ⟨hX, hX'⟩ := leftFibrations_chains (X := X) hG
  obtain ⟨a₀, ha₀⟩ := exists_isHeckeValue (hX' L χ hχ) hX
    (Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ) 0
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_halfTwisted L) (hD := isStableCategory_qcoh (localSystems X BG)) hc
  let := adj.leftAdjointCommShift ℤ
  have hY := isPerfectArtinStack_localSystems (X := X) hGd hη
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_halfTwisted L) (isCocomplete_halfTwisted L)
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_qcoh (localSystems X BG)) hY.2.1.2.1
  have := FurtherTheory.StableHomotopy.preservesCoproducts.{u, u + 1}
    (hC := isStableCategory_halfTwisted L) (hD := isStableCategory_qcoh (localSystems X BG))
    (isCocomplete_halfTwisted L) hc
  have hy := Triangulated.factorsFiniteSums_obj adj (factorsFiniteSums_structureSheaf hY)
  let ℓ : sheafColours (point k) := (toColours _).obj ((hoObj (structureSheaf (point k)) :
      StableHomotopy (isStableCategory_qcoh (point k)))⟦(2 : ℤ)⟧)
  have hℓ : Nonempty (ℓ ≅ (toColours _).obj ((hoObj (structureSheaf (point k)) :
      StableHomotopy (isStableCategory_qcoh (point k)))⟦(2 : ℤ)⟧)) := ⟨Iso.refl _⟩
  obtain ⟨T₁, τ, ψ, L₁, h₀, c₀, hτ⟩ := exists_isDiagonalClass (X := X) hℓ
  obtain ⟨i₀⟩ := RankOne.nonempty_objColour_structureSheaf_iso
    (isCoCartesianFamily_moduleFamilyProj k) (spreadPrestack X BG (Labels.{u} 0))
  obtain ⟨W, Q, w, hW, hw, hκ⟩ := exists_killedOperator (τ := τ) (σ := ψ) hθ hθω hG hGd hdual hη hL
    hS hcoeff hc hc' adj hV hΦ ha₀ hτ hℓ areJointlySurjective_pair i₀
  obtain ⟨W', hW₁, hW₂, hW₃⟩ : ∃ W' : X.left.Opens, IsAffineOpen W' ∧
    (W' : Set X.left).Nonempty ∧ W' ≤ W := by
    obtain ⟨⟨x, hx⟩⟩ := hW
    obtain ⟨U, hU, hxU, hUW⟩ := exists_isAffineOpen_mem_and_subset hx
    exact ⟨U, hU, ⟨x, hxU⟩, hUW⟩
  obtain ⟨E, u, h₁, h₂⟩ := exists_affineCoefficients hη hW₁ hW₂
  let b : tuplesDeRham X (Labels.{u} 0) ⟶ _ := entryPoint X (⟨0⟩ : Labels.{u} 0)
  let v : 𝟙_ _ ⟶ (colourPullback b).obj E := ε _ ≫ (colourPullback b).map u
  have hv : IsSeenOver W ⟨0⟩ v := IsSeenOver.mono hW₃ (isSeenOver_entryPoint _ h₁)
  obtain ⟨C, j, κ, d, hd, hd', hκ⟩ := hκ hv
  have := isRightAdjoint_forgetTuple_pUnit (X := X) (W := BG)
  obtain ⟨T, t, ht⟩ : ∃ (T : sheafColours (localSystems X BG))
      (t : (ColourProduct.pointValues X V).obj Q ⟶
        (colourPullback (forgetTuple X BG PUnit.{u + 1})).obj T), Functor.IsUniversalArrowTo _ t :=
    ⟨_, _, (Adjunction.ofIsRightAdjoint _).isUniversalArrowTo_unit _⟩
  obtain ⟨T', t', ht'⟩ : ∃ (T' : sheafColours (localSystems X BG))
      (t' : (ColourProduct.pointValues X V).obj Q ⊗
        (colourPullback (withTuplesTuple X BG PUnit ≫ entryPoint X PUnit.unit)).obj E ⟶
          (colourPullback (forgetTuple X BG PUnit.{u + 1})).obj T'),
            Functor.IsUniversalArrowTo _ t' :=
    ⟨_, _, (Adjunction.ofIsRightAdjoint _).isUniversalArrowTo_unit _⟩
  obtain ⟨r, hr⟩ := (ht _).2 ((ρ_ _).inv ≫ _ ◁ (ε _ ≫ (colourPullback (withTuplesTuple X BG PUnit ≫
    entryPoint X PUnit.unit)).map u) ≫ t')
  refine ⟨Q, w, T, T', r, t, NaturalDerivation.reachesLieAlgebra_of_forall_lie hw, ht,
    fun {N N'} g hg {i} a => ?_, fun {s} h {A G} adj M κ => h₂ hV ht ht' hr h adj M κ⟩
  obtain ⟨v', _⟩ := exists_atOnePoint_iso X BG
  have h₃ : ε (atOnePoint X BG) ≫ (atOnePoint X BG).map (ε (colourPullback (spreadProj X BG _)) ≫
      (colourPullback (spreadProj X BG _)).map v) ≫ v'.hom.app E = ε (colourPullback
        (withTuplesTuple X BG PUnit ≫ entryPoint X PUnit.unit)) ≫ (colourPullback
          (withTuplesTuple X BG PUnit ≫ entryPoint X PUnit.unit)).map u := by
    refine Eq.trans ?_ (map_unit_comp_app v' u)
    refine congrArg (fun x => ε (atOnePoint X BG) ≫ (atOnePoint X BG).map x ≫ v'.hom.app E) ?_
    exact ((congrArg (· ≫ _) (Functor.LaxMonoidal.comp_ε _ _)).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Functor.map_comp _ _ _).symm))).symm
  refine comp_map_eq_zero_of_hoHeckeValue_eq_zero hG hGd hη hS hΦ
    (isCompactlyCorepresented_of_isVacuumCoefficient hG hcoeff)
      hc' adj ha₀ hy hℓ hτ hκ hd hd'
      (v'.hom.app E) t' ?_ a
  rw [h₃, ← hr]
  exact hg

end SatakeTheory.MainEquivalence
