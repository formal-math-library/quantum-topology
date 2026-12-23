import Canon.Lemmas.MainEquivalence.Commutators.Proofs.LabelValues
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.StepClassArrows
import Canon.Lemmas.MainEquivalence.DeepBundles.ConstantAtlas
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.SimpleKernels
import Canon.Lemmas.MainEquivalence.LeviTwist.Proofs.BorelRoot
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.DetectedMaps
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.KilledActions
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ZerosTransforms
import Canon.Lemmas.MainEquivalence.Push.PointData
import Canon.Lemmas.MainEquivalence.Vacuum.Proofs.DetectedMaps
import Canon.Lemmas.StatementNotions.RankOne

/-!
# Classes of the relative determinants and maps from the vacuum object

Over an affine open part of the curve a Hecke colour acts by a kernel at a moving point.  The vacuum
coefficient of its values is a coefficient of the products with this kernel.  It does not see the
maps of colours that are multiplication with a class of the relative determinants, and it sees the
maps from the vacuum object.  So these maps do not see how such a class acts.

## Main result

* `SatakeTheory.MainEquivalence.exists_comp_action_eq_zero`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement SSet DerivedGeometry
  DerivedGeometry.Prestack InfinityCat MonoidalCategory LanglandsSpectral SatakeTheory.Tori
  SatakeTheory.CoarseFunctor Simplicial LanglandsTheory HopfAlgebra ClassicalLanglands Opposite
  CartesianMonoidalCategory SatakeTheory.ModuleFibre _root_.MainEquivalence LanglandsSatake
  SatakeTheory.OneLabel SatakeTheory.Parabolic
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.RanTuples (Labels wholeObj)
open BunUnipotent (IsFreeExtension)

namespace SatakeTheory.MainEquivalence

/-- A nonempty open part contains a nonempty affine open part. -/
theorem exists_algSpec_range_subset {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
    (U : X.left.Opens) [Nonempty U] :
    ∃ (S : CommAlgCat.{u} k) (x : (algSpec (.of k)).obj (op S) ⟶ X), IsOpenImmersion x.left ∧
      Nontrivial S ∧ Set.range x.left ⊆ U := by
  obtain ⟨p⟩ := ‹Nonempty U›
  obtain ⟨_, ⟨W, hW, rfl⟩, hp, hWU⟩ :=
    X.left.isBasis_affineOpens.exists_subset_of_mem_open p.2 U.2
  obtain ⟨S, x, hx, hxW⟩ := Scheme.exists_algSpec_range_eq hW
  obtain ⟨z, -⟩ : p.1 ∈ Set.range x.left := hxW ▸ hp
  have : Nonempty (PrimeSpectrum S) := ⟨z⟩
  exact ⟨S, x, hx, (PrimeSpectrum.nonempty_iff_nontrivial (R := S)).1 this, hxW.le.trans hWU⟩

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

attribute [local instance] additiveColours quasicategory_dgAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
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
  {V : FDComod.{u, u} k Hd ⥤ sheafColours BG}
  (hV : ∀ U, IsRepresentationClass η (SatakeTheory.degreeZero U) (toSkeleton (V.obj U)))
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hC : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hΦ : KeepsOperations (indexFunctor (representationFamily.proj X BG))
    (indexFunctor (automorphicFamily.proj k H X)) (mapHo S))
  [InnerFibration (automorphicFamily.proj k H X)]
  (hR : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

set_option maxHeartbeats 2000000 in
include hθ hθω hGd hdual hη hL hcoeff hc hc' adj hV in
/-- Over an open part of the curve the **maps from the vacuum object do not see how a class of the
relative determinants acts**. -/
theorem exists_comp_action_eq_zero (M : FDComod.{u, u} k Hd) [Simple M] :
    ∃ (R : CommAlgCat.{u} k) (x : (algSpec (.of k)).obj (op R) ⟶ X), IsOpenImmersion x.left ∧
      Nontrivial R ∧ ∀ {C C' : StableHomotopy (isStableCategory_qcoh
          (spreadPrestack X BG (Labels.{u} 0)))} {B : sheafColours (spreadPrestack X BG _)}
        {a : (toSheafColours _).obj C ≅ (labelValues X V).obj M} {b : (toSheafColours _).obj C' ≅ B}
        {r : (hoSatake hG hS.1 0).obj C ⟶ (hoSatake hG hS.1 0).obj C'}
        (_ : IsStepClassMap hR hG hΦ (hoSatakeHom hG hS.1 hΦ a b r))
        {t : heckeColours k H X 0 ⊗
            (halfTwistedProd L (pointsStack X (Labels.{u} 0)) : SSet.{u + 1}) ⟶
          halfTwistedProd L (pointsStack X (Labels.{u} 0))}
        (_ : ModuleFibre.IsAction χ hχ (id : Fin 1 → Fin 1) (fst _ _)
          ((snd _ _ ≫ labelPullback L (id : Fin 1 → Fin 1)) ≫ crystalsToFibre hC 1)
            (t ≫ crystalsToFibre hC 1)) (N : HoHalfTwistedProd L (pointsStack X (Labels.{u} 0)))
        (f : (colourPullback (ClassicalPrestack.deRhamMap (rootOver L))).obj
            ((toSheafColours (squareRootGerbe L).deRham).obj ((ofHalfTwisted L).obj
              (e.obj (hoObj (structureSheaf (localSystems X BG)))))) ⟶
          (colourPullback (ClassicalPrestack.deRhamMap (overTuples L fun _ : Fin 1 => x))).obj
            ((tupleColours L 1).obj (((StableHomotopy.map₂
              (isStableCategory_fibre_automorphicFamily (X := X) hG _)
              (isStableCategory_halfTwistedProd L _) (isStableCategory_halfTwistedProd L _) t).obj
                ((hoSatake hG hS.1 0).obj C)).obj N))),
        f ≫ (colourPullback (ClassicalPrestack.deRhamMap (overTuples L fun _ : Fin 1 => x))).map
          ((tupleColours L 1).map (((StableHomotopy.map₂ _ _ _ t).map r).app N)) = 0 := by
  classical
  have := hG.1
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  let : ∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R)) := fun _ _ _ ↦
    (DerivedCategory.nonempty_hasDerivedCategory _).some
  let (Y : (smoothSeparatedFiniteType k).FullSubcategory) :
    HasDerivedCategory.{u + 1} (DModule Y.obj) := HasDerivedCategory.standard _
  -- the roots, and the Borel subgroup
  obtain ⟨ι, _, Δ, b, R, hΔ, hroot, -, _, hev, hlpos, -, -, hb, hpos⟩ :=
    P.toBorelTorus.exists_cellDatum hG
  obtain ⟨deg, hdeg, -⟩ := P.exists_isPositiveGrading_radical hG
  have hinj := P.productHom_injective (P.injective_torus_radical hG)
  obtain ⟨r, hr⟩ := P.exists_torusRetraction hinj hdeg
  obtain ⟨_, hrt⟩ := exists_isContraction_borel hG hr
  have hfix (ν : Λ →+ ℤ) : fixedIdeal (innerAction (P.torusRestriction.comp r)) ν = ⊥ :=
    eq_bot_iff.2 fun a ha => (hrt.apply_apply a).symm.trans
      (apply_eq_zero_of_mem_fixedIdeal (P.torusRestriction.comp r) ν ha)
  have hcon {ν : Λ →+ ℤ} (hν : P.toBorelTorus.IsDominant ν) :=
    _root_.MainEquivalence.exists_contraction P.torusRestriction
      (attractorIdeal_torusRestriction hG P.toBorelTorus hν) r (hfix _)
  -- the vacuum coefficient, and the kernels of the representation
  obtain ⟨F₀, v, E, δ, V₀, _, i₀, hF₀, hv, hE, -, hvac⟩ := id hcoeff
  obtain ⟨κ, ρ, K, 𝒦, I, w, Φ, hκ, h𝒦, hK, hI, hw, hΦw, hΦκ, hKM⟩ := exists_simpleKernels hG hGd
    hdual ⟨⟨θ, StatementNotions.isInvertible_of_rank_one hθ⟩, hθω.some⟩ hη hS R hΔ hb hroot hev hpos
    hlpos hE M (hV M)
  obtain ⟨c₁, c₁', hcκ, hc₁', hc₁⟩ := hcon hκ
  -- roots, and an atlas of the bundles of constant type
  obtain ⟨R', ⟨j⟩⟩ := exists_borelRoot hG P.toBorelTorus hθ hθω hL
  obtain ⟨b₀, n, x₀, hx₀, hb₀⟩ := exists_isFreeAtlas_borel_constant (X := X) hG P.toBorelTorus hr
    (V := constantType F₀) Function.bijective_id
  let rt : BunPoint X P.toBorelTorus.borelGroup ⥤ (squareRootGerbe L).obj :=
    (LanglandsStatement.rootSection
      (LanglandsTheory.BunPicard.bunStackMap X P.toBorelTorus.borelInclusion) j).toFunctor
  let i : rt ⋙ (squareRootGerbeProj L).toFunctor ≅
    LanglandsTheory.BunPicard.inducedFunctor X P.toBorelTorus.borelInclusion := Iso.refl _
  have : Algebra.Smooth k (constantType F₀).algebra := inferInstanceAs (Algebra.Smooth k k)
  have : Algebra.Smooth k ((squareRootGerbe L).p.obj (rt.obj b₀.right)) :=
    hx₀.smooth_of_smooth
  have hψ₀ {E E' : BundlesOfType X (groupMap r) (constantType F₀)} (m : E ⟶ E') :
      m.right.map (lineValue v ((constantTypeFunctor hinj hr F₀).obj E)) =
        lineValue v ((constantTypeFunctor hinj hr F₀).obj E') :=
    map_lineValue v ((constantTypeFunctor hinj hr F₀).map m)
  -- the second cocharacter, and the moving point
  obtain ⟨N₀, hpt⟩ := exists_forall_pointData hG hr hc₁' hc₁ hcκ F₀ hψ₀
  let _ := Fintype.ofFinite ι
  have hν (j : ι) : ((N₀ + 1) • Δ.level b) (Δ.P.root j) = (2 * (N₀ + 1) : ℕ) * b.height j := by
    rw [AddMonoidHom.smul_apply, Δ.level_root, nsmul_eq_mul]
    push_cast
    ring
  have hN : ∀ α ∈ P.toBorelTorus.positiveRoots, N₀ + 1 ≤ ((N₀ + 1) • Δ.level b) α := by
    rintro α hα
    obtain ⟨j, hj, rfl⟩ := hpos.le hα
    rw [hν]
    have hj : 0 < b.height j := hj
    push_cast
    nlinarith
  have hN' : ∀ α ∈ P.toBorelTorus.positiveRoots, 0 ≤ ((N₀ + 1) • Δ.level b) α := fun α hα =>
    (by positivity : (0 : ℤ) ≤ N₀ + 1).trans (hN α hα)
  obtain ⟨c₂, c₂', hcν, hc₂', hc₂⟩ := hcon hN'
  obtain ⟨c₃, c₃', hcκν, hc₃', hc₃⟩ := hcon (ν := κ + (N₀ + 1) • Δ.level b)
    fun α hα => add_nonneg (hκ α hα) (hN' α hα)
  obtain ⟨U, n', hU, hpt⟩ := hpt (ν := κ + (N₀ + 1) • Δ.level b) (fun α hα =>
    add_le_add_right ((Int.le_add_one le_rfl).trans (hN α hα)) _) hc₃'
      (hc₃.cocharacter_eq hr hcκν)
  obtain ⟨A, x, hx, hA, hxU⟩ := exists_algSpec_range_subset U
  refine ⟨A, x, hx, hA, ?_⟩
  have := algebra_smooth_of_isOpenImmersion x
  have := (isDomain_and_ringKrullDim_eq_one x).1
  obtain ⟨V₁, t₁, ψ₁, z, y, hz, -, hψ₁, hy, hzV, hu⟩ := hpt x hxU
  -- the type over the family, and the coefficient there
  obtain ⟨z₀, β, hP, hβ⟩ := BundlesOfType.exists_baseChange t₁.toTarget b₀
  have hx₀' := hx₀.of_isPushout hP.flip
  have : Algebra.Smooth k t₁.target.algebra := ‹Algebra.Smooth k A›
  have : Algebra.Smooth k ((squareRootGerbe L).p.obj (rt.obj z₀.right)) := hx₀'.smooth_of_smooth
  have hs : t₁.sec.HasDegree 1 := fun K _ _ _ y =>
    ⟨_, hasZeros_comp_equiv (hz.pullback y) (Equiv.ofUnique (Fin 1) PUnit.{u + 1})⟩
  have : IsIso t₁.overFamily.base := inferInstanceAs (IsIso (𝟙 A))
  have hz₀ := hb₀.of_baseChange t₁.toTarget hβ
  obtain ⟨E₁, d, y₁, σ, q, hσ, -, hy₁, -, hJ⟩ :=
    exists_isPushPair_nonempty_coefficientOver_iso.{_, 0, 0} hG R hΔ hb hroot hev hpos hlpos hθω hF₀
      hinj hr hv.isRootCharacter h𝒦 hK i hc₁' hc₂' hc₃' hc₁ hc₂ hc₃ hcκ hcν hcκν t₁.toTarget
      (t := t₁.overFamily) (f := 𝟙 _) (Category.id_comp _) hs hu (by positivity)
      (fun j => (hev _ _).trans (hν j)) hκ hE hw (fun n _ => hI n) hΦw hΦκ hψ₁.overFamily hzV hy hz₀
      hx₀'
  have hx₁ := hy₁.of_iso (.refl _) ((bunStack X (hopfGroup k H)).p.mapIso (i.symm.app E₁.right) ≪≫
    (squareRootGerbe (lineOver L A)).p.mapIso q) (Category.id_comp _)
  -- the coefficient sees the maps, and does not see the class
  intro C C' B a b' r' hr' t ht N f
  obtain ⟨T, i₂, l, _, hl⟩ := hr'.exists_arrow_iso
  have hC₀ : sheafClass C.as.as = pullbackClass (entryValue X BG ⟨0⟩) (toSkeleton (V.obj M)) :=
    (congr_toSkeleton_of_iso a).trans (Tori.toSkeleton_colourPullback _ _)
  refine comp_eq_zero_of_coefficientOver i t₁.toTarget Function.bijective_id hψ₀ hb₀ hz₀
    (fun f r h => comp_eq_zero_of_vacuumObject hGd hη hc hc' adj hG i₀ hE hvac hinj hr i hb₀ hx₀
      f r h) f _ ?_
  have : Algebra.Smooth k ((rootedPairsOff L t₁.sec.partToBase t₁.sec.partToCurve).p.obj σ) := hσ
  exact map_action_eq_zero_of_hasZeros hC hR hG ht N i₂ hl hz hx₁
    (fun h₀ _ hK _ _ η h₁ h₂ => hJ (hKM hC₀ hC _ h₀ hs hK) η (fun j => (h₁ j).1.choose_spec)
      (fun j => (h₁ j).2) h₂)

end SatakeTheory.MainEquivalence

end
