import Canon.Lemmas.MainEquivalence.Contraction.Proofs.PartExtension
import Canon.Lemmas.MainEquivalence.DeepBundles.ContractedAutomorphisms
import Canon.Lemmas.MainEquivalence.DeepBundles.OppositeContraction
import Canon.Lemmas.MainEquivalence.DeepBundles.OppositeLevi
import Canon.Lemmas.MainEquivalence.DeepBundles.OppositeReductions
import Canon.Lemmas.MainEquivalence.DeepBundles.Proofs.ReachedSlices

/-!
# Half-twisted crystals extend from deep Levi bundles

The bundles for a reductive group whose degrees are bounded by a deep type `θ`, and reach the bound
at the simple roots in `J`, are those for a Levi subgroup of type `θ`, with contractible groups of
automorphisms added. So half-twisted crystals on the stack of these Levi bundles have direct images
on the stack of all bundles.

## Main results

* `HopfAlgebra.CellDatum.HasLeviType.not_lineDegreeLE_induced`: bundles induced from deep Levi
  bundles.
* `HopfAlgebra.CellDatum.exists_pullHalfTwisted_iso_of_hasLeviType`
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open AlgebraicGeometry ClassicalLanglands CurveField DerivedGeometry LanglandsTheory.BunPicard
open ClassicalLanglands.BunG HopfAlgebra LanglandsStatement LanglandsSpectral
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor.Presentation (Restriction restriction)
open MainEquivalence SatakeTheory.MainEquivalence SatakeTheory.Parabolic TensorProduct
open SatakeTheory.OneLabel (ZeroOver)
open SatakeTheory (StableHomotopy)

namespace HopfAlgebra.CellDatum

variable {k H Λ ι Y : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  [AddCommGroup Λ] [AddCommGroup Y] [Finite ι] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
  {D : CellDatum k H ι Λ Y} [D.P.IsReduced] (R : RootDecomposition D.torus D.P) {b : D.P.Base}
  {n : b.support → ℕ} (V : ∀ i : b.support, D.FundamentalRep b i (n i)) {F : Type u} [Field F]
  [Algebra k F] [IsCurveField k F] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F} (hψ : TwoChartCurve.IsFunctionField ψ) {δ : ℕ}
  (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.toTwoChartCurve.coord k))))
  [IsAffineHom ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [Flat ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom]
  {J : Set b.support} {l : Λ →+ ℤ} (hJ : ∀ j ∈ J, l (D.P.root j) < 0)
  (hJ' : ∀ j ∉ J, l (D.P.root j) = 0)

omit [Module.Finite ℤ Λ] in
include R hψ hδ hJ hJ' in
/-- **Bundles induced from deep Levi bundles lie on the stratum**, over the ground field. -/
theorem HasLeviType.not_lineDegreeLE_induced {θ : b.support → ℤ}
    {W : BunPoint X (leviGroup (innerAction D.torus) l)}
    (hk : Function.Bijective (algebraMap k W.algebra))
    (hW : HasLeviType V J δ (genus k F) θ (restriction C W).family) {j : b.support} (hj : j ∈ J) :
    ¬ (restriction C ((inducedFunctor X (leviInclusion (innerAction D.torus) l)).obj
      W)).family.LineDegreeLE (V j).c δ (genus k F) (θ j - 1) := by
  let A := restriction C W
  let B := restriction C ((inducedFunctor X (leviInclusion (innerAction D.torus) l)).obj W)
  obtain ⟨f, hf⟩ := exists_algHom_bijective hk
  obtain ⟨A₀, ⟨hA⟩⟩ := A.family.exists_hom f
  obtain ⟨B₀, ⟨hB⟩⟩ := B.family.exists_hom f
  obtain ⟨r⟩ : Nonempty (FamilyAlong (Bialgebra.Quotient.mkBialgHom (R := k)
    (fixedIdeal (innerAction D.torus) l)) B.family A.family) :=
    nonempty_familyAlong_inducedFunctor A B
  obtain ⟨r₀, -⟩ := r.exists_familyAlong_hom hB hA
  exact fun h ↦ (hW.of_hom hJ hJ' hA).not_lineDegreeLE R hJ hJ' hψ hδ r₀ hj
    ((hB.cohomologyLE_iff hf (V j).isComatrix _ _).2 h)

variable {r : ℕ} {κ : Fin r → H} {χ : Fin r → Λ}
  (hκ : ∀ a, FDComod.IsComatrix (k := k) (fun _ _ : Fin 1 ↦ κ a))
  (hκχ : ∀ a, D.torus (κ a) = AddMonoidAlgebra.single (χ a) 1)

include R hψ hδ hJ hJ' hκ

omit [Module.Finite ℤ Λ] in
/-- Deep Levi bundles do not induce bundles below the stratum. -/
theorem HasLeviType.subsingleton_of_induced {θ : b.support → ℤ} {d : Fin r → ℤ}
    {U : ObjectProperty (BunPoint X ((Spec (.of H)).asOver (Spec (.of k))))}
    (hU : (bunStack X _).IsOpenPart U)
    (hUθ : ∀ e, Function.Bijective (algebraMap k e.algebra) →
      D.HasDegreesLE V κ δ (genus k F) θ d (restriction C e).family → (¬ U e ↔
        ∀ j ∈ J, ¬ (restriction C e).family.LineDegreeLE (V j).c δ (genus k F) (θ j - 1)))
    {W : BunPoint X (leviGroup (innerAction D.torus) l)}
    (hW : HasLeviType V J δ (genus k F) θ (restriction C W).family)
    (hWd : D.HasDegreesLE V κ δ (genus k F) θ d (restriction C
      ((inducedFunctor X (leviInclusion (innerAction D.torus) l)).obj W)).family)
    (hWU : U ((inducedFunctor X (leviInclusion (innerAction D.torus) l)).obj W)) :
    Subsingleton W.algebra := by
  let I := bunStackMap X (leviInclusion (innerAction D.torus) l)
  have hT := isOpenPart_hasLeviType (δ := δ) (g := genus k F) (θ := θ) V hJ hJ' C
  have hT' := (isOpenPart_hasDegreesLE (δ := δ) (C := C) V hκ (genus k F) θ d).inverseImage I
  by_contra h
  have := not_subsingleton_iff_nontrivial.1 h
  obtain ⟨w, -, -, hw, -⟩ := exists_smooth_of_forall_bundle (isReductive_fixed R l)
    (V := ![_, _, _]) (Q := fun _ ↦ False)
    (Fin.forall_fin_succ.2 ⟨hT, Fin.forall_fin_two.2 ⟨hT', hU.inverseImage I⟩⟩) (fun v hv h ↦
      ((hUθ _ hv (h 1)).2 (fun j hj ↦ not_lineDegreeLE_induced R V hψ hδ hJ hJ' hv (h 0) hj)
        (h 2)).elim) (Fin.forall_fin_succ.2 ⟨hW, Fin.forall_fin_two.2 ⟨hWd, hWU⟩⟩)
    (Classical.arbitrary _)
  exact hw

include hκχ

/-- **Half-twisted crystals extend from deep Levi bundles.** Let `U` be the part of the stack of
bundles below the stratum of a deep type `θ`. Each half-twisted crystal on the Levi bundles of this
type is the inverse image of one on the stack of bundles that vanishes over `U`, and maps from other
crystals of this kind are those of inverse images. -/
theorem exists_pullHalfTwisted_iso_of_hasLeviType :
    ∃ N : ℚ, ∀ (θ : b.support → ℤ) (d : Fin r → ℤ), (∀ i, N ≤ ∑ j, weightMatrix V i j * θ j) →
      ∀ {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))}
        {L' : StackLine (bunStack X (leviGroup (innerAction D.torus) (-l)))}
        (_ : (L'.pullback (bunStackMap X (parabolicToLevi (innerAction D.torus) (-l)))).Iso
          (L.pullback (bunStackMap X (parabolicInclusion (innerAction D.torus) (-l)))))
        {U : ObjectProperty (BunPoint X ((Spec (.of H)).asOver (Spec (.of k))))},
        (bunStack X _).IsOpenPart U →
        (∀ e, Function.Bijective (algebraMap k e.algebra) →
          D.HasDegreesLE V κ δ (genus k F) θ d (restriction C e).family → (¬ U e ↔
            ∀ j ∈ J, ¬ (restriction C e).family.LineDegreeLE (V j).c δ (genus k F) (θ j - 1))) →
        ∀ {T : ObjectProperty (bunStack X (leviGroup (innerAction D.torus) l)).obj}
          (hT : ∀ {a b : (bunStack X (leviGroup (innerAction D.torus) l)).obj},
            (a ⟶ b) → T a → T b),
          (∀ W, T W ↔ HasLeviType V J δ (genus k F) θ (restriction C W).family ∧
            D.HasDegreesLE V κ δ (genus k F) θ d (restriction C
              ((inducedFunctor X (leviInclusion (innerAction D.torus) l)).obj W)).family) →
          ∀ K : StableHomotopy (isStableCategory_halfTwisted (L.pullback
            ((restrictPointsι _ T hT).comp
              (bunStackMap X (leviInclusion (innerAction D.torus) l))))),
            ∃ A, ZeroOver {y | U (SquareRootPoint.point y)} ((ofHalfTwisted L).obj A) ∧
              Nonempty ((pullHalfTwisted ((restrictPointsι _ T hT).comp
                (bunStackMap X (leviInclusion (innerAction D.torus) l))) (.refl _)).obj A ≅ K) ∧
              ∀ A', ZeroOver {y | U (SquareRootPoint.point y)} ((ofHalfTwisted L).obj A') →
                Function.Bijective ((pullHalfTwisted ((restrictPointsι _ T hT).comp
                  (bunStackMap X (leviInclusion (innerAction D.torus) l)))
                    (.refl (L.pullback _))).map : (A' ⟶ A) → _) := by
  obtain ⟨N₁, h₁⟩ := exists_smooth_sliceBase R V hψ hδ hJ hJ' hκ hκχ (X := X)
  obtain ⟨N₂, h₂⟩ := exists_smooth_slicePoint R V hψ hδ hJ hJ' hκ hκχ (X := X)
  refine ⟨max N₁ N₂, fun θ d hθ L L' e U hU hUθ T hT hT' K ↦ ?_⟩
  let τ := innerAction D.torus
  let p := bunStackMap X (parabolicInclusion τ l)
  let q := bunStackMap X (parabolicToLevi τ l)
  let T₀ : ObjectProperty (bunStack X (leviGroup τ l)).obj := fun W ↦ ∃ S : SliceChart p q U,
    (HasLeviType V J δ (genus k F) θ (restriction C S.base).family ∧
      D.HasDegreesLE V κ δ (genus k F) θ d (restriction C (p.obj S.chart.point)).family) ∧
    Nonempty (S.base ⟶ W)
  have hT₀ {a b : (bunStack X (leviGroup τ l)).obj} (f : a ⟶ b) : T₀ a → T₀ b :=
    fun ⟨S, hS, ⟨g⟩⟩ ↦ ⟨S, hS, ⟨g ≫ f⟩⟩
  have hW := isOpenPart_hasDegreesLE (δ := δ) (C := C) V hκ (genus k F) θ d
  obtain ⟨α₁⟩ := nonempty_bunStackMap_comp_iso X (leviToParabolic_parabolicInclusion τ l)
  obtain ⟨α₂⟩ := nonempty_bunStackMap_comp_iso X (leviToOpposite_parabolicInclusion τ l)
  obtain ⟨β⟩ := nonempty_bunStackMap_retract_iso X (leviToParabolic_parabolicToLevi τ l)
  obtain ⟨ρ, hρ, hρ₁, hρ₂, hρ₃, hρ₄⟩ := exists_isHomFamily_opposite τ l
  obtain ⟨c₀, hc₀, h₃, h₄⟩ := exists_contraction_kernelAutomorphisms hρ hρ₁ hρ₂ hρ₃ hρ₄
    (restrictPointsι _ T₀ hT₀)
  -- the universal points of slices
  have h₅ {S : SliceChart p q U} {y : (bunStack X (parabolicGroup τ l)).obj} (f : S.base ⟶ q.obj y)
      (hS : D.HasDegreesLE V κ δ (genus k F) θ d (restriction C (p.obj S.chart.point)).family) :
      D.HasDegreesLE V κ δ (genus k F) θ d (restriction C (p.obj y)).family := by
    obtain ⟨g, -⟩ := S.exists_comp_map_eq f
    exact hW.of_hom (p.map g) hS
  have hTT (x) (hx : T₀ x) : T x := by
    obtain ⟨S, ⟨hS, hS'⟩, ⟨f⟩⟩ := hx
    exact (hT' x).2 ⟨hS.of_hom hJ hJ' ((restriction C S.base).hom _ f),
      hW.of_hom (α₁.hom.toNatTrans.app x) (h₅ (f ≫ β.inv.toNatTrans.app x) hS')⟩
  refine exists_pullHalfTwisted_iso_of_parts hT hT₀ hTT (fun x hx _ 𝔭 ↦ ?_) hW
    (fun y ⟨S, hS, ⟨f⟩⟩ ↦ h₅ f hS.2) hU (fun a _ ↦ ?_)
    (fun x ⟨S, hS, f⟩ ↦ ⟨S, ⟨S, hS, ⟨𝟙 _⟩⟩, f⟩) β (fun x hx hxU ↦ ?_) (fun x hx _ 𝔭 ↦ ?_)
    (z' := bunStackMap X (leviToOpposite τ l)) (q' := bunStackMap X (parabolicToLevi τ (-l)))
    (p' := bunStackMap X (parabolicInclusion τ (-l))) (bijective_map_leviToOpposite τ l)
    (α₂ ≪≫ α₁.symm) e (fun x y hx hy hr ↦ bijective_map_opposite R V hψ hδ hJ hJ'
      ((hT' x).1 (hTT x hx)).1 ((hT' y).1 (hTT y hy)).1 hr) c₀ hc₀ h₃ h₄
    (Bicategory.whiskerLeftIso (B := BasedCategory (CommAlgCat k)) (restrictPointsι _ T hT) α₂) K
  · obtain ⟨S, y, m, hS, hy, hm⟩ := h₁ θ d (fun i ↦ (le_max_left _ _).trans (hθ i)) hU hUθ x
      ((hT' x).1 hx).1 ((hT' x).1 hx).2 𝔭
    exact ⟨y, m, ⟨S, hS, hy⟩, hm⟩
  · obtain ⟨x, f, hx, -⟩ := exists_descend_bunStack X (R.isReductive b) a
    exact ⟨x, hx, ⟨f⟩⟩
  · exact ((hT' x).1 (hTT x hx)).1.subsingleton_of_induced R V hψ hδ hJ hJ' hκ hU hUθ
      ((hT' x).1 (hTT x hx)).2 (hU.of_hom (α₁.hom.toNatTrans.app x) hxU)
  · obtain ⟨y, m, hm, hp, h⟩ := h₂ θ d (fun i ↦ (le_max_right _ _).trans (hθ i)) hU hUθ x hx 𝔭
    exact ⟨y, m, hm, hp, h.imp_right fun ⟨S, hS, f⟩ ↦ ⟨S.chart.point, ⟨S, hS, ⟨S.hom⟩⟩, f⟩⟩

end HopfAlgebra.CellDatum

end
