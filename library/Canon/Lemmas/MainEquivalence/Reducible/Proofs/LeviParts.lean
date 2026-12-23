import Canon.Lemmas.LanglandsStatement.DetLine.Existence
import Canon.Lemmas.MainEquivalence.Contraction.Proofs.TranslatedTypes
import Canon.Lemmas.MainEquivalence.LeviTwist.Proofs.DetLine
import Canon.Lemmas.MainEquivalence.LeviTwist.Proofs.TwistedEquivalences
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.DeepParts

/-!
# Restriction of half-twisted crystals to deep parts of a Levi subgroup

The determinant lines of a reductive group and of a Levi subgroup differ by a square, so that
half-twisted crystals for the group restrict to half-twisted crystals for the Levi subgroup.  On
bundles of deep types every crystal for the Levi subgroup is such a restriction.

## Main results

* `HopfAlgebra.CellDatum.DeepTypes.eventually_exists_halfTwistedAlong_iso`: crystals for the Levi
  subgroup are restrictions.
* `HopfAlgebra.CellDatum.DeepTypes.eventually_ofBorelDegree_sub_le`: translations from one type to
  the next.
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open AlgebraicGeometry ClassicalLanglands CurveField DerivedGeometry Filter LanglandsTheory.BunPicard
open LanglandsStatement MainEquivalence Pretriangulated SatakeTheory.MainEquivalence
open SatakeTheory.Parabolic TensorProduct
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open DerivedGeometry.ClassicalPrestack (restrictPointsι)
open SatakeTheory (StableHomotopy)

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

/-- A functor has extensions of objects if it has them up to an equivalence. -/
theorem CategoryTheory.Functor.exists_iso_of_comp_equivalence {𝒞 ℰ ℰ' : Type*} [Category* 𝒞]
    [Category* ℰ] [Category* ℰ'] {P : 𝒞 ⥤ ℰ} {Φ : 𝒞 ⥤ ℰ'} {Q : ℰ ⥤ ℰ'} [Q.IsEquivalence]
    (i : Φ ≅ P ⋙ Q) {𝒪 : ObjectProperty 𝒞} (h : ∀ K, ∃ A, 𝒪 A ∧ Nonempty (P.obj A ≅ K) ∧
      ∀ A', 𝒪 A' → Function.Bijective (P.map : (A' ⟶ A) → _)) (Y : ℰ') :
    ∃ A, 𝒪 A ∧ Nonempty (Φ.obj A ≅ Y) ∧
      ∀ A', 𝒪 A' → Function.Bijective (Φ.map : (A' ⟶ A) → _) := by
  obtain ⟨A, hA, ⟨j⟩, h⟩ := h (Q.objPreimage Y)
  refine ⟨A, hA, ⟨i.app A ≪≫ Q.mapIso j ≪≫ Q.objObjPreimageIso Y⟩, fun A' hA' ↦ ?_⟩
  have h₁ := (((i.symm.app A').homCongr (i.symm.app A)).bijective.comp
    ((Functor.FullyFaithful.ofFullyFaithful Q).map_bijective _ _)).comp (h A' hA')
  exact (congrArg Function.Bijective (funext fun f ↦ (NatIso.naturality_2 i f).symm)).mpr h₁

namespace HopfAlgebra.CellDatum.DeepTypes

variable {k H Λ ι Y F : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  [AddCommGroup Λ] [AddCommGroup Y] [Finite ι] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
  {D : CellDatum k H ι Λ Y} [D.P.IsReduced] {b : D.P.Base} {n : b.support → ℕ}
  {V : ∀ i : b.support, D.FundamentalRep b i (n i)} {q μ : Λ →+ ℤ} {j₀ : b.support}
  (θ : DeepTypes V q μ j₀) [Field F] [Algebra k F] [IsCurveField k F]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F} (hψ : TwoChartCurve.IsFunctionField ψ) {δ : ℕ}
  (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.toTwoChartCurve.coord k))))
  (h₀ : μ (D.P.root j₀) < 0) (h : ∀ j : b.support, j ≠ j₀ → μ (D.P.root j) = 0)
  {r : ℕ} {κ : Fin r → H} {χ : Fin r → Λ}
  (hκ : ∀ a, FDComod.IsComatrix (k := k) (fun _ _ : Fin 1 ↦ κ a))
  (hκχ : ∀ a, D.torus (κ a) = AddMonoidAlgebra.single (χ a) 1)

include hψ hδ h₀ h hκ hκχ

/-- **Half-twisted crystals for the Levi subgroup** on the bundles of a deep type are restrictions
of crystals that vanish below the stratum. -/
theorem eventually_exists_halfTwistedAlong_iso (hH : IsReductive k H)
    (R : RootDecomposition D.torus D.P) {P : BorelTorus k H Λ} (hD : D.torus = P.torus)
    {ϑ : X.left.Modules} (hϑ : Scheme.Modules.IsLocallyFreeOfRank 1 ϑ)
    (hϑω : Nonempty (Scheme.Modules.tensorObj ϑ ϑ ≅ Scheme.canonicalBundle X.hom))
    {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))} (hL : IsDetLine L)
    {N S : StackLine (bunStack X (leviGroup (innerAction D.torus) μ))}
    (ε : (N.tensor (S.tensor S)).Iso
      (L.pullback (bunStackMap X (leviInclusion (innerAction D.torus) μ)))) :
    ∀ᶠ m in atTop, ∀ (s : ℤ) (hT : ∀ {a b : (bunStack X (leviGroup (innerAction D.torus) μ)).obj},
        (a ⟶ b) → θ.levi C δ (genus k F) m κ χ a → θ.levi C δ (genus k F) m κ χ b),
      let Φ := StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted N)
        (LeviTwist.halfTwistedAlong (bunStackMap X (leviInclusion (innerAction D.torus) μ)) ε) ⋙
          shiftFunctor _ s ⋙ pullHalfTwisted (restrictPointsι _ _ hT) (.refl _)
      ∀ K, ∃ A, vanishingHalfTwisted L (θ.below C δ (genus k F) m) A ∧ Nonempty (Φ.obj A ≅ K) ∧
        ∀ A', vanishingHalfTwisted L (θ.below C δ (genus k F) m) A' →
          Function.Bijective (Φ.map : (A' ⟶ A) → _) := by
  obtain ⟨R₀, hR₀⟩ := LeviTwist.exists_detLine_levi (C := X) hH
    (R.toBorelTorus (hD ▸ P.isMaximalTorus) b) hϑ hϑω (-μ)
  obtain ⟨L₀, hL₀⟩ := exists_isDetLine (H ⧸ fixedIdeal (innerAction D.torus) (-μ)) X
  obtain ⟨e⟩ := hR₀ L L₀ hL hL₀
  refine (θ.eventually_exists_pullHalfTwisted_iso hψ hδ h₀ h hκ hκχ R e.symm).mono
    fun m hm s hT ↦ ?_
  obtain ⟨Q, _, ⟨i⟩⟩ := exists_isEquivalence_comp_pullHalfTwisted
    (bunStackMap X (leviInclusion (innerAction D.torus) μ)) ε
    (restrictPointsι _ (θ.levi C δ (genus k F) m κ χ) hT)
  let G := pullHalfTwisted (restrictPointsι _ (θ.levi C δ (genus k F) m κ χ) hT)
    (.refl (N.pullback _))
  refine Functor.exists_iso_of_comp_equivalence (Q := Q ⋙ shiftFunctor _ s) ?_ (hm hT)
  exact Functor.isoWhiskerLeft _ (G.commShiftIso s) ≪≫ Functor.isoWhiskerRight i (shiftFunctor _ s)

/-- **Translations by `-μ`** take the bundles for the Levi subgroup of one type to those of the
next. -/
theorem eventually_ofBorelDegree_sub_le (hH : IsReductive k H) {P : BorelTorus k H Λ}
    (hD : D.torus = P.torus) (hb : P.positiveRoots = D.P.root '' {i | b.IsPos i})
    {P' : BorelTorus k (H ⧸ fixedIdeal (innerAction D.torus) μ) Λ}
    (hP' : ∀ a, P'.torus (Ideal.Quotient.mk _ a) = P.torus a)
    (hN' : ∀ a ∈ P.radical, Ideal.Quotient.mk _ a ∈ P'.radical)
    (hB : P'.borel ≤ P.borel.map (Ideal.Quotient.mk _)) :
    ∀ᶠ m : ℕ in atTop, ∀ W : BunPoint X (leviGroup (innerAction D.torus) μ),
      Function.Bijective (algebraMap k W.algebra) → θ.levi C δ (genus k F) m κ χ W →
        ∃ d : Module.Dual ℤ Λ, HasBorelDegree P' W d.toAddMonoidHom ∧
          ofBorelDegree (X := X) P' {d - μ.toIntLinearMap} ≤
            θ.levi C δ (genus k F) (m + 1) κ χ := by
  obtain ⟨N, hN⟩ := exists_forall_ofBorelDegree_add_le V hψ hδ (J := {j₀}) (l := μ) (by simpa)
    (fun j hj ↦ h j hj) hκ hκχ hH hD hb hP' hN' hB (C := C)
  have h₁ := θ.eventually_le_sum N
  refine (h₁.and ((tendsto_add_atTop_nat 1).eventually h₁)).mono fun m hm W hW hW' ↦ ?_
  have h₂ (i) (hi : i ∈ b.support) : 0 ≤ (-μ.toIntLinearMap) (D.P.root i) := by
    obtain hj | hj := eq_or_ne (⟨i, hi⟩ : b.support) j₀
    · exact neg_nonneg.2 (congrArg (fun j : b.support ↦ μ (D.P.root j)) hj ▸ h₀).le
    · exact neg_nonneg.2 (h _ hj).le
  have h₃ (j) (hj : j ∈ ({j₀} : Set b.support)) :
      θ.type m j + (-μ.toIntLinearMap) ((V j).weight 0) = θ.type (m + 1) j := by
    rw [Set.mem_singleton_iff.1 hj, θ.type_self, θ.type_self]
    simp
    ring
  obtain ⟨d, hd, hd'⟩ := hN (θ.type m) (θ.type (m + 1)) hm.1 hm.2 h₂ (θ.type_sub_le m) h₃ hW
    hW'.1 hW'.2
  have h₄ : (fun a ↦ q (χ a) - (m + 1 : ℕ) * μ (χ a)) =
      fun a ↦ q (χ a) - m * μ (χ a) + (-μ.toIntLinearMap) (χ a) := by
    funext a
    simp
    ring
  refine ⟨d, hd, ?_⟩
  rw [sub_eq_add_neg]
  exact hd'.trans fun W hW ↦ ⟨hW.1, h₄ ▸ hW.2⟩

end HopfAlgebra.CellDatum.DeepTypes

end
