import Canon.Lemmas.MainEquivalence.DeepBundles.DeepDegrees
import Canon.Lemmas.MainEquivalence.Push.LeviContraction
import Canon.Lemmas.MainEquivalence.Reducible.OppositeReductions
import Canon.Lemmas.MainEquivalence.Reducible.TypeDegree

/-!
# Bundles of a given type at the edge of a deep stratum

Let `B` be a subgroup of a parabolic subgroup that is the inverse image of a Borel subgroup `B'` of
the Levi subgroup. A bundle for `B` whose bundle for the torus has small degrees comes from a bundle
for `B'` if its bundle for the group does not lie below the stratum of these degrees.

## Main results

* `HopfAlgebra.CellDatum.exists_forall_nonempty_iso_of_type`
* `HopfAlgebra.CellDatum.exists_forall_nonempty_iso_of_isDominant`: Borel subgroups of the group.
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open AlgebraicGeometry CurveField HopfAlgebra HopfAlgebra.BorelTorus TensorProduct
open ClassicalLanglands ClassicalLanglands.BunG LanglandsTheory.BunPicard LanglandsSpectral
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open SatakeTheory.CoarseFunctor.Presentation (restriction)
open PositiveGradedBialgebra SatakeTheory.Parabolic MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

variable {k H Λ ι Y : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  [AddCommGroup Λ] [AddCommGroup Y] [Finite ι] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
  {D : CellDatum k H ι Λ Y} [D.P.IsReduced] {b : D.P.Base} {n : b.support → ℕ}
  (V : ∀ i : b.support, D.FundamentalRep b i (n i)) {F : Type u} [Field F] [Algebra k F]
  [IsCurveField k F] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {C : TwoChartCover X.hom} {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F}
  (hψ : TwoChartCurve.IsFunctionField ψ)
  {δ : ℕ} (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.toTwoChartCurve.coord k))))
  {J : Set b.support} {l : Λ →+ ℤ} (hJ : ∀ j ∈ J, l (D.P.root j) < 0)
  (hJ' : ∀ j ∉ J, l (D.P.root j) = 0) {r : ℕ} {κ : Fin r → H} {χ : Fin r → Λ}
  (hκ : ∀ a, FDComod.IsComatrix (k := k) (fun _ _ : Fin 1 ↦ κ a))
  (hκχ : ∀ a, D.torus (κ a) = AddMonoidAlgebra.single (χ a) 1)

section Inverse

variable {τ : H →ₐc[k] AddMonoidAlgebra k Λ} (hτ : D.torus = τ)
  {P' : BorelTorus k (H ⧸ fixedIdeal (innerAction τ) l) Λ}
  {B : Over (Spec (CommRingCat.of k))} [GrpObj B] [IsAffineHom B.hom] [Flat B.hom]
  [LocallyOfFinitePresentation B.hom] {a : B ⟶ parabolicGroup (innerAction τ) l}
  {q : B ⟶ P'.borelGroup} {s : P'.borelGroup ⟶ B}
  {j : B ⟶ (Spec (.of H)).asOver (Spec (.of k))} [IsMonHom a] [IsMonHom q]
  [IsMonHom s] [IsMonHom j]
  (hP : IsPullback a q (parabolicToLevi (innerAction τ) l) P'.borelInclusion)
  (hs : s ≫ q = 𝟙 P'.borelGroup)
  (hsa : s ≫ a = P'.borelInclusion ≫ leviToParabolic (innerAction τ) l)
  (hj : a ≫ parabolicInclusion (innerAction τ) l = j)

include hψ hδ hJ hJ' hτ hP hs hsa hj hκ hκχ

/-- **Bundles of a given type at the edge** of a deep stratum come from the Borel subgroup of the
Levi subgroup. -/
theorem HopfAlgebra.CellDatum.exists_forall_nonempty_iso_of_type
    (R : RootDecomposition D.torus D.P) (hH : IsReductive k H) {P : BorelTorus k H Λ}
    (hD : τ = P.torus) (hb : P.positiveRoots = D.P.root '' {i | b.IsPos i})
    (hφ : ∀ a, P'.torus (Ideal.Quotient.mk _ a) = P.torus a)
    (hN : ∀ a ∈ P.radical, Ideal.Quotient.mk _ a ∈ P'.radical)
    {ρ : AddMonoidAlgebra k Λ →ₐc[k] _ ⧸ P'.borel} (hρ : ∀ f, P'.productHom (ρ f) = f ⊗ₜ[k] 1)
    {π : B ⟶ P'.torusGroup} [IsMonHom π] (hπ : q ≫ groupMap ρ = π) {m : ℤ} (hm : 0 ≤ m) :
    ∃ N : ℚ, ∀ θ : b.support → ℤ, (∀ i, N ≤ ∑ j, weightMatrix V i j * θ j) →
      ∀ {T : BunPoint X P'.torusGroup} {d : Λ →+ ℤ},
        (∀ χ, HasFibreDegree (T.torsor.associatedBundle (FDComod.character k χ)) (d χ)) →
        (∀ i ∈ b.support, -m ≤ d (D.P.root i)) → (∀ i, d ((V i).weight 0) ≤ θ i) →
        (∀ j ∈ J, d ((V j).weight 0) = θ j) →
      ∀ {U : ObjectProperty (BunPoint X ((Spec (.of H)).asOver (Spec (.of k))))},
        (∀ e, Function.Bijective (algebraMap k e.algebra) →
          D.HasDegreesLE V κ δ (genus k F) θ (fun a ↦ d (χ a)) (restriction C e).family → ¬ U e →
            ∀ j ∈ J, ¬ (restriction C e).family.LineDegreeLE (V j).c δ (genus k F) (θ j - 1)) →
        ∀ E : BundlesOfType X π T, Function.Bijective (algebraMap k E.right.algebra) →
          ¬ U ((inducedFunctor X j).obj E.right) →
            ∃ W : BunPoint X P'.borelGroup, Nonempty (E.right ≅ (inducedFunctor X s).obj W) := by
  subst hτ
  have hL := isReductive_fixed R l
  have : Algebra.FiniteType k (H ⧸ fixedIdeal (innerAction D.torus) l) :=
    .of_surjective (Ideal.Quotient.mkₐ k _) (Ideal.Quotient.mkₐ_surjective k _)
  have : Algebra.FinitePresentation k (H ⧸ fixedIdeal (innerAction D.torus) l) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  obtain ⟨N₁, hA⟩ := exists_forall_nonempty_iso V hψ hδ hJ hJ' hP hs hsa hj hκ hκχ R
  obtain ⟨N₂, h6⟩ := exists_forall_hasLeviType_of_degreePart hJ hJ' V hκ hκχ hψ hδ hm
  refine ⟨max N₁ N₂, fun θ hθ T d hd h₁ h₂ h₃ U hU E hE hEU ↦ ?_⟩
  have : IsIso ((inducedSteps X hπ).app E.right) := isIso_of_map _ (by
    rw [map_inducedSteps]
    exact inferInstanceAs (IsIso (𝟙 E.right.algebra)))
  let E' : BundlesOfType X (groupMap ρ) T :=
    StructuredArrow.mk (Y := (inducedFunctor X q).obj E.right)
      (E.hom ≫ inv ((inducedSteps X hπ).app E.right))
  have h := hasBorelDegree_of_type hL hρ hd E'
  obtain ⟨h₄, h₅⟩ := h6 θ (fun i ↦ (le_max_right _ _).trans (hθ i)) hE
    (degreePart_of_hasBorelDegree hψ hH hD hb hL
      (φ := Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal (innerAction D.torus) l)) hφ hN hE h)
      h₁ h₂ h₃
  obtain ⟨w⟩ := hA θ _ (fun i ↦ (le_max_left _ _).trans (hθ i)) hU hE h₄ h₅ hEU
  exact ⟨_, ⟨w.symm⟩⟩

end Inverse

include hψ hδ hJ hJ' hκ hκχ

/-- **Bundles of a given type at the edge**, for a dominant one-parameter group. -/
theorem HopfAlgebra.CellDatum.exists_forall_nonempty_iso_of_isDominant
    (hH : IsReductive k H) {P : BorelTorus k H Λ} (hD : D.torus = P.torus) (hl : P.IsDominant l)
    {R : RootDecomposition P.torus D.P}
    (hR : leviBorelTorus hH (R.toBorelTorus P.isMaximalTorus b) l = leviBorelTorus hH P l)
    {ρ : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel} (hρ : ∀ f, P.productHom (ρ f) = f ⊗ₜ[k] 1)
    {s : H ⧸ P.borel →ₐc[k]
      (H ⧸ fixedIdeal (innerAction P.torus) l) ⧸ (leviBorelTorus hH P l).borel}
    (hs : ∀ x : H, s (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (Ideal.Quotient.mk _ x))
    {m : ℤ} (hm : 0 ≤ m) :
    ∃ N : ℚ, ∀ θ : b.support → ℤ, (∀ i, N ≤ ∑ j, weightMatrix V i j * θ j) →
      ∀ {T : BunPoint X P.torusGroup} {d : Λ →+ ℤ},
        (∀ χ, HasFibreDegree (T.torsor.associatedBundle (FDComod.character k χ)) (d χ)) →
        (∀ i ∈ b.support, -m ≤ d (D.P.root i)) → (∀ i, d ((V i).weight 0) ≤ θ i) →
        (∀ j ∈ J, d ((V j).weight 0) = θ j) →
      ∀ {U : ObjectProperty (BunPoint X ((Spec (.of H)).asOver (Spec (.of k))))},
        (∀ e, Function.Bijective (algebraMap k e.algebra) →
          D.HasDegreesLE V κ δ (genus k F) θ (fun a ↦ d (χ a)) (restriction C e).family → ¬ U e →
            ∀ j ∈ J, ¬ (restriction C e).family.LineDegreeLE (V j).c δ (genus k F) (θ j - 1)) →
        ∀ E : BundlesOfType X (groupMap ρ) T, Function.Bijective (algebraMap k E.right.algebra) →
          ¬ U ((inducedFunctor X P.borelInclusion).obj E.right) →
            ∃ W : BunPoint X (leviBorelTorus hH P l).borelGroup,
              Nonempty (E.right ≅ (inducedFunctor X (groupMap s)).obj W) := by
  classical
  obtain ⟨a, q, s', -, ha, hq, hsq, hs', -, hr⟩ := exists_borelToLevi hH P hl
  obtain rfl : s' = s := BialgHom.coe_toAlgHom_injective <|
    Ideal.Quotient.algHom_ext _ (AlgHom.ext fun x ↦ (hs' x).trans (hs x).symm)
  have hL := isReductive_fixed R l
  have : Algebra.FiniteType k (H ⧸ fixedIdeal (innerAction P.torus) l) :=
    .of_surjective (Ideal.Quotient.mkₐ k _) (Ideal.Quotient.mkₐ_surjective k _)
  let Q := leviBorelTorus hH P l
  obtain ⟨_, hA, -⟩ := Q.exists_isPositiveGrading_radical hL
  obtain ⟨ρ', hρ'⟩ :=
    Q.exists_torusRetraction (Q.productHom_injective (Q.injective_torus_radical hL)) hA
  have hsa : groupMap s' ≫ groupMap a =
      Q.borelInclusion ≫ leviToParabolic (innerAction P.torus) l := by
    have ha' := algHomEquivSpec.injective ((algHomEquivSpec_comp _ _).trans ha)
    let e : H ⧸ attractorIdeal (innerAction P.torus) l →ₐ[k]
        H ⧸ fixedIdeal (innerAction P.torus) l :=
      inclusionHom (k := k) (attractorIdeal_le_fixedIdeal (innerAction P.torus) l)
    have h : (s' : H ⧸ P.borel →ₐ[k] _).comp (a : _ →ₐ[k] H ⧸ P.borel) =
        (Ideal.Quotient.mkₐ k Q.borel).comp e :=
      Ideal.Quotient.algHom_ext _ (AlgHom.ext fun x ↦
        (congrArg s' (DFunLike.congr_fun ha' x)).trans (hs x))
    exact (algHomEquivSpec_comp _ _).symm.trans ((congrArg algHomEquivSpec h).trans
      (algHomEquivSpec_comp _ _))
  exact exists_forall_nonempty_iso_of_type V hψ hδ hJ hJ' hκ hκχ hD hq hsq hsa ha (hD ▸ R) hH
    (P := R.toBorelTorus P.isMaximalTorus b) rfl
    ((show RootDecomposition (R.toBorelTorus P.isMaximalTorus b).torus D.P from R).positiveRoots_eq
      (b := b) rfl)
    (fun _ ↦ rfl) (fun x hx ↦ hR ▸ Ideal.mem_map_of_mem _ hx) hρ' (hr hρ hρ').1 hm

end
