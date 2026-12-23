import Canon.Lemmas.MainEquivalence.DeepBundles.BorelDegrees
import Canon.Lemmas.MainEquivalence.DeepBundles.LineOrders
import Canon.Lemmas.MainEquivalence.DeepBundles.NearTypes
import Canon.Lemmas.SatakeTheory.Parabolic.LeviPinning
import Canon.MainEquivalence.BorelDegree
import Canon.MainEquivalence.DeepFamily

/-!
# Deep bundles from Borel degrees

A bundle on a curve with a reduction to a Borel subgroup of degree `d` has a rational point with
these degrees. So a bundle for a Levi subgroup is deep if its degrees are small, and the bundles
whose degrees are near those of a large multiple of a one-parameter group have one deep type.

## Main results

* `HopfAlgebra.CellDatum.degreePart_of_hasBorelDegree`: the degrees of rational points.
* `HopfAlgebra.CellDatum.exists_forall_hasLeviType_of_hasBorelDegree`: one deep type.
* `MainEquivalence.isDeepFamily_of_hasBorelDegree`: bundles of small degrees are deep.
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open MonoidalCategory AlgebraicGeometry AlgebraicSet CurveField ClassicalLanglands
open ClassicalLanglands.BunG HopfAlgebra.BorelTorus LanglandsSpectral MainEquivalence
open PositiveGradedBialgebra SatakeTheory.Parabolic TensorProduct
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open SatakeTheory.CoarseFunctor.Presentation (restriction)
open SatakeTheory.MainEquivalence (curveGenus genus_eq_curveGenus isFunctionField_ofOverlap)

namespace HopfAlgebra.CellDatum

variable {k H L Λ ι Y F : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [AddCommGroup Y] [Finite ι] {D : CellDatum k H ι Λ Y} {b : D.P.Base}
  [Field F] [Algebra k F] [IsCurveField k F] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F} (hψ : TwoChartCurve.IsFunctionField ψ)
  (hH : IsReductive k H) {P : BorelTorus k H Λ} (hD : D.torus = P.torus)
  (hb : P.positiveRoots = D.P.root '' {i | b.IsPos i})

include hψ hH hD hb

/-- **Bundles with a Borel degree have the degrees of rational points.** -/
theorem degreePart_of_hasBorelDegree [Algebra.FiniteType k H] [CommRing L] [HopfAlgebra k L]
    [Algebra.FinitePresentation k L] [ConnectedSpace (PrimeSpectrum L)] (hL : IsReductive k L)
    {φ : H →ₐc[k] L} {P' : BorelTorus k L Λ} (hφ : ∀ a, P'.torus (φ a) = P.torus a)
    (hN : ∀ a ∈ P.radical, φ a ∈ P'.radical) {E : BunPoint X P'.ambientGroup}
    (hE : Function.Bijective (algebraMap k E.algebra)) {d : Λ →+ ℤ} (hd : HasBorelDegree P' E d) :
    D.degreePart b φ C ψ {d} E := by
  classical
  obtain ⟨B, T, j, t, hj, ht, hT⟩ := hd
  have hinj := P'.productHom_injective (P'.injective_torus_radical hL)
  obtain ⟨deg, hA, -⟩ := P'.exists_isPositiveGrading_radical hL
  obtain ⟨ρ, hρ⟩ := P'.exists_torusRetraction hinj hA
  have ht' := (inducesTorusTorsor_iff hinj hρ).1 ht
  have : Algebra.FiniteType k (AddMonoidAlgebra k Λ) :=
    .of_surjective (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ) P.torus_surjective
  have : Algebra.FinitePresentation k (AddMonoidAlgebra k Λ) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have : Algebra.FiniteType k (L ⧸ P'.borel) :=
    .of_surjective (Ideal.Quotient.mkₐ k _) (Ideal.Quotient.mkₐ_surjective k _)
  have : Algebra.FinitePresentation k (L ⧸ P'.borel) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  -- the families of the bundle and of its reductions
  let EB : BunPoint X P'.borelGroup := ⟨E.algebra, B⟩
  let ET : BunPoint X P'.torusGroup := ⟨E.algebra, T⟩
  let A := restriction C E
  let AB := restriction C EB
  let AT := restriction C ET
  have hid : X ◁ algHomEquivSpec (AlgHom.id k E.algebra) = 𝟙 _ := by
    rw [algHomEquivSpec_id, whiskerLeft_id]
  obtain ⟨κ, -⟩ := exists_familyHomAlong (r := Bialgebra.Quotient.mkBialgHom (R := k) P'.borel)
    (f := AlgHom.id k E.algebra) A.isRealisation AB.isRealisation (t := j)
    (hj.comp_proj.trans (congrArg (_ ≫ ·) hid.symm)) hj.equivariant
  obtain ⟨κ', -⟩ := exists_familyHomAlong (r := ρ) (f := AlgHom.id k E.algebra) AT.isRealisation
    AB.isRealisation (t := t) (ht'.1.trans (congrArg (_ ≫ ·) hid.symm)) ht'.2
  obtain ⟨u⟩ := nonempty_familyAlong_of_eq_id κ rfl
  obtain ⟨v⟩ := nonempty_familyAlong_of_eq_id κ' rfl
  -- their members over the ground field
  obtain ⟨f, hf⟩ := exists_algHom_bijective hE
  obtain ⟨W, ⟨w⟩⟩ := A.family.exists_hom f
  obtain ⟨WB, ⟨wB⟩⟩ := AB.family.exists_hom f
  obtain ⟨WT, ⟨wT⟩⟩ := AT.family.exists_hom f
  obtain ⟨u', -⟩ := u.exists_familyAlong_hom w wB
  obtain ⟨v', -⟩ := v.exists_familyAlong_hom wT wB
  have hf₁ : f.comp (Algebra.ofId k E.algebra) = AlgHom.id k k := Subsingleton.elim _ _
  have hf₂ : (Algebra.ofId k E.algebra).comp f = AlgHom.id k E.algebra :=
    AlgHom.ext fun x ↦ hf.1 (DFunLike.congr_fun hf₁ (f x))
  have hT' (χ) : HasFibreDegree (ET.torsor.associatedBundle (FDComod.character k χ)) (d χ) := hT χ
  refine ⟨W, d, rfl, D.hasDegrees_of_borel hψ hH hL hD hb hφ hN hρ u' v' fun s t ht hs χ ↦ ?_,
    w.nonempty_symm hf₂⟩
  exact finsum_ord_eq_of_hasFibreDegree hψ (V := ET) wT (hT' χ) ht hs

/-- **Bundles with Borel degrees near a deep one have one deep type.** -/
theorem exists_forall_hasLeviType_of_hasBorelDegree [Algebra.FinitePresentation k H]
    [D.P.IsReduced] {δ : ℕ}
    (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.toTwoChartCurve.coord k))))
    {J : Set b.support} {l : Λ →+ ℤ} (hJ : ∀ j ∈ J, l (D.P.root j) < 0)
    (hJ' : ∀ j ∉ J, l (D.P.root j) = 0) {n : b.support → ℕ}
    (V : ∀ i : b.support, D.FundamentalRep b i (n i)) {r : ℕ} {κ : Fin r → H} {χ : Fin r → Λ}
    (hκ : ∀ a, FDComod.IsComatrix (k := k) (fun _ _ : Fin 1 ↦ κ a))
    (hκχ : ∀ a, D.torus (κ a) = AddMonoidAlgebra.single (χ a) 1)
    {P' : BorelTorus k (H ⧸ fixedIdeal (innerAction D.torus) l) Λ}
    (hφ : ∀ a, P'.torus (Ideal.Quotient.mk _ a) = P.torus a)
    (hN : ∀ a ∈ P.radical, Ideal.Quotient.mk _ a ∈ P'.radical) (N : ℚ) (B : ℤ) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ e : b.support → ℤ,
      (∀ j ∈ J, |e j + m * l ((V j).weight 0)| ≤ B) →
      ∃ θ : b.support → ℤ, (∀ i, N ≤ ∑ j, weightMatrix V i j * θ j) ∧ (∀ j ∈ J, θ j = e j) ∧
        ∀ {E : BunPoint X (leviGroup (innerAction D.torus) l)} {d : Λ →+ ℤ},
        Function.Bijective (algebraMap k E.algebra) → HasBorelDegree P' E d →
        (∀ i, |d ((V i).weight 0) + m * l ((V i).weight 0)| ≤ B) →
        (∀ j ∈ J, d ((V j).weight 0) = e j) →
        HasLeviType V J δ (genus k F) θ (restriction C E).family ∧
          D.HasDegreesLE V κ δ (genus k F) θ (fun a ↦ d (χ a))
            (restriction C (leviBundle E)).family := by
  obtain ⟨m₀, h₀⟩ := exists_forall_exists_hasLeviType (C := C) hJ hJ' V hκ hκχ hψ hδ N B
  refine ⟨m₀, fun m hm e he ↦ ?_⟩
  obtain ⟨θ, hθ, hθJ, h⟩ := h₀ m hm e he
  obtain ⟨_, _, _, _, R, -, -, -, _, -⟩ := P.exists_cellDatum hH
  exact ⟨θ, hθ, hθJ, fun {E d} hE hd ↦ h hE (degreePart_of_hasBorelDegree hψ hH hD hb
    (hD ▸ isReductive_fixed R l) hφ hN hE hd)⟩

end HopfAlgebra.CellDatum

namespace MainEquivalence

open HopfAlgebra

/-- **Bundles under a Levi subgroup with small degrees are deep.** -/
theorem isDeepFamily_of_hasBorelDegree {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] (hH : IsReductive k H) (P : BorelTorus k H Λ) {l : Λ →+ ℤ}
    (hl : P.IsDominant l) (C : TwoChartCover X.hom)
    {V : BunPoint X (leviGroup (innerAction P.torus) l)}
    (hV : Function.Bijective (algebraMap k V.algebra)) {d : Λ →+ ℤ}
    (hd : HasBorelDegree (leviBorelTorus hH P l) V d)
    (hα : ∀ α ∈ P.positiveRoots, 0 < l α → d α < 0 ∧ d α < 2 - 2 * curveGenus X) :
    IsDeepFamily (innerAction P.torus) l (restriction C V).family := by
  obtain ⟨ι, _, D, b, R, hD, -, -, _, -, -, -, -, -, hb⟩ := P.exists_cellDatum hH
  have hM := isReductive_fixed R l
  have hψ := isFunctionField_ofOverlap C
  have := C.isDedekindDomain₀ k
  have := C.isDedekindDomain₁ k
  have hg := (hψ.genus_eq (FractionRing C.toTwoChartCurve.A)).trans (genus_eq_curveGenus C _)
  have hd' (i) (hi : l (D.P.root i) < 0) :
      2 * (genus k (ClassicalLanglands.FunctionField X) : ℤ) - 2 < d (D.P.root i) ∧
        0 < d (D.P.root i) := by
    have hi' : ¬ b.IsPos i := fun hi' ↦ hi.not_ge (hl _ (hb.ge ⟨i, hi', rfl⟩))
    have h := hα _ (hb.ge ⟨_, (RootPairing.Base.IsPos.neg_iff_not b i).2 hi', rfl⟩)
    change 0 < l (D.P.root (D.P.reflectionPerm i i)) →
      d (D.P.root (D.P.reflectionPerm i i)) < 0 ∧ d (D.P.root (D.P.reflectionPerm i i)) < _ at h
    rw [D.P.root_reflectionPerm, D.P.reflection_apply_self, map_neg, map_neg] at h
    have := h (by omega)
    rw [hg]
    omega
  clear hα hl
  obtain ⟨B, t, N, h₁, h₂, h₃, h₄, h₅⟩ := P
  obtain rfl : D.torus = t := hD
  have : Algebra.FiniteType k (H ⧸ fixedIdeal (innerAction D.torus) l) :=
    .of_surjective (Ideal.Quotient.mkₐ k _) (Ideal.Quotient.mkₐ_surjective k _)
  have : Algebra.FinitePresentation k (H ⧸ fixedIdeal (innerAction D.torus) l) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  obtain ⟨W, μ, rfl, hW, ⟨w⟩⟩ := D.degreePart_of_hasBorelDegree (C := C) hψ hH rfl hb hM
    (φ := Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal (innerAction D.torus) l))
    (fun _ ↦ rfl) (fun _ ↦ Ideal.mem_map_of_mem _) hV hd
  have h : IsDeepBundle (innerAction D.torus) l W := fun hv _ hc _ hs ↦
    hW.surjective_cech_normal hψ hd' hv hc hs
  exact ((isDeepFamily_iff (Field.toIsField k)).2 h).of_hom w

end MainEquivalence

end
