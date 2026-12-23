import Canon.Lemmas.MainEquivalence.CurveBundle.ReducedForm
import Canon.Lemmas.MainEquivalence.DeepBundles.PointMembers
import Canon.Lemmas.MainEquivalence.Transversality.Transversality

/-!
# Levi bundles of deep points

A point of the stack of bundles over the ground field that lies on a deep stratum is induced from a
bundle of a Levi subgroup. The bundles of the opposite parabolic subgroup near this point lie on the
stratum exactly if they come from the Levi subgroup.

## Main results

* `HopfAlgebra.CellDatum.exists_leviPoint`
* `HopfAlgebra.CellDatum.exists_forall_leviPoint_iff`
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open AlgebraicGeometry CurveField HopfAlgebra TensorProduct
open ClassicalLanglands ClassicalLanglands.BunG LanglandsTheory.BunPicard LanglandsSpectral
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open SatakeTheory.CoarseFunctor.Presentation (Restriction restriction)
open SatakeTheory.Parabolic MainEquivalence

variable {k H Λ ι Y : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  [AddCommGroup Λ] [AddCommGroup Y] [Finite ι] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
  {D : CellDatum k H ι Λ Y} [D.P.IsReduced] {b : D.P.Base} {n : b.support → ℕ}
  (V : ∀ i : b.support, D.FundamentalRep b i (n i)) {F : Type u} [Field F] [Algebra k F]
  [IsCurveField k F] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {C : TwoChartCover X.hom} {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F}
  (hψ : TwoChartCurve.IsFunctionField ψ)
  {δ : ℕ} (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.toTwoChartCurve.coord k))))
  [IsAffineHom ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [Flat ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom]
  {J : Set b.support} {l : Λ →+ ℤ} (hJ : ∀ j ∈ J, l (D.P.root j) < 0)
  (hJ' : ∀ j ∉ J, l (D.P.root j) = 0)

include hψ hδ hJ hJ'

/-- **Bundles of the opposite parabolic subgroup over a deep Levi bundle** lie on the stratum exactly
if they come from a Levi bundle. -/
theorem HopfAlgebra.CellDatum.exists_forall_leviPoint_iff (R : RootDecomposition D.torus D.P) :
    ∃ N : ℚ, ∀ θ : b.support → ℤ, (∀ i, N ≤ ∑ j, weightMatrix V i j * θ j) →
      ∀ {e : BunPoint X (parabolicGroup (innerAction D.torus) l)}
        (A : Restriction C ((inducedFunctor X (parabolicToLevi (innerAction D.torus) l)).obj e))
        (B : Restriction C ((inducedFunctor X (parabolicInclusion (innerAction D.torus) l)).obj e)),
        Function.Bijective (algebraMap k e.algebra) → HasLeviType V J δ (genus k F) θ A.family →
        (∀ i, B.family.LineDegreeLE (V i).c δ (genus k F) (θ i)) →
        ((∀ j ∈ J, ¬ B.family.LineDegreeLE (V j).c δ (genus k F) (θ j - 1)) ↔
          ∃ W, Nonempty
            ((inducedFunctor X (leviToParabolic (innerAction D.torus) l)).obj W ⟶ e)) := by
  have h₀ := exists_familyAlong_levi R V hJ hJ' hψ hδ
  obtain ⟨N, hN⟩ := h₀
  refine ⟨N, fun θ hθ e A B he hA hB ↦ ?_⟩
  let E : Restriction C e := restriction C e
  obtain ⟨f, hf⟩ := exists_algHom_bijective he
  obtain ⟨E₀, ⟨hE⟩⟩ := E.family.exists_hom f
  obtain ⟨A₀, ⟨hA₀⟩⟩ := A.family.exists_hom f
  obtain ⟨B₀, ⟨hB₀⟩⟩ := B.family.exists_hom f
  obtain ⟨rA⟩ : Nonempty (FamilyAlong (leviHom (innerAction D.torus) l) A.family E.family) :=
    nonempty_familyAlong_inducedFunctor E A
  obtain ⟨rB⟩ : Nonempty (FamilyAlong (Bialgebra.Quotient.mkBialgHom (R := k)
    (attractorIdeal (innerAction D.torus) l)) B.family E.family) :=
    nonempty_familyAlong_inducedFunctor E B
  obtain ⟨rA₀, -⟩ := rA.exists_familyAlong_hom hA₀ hE
  obtain ⟨rB₀, -⟩ := rB.exists_familyAlong_hom hB₀ hE
  have hB' (j : b.support) (t : ℤ) : B₀.LineDegreeLE (V j).c δ (genus k F) t ↔
      B.family.LineDegreeLE (V j).c δ (genus k F) t :=
    hB₀.cohomologyLE_iff hf (V j).isComatrix _ _
  constructor
  · intro h
    obtain ⟨W₀, ⟨w⟩⟩ := hN θ hθ (hA.of_hom hJ hJ' hA₀) rA₀ rB₀ (fun i ↦ (hB' i _).2 (hB i))
      fun j hj ↦ mt (hB' j _).1 (h j hj)
    obtain ⟨E', q₀, q₁, h⟩ := exists_isRealisation_torsor W₀
    let W : BunPoint X (leviGroup (innerAction D.torus) l) := ⟨.of k k, E'⟩
    obtain ⟨m, hm⟩ := exists_isRestrictionAlong_of_mapAlong E (b := W) ⟨W₀, q₀, q₁, h⟩
      (w.mapAlong ⟨CommAlgCat.ofHom f, hE⟩)
    have hm' : m.map = CommAlgCat.ofHom f := hm.base.symm
    exact ⟨W, nonempty_hom_of_bijective m (by rw [hm']; exact hf)⟩
  · rintro ⟨W, ⟨m⟩⟩ j hj h'
    let G := restriction C ((inducedFunctor X (leviToParabolic (innerAction D.torus) l)).obj W)
    let W₁ : Restriction C W := restriction C W
    obtain ⟨w⟩ : Nonempty (FamilyAlong (inclusionHom (k := k)
      (attractorIdeal_le_fixedIdeal (innerAction D.torus) l)) G.family W₁.family) :=
      nonempty_familyAlong_inducedFunctor W₁ G
    obtain ⟨W₀, ⟨hW⟩⟩ := W₁.family.exists_hom (f.comp m.map.hom)
    obtain ⟨w₀, -⟩ := w.exists_familyAlong_hom (hE.comp (G.hom E m)) hW
    have hW₀ := (hA.of_hom hJ hJ' hA₀).of_hom hJ hJ'
      ((rA₀.trans w₀).toHom (inclusionHom_leviHom (innerAction D.torus) l))
    exact hW₀.not_lineDegreeLE R hJ hJ' hψ hδ (rB₀.trans w₀) hj ((hB' j _).2 h')

variable (hH : IsReductive k H) {r : ℕ} {κ : Fin r → H} {χ : Fin r → Λ}
  (hκ : ∀ a, FDComod.IsComatrix (k := k) (fun _ _ : Fin 1 ↦ κ a))
  (hκχ : ∀ a, D.torus (κ a) = AddMonoidAlgebra.single (χ a) 1)

include hH hκ hκχ

/-- **The Levi bundle of a deep point** over the ground field. The adjoint representation has no
first cohomology on the quotient by the parabolic subgroup, and no sections on its radical. -/
theorem HopfAlgebra.CellDatum.exists_leviPoint :
    ∃ N : ℚ, ∀ (θ : b.support → ℤ) (d : Fin r → ℤ), (∀ i, N ≤ ∑ j, weightMatrix V i j * θ j) →
      ∀ x : BunPoint X ((Spec (.of H)).asOver (Spec (.of k))),
        Function.Bijective (algebraMap k x.algebra) →
        D.HasDegreesLE V κ δ (genus k F) θ d (restriction C x).family →
        (∀ j ∈ J, ¬ (restriction C x).family.LineDegreeLE (V j).c δ (genus k F) (θ j - 1)) →
        ∃ (V₁ : BunPoint X (leviGroup (innerAction D.torus) l)) (A : Restriction C V₁),
          Function.Bijective (algebraMap k V₁.algebra) ∧
          Nonempty ((inducedFunctor X (parabolicInclusion (innerAction D.torus) l)).obj
            ((inducedFunctor X (leviToParabolic (innerAction D.torus) l)).obj V₁) ⟶ x) ∧
          D.degreePart b (Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal _ l)) C ψ
            (D.degreeSet V χ (genus k F) J θ d) V₁ ∧
          HasLeviType V J δ (genus k F) θ A.family ∧
          ∀ {d m : ℕ} {v : Module.Basis (Fin d) k (PointDerivation k H)} {y : Fin d → Λ}
            (_ : ∀ j, IsHomogeneous (innerAction D.torus) (v j) (y j)) {c : Fin d → Fin d → H}
            (_ : ∀ j, adjointCoact k H (v j) = ∑ i, v i ⊗ₜ c i j) (r : Fin m → Fin d),
            Function.Injective r →
            ((∀ i, i ∈ Set.range r ↔ l (y i) < 0) → Function.Surjective (A.family.cech
              (fun i j ↦ inclusionHom (k := k) (attractorIdeal_le_fixedIdeal _ l)
                (normalComatrix _ l c r i j)) 0)) ∧
            ((∀ i, i ∈ Set.range r ↔ 0 < l (y i)) → A.family.sections
              (fun i j ↦ inclusionHom (k := k) (attractorIdeal_le_fixedIdeal _ l)
                (normalComatrix _ l c r i j)) 0 = ⊥) := by
  have h₀ := exists_levi (l := l) V hψ hδ hH hJ hJ' hκ hκχ
  obtain ⟨N, hN⟩ := h₀
  refine ⟨N, fun θ d hθ x hx hle hlt ↦ ?_⟩
  have h₁ := exists_algHom_bijective hx
  obtain ⟨f, hf⟩ := h₁
  have h₂ := (restriction C x).family.exists_hom f
  obtain ⟨T, ⟨hT⟩⟩ := h₂
  have h₃ := hN θ d hθ T (hle.of_hom hκ hT) fun j hj ↦
    mt (hT.cohomologyLE_iff hf (V j).isComatrix _ _).1 (hlt j hj)
  obtain ⟨W, w, ⟨μ, hμ, hWμ⟩, hW, hd⟩ := h₃
  have h₄ := exists_isRealisation_torsor W
  obtain ⟨E, q₀, q₁, h⟩ := h₄
  let V₁ : BunPoint X (leviGroup (innerAction D.torus) l) := ⟨.of k k, E⟩
  let A : Restriction C V₁ := ⟨W, q₀, q₁, h⟩
  exact ⟨V₁, A, Function.bijective_id,
    nonempty_leviBundle_hom (restriction C x) Function.bijective_id A hf hT (.id W) w,
    ⟨W, μ, hμ, hWμ, ⟨A.hom (restriction C V₁) (𝟙 V₁)⟩⟩, hW, hd⟩

end
