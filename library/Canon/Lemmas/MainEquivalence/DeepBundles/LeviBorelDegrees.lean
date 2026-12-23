import Canon.Lemmas.MainEquivalence.DeepBundles.RationalReductions
import Canon.Lemmas.MainEquivalence.DeepBundles.SliceCharts
import Canon.Lemmas.MainEquivalence.Regular.CellVectors

/-!
# The Borel degrees of deep bundles under a Levi subgroup

Let a bundle under a Levi subgroup on a curve have a deep type, and let the bundle that it induces
have the corresponding bounds for its degrees. Then it has a reduction to a Borel subgroup whose
degree satisfies these bounds, reaches those in the type, and is nearly dominant.

## Main result

* `HopfAlgebra.CellDatum.exists_forall_hasBorelDegree_levi`
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open AlgebraicGeometry ClassicalLanglands ClassicalLanglands.BunG CurveField
open HopfAlgebra.BorelTorus LanglandsTheory.BunPicard LanglandsSpectral MainEquivalence
open SatakeTheory.Parabolic TensorProduct
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open SatakeTheory.CoarseFunctor.Presentation (restriction)

section Induced

variable {k : Type u} [Field k] {X M P G : Over (Spec (CommRingCat.of k))} [GrpObj M] [GrpObj P]
  [GrpObj G] [IsAffineHom P.hom] [Flat P.hom] [LocallyOfFinitePresentation P.hom]
  [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom] {i : M ⟶ P} [IsMonHom i]
  {p : P ⟶ G} [IsMonHom p]

/-- The point for a larger group that a point over the ground field induces. -/
private theorem exists_inducedPoint [IsAffineHom M.hom] [Flat M.hom]
    [LocallyOfFinitePresentation M.hom] {r : P ⟶ M} [IsMonHom r] (w : i ≫ r = 𝟙 M)
    {W : BunPoint X M} (hW : Function.Bijective (algebraMap k W.algebra)) :
    ∃ e : BunPoint X P, Function.Bijective (algebraMap k e.algebra) ∧
      Nonempty (W ⟶ (inducedFunctor X r).obj e) ∧
      Nonempty ((inducedFunctor X p).obj ((inducedFunctor X i).obj W) ⟶
        (inducedFunctor X p).obj e) ∧ Nonempty ((inducedFunctor X i).obj W ⟶ e) :=
  have ⟨u, _⟩ := exists_hom_inducedFunctor_self w W
  ⟨(inducedFunctor X i).obj W, hW, ⟨u⟩, ⟨𝟙 _⟩, ⟨𝟙 _⟩⟩

/-- Maps of points over the ground field that are induced in two steps. -/
private theorem nonempty_inducedHom {j : M ⟶ G} [IsMonHom j] (w : i ≫ p = j)
    {V W : BunPoint X M} (hV : Function.Bijective (algebraMap k V.algebra))
    (hW : Function.Bijective (algebraMap k W.algebra))
    (t : (inducedFunctor X p).obj ((inducedFunctor X i).obj V) ⟶
      (inducedFunctor X p).obj ((inducedFunctor X i).obj W)) :
    Nonempty ((inducedFunctor X j).obj W ⟶ (inducedFunctor X j).obj V) := by
  have h : t.map.hom ∘ algebraMap k V.algebra = algebraMap k W.algebra := funext t.map.hom.commutes
  obtain ⟨t'⟩ := nonempty_hom_of_bijective t ((Function.Bijective.of_comp_iff _ hV).1 (h ▸ hW))
  obtain ⟨v, -⟩ := exists_hom_inducedFunctor w V
  obtain ⟨w, hw⟩ := exists_hom_inducedFunctor w W
  obtain ⟨w'⟩ := nonempty_hom_of_bijective w (hw ▸ Function.bijective_id)
  exact ⟨w' ≫ t' ≫ v⟩

end Induced

namespace HopfAlgebra.CellDatum

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver

variable {k H Λ ι Y F : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  [AddCommGroup Λ] [AddCommGroup Y] [Finite ι] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
  {D : CellDatum k H ι Λ Y} [D.P.IsReduced] {b : D.P.Base} {n : b.support → ℕ} [Field F]
  [Algebra k F] [IsCurveField k F] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- **Deep bundles for a Levi subgroup have Borel degrees that are nearly dominant.** -/
theorem exists_forall_hasBorelDegree_levi (V : ∀ i : b.support, D.FundamentalRep b i (n i))
    {C : TwoChartCover X.hom} {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F}
    (hψ : TwoChartCurve.IsFunctionField ψ) {δ : ℕ}
    (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.toTwoChartCurve.coord k))))
    {r : ℕ} {κ : Fin r → H} {χ : Fin r → Λ}
    (hκ : ∀ a, FDComod.IsComatrix (k := k) (fun _ _ : Fin 1 ↦ κ a))
    (hκχ : ∀ a, D.torus (κ a) = AddMonoidAlgebra.single (χ a) 1) (hH : IsReductive k H)
    {P : BorelTorus k H Λ} (hD : D.torus = P.torus)
    (hb : P.positiveRoots = D.P.root '' {i | b.IsPos i}) {J : Set b.support} {l : Λ →+ ℤ}
    (hJ : ∀ j ∈ J, l (D.P.root j) < 0) (hJ' : ∀ j ∉ J, l (D.P.root j) = 0)
    {P' : BorelTorus k (H ⧸ fixedIdeal (innerAction D.torus) l) Λ}
    (hφ : ∀ a, P'.torus (Ideal.Quotient.mk _ a) = P.torus a)
    (hB : P'.borel ≤ P.borel.map (Ideal.Quotient.mk _)) :
    ∃ N : ℚ, ∀ (θ : b.support → ℤ) (d : Fin r → ℤ), (∀ i, N ≤ ∑ j, weightMatrix V i j * θ j) →
      ∀ E : BunPoint X (leviGroup (innerAction D.torus) l),
        Function.Bijective (algebraMap k E.algebra) →
        HasLeviType V J δ (genus k F) θ (restriction C E).family →
        D.HasDegreesLE V κ δ (genus k F) θ d (restriction C (leviBundle E)).family →
          ∃ μ ∈ D.degreeSet V χ (genus k F) J θ d, HasBorelDegree P' E μ := by
  obtain ⟨R⟩ := D.nonempty_rootDecomposition (hD ▸ P.torus_surjective)
  have h₀ := exists_leviPoint V hψ hδ hJ hJ' hH hκ hκχ
  have h₁ := exists_forall_leviPoint_iff V hψ hδ hJ hJ' R
  obtain ⟨N₀, hN₀⟩ := h₀
  obtain ⟨N₁, hN₁⟩ := h₁
  refine ⟨max N₀ N₁, fun θ d hθ E hE hT hd ↦ ?_⟩
  have h₂ := exists_inducedPoint (p := parabolicInclusion (innerAction D.torus) l)
    (leviToParabolic_parabolicToLevi (innerAction D.torus) l) hE
  obtain ⟨e, he, ⟨u⟩, ⟨v⟩, hEe⟩ := h₂
  let A := restriction C ((inducedFunctor X (parabolicToLevi (innerAction D.torus) l)).obj e)
  let B := restriction C ((inducedFunctor X (parabolicInclusion (innerAction D.torus) l)).obj e)
  have h₃ := hN₀ θ d (fun i ↦ (le_max_left _ _).trans (hθ i)) (leviBundle E) hE hd fun j hj hlt ↦
    (hN₁ θ (fun i ↦ (le_max_right _ _).trans (hθ i)) A B he
      (hT.of_hom hJ hJ' ((restriction C E).hom A u)) fun i ↦
        (hd.1 i).of_hom (V i).isComatrix _ ((restriction C (leviBundle E)).hom B v)).2 ⟨E, hEe⟩ j hj
          (hlt.of_hom (V j).isComatrix _ ((restriction C (leviBundle E)).hom B v))
  obtain ⟨V₁, A₁, hV₁, ⟨t⟩, ⟨W, μ, hμ, hW, ⟨w⟩⟩, hA₁, -⟩ := h₃
  have h₄ := nonempty_inducedHom (leviToParabolic_parabolicInclusion (innerAction D.torus) l)
    hV₁ hE t
  obtain ⟨t'⟩ := h₄
  have h₅ := hT.nonempty_hom R V hψ hδ hJ hJ'
    (hA₁.of_hom hJ hJ' (A₁.hom (restriction C V₁) (𝟙 V₁))) hE hV₁ t'
  obtain ⟨m⟩ := h₅
  have hm : m.map.hom.comp (Algebra.ofId k V₁.algebra) = Algebra.ofId k E.algebra :=
    Subsingleton.elim _ _
  exact ⟨μ, hμ, hasBorelDegree_of_degreePart (φ := Bialgebra.Quotient.mkBialgHom (R := k)
    (fixedIdeal (innerAction D.torus) l)) hH hD hb hψ (isReductive_fixed R l) hφ hB
    ⟨W, μ, rfl, hW, ⟨hm ▸ ((restriction C V₁).hom (restriction C E) m).comp w⟩⟩⟩

end HopfAlgebra.CellDatum

end
