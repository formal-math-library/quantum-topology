import Canon.Lemmas.MainEquivalence.Crystals.Proofs.CarriedCrystals
import Canon.Lemmas.MainEquivalence.CurveBundle.BoundedDegrees
import Canon.Lemmas.MainEquivalence.DeepBundles.DeepDegrees
import Canon.Lemmas.MainEquivalence.DeepBundles.LeviTypeOpen
import Canon.Lemmas.MainEquivalence.DeepBundles.StackMaps
import Canon.Lemmas.MainEquivalence.Parabolic.LeviInclusion
import Canon.Lemmas.MainEquivalence.Reducible.BorelDegree
import Canon.Lemmas.MainEquivalence.UniversalPoints.SliceBases

/-!
# Bundles of a deep Borel degree have a deep type

The bundles for a Levi subgroup with a reduction to the Borel subgroup of a given deep degree lie in
the open part of the bundles of the deep type with this degree.  So a half-twisted crystal that is
carried by the former is carried by the latter.

## Main results

* `MainEquivalence.ofBorelDegree_le_of_forall_point`: open parts that contain the bundles of a Borel
  degree.
* `HopfAlgebra.CellDatum.exists_forall_ofBorelDegree_le`: the bundles of a deep type.
* `HopfAlgebra.CellDatum.eventually_ofBorelDegree_le`: sequences of deep types.
-/

universe u

open CategoryTheory hiding inducedFunctor
open AlgebraicGeometry CurveField ClassicalLanglands ClassicalLanglands.BunG
open DerivedGeometry HopfAlgebra HopfAlgebra.BorelTorus LanglandsSpectral LanglandsStatement
open LanglandsTheory.BunPicard PositiveGradedBialgebra SatakeTheory.Parabolic TensorProduct
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open SatakeTheory.CoarseFunctor.Presentation (restriction)
open Filter MainEquivalence

namespace MainEquivalence

/-- **Bundles of a Borel degree lie in an open part** if those over the ground field do. -/
theorem ofBorelDegree_le_of_forall_point {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (hH : IsReductive k H)
    {P : BorelTorus k H Λ} {D : Set (Module.Dual ℤ Λ)}
    {T : ObjectProperty (bunStack X (hopfGroup k H)).obj} (hT : (bunStack X _).IsOpenPart T)
    (h : ∀ W : BunPoint X (hopfGroup k H), Function.Bijective (algebraMap k W.algebra) →
      ∀ d ∈ D, HasBorelDegree P W d.toAddMonoidHom → T W) : ofBorelDegree P D ≤ T := by
  rintro E ⟨E₀, d, hd, _, hE₀, ⟨f⟩⟩
  have : Algebra.FiniteType k ((bunStack X (hopfGroup k H)).p.obj E₀) :=
    inferInstanceAs (Algebra.FiniteType k E₀.algebra)
  obtain ⟨I, hI⟩ := hT.exists_ideal E₀
  exact (hI E f).2 (ClassicalPrestack.map_eq_top_of_forall_point (J := ⊤)
    (fun W g hW _ => (hI W g).1 (h W hW d hd (hE₀.of_hom hH g))) f (Ideal.map_top _))

end MainEquivalence

namespace HopfAlgebra.CellDatum

variable {k H Λ ι Y F : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  [AddCommGroup Λ] [AddCommGroup Y] [Finite ι] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
  {D : CellDatum k H ι Λ Y} [D.P.IsReduced] {b : D.P.Base} {n : b.support → ℕ}
  (V : ∀ i : b.support, D.FundamentalRep b i (n i)) [Field F] [Algebra k F] [IsCurveField k F]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F} (hψ : TwoChartCurve.IsFunctionField ψ) {δ : ℕ}
  (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.toTwoChartCurve.coord k))))
  {J : Set b.support} {l : Λ →+ ℤ} (hJ : ∀ j ∈ J, l (D.P.root j) < 0)
  (hJ' : ∀ j ∉ J, l (D.P.root j) = 0) {r : ℕ} {κ : Fin r → H} {χ : Fin r → Λ}
  (hκ : ∀ a, FDComod.IsComatrix (k := k) (fun _ _ : Fin 1 ↦ κ a))
  (hκχ : ∀ a, D.torus (κ a) = AddMonoidAlgebra.single (χ a) 1)

include hψ hδ hJ hJ' hκ hκχ in
/-- **Bundles for a Levi subgroup of a deep Borel degree have a deep type**, in families. -/
theorem exists_forall_ofBorelDegree_le (hH : IsReductive k H) {P : BorelTorus k H Λ}
    (hD : D.torus = P.torus) (hb : P.positiveRoots = D.P.root '' {i | b.IsPos i})
    {P' : BorelTorus k (H ⧸ fixedIdeal (innerAction D.torus) l) Λ}
    (hP' : ∀ a, P'.torus (Ideal.Quotient.mk _ a) = P.torus a)
    (hN' : ∀ a ∈ P.radical, Ideal.Quotient.mk _ a ∈ P'.radical) {m : ℤ} (hm : 0 ≤ m) :
    ∃ N : ℚ, ∀ θ : b.support → ℤ, (∀ i, N ≤ ∑ j, weightMatrix V i j * θ j) →
      ∀ {d : Module.Dual ℤ Λ}, (∀ i ∈ b.support, -m ≤ d (D.P.root i)) →
        (∀ i, d ((V i).weight 0) ≤ θ i) → (∀ j ∈ J, d ((V j).weight 0) = θ j) →
        ofBorelDegree (X := X) P' {d} ≤ fun W ↦
          HasLeviType V J δ (genus k F) θ (restriction C W).family ∧
            D.HasDegreesLE V κ δ (genus k F) θ (fun a ↦ d (χ a)) (restriction C
              ((inducedFunctor X (leviInclusion (innerAction D.torus) l)).obj W)).family := by
  obtain ⟨N, hN⟩ := exists_forall_hasLeviType_of_degreePart hJ hJ' V hκ hκχ hψ hδ hm (C := C)
  refine ⟨N, fun θ hθ d hd₁ hd₂ hd₃ W hW ↦ ?_⟩
  obtain ⟨_, _, _, _, R, -, -, -, _, -⟩ := P.exists_cellDatum hH
  have hM : IsReductive k (H ⧸ fixedIdeal (innerAction D.torus) l) := hD ▸ isReductive_fixed R l
  have h (E : BunPoint X (leviGroup (innerAction D.torus) l))
      (hE : Function.Bijective (algebraMap k E.algebra)) (e) (he : e ∈ ({d} : Set _))
      (h : HasBorelDegree P' E (LinearMap.toAddMonoidHom e)) :=
    hN θ hθ hE (degreePart_of_hasBorelDegree hψ hH hD hb hM (φ := Bialgebra.Quotient.mkBialgHom
      (R := k) (fixedIdeal (innerAction D.torus) l)) hP' hN' hE (he ▸ h)) hd₁ hd₂ hd₃
  let I := bunStackMap X (leviInclusion (innerAction D.torus) l)
  obtain ⟨α⟩ := nonempty_bunStackMap_comp_iso X
    (leviToParabolic_parabolicInclusion (innerAction D.torus) l)
  have hT := isOpenPart_hasDegreesLE (δ := δ) (C := C) V hκ (genus k F) θ fun a ↦ d (χ a)
  exact ⟨ofBorelDegree_le_of_forall_point hM
      (isOpenPart_hasLeviType (δ := δ) (g := genus k F) (θ := θ) V hJ hJ' C)
      (fun E hE e he h' ↦ (h E hE e he h').1) W hW,
    ofBorelDegree_le_of_forall_point hM (hT.inverseImage I) (fun E hE e he h' ↦
      hT.of_hom (α.hom.toNatTrans.app E) (h E hE e he h').2) W hW⟩

include hψ hδ hJ hJ' hκ hκχ in
/-- **Bundles whose Borel degrees stay near a line** have the deep types of a sequence that grows
from this line. -/
theorem eventually_ofBorelDegree_le (hH : IsReductive k H) {P : BorelTorus k H Λ}
    (hD : D.torus = P.torus) (hb : P.positiveRoots = D.P.root '' {i | b.IsPos i})
    {P' : BorelTorus k (H ⧸ fixedIdeal (innerAction D.torus) l) Λ}
    (hP' : ∀ a, P'.torus (Ideal.Quotient.mk _ a) = P.torus a)
    (hN' : ∀ a ∈ P.radical, Ideal.Quotient.mk _ a ∈ P'.radical) {d : Module.Dual ℤ Λ}
    {g : ℕ → b.support → ℤ} (hg : ∀ N, ∀ j ∈ J, g N j = 0)
    (hg' : ∀ B : ℤ, ∀ᶠ N in atTop, ∀ i ∉ J, B ≤ g N i)
    (hθ : ∀ B : ℚ, ∀ᶠ N : ℕ in atTop, ∀ i, B ≤ ∑ j, weightMatrix V i j *
      (d ((V j).weight 0) - N * l ((V j).weight 0) + g N j : ℤ))
    -- the degrees of a word
    {c : Λ → ℤ} {w p : ℤ} (hp : p ≠ 0)
    (hc : ∀ j ∈ J, c (p • (V j).weight 0) = w * (p * l ((V j).weight 0)))
    (hc' : ∀ j ∈ J, c (-(p • (V j).weight 0)) = -(w * (p * l ((V j).weight 0))))
    (hcχ : ∀ a, c (p • χ a) = w * (p * l (χ a)))
    (hcχ' : ∀ a, c (-(p • χ a)) = -(w * (p * l (χ a)))) :
    ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, w + m = N →
      ofBorelDegree (X := X) P' {d' | ∀ x, d x ≤ d' x + (c x + m * l x)} ≤ fun W ↦
        HasLeviType V J δ (genus k F) (fun i ↦ d ((V i).weight 0) - N * l ((V i).weight 0) + g N i)
          (restriction C W).family ∧
        D.HasDegreesLE V κ δ (genus k F)
          (fun i ↦ d ((V i).weight 0) - N * l ((V i).weight 0) + g N i)
          (fun a ↦ d (χ a) - N * l (χ a)) (restriction C
            ((inducedFunctor X (leviInclusion (innerAction D.torus) l)).obj W)).family := by
  obtain ⟨m₀, hm₀⟩ := (Set.finite_range fun i : b.support ↦
    |d (D.P.root i) - c (D.P.root i)|).bddAbove
  obtain ⟨B, hB⟩ := (Set.finite_range fun i : b.support ↦
    c (-(V i).weight 0) + w * l ((V i).weight 0)).bddAbove
  obtain ⟨N₀, hN₀⟩ := exists_forall_ofBorelDegree_le V hψ hδ hJ hJ' hκ hκχ hH hD hb hP' hN'
    (le_max_right m₀ 0) (X := X) (C := C)
  refine ((hθ N₀).and (hg' B)).mono fun N ⟨h₁, h₂⟩ m hm W ⟨E₀, d', hd', h⟩ ↦ ?_
  have hd'' (x) : d' x ≤ d x + c (-x) - m * l x := by
    have := hd' (-x)
    rw [map_neg, map_neg, map_neg] at this
    linarith
  have key {x : Λ} (h₁ : c (p • x) = w * (p * l x)) (h₂ : c (-(p • x)) = -(w * (p * l x))) :
      d' x = d x - N * l x := by
    have h₃ := hd' (p • x)
    have h₄ := hd'' (p • x)
    rw [h₁, map_zsmul, map_zsmul, map_zsmul] at h₃
    rw [h₂, map_zsmul, map_zsmul, map_zsmul] at h₄
    simp only [smul_eq_mul] at h₃ h₄
    refine mul_left_cancel₀ hp ?_
    rw [← hm]
    linarith
  rw [← funext fun a ↦ key (hcχ a) (hcχ' a)]
  refine hN₀ _ h₁ (fun i hi ↦ ?_) (fun i ↦ ?_) (fun j hj ↦ ?_) W ⟨E₀, d', rfl, h⟩
  · have h₃ := hd' (D.P.root i)
    have h₄ : l (D.P.root i) ≤ 0 := by
      by_cases h : (⟨i, hi⟩ : b.support) ∈ J
      · exact (hJ _ h).le
      · exact (hJ' _ h).le
    have h₅ := hm₀ ⟨⟨i, hi⟩, rfl⟩
    have h₆ := neg_abs_le (d (D.P.root i) - c (D.P.root i))
    have h₇ := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg m) h₄
    have h₈ := le_max_left m₀ 0
    dsimp only at h₅
    linarith
  · by_cases hi : i ∈ J
    · rw [key (hc i hi) (hc' i hi), hg _ i hi, add_zero]
    · have h₃ := hd'' ((V i).weight 0)
      have h₄ := hB ⟨i, rfl⟩
      have h₅ := h₂ i hi
      rw [← hm]
      dsimp only at h₄
      linarith
  · rw [key (hc j hj) (hc' j hj), hg _ j hj, add_zero]

end HopfAlgebra.CellDatum
