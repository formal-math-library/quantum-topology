import Canon.Lemmas.SatakeTheory.VacuumChart.NegativeSections
import Canon.Lemmas.SatakeTheory.VacuumChart.TriangularWord
import Canon.Lemmas.SatakeTheory.VacuumChart.WeightBasis

/-!
# The number of sections of the adjoint bundle in negative weights

Let a bundle on a curve with two charts be induced from a torus bundle. The sections of its adjoint
bundle in the weight of a root are those of the line bundle of the root, so the dimension of the
space of sections in negative weights is a sum over the positive roots.

## Main definitions

* `SatakeTheory.CoarseFunctor.IsWeightLine.sectionsEquiv`: the sections of the weight of a root and
  those of its line bundle.

## Main results

* `SatakeTheory.CoarseFunctor.finrank_negativeSections`
* `SatakeTheory.CoarseFunctor.eq_finrank_negativeSections`: the dimension of the fibres of the atlas
  of the bundles with fixed torus bundle.
-/

noncomputable section

open TensorProduct CategoryTheory RightComodule RightComodule.IsAlgebraCoaction BunUnipotent
open PositiveGradedBialgebra HopfAlgebra HopfAlgebra.BorelTorus
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsSpectral (FamilyAlong)

universe u

namespace SatakeTheory.CoarseFunctor

section Line

variable {k H Λ : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  {C : TwoChartCurve k} {π : H →ₐc[k] AddMonoidAlgebra k Λ} {m : ℕ} {c d : Fin m → Fin m → H}
  {α : Λ} {ε l : Fin m → k} {t : Multiplicative Λ →* C.A} {T : TwoChartTorsor H C k}
  {U : TwoChartTorsor (AddMonoidAlgebra k Λ) C k} (r : FamilyAlong π T U)
  (F : U.Frame (TwoChartTorsor.torusTransition t))

/-- The values of a linear form on a pair of rows on the charts, at the two sections. -/
def pairValue (l : Fin m → k) : T.P₀.rows c × T.P₁.rows c →ₗ[k] C.A₀ × C.A₁ :=
  ((Algebra.TensorProduct.lid k C.A₀).toLinearMap ∘ₗ
    (rowValue r.hom₀ F.sect₀ l).restrictScalars k).prodMap
      ((Algebra.TensorProduct.lid k C.A₁).toLinearMap ∘ₗ
        (rowValue r.hom₁ F.sect₁ l).restrictScalars k)

/-- A section of a weight with one line of vectors is determined by its values. -/
theorem IsWeightLine.eq_zero_of_pairValue (h : IsWeightLine π d α ε l)
    (hd : FDComod.IsComatrix (k := k) d)
    {g : (T.P₀.rows fun i j ↦ antipode k (d j i)) × T.P₁.rows fun i j ↦ antipode k (d j i)}
    (hg : g ∈ weightSections r (fun i j ↦ antipode k (d j i)) (-α))
    (h₀ : pairValue r F l g = 0) : g = 0 := by
  have he : T.ι₀.mapRows g.1 = T.ι₁.mapRows g.2 :=
    sub_eq_zero.1 ((cech_zero_apply _ _).symm.trans (LinearMap.mem_ker.1 hg.1))
  have h₁ : rowValue r.hom₀ F.sect₀ l g.1 = 0 :=
    (Algebra.TensorProduct.lid k C.A₀).injective ((congrArg Prod.fst h₀).trans (map_zero _).symm)
  have h₀ : T.ι₀.mapRows g.1 = 0 := h.eq_zero r.hom hd F.over₀ hg.2 (by
    rw [rowValue_ι₀, h₁, map_zero])
  refine Prod.ext (Subtype.ext (funext fun j ↦ T.ι₀.injective (C.res₀_injective k) ?_))
    (Subtype.ext (funext fun j ↦ T.ι₁.injective (C.res₁_injective k) ?_))
  · exact (congrFun (congrArg Subtype.val h₀) j).trans (map_zero _).symm
  · exact (congrFun (congrArg Subtype.val (he.symm.trans h₀)) j).trans (map_zero _).symm

/-- Sections of the line of a weight are values of sections of the weight. -/
theorem IsWeightLine.exists_pairValue_eq (h : IsWeightLine π d α ε l)
    (hd : FDComod.IsComatrix (k := k) d) {a : C.A₀ × C.A₁} (ha : lineDifference
      (CommAlgCat.ofHom C.i₀) (CommAlgCat.ofHom C.i₁) (t (Multiplicative.ofAdd α)) a = 0) :
    ∃ g ∈ weightSections r (fun i j ↦ antipode k (d j i)) (-α), pairValue r F l g = a := by
  obtain ⟨x, hx, hx'⟩ := h.exists_rowValue_eq r.hom₀ hd F.sect₀ ((1 : k) ⊗ₜ[k] a.1)
  obtain ⟨y, hy, hy'⟩ := h.exists_rowValue_eq r.hom₁ hd F.sect₁ ((1 : k) ⊗ₜ[k] a.2)
  have hx' := (congrArg (Algebra.TensorProduct.lid k C.A₀) hx').trans
    ((Algebra.TensorProduct.lid_tmul _ _).trans (one_smul k _))
  have hy' := (congrArg (Algebra.TensorProduct.lid k C.A₁) hy').trans
    ((Algebra.TensorProduct.lid_tmul _ _).trans (one_smul k _))
  have h₁ : T.cech _ 0 (x, y) ∈ weightRows r.hom (fun i j ↦ antipode k (d j i)) (-α) := by
    rw [cech_zero_apply]
    exact sub_mem (mapRows_ι₀_mem_weightRows r hx) (mapRows_ι₁_mem_weightRows r hy)
  have h₂ : overlapValue r F l (T.cech _ 0 (x, y)) = 0 := by
    rw [h.overlapValue_sub, hx', hy']
    exact ha
  exact ⟨(x, y), ⟨LinearMap.mem_ker.2 (h.eq_zero r.hom hd F.over₀ h₁
    ((Algebra.TensorProduct.lid k C.A).injective (h₂.trans (map_zero _).symm))),
      mapRows_ι₀_mem_weightRows r hx⟩, Prod.ext hx' hy'⟩

/-- **The sections of a weight with one line of vectors** are those of the line bundle of the
weight. -/
def IsWeightLine.sectionsEquiv (h : IsWeightLine π d α ε l) (hd : FDComod.IsComatrix (k := k) d) :
    weightSections r (fun i j ↦ antipode k (d j i)) (-α) ≃ₗ[k]
      LinearMap.ker (lineDifference (CommAlgCat.ofHom C.i₀) (CommAlgCat.ofHom C.i₁)
        (t (Multiplicative.ofAdd α))) :=
  .ofBijective ((pairValue r F l).restrict
      fun g (hg : g ∈ weightSections r (fun i j ↦ antipode k (d j i)) (-α)) ↦
        (h.overlapValue_sub r F g.1 g.2).symm.trans ((congrArg (overlapValue r F l)
          (LinearMap.mem_ker.1 hg.1)).trans (map_zero _)))
    ⟨LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun g hg ↦
      Subtype.ext (h.eq_zero_of_pairValue r F hd g.2 (congrArg Subtype.val hg))), fun a ↦ by
        obtain ⟨g, hg, ha⟩ := h.exists_pairValue_eq r F hd a.2
        exact ⟨⟨g, hg⟩, Subtype.ext ha⟩⟩

end Line

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [DecidableEq Λ] (hG : IsReductive k H)
  {P : BorelTorus k H Λ} [P.radical.IsHopfIdeal k] {deg₀ : Λ →+ ℤ} {I : Type u} [Fintype I]
  (G : Generators (k := k) (CharacterAction.conjugation P.isNormalised_radical).grading I)
  (hA : IsPositiveGrading deg₀ (CharacterAction.conjugation P.isNormalised_radical).grading)
  {C : TwoChartCurve k} {t : Multiplicative Λ →* C.A} {T₀ : TwoChartTorsor H C k}
  {U₀ : TwoChartTorsor (AddMonoidAlgebra k Λ) C k} (r₀ : FamilyAlong P.torus T₀ U₀)
  (F₀ : U₀.Frame (TwoChartTorsor.torusTransition t))
  {n : ℕ} {b : Module.Basis (Fin n) k (PointDerivation k H)} {d : Fin n → Fin n → H}
  (hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)

include hG hA F₀ hd in
/-- **Sections of the adjoint bundle in negative weights** are as many as those of the line bundles
of the positive roots. -/
theorem finrank_negativeSections {deg : Λ →+ ℤ} (hdeg : ∀ α ∈ P.positiveRoots, 0 < deg α)
    [∀ i, FiniteDimensional k (LinearMap.ker (lineDifference (CommAlgCat.ofHom C.i₀)
      (CommAlgCat.ofHom C.i₁) (t (Multiplicative.ofAdd (G.degree i)))))] :
    Module.finrank k (negativeSections r₀ (fun i j ↦ antipode k (d j i)) deg) =
      ∑ i, Module.finrank k (LinearMap.ker (lineDifference (CommAlgCat.ofHom C.i₀)
        (CommAlgCat.ofHom C.i₁) (t (Multiplicative.ofAdd (G.degree i))))) := by
  classical
  have hc : FDComod.IsComatrix (k := k) d :=
    FDComod.isComatrix_of_coact (M := adjointComodule k H) hd
  let W (i : I) := weightSections r₀ (fun i j ↦ antipode k (d j i)) (-G.degree i)
  have hind : iSupIndep W := (iSupIndep_weightSections r₀ hc.transpose_antipode).comp
    fun i j h ↦ (P.existsUnique_degree_eq hG G hA (P.degree_mem_positiveRoots hG G hA i)).unique
      rfl (neg_injective h).symm
  have hW : negativeSections r₀ (fun i j ↦ antipode k (d j i)) deg = ⨆ i, W i := by
    refine (iSup_weightSections r₀ hc.transpose_antipode _).symm.trans (le_antisymm
      (iSup₂_le fun ψ hψ ↦ ?_) (iSup_le fun i ↦ ?_))
    · by_cases hb : weightRows r₀.hom (fun i j ↦ antipode k (d j i)) ψ = ⊥
      · have h : weightSections r₀ (fun i j ↦ antipode k (d j i)) ψ ≤
            ⨆ (φ : Λ) (_ : φ ≠ ψ), weightSections r₀ (fun i j ↦ antipode k (d j i)) φ :=
          le_iSup₂_of_le 0 (fun h ↦ by simp [← h] at hψ) (inf_le_inf_left _
            (Submodule.comap_mono (hb.trans_le bot_le)))
        exact (((iSupIndep_weightSections r₀ hc.transpose_antipode ψ).eq_bot_of_le h).trans_le
          bot_le)
      rcases mem_positiveRoots_of_weightRows_ne_bot hG r₀.hom hd hb with rfl | h | h
      · simp at hψ
      · exact absurd (hdeg _ h) hψ.not_gt
      · obtain ⟨i, hi, -⟩ := P.existsUnique_degree_eq hG G hA h
        exact le_iSup_of_le i (by simp only [W, hi, neg_neg, le_refl])
    · refine le_iSup₂_of_le (-G.degree i) ?_ le_rfl
      simpa using hdeg _ (P.degree_mem_positiveRoots hG G hA i)
  choose l hl using exists_isWeightLine_dualVector hG G hA hd
  let e (i : I) := (hl i).sectionsEquiv r₀ F₀ hc
  have (i : I) : FiniteDimensional k (W i) := Module.Finite.equiv (e i).symm
  have (i : I) : Module.Free k (W i) := Module.Free.of_equiv (e i).symm
  rw [hW, Submodule.iSup_eq_range_dfinsupp_lsum, LinearMap.finrank_range_of_inj
    hind.dfinsupp_lsum_injective]
  refine (Module.finrank_directSum k fun i ↦ W i).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  exact (e i).finrank_eq

include hG hA F₀ hd in
/-- **The fibres of the atlas have as many parameters as there are sections in negative weights**,
if the coefficients `e` are bases of the first cohomology of the line bundles of the positive
roots. -/
theorem eq_finrank_negativeSections {deg : Λ →+ ℤ} (hdeg : ∀ α ∈ P.positiveRoots, 0 < deg α)
    [∀ i, FiniteDimensional k (LinearMap.ker (lineDifference (CommAlgCat.ofHom C.i₀)
      (CommAlgCat.ofHom C.i₁) (t (Multiplicative.ofAdd (G.degree i)))))]
    {r N : ℕ} {g : Fin r → I} {e : Fin r → C.A}
    (hind : ∀ i, LinearIndependent k fun j : {j // g j = i} ↦ (LinearMap.range (lineDifference
      (CommAlgCat.ofHom C.i₀) (CommAlgCat.ofHom C.i₁)
        (t (Multiplicative.ofAdd (G.degree i))))).mkQ (e j))
    (hspan : ∀ i, Submodule.span k (Set.range fun j : {j // g j = i} ↦ (LinearMap.range
      (lineDifference (CommAlgCat.ofHom C.i₀) (CommAlgCat.ofHom C.i₁)
        (t (Multiplicative.ofAdd (G.degree i))))).mkQ (e j)) = ⊤)
    (hN : N + ∑ i, Module.finrank k (C.A ⧸ LinearMap.range (lineDifference (CommAlgCat.ofHom C.i₀)
      (CommAlgCat.ofHom C.i₁) (t (Multiplicative.ofAdd (G.degree i))))) =
        r + ∑ i, Module.finrank k (LinearMap.ker (lineDifference (CommAlgCat.ofHom C.i₀)
          (CommAlgCat.ofHom C.i₁) (t (Multiplicative.ofAdd (G.degree i)))))) :
    N = Module.finrank k (negativeSections r₀ (fun i j ↦ antipode k (d j i)) deg) := by
  classical
  have h : ∑ i, Module.finrank k (C.A ⧸ LinearMap.range (lineDifference (CommAlgCat.ofHom C.i₀)
      (CommAlgCat.ofHom C.i₁) (t (Multiplicative.ofAdd (G.degree i))))) = r := by
    refine (Finset.sum_congr rfl fun i _ ↦ Module.finrank_eq_card_basis
      (.mk (hind i) (hspan i).ge)).trans ?_
    rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv g), Fintype.card_fin]
  rw [finrank_negativeSections hG G hA r₀ F₀ hd hdeg]
  omega

end SatakeTheory.CoarseFunctor

end
