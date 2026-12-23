import Canon.Lemmas.MainEquivalence.DeepBundles.HighestLines
import Canon.Lemmas.MainEquivalence.DeepBundles.RadicalPoints
import Canon.Lemmas.MainEquivalence.Slice.LeviFamilies
import Canon.Lemmas.MainEquivalence.Transversality.CharacterOrders
import Canon.Lemmas.MainEquivalence.Transversality.RationalPoints

/-!
# Isomorphisms keep the positive reductions

Two bundles under a Levi subgroup that have the same deep type induce bundles under the group and
under the parabolic subgroup of positive roots. Each isomorphism of the bundles under the group
keeps the bundles under the parabolic subgroup.

## Main results

* `HopfAlgebra.CellDatum.HasLeviType.pointHom_eq_zero`: isomorphisms over the function field.
* `HopfAlgebra.CellDatum.HasLeviType.apply_eq_zero`: isomorphisms on the curve.
-/

noncomputable section

universe u

open AlgebraicSet CurveField HopfAlgebra LanglandsSpectral PositiveGradedBialgebra TensorProduct
open SatakeTheory.Parabolic MainEquivalence
open ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor
open ClassicalLanglands.Picard (TwoChartCurve)
open scoped Matrix

/-- Two names of a point of a closed subgroup as a point of the group. -/
theorem SatakeTheory.Parabolic.comap_mkBialgHom {k H R : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] [CommRing R] [Algebra k R] {I : Ideal H} [I.IsHopfIdeal k]
    (g : Points k (H ⧸ I) R) :
    Points.comap (Bialgebra.Quotient.mkBialgHom (R := k) I) g = subgroupPoints I g :=
  rfl

namespace HopfAlgebra.CellDatum.HasLeviType

variable {k H X Y F : Type u} {ι : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X]
  [AddCommGroup Y] [Module.Free ℤ X] [Module.Finite ℤ X] [Finite ι]
  [Field F] [Algebra k F] [IsCurveField k F] {D : CellDatum k H ι X Y} [D.P.IsReduced]
  (R : RootDecomposition D.torus D.P) {b : D.P.Base} {n : b.support → ℕ}
  (V : ∀ i : b.support, D.FundamentalRep b i (n i)) {J : Set b.support}
  {l : X →+ ℤ} (hJ : ∀ j ∈ J, l (D.P.root j) < 0) (hJ' : ∀ j ∉ J, l (D.P.root j) = 0)
  {C : TwoChartCurve k} {ψ : k ⊗[k] C.A →ₐ[k] F} (hψ : TwoChartCurve.IsFunctionField ψ)
  {δ : ℕ} (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.coord k))))

include R hJ hJ' hψ hδ

/-- An isomorphism over the function field keeps the positive reductions of two Levi bundles of one
type. -/
theorem pointHom_eq_zero {θ : b.support → ℤ}
    {W W' : TwoChartTorsor (H ⧸ fixedIdeal (innerAction D.torus) l) C k}
    (hW : HasLeviType V J δ (genus k F) θ W) (hW' : HasLeviType V J δ (genus k F) θ W')
    {w : W.RationalPoint ψ} {w' : W'.RationalPoint ψ}
    {m m' : Place k F → Points k (H ⧸ fixedIdeal (innerAction D.torus) l) F}
    (hw : ∀ x, (w.act (m x)).IsRegularAt x) (hw' : ∀ x, (w'.act (m' x)).IsRegularAt x)
    {T : TwoChartTorsor H C k}
    (r : FamilyAlong (Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal _ l)) T W)
    (r' : FamilyAlong (Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal _ l)) T W')
    {h : Points k H F}
    (hh : T.P.act (w.eval.comp r.hom.toAlgHom) h = w'.eval.comp r'.hom.toAlgHom) {a : H}
    (ha : a ∈ attractorIdeal (innerAction D.torus) (-l)) : pointHom h a = 0 := by
  refine pointHom_eq_zero_of_column R V hJ hJ' (fun j hj p hp ↦ ?_) ha
  let I := fixedIdeal (innerAction D.torus) l
  let P x := subgroupPoints I (m x)
  let M x := subgroupPoints I (m' x)
  have hh' : (w.map r).act h = w'.map r' := by
    simp only [RationalPoint.act, RationalPoint.map, hh]
  have hP x : ((w.map r).act (P x)).IsRegularAt x := w.map_act r (m x) ▸ (hw x).map
  have hM x : ((w'.map r').act (M x)).IsRegularAt x := w'.map_act r' (m' x) ▸ (hw' x).map
  have hg x : (P x)⁻¹ * (h * M x) ∈ integralPoints k H x := (hP x).mem_integralPoints (by
    rw [RationalPoint.act_act, mul_inv_cancel_left, ← RationalPoint.act_act, hh']
    exact hM x)
  have h0 := (V j).mk_fixed_eq_zero (apply_root_nonpos hJ hJ') j.2 (hJ j hj)
  have hc := isComatrix_mk (V := V) hJ hJ' hj
  have hcI := isComatrix_comp (Bialgebra.Quotient.mkBialgHom (R := k) I) (V j).isComatrix
  obtain ⟨p, rfl⟩ := Fin.exists_succ_eq.2 hp
  refine congrFun (RationalPoint.eq_zero_of_cohomologyLE hw hψ hδ
    (hcI.succ_succ fun i ↦ (h0 i).1) (hW.cohomology_le j hj)
    (a := fun p ↦ pointHom h ((V j).c p.succ 0))
    (fun x ↦ left_ne_zero_of_mul_eq_one (RationalPoint.pointHom_mul_pointHom_inv hc (m' x)))
    (RationalPoint.finite_support_ord hw' hc) (finsum_ord_eq hJ hJ' hj hψ hδ hW' hw')
    fun x v hv ↦ ?_) p
  have hw (g : Points k H F) (q) : ((Fin.cons 0 v : Fin (n j + 1) → F) ᵥ* pointMatrix (V j).c g) q =
      ∑ i, v i * pointHom g ((V j).c i.succ q) :=
    (Fin.sum_univ_succ _).trans ((congrArg (· + _) (zero_mul _)).trans (zero_add _))
  have h1 := vecMul_mul_coeff_mem (V j).isComatrix (p := P x) (v := Fin.cons 0 v)
    (fun q ↦ (congrArg (pointHom (m' x)) (h0 q).2).trans (map_zero _))
    (mul_inv_cancel_left _ _) (hg x) fun q ↦ by
      rw [hw]
      refine Fin.cases ?_ (fun q ↦ hv q) q
      rw [Finset.sum_eq_zero fun i _ ↦ ?_]
      · exact zero_mem _
      · exact (congrArg (_ * ·) ((congrArg (pointHom (m x)) (h0 i).2).trans (map_zero _))).trans
          (mul_zero _)
  rwa [hw] at h1

/-- Isomorphisms of the bundles that two Levi bundles of one type induce keep the positive
reductions. -/
theorem apply_eq_zero {θ : b.support → ℤ}
    {W W' : TwoChartTorsor (H ⧸ fixedIdeal (innerAction D.torus) l) C k}
    (hW : HasLeviType V J δ (genus k F) θ W) (hW' : HasLeviType V J δ (genus k F) θ W')
    {T : TwoChartTorsor H C k}
    {E : TwoChartTorsor (H ⧸ attractorIdeal (innerAction D.torus) (-l)) C k}
    (e : FamilyAlong (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal _ (-l))) T E)
    (q : FamilyAlong (inclusionHom (k := k) (attractorIdeal_neg_le_fixedIdeal _ l)) E W)
    (r' : FamilyAlong (Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal _ l)) T W') :
    (∀ a, e.hom₀.toAlgHom a = 0 → r'.hom₀.toAlgHom a = 0) ∧
      ∀ a, e.hom₁.toAlgHom a = 0 → r'.hom₁.toAlgHom a = 0 := by
  suffices h : ∀ a, e.hom.toAlgHom a = 0 → r'.hom.toAlgHom a = 0 by
    refine ⟨fun a ha ↦ W'.ι₀.injective (C.res₀_injective k) ?_,
      fun a ha ↦ W'.ι₁.injective (C.res₁_injective k) ?_⟩
    · rw [map_zero]
      exact (DFunLike.congr_fun r'.comm₀ a).symm.trans (h _ ((DFunLike.congr_fun e.comm₀ a).trans
        ((congrArg E.ι₀.toAlgHom ha).trans (map_zero _))))
    · rw [map_zero]
      exact (DFunLike.congr_fun r'.comm₁ a).symm.trans (h _ ((DFunLike.congr_fun e.comm₁ a).trans
        ((congrArg E.ι₁.toAlgHom ha).trans (map_zero _))))
  intro a ha
  obtain ⟨w, m, hm⟩ := exists_rationalPoint_forall_isRegularAt hψ (isReductive_fixed R l) W
  obtain ⟨w', m', hm'⟩ := exists_rationalPoint_forall_isRegularAt hψ (isReductive_fixed R l) W'
  let r : FamilyAlong (Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal _ l)) T W := e.trans q
  obtain ⟨h, hh, -⟩ := T.P.existsUnique_act_eq (w.map r).eval (w'.map r').eval fun a ↦ by
    rw [(w.map r).eval_algebraMap, (w'.map r').eval_algebraMap]
  obtain ⟨p, rfl⟩ := exists_subgroupPoints_eq _ fun a ↦
    pointHom_eq_zero R V hJ hJ' hψ hδ hW hW' hm hm' r r' hh (a := a)
  let c := W'.P.baseChangeHom ψ
  let j := (W'.P.baseChange ψ).baseMap
  obtain ⟨μ, hμ, -⟩ := W'.P.existsUnique_act_eq (j.comp w'.eval) c.toAlgHom fun a ↦
    (congrArg j (w'.eval_algebraMap a)).trans (c.map_algebraMap a).symm
  refine c.injective hψ.injective ?_
  let y := E.P.act (E.P.act (j.comp (w.eval.comp q.hom.toAlgHom)) (pointsMap k _ j p))
    (Points.comap (inclusionHom (k := k) (attractorIdeal_neg_le_fixedIdeal _ l)) μ)
  have h1 : c.toAlgHom.comp r'.hom.toAlgHom = y.comp e.hom.toAlgHom := by
    rw [← hμ, r'.hom.act_comp, e.hom.act_comp, e.hom.act_comp, comap_mkBialgHom, comap_mkBialgHom,
      comap_mkBialgHom, subgroupPoints_comap_inclusionHom, ← pointsMap_subgroupPoints]
    refine congrArg (T.P.act · _) ?_
    rw [AlgHom.comp_assoc, AlgHom.comp_assoc, ← T.P.comp_act j]
    exact congrArg j.comp hh.symm
  exact (DFunLike.congr_fun h1 a).trans ((congrArg y ha).trans ((map_zero y).trans
    (map_zero _).symm))

end HopfAlgebra.CellDatum.HasLeviType
