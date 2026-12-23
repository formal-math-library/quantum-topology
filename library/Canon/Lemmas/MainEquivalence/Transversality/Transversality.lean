import Canon.Lemmas.MainEquivalence.CurveBundle.BoundedCohomology
import Canon.Lemmas.MainEquivalence.DeepBundles.RadicalPoints
import Canon.Lemmas.MainEquivalence.Parabolic.AttractorCohomology
import Canon.Lemmas.MainEquivalence.Reduced.LeviReduction
import Canon.Lemmas.MainEquivalence.Transversality.LeviDegrees
import Canon.Lemmas.MainEquivalence.Transversality.OpenCell

/-!
# Transversality

Let `P` be the parabolic subgroup that contains the negative roots and `M` its Levi subgroup. A
bundle under `P` whose bundle under `M` has a deep type comes from a bundle under `M` as soon as the
bundle that it induces has the degrees of this type: its reduction to the opposite parabolic
subgroup is transversal to `P` at each point of the curve.

## Main results

* `HopfAlgebra.CellDatum.coeff_ne_zero`: transversality at the generic point.
* `HopfAlgebra.CellDatum.exists_familyAlong_levi`: transversality.
-/

noncomputable section

universe u

open AlgebraicSet CurveField HopfAlgebra LanglandsSpectral PositiveGradedBialgebra TensorProduct
open SatakeTheory.Parabolic MainEquivalence
open ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor
open ClassicalLanglands.Picard (TwoChartCurve)
open scoped Matrix

namespace SatakeTheory.Parabolic

variable {k H X R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X] [CommRing R]
  [Algebra k R] {T : CharacterAction k H X} {l : X →+ ℤ}

/-- The factor in the attractor of a product with a point of the opposite unipotent subgroup is
compatible with translations by the attractor on the left and by fixed points on the right. -/
theorem mul_eq_mul_of_unipotent {p p₀ p' m u u' : Points k H R}
    (hp : ∀ a ∈ attractorIdeal T l, pointHom p a = 0)
    (hp₀ : ∀ a ∈ attractorIdeal T l, pointHom p₀ a = 0)
    (hp' : ∀ a ∈ attractorIdeal T l, pointHom p' a = 0)
    (hm : ∀ a ∈ fixedIdeal T l, pointHom m a = 0)
    (hu : ∀ a ∈ unipotentIdeal T (-l), pointHom u a = 0)
    (hu' : ∀ a ∈ unipotentIdeal T (-l), pointHom u' a = 0)
    (h : p * (p' * u') = p₀ * u * m) : p * p' = p₀ * m := by
  have hmem {I : Ideal H} [I.IsHopfIdeal k] {g : Points k H R} :
      g ∈ (subgroupPoints (R := R) I).range ↔ ∀ a ∈ I, pointHom g a = 0 :=
    ⟨by rintro ⟨g, rfl⟩ a ha; exact subgroupPoints_vanish I g ha, exists_subgroupPoints_eq I⟩
  have hm₁ : m ∈ (subgroupPoints (R := R) (attractorIdeal T l)).range :=
    hmem.2 fun a ha ↦ hm a (attractorIdeal_le_fixedIdeal T l ha)
  have hm₂ : m ∈ (subgroupPoints (R := R) (attractorIdeal T (-l))).range :=
    hmem.2 fun a ha ↦ hm a (by
      have h := attractorIdeal_le_fixedIdeal T (-l) ha
      rwa [show fixedIdeal T (-l) = fixedIdeal T l by simp [fixedIdeal]] at h)
  have h1 := conj_unipotentIdeal T (-l) (hmem.1 (inv_mem hm₂)) hu
  have h2 : (p₀ * m)⁻¹ * (p * p') = m⁻¹ * u * m⁻¹⁻¹ * u'⁻¹ := by
    rw [inv_inv, eq_mul_inv_iff_mul_eq, mul_assoc, mul_assoc, h]
    group
  refine (inv_mul_eq_one.1 (eq_one_of_attractor_of_unipotent T l (hmem.1 ?_) (hmem.1 ?_))).symm
  · exact mul_mem (inv_mem (mul_mem (hmem.2 hp₀) hm₁)) (mul_mem (hmem.2 hp) (hmem.2 hp'))
  · exact h2 ▸ mul_mem (hmem.2 h1) (inv_mem (hmem.2 hu'))

end SatakeTheory.Parabolic

/-- Two divisors of the same degree are equal if one of them is at least the other up to a rational
function. -/
theorem CurveField.ord_eq_zero_of_finsum_eq {k F : Type*} [Field k] [IsAlgClosed k] [Field F]
    [Algebra k F] [IsCurveField k F] {f : F} (hf : f ≠ 0) {a b g : Place k F → F}
    (h : ∀ x, a x * g x = f * b x) (ha : ∀ x, a x ≠ 0) (hb : ∀ x, b x ≠ 0)
    (ha' : (Function.support fun x ↦ ord x (a x)).Finite)
    (hb' : (Function.support fun x ↦ ord x (b x)).Finite)
    (hab : ∑ᶠ x, ord x (a x) = ∑ᶠ x, ord x (b x)) (hg : ∀ x, g x ∈ x.ring) (x : Place k F) :
    ord x (g x) = 0 := by
  have hg0 (x) : g x ≠ 0 := right_ne_zero_of_mul (h x ▸ mul_ne_zero hf (hb x))
  have h1 (x) : ord x (g x) = ord x f + ord x (b x) - ord x (a x) := by
    have h := congrArg (ord x) (h x)
    rw [ord_mul x (ha x) (hg0 x), ord_mul x hf (hb x)] at h
    omega
  have hf' : (fun x : Place k F ↦ ord x f).HasFiniteSupport := finite_setOf_ord_ne_zero f
  have hfb : (fun x : Place k F ↦ ord x f + ord x (b x)).HasFiniteSupport := hf'.fun_add hb'
  have h2 : ∑ᶠ x, ord x (g x) = 0 := by
    simp only [h1]
    rw [finsum_sub_distrib hfb ha', finsum_add_distrib hf' hb', finsum_ord_eq_zero, hab]
    simp
  refine le_antisymm (h2 ▸ single_le_finsum x ?_ fun x ↦ (mem_ring_iff x (hg0 x)).1 (hg x))
    ((mem_ring_iff x (hg0 x)).1 (hg x))
  simp only [h1]
  exact hfb.fun_sub ha'

namespace HopfAlgebra.CellDatum

section Place

variable {k H F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Field F] [Algebra k F] {n : ℕ}
  {c : Fin (n + 1) → Fin (n + 1) → H} (hc : FDComod.IsComatrix (k := k) c) {p h m g : Points k H F}
  (hp : ∀ q : Fin n, pointHom p (c 0 q.succ) = 0) (hm : ∀ q : Fin n, pointHom m (c q.succ 0) = 0)
  (hg : p * g = h * m)

include hc hp hm hg

/-- The first coefficient of a product of points of opposite block form. -/
theorem coeff_zero_mul_coeff_zero : pointHom p (c 0 0) * pointHom g (c 0 0) =
    pointHom h (c 0 0) * pointHom m (c 0 0) := by
  have h1 := congrFun₂ (congrArg (pointMatrix c) hg) 0 0
  rw [pointMatrix_mul hc, pointMatrix_mul hc, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_succ, Fin.sum_univ_succ] at h1
  rw [Finset.sum_eq_zero fun q _ ↦ ?_, Finset.sum_eq_zero fun q _ ↦ ?_, add_zero, add_zero] at h1
  · exact h1
  · exact (congrArg (_ * ·) (hm q)).trans (mul_zero _)
  · exact (congrArg (· * _) (hp q)).trans (zero_mul _)

end Place

section Functional

variable {k H F : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Field F] [Algebra k F] [IsCurveField k F] {I : Ideal H} [I.IsHopfIdeal k] {C : TwoChartCurve k}
  {ψ : k ⊗[k] C.A →ₐ[k] F} (hψ : TwoChartCurve.IsFunctionField ψ) {δ : ℕ}
  (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.coord k)))) {n : ℕ}
  {c : Fin (n + 1) → Fin (n + 1) → H} (hc : FDComod.IsComatrix (k := k) c)

include hψ hδ hc

/-- If the rows of a bundle of block form have no first cohomology, then the first coefficient of a
rational change to the opposite block form is not zero. -/
theorem coeff_ne_zero (hI : ∀ q : Fin n, Ideal.Quotient.mk I (c 0 q.succ) = 0)
    {E : TwoChartTorsor (H ⧸ I) C k} {θ : ℤ}
    (hE : E.CohomologyLE (fun i j : Fin n ↦ Ideal.Quotient.mk I (c i.succ j.succ)) ((θ - 2) / δ) 0)
    {q : E.RationalPoint ψ} {p : Place k F → Points k (H ⧸ I) F}
    (hp : ∀ x, (q.act (p x)).IsRegularAt x) {m : Place k F → Points k H F}
    (hm : ∀ x (q : Fin n), pointHom (m x) (c q.succ 0) = 0)
    (hm₀ : (Function.support fun x ↦ ord x (pointHom (m x) (c 0 0))).Finite)
    (hmθ : ∑ᶠ x, ord x (pointHom (m x) (c 0 0)) = -θ) {h : Points k H F}
    (hh : ∀ x, (subgroupPoints I (p x))⁻¹ * (h * m x) ∈ integralPoints k H x) :
    pointHom h (c 0 0) ≠ 0 := by
  intro h0
  have hcI := isComatrix_comp (Bialgebra.Quotient.mkBialgHom (R := k) I) hc
  -- the first column of a matrix is not zero
  have hcol (g : Points k H F) (h0 : pointHom g (c 0 0) = 0)
      (h1 : ∀ i : Fin n, pointHom g (c i.succ 0) = 0) : False := by
    have h := congrFun₂ (pointMatrix_mul hc g⁻¹ g) 0 0
    rw [inv_mul_cancel, pointMatrix_one hc, Matrix.one_apply_eq, Matrix.mul_apply,
      Finset.sum_eq_zero fun r _ ↦ ?_] at h
    · exact one_ne_zero h
    · refine Fin.cases ?_ (fun r ↦ ?_) r
      · exact (congrArg (_ * ·) h0).trans (mul_zero _)
      · exact (congrArg (_ * ·) (h1 r)).trans (mul_zero _)
  refine hcol h h0 (congrFun (RationalPoint.eq_zero_of_cohomologyLE hp hψ hδ (hcI.succ_succ hI) hE
    (fun x hx ↦ hcol (m x) hx (hm x)) hm₀ hmθ fun x v hv ↦ ?_))
  let p' := subgroupPoints I (p x)
  have hp0 : pointHom p' (c 0 0) ≠ 0 :=
    left_ne_zero_of_mul_eq_one (RationalPoint.pointHom_mul_pointHom_inv (hcI.zero_zero hI) (p x))
  let w : Fin (n + 1) → F :=
    Fin.cons (-(∑ i, v i * pointHom p' (c i.succ 0)) / pointHom p' (c 0 0)) v
  have hw (g : Points k H F) (q) : (w ᵥ* pointMatrix c g) q =
      w 0 * pointHom g (c 0 q) + ∑ i, v i * pointHom g (c i.succ q) :=
    Fin.sum_univ_succ _
  have h1 := vecMul_mul_coeff_mem hc (p := p') (hm x) (mul_inv_cancel_left _ _) (hh x) (v := w)
    fun q ↦ by
      rw [hw]
      refine Fin.cases ?_ (fun q ↦ ?_) q
      · rw [show w 0 = _ from Fin.cons_zero .., div_mul_cancel₀ _ hp0, neg_add_cancel]
        exact zero_mem _
      · rw [show pointHom p' (c 0 q.succ) = 0 from (congrArg (pointHom (p x)) (hI q)).trans
          (map_zero _), mul_zero, zero_add]
        exact hv q
  rwa [hw, h0, mul_zero, zero_add] at h1

end Functional

variable {k H F ι X Y : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X]
  [AddCommGroup Y] [Finite ι] [Module.Finite ℤ X] [Module.Free ℤ X] {D : CellDatum k H ι X Y}
  [D.P.IsReduced] (R : RootDecomposition D.torus D.P) {b : D.P.Base} {n : b.support → ℕ}
  {V : ∀ i : b.support, D.FundamentalRep b i (n i)} {J : Set b.support} {l : X →+ ℤ}
  (hJ : ∀ j ∈ J, l (D.P.root j) < 0) (hJ' : ∀ j ∉ J, l (D.P.root j) = 0)
  [Field F] [Algebra k F] [IsCurveField k F] {C : TwoChartCurve k}
  {ψ : k ⊗[k] C.A →ₐ[k] F} (hψ : TwoChartCurve.IsFunctionField ψ)
  {δ : ℕ} (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.coord k))))

include R hJ hJ' hψ hδ

/-- A bundle of the opposite parabolic subgroup comes from the Levi subgroup if its Levi bundle and
a Levi reduction of the induced bundle have the same type. -/
theorem exists_familyAlong_of_hasLeviType {θ : b.support → ℤ}
    {W W' : TwoChartTorsor (H ⧸ fixedIdeal (innerAction D.torus) l) C k}
    {E : TwoChartTorsor (H ⧸ attractorIdeal (innerAction D.torus) l) C k}
    {T : TwoChartTorsor H C k} (hW : HasLeviType V J δ (genus k F) θ W)
    (hW' : HasLeviType V J δ (genus k F) θ W')
    (v : FamilyAlong (leviHom (innerAction D.torus) l) W E)
    (e : FamilyAlong (Bialgebra.Quotient.mkBialgHom (R := k)
      (attractorIdeal (innerAction D.torus) l)) T E)
    (r : FamilyAlong (Bialgebra.Quotient.mkBialgHom (R := k)
      (fixedIdeal (innerAction D.torus) l)) T W') :
    ∃ W₀ : TwoChartTorsor (H ⧸ fixedIdeal (innerAction D.torus) l) C k, Nonempty
      (FamilyAlong (inclusionHom (k := k) (attractorIdeal_le_fixedIdeal _ l)) E W₀) := by
  obtain ⟨w', m, hm⟩ := exists_rationalPoint_forall_isRegularAt hψ (isReductive_fixed R l) W'
  obtain ⟨w, m', hm'⟩ := exists_rationalPoint_forall_isRegularAt hψ (isReductive_fixed R l) W
  obtain ⟨q, p, hp⟩ := exists_rationalPoint_of_levi v w hm'
  let P x := subgroupPoints (attractorIdeal (innerAction D.torus) l) (p x)
  let M x := subgroupPoints (fixedIdeal (innerAction D.torus) l) (m x)
  obtain ⟨h, hh, -⟩ := T.P.existsUnique_act_eq (q.map e).eval (w'.map r).eval fun a ↦ by
    rw [(q.map e).eval_algebraMap, (w'.map r).eval_algebraMap]
  have hh' : (q.map e).act h = w'.map r := by
    simp only [RationalPoint.act, hh]
  have hP x : ((q.map e).act (P x)).IsRegularAt x := q.map_act e (p x) ▸ (hp x).1.map
  have hM x : ((w'.map r).act (M x)).IsRegularAt x := w'.map_act r (m x) ▸ (hm x).map
  have hg x : (P x)⁻¹ * (h * M x) ∈ integralPoints k H x := (hP x).mem_integralPoints (by
    rw [RationalPoint.act_act, mul_inv_cancel_left,
      ← RationalPoint.act_act, hh']
    exact hM x)
  have hl := HasLeviType.apply_root_nonpos hJ hJ'
  have hM0 (j) (hj : j ∈ J) (x) (i : Fin (n j)) : pointHom (M x) ((V j).c i.succ 0) = 0 :=
    (congrArg (pointHom (m x)) ((V j).mk_fixed_eq_zero hl j.2 (hJ j hj) i).2).trans (map_zero _)
  have hI (j) (hj : j ∈ J) := (V j).mk_attractor_eq_zero hl j.2 (hJ j hj)
  have hcI (j) := isComatrix_comp (Bialgebra.Quotient.mkBialgHom (R := k)
    (attractorIdeal (innerAction D.torus) l)) (V j).isComatrix
  have hM₀ (j) (hj : j ∈ J) := RationalPoint.finite_support_ord hm
    (HasLeviType.isComatrix_mk (V := V) hJ hJ' hj)
  have hMθ (j) (hj : j ∈ J) := HasLeviType.finsum_ord_eq hJ hJ' hj hψ hδ hW' hm
  have hne (j) (hj : j ∈ J) : pointHom h ((V j).c 0 0) ≠ 0 := by
    refine coeff_ne_zero hψ hδ (V j).isComatrix (hI j hj) (E := E) (θ := θ j) ?_ (fun x ↦ (hp x).1)
      (hM0 j hj) (hM₀ j hj) (hMθ j hj) hg
    refine (cohomologyLE_zero_iff ((hcI j).succ_succ (hI j hj)) _ E).2 (surjective_cech_of_levi
      (fun i i' ↦ (V j).mem_grading i.succ i'.succ) ((hcI j).succ_succ (hI j hj)) v _
      ((cohomologyLE_zero_iff ?_ _ W).1 (hW.cohomology_le j hj)))
    exact (isComatrix_comp (Bialgebra.Quotient.mkBialgHom (R := k)
      (fixedIdeal (innerAction D.torus) l)) (V j).isComatrix).succ_succ fun i ↦
        ((V j).mk_fixed_eq_zero hl j.2 (hJ j hj) i).1
  have hP1 (j) (x) : pointHom (P x) ((V j).c 0 0) =
      pointHom (m' x) (Ideal.Quotient.mk _ ((V j).c 0 0)) :=
    (congrArg (pointHom (p x)) (leviHom_of_mem _ l ((V j).mem_grading 0 0) (by simp))).symm.trans
      (congrArg (pointHom · (Ideal.Quotient.mk _ ((V j).c 0 0))) (hp x).2)
  have hunit (j) (hj : j ∈ J) (g : Points k (H ⧸ fixedIdeal (innerAction D.torus) l) F) :
      pointHom g (Ideal.Quotient.mk _ ((V j).c 0 0)) ≠ 0 :=
    left_ne_zero_of_mul_eq_one (RationalPoint.pointHom_mul_pointHom_inv
      (HasLeviType.isComatrix_mk (V := V) hJ hJ' hj) g)
  have hmul (j) (hj : j ∈ J) (x) := coeff_zero_mul_coeff_zero (p := P x) (V j).isComatrix
    (fun i ↦ (congrArg (pointHom (p x)) (hI j hj i)).trans (map_zero _)) (hM0 j hj x)
    (mul_inv_cancel_left _ (h * M x))
  have hord (j) (hj : j ∈ J) (x) :
      ord x (pointHom ((P x)⁻¹ * (h * M x)) ((V j).c 0 0)) = 0 := by
    refine ord_eq_zero_of_finsum_eq (hne j hj) (hmul j hj) (fun x ↦ hP1 j x ▸ hunit j hj (m' x))
      (fun x ↦ hunit j hj (m x)) ?_ (hM₀ j hj) ?_ (fun x ↦ ?_) x
    · simp only [hP1]
      exact RationalPoint.finite_support_ord hm'
        (HasLeviType.isComatrix_mk (V := V) hJ hJ' hj)
    · simp only [hP1]
      exact (HasLeviType.finsum_ord_eq hJ hJ' hj hψ hδ hW hm').trans (hMθ j hj).symm
    · obtain ⟨g, hg⟩ := hg x
      exact hg ▸ (pointHom g ((V j).c 0 0)).2
  -- the factor of `h` in the parabolic subgroup
  obtain ⟨p₀, u, hp₀, hu, hpu⟩ := exists_attractor_mul_unipotent R V hJ hJ' (g := h) fun j hj ↦
    (hne j hj).isUnit
  obtain ⟨p₀, rfl⟩ := exists_subgroupPoints_eq _ hp₀
  suffices hs : ∀ x, ((q.act p₀).act (Points.comap (inclusionHom (k := k)
      (attractorIdeal_le_fixedIdeal (innerAction D.torus) l)) (m x))).IsRegularAt x by
    obtain ⟨W₀, s, -⟩ := RationalPoint.exists_familyAlong hψ (fun a ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact ⟨Ideal.Quotient.mk _ a, rfl⟩) (q.act p₀) m hs
    exact ⟨W₀, ⟨s⟩⟩
  intro x
  obtain ⟨g, hg'⟩ := hg x
  have hgu (j) (hj : j ∈ J) : IsUnit (pointHom g ((V j).c 0 0)) := by
    have h0 := right_ne_zero_of_mul (hmul j hj x ▸ mul_ne_zero (hne j hj) (hunit j hj (m x)))
    have h1 := hord j hj x
    rw [← hg'] at h0 h1
    exact isUnit_iff_exists_inv.2 ⟨⟨_, (mem_ring_iff x (inv_ne_zero h0)).2 (by
      rw [ord_inv, h1, neg_zero])⟩, Subtype.ext (mul_inv_cancel₀ h0)⟩
  obtain ⟨p', u', hp', hu', rfl⟩ := exists_attractor_mul_unipotent R V hJ hJ' hgu
  obtain ⟨p', rfl⟩ := exists_subgroupPoints_eq _ hp'
  let i : x.ring →ₐ[k] F := IsScalarTower.toAlgHom k x.ring F
  have key : p x * pointsMap k _ i p' = p₀ * Points.comap (inclusionHom (k := k)
      (attractorIdeal_le_fixedIdeal (innerAction D.torus) l)) (m x) := by
    refine subgroupPoints_injective (attractorIdeal (innerAction D.torus) l) ?_
    rw [map_mul, map_mul, ← pointsMap_subgroupPoints, subgroupPoints_comap_inclusionHom]
    refine mul_eq_mul_of_unipotent (u := u) (u' := pointsMap k H i u')
      (fun _ ↦ subgroupPoints_vanish _ _) (fun _ ↦ subgroupPoints_vanish _ _) (fun a ha ↦ ?_)
      (fun _ ↦ subgroupPoints_vanish _ _) hu (fun a ha ↦ ?_) ?_
    · exact (congrArg i (hp' a ha)).trans (map_zero i)
    · exact (congrArg i (hu' a ha)).trans (map_zero i)
    · rw [← map_mul, hpu]
      exact (congrArg (P x * ·) hg').trans (mul_inv_cancel_left _ _)
  rw [RationalPoint.act_act, ← key, ← RationalPoint.act_act]
  exact (hp x).1.act ⟨p', rfl⟩

variable (V)

/-- **Transversality**: a bundle of the opposite parabolic subgroup over a Levi bundle of deep type
comes from a Levi bundle if the induced bundle has the degrees of the type. -/
theorem exists_familyAlong_levi :
    ∃ N : ℚ, ∀ θ : b.support → ℤ, (∀ i, N ≤ ∑ j, weightMatrix V i j * θ j) →
      ∀ {W : TwoChartTorsor (H ⧸ fixedIdeal (innerAction D.torus) l) C k}
        {E : TwoChartTorsor (H ⧸ attractorIdeal (innerAction D.torus) l) C k}
        {T : TwoChartTorsor H C k}, HasLeviType V J δ (genus k F) θ W →
        FamilyAlong (leviHom (innerAction D.torus) l) W E →
        FamilyAlong (Bialgebra.Quotient.mkBialgHom (R := k)
          (attractorIdeal (innerAction D.torus) l)) T E →
        (∀ i, T.LineDegreeLE (V i).c δ (genus k F) (θ i)) →
        (∀ j ∈ J, ¬ T.LineDegreeLE (V j).c δ (genus k F) (θ j - 1)) →
        ∃ W₀ : TwoChartTorsor (H ⧸ fixedIdeal (innerAction D.torus) l) C k, Nonempty
          (FamilyAlong (inclusionHom (k := k) (attractorIdeal_le_fixedIdeal _ l)) E W₀) := by
  obtain ⟨N, hN⟩ := exists_levi V hψ hδ (R.isReductive b) hJ hJ' (r := 0) (κ := Fin.elim0)
    (χ := Fin.elim0) (fun a ↦ a.elim0) fun a ↦ a.elim0
  refine ⟨N, fun θ hθ W E T hW v e h h' ↦ ?_⟩
  obtain ⟨W', r, -, hW', -⟩ := hN θ Fin.elim0 hθ T ⟨h, fun a ↦ a.elim0, fun a ↦ a.elim0⟩ h'
  exact exists_familyAlong_of_hasLeviType R hJ hJ' hψ hδ hW hW' v e r

end HopfAlgebra.CellDatum
