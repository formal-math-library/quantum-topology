/-
A second gauge fixing of the interval with two `A`-ends, and a state that sees the difference.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.IntervalBases
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.SmoothPairForm
import Canon.Lemmas.FieldTheory.BVBFV.IntervalBoundary
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.WedgeValue
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.FeynmanStateConverges
import Canon.Lemmas.QuantisationTheory.BVBFV.TwoVertexNeeded.PointIntegral
import Canon.Lemmas.FieldTheory.BVBFV.PointPowerIntegral
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ConfigurationStokes
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.TotalDifferential
import Canon.FieldTheory.BVBFV.GaugeEquivalence

/-!
# Two gauge fixings with different states

On the interval with two `A`-ends the class of `dt` is also represented by `d (t ^ 2)`, with the
propagator `H (x - y) - x ^ 2` in place of `H (x - y) - x`.  One vertex `∫ dt B A` joined to a
boundary field at the right end and to the residual coordinate of the constant one integrates
`η (x, 1)`, which is `-1/2` for the first gauge fixing and `-1/3` for the second.

## Main definitions

* `QuantisationTheory.BVBFV.SecondGauge.gauge`: the second gauge fixing.
* `QuantisationTheory.BVBFV.SecondGauge.lengthVertex`: the interaction `∫ dt B A`.

## Main results

* `QuantisationTheory.BVBFV.SecondGauge.comap_feynmanState_ne`: the two sums over graphs differ.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open Module Set Filter

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SecondGauge

open _root_.BVBFV _root_.BVBFV.IntervalModel _root_.BVBFV.IntervalPropagator
open Manifold Manifold.IntervalForms
open FieldTheoryResults.BVBFV.IntervalWitness (basesTwo)

/-- A power of the parameter is a smooth form of degree zero. -/
theorem isSmoothForm_pow (k : ℕ) :
    IsSmoothForm (𝓡∂ 1) (ofFun fun z : unitInterval => (z : ℝ) ^ k) :=
  (isSmoothForm_ofFun_iff _).2 (contMDiff_subtypeVal_Icc.pow k)

/-- The closed form `d (t ^ 2)`. -/
def squareClosed :
    LinearMap.ker (relativeExtDerivLinear (𝓡∂ 1) unitInterval (𝓡 0) ends univ 1) :=
  ⟨⟨extDeriv (𝓡∂ 1) (ofFun fun z : unitInterval => (z : ℝ) ^ 2), (isSmoothForm_pow 2).extDeriv,
    fun y _ => pullback_ends_eq_zero _ y⟩,
    LinearMap.mem_ker.2 (extDeriv_extDeriv (isSmoothForm_pow 2))⟩

/-- It has the class of `dt`. -/
theorem class_squareClosed :
    relativeClass (𝓡∂ 1) unitInterval (𝓡 0) endsMap (part univ) 1 squareClosed =
      relativeClass (𝓡∂ 1) unitInterval (𝓡 0) endsMap (part univ) 1 (closedDt univ) := by
  refine (Submodule.Quotient.eq _).2 ?_
  have hsum : (ofFun fun z : unitInterval => (z : ℝ) ^ 2 - z) =
      ofFun (fun z : unitInterval => (z : ℝ) ^ 2) - ofFun fun z : unitInterval => (z : ℝ) := by
    funext z
    ext v
    rfl
  have hg := hsum ▸ (isSmoothForm_pow 2).sub isSmoothForm_ofFun_coe
  refine ⟨⟨ofFun fun z : unitInterval => (z : ℝ) ^ 2 - z, ofFun_mem_relativeForms hg ?_⟩, ?_⟩
  · rintro (y | y) - <;> simp [ends]
  · show extDeriv (𝓡∂ 1) (ofFun fun z : unitInterval => (z : ℝ) ^ 2 - z) = _ - dt
    rw [hsum, sub_eq_add_neg, ← neg_one_smul ℝ (ofFun fun z : unitInterval => (z : ℝ)),
      extDeriv_add (isSmoothForm_pow 2) (isSmoothForm_ofFun_coe.const_smul _),
      Manifold.extDeriv_smul,
      neg_one_smul, ← sub_eq_add_neg]
    rfl

/-- So it spans the cohomology relative to both ends. -/
theorem bijective_squareClosed : Function.Bijective fun c : ℝ =>
    c • relativeClass (𝓡∂ 1) unitInterval (𝓡 0) endsMap (part univ) 1 squareClosed := by
  rw [class_squareClosed]
  exact bijective_classDt_univ

/-- The function `x ^ 2 - x` of the first of two points. -/
def bump : (interval univ).PairForm 0 :=
  pairFun fun q : unitInterval × unitInterval => (q.1 : ℝ) ^ 2 - q.1

/-- It is smooth. -/
theorem isSmoothForm_bump : IsSmoothForm ((𝓡∂ 1).prod (𝓡∂ 1))
    (pairFun fun q : unitInterval × unitInterval => (q.1 : ℝ) ^ 2 - q.1) :=
  (isSmoothForm_constOfIsEmpty_iff _).2
    (((contMDiff_subtypeVal_Icc.comp contMDiff_fst).pow 2).sub
      (contMDiff_subtypeVal_Icc.comp contMDiff_fst))

/-- Off the diagonal the differential of `H (x - y) - x ^ 2` is minus that of `x ^ 2`. -/
theorem extDeriv_squarePropagator {x : unitInterval × unitInterval} (hx : x.1 ≠ x.2)
    (w : Fin 1 → TangentSpace ((𝓡∂ 1).prod (𝓡∂ 1)) x) :
    extDeriv ((𝓡∂ 1).prod (𝓡∂ 1)) (pairFun fun q : unitInterval × unitInterval =>
        stepAffine (-1) 0 0 q - ((q.1 : ℝ) ^ 2 - q.1)) x w =
      -1 * squareClosed.1.1 x.1 ![(w 0).1] := by
  have hq : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun z : unitInterval => (z : ℝ) ^ 2) x.1 :=
    (contMDiff_subtypeVal_Icc.pow 2).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hloc : (fun q : unitInterval × unitInterval =>
      stepAffine (-1) 0 0 q - ((q.1 : ℝ) ^ 2 - q.1)) =ᶠ[nhds x] fun q =>
        (if (x.2 : ℝ) < x.1 then 1 else 0) + (-1 : ℝ) • ((q.1 : ℝ) ^ 2) := by
    filter_upwards [stepAffine_eventuallyEq (-1) 0 0 hx] with q hq'
    rw [hq', smul_eq_mul]
    ring
  have hd := ((hasMFDerivAt_const (I := (𝓡∂ 1).prod (𝓡∂ 1)) (I' := 𝓘(ℝ, ℝ))
    (if (x.2 : ℝ) < x.1 then (1 : ℝ) else 0) x).add
      ((hq.hasMFDerivAt.comp x (hasMFDerivAt_fst (I := 𝓡∂ 1) (I' := 𝓡∂ 1)
        (x := x))).const_smul (-1 : ℝ))).congr_of_eventuallyEq hloc
  rw [show w = ![w 0] from funext fun i => by rw [Subsingleton.elim i 0]; rfl]
  refine (extDeriv_constOfIsEmpty_apply _ x hd.mdifferentiableAt (w 0)).trans ?_
  refine (congrArg (fun L => L (w 0)) hd.mfderiv).trans ?_
  have e : (squareClosed.1.1 x.1) ![(w 0).1] = mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ)
      (fun z : unitInterval => (z : ℝ) ^ 2) x.1 (w 0).1 :=
    extDeriv_constOfIsEmpty_apply _ x.1 hq _
  show (0 : ℝ) + -1 * (show ℝ from mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ)
    (fun z : unitInterval => (z : ℝ) ^ 2) x.1 (w 0).1) = _
  rw [zero_add, ← e]
  rfl

/-- **The second gauge fixing:** the representative `d (t ^ 2)` and the propagator
`H (x - y) - x ^ 2`. -/
def gauge : GaugeFixing (interval univ) where
  repA
    | 0 => 0
    | 1 => lineRep _ bijective_squareClosed
    | _ + 2 => 0
  classA_repA
    | 0, x => @Subsingleton.elim _ (subsingleton_cohomology_zero univ_nonempty) _ _
    | 1, x => class_lineRep _ bijective_squareClosed x
    | k + 2, x =>
      @Subsingleton.elim _ (subsingleton_cohomology_of_two_le (Nat.le_add_left 2 k)) _ _
  repB := gaugeA.repB
  classB_repB := gaugeA.classB_repB
  propagator := gaugeA.propagator - bump
  isPropagator := by
    obtain ⟨hsm, hA, -, -, hlim⟩ := gaugeA.isPropagator
    have hend : ∀ (z : Ends) (y : unitInterval), bump (endMap z, y) = 0 := fun z y => by
      ext v
      show (endMap z : ℝ) ^ 2 - (endMap z : ℝ) = 0
      rcases z with z | z <;> simp [endMap]
    refine ⟨hsm.sub (isSmoothOnTwoPoints_of_isSmoothForm isSmoothForm_bump),
      fun z hz y hy u w => ?_, fun z hz => absurd trivial hz, ?_,
      fun y hy => tendsto_integral_spherePair_sub hsm isSmoothForm_bump hy (hlim y hy)⟩
    · show gaugeA.propagator _ _ - bump _ _ = 0
      rw [hA z hz y hy u w]
      exact sub_eq_zero.2 (DFunLike.congr_fun (hend z y) _).symm
    · have hsA : Subsingleton ((interval univ).cohomologyA 0) :=
        subsingleton_cohomology_zero univ_nonempty
      have hsB : Subsingleton ((interval univ).cohomologyB 1) :=
        subsingleton_cohomology_one (compl_ne_univ.2 (univ_nonempty (α := Ends)))
      refine ⟨![0, 1], fun p => match p with
          | ⟨0, _⟩ =>
            (have := hsA; (Basis.empty _ : Basis (Fin 0) ℝ ((interval univ).cohomologyA 0)))
          | ⟨1, _⟩ => lineBasis _ bijective_squareClosed,
        fun p => match p with
          | ⟨0, _⟩ =>
            (have := hsB; (Basis.empty _ : Basis (Fin 0) ℝ ((interval univ).cohomologyB 1)))
          | ⟨1, _⟩ => lineBasis _ bijective_classOne_compl, ?_, fun x hx w => ?_⟩
      · refine fun p => match p with
          | ⟨0, _⟩ => fun i => i.elim0
          | ⟨1, _⟩ => fun i j => ?_
        refine Eq.trans ?_ (if_pos (@Subsingleton.elim (Fin 1) _ i j)).symm
        refine Eq.trans (congrArg₂ (fun u v => (interval univ).wedgeIntegral u v)
          (congrArg (fun u => u.1.1) (lineRep_lineBasis _ bijective_classOne_compl i))
          (congrArg (fun u => u.1.1) (lineRep_lineBasis _ bijective_squareClosed j))) ?_
        refine (wedgeIntegral_ofFun_one univ _).trans ?_
        exact (integral_extDeriv_ofFun (isSmoothForm_pow 2)).trans (by simp)
      · rw [Fin.sum_univ_two]
        show _ = (-1 : ℝ) ^ 0 * ∑ i : Fin 0, _ + (-1) ^ 1 * ∑ i : Fin 1, crossValue
          ((lineRep _ bijective_squareClosed (lineBasis _ bijective_squareClosed i)).1.1 x.1)
          ((lineRep _ bijective_classOne_compl (lineBasis _ bijective_classOne_compl i)).1.1 x.2) w
        simp only [Fin.sum_univ_zero, Fin.sum_univ_one, lineRep_lineBasis, mul_zero, zero_add,
          pow_one]
        rw [show gaugeA.propagator - bump = pairFun fun q : unitInterval × unitInterval =>
            stepAffine (-1) 0 0 q - ((q.1 : ℝ) ^ 2 - q.1) from funext fun q => by ext v; rfl]
        refine (extDeriv_squarePropagator hx w).trans (congrArg (-1 * ·) (Eq.symm ?_))
        refine (wedgeValue_one_zero _ _ (show Fin 1 → EuclideanSpace ℝ (Fin (0 + 1)) ×
          EuclideanSpace ℝ (Fin (0 + 1)) from w)).trans ((mul_one _).trans ?_)
        exact congrArg (squareClosed.1.1 (x.1 : unitInterval))
          (funext fun i => by rw [Subsingleton.elim i 0]; rfl)

/-- The bases `d (t ^ 2)` and `1` of the second gauge fixing. -/
def bases : ResidualBases gauge where
  rank := ![0, 1]
  basisA
    | ⟨0, _⟩ =>
      have : Subsingleton ((interval Set.univ).cohomologyA 0) :=
        subsingleton_cohomology_zero univ_nonempty
      (Basis.empty _ : Basis (Fin 0) ℝ ((interval Set.univ).cohomologyA 0))
    | ⟨1, _⟩ => lineBasis _ bijective_squareClosed
  basisB
    | ⟨0, _⟩ =>
      have : Subsingleton ((interval Set.univ).cohomologyB 1) :=
        subsingleton_cohomology_one (compl_ne_univ.2 (univ_nonempty (α := Ends)))
      (Basis.empty _ : Basis (Fin 0) ℝ ((interval Set.univ).cohomologyB 1))
    | ⟨1, _⟩ => lineBasis _ bijective_classOne_compl
  duality := fun p => match p with
    | ⟨0, _⟩ => fun i => i.elim0
    | ⟨1, _⟩ => fun i j => by
      refine Eq.trans ?_ (if_pos (@Subsingleton.elim (Fin 1) _ i j)).symm
      refine Eq.trans (congrArg₂ (fun u v => (interval Set.univ).wedgeIntegral u v)
        (congrArg (fun u => u.1.1) (lineRep_lineBasis _ bijective_classOne_compl i))
        (congrArg (fun u => u.1.1) (lineRep_lineBasis _ bijective_squareClosed j))) ?_
      refine (wedgeIntegral_ofFun_one Set.univ _).trans ?_
      exact (integral_extDeriv_ofFun (isSmoothForm_pow 2)).trans (by simp)

/-- The interaction `∫ dt B A`. -/
@[reducible] def lengthVertex : Interaction 0 (interval univ).M Unit where
  Monomial := Unit
  fintypeMonomial := inferInstance
  arity _ := 2
  field _ := ![Sum.inr (), Sum.inl ()]
  coeffDegree _ := 1
  coeff _ := dt
  degree_eq _ := by simp [Fin.sum_univ_two, fieldDegree]
  isSmooth _ := isSmoothForm_dt
  closed _ := extDeriv_dt

/-- The residual coordinates of one component for either bases. -/
abbrev TwoRes : Type :=
  Σ p : Fin (0 + 2), Fin ((![0, 1] : Fin (0 + 2) → ℕ) p)

/-- Their form degrees. -/
abbrev twoDeg (r : TwoRes) : ℕ :=
  r.1

/-- The Feynman rules with the representatives `χ`, `φ` and the propagator `η`. -/
@[reducible] def rules (χ : (r : TwoRes) → (x : (interval univ).M) →
      TangentSpace (𝓡∂ (0 + 1)) x [⋀^Fin (twoDeg r)]→L[ℝ] ℝ)
    (φ : (r : TwoRes) → (x : (interval univ).M) →
      TangentSpace (𝓡∂ (0 + 1)) x [⋀^Fin (0 + 1 - twoDeg r)]→L[ℝ] ℝ)
    (η : (interval univ).PairForm 0) : GaugeData 0 (interval univ).M (interval univ).N where
  incl := (interval univ).incl
  aPart := (interval univ).aPart
  Res := TwoRes
  deg := twoDeg
  chi := χ
  chiDual := φ
  eta := η

/-- The value one at the right end, as a field in the `A`-representation. -/
def rightMark : sideForms 0 (interval univ).N (interval univ).aPart 0 :=
  ⟨IntervalBoundary.endFun 0 1, IntervalBoundary.isSmoothForm_endFun 0 1,
    fun _ hy => absurd (mem_univ _) hy⟩

/-- That field and the residual coordinate of the constant one. -/
abbrev endPair :
    List (compositeSpace 0 (interval univ).N Unit TwoRes (interval univ).aPart twoDeg).Point :=
  [⟨Sum.inr (true, ⟨[()], List.cons_ne_nil _ _⟩, 0), rightMark⟩,
    ⟨Sum.inl (false, (), ⟨1, (0 : Fin 1)⟩), (1 : ℝ)⟩]

section Graph

variable (χ : (r : TwoRes) → (x : (interval univ).M) →
    TangentSpace (𝓡∂ (0 + 1)) x [⋀^Fin (twoDeg r)]→L[ℝ] ℝ)
  (φ : (r : TwoRes) → (x : (interval univ).M) →
    TangentSpace (𝓡∂ (0 + 1)) x [⋀^Fin (0 + 1 - twoDeg r)]→L[ℝ] ℝ)
  (η : (interval univ).PairForm 0)

/-- The graph: the residual coordinate at the `B` of the vertex, an edge to the right end. -/
def graph (τ : Fin 1 → lengthVertex.Monomial)
    (h : HalfEdge lengthVertex (rules χ φ η) τ endPair) :
    HalfEdge lengthVertex (rules χ φ η) τ endPair ⊕ Fin endPair.length :=
  match h with
  | Sum.inl ⟨_, p⟩ =>
      if (p : ℕ) = 0 then Sum.inr 1 else Sum.inl (Sum.inr ⟨(0 : Fin 1), (0 : Fin 1)⟩)
  | Sum.inr _ => Sum.inl (Sum.inl ⟨0, (1 : Fin 2)⟩)

/-- **There is one graph.** -/
theorem isGraph_iff (τ : Fin 1 → lengthVertex.Monomial)
    (Γ : HalfEdge lengthVertex (rules χ φ η) τ endPair →
      HalfEdge lengthVertex (rules χ φ η) τ endPair ⊕ Fin endPair.length) :
    IsGraph lengthVertex (rules χ φ η) τ endPair Γ ↔ Γ = graph χ φ η τ := by
  set B : HalfEdge lengthVertex (rules χ φ η) τ endPair := Sum.inl ⟨0, (0 : Fin 2)⟩
  set A : HalfEdge lengthVertex (rules χ φ η) τ endPair := Sum.inl ⟨0, (1 : Fin 2)⟩
  set R : HalfEdge lengthVertex (rules χ φ η) τ endPair := Sum.inr ⟨(0 : Fin 1), (0 : Fin 1)⟩
  have hcases : ∀ h : HalfEdge lengthVertex (rules χ φ η) τ endPair, h = B ∨ h = A ∨ h = R := by
    rintro (⟨v, p⟩ | ⟨b, p⟩)
    · obtain rfl : v = 0 := Subsingleton.elim _ _
      rcases (show ∀ p : Fin 2, p = 0 ∨ p = 1 by decide) p with rfl | rfl
      exacts [Or.inl rfl, Or.inr (Or.inl rfl)]
    · obtain rfl : b = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : p = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact Or.inr (Or.inr rfl)
  have hB : B.field = Sum.inr () := rfl
  have hA : A.field = Sum.inl () := rfl
  have hR : R.field = Sum.inr () := rfl
  constructor
  · rintro ⟨hedge, hleaf, hres⟩
    have hAR : Γ A = Sum.inl R := by
      rcases hh : Γ A with h' | a
      · obtain ⟨-, hf, hne⟩ := hedge A h' hh
        rcases hcases h' with rfl | rfl | rfl
        · exact (hne ⟨0, (1 : Fin 2)⟩ ⟨0, (0 : Fin 2)⟩ rfl rfl rfl).elim
        · exact (hne ⟨0, (1 : Fin 2)⟩ ⟨0, (1 : Fin 2)⟩ rfl rfl rfl).elim
        · rfl
      · obtain ⟨i, r, ⟨-, ha⟩ | ⟨hf, -⟩⟩ := hleaf A a hh
        · fin_cases a <;> cases ha
        · rw [hA] at hf
          cases hf
    have hRA : Γ R = Sum.inl A := (hedge A R hAR).1
    have hBa : Γ B = Sum.inr 1 := by
      rcases hh : Γ B with h' | a
      · obtain ⟨-, hf, hne⟩ := hedge B h' hh
        rcases hcases h' with rfl | rfl | rfl
        · exact (hne ⟨0, (0 : Fin 2)⟩ ⟨0, (0 : Fin 2)⟩ rfl rfl rfl).elim
        · exact (hne ⟨0, (0 : Fin 2)⟩ ⟨0, (1 : Fin 2)⟩ rfl rfl rfl).elim
        · rw [hB, hR] at hf
          simp at hf
      · obtain ⟨i, r, ⟨hf, -⟩ | ⟨-, ha⟩⟩ := hleaf B a hh
        · rw [hB] at hf
          cases hf
        · fin_cases a
          · simp [endPair] at ha
          · rfl
    funext h
    rcases hcases h with rfl | rfl | rfl
    exacts [hBa, hAR, hRA]
  · rintro rfl
    have hjoin : A.CanJoin R ∧ R.CanJoin A :=
      ⟨⟨Or.inl ⟨(), hA, hR⟩, fun _ _ _ e => Sum.inr_ne_inl.elim e⟩,
        ⟨Or.inr ⟨(), hR, hA⟩, fun _ _ e => Sum.inr_ne_inl.elim e⟩⟩
    refine ⟨fun h h' e => ?_, fun h a e => ?_, fun a ha => ?_⟩
    · rcases hcases h with rfl | rfl | rfl
      · exact Sum.inr_ne_inl.elim e
      · obtain rfl : h' = R := (Sum.inl_injective e).symm
        exact ⟨rfl, hjoin.1⟩
      · obtain rfl : h' = A := (Sum.inl_injective e).symm
        exact ⟨rfl, hjoin.2⟩
    · rcases hcases h with rfl | rfl | rfl
      · obtain rfl : a = 1 := (Sum.inr_injective e).symm
        exact ⟨(), ⟨1, (0 : Fin 1)⟩, Or.inr ⟨hB, rfl⟩⟩
      · exact Sum.inl_ne_inr.elim e
      · exact Sum.inl_ne_inr.elim e
    · fin_cases a
      · exact (Option.some_ne_none _ ha).elim
      · refine ⟨B, rfl, fun h e => ?_⟩
        rcases hcases h with rfl | rfl | rfl
        exacts [rfl, Sum.inl_ne_inr.elim e, Sum.inl_ne_inr.elim e]

/-- The graph has one edge. -/
theorem edgeCount_graph (τ : Fin 1 → lengthVertex.Monomial) :
    edgeCount lengthVertex (rules χ φ η) τ endPair (graph χ φ η τ) = 1 := by
  unfold edgeCount
  rw [show (Finset.univ.filter fun h => (graph χ φ η τ h).isLeft) =
      {(Sum.inl ⟨0, (1 : Fin 2)⟩ : HalfEdge lengthVertex (rules χ φ η) τ endPair),
        Sum.inr ⟨(0 : Fin 1), (0 : Fin 1)⟩} from ?_, Finset.card_pair Sum.inl_ne_inr]
  ext h
  rcases h with ⟨v, p⟩ | ⟨b, p⟩
  · obtain rfl : v = 0 := Subsingleton.elim _ _
    rcases (show ∀ p : Fin 2, p = 0 ∨ p = 1 by decide) p with rfl | rfl <;> simp [graph]
  · obtain rfl : b = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : p = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    simp [graph]

/-- A form of degree one and three of degree zero. -/
theorem wedgeValue_one_zeros {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : V [⋀^Fin 1]→L[ℝ] ℝ) (b c d : V [⋀^Fin 0]→L[ℝ] ℝ) (w : Fin 1 → V) :
    wedgeValue [⟨1, a⟩, ⟨0, b⟩, ⟨0, c⟩, ⟨0, d⟩] w = a w * (b ![] * (c ![] * d ![])) := by
  have : Unique (Equiv.Perm (Fin (1 + 0))) := inferInstanceAs (Unique (Equiv.Perm (Fin 1)))
  rw [wedgeValue_cons _ _ (d := 0) rfl rfl]
  show _ * ∑ σ : Equiv.Perm (Fin (1 + 0)), _ = _
  rw [Fintype.sum_eq_single (1 : Equiv.Perm (Fin (1 + 0)))
    fun σ hσ => absurd (Subsingleton.elim σ 1) hσ]
  simp only [wedgeValue_cons_scalar, wedgeValue_nil, if_true, mul_one]
  simp only [Nat.factorial, Nat.succ_eq_add_one, Nat.zero_add, Nat.cast_one,
    mul_one, inv_one, one_mul]
  rw [Equiv.Perm.sign_one]
  simp only [Units.val_one, Int.cast_one, one_mul]
  exact congrArg (· * _) (congrArg a (funext fun i => congrArg w (Subsingleton.elim _ _)))

set_option maxHeartbeats 2000000 in
-- unfolding the signs of the concrete graph
/-- **The form of the graph:** the boundary field times `η (x, y) dt`. -/
theorem graphIntegrand_graph (τ : Fin 1 → lengthVertex.Monomial) (x : Fin 1 → (interval univ).M)
    (y : Fin (boundaryCount (rules χ φ η) endPair) → (interval univ).N)
    (w : Fin (1 * (0 + 1) + boundaryCount (rules χ φ η) endPair * 0) →
      ConfigurationVector 0 1 (boundaryCount (rules χ φ η) endPair))
    (hone : ∀ z, φ ⟨1, (0 : Fin 1)⟩ z = ofFun (fun _ => (1 : ℝ)) z) :
    graphIntegrand lengthVertex (rules χ φ η) τ endPair (graph χ φ η τ) x y w =
      (((IntervalBoundary.endFun 0 1 (y (0 : Fin 1)) ![] *
        η (x 0, endMap (y (0 : Fin 1))) ![]) *
          (dt (x 0) fun a => (w (Fin.cast (by simp) a)).1 0) : ℝ) : ℂ) := by
  unfold graphIntegrand
  rw [show sortingSign (actionOrder lengthVertex (rules χ φ η) τ endPair
      (HalfEdge.rank (graph χ φ η τ))) = 1 from rfl]
  rw [show parameterSign (graphFactors lengthVertex (rules χ φ η) τ endPair (graph χ φ η τ) x y)
      (1 * (0 + 1) + boundaryCount (rules χ φ η) endPair * 0) = 1 from rfl]
  rw [mul_one, Units.val_one, Int.cast_one, one_mul, Complex.ofReal_inj]
  refine (wedgeValue_one_zeros _ _ _ _ w).trans ?_
  refine Eq.trans (congrArg₂ (· * ·)
    (x' := (show ℝ from dt (x 0) fun a => (w (Fin.cast (by simp) a)).1 0)) ?_
    (congrArg₂ (· * ·) (x' := IntervalBoundary.endFun 0 1 (y (0 : Fin 1)) ![]) ?_
      (congrArg₂ (· * ·) (x' := (1 : ℝ)) ?_
        (show _ = (show ℝ from η (x 0, endMap (y (0 : Fin 1))) ![]) from ?_)))) ?_
  · rfl
  · rfl
  · exact (one_mul _).trans ((congrArg (φ ⟨1, (0 : Fin 1)⟩ (x 0))
      (Subsingleton.elim _ ![])).trans (congrArg (fun F => F ![]) (hone (x 0))))
  · exact congrArg (η (x 0, endMap (y (0 : Fin 1)))) (Subsingleton.elim _ _)
  · simp only
    ring

/-- The integrand left at the vertex when the boundary point is the right end. -/
def vertexForm : (x : (interval univ).M) →
    TangentSpace (𝓡∂ (0 + 1)) x [⋀^Fin (0 + 1)]→L[ℝ] ℝ :=
  fun x => (η (x, endMap (Sum.inr 0)) ![]) • dt x

/-- **The weight of the graph is the integral over the vertex,** if its form is integrable. -/
theorem graphWeight_graph (τ : Fin 1 → lengthVertex.Monomial)
    (hone : ∀ z, φ ⟨1, (0 : Fin 1)⟩ z = ofFun (fun _ => (1 : ℝ)) z)
    (hint : IsConfigurationIntegrable (interval univ).orientation
      (interval univ).boundaryOrientation
      (graphIntegrand lengthVertex (rules χ φ η) τ endPair (graph χ φ η τ))) :
    graphWeight lengthVertex (rules χ φ η) (interval univ).orientation
        (interval univ).boundaryOrientation τ endPair (graph χ φ η τ) =
      hbarMonomial (Complex.I * Complex.I * (-Complex.I) *
        ((Manifold.integral (𝓡∂ (0 + 1)) (interval univ).orientation (vertexForm η) : ℝ) : ℂ))
        (-1) := by
  classical
  have : Finite (interval univ).N := inferInstanceAs
    (Finite (EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)))
  let : Fintype (interval univ).N := Fintype.ofFinite _
  unfold graphWeight
  rw [edgeCount_graph]
  have hp : (∏ b, blockConstant 0 (blockAt (rules χ φ η) endPair b).1
      (blockAt (rules χ φ η) endPair b).2.length) = Complex.I :=
    (Fin.prod_univ_one (fun b : Fin 1 => blockConstant 0 (blockAt (rules χ φ η) endPair b).1
      (blockAt (rules χ φ η) endPair b).2.length)).trans (show blockConstant 0 true 1 = _ by
        simp [blockConstant])
  have hl : (∑ b, ((blockAt (rules χ φ η) endPair b).2.length : ℤ)) = 1 :=
    (Fin.sum_univ_one (fun b : Fin 1 => ((blockAt (rules χ φ η) endPair b).2.length : ℤ))).trans rfl
  rw [hp, hl]
  refine congrArg₂ hbarMonomial ?_ (by norm_num)
  rw [pow_one, pow_one, show ((-1 : ℂ) ^ (0 + 1)) = -1 by norm_num, neg_one_mul]
  refine congrArg (Complex.I * Complex.I * -Complex.I * ·) ?_
  set f : (Fin 1 → (interval univ).N) → ℝ := fun y => IntervalBoundary.endFun 0 1 (y 0) ![]
  have hcongr := configurationIntegral_congr (k := 1) (m := 1)
    (oM := (interval univ).orientation) (oN := (interval univ).boundaryOrientation)
    (F := graphIntegrand lengthVertex (rules χ φ η) τ endPair (graph χ φ η τ))
    (F' := fun (x : Fin 1 → (interval univ).M)
      (y : Fin 1 → (interval univ).N) w => (((f y * (show EuclideanSpace ℝ (Fin (0 + 1))
        [⋀^Fin (0 + 1)]→L[ℝ] ℝ from vertexForm η (x 0))
          fun a => (w (Fin.cast (by simp) a)).1 0) : ℝ) : ℂ))
    fun x y _ _ _ w => by
      rw [graphIntegrand_graph χ φ η τ x y w hone]
      refine congrArg Complex.ofReal ?_
      rcases hy : y (0 : Fin 1) with z | z
      · show (0 : ℝ) * _ * _ = IntervalBoundary.endFun 0 1 (y (0 : Fin 1)) ![] * _
        rw [hy]
        show (0 : ℝ) * _ * _ = 0 * _
        simp
      · show (1 : ℝ) * η (x 0, endMap (Sum.inr z)) ![] * _ =
          IntervalBoundary.endFun 0 1 (y (0 : Fin 1)) ![] *
            (η (x 0, endMap (Sum.inr 0)) ![] * _)
        rw [hy, Subsingleton.elim z 0]
        show (1 : ℝ) * η _ ![] * _ = 1 * _
        rw [mul_assoc]
        rfl
  refine hcongr.2.trans ?_
  refine (configurationIntegral_onePoint_of_dim_zero _ _ f (vertexForm η)
    (hcongr.1.1 hint)).trans ?_
  refine (congrArg (fun r : ℝ =>
    ((r * Manifold.integral (𝓡∂ (0 + 1)) (interval univ).orientation (vertexForm η) : ℝ) : ℂ))
    (Fintype.sum_eq_single (α := Fin 1 → (interval univ).N) (fun _ => (Sum.inr 0 : Ends))
      fun e he => ?_)).trans ?_
  · rcases h0 : e (0 : Fin 1) with z | z
    · have : f e = 0 := by
        show IntervalBoundary.endFun 0 1 (e (0 : Fin 1)) ![] = 0
        rw [h0]
        rfl
      simp [this]
    · exact absurd (funext fun i : Fin 1 => by
        rw [Subsingleton.elim i 0, h0, Subsingleton.elim z 0]) he
  · refine (congrArg (fun r : ℝ =>
      ((r * Manifold.integral (𝓡∂ (0 + 1)) (interval univ).orientation (vertexForm η) : ℝ) : ℂ))
      ((if_pos (Function.injective_of_subsingleton _)).trans
        (congrArg (· * _) (Fin.prod_univ_one _)))).trans ?_
    show ((pointSign (interval univ).boundaryOrientation (Sum.inr 0) * 1 *
      Manifold.integral (𝓡∂ (0 + 1)) (interval univ).orientation (vertexForm η) : ℝ) : ℂ) = _
    rw [IntervalModel.pointSign_right, mul_one, one_mul]

/-- **The first coefficient at the field and the coordinate,** if the form is integrable. -/
theorem coeff_one_feynmanState
    (hone : ∀ z, φ ⟨1, (0 : Fin 1)⟩ z = ofFun (fun _ => (1 : ℝ)) z)
    (hint : ∀ τ : Fin 1 → lengthVertex.Monomial,
      IsConfigurationIntegrable (interval univ).orientation (interval univ).boundaryOrientation
        (graphIntegrand lengthVertex (rules χ φ η) τ endPair (graph χ φ η τ))) :
    PowerSeries.coeff 1 (feynmanState lengthVertex (rules χ φ η) (interval univ).orientation
        (interval univ).boundaryOrientation endPair) =
      hbarMonomial (Complex.I *
        ((Manifold.integral (𝓡∂ (0 + 1)) (interval univ).orientation (vertexForm η) : ℝ) : ℂ))
        (-1) := by
  classical
  rw [feynmanState, PowerSeries.coeff_mk, Fintype.sum_unique,
    show Finset.univ.filter (IsGraph lengthVertex (rules χ φ η) (default : Fin 1 → Unit) endPair) =
      {graph χ φ η default} from Finset.ext fun Γ => by simp [isGraph_iff],
    Finset.sum_singleton, graphWeight_graph χ φ η _ hone (hint _)]
  simp [Complex.I_mul_I]

end Graph

/-- The representative of the class of the constant one is the constant one. -/
theorem chiDual_basesTwo (z : (interval univ).M) :
    basesTwo.gaugeData.chiDual ⟨1, (0 : Fin 1)⟩ z = ofFun (fun _ => (1 : ℝ)) z :=
  congrFun (congrArg (fun u => u.1.1) (lineRep_lineBasis _ bijective_classOne_compl 0)) z

/-- The vertex integral of a propagator equal to `-(k + 1) x ^ k` at the right end. -/
theorem integral_vertexForm {η : (interval univ).PairForm 0} (k : ℕ)
    (hη : ∀ x : unitInterval, η (x, endMap (Sum.inr 0)) ![] = -(x : ℝ) ^ k) :
    Manifold.integral (𝓡∂ (0 + 1)) (interval univ).orientation (vertexForm η) =
      -((k : ℝ) + 1)⁻¹ := by
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  have hform : vertexForm η =
      extDeriv (𝓡∂ 1) (ofFun fun z : unitInterval => -((k : ℝ) + 1)⁻¹ * (z : ℝ) ^ (k + 1)) := by
    funext x
    ext v
    show η (x, endMap (Sum.inr 0)) ![] * dt x v = _
    refine (congrArg₂ (· * ·) (hη x) (dt_apply (x : unitInterval) v)).trans ?_
    refine Eq.trans ?_ (extDeriv_ofFun_comp_apply (x : unitInterval)
      (F := fun t => -((k : ℝ) + 1)⁻¹ * t ^ (k + 1)) ((hasDerivAt_pow (k + 1) _).const_mul _)
      v).symm
    push_cast
    field_simp
  rw [hform]
  refine (integral_extDeriv_ofFun
    ((isSmoothForm_ofFun_iff _).2 (contMDiff_const.mul (contMDiff_subtypeVal_Icc.pow _)))).trans ?_
  simp

/-- At the right end the first propagator is `-x`. -/
theorem gaugeA_right (x : unitInterval) :
    gaugeA.propagator (x, endMap (Sum.inr 0)) ![] = -(x : ℝ) ^ 1 := by
  show stepAffine (-1) 0 0 (x, endMap (Sum.inr 0)) = _
  simp [stepAffine, endMap, not_lt.2 (show (x : ℝ) ≤ 1 from x.2.2)]

/-- At the right end the second propagator is `-x ^ 2`. -/
theorem gauge_right (x : unitInterval) :
    gauge.propagator (x, endMap (Sum.inr 0)) ![] = -(x : ℝ) ^ 2 := by
  show gaugeA.propagator (x, endMap (Sum.inr 0)) ![] - ((x : ℝ) ^ 2 - x) = _
  rw [gaugeA_right]
  ring

/-- The representative of the same class for the second bases. -/
theorem chiDual_bases (z : (interval univ).M) :
    bases.gaugeData.chiDual ⟨1, (0 : Fin 1)⟩ z = ofFun (fun _ => (1 : ℝ)) z :=
  congrFun (congrArg (fun u => u.1.1) (lineRep_lineBasis _ bijective_classOne_compl 0)) z

/-- A monomial in `ħ` determines its coefficient. -/
theorem eq_of_hbarMonomial_eq {a b : ℂ} {e : ℤ} (h : hbarMonomial a e = hbarMonomial b e) :
    a = b :=
  AddMonoidAlgebra.single_right_injective ((LaurentPolynomial.isUnit_T e).mul_right_cancel h)

/-- The Feynman integrals of a gauge fixing with bases converge. -/
private theorem converges_of_bases {n : ℕ} {P : PolarisedManifold n} {g : GaugeFixing P}
    (b : ResidualBases g) {ι : Type} (V : Interaction n P.M ι) :
    FeynmanStateConverges V b.gaugeData P.orientation P.boundaryOrientation := by
  intro k τ l Γ hΓ
  have hincl : b.gaugeData.incl = P.incl := rfl
  have heta : IsSmoothOnTwoPoints P b.gaugeData.eta := g.isPropagator.1
  obtain ⟨L, ς, hL, heq⟩ := exists_graphIntegrand_eq (G := b.gaugeData)
    (fun (r : Σ p : Fin (n + 2), Fin (b.rank p)) =>
      And.left (g.repA _ (b.basisA r.1 r.2)).1.2)
    (fun (r : Σ p : Fin (n + 2), Fin (b.rank p)) =>
      And.left (g.repB _ (b.basisB r.1 r.2)).1.2) Γ hΓ
  rw [funext fun x => funext fun y => funext fun w => heq x y w]
  exact isConfigurationIntegrable_regular hincl heta L hL ς

/-- The two sums over graphs differ at the field and the coordinate. -/
theorem coeff_one_feynmanState_ne :
    PowerSeries.coeff 1 (feynmanState lengthVertex
        (rules bases.gaugeData.chi bases.gaugeData.chiDual gauge.propagator)
        (interval univ).orientation (interval univ).boundaryOrientation endPair) ≠
      PowerSeries.coeff 1 (feynmanState lengthVertex
        (rules basesTwo.gaugeData.chi basesTwo.gaugeData.chiDual gaugeA.propagator)
        (interval univ).orientation (interval univ).boundaryOrientation endPair) := by
  intro h
  have c1 : ∀ τ : Fin 1 → lengthVertex.Monomial,
      IsConfigurationIntegrable (interval univ).orientation (interval univ).boundaryOrientation
        (graphIntegrand lengthVertex bases.gaugeData τ endPair
          (graph bases.gaugeData.chi bases.gaugeData.chiDual gauge.propagator τ)) := fun τ => by
    have hΓ := (isGraph_iff bases.gaugeData.chi bases.gaugeData.chiDual gauge.propagator τ _).2 rfl
    exact converges_of_bases bases lengthVertex 1 τ endPair _ hΓ
  have c2 : ∀ τ : Fin 1 → lengthVertex.Monomial,
      IsConfigurationIntegrable (interval univ).orientation (interval univ).boundaryOrientation
        (graphIntegrand lengthVertex basesTwo.gaugeData τ endPair
          (graph basesTwo.gaugeData.chi basesTwo.gaugeData.chiDual gaugeA.propagator τ)) :=
    fun τ => by
      have hΓ := (isGraph_iff basesTwo.gaugeData.chi basesTwo.gaugeData.chiDual
        gaugeA.propagator τ _).2 rfl
      exact converges_of_bases basesTwo lengthVertex 1 τ endPair _ hΓ
  have h1 := coeff_one_feynmanState bases.gaugeData.chi bases.gaugeData.chiDual gauge.propagator
    chiDual_bases c1
  have h2 := coeff_one_feynmanState basesTwo.gaugeData.chi basesTwo.gaugeData.chiDual
    gaugeA.propagator chiDual_basesTwo c2
  rw [integral_vertexForm 2 gauge_right] at h1
  rw [integral_vertexForm 1 gaugeA_right] at h2
  have h3 := mul_left_cancel₀ Complex.I_ne_zero
    (eq_of_hbarMonomial_eq (h1.symm.trans (h.trans h2)))
  norm_num at h3

/-- The second sum over graphs at the field and the coordinate of the first bases. -/
theorem comap_endPair_bases :
    comap (basesTwo.transition Unit bases)
        (feynmanState lengthVertex bases.gaugeData (interval univ).orientation
          (interval univ).boundaryOrientation) endPair =
      feynmanState lengthVertex (rules bases.gaugeData.chi bases.gaugeData.chiDual gauge.propagator)
        (interval univ).orientation (interval univ).boundaryOrientation endPair := by
  classical
  have hr : (bases.basisB 1).repr (basesTwo.basisB 1 (0 : Fin 1)) (0 : Fin 1) = (1 : ℝ) :=
    (congrArg (fun e => e (0 : Fin 1)) ((bases.basisB 1).repr_self (0 : Fin 1))).trans
      Finsupp.single_eq_same
  show ([_] : List _).sum = _
  refine (List.sum_singleton).trans ?_
  refine congrArg (feynmanState lengthVertex
    (rules bases.gaugeData.chi bases.gaugeData.chiDual gauge.propagator)
    (interval univ).orientation (interval univ).boundaryOrientation) ?_
  show [_, (⟨Sum.inl (false, (), ⟨1, (0 : Fin 1)⟩),
    ((bases.basisB 1).repr (basesTwo.basisB 1 (0 : Fin 1)) (0 : Fin 1) : ℝ) * (1 : ℝ)⟩ :
    (compositeSpace 0 (interval univ).N Unit TwoRes (interval univ).aPart twoDeg).Point)] = endPair
  rw [hr, mul_one]
  rfl

/-- The first sum over graphs there. -/
theorem comap_endPair_basesTwo :
    comap (basesTwo.transition Unit basesTwo)
        (feynmanState lengthVertex basesTwo.gaugeData (interval univ).orientation
          (interval univ).boundaryOrientation) endPair =
      feynmanState lengthVertex
        (rules basesTwo.gaugeData.chi basesTwo.gaugeData.chiDual gaugeA.propagator)
        (interval univ).orientation (interval univ).boundaryOrientation endPair := by
  classical
  have hr : (basesTwo.basisB 1).repr (basesTwo.basisB 1 (0 : Fin 1)) (0 : Fin 1) = (1 : ℝ) :=
    (congrArg (fun e => e (0 : Fin 1)) ((basesTwo.basisB 1).repr_self (0 : Fin 1))).trans
      Finsupp.single_eq_same
  show ([_] : List _).sum = _
  refine (List.sum_singleton).trans ?_
  refine congrArg (feynmanState lengthVertex
    (rules basesTwo.gaugeData.chi basesTwo.gaugeData.chiDual gaugeA.propagator)
    (interval univ).orientation (interval univ).boundaryOrientation) ?_
  show [_, (⟨Sum.inl (false, (), ⟨1, (0 : Fin 1)⟩),
    ((basesTwo.basisB 1).repr (basesTwo.basisB 1 (0 : Fin 1)) (0 : Fin 1) : ℝ) * (1 : ℝ)⟩ :
    (compositeSpace 0 (interval univ).N Unit TwoRes (interval univ).aPart twoDeg).Point)] = endPair
  rw [hr, mul_one]
  rfl

/-- **In the coordinates of the first bases the two sums over graphs differ.** -/
theorem comap_feynmanState_ne :
    PowerSeries.coeff 1 (comap (basesTwo.transition Unit bases)
        (feynmanState lengthVertex bases.gaugeData (interval univ).orientation
          (interval univ).boundaryOrientation) endPair) ≠
      PowerSeries.coeff 1 (comap (basesTwo.transition Unit basesTwo)
        (feynmanState lengthVertex basesTwo.gaugeData (interval univ).orientation
          (interval univ).boundaryOrientation) endPair) := by
  rw [comap_endPair_bases, comap_endPair_basesTwo]
  exact coeff_one_feynmanState_ne

end QuantisationTheory.BVBFV.SecondGauge

end
