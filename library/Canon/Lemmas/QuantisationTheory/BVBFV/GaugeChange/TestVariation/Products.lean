/-
The variation along differentials of products on a space with test coordinates.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.EdgeExact
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.TestVariation.Contraction

/-!
# Exact variations with test coordinates

On a space with test coordinates the variation of the state along `d Σ a × b` has a primitive with
powers of `ħ` in the window of the graphs on the lists without dead coordinates, empty on the
others: the primitive vanishes on lists with a dead coordinate, on which it anticommutes with the
Laplacian, and so do the limits in this window.

## Main definitions

* `QuantisationTheory.BVBFV.liveWindow`: the window.

## Main results

* `QuantisationTheory.BVBFV.hasDerivAt_testsState_pairDifferential`
* `QuantisationTheory.BVBFV.exists_primitive_testsVariation_pair`
* `QuantisationTheory.BVBFV.residualLaplacian_derivation_of_hasWindow`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Topology
open Filter

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P)
  {T : Type} [Fintype T] {p : T → ℕ} (inA : T → Bool) (hp : ∀ t, p t ≤ n)
  (β : ∀ t, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (p t)]→L[ℝ] ℝ)
  {ι : Type} (V : Interaction n P.M ι)

open Classical in
/-- The powers of `ħ` of the graphs on a list without dead coordinates, none on the others. -/
def liveWindow (l : List ((withTests W inA hp β).variables ι).Point) (K : ℕ) : Finset ℤ :=
  if ∃ i, ∃ te : T × Bool, ∃ x ∈ l, x.1 = Sum.inl (inA te.1, i, Sum.inr te) then ∅
  else edgeWindow V (withTests W inA hp β) l K

variable {V} {inA} {hp} {β}

/-- A functional in the window vanishes at the dead coordinates. -/
theorem eq_zero_of_hasWindow_liveWindow
    {f : List ((withTests W inA hp β).variables ι).Point → StateRing}
    (hf : HasWindow (liveWindow W inA hp β V) f)
    (l : List ((withTests W inA hp β).variables ι).Point) (i : ι) (te : T × Bool)
    (h : ∃ x ∈ l, x.1 = Sum.inl (inA te.1, i, Sum.inr te)) : f l = 0 := by
  classical
  refine ext_seriesCoefficient fun K e => (hf l K e ?_).trans (by simp [seriesCoefficient])
  rw [liveWindow, if_pos ⟨i, te, h⟩]
  exact Finset.notMem_empty e

variable [Fintype ι]

/-- **The Laplacian and the differential anticommute on the functionals in the window.** -/
theorem residualLaplacian_derivation_of_hasWindow
    {f : List ((withTests W inA hp β).variables ι).Point → StateRing}
    (hf : f ∈ formalFunctionals ((withTests W inA hp β).variables ι) StateRing)
    (hw : HasWindow (liveWindow W inA hp β V) f)
    (l : List ((withTests W inA hp β).variables ι).Point) :
    residualLaplacian (withTests W inA hp β) (derivation (testsDifferential W inA hp β ι) f) l =
      -derivation (testsDifferential W inA hp β ι)
        (residualLaplacian (withTests W inA hp β) f) l :=
  residualLaplacian_testsDifferential_eq_neg W hf (eq_zero_of_hasWindow_liveWindow W hw) l

variable (inA) (hp) (β) {S : Type} [Fintype S] {pa pb : S → ℕ}
  (hpq : ∀ s, pa s + pb s + 1 = n)
  {a : ∀ s, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (pa s)]→L[ℝ] ℝ}
  {b : ∀ s, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (pb s)]→L[ℝ] ℝ}

/-- The powers of `ħ` of the contraction lie in the window. -/
theorem hasWindow_testsContraction
    (hdead : ∀ l i (te : T × Bool), (∃ x ∈ l, x.1 = Sum.inl (inA te.1, i, Sum.inr te)) →
      testsContraction W inA hp β hpq a b V l = 0) :
    HasWindow (liveWindow W inA hp β V) (testsContraction W inA hp β hpq a b V) := by
  classical
  intro l K e he
  unfold liveWindow at he
  split at he
  next hd =>
    obtain ⟨i, te, hd⟩ := hd
    rw [hdead l i te hd]
    simp [seriesCoefficient]
  show IsLinearMap.mk' _ (isLinearMap_seriesCoefficient K e)
    (testsContraction W inA hp β hpq a b V l) = 0
  simp only [testsContraction, map_sum]
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun s _ => ?_
  rw [← zsmul_eq_mul, map_zsmul, IsLinearMap.mk'_apply,
    seriesCoefficient_feynmanState_eq_zero fun hmem => he ?_, smul_zero]
  obtain ⟨τ, -, hmem⟩ := Finset.mem_biUnion.1 hmem
  obtain ⟨Γ, -, rfl⟩ := Finset.mem_image.1 hmem
  refine Finset.mem_biUnion.2 ⟨τ, Finset.mem_univ _, ?_⟩
  have h : HaveSameForms (G := withTests W inA hp β) (G' := testsPairs W inA hp β hpq a b) l
      (testsLift W inA hp β hpq a b l) :=
    haveSameForms_includeTests W W.propagator W.propagator l
  have hcard : Fintype.card (HalfEdge V (testsPairs W inA hp β hpq a b) τ
      (pairList (testsLift W inA hp β hpq a b l) j (testsLeft W inA hp β hpq a b s false)
        (testsRight W inA hp β hpq a b s false))) =
      Fintype.card (HalfEdge V (withTests W inA hp β) τ l) :=
    (Fintype.card_congr ((h.insertions τ).trans (pairRelabel V j _ _))).symm
  have hsum : (∑ c, ((blockAt (testsPairs W inA hp β hpq a b)
      (pairList (testsLift W inA hp β hpq a b l) j (testsLeft W inA hp β hpq a b s false)
        (testsRight W inA hp β hpq a b s false)) c).2.length : ℤ)) =
      ∑ c, ((blockAt (withTests W inA hp β) l c).2.length : ℤ) := by
    rw [(prod_blockConstant_relabel
        (boundaryPositions_pairList (l := testsLift W inA hp β hpq a b l)) block_pairList).2,
      ← (finCongr h.boundaryCount_eq.symm).sum_comp fun c =>
        ((blockAt (testsPairs W inA hp β hpq a b)
        (testsLift W inA hp β hpq a b l) c).2.length : ℤ)]
    simp only [finCongr_apply, h.blockAt_eq]
  have hle : edgeCount V _ τ _ Γ ≤ Fintype.card (HalfEdge V (withTests W inA hp β) τ l) :=
    ((Nat.div_le_self _ 2).trans (Finset.card_le_univ _)).trans_eq hcard
  have hexp : graphExponent Γ =
      (edgeCount V _ τ _ Γ : ℤ) - K - ∑ c, ((blockAt (withTests W inA hp β) l c).2.length : ℤ) :=
    congrArg (fun z : ℤ => (edgeCount V _ τ _ Γ : ℤ) - K - z) hsum
  refine Finset.mem_Icc.2 ⟨le_of_le_of_eq ?_ hexp.symm, le_of_eq_of_le hexp ?_⟩ <;> omega

variable [DecidableEq ι] (hn : n ≠ 0)
  (hcme : V.SatisfiesCME) (hV : V.IsUnimodular) (hhidden : HiddenFacesVanish V W.gaugeData)
  (hβ : ∀ t, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (β t))
  (hβ0 : ∀ t, ∀ y ∉ (bif inA t then P.aPart else P.bPart),
    Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (β t) y = 0)
  (ha : ∀ s, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (a s))
  (hb : ∀ s, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (b s))
  (ha0 : ∀ s, ∀ y ∈ P.aPart, Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (a s) y = 0)
  (hb0 : ∀ s, ∀ y ∈ P.bPart, Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (b s) y = 0)

include hn hcme hV hhidden hβ hβ0 ha hb ha0 hb0

/-- **The velocity of the state with test coordinates is exact.** -/
theorem hasDerivAt_testsState_pairDifferential (K : ℕ) (e : ℤ)
    (l : List ((withTests W inA hp β).variables ι).Point) :
    HasDerivAt (fun s : ℝ => seriesCoefficient K e
        (feynmanState V ((withTests W inA hp β).withForms
          ((withTests W inA hp β).eta + s • pairDifferential hpq a b)
          (withTests W inA hp β).chi (withTests W inA hp β).chiDual)
          P.orientation P.boundaryOrientation l))
      (seriesCoefficient K e (masterOperator V (withTests W inA hp β) P.boundaryOrientation
          (testsContraction W inA hp β hpq a b V) l +
        constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
          derivation (testsDifferential W inA hp β ι)
            (testsContraction W inA hp β hpq a b V) l)) 0 := by
  set μ := pairDifferential hpq a b
  set G := testsPairs W inA hp β hpq a b
  have hG : IsStokesGaugeData P G :=
    isStokesGaugeData_withTests W
      (isSmoothForm_joinedForms hβ (isSmoothForm_pairTestForms a b ha hb))
  have hμ := (pairDifferential_smooth_closed hpq ha hb).1
  have hd := hasDerivAt_seriesCoefficient_feynmanState (V := V) (G := G) (μ := μ) rfl
    hG.smooth_eta hG.smooth_chi hG.smooth_chiDual (isSmoothOnTwoPoints_of_isSmoothForm hμ) K e
    (testsLift W inA hp β hpq a b l)
  refine (hd.congr_of_eventuallyEq (.of_forall fun s => congrArg (seriesCoefficient K e)
    (feynmanState_eq_of_haveSameForms
      (haveSameForms_includeTests W ((withTests W inA hp β).eta + s • μ) (G.eta + s • μ) l) rfl rfl
      P.orientation P.boundaryOrientation).symm)).congr_deriv ?_
  have hr : ∀ s : S ⊕ S,
      G.deg (Sum.elim (testsRight W inA hp β hpq a b · false)
          (testsRight W inA hp β hpq a b · true) s) =
        G.deg (Sum.elim (testsLeft W inA hp β hpq a b · true)
          (testsLeft W inA hp β hpq a b · false) s) + 1 := by
    rintro (s | s) <;> have := hpq s
    · show n + 1 - (pb s + 0) = pa s + 1 + 1
      omega
    · show n + 1 - (pb s + 1) = pa s + 0 + 1
      omega
  have hchi : ∀ (x : P.M × P.M)
      (u : Fin n → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))),
      μ x u = ∑ s : S ⊕ S,
        Sum.elim (fun s => (-1 : ℝ) ^ pa s) (fun _ => -1) s *
          (-1) ^ (G.deg (Sum.elim (testsLeft W inA hp β hpq a b · true)
            (testsLeft W inA hp β hpq a b · false) s) + 1) *
          crossValue
            (G.chi (Sum.elim (testsLeft W inA hp β hpq a b · true)
              (testsLeft W inA hp β hpq a b · false) s) x.1)
            (G.chiDual (Sum.elim (testsRight W inA hp β hpq a b · false)
              (testsRight W inA hp β hpq a b · true) s) x.2) u := fun x u =>
    (pairDifferential_eq_sum_crossValue W hpq ha hb x u).trans
      (Finset.sum_congr rfl fun s _ => by rcases s with s | s <;> rfl)
  have hsum := coeff_sum_feynmanState_pairList (oM := P.orientation)
    (oN := P.boundaryOrientation) hV hG.deg_le (hG.feynmanStateConverges V) hr hchi K
    (testsLift W inA hp β hpq a b l)
  refine (congrArg (fun f : LaurentPolynomial ℂ => f.coeff e)
    (hsum.symm.trans (Eq.trans ?_ (coeff_sum_pairList_eq_master_testsContraction W inA hp β hpq a b
      hn hcme hV hhidden hβ hβ0 ha hb ha0 hb0 K l)))).trans rfl
  refine congrArg (PowerSeries.coeff K) (congrArg (_ * ·) (Finset.sum_congr rfl fun j _ => ?_))
  rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hc : ∀ z : ℤ, constantCoefficient ((z : ℝ) : ℂ) 0 = (z : StateRing) := fun z => by
    rw [constantCoefficient, hbarMonomial, LaurentPolynomial.T_zero, mul_one,
        Complex.ofReal_intCast,
      map_intCast, map_intCast]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [show ((-1 : ℝ) ^ pa s) = (((pa s : ℤ).negOnePow : ℤ) : ℝ) by
      rw [Int.cast_negOnePow_natCast], hc, show (-1 : ℝ) = ((-1 : ℤ) : ℝ) by simp, hc, Int.cast_neg,
    Int.cast_one, neg_one_mul, ← sub_eq_add_neg]

/-- **The variation along the differential of products is exact with test coordinates**, in the
window of the lists without dead coordinates. -/
theorem exists_primitive_testsVariation_pair :
    ∃ ξ : List ((withTests W inA hp β).variables ι).Point → StateRing,
      ξ ∈ formalFunctionals ((withTests W inA hp β).variables ι) StateRing ∧
        IsWordSymmetric (withTests W inA hp β) ξ ∧ HasDegree (-1) ξ ∧
        HasWindow (liveWindow W inA hp β V) ξ ∧
        ∀ l K e, seriesCoefficient K e
            (masterOperator V (withTests W inA hp β) P.boundaryOrientation ξ l +
            constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
              derivation (testsDifferential W inA hp β ι) ξ l) =
          (edgeVariation V (withTests W inA hp β) (pairDifferential hpq a b) K l).coeff e := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := testsContraction_properties W inA hp β hpq a b (V := V) hβ ha hb
  have hG : IsStokesGaugeData P (withTests W inA hp β) := isStokesGaugeData_withTests W hβ
  refine ⟨testsContraction W inA hp β hpq a b V, h₁, h₂, h₃,
    hasWindow_testsContraction W inA hp β hpq h₄, fun l K e => ?_⟩
  exact (hasDerivAt_testsState_pairDifferential W inA hp β hpq hn hcme hV hhidden hβ hβ0 ha hb ha0
    hb0 K e l).unique (hasDerivAt_edgeVariation rfl hG.smooth_eta hG.smooth_chi hG.smooth_chiDual
      (isSmoothOnTwoPoints_of_isSmoothForm (pairDifferential_smooth_closed hpq ha hb).1) K e l)

end QuantisationTheory.BVBFV
