/-
The perturbation of the boundary operator on regular functionals.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Plugging.CollapsedFields
import Canon.Lemmas.QuantisationTheory.BVBFV.Plugging.Substitution
import Canon.Lemmas.QuantisationTheory.BVBFV.ProductState
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.OperatorKernel
import Canon.Lemmas.FieldTheoryResults.BVBFV.PointFunctionals
import Canon.Lemmas.FieldTheoryResults.BVBFV.ResidualStates
import Canon.Lemmas.Manifold.Integral.ProductStokes

/-!
# Collapses keep regular functionals regular

A collapse evaluates a functional on the form of a face, which is a universal form times the
collapsed fields, followed by the other fields.  So if every order of a functional is a finite sum
of configuration integrals of the fields, so is every order of its image under a collapse.

## Main results

* `QuantisationTheory.BVBFV.splitSum_ofFn`: a sum over divisions of a list given entry by entry.
* `QuantisationTheory.BVBFV.isLogSum_collapseTerm`: **collapses keep regular
  functionals.**
-/

open Module Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

section Divisions

variable {k : ℕ} {W : GradedSpace.{0}} {R : Type*} [CommRing R]

/-- **A sum over the divisions of a list given entry by entry.** -/
theorem splitSum_ofFn (Φ : List W.Point → List W.Point → R) (v : Fin k → W.Point) :
    splitSum Φ (List.ofFn v) = ∑ T : Fin k → Bool,
      (((divisionExponent T fun a => W.degree (v a).1).negOnePow : ℤˣ) : ℤ) *
        Φ ((leftIndices T).map v) ((rightIndices T).map v) := by
  induction k generalizing Φ with
  | zero => simp [leftIndices, rightIndices, divisionExponent]
  | succ k ih =>
    have hdeg : ∀ T : Fin k → Bool,
        W.listDegree (((List.finRange k).filter T).map fun a => v a.succ) =
          ∑ b, if T b = true then W.degree (v b.succ).1 else 0 := by
      intro T
      simp only [GradedSpace.listDegree, List.map_map, Function.comp_def]
      rw [← List.sum_toFinset _ ((List.nodup_finRange k).filter _), List.toFinset_filter,
        List.toFinset_finRange, Finset.sum_filter]
    rw [List.ofFn_succ, splitSum_cons, ih, ih, ← (Fin.consEquiv fun _ => Bool).sum_comp,
      Fintype.sum_prod_type, Fintype.sum_bool]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun T _ => ?_)
      (Finset.sum_congr rfl fun T _ => ?_)
    · simp [divisionExponent, Fin.sum_univ_succ, leftIndices, rightIndices, List.finRange_succ,
        List.filter_map, Function.comp_def]
    · simp [divisionExponent, Fin.sum_univ_succ, leftIndices, rightIndices, List.finRange_succ,
        List.filter_map, Function.comp_def, koszulSign, hdeg, Int.negOnePow_add, Finset.mul_sum]
      ring_nf

end Divisions

/-- Multiples come out of the integral of forms of any degree. -/
theorem integral_smul_of_degree {n q : ℕ} {N : Type} [TopologicalSpace N] [T2Space N]
    [CompactSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    (oN : Manifold.Orientation (𝓡 n) N) (r : ℝ)
    (α : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ) :
    Manifold.integral (𝓡 n) oN (r • α) = r * Manifold.integral (𝓡 n) oN α := by
  by_cases h : q = finrank ℝ (EuclideanSpace ℝ (Fin n))
  · exact Manifold.integral_smul_top oN h r α
  · rw [Manifold.integral, Manifold.integral, dif_neg h, dif_neg h, mul_zero]

section Collapse

variable {n : ℕ} {P : PolarisedManifold n} {G : GaugeData n P.M P.N} {ι : Type}
  {V : Interaction n P.M ι} {oN : Manifold.Orientation (𝓡 n) P.N}
  (hn : n ≠ 0) (hincl : G.incl = P.incl) (heta : IsSmoothOnTwoPoints P G.eta)
  (hpart : IsClopen G.aPart)
  {F : List (G.variables ι).Point → LaurentSeries ℂ}
  (hF : F ∈ formalFunctionals (G.variables ι) (LaurentSeries ℂ))
  (hreg : ∀ (k : ℕ) (c : Fin k → WordKind ι) (e : ℤ),
    IsLogSum oN c (orderCoefficient F [] c e))

/-- The value of a collapse of an order with the constant `z` of order `ex`: a coefficient of
`F` on the inserted field or the integral of the form times one. -/
theorem coeff_collapsedEntry_orderPart (z : ℂ) (ex p e : ℤ) (j : ℕ) (inA : Bool) (J : List ι)
    {q : ℕ} (φ : (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ)
    (hφ : φ ∈ sideForms n P.N (bif inA then G.aPart else G.aPartᶜ) q)
    (T : List (G.variables ι).Point) :
    (PowerSeries.coeff j (constantCoefficient z ex *
      listKernelValue (collapsedEntry G oN inA J q φ) fun m => orderPart F p (m ++ T))).coeff e =
    if j = 0 ∧ e = ex + p then
      z * (if hJ : J ≠ [] then
        (F (⟨Sum.inr (inA, ⟨J, hJ⟩, q), (⟨φ, hφ⟩ :
          sideForms n P.N (bif inA then G.aPart else G.aPartᶜ) q)⟩ :: T)).coeff p
        else ((Manifold.integral (𝓡 n) oN φ : ℝ) : ℂ) * (F T).coeff p)
    else 0 := by
  unfold collapsedEntry
  by_cases hJ : J ≠ []
  · simp only [dif_pos hJ, dif_pos hφ, listKernelValue, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, orderPart, List.nil_append, List.cons_append, one_mul,
      constantCoefficient_mul, coeff_coeff_constantCoefficient]
  · simp only [dif_neg hJ]
    by_cases hq : q = n
    · simp only [if_pos hq, listKernelValue, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, orderPart, List.nil_append, constantCoefficient_mul, zero_add,
        coeff_coeff_constantCoefficient]
    · rw [if_neg hq, Manifold.integral, dif_neg fun h => hq (h.trans finrank_euclideanSpace_fin)]
      simp [listKernelValue]

variable {k a b : ℕ} (σ : Fin a ⊕ Fin b ≃ Fin k)
  (hl : StrictMono fun x => σ (Sum.inl x)) (hr : StrictMono fun y => σ (Sum.inr y))
  (c : Fin k → WordKind ι) {inA : Bool} (hside : ∀ x, (c (σ (Sum.inl x))).1 = inA)
  (one : ∀ x, KindForms n P.N G.aPart ((c (σ (Sum.inl x))).inDegree 0))
  (hone : ∀ x, ∀ y ∈ (bif inA then G.aPart else G.aPartᶜ), (one x).1 y =
    ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin n)) (Fin 0) 1)
  {k' : ℕ} {τ : Fin (k' + 1) → V.Monomial}
  {Pj : HalfEdge V G τ (variableList [] (fun x => (c (σ (Sum.inl x))).inDegree 0) one) →
    Option (HalfEdge V G τ (variableList [] (fun x => (c (σ (Sum.inl x))).inDegree 0) one))}
  (hPj : IsCollapsedGraph V G τ
    (variableList [] (fun x => (c (σ (Sum.inl x))).inDegree 0) one) inA Pj)

include hn hincl heta hpart hF hreg hl hr hone hPj

/-- **One collapse on given fields gives a regular functional**: the fields picked by the first
part of `σ` collapse along joins given on constant fields. -/
theorem isLogSum_collapse (p e : ℤ) (j : ℕ) :
    IsLogSum oN c fun q β =>
      ((((crossExponent σ
          (fun x => compositeDegree n (c (σ (Sum.inl x))).1 (c (σ (Sum.inl x))).2.1.length -
            (q (σ (Sum.inl x)) : ℤ))
          fun y => compositeDegree n (c (σ (Sum.inr y))).1 (c (σ (Sum.inr y))).2.1.length -
            (q (σ (Sum.inr y)) : ℤ)).negOnePow : ℤˣ) : ℤ) : ℂ) *
        (PowerSeries.coeff j (collapseScalar V G inA τ
            (variableList [] (fun x => (c (σ (Sum.inl x))).inDegree (q (σ (Sum.inl x))))
              fun x => β (σ (Sum.inl x)))
            (fieldsRelabel (fun x => c (σ (Sum.inl x))) hside V (fun _ => 0)
              (fun x => q (σ (Sum.inl x))) one (fun x => β (σ (Sum.inl x))) τ Pj) *
          listKernelValue (collapsedEntry G oN inA
            (externalWord V G τ
              (variableList [] (fun x => (c (σ (Sum.inl x))).inDegree (q (σ (Sum.inl x))))
                fun x => β (σ (Sum.inl x)))
              (fieldsRelabel (fun x => c (σ (Sum.inl x))) hside V (fun _ => 0)
                (fun x => q (σ (Sum.inl x))) one (fun x => β (σ (Sum.inl x))) τ Pj)) _
            (boundaryFaceForm V G
              (variableList [] (fun x => (c (σ (Sum.inl x))).inDegree (q (σ (Sum.inl x))))
                fun x => β (σ (Sum.inl x))) τ
              (fieldsRelabel (fun x => c (σ (Sum.inl x))) hside V (fun _ => 0)
                (fun x => q (σ (Sum.inl x))) one (fun x => β (σ (Sum.inl x))) τ Pj) oN inA))
            fun m => orderPart F p (m ++ variableList []
              (fun y => (c (σ (Sum.inr y))).inDegree (q (σ (Sum.inr y))))
                fun y => β (σ (Sum.inr y))))).coeff e := by
  classical
  set J := externalWord V G τ (variableList [] (fun x => (c (σ (Sum.inl x))).inDegree 0) one) Pj
  set d := boundaryFaceDegree V G (variableList [] (fun x => (c (σ (Sum.inl x))).inDegree 0) one) τ
    Pj
  set γ : (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin d]→L[ℝ] ℝ :=
    boundaryFaceForm V G (variableList [] (fun x => (c (σ (Sum.inl x))).inDegree 0) one) τ Pj oN
      inA
  have hon : ∀ (r : Fin a → ℕ)
      (δ : ∀ x, KindForms n P.N G.aPart ((c (σ (Sum.inl x))).inDegree (r x))),
      IsOnPart G inA (variableList [] (fun x => (c (σ (Sum.inl x))).inDegree (r x)) δ) := fun r δ =>
    isOnPart_variableList (fun x => c (σ (Sum.inl x))) hside r δ
  have hJ' : ∀ (r : Fin a → ℕ)
      (δ : ∀ x, KindForms n P.N G.aPart ((c (σ (Sum.inl x))).inDegree (r x))),
      externalWord V G τ (variableList [] (fun x => (c (σ (Sum.inl x))).inDegree (r x)) δ)
        (fieldsRelabel (fun x => c (σ (Sum.inl x))) hside V (fun _ => 0) r one δ τ Pj) = J :=
    fun r δ =>
    externalWord_joinsRelabel _ _ Pj
  have hjoin : ∀ (r : Fin a → ℕ)
      (δ : ∀ x, KindForms n P.N G.aPart ((c (σ (Sum.inl x))).inDegree (r x))),
      boundaryFaceForm V G (variableList [] (fun x => (c (σ (Sum.inl x))).inDegree (r x)) δ) τ
        (fieldsRelabel (fun x => c (σ (Sum.inl x))) hside V (fun _ => 0) r one δ τ Pj) oN inA ∈
      sideForms n P.N (bif inA then G.aPart else G.aPartᶜ) _ := fun r δ =>
    boundaryFaceForm_mem_sideForms hincl heta oN hpart (hon r δ)
      ((isCollapsedGraph_joinsRelabel _ _ Pj inA).2 hPj).1
  obtain ⟨cst, ex, hscal⟩ : ∃ cst ex, collapseScalar V G inA τ
        (variableList [] (fun x => (c (σ (Sum.inl x))).inDegree 0) one) Pj =
      constantCoefficient cst ex := ⟨_, _, rfl⟩
  -- every coefficient is one coefficient of `F` or zero
  suffices h : IsLogSum oN c fun q β =>
      ((((crossExponent σ
          (fun x => compositeDegree n (c (σ (Sum.inl x))).1 (c (σ (Sum.inl x))).2.1.length -
            (q (σ (Sum.inl x)) : ℤ))
          fun y => compositeDegree n (c (σ (Sum.inr y))).1 (c (σ (Sum.inr y))).2.1.length -
            (q (σ (Sum.inr y)) : ℤ)).negOnePow : ℤˣ) : ℤ) : ℂ) *
        (if hJ : J ≠ [] then
          (F (⟨Sum.inr (inA, ⟨J, hJ⟩, _), (⟨_, hjoin (fun x => q (σ (Sum.inl x)))
              fun x => β (σ (Sum.inl x))⟩ : sideForms n P.N _ _)⟩ :: variableList []
              (fun y => (c (σ (Sum.inr y))).inDegree (q (σ (Sum.inr y))))
                fun y => β (σ (Sum.inr y)))).coeff p
          else ((Manifold.integral (𝓡 n) oN (boundaryFaceForm V G
              (variableList [] (fun x => (c (σ (Sum.inl x))).inDegree (q (σ (Sum.inl x))))
                fun x => β (σ (Sum.inl x))) τ
              (fieldsRelabel (fun x => c (σ (Sum.inl x))) hside V (fun _ => 0)
                (fun x => q (σ (Sum.inl x))) one
                (fun x => β (σ (Sum.inl x))) τ Pj) oN inA) : ℝ) : ℂ) *
            (F (variableList [] (fun y => (c (σ (Sum.inr y))).inDegree (q (σ (Sum.inr y))))
              fun y => β (σ (Sum.inr y)))).coeff p) by
    convert h.const_mul (if j = 0 ∧ e = ex + p then cst else 0) using 1
    funext q β
    erw [collapseScalar_joinsRelabel, hscal, hJ' _ _,
      coeff_collapsedEntry_orderPart cst ex p e j inA J _ (hjoin _ _)]
    split_ifs <;> first | (ring1) | (simp only [mul_zero, zero_mul]) | (ring_nf; rfl)
  by_cases hR : k' * (n + 1) +
      boundaryCount G (variableList [] (fun x => (c (σ (Sum.inl x))).inDegree 0) one) * n ≤
        internalDegree V G τ (variableList [] (fun x => (c (σ (Sum.inl x))).inDegree 0) one) Pj
  swap
  · -- too few vectors: the form of the face is zero
    convert isLogSum_zero oN c using 1
    funext q β
    have hzero : boundaryFaceForm V G (variableList [] (fun x => (c (σ (Sum.inl x))).inDegree
          (q (σ (Sum.inl x)))) fun x => β (σ (Sum.inl x))) τ
        (fieldsRelabel (fun x => c (σ (Sum.inl x))) hside V (fun _ => 0)
                (fun x => q (σ (Sum.inl x))) one
          (fun x => β (σ (Sum.inl x))) τ Pj) oN inA = 0 := by
      funext y
      refine (boundaryFaceForm_fields hincl heta oN (fun x => c (σ (Sum.inl x))) hside one hone hPj
        _ _ y).trans ?_
      refine smul_eq_zero_of_right _ (ContinuousAlternatingMap.ext fun u => ?_)
      rw [wedgeForm_apply]
      refine (congrArg (fun g => wedgeValue ((⟨d, g⟩ : HomForm _) :: _) u)
        (show γ y = 0 from if_neg fun h => hR h.2)).trans ?_
      exact wedgeValue_eq_zero_of_mem List.mem_cons_self u
    refine mul_eq_zero_of_right _ ?_
    split_ifs with hJ
    · refine Eq.trans (congrArg (fun z => (F (z :: _)).coeff p) (congrArg (Sigma.mk _)
        (Subtype.ext hzero : (⟨_, hjoin (fun x => q (σ (Sum.inl x)))
          fun x => β (σ (Sum.inl x))⟩ : sideForms n P.N _ _) = 0))) ?_
      have h0 := ResidualStates.map_zero_vector hF [] (variableList []
        (fun y => (c (σ (Sum.inr y))).inDegree (q (σ (Sum.inr y)))) fun y => β (σ (Sum.inr y)))
          (Sum.inr (inA, ⟨J, hJ⟩, boundaryFaceDegree V G (variableList []
            (fun x => (c (σ (Sum.inl x))).inDegree (q (σ (Sum.inl x))))
              fun x => β (σ (Sum.inl x))) τ
            (fieldsRelabel (fun x => c (σ (Sum.inl x))) hside V (fun _ => 0)
                (fun x => q (σ (Sum.inl x))) one
              (fun x => β (σ (Sum.inl x))) τ Pj)))
      exact (congrArg (fun z : LaurentSeries ℂ => z.coeff p) h0).trans rfl
    · rw [hzero, ← zero_smul ℝ (0 : (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin _]→L[ℝ] ℝ),
        integral_smul_of_degree]
      simp
  have hdeg := fun q β => boundaryFaceDegree_fields (fun x => c (σ (Sum.inl x))) hside one hR q β
  have hform := fun q β =>
    boundaryFaceForm_fields hincl heta oN (fun x => c (σ (Sum.inl x))) hside one hone hPj q β
  have hγ : γ ∈ sideForms n P.N (bif inA then G.aPart else G.aPartᶜ) d :=
    boundaryFaceForm_mem_sideForms hincl heta oN hpart (hon _ one) hPj.1
  set sgn : (Fin k → ℕ) → ℝ := fun q => signValue (fieldExponent (List.ofFn fun x =>
    (q (σ (Sum.inl x)), compositeDegree n (c (σ (Sum.inl x))).1 (c (σ (Sum.inl x))).2.1.length -
      (q (σ (Sum.inl x)) : ℤ))) + ((∑ x, q (σ (Sum.inl x)) : ℕ) : ℤ) * d).negOnePow
  by_cases hJ : J = []
  · -- the empty word: the integral of the form times the value on the other fields
    have h1 := isLogSum_collapsedPoint (oN := oN) (aPart := G.aPart)
      (fun x => c (σ (Sum.inl x))) hγ.1
    convert isLogSum_block_mul (Nat.one_le_iff_ne_zero.2 hn) σ hl hr c h1
      (hreg b (fun y => c (σ (Sum.inr y))) p) using 1
    funext q β
    rw [dif_neg (not_not.2 hJ)]
    have hint : ∀ {q'} (_ : q' = d + ∑ x, q (σ (Sum.inl x)))
        (φ : (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin q']→L[ℝ] ℝ),
        (∀ y, (show EuclideanSpace ℝ (Fin n) [⋀^Fin q']→L[ℝ] ℝ from φ y) = sgn q • wedgeForm q'
          ((⟨d, γ y⟩ : HomForm (EuclideanSpace ℝ (Fin n))) :: List.ofFn fun x =>
            (⟨q (σ (Sum.inl x)), (β (σ (Sum.inl x))).1 y⟩ :
              HomForm (EuclideanSpace ℝ (Fin n))))) →
        Manifold.integral (𝓡 n) oN φ = sgn q * Manifold.integral (𝓡 n) oN
          (fun y => show TangentSpace (𝓡 n) y [⋀^Fin (d + ∑ x, q (σ (Sum.inl x)))]→L[ℝ] ℝ from
            wedgeForm _ ((⟨d, γ y⟩ : HomForm (EuclideanSpace ℝ (Fin n))) :: List.ofFn fun x =>
              (⟨q (σ (Sum.inl x)), (β (σ (Sum.inl x))).1 y⟩ :
                HomForm (EuclideanSpace ℝ (Fin n))))) := by
      intro q' hq φ hφ
      subst hq
      rw [show φ = sgn q • fun y => show TangentSpace (𝓡 n) y
          [⋀^Fin (d + ∑ x, q (σ (Sum.inl x)))]→L[ℝ] ℝ from
        wedgeForm (d + ∑ x, q (σ (Sum.inl x)))
          ((⟨d, γ y⟩ : HomForm (EuclideanSpace ℝ (Fin n))) :: List.ofFn fun x =>
            (⟨q (σ (Sum.inl x)), (β (σ (Sum.inl x))).1 y⟩ :
              HomForm (EuclideanSpace ℝ (Fin n)))) from funext fun y => hφ y,
        integral_smul_of_degree]
    rw [hint (hdeg _ _) _ (hform _ _)]
    simp only [sgn, signValue, Complex.ofReal_mul, Complex.ofReal_intCast, orderCoefficient]
  -- a word: the form stands in the place of a field
  let c₀ : WordKind ι := (inA, ⟨J, hJ⟩)
  have he : ∀ (q : Fin k → ℕ) (β : ∀ i, KindForms n P.N G.aPart ((c i).inDegree (q i))),
      ∃ α : KindForms n P.N G.aPart (c₀.inDegree (d + ∑ x, q (σ (Sum.inl x)))),
        (∀ y, α.1 y = wedgeForm (d + ∑ x, q (σ (Sum.inl x)))
          ((⟨d, γ y⟩ : HomForm (EuclideanSpace ℝ (Fin n))) :: List.ofFn fun x =>
            (⟨q (σ (Sum.inl x)), (β (σ (Sum.inl x))).1 y⟩ :
              HomForm (EuclideanSpace ℝ (Fin n))))) ∧
        (⟨Sum.inr (inA, ⟨J, hJ⟩, _), (⟨_, hjoin (fun x => q (σ (Sum.inl x)))
            fun x => β (σ (Sum.inl x))⟩ : sideForms n P.N _ _)⟩ : (G.variables ι).Point) =
          ⟨Sum.inr (c₀.inDegree (d + ∑ x, q (σ (Sum.inl x)))), sgn q • α⟩ := by
    intro q β
    have key : ∀ {q'} (_ : q' = d + ∑ x, q (σ (Sum.inl x)))
        (φ : (y : P.N) → TangentSpace (𝓡 n) y [⋀^Fin q']→L[ℝ] ℝ)
        (hφ : φ ∈ sideForms n P.N (bif inA then G.aPart else G.aPartᶜ) q'),
        (∀ y, (show EuclideanSpace ℝ (Fin n) [⋀^Fin q']→L[ℝ] ℝ from φ y) = sgn q • wedgeForm q'
          ((⟨d, γ y⟩ : HomForm (EuclideanSpace ℝ (Fin n))) :: List.ofFn fun x =>
            (⟨q (σ (Sum.inl x)), (β (σ (Sum.inl x))).1 y⟩ :
              HomForm (EuclideanSpace ℝ (Fin n))))) →
        ∃ α : KindForms n P.N G.aPart (c₀.inDegree (d + ∑ x, q (σ (Sum.inl x)))),
          (∀ y, α.1 y = wedgeForm (d + ∑ x, q (σ (Sum.inl x)))
            ((⟨d, γ y⟩ : HomForm (EuclideanSpace ℝ (Fin n))) :: List.ofFn fun x =>
              (⟨q (σ (Sum.inl x)), (β (σ (Sum.inl x))).1 y⟩ :
                HomForm (EuclideanSpace ℝ (Fin n))))) ∧
          (⟨Sum.inr (inA, ⟨J, hJ⟩, q'), (⟨φ, hφ⟩ : sideForms n P.N _ q')⟩ :
              (G.variables ι).Point) =
            ⟨Sum.inr (c₀.inDegree (d + ∑ x, q (σ (Sum.inl x)))), sgn q • α⟩ := by
      intro q' hq φ hφ hval
      subst hq
      have hsq : sgn q * sgn q = 1 := signValue_mul_self _
      refine ⟨⟨sgn q • φ, Submodule.smul_mem _ _ hφ⟩, fun y => ?_, ?_⟩
      · refine (congrArg (sgn q • ·) (hval y)).trans ?_
        erw [smul_smul, hsq, one_smul]
      · refine congrArg (Sigma.mk _) (Subtype.ext (funext fun y => ?_))
        show φ y = sgn q • sgn q • φ y
        rw [smul_smul, hsq, one_smul]
    exact key (hdeg _ _) _ (hjoin _ _) (hform _ _)
  choose α hα hpoint using he
  convert isLogSum_substitution σ hl hr c c₀ hγ.1
    (hreg (b + 1) (Fin.cons c₀ fun y => c (σ (Sum.inr y))) p) α hα using 1
  funext q β
  rw [dif_pos hJ, hpoint q β]
  have hsmul : F (⟨Sum.inr (c₀.inDegree (d + ∑ x, q (σ (Sum.inl x)))), sgn q • α q β⟩ ::
        variableList [] (fun y => (c (σ (Sum.inr y))).inDegree (q (σ (Sum.inr y))))
          fun y => β (σ (Sum.inr y))) =
      algebraMap ℝ (LaurentSeries ℂ) (sgn q) *
        F (⟨Sum.inr (c₀.inDegree (d + ∑ x, q (σ (Sum.inl x)))), α q β⟩ ::
          variableList [] (fun y => (c (σ (Sum.inr y))).inDegree (q (σ (Sum.inr y))))
            fun y => β (σ (Sum.inr y))) :=
    (hF.2.1 [] _ (Sum.inr (c₀.inDegree (d + ∑ x, q (σ (Sum.inl x))))) (sgn q) (α q β)).trans
      (Algebra.smul_def _ _)
  have hΨ : orderCoefficient F [] (Fin.cons c₀ fun y => c (σ (Sum.inr y))) p
      (Fin.cons (d + ∑ x, q (σ (Sum.inl x))) fun y => q (σ (Sum.inr y)))
      (Fin.cases (α q β) fun y => β (σ (Sum.inr y))) =
      (F (⟨Sum.inr (c₀.inDegree (d + ∑ x, q (σ (Sum.inl x)))), α q β⟩ ::
        variableList [] (fun y => (c (σ (Sum.inr y))).inDegree (q (σ (Sum.inr y))))
          fun y => β (σ (Sum.inr y)))).coeff p := by
    simp only [orderCoefficient, variableList, List.map_nil, List.nil_append, List.ofFn_succ]
    rfl
  rw [hsmul, PointFunctional.coeff_algebraMap_mul, hΨ]
  simp only [sgn, signValue, add_assoc, Int.negOnePow_add, Units.val_mul,
    Int.cast_mul]
  push_cast
  ring

end Collapse

section Operator

variable {n : ℕ} {P : PolarisedManifold n} {G : GaugeData n P.M P.N} {ι : Type}
  {V : Interaction n P.M ι} {oN : Manifold.Orientation (𝓡 n) P.N}

open Classical in
/-- **Collapses keep regular functionals regular**: every coefficient of a collapse of an order of
a regular functional is a regular functional of the fields. -/
theorem isLogSum_collapseTerm [Fintype ι]
    (hn : n ≠ 0) (hincl : G.incl = P.incl) (heta : IsSmoothOnTwoPoints P G.eta)
    (hpart : IsClopen G.aPart)
    {F : List (G.variables ι).Point → LaurentSeries ℂ}
    (hF : F ∈ formalFunctionals (G.variables ι) (LaurentSeries ℂ))
    (hreg : ∀ (k : ℕ) (c : Fin k → WordKind ι) (e : ℤ),
      IsLogSum oN c (orderCoefficient F [] c e))
    (k' : ℕ) (p e : ℤ) (j : ℕ) {k : ℕ} (c : Fin k → WordKind ι) :
    IsLogSum oN c fun q β =>
      (PowerSeries.coeff j (collapseTerm V G oN k' (orderPart F p)
        (variableList [] (fun i => (c i).inDegree (q i)) β))).coeff e := by
  let one : ∀ i, KindForms n P.N G.aPart ((c i).inDegree 0) := fun i =>
    ⟨fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 n) y) (Fin 0)
        ((bif (c i).1 then G.aPart else G.aPartᶜ).indicator (fun _ => (1 : ℝ)) y),
      isSmoothForm_indicator (by cases (c i).1; exacts [hpart.compl, hpart]), fun y hy => by
        ext u
        exact Set.indicator_of_notMem hy fun _ => (1 : ℝ)⟩
  have hmap : ∀ {α : Type} (L : List (Fin k)) (v : Fin k → α),
      L.map v = List.ofFn fun i => v (L.get i) := fun L v => by
    conv_lhs => rw [← List.ofFn_get L]
    rw [List.map_ofFn]
    rfl
  have key : ∀ (q : Fin k → ℕ) (β : ∀ i, KindForms n P.N G.aPart ((c i).inDegree (q i))),
      (PowerSeries.coeff j (collapseTerm V G oN k' (orderPart F p)
        (variableList [] (fun i => (c i).inDegree (q i)) β))).coeff e =
      ∑ T : Fin k → Bool, ∑ inA : Bool,
        if hside : ∀ x, (c (splitBlocks T (Sum.inl x))).1 = inA then
          ∑ τ : Fin (k' + 1) → V.Monomial,
            ∑ Pj ∈ Finset.univ.filter (IsCollapsedGraph V G τ
              (variableList [] (fun x => (c (splitBlocks T (Sum.inl x))).inDegree 0)
                fun x => one (splitBlocks T (Sum.inl x))) inA),
      ((((crossExponent (splitBlocks T)
          (fun x => compositeDegree n (c (splitBlocks T (Sum.inl x))).1
            (c (splitBlocks T (Sum.inl x))).2.1.length - (q (splitBlocks T (Sum.inl x)) : ℤ))
          fun y => compositeDegree n (c (splitBlocks T (Sum.inr y))).1
            (c (splitBlocks T (Sum.inr y))).2.1.length -
              (q (splitBlocks T (Sum.inr y)) : ℤ)).negOnePow : ℤˣ) : ℤ) : ℂ) *
        (PowerSeries.coeff j (collapseScalar V G inA τ
            (variableList [] (fun x => (c (splitBlocks T (Sum.inl x))).inDegree
              (q (splitBlocks T (Sum.inl x)))) fun x => β (splitBlocks T (Sum.inl x)))
            (fieldsRelabel (fun x => c (splitBlocks T (Sum.inl x))) hside V (fun _ => 0)
              (fun x => q (splitBlocks T (Sum.inl x))) (fun x => one (splitBlocks T (Sum.inl x)))
              (fun x => β (splitBlocks T (Sum.inl x))) τ Pj) *
          listKernelValue (collapsedEntry G oN inA
            (externalWord V G τ
              (variableList [] (fun x => (c (splitBlocks T (Sum.inl x))).inDegree
                (q (splitBlocks T (Sum.inl x)))) fun x => β (splitBlocks T (Sum.inl x)))
              (fieldsRelabel (fun x => c (splitBlocks T (Sum.inl x))) hside V (fun _ => 0)
                (fun x => q (splitBlocks T (Sum.inl x))) (fun x => one (splitBlocks T (Sum.inl x)))
                (fun x => β (splitBlocks T (Sum.inl x))) τ Pj)) _
            (boundaryFaceForm V G
              (variableList [] (fun x => (c (splitBlocks T (Sum.inl x))).inDegree
                (q (splitBlocks T (Sum.inl x)))) fun x => β (splitBlocks T (Sum.inl x))) τ
              (fieldsRelabel (fun x => c (splitBlocks T (Sum.inl x))) hside V (fun _ => 0)
                (fun x => q (splitBlocks T (Sum.inl x))) (fun x => one (splitBlocks T (Sum.inl x)))
                (fun x => β (splitBlocks T (Sum.inl x))) τ Pj) oN inA))
            fun m => orderPart F p (m ++ variableList []
              (fun y => (c (splitBlocks T (Sum.inr y))).inDegree (q (splitBlocks T (Sum.inr y))))
                fun y => β (splitBlocks T (Sum.inr y))))).coeff e
        else 0 := by
    intro q β
    have hsplit := collapseTerm_eq_splitSum V G hn oN k' (orderPart F p)
      (variableList [] (fun i => (c i).inDegree (q i)) β)
    rw [hsplit]
    erw [splitSum_ofFn]
    rw [map_sum, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [divisionExponent_eq_crossExponent, ← zsmul_eq_mul, map_zsmul, AddMonoidAlgebra.coeff_smul,
      map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.smul_apply, Finset.sum_apply', Finset.smul_sum,
      hmap, hmap]
    refine Finset.sum_congr rfl fun inA _ => ?_
    by_cases hside : ∀ x, (c (splitBlocks T (Sum.inl x))).1 = inA
    · rw [dif_pos hside]
      erw [if_pos (isOnPart_variableList (fun x => c (splitBlocks T (Sum.inl x))) hside
        (fun x => q (splitBlocks T (Sum.inl x))) fun x => β (splitBlocks T (Sum.inl x)))]
      rw [map_sum, AddMonoidAlgebra.coeff_sum, Finset.sum_apply', Finset.smul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [map_sum, AddMonoidAlgebra.coeff_sum, Finset.sum_apply', Finset.smul_sum]
      symm
      refine Finset.sum_equiv (fieldsRelabel (fun x => c (splitBlocks T (Sum.inl x))) hside V
        (fun _ => 0) (fun x => q (splitBlocks T (Sum.inl x)))
        (fun x => one (splitBlocks T (Sum.inl x))) (fun x => β (splitBlocks T (Sum.inl x))) τ)
        (fun Pj => ?_) fun Pj _ => (zsmul_eq_mul _ _).symm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (isCollapsedGraph_joinsRelabel _ _ Pj inA).symm
    · rw [dif_neg hside]
      erw [if_neg fun h => hside fun x => by
        obtain ⟨J, hJ⟩ := h _ (List.mem_ofFn.2 ⟨x, rfl⟩)
        exact (Prod.ext_iff.1 (Option.some.inj hJ)).1]
      simp
  simp only [key]
  refine isLogSum_finsetSum _ fun T _ => isLogSum_finsetSum _ fun inA _ => ?_
  by_cases hside : ∀ x, (c (splitBlocks T (Sum.inl x))).1 = inA
  · simp only [dif_pos hside]
    refine isLogSum_finsetSum _ fun τ _ => isLogSum_finsetSum _ fun Pj hPj =>
      isLogSum_collapse hn hincl heta hpart hF hreg (splitBlocks T)
        (strictMono_splitBlocks_inl T) (strictMono_splitBlocks_inr T) c hside
        (fun x => one (splitBlocks T (Sum.inl x))) (fun x y hy => ?_)
        (Finset.mem_filter.1 hPj).2 p e j
    show ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) _ = _
    rw [hside x, Set.indicator_of_mem hy]
    rfl
  · simp only [dif_neg hside]
    exact isLogSum_zero oN c

end Operator

end QuantisationTheory.BVBFV

end
