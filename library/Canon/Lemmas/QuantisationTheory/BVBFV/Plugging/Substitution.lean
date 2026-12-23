/-
A product of fields with a form put in the place of one field of a regular functional.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Plugging.FaceForm
import Canon.Lemmas.QuantisationTheory.BVBFV.Plugging.Placed
import Canon.Lemmas.FieldTheory.BVBFV.Faces.SmoothWedge
import Canon.Lemmas.FieldTheory.BVBFV.State.BlockWedge
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Weights
import Canon.Lemmas.FieldTheoryResults.BVBFV.WordValue

/-!
# Substituting a product for a field

A regular functional evaluated on the product of a given form with some of the fields, in the
place of one field, and on the other fields is regular, with the sign of the collapse.

## Main results

* `QuantisationTheory.BVBFV.isLogSum_substitution`: **the substituted functional is
  regular.**
* `QuantisationTheory.BVBFV.isLogSum_collapsedPoint`: so is the integral of the product.
-/

open Module Function
open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

/-- The identity of the signs of a substitution, modulo two. -/
theorem sum_substitution_parity {k a b : ℕ} (σ : Fin a ⊕ Fin b ≃ Fin k)
    (hl : StrictMono fun x => σ (Sum.inl x)) (hr : StrictMono fun y => σ (Sum.inr y))
    (D q : Fin k → ZMod 2) (D₀ A d : ZMod 2) :
    (∑ x, ∑ y, if σ (Sum.inr y) < σ (Sum.inl x) then
        (D (σ (Sum.inl x)) + q (σ (Sum.inl x))) * (D (σ (Sum.inr y)) + q (σ (Sum.inr y))) else 0) +
      (∑ x, ∑ x', if x < x' then
        q (σ (Sum.inl x)) * (D (σ (Sum.inl x')) + q (σ (Sum.inl x'))) else 0) +
      (∑ x, q (σ (Sum.inl x))) * d +
      ((D₀ + (d + ∑ x, q (σ (Sum.inl x)))) * A +
        ∑ y, (D (σ (Sum.inr y)) + q (σ (Sum.inr y))) *
          (A + ((d + ∑ x, q (σ (Sum.inl x))) +
            ∑ y', if y' < y then q (σ (Sum.inr y')) else 0))) =
    (∑ x, ∑ y, if σ (Sum.inr y) < σ (Sum.inl x) then
        D (σ (Sum.inl x)) * D (σ (Sum.inr y)) else 0) +
      (D₀ + d) * A + (∑ x, D (σ (Sum.inl x))) * (A + d) +
      ((∑ i, (D i + q i) * (A + d + ∑ j, if j < i then q j else 0)) +
        ((∑ x, q (σ (Sum.inl x)) * (d + ∑ y, if σ (Sum.inr y) < σ (Sum.inl x) then
          q (σ (Sum.inr y)) else 0)) + (∑ x, q (σ (Sum.inl x))) * d)) := by
  have hlt : ∀ x y, (σ (Sum.inl x) < σ (Sum.inr y)) ↔ ¬σ (Sum.inr y) < σ (Sum.inl x) := fun x y =>
    ⟨fun h => h.not_gt, fun h => (not_lt.1 h).lt_of_ne fun e => Sum.inl_ne_inr (σ.injective e)⟩
  have hnot : ∀ (x : Fin a) (y : Fin b) (v : ZMod 2),
      (if σ (Sum.inl x) < σ (Sum.inr y) then v else 0) =
        v + if σ (Sum.inr y) < σ (Sum.inl x) then v else 0 := fun x y v => by
    rw [if_congr (hlt x y) rfl rfl]
    by_cases h : σ (Sum.inr y) < σ (Sum.inl x) <;> simp [h, CharTwo.add_self_eq_zero]
  have hJ : (∑ i, (D i + q i) * ∑ j, if j < i then q j else 0) =
      (∑ x, ∑ x', if x < x' then
        q (σ (Sum.inl x)) * (D (σ (Sum.inl x')) + q (σ (Sum.inl x'))) else 0) +
      (∑ x, ∑ y, if σ (Sum.inr y) < σ (Sum.inl x) then
        (D (σ (Sum.inl x)) + q (σ (Sum.inl x))) * q (σ (Sum.inr y)) else 0) +
      ((∑ y, (D (σ (Sum.inr y)) + q (σ (Sum.inr y)))) * (∑ x, q (σ (Sum.inl x))) +
        ∑ x, ∑ y, if σ (Sum.inr y) < σ (Sum.inl x) then
          q (σ (Sum.inl x)) * (D (σ (Sum.inr y)) + q (σ (Sum.inr y))) else 0) +
      ∑ y, (D (σ (Sum.inr y)) + q (σ (Sum.inr y))) *
        ∑ y', if y' < y then q (σ (Sum.inr y')) else 0 := by
    have hin : ∀ i, (∑ j, if j < i then q j else 0) =
        (∑ x, if σ (Sum.inl x) < i then q (σ (Sum.inl x)) else 0) +
          ∑ y, if σ (Sum.inr y) < i then q (σ (Sum.inr y)) else 0 := fun i => by
      rw [← σ.sum_comp, Fintype.sum_sum_type]
    rw [← σ.sum_comp, Fintype.sum_sum_type]
    simp only [hin, hl.lt_iff_lt, hr.lt_iff_lt, hnot, Finset.sum_add_distrib]
    simp only [mul_add (D _ + q _)]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← add_assoc]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_)
      (congrArg₂ (· + ·) ?_ ?_)) rfl
    · simp only [Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => by rw [mul_comm]
    · simp only [Finset.mul_sum, mul_ite, mul_zero]
    · rw [← Finset.sum_add_distrib, Finset.sum_mul]
    · simp only [Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [mul_comm]
  have hC : ∀ (u v : Fin k → ZMod 2), (∑ x, ∑ y, if σ (Sum.inr y) < σ (Sum.inl x) then
        u (σ (Sum.inl x)) * v (σ (Sum.inr y)) else 0) =
      ∑ x, u (σ (Sum.inl x)) * ∑ y, if σ (Sum.inr y) < σ (Sum.inl x) then
        v (σ (Sum.inr y)) else 0 := fun u v => by
    simp [Finset.mul_sum]
  have e₁ : (∑ i, (D i + q i) * (A + d + ∑ j, if j < i then q j else 0)) =
      ((∑ x, (D (σ (Sum.inl x)) + q (σ (Sum.inl x)))) +
        ∑ y, (D (σ (Sum.inr y)) + q (σ (Sum.inr y)))) * (A + d) +
      ∑ i, (D i + q i) * ∑ j, if j < i then q j else 0 := by
    rw [← Fintype.sum_sum_type (fun z => D (σ z) + q (σ z)), σ.sum_comp (fun i => D i + q i),
      Finset.sum_mul, ← Finset.sum_add_distrib]
    simp only [mul_add]
  have e₂ : (∑ y, (D (σ (Sum.inr y)) + q (σ (Sum.inr y))) *
      (A + ((d + ∑ x, q (σ (Sum.inl x))) + ∑ y', if y' < y then q (σ (Sum.inr y')) else 0))) =
      (∑ y, (D (σ (Sum.inr y)) + q (σ (Sum.inr y)))) * (A + (d + ∑ x, q (σ (Sum.inl x)))) +
      ∑ y, (D (σ (Sum.inr y)) + q (σ (Sum.inr y))) *
        ∑ y', if y' < y then q (σ (Sum.inr y')) else 0 := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    simp only [mul_add]
    exact Finset.sum_congr rfl fun y _ => by ring
  have e₃ : (∑ x, q (σ (Sum.inl x)) * (d + ∑ y, if σ (Sum.inr y) < σ (Sum.inl x) then
      q (σ (Sum.inr y)) else 0)) = (∑ x, q (σ (Sum.inl x))) * d +
        ∑ x, ∑ y, if σ (Sum.inr y) < σ (Sum.inl x) then
          q (σ (Sum.inl x)) * q (σ (Sum.inr y)) else 0 := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, hC]
  have e₄ : ∀ (x : Fin a) (y : Fin b), (if σ (Sum.inr y) < σ (Sum.inl x) then
        (D (σ (Sum.inl x)) + q (σ (Sum.inl x))) * (D (σ (Sum.inr y)) + q (σ (Sum.inr y))) else 0) =
      (if σ (Sum.inr y) < σ (Sum.inl x) then D (σ (Sum.inl x)) * D (σ (Sum.inr y)) else 0) +
      (if σ (Sum.inr y) < σ (Sum.inl x) then
        (D (σ (Sum.inl x)) + q (σ (Sum.inl x))) * q (σ (Sum.inr y)) else 0) +
      (if σ (Sum.inr y) < σ (Sum.inl x) then
        q (σ (Sum.inl x)) * (D (σ (Sum.inr y)) + q (σ (Sum.inr y))) else 0) +
      (if σ (Sum.inr y) < σ (Sum.inl x) then q (σ (Sum.inl x)) * q (σ (Sum.inr y)) else 0) := by
    intro x y
    split_ifs
    · linear_combination (-(q (σ (Sum.inl x)) * q (σ (Sum.inr y)))) *
        (CharTwo.two_eq_zero : (2 : ZMod 2) = 0)
    · simp
  rw [e₁, e₂, e₃, hJ]
  simp only [e₄, Finset.sum_add_distrib]
  linear_combination (-(∑ x, q (σ (Sum.inl x))) * d - d * (∑ x, D (σ (Sum.inl x))) -
    A * ∑ x, D (σ (Sum.inl x))) * (CharTwo.two_eq_zero : (2 : ZMod 2) = 0)

/-- A product packed as one factor is the product. -/
theorem wedgeValue_wedgeForm_cons {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (l r : List (HomForm V)) {M : ℕ} (hM : degreeSum l = M) {K : ℕ} (w : Fin K → V) :
    wedgeValue (⟨M, wedgeForm M l⟩ :: r) w = wedgeValue (l ++ r) w := by
  by_cases h : M + degreeSum r = K
  · subst h
    rw [wedgeValue_cons_wedgeForm _ r rfl rfl, ← wedgeForm_apply (l := l ++ r),
      wedgeForm_append l r hM rfl]
    rfl
  · rw [wedgeValue_of_degreeSum_ne (l := ⟨M, wedgeForm M l⟩ :: r) h,
      wedgeValue_of_degreeSum_ne (by rwa [degreeSum_append, hM])]

/-- Finite lists of regular functionals have regular sums. -/
theorem isLogSum_listSum {n k : ℕ} {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] [T2Space N]
    [CompactSpace N] {ι : Type} {aPart : Set N} {oN : Manifold.Orientation (𝓡 n) N}
    {c : Fin k → WordKind ι} {α : Type*} (L : List α) (Φ : α → FieldFunction n N aPart c)
    (h : ∀ x ∈ L, IsLogSum oN c (Φ x)) :
    IsLogSum oN c fun q β => (L.map fun x => Φ x q β).sum := by
  induction L with
  | nil => simpa using isLogSum_zero oN c
  | cons x L ih =>
    simpa using (h x List.mem_cons_self).add (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

variable {n k a b : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {ι : Type} {aPart : Set N}
  {oN : Manifold.Orientation (𝓡 n) N}

/-- **A product with a given form put in the place of the first field of a regular functional
gives a regular functional**: `γ₀` times the fields on the first part stands at the point of the
first field, with the sign of the division, of the fields among themselves and of `γ₀`. -/
theorem isLogSum_substitution (σ : Fin a ⊕ Fin b ≃ Fin k)
    (hl : StrictMono fun x => σ (Sum.inl x)) (hr : StrictMono fun y => σ (Sum.inr y))
    (c : Fin k → WordKind ι) (c₀ : WordKind ι) {d : ℕ}
    {γ₀ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin d]→L[ℝ] ℝ} (hγ₀ : Manifold.IsSmoothForm (𝓡 n) γ₀)
    {Ψ : FieldFunction n N aPart (Fin.cons c₀ (fun y => c (σ (Sum.inr y))) : Fin (b + 1) → _)}
    (hΨ : IsLogSum oN _ Ψ)
    (e : ∀ q : Fin k → ℕ, (∀ i, KindForms n N aPart ((c i).inDegree (q i))) →
      KindForms n N aPart (c₀.inDegree (d + ∑ x, q (σ (Sum.inl x)))))
    (he : ∀ q β y, (e q β).1 y = wedgeForm (d + ∑ x, q (σ (Sum.inl x)))
      ((⟨d, γ₀ y⟩ : HomForm (EuclideanSpace ℝ (Fin n))) ::
        List.ofFn fun x => (⟨q (σ (Sum.inl x)), (β (σ (Sum.inl x))).1 y⟩ :
          HomForm (EuclideanSpace ℝ (Fin n))))) :
    IsLogSum oN c fun q β =>
      ((((crossExponent σ
            (fun x => compositeDegree n (c (σ (Sum.inl x))).1 (c (σ (Sum.inl x))).2.1.length -
              (q (σ (Sum.inl x)) : ℤ))
            (fun y => compositeDegree n (c (σ (Sum.inr y))).1 (c (σ (Sum.inr y))).2.1.length -
              (q (σ (Sum.inr y)) : ℤ)) +
          fieldExponent (List.ofFn fun x => (q (σ (Sum.inl x)),
            compositeDegree n (c (σ (Sum.inl x))).1 (c (σ (Sum.inl x))).2.1.length -
              (q (σ (Sum.inl x)) : ℤ))) +
          ((∑ x, q (σ (Sum.inl x)) : ℕ) : ℤ) * d).negOnePow : ℤˣ) : ℤ) : ℂ) *
        Ψ (Fin.cons (d + ∑ x, q (σ (Sum.inl x))) fun y => q (σ (Sum.inr y)))
          (Fin.cases (e q β) fun y => β (σ (Sum.inr y))) := by
  obtain ⟨ts, hts, hv⟩ := hΨ
  let D : Fin k → ℤ := fun i => compositeDegree n (c i).1 (c i).2.1.length
  let D₀ : ℤ := compositeDegree n c₀.1 c₀.2.1.length
  let A : CornerTerm n N (b + 1) → ℤ := fun t => (t.points * n + t.degree : ℕ)
  let C : CornerTerm n N (b + 1) → ℤ := fun t =>
    crossExponent σ (fun x => D (σ (Sum.inl x))) (fun y => D (σ (Sum.inr y))) +
      (D₀ + d) * A t + (∑ x, D (σ (Sum.inl x))) * (A t + d)
  let place : (t : CornerTerm n N (b + 1)) → Fin k → Fin t.points := fun t i =>
    Sum.elim (fun _ => t.place 0) (fun y => t.place y.succ) (σ.symm i)
  have key := isLogSum_listSum (oN := oN) (aPart := aPart) (c := c) ts.attach
    (fun t q β => (t.1.weight * (((C t.1).negOnePow : ℤˣ) : ℤ)) *
      ((((∑ i, (compositeDegree n (c i).1 (c i).2.1.length - (q i : ℤ)) *
          ((t.1.points * n + (t.1.degree + d) +
            ∑ j ∈ Finset.univ.filter (fun j => j < i), q j : ℕ) : ℤ)).negOnePow : ℤˣ) : ℤ) : ℂ) *
        configurationIntegral (emptyOrientation n) oN fun (_ : Fin 0 → Empty) y w =>
          (wedgeValue (⟨t.1.degree + d,
              Manifold.wedgeAt (t.1.kernel y) (pointForm (t.1.place 0) γ₀ y)⟩ ::
            List.ofFn fun i => (⟨q i, pointForm (place t.1 i) (β i).1 y⟩ :
              HomForm (PowerVector n t.1.points))) (fun r => (w r).2) : ℂ))
    fun t _ => isLogSum_placed (place t.1)
      ((isLogForm_kernel (hts _ t.2).1 (hts _ t.2).2.1).wedge
        (isLogForm_pointForm (t.1.place 0) hγ₀)) c _
  convert key using 1
  funext q β
  rw [hv, ← List.sum_map_mul_left]
  conv_lhs => rw [← List.attach_map_subtype_val ts, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  obtain ⟨t, -⟩ := t
  simp only [Function.comp_apply]
  set Q : ℕ := ∑ x, q (σ (Sum.inl x))
  set X : ℤ := ∑ x, (q (σ (Sum.inl x)) : ℤ) * ((d : ℤ) +
    ∑ y, if σ (Sum.inr y) < σ (Sum.inl x) then (q (σ (Sum.inr y)) : ℤ) else 0)
  -- the integrands
  have hint : ∀ (y : Fin t.points → N) {K : ℕ} (u : Fin K → PowerVector n t.points),
      wedgeValue (⟨t.degree + d, Manifold.wedgeAt (t.kernel y) (pointForm (t.place 0) γ₀ y)⟩ ::
          List.ofFn fun i => (⟨q i, pointForm (place t i) (β i).1 y⟩ :
            HomForm (PowerVector n t.points))) u =
        signValue X.negOnePow * (-1) ^ (Q * d) *
          wedgeValue (⟨t.degree, t.kernel y⟩ ::
            List.ofFn fun j : Fin (b + 1) =>
              (⟨((Fin.cons c₀ (fun y => c (σ (Sum.inr y))) : Fin (b + 1) → WordKind ι) j).inDegree
                  ((Fin.cons (d + Q) fun y => q (σ (Sum.inr y)) : Fin (b + 1) → ℕ) j) |>.2.2,
                pointForm (t.place j)
                  ((Fin.cases (e q β) (fun y => β (σ (Sum.inr y))) : ∀ j : Fin (b + 1),
                    KindForms n N aPart
                      (((Fin.cons c₀ (fun y => c (σ (Sum.inr y))) : Fin (b + 1) → WordKind ι)
                        j).inDegree ((Fin.cons (d + Q) fun y => q (σ (Sum.inr y)) :
                          Fin (b + 1) → ℕ) j))) j).1 y⟩ : HomForm (PowerVector n t.points))) u := by
    intro y K u
    let Bp : List (HomForm (PowerVector n t.points)) :=
      List.ofFn fun x => ⟨q (σ (Sum.inl x)), pointForm (t.place 0) (β (σ (Sum.inl x))).1 y⟩
    let Rp : List (HomForm (PowerVector n t.points)) :=
      List.ofFn fun z => ⟨q (σ (Sum.inr z)), pointForm (t.place z.succ) (β (σ (Sum.inr z))).1 y⟩
    let g : HomForm (PowerVector n t.points) := ⟨d, pointForm (t.place 0) γ₀ y⟩
    have hdB : degreeSum Bp = Q := by
      rw [show Bp = _ from List.ofFn_eq_map, degreeSum_map_mk, ← List.ofFn_eq_map, List.sum_ofFn]
    have h1 : wedgeValue (⟨t.degree + d, Manifold.wedgeAt (t.kernel y)
          (pointForm (t.place 0) γ₀ y)⟩ :: List.ofFn fun i =>
            (⟨q i, pointForm (place t i) (β i).1 y⟩ : HomForm (PowerVector n t.points))) u =
        signValue X.negOnePow *
          wedgeValue ((⟨t.degree, t.kernel y⟩ :: Bp) ++ g :: Rp) u := by
      refine (wedgeValue_wedgeAt_cons (⟨t.degree, t.kernel y⟩ : HomForm (PowerVector n t.points))
        g _ u).trans ((wedgeValue_two_fronts σ hl hr _ _ _ u).trans ?_)
      simp only [Bp, Rp, place, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, X, g]
    have h2 : wedgeValue ((⟨t.degree, t.kernel y⟩ :: Bp) ++ g :: Rp) u =
        (-1) ^ (Q * d) * wedgeValue (⟨t.degree, t.kernel y⟩ :: g :: (Bp ++ Rp)) u := by
      refine wedgeValue_cons_congr _ ?_ (fun M v => ?_) u
      · simp [degreeSum_append, degreeSum]
        omega
      · exact (wedgeValue_move_front Bp g Rp v).trans (by rw [hdB])
    have hpack : (⟨d + Q, pointForm (t.place 0) (e q β).1 y⟩ : HomForm (PowerVector n t.points)) =
        ⟨d + Q, wedgeForm (d + Q) (g :: Bp)⟩ := by
      refine congrArg (Sigma.mk (d + Q)) (ContinuousAlternatingMap.ext fun v => ?_)
      rw [wedgeForm_apply]
      show ((e q β).1 (y (t.place 0))) (fun i => v i (t.place 0)) = _
      rw [he]
      refine (wedgeForm_apply _ _).trans ?_
      refine ((wedgeValue_map_comp _ (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin t.points => EuclideanSpace ℝ (Fin n)) (t.place 0)) v).symm.trans ?_)
      simp only [List.map_cons, List.map_ofFn, Bp, g, Function.comp_def]
      rfl
    rw [h1, h2, ← mul_assoc]
    refine congrArg (signValue X.negOnePow * (-1) ^ (Q * d) * ·) ?_
    rw [List.ofFn_succ]
    refine Eq.trans ?_ (congrArg (fun f => wedgeValue (_ :: f :: Rp) u) hpack.symm)
    refine ((one_mul _).symm.trans (wedgeValue_cons_congr _ (c := 1) ?_ (fun M v => ?_) u).symm)
    · show d + Q + degreeSum Rp = d + degreeSum (Bp ++ Rp)
      rw [degreeSum_append, hdB, Nat.add_assoc]
    · rw [one_mul, wedgeValue_wedgeForm_cons (g :: Bp) Rp (by simp [degreeSum, hdB, g])]
      rfl
  -- the signs
  have hsign : (crossExponent σ (fun x => D (σ (Sum.inl x)) - (q (σ (Sum.inl x)) : ℤ))
        (fun y => D (σ (Sum.inr y)) - (q (σ (Sum.inr y)) : ℤ)) +
        fieldExponent (List.ofFn fun x => (q (σ (Sum.inl x)),
          D (σ (Sum.inl x)) - (q (σ (Sum.inl x)) : ℤ))) + (Q : ℤ) * d).negOnePow *
      (t.parameterExponent (Fin.cons c₀ fun y => c (σ (Sum.inr y)))
        (Fin.cons (d + Q) fun y => q (σ (Sum.inr y)))).negOnePow =
      (C t).negOnePow * ((∑ i, (D i - (q i : ℤ)) * ((t.points * n + (t.degree + d) +
          ∑ j ∈ Finset.univ.filter (fun j => j < i), q j : ℕ) : ℤ)).negOnePow *
        (X + (Q * d : ℕ)).negOnePow) := by
    simp only [← Int.negOnePow_add]
    refine negOnePow_eq_of_cast ?_
    simp only [CornerTerm.parameterExponent, crossExponent, fieldExponent_ofFn, C, A, X,
      Finset.sum_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, D₀, Q]
    push_cast
    simp only [CharTwo.sub_eq_add, Fin.not_lt_zero, Fin.succ_lt_succ_iff, Fin.succ_pos, if_false,
      if_true, Finset.sum_const_zero, add_zero]
    have hpar := sum_substitution_parity σ hl hr (fun i => (D i : ZMod 2))
      (fun i => (q i : ZMod 2)) (D₀ : ZMod 2) ((t.points : ZMod 2) * n + t.degree) d
    simp only [D, D₀, add_assoc] at hpar ⊢
    exact hpar
  have hI : (configurationIntegral (emptyOrientation n) oN fun (_ : Fin 0 → Empty) y w =>
      (wedgeValue (⟨t.degree + d, Manifold.wedgeAt (t.kernel y) (pointForm (t.place 0) γ₀ y)⟩ ::
        List.ofFn fun i => (⟨q i, pointForm (place t i) (β i).1 y⟩ :
          HomForm (PowerVector n t.points))) (fun r => (w r).2) : ℂ)) =
      ((signValue X.negOnePow * (-1) ^ (Q * d) : ℝ) : ℂ) *
        configurationIntegral (emptyOrientation n) oN
          (t.integrand (fun j => ((Fin.cons c₀ (fun y => c (σ (Sum.inr y))) :
              Fin (b + 1) → WordKind ι) j).inDegree
            ((Fin.cons (d + Q) fun y => q (σ (Sum.inr y)) : Fin (b + 1) → ℕ) j))
            (Fin.cases (e q β) fun y => β (σ (Sum.inr y)))) := by
    rw [← configurationIntegral_mul_left]
    refine congrArg _ (funext fun x => funext fun y => funext fun w => ?_)
    exact (congrArg Complex.ofReal (hint y _)).trans (Complex.ofReal_mul _ _)
  have hs := congrArg (fun u : ℤˣ => ((u : ℤ) : ℂ)) hsign
  simp only [Units.val_mul, Int.cast_mul, Int.negOnePow_add, Int.coe_negOnePow_natCast,
    Int.cast_pow, Int.cast_neg, Int.cast_one] at hs
  rw [hI, CornerTerm.value]
  simp only [signValue, Int.negOnePow_add, Units.val_mul, Int.cast_mul, Complex.ofReal_mul,
    Complex.ofReal_intCast, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one, D] at hs ⊢
  linear_combination (t.weight * configurationIntegral (emptyOrientation n) oN
    (t.integrand (fun j => ((Fin.cons c₀ (fun y => c (σ (Sum.inr y))) :
        Fin (b + 1) → WordKind ι) j).inDegree
      ((Fin.cons (d + Q) fun y => q (σ (Sum.inr y)) : Fin (b + 1) → ℕ) j))
      (Fin.cases (e q β) fun y => β (σ (Sum.inr y))))) * hs

/-- **The integral of a product of fields with a given form**, with the sign of the fields among
themselves and of the form, is a regular functional of the fields. -/
theorem isLogSum_collapsedPoint {m : ℕ} (c : Fin m → WordKind ι) {d : ℕ}
    {γ₀ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin d]→L[ℝ] ℝ}
    (hγ₀ : Manifold.IsSmoothForm (𝓡 n) γ₀) :
    IsLogSum (aPart := aPart) oN c fun q β =>
      ((((fieldExponent (List.ofFn fun x => (q x,
            compositeDegree n (c x).1 (c x).2.1.length - (q x : ℤ))) +
          ((∑ x, q x : ℕ) : ℤ) * d).negOnePow : ℤˣ) : ℤ) : ℂ) *
        ((Manifold.integral (𝓡 n) oN
          (fun y => show TangentSpace (𝓡 n) y [⋀^Fin (d + ∑ x, q x)]→L[ℝ] ℝ from
            wedgeForm (d + ∑ x, q x) ((⟨d, γ₀ y⟩ : HomForm (EuclideanSpace ℝ (Fin n))) ::
              List.ofFn fun x => (⟨q x, (β x).1 y⟩ : HomForm (EuclideanSpace ℝ (Fin n))))) :
                ℝ) : ℂ) := by
  let C : ℤ := (∑ x, compositeDegree n (c x).1 (c x).2.1.length) * (n + d) + (n + d) * n
  convert isLogSum_placed (fun _ : Fin m => (0 : Fin 1)) (isLogForm_pointForm (0 : Fin 1) hγ₀) c
    (((C.negOnePow : ℤˣ) : ℤ) : ℂ) using 1
  funext q β
  set Q : ℕ := ∑ x, q x with hQ
  by_cases h : d + Q = n
  swap
  · refine (mul_eq_zero_of_right _ (Complex.ofReal_eq_zero.2 ?_)).trans
      (Eq.symm (mul_eq_zero_of_right _ ?_))
    · rw [Manifold.integral, dif_neg fun e => h (e.trans finrank_euclideanSpace_fin)]
    refine Eq.trans (congrArg _ (show _ = 0 from funext fun x => funext fun y => funext fun w =>
      Complex.ofReal_eq_zero.2 (wedgeValue_of_degreeSum_ne ?_ _))) ?_
    · rw [degreeSum, List.ofFn_eq_map, degreeSum_map_mk, ← List.ofFn_eq_map, List.sum_ofFn]
      simpa [hQ] using h
    · simp [configurationIntegral, configurationIntegrand]
  have hI : (configurationIntegral (emptyOrientation n) oN fun (_ : Fin 0 → Empty) y w =>
      (wedgeValue (⟨d, pointForm (0 : Fin 1) γ₀ y⟩ :: List.ofFn fun x =>
        (⟨q x, pointForm (0 : Fin 1) (β x).1 y⟩ : HomForm (PowerVector n 1)))
          (fun r => (w r).2) : ℂ)) =
      ((Manifold.integral (𝓡 n) oN
        (fun y => show TangentSpace (𝓡 n) y [⋀^Fin (d + Q)]→L[ℝ] ℝ from
          wedgeForm (d + Q) ((⟨d, γ₀ y⟩ : HomForm (EuclideanSpace ℝ (Fin n))) ::
            List.ofFn fun x => (⟨q x, (β x).1 y⟩ : HomForm (EuclideanSpace ℝ (Fin n))))) :
              ℝ) : ℂ) := by
    have hθ := BVBFV.isSmoothForm_wedgeForm (I := 𝓡 n) (fun j : Option (Fin m) => j.elim d q)
      (fun | none => γ₀ | some x => (β x).1) (d + Q) (none :: List.ofFn some) (by
        rintro (_ | x) -
        exacts [hγ₀, (β x).2.1])
    simp only [List.map_cons, List.map_ofFn, Function.comp_def] at hθ
    refine Eq.trans (congrArg _ ?_) (configurationIntegral_onlyPoint (emptyOrientation n) oN
      (0 : Fin 1) rfl h hθ.continuousInCharts)
    funext x y w
    refine congrArg Complex.ofReal ?_
    have hD : d + Q = 0 * (n + 1) + 1 * n := by omega
    rw [wedgeValue_congr_cast _ hD]
    refine Eq.trans ?_ (wedgeForm_apply _ _).symm
    refine Eq.trans ?_ (wedgeValue_map_comp _ (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 1 => EuclideanSpace ℝ (Fin n)) 0) _)
    simp only [List.map_cons, List.map_ofFn, Function.comp_def]
    rfl
  rw [hI]
  have hs : (fieldExponent (List.ofFn fun x => (q x,
        compositeDegree n (c x).1 (c x).2.1.length - (q x : ℤ))) + (Q : ℤ) * d).negOnePow =
      C.negOnePow * (∑ x, (compositeDegree n (c x).1 (c x).2.1.length - (q x : ℤ)) *
        ((1 * n + d + ∑ j ∈ Finset.univ.filter (fun j => j < x), q j : ℕ) : ℤ)).negOnePow := by
    rw [← Int.negOnePow_add]
    refine negOnePow_eq_of_cast ?_
    simp only [fieldExponent_ofFn, C, Finset.sum_filter, hQ]
    push_cast
    rw [Finset.sum_comm]
    have hn' : (d : ZMod 2) + ∑ x, (q x : ZMod 2) = n := by
      exact_mod_cast congrArg (Nat.cast : ℕ → ZMod 2) (hQ ▸ h)
    simp only [CharTwo.sub_eq_add, one_mul]
    have e : ∀ (f g : Fin m → ZMod 2), (∑ x, g x * ((n : ZMod 2) + d +
        ∑ j, if j < x then f j else 0)) =
          (∑ x, g x) * (n + d) + ∑ x, ∑ j, if j < x then f j * g x else 0 := fun f g => by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_comm (g x), add_mul, Finset.sum_mul, mul_comm ((n : ZMod 2) + d)]
      simp only [ite_mul, zero_mul]
    rw [e, Finset.sum_add_distrib, ← hn']
    linear_combination (-(∑ x, ((compositeDegree n (c x).1 (c x).2.1.length : ℤ) : ZMod 2)) *
      (2 * d + ∑ x, (q x : ZMod 2)) - 2 * (∑ x, (q x : ZMod 2)) * d -
      (∑ x, (q x : ZMod 2)) ^ 2 - (d : ZMod 2) ^ 2) * (CharTwo.two_eq_zero : (2 : ZMod 2) = 0)
  rw [hs]
  push_cast
  ring

end QuantisationTheory.BVBFV

end
