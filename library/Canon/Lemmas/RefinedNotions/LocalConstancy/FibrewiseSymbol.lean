/-
Exact symbols of operators in the levels of a coordinate, with the derivative across them.
-/
import Canon.Lemmas.RefinedNotions.LocalConstancy.ExactSymbol
import Canon.Lemmas.RefinedNotions.LocalConstancy.Fibrewise

/-!
# Exact symbols and one more coordinate

If the symbol of an operator of first order on the fields of `ℝⁿ` is exact, so is that of the
operator in the levels of `ℝⁿ⁺¹` together with `θ ∂_t`, on fields with values in `Λ[ε, θ]`.

## Main results

* `BVTheory.IsFirstOrderExact.superOp_fibreOp`: the symbol is exact.
-/

open scoped Manifold ContDiff Topology
open Function Finset FurtherNotions.PolyDifferential
open FurtherTheory.BVExamples (euclideanBundle firstOrder_apply isDiffOpOfOrder_firstOrder
  partialDeriv)

noncomputable section

namespace BVTheory

attribute [-simp] Fin.natAdd_eq_addNat

variable {n : ℕ} {E : FieldBundle n (EuclideanSpace ℝ (Fin n))} {B : MultiOp E 1}

/-- An operator in every level keeps its order. -/
theorem isDiffOpOfOrder_fibreOp {r : ℕ} (hB : IsDiffOpOfOrder (𝓡 n) r B.toFieldOp) :
    IsDiffOpOfOrder (𝓡 (n + 1)) r (fibreOp B).toFieldOp := by
  have hlev : ∀ (t : ℝ) (u : EuclideanSpace ℝ (Fin (n + 1)) → Fin E.size → ℝ),
      ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, Fin E.size → ℝ) ∞ u →
        ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ fun x => u (joinPoint x t) := fun t u hu =>
    hu.comp (contDiff_joinPoint.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hcomm : ∀ (fs : List (EuclideanSpace ℝ (Fin (n + 1)) → ℝ))
      (u : EuclideanSpace ℝ (Fin (n + 1)) → Fin E.size → ℝ) (y : EuclideanSpace ℝ (Fin (n + 1))),
      iteratedCommutator fs (fibreOp B).toFieldOp u y =
        iteratedCommutator (fs.map fun f (x : EuclideanSpace ℝ (Fin n)) =>
          f (joinPoint x (y (Fin.last n)))) B.toFieldOp
            (fun x => u (joinPoint x (y (Fin.last n)))) (initPoint y) := by
    intro fs
    induction fs with
    | nil => exact fun _ _ => rfl
    | cons f fs ih =>
      intro u y
      change iteratedCommutator fs (fibreOp B).toFieldOp (f • u) y -
        f y • iteratedCommutator fs (fibreOp B).toFieldOp u y = _
      rw [ih, ih, show f y = f (joinPoint (initPoint y) (y (Fin.last n))) by
        rw [joinPoint_initPoint]]
      rfl
  refine ⟨fun u hu => ?_, fun u v hu hv => funext fun y => ?_, fun c u hu => funext fun y => ?_,
    fun fs hfs hf u hu => funext fun y => ?_⟩
  · exact (hB.contMDiff_apply_family (IP := 𝓘(ℝ, ℝ)) (Φ := fun t x => u (joinPoint x t))
      (hu.comp (contDiff_joinPoint.contMDiff.comp
        (contMDiff_snd.prodMk_space contMDiff_fst)))).comp
      (((EuclideanSpace.proj (Fin.last n) :
        EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).contDiff.contMDiff).prodMk
          contDiff_initPoint.contMDiff)
  · exact congrFun (hB.map_add _ _ (hlev _ _ hu) (hlev _ _ hv)) _
  · exact congrFun (hB.map_smul c _ (hlev _ _ hu)) _
  · rw [hcomm, hB.iteratedCommutator_eq_zero _ (by simpa using hfs) ?_ _ (hlev _ _ hu)]
    · rfl
    · intro g hg
      obtain ⟨f, hf', rfl⟩ := List.mem_map.1 hg
      exact (hf f hf').comp (contDiff_joinPoint.comp (contDiff_id.prodMk contDiff_const)).contMDiff

/-- The derivative of a field. -/
theorem toFieldOp_partialFamily (v : EuclideanSpace ℝ (Fin n))
    {u : EuclideanSpace ℝ (Fin n) → Fin E.size → ℝ} (hu : ContDiff ℝ ∞ u) :
    (partialFamily v 1 : MultiOp E 1).toFieldOp u = fun x => fderiv ℝ u x v := by
  funext x a
  have h := slotDeriv_prod (E := E) (e := fun _ : Fin 1 => u) (fun _ => hu) 0 v
  simp only [Fin.prod_univ_one, Function.update_self] at h
  exact congrFun (congrFun h fun _ => x) fun _ => a

/-- The derivative of fields has order one. -/
theorem isDiffOpOfOrder_partialFamily (v : EuclideanSpace ℝ (Fin n)) :
    IsDiffOpOfOrder (𝓡 n) 1 (partialFamily v 1 : MultiOp E 1).toFieldOp := by
  refine isDiffOpOfOrder_congr (isDiffOpOfOrder_firstOrder
    (fun i => v i • ContinuousLinearMap.id ℝ (Fin E.size → ℝ)) (ContinuousLinearMap.id ℝ _))
      fun u hu => funext fun x => ?_
  rw [toFieldOp_partialFamily v (contMDiff_iff_contDiff.1 hu),
    firstOrder_apply _ _ (contMDiff_iff_contDiff.1 hu)]
  change fderiv ℝ u x v = _
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v, map_sum]
  simp [partialDeriv]

/-- The symbol of a derivative. -/
theorem symbol_partialFamily (v : EuclideanSpace ℝ (Fin n)) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ ∞ f) (x : EuclideanSpace ℝ (Fin n)) (w : Fin E.size → ℝ) :
    (partialFamily v 1 : MultiOp E 1).toFieldOp.symbol 1 f x w = fderiv ℝ f x v • w := by
  change (partialFamily v 1 : MultiOp E 1).toFieldOp (f • fun _ => w) x -
    f x • (partialFamily v 1 : MultiOp E 1).toFieldOp (fun _ => w) x = _
  rw [toFieldOp_partialFamily v (hf.smul contDiff_const), toFieldOp_partialFamily v contDiff_const]
  simp [fderiv_smul (hf.differentiable (by simp) x) (differentiableAt_const w)]

/-- **One more coordinate keeps the symbol exact**, for fields with values in `Λ[ε, θ]` and the
operator in the levels together with `θ` times the derivative across them. -/
theorem IsFirstOrderExact.superOp_fibreOp {d e : ℤ} {r : ℝ} (hr : r ≠ 0)
    (hB : IsFirstOrderExact B.toFieldOp) :
    IsFirstOrderExact (superOp (d := d) 1 (superOp (d := e) 1 (fibreOp B) 0)
      (partialFamily (joinPoint 0 r) 1)).toFieldOp := by
  have h0 : IsDiffOpOfOrder (𝓡 (n + 1)) 1
      (0 : MultiOp (euclideanBundle (n + 1) E.degree) 1).toFieldOp :=
    (isDiffOpOfOrder_clm (0 : (Fin E.size → ℝ) →L[ℝ] Fin E.size → ℝ)).mono zero_le_one
  have hX := isDiffOpOfOrder_superOp (d := e) (e := 1) (isDiffOpOfOrder_fibreOp hB.isDiffOp) h0
  refine ⟨isDiffOpOfOrder_superOp hX (isDiffOpOfOrder_partialFamily _), fun y f hf hdf v hv => ?_⟩
  have hf' := contMDiff_iff_contDiff.1 hf
  by_cases hτ : fderiv ℝ f y (joinPoint 0 r) = 0
  · refine exists_symbol_superOp_eq hX hf
      (fun w => by rw [symbol_partialFamily _ hf', hτ, zero_smul])
      (exists_symbol_superOp_eq (isDiffOpOfOrder_fibreOp hB.isDiffOp) hf (fun w => ?_) ?_) v hv
    · change (0 : Fin E.size → ℝ) - f y • (0 : Fin E.size → ℝ) = 0
      simp
    let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x => f (joinPoint x (y (Fin.last n)))
    have hg : ContDiff ℝ ∞ g := hf'.comp (contDiff_joinPoint.comp
      (contDiff_id.prodMk contDiff_const))
    have hsymb : ∀ w, (fibreOp B).toFieldOp.symbol 1 f y w =
        B.toFieldOp.symbol 1 g (initPoint y) w := fun w => by
      change (fibreOp B).toFieldOp (f • fun _ => w) y -
        f y • (fibreOp B).toFieldOp (fun _ => w) y = _
      rw [show f y = g (initPoint y) by simp [g]]
      rfl
    simp only [hsymb]
    refine hB.exists_symbol_eq (initPoint y) g hg.contMDiff fun h => hdf ?_
    rw [mfderiv_eq_fderiv] at h ⊢
    have hline : ∀ w, fderiv ℝ f y (joinPoint w 0) = fderiv ℝ g (initPoint y) w := fun w => by
      rw [← (hf'.differentiable (by simp) y).lineDeriv_eq_fderiv,
        ← (hg.differentiable (by simp) _).lineDeriv_eq_fderiv]
      refine congrArg (fun h => deriv h 0) (funext fun c => congrArg f ?_)
      have h := joinPoint_add_smul (initPoint y) w (y (Fin.last n)) 0 c
      rw [mul_zero, add_zero, joinPoint_initPoint] at h
      exact h.symm
    refine ContinuousLinearMap.ext fun u => ?_
    have hu := joinPoint_add_smul (initPoint u) 0 0 r (u (Fin.last n) / r)
    rw [smul_zero, add_zero, zero_add, div_mul_cancel₀ _ hr, joinPoint_initPoint] at hu
    change fderiv ℝ f y u = 0
    rw [hu, map_add, map_smul, hτ, hline, smul_zero, add_zero]
    exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L (initPoint u)) h
  · exact exists_symbol_superOp_eq_of_ne_zero odd_one hX hf hτ
      (fun w => symbol_partialFamily _ hf' _ _) v hv

end BVTheory
