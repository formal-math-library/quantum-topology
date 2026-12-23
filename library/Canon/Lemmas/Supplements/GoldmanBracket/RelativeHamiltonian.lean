/-
The Hamiltonian cocycle of a trace function on the representations of a surface with boundary.
-/
import Canon.Lemmas.ComparisonTheorems.GoldmanBracket.Inversion
import Canon.Lemmas.Supplements.GoldmanBracket.RelativeCrossing

/-!
# The Hamiltonian cocycle of a trace function on a surface with boundary

Let `ρ` be a representation of the fundamental group of a compact oriented surface with boundary in
`SL₂(ℂ)`.  The crossing cocycle of an element `γ` for the trace-free part of `ρ` is dual to the
derivative of the trace of the value at `γ`, and the derivative of a second trace in its direction
is Goldman's sum over the crossings.

## Main results

* `Supplements.exists_relativeTraceHamiltonian`: the cocycle.
-/

open ComparisonTheorems.GoldmanBracket Goldman groupCohomology LieAlgebra.SpecialLinear Matrix MulOpposite
open scoped Manifold ContDiff

noncomputable section

namespace Supplements

section TraceFree

/-- The trace-free part of a matrix of size two. -/
def traceFreePart (M : Matrix (Fin 2) (Fin 2) ℂ) : sl (Fin 2) ℂ :=
  ⟨M - (1 / 2 * M.trace) • 1, by
    show Matrix.trace (M - (1 / 2 * M.trace) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0
    rw [trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
    push_cast
    ring⟩

/-- The trace-free part of a conjugate. -/
theorem traceFreePart_conj (A : SpecialLinearGroup (Fin 2) ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    traceFreePart (A.1 * M * A⁻¹.1) = adjoint A (traceFreePart M) := by
  refine Subtype.ext ?_
  have h1 : A.1 * A⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel A)
  have h2 : A⁻¹.1 * A.1 = 1 := congrArg Subtype.val (inv_mul_cancel A)
  show A.1 * M * A⁻¹.1 - (1 / 2 * (A.1 * M * A⁻¹.1).trace) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
    A.1 * (M - (1 / 2 * M.trace) • 1) * A⁻¹.1
  rw [trace_mul_comm, ← mul_assoc, h2, one_mul, mul_sub, sub_mul, mul_smul_comm, mul_one,
    smul_mul_assoc, h1]

/-- The trace form does not see the trace of one of its arguments. -/
theorem smul_traceForm_traceFreePart (c : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) (X : sl (Fin 2) ℂ) :
    (c • LieModule.traceForm ℂ (sl (Fin 2) ℂ) (Fin 2 → ℂ)) (traceFreePart M) X =
      c * (X.1 * M).trace := by
  have h : X.1.trace = 0 := X.2
  rw [smul_traceForm_apply, traceFreePart, sub_mul, trace_sub, smul_mul_assoc, one_mul, trace_smul,
    h, smul_zero, sub_zero, trace_mul_comm]

end TraceFree

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {x : F} {r : ℕ} {ℓ : Fin r → (FundamentalGroup F x)ᵐᵒᵖ}
  {z : (FundamentalGroup F x)ᵐᵒᵖ × (FundamentalGroup F x)ᵐᵒᵖ →₀ ℤ}

/-- **The Hamiltonian cocycle of a trace function on a surface with boundary.**  For the form
`c tr (X Y)` there is a cocycle `w`, a coboundary on every boundary loop, whose cup product with a
cocycle `v`, on the fundamental class relative to the boundary and with a term at every boundary
loop, is the derivative of the trace at `γ` in the direction of `v`.  The derivative of the trace of
a second curve in the direction of `w` is Goldman's sum over the crossings. -/
theorem exists_relativeTraceHamiltonian (o : Manifold.Orientation (𝓡∂ 2) F)
    (hz : IsRelativeFundamentalGroupCycle o x ℓ z)
    (ρ : FundamentalGroup F x →* SpecialLinearGroup (Fin 2) ℂ) {c : ℂ} (hc : c ≠ 0)
    (γ : FundamentalGroup F x) :
    ∃ (w : cocycles₁ (Rep.of (adjoint.comp ρ))) (ξ : Fin r → sl (Fin 2) ℂ),
      (∀ j, w (ℓ j).unop⁻¹ = ξ j - adjoint (ρ (ℓ j).unop⁻¹) (ξ j)) ∧
      (∀ v : cocycles₁ (Rep.of (adjoint.comp ρ)),
        (z.sum fun ab n => n • (c • LieModule.traceForm ℂ (sl (Fin 2) ℂ) (Fin 2 → ℂ))
          (w ab.1.unop⁻¹) (adjoint (ρ ab.1.unop⁻¹) (v ab.2.unop⁻¹))) +
          ∑ j, (c • LieModule.traceForm ℂ (sl (Fin 2) ℂ) (Fin 2 → ℂ)) (ξ j) (v (ℓ j).unop⁻¹) =
            ((v γ).1 * (ρ γ).1).trace) ∧
      ∀ α β : C^∞⟮𝓡 1, Circle; 𝓡∂ 2, F⟯, MeetsInGeneralPosition α β →
        ∀ γα : FundamentalGroup F x,
          FundamentalGroup.RepresentsLoop γα ⟨α, α.contMDiff.continuous⟩ →
          FundamentalGroup.RepresentsLoop γ ⟨β, β.contMDiff.continuous⟩ →
          ∀ e : {st : Circle × Circle // α st.1 = β st.2} → FundamentalGroup F x,
            (∀ st, FundamentalGroup.RepresentsLoop (e st) (productLoop α β st.1.1 st.1.2 st.2)) →
            ((w γα).1 * (ρ γα).1).trace = c⁻¹ * ∑ᶠ st, (intersectionSign o α β st.1.1 st.1.2 : ℂ) *
              ((ρ (e st)).1.trace - 1 / 2 * ((ρ γα).1.trace * (ρ γ).1.trace)) := by
  let φ : (FundamentalGroup F x)ᵐᵒᵖ →* SpecialLinearGroup (Fin 2) ℂ :=
    ρ.comp (MulEquiv.inv' (FundamentalGroup F x)).symm.toMonoidHom
  have hφ : ∀ a, φ a = ρ a.unop⁻¹ := fun a => rfl
  let σ : Representation ℂ (FundamentalGroup F x)ᵐᵒᵖ (sl (Fin 2) ℂ) := adjoint.comp φ
  let B := c • LieModule.traceForm ℂ (sl (Fin 2) ℂ) (Fin 2 → ℂ)
  let E : (FundamentalGroup F x)ᵐᵒᵖ → sl (Fin 2) ℂ := fun δ => c⁻¹ • traceFreePart (φ δ).1
  have hE : ∀ δ γ, E (δ * γ * δ⁻¹) = σ δ (E γ) := fun δ γ => by
    show c⁻¹ • traceFreePart (φ (δ * γ * δ⁻¹)).1 = adjoint (φ δ) (c⁻¹ • traceFreePart (φ γ).1)
    rw [map_smul, ← traceFreePart_conj, map_mul, map_mul, map_inv]
    rfl
  have hBE : ∀ δ X, B (E δ) X = (X.1 * (φ δ).1).trace := fun δ X => by
    show B (c⁻¹ • traceFreePart (φ δ).1) X = _
    rw [map_smul, LinearMap.smul_apply, smul_traceForm_traceFreePart, smul_eq_mul,
      inv_mul_cancel_left₀ hc]
  obtain ⟨w, ξ, hw, hξ, hdual, hcross⟩ := exists_relativeCrossingCocycle (ρ := σ) (B := B) o hz
    (fun δ => smul_traceForm_adjoint c (φ δ)) hE (op γ)
  let w' : cocycles₁ (Rep.of (adjoint.comp ρ)) := ⟨fun a => w (op a⁻¹),
    (mem_cocycles₁_iff (A := Rep.of (adjoint.comp ρ)) _).2 fun a b => by
      have h := hw (op a⁻¹) (op b⁻¹)
      rw [← op_mul, ← _root_.mul_inv_rev, add_comm] at h
      refine h.trans ?_
      show adjoint (ρ a⁻¹⁻¹) (w (op b⁻¹)) + _ = adjoint (ρ a) (w (op b⁻¹)) + _
      rw [inv_inv]⟩
  have hw' : ∀ a, w' a.unop⁻¹ = w a := fun a => by
    show w (op a.unop⁻¹⁻¹) = w a
    rw [inv_inv, op_unop]
  refine ⟨w', ξ, fun j => (hw' _).trans (hξ j), fun v => ?_, fun α β h γα hα hβ e he => ?_⟩
  · have hv : ∀ a b : (FundamentalGroup F x)ᵐᵒᵖ,
        v (a * b).unop⁻¹ = v a.unop⁻¹ + σ a (v b.unop⁻¹) := fun a b =>
      Subtype.ext (cocycle_unop_inv (v := fun a => (v a).1) (coe_cocycle_mul v) a b)
    have h := hdual (fun a => v a.unop⁻¹) hv
    rw [Finsupp.linearCombination_apply, hBE] at h
    refine Eq.trans ?_ (h.trans (trace_cocycle_inv (coe_cocycle_mul v) (fun a => (v a).2) γ))
    simp only [hw']
    rfl
  · obtain ⟨f, hf⟩ := exists_classTrace (τ := traceLinearMap (Fin 2) ℂ ℂ)
      (fun a b => trace_mul_comm a b) (SpecialLinearGroup.toGL.comp φ)
    replace hf : ∀ δ, f (freeClassOf (loopClassOf δ)) = (φ δ).1.trace := hf
    have htr : ∀ a : FundamentalGroup F x, (φ (op a)).1.trace = (ρ a).1.trace := fun a => by
      rw [hφ, unop_op, map_inv, coe_inv_eq_adjugate, adjugate_fin_two, trace_fin_two,
        trace_fin_two]
      simp [add_comm]
    have h1 := hcross (op γα) (traceFreePart (φ (op γα)).1) (by
      show adjoint (φ (op γα)) _ = _
      have h2 : (φ (op γα)).1 * (φ (op γα))⁻¹.1 = 1 :=
        congrArg Subtype.val (mul_inv_cancel (φ (op γα)))
      rw [← traceFreePart_conj, mul_assoc, h2, mul_one])
      (Finsupp.linearCombination ℤ fun y => f y - 1 / 2 * ((φ (op γα)).1.trace *
        (φ (op γ)).1.trace)).toAddMonoidHom fun δ hδ => by
        have h3 : (φ δ).1.trace = (φ (op γ)).1.trace := by rw [← hf, hδ, hf]
        have h4 : (φ (op γα * δ)).1 = (φ (op γα)).1 * (φ δ).1 :=
          congrArg Subtype.val (map_mul φ (op γα) δ)
        show Finsupp.linearCombination ℤ _ _ = _
        rw [Finsupp.linearCombination_single, one_smul, hf, hBE, ← h3, h4, traceFreePart, sub_mul,
          trace_sub, smul_mul_assoc, one_mul, trace_smul, smul_eq_mul, mul_assoc (1 / 2 : ℂ)]
    have h2 := linearCombination_classPairing_eq_finsum o h (γα := op γα) (γβ := op γ) hα hβ
      (e := fun st => op (e st)) he fun y => f y - 1 / 2 * ((φ (op γα)).1.trace *
        (φ (op γ)).1.trace)
    have h3 := h2.symm.trans h1
    simp only [hf, htr] at h3
    rw [smul_traceForm_apply, trace_mul_comm, ← smul_traceForm_apply,
      smul_traceForm_traceFreePart] at h3
    rw [← trace_cocycle_inv (coe_cocycle_mul w') (fun a => (w' a).2) γα, h3,
      eq_inv_mul_iff_mul_eq₀ hc, ← hw' (op γα)]
    rfl

end Supplements
