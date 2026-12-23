import Canon.Other.Proofs.Lemmas.Algebra.RegularTrace
import Canon.Other.Proofs.Lemmas.HopfAlgebra.Involutory.Modules
import Canon.Other.Proofs.Lemmas.StateSum.Resolution

/-!
# The regular character of an involutory Hopf algebra

For an involutory Hopf algebra of invertible dimension the characters of the simple modules,
weighted by their dimensions, add up to the regular character, and the regular character of the
dual algebra is evaluation at the character integral. These are the two identities that turn the
sum over labels and the averaging in a state sum into traces of the algebra and of its dual.
-/

open CategoryTheory MonoidalCategory Module Coalgebra

namespace Canon.InvolutoryHopf

noncomputable section

universe u v i

variable {k : Type u} [Field k] {A : Type v} [Ring A] [HopfAlgebra k A] [IsInvolutoryHopf k A]
  [FiniteDimensional k A] [NeZero (Module.finrank k A : k)]

/-- The scalar trace of a module map is its trace as a linear map. -/
theorem traceScalar_eq_trace (hEnd : ∀ X : FinDimModule k A, Simple X → HasScalarEnd_o k X)
    (X : FinDimModule k A) (f : X ⟶ X) :
    letI := FinDimModule.pivotalCategory (isPivotalElement_one (k := k) (A := A))
    haveI := isFiniteSemisimpleSpherical hEnd
    StateSum.traceScalar k X f = LinearMap.trace k X f.hom.hom.hom := by
  let := FinDimModule.pivotalCategory (isPivotalElement_one (k := k) (A := A))
  have := isFiniteSemisimpleSpherical hEnd
  rw [StateSum.traceScalar_apply]
  refine endScalar_eq_iff.2 (FinDimModule.hom_ext (FGModuleCat.hom_ext (LinearMap.ext_ring ?_)))
  exact (catTrace_apply_one X f).trans (mul_one _).symm

/-- The dimension of a module is the dimension of its space. -/
theorem qdim_eq_finrank (hEnd : ∀ X : FinDimModule k A, Simple X → HasScalarEnd_o k X)
    (X : FinDimModule k A) :
    letI := FinDimModule.pivotalCategory (isPivotalElement_one (k := k) (A := A))
    haveI := isFiniteSemisimpleSpherical hEnd
    qdim k X = (Module.finrank k X : k) := by
  let := FinDimModule.pivotalCategory (isPivotalElement_one (k := k) (A := A))
  have := isFiniteSemisimpleSpherical hEnd
  rw [← StateSum.traceScalar_id, traceScalar_eq_trace hEnd]
  exact LinearMap.trace_id k X

/-- The characters of a complete family, weighted by the dimensions, sum to the regular
character. -/
theorem sum_qdim_mul_trace {ι : Type i} [Fintype ι] [DecidableEq ι]
    (hEnd : ∀ X : FinDimModule k A, Simple X → HasScalarEnd_o k X) {J : ι → FinDimModule k A}
    (hJ : IsCompleteSimpleFamily k J) (x : A) :
    letI := FinDimModule.pivotalCategory (isPivotalElement_one (k := k) (A := A))
    haveI := isFiniteSemisimpleSpherical hEnd
    ∑ a, qdim k (J a) * LinearMap.trace k (J a) ((J a).action x) = regularTrace k A x := by
  let := FinDimModule.pivotalCategory (isPivotalElement_one (k := k) (A := A))
  have := isFiniteSemisimpleSpherical hEnd
  let R := regular k A
  let F : (R ⟶ R) →ₗ[k] k :=
    { toFun := fun f => LinearMap.trace k R (R.action x ∘ₗ f.hom.hom.hom)
      map_add' := fun f g => (congrArg _ (LinearMap.comp_add _ _ _)).trans (map_add _ _ _)
      map_smul' := fun c f => (congrArg _ (LinearMap.comp_smul _ _ _)).trans (map_smul _ _ _) }
  let b := fun a => Module.finBasis k (J a ⟶ R)
  have hreg : regularTrace k A x = F (𝟙 R) := by
    show _ = LinearMap.trace k R (R.action x ∘ₗ LinearMap.id)
    rw [LinearMap.comp_id, regularTrace_apply, ← LinearMap.trace_conj' (Algebra.lmul k A x)
      (toRegular k A)]
    rfl
  rw [hreg, ← hJ.sum_qdim_smul_dual_comp R b, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have := hJ.hasScalarEnd a
  have hq := StateSum.qdim_ne_zero_of_hasScalarEnd (k := k) (J a)
  have hterm : ∀ i, F (StateSum.traceDual (b a) i ≫ b a i) =
      (qdim k (J a))⁻¹ * LinearMap.trace k (J a) ((J a).action x) := by
    intro i
    set f := b a i
    set g := StateSum.traceDual (b a) i
    have hfg : f ≫ g = (qdim k (J a))⁻¹ • 𝟙 (J a) := by
      rw [← endScalar_smul_id (k := k) (f ≫ g), StateSum.endScalar_eq_traceScalar_div,
        ← StateSum.homTracePairing_apply, pairing_pairingDualBasis, if_pos rfl, one_div]
    calc F (g ≫ f)
        = LinearMap.trace k R ((R.action x ∘ₗ f.hom.hom.hom) ∘ₗ g.hom.hom.hom) := rfl
      _ = LinearMap.trace k R ((f.hom.hom.hom ∘ₗ (J a).action x) ∘ₗ g.hom.hom.hom) := by
          rw [f.comm x]
      _ = LinearMap.trace k (J a) ((J a).action x ∘ₗ (f ≫ g).hom.hom.hom) := by
          rw [LinearMap.comp_assoc, LinearMap.trace_comp_comm']
          rfl
      _ = _ := by
          rw [hfg]
          show LinearMap.trace k (J a) ((J a).action x ∘ₗ ((qdim k (J a))⁻¹ • LinearMap.id)) = _
          rw [LinearMap.comp_smul, LinearMap.comp_id, map_smul, smul_eq_mul]
  have hn : Module.finrank k (J a ⟶ R) = Module.finrank k (J a) := by
    rw [StateSum.finrank_hom_comm (k := k) (J a) R, (regularHomEquiv (J a)).finrank_eq]
  rw [map_smul, map_sum, Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, hn, nsmul_eq_mul, smul_eq_mul, ← qdim_eq_finrank hEnd,
    mul_inv_cancel_left₀ hq]

omit [IsInvolutoryHopf k A] [FiniteDimensional k A] [NeZero (Module.finrank k A : k)] in
/-- Left multiplication in the dual algebra is the transpose of the coregular map. -/
theorem toDual_mul_eq_coregular (f g : DualHopf k A) (a : A) :
    DualHopf.toDual (f * g) a = DualHopf.toDual g (coregular (DualHopf.toDual f) a) := by
  rw [DualHopf.toDual_mul _ _ (ℛ k a).eq, coregular_apply, ← (ℛ k a).eq]
  simp

omit [IsInvolutoryHopf k A] [NeZero (Module.finrank k A : k)] in
/-- The regular character of the dual algebra is evaluation at the character integral. -/
theorem regularTrace_dualHopf (f : DualHopf k A) :
    regularTrace k (DualHopf k A) f = DualHopf.toDual f (characterIntegral k A) := by
  rw [apply_characterIntegral, regularTrace_apply,
    ← LinearMap.trace_conj' (Algebra.lmul k (DualHopf k A) f) DualHopf.toDual]
  have h : (DualHopf.toDual : DualHopf k A ≃ₗ[k] Module.Dual k A).conj
      (Algebra.lmul k (DualHopf k A) f) = (coregular (DualHopf.toDual f)).dualMap :=
    LinearMap.ext fun φ => LinearMap.ext fun a => by
      simp [LinearEquiv.conj_apply, toDual_mul_eq_coregular]
  rw [h]
  exact LinearMap.trace_transpose' _

end

end Canon.InvolutoryHopf
