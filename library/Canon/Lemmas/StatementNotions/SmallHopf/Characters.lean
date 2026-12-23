/-
Characters of the small quantum group and their twists.
-/
import Canon.Hopf.Integral
import Canon.Lemmas.QuantumGroup.LusztigRep.Examples
import Canon.Lemmas.StatementNotions.SmallHopf.Basic

/-!
# Characters and their twists

A weight at which the simple coroots vanish is the weight of a one-dimensional object of
`Rep_q(G)`.  The product with such an object twists the action of the small quantum group by an
automorphism, `h ↦ ∑ χ(h₂) h₁` for the character `χ` of the object, and the right integrals are
invariant under it.

* `StatementNotions.SmallHopf.exists_character`
* `StatementNotions.SmallHopf.exists_twist`
-/

open TensorProduct QuantumGroup ChainFactorization WithConv

noncomputable section

namespace StatementNotions.SmallHopf

section Hopf

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]

/-- The twist `h ↦ ∑ χ(h₂) h₁` by a character. -/
private def twist (χ : H →ₐ[k] k) : H →ₐ[k] H :=
  (Algebra.TensorProduct.rid k k H).toAlgHom.comp
    ((Algebra.TensorProduct.map (.id k H) χ).comp (Bialgebra.comulAlgHom k H))

private theorem twist_apply (χ : H →ₐ[k] k) (h : H) :
    twist χ h = TensorProduct.rid k H (χ.toLinearMap.lTensor H (Coalgebra.comul h)) :=
  rfl

private theorem injective_twist (χ : H →ₐ[k] k) : Function.Injective (twist χ) := by
  let f : H →ₐ[k] H := (Algebra.ofId k H).comp χ
  let s : WithConv (H →ₗ[k] H) := toConv (f.toLinearMap ∘ₗ HopfAlgebra.antipode k)
  have h1 : s * toConv f.toLinearMap = 1 := by
    have h := LinearMap.algHom_comp_convMul_distrib f (toConv (HopfAlgebra.antipode k (A := H)))
      (toConv LinearMap.id)
    rw [LinearMap.antipode_mul_id] at h
    exact WithConv.ext (h.symm.trans (LinearMap.ext fun x => f.commutes _))
  have h2 (g : WithConv (H →ₗ[k] H)) (x : H) :
      g.ofConv (twist χ x) = (g * toConv f.toLinearMap).ofConv x := by
    change _ = LinearMap.mul' k H (TensorProduct.map g.ofConv f.toLinearMap (Coalgebra.comul x))
    rw [twist_apply]
    generalize Coalgebra.comul (R := k) x = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [f, Algebra.ofId_apply, ← Algebra.commutes, ← Algebra.smul_def]
    | add a b ha hb => simp only [map_add, ha, hb]
  refine Function.LeftInverse.injective (g := (toConv LinearMap.id * s).ofConv) fun x => ?_
  rw [h2, mul_assoc, h1, mul_one]
  rfl

private theorem tensorRep_eq_rTensor {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] (ρ : H →ₐ[k] Module.End k V) {σ : H →ₐ[k] Module.End k W} {χ : H →ₐ[k] k}
    (hσ : ∀ h, σ h = χ h • 1) (h : H) :
    Hopf.tensorRep ρ σ h = (ρ (twist χ h)).rTensor W := by
  change Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
    (Algebra.TensorProduct.map ρ σ (Coalgebra.comul h)) = _
  rw [twist_apply]
  generalize Coalgebra.comul (R := k) h = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    refine TensorProduct.ext' fun v w => ?_
    simp [hσ, Module.endTensorEndAlgHom_apply]
  | add a b ha hb => simp only [map_add, ha, hb, LinearMap.rTensor_add]

private theorem apply_twist {l : H →ₗ[k] k} (hl : Hopf.IsRightIntegralOn k l) (χ : H →ₐ[k] k)
    (h : H) : l (twist χ h) = l h := by
  have h1 := congrArg χ (hl h)
  rw [map_smul, map_one, smul_eq_mul, mul_one] at h1
  rw [← h1, twist_apply]
  generalize Coalgebra.comul (R := k) h = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [mul_comm]
  | add a b ha hb => simp only [map_add, ha, hb]

end Hopf

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ}

/-- A weight at which the simple coroots vanish is the weight of a one-dimensional object. -/
theorem exists_character (q : ℂˣ) {z : Λ} (hz : ∀ i, G.coroot i z = 0) :
    ∃ (χ : FreeLusztigRep G ℂ q) (w : χ.obj.V), w ∈ χ.obj.weight z ∧ w ≠ 0 ∧
      Module.finrank ℂ χ.obj.V = 1 :=
  ⟨⟨.ofCharacter G ℂ q hz ℂ, inferInstanceAs (Module.Finite ℂ ℂ),
    inferInstanceAs (Module.Free ℂ ℂ)⟩, (1 : ℂ), (singleDegree_self ℂ ℂ z).ge Submodule.mem_top,
      one_ne_zero (α := ℂ), Module.finrank_self ℂ⟩

variable {q : ℂˣ} [hq : Fact (G.IsFrobeniusOrder q)]

/-- **The twist by a one-dimensional object** is an automorphism of the small quantum group that
preserves its right integrals. -/
theorem exists_twist {χ : FreeLusztigRep G ℂ q} (hχ : Module.finrank ℂ χ.obj.V = 1) :
    ∃ τ : SmallHopf G q ≃ₐ[ℂ] SmallHopf G q,
      (∀ (V : FreeLusztigRep G ℂ q) h,
        rep (ModuliGenerators.tensorObj V χ) h = (rep V (τ h)).rTensor χ.obj.V) ∧
      ∀ l : SmallHopf G q →ₗ[ℂ] ℂ, Hopf.IsRightIntegralOn ℂ l → ∀ h, l (τ h) = l h := by
  have : Module.Finite ℂ χ.obj.V := χ.property.1
  obtain ⟨e⟩ := Module.nonempty_algEquiv_iff_finrank_eq_one.2
    (show Module.finrank ℂ (Module.End ℂ χ.obj.V) = 1 by rw [Module.finrank_linearMap, hχ])
  let f : SmallHopf G q →ₐ[ℂ] ℂ := e.symm.toAlgHom.comp (rep χ)
  have hf (h : SmallHopf G q) : rep χ h = f h • 1 := by
    refine (e.apply_symm_apply _).symm.trans ?_
    rw [← Algebra.algebraMap_eq_smul_one]
    exact e.commutes _
  exact ⟨.ofBijective (twist f) ⟨injective_twist f,
    LinearMap.surjective_of_injective (f := (twist f).toLinearMap) (injective_twist f)⟩,
    fun V h => (DFunLike.congr_fun (rep_tensorObj V χ) h).trans (tensorRep_eq_rTensor _ hf h),
    fun l hl => apply_twist hl f⟩

end StatementNotions.SmallHopf

end
