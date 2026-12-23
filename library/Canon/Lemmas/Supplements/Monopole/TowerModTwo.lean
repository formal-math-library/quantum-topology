/-
Homology modulo two where the integral homology is a free module with an endomorphism.
-/
import Canon.Lemmas.HeegaardFloer.PolynomialHomology
import Mathlib.Algebra.CharP.Two

/-!
# Reduction modulo two of free homology

Let `δ` be a differential of a free abelian group and `U` an endomorphism that commutes with it.  If
the homology is isomorphic, as a module over the polynomials in `U`, to a free abelian group with an
endomorphism `W`, then the homology of the reductions modulo two is isomorphic to the reduction of
that group with `W`.

## Main result

* `Supplements.Monopole.nonempty_polynomialHomology_modTwo`
-/

open scoped Polynomial
open Function Polynomial HeegaardFloer HeegaardFloer.PolynomialHomology

noncomputable section

namespace Supplements.Monopole

/-- An additive isomorphism that commutes with the variable is linear over `F₂[X]`. -/
theorem nonempty_linearEquiv_of_map_X_smul {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module (ZMod 2)[X] A] [Module (ZMod 2)[X] B] (g : A ≃+ B)
    (h : ∀ a, g ((X : (ZMod 2)[X]) • a) = (X : (ZMod 2)[X]) • g a) :
    Nonempty (A ≃ₗ[(ZMod 2)[X]] B) := by
  refine ⟨g.toLinearEquiv fun P a => ?_⟩
  induction P using Polynomial.induction_on generalizing a with
  | C r =>
    obtain rfl | rfl : r = 0 ∨ r = 1 := by
      revert r
      decide
    · simp
    · simp
  | add p q hp hq => rw [add_smul, add_smul, map_add, hp, hq]
  | monomial n r ih =>
    rw [pow_succ', mul_left_comm, mul_smul, h, ih, smul_smul]

variable {M M₂ N N₂ : Type*} [AddCommGroup M] [AddCommGroup M₂] [Module (ZMod 2) M₂]
  [AddCommGroup N] [AddCommGroup N₂] [Module (ZMod 2) N₂] {U δ : Module.End ℤ M}
  {U₂ δ₂ : Module.End (ZMod 2) M₂} {W : Module.End ℤ N} {W₂ : Module.End (ZMod 2) N₂}

/-- **Free homology modulo two.**  If the integral homology is a torsion free group with an
endomorphism `W`, the homology of the reductions modulo two is the reduction of that group. -/
theorem nonempty_polynomialHomology_modTwo (h : Commute U δ) (h₂ : Commute U₂ δ₂)
    (hδ : ∀ v, δ (δ v) = 0) {r : M →+ M₂} (hr : Surjective r)
    (hk : ∀ v, r v = 0 → ∃ u, 2 • u = v) (ht : ∀ v : M, 2 • v = 0 → v = 0)
    (hU : ∀ v, r (U v) = U₂ (r v)) (hδr : ∀ v, r (δ v) = δ₂ (r v))
    {s : N →+ N₂} (hs : Surjective s) (hk' : ∀ v, s v = 0 ↔ ∃ u, 2 • u = v)
    (ht' : ∀ v : N, 2 • v = 0 → v = 0) (hW : ∀ v, s (W v) = W₂ (s v))
    (e : polynomialHomology U δ ≃ₗ[ℤ[X]] Module.AEval' W) :
    Nonempty (polynomialHomology U₂ δ₂ ≃ₗ[(ZMod 2)[X]] Module.AEval' W₂) := by
  have hz {v : M} (hv : δ v = 0) : δ₂ (r v) = 0 := by rw [← hδr, hv, map_zero]
  have h2 (v : M₂) : 2 • v = 0 := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod 2)]
    exact zero_smul _ v
  let b : LinearMap.ker δ →+ N :=
    AddMonoidHom.mk' (fun v => (Module.AEval'.of W).symm (e (cycleClass h v.1 v.2))) fun v w => by
      rw [← map_add, ← map_add]
      rfl
  let f₁ : LinearMap.ker δ →+ polynomialHomology U₂ δ₂ :=
    AddMonoidHom.mk' (fun v => cycleClass h₂ (r v.1) (hz v.2)) fun v w =>
      congrArg Submodule.Quotient.mk (Subtype.ext
        (congrArg (Module.AEval'.of U₂) (map_add r v.1 w.1)))
  let f₂ : LinearMap.ker δ →+ Module.AEval' W₂ :=
    (Module.AEval'.of W₂).toAddEquiv.toAddMonoidHom.comp (s.comp b)
  have hb0 {v} : b v = 0 ↔ v.1 ∈ LinearMap.range δ := by
    rw [← cycleClass_eq_zero h (hv := v.2), ← e.map_eq_zero_iff]
    exact (Module.AEval'.of W).symm.map_eq_zero_iff
  have hb (x : N) : ∃ v, b v = x := by
    obtain ⟨v, hv, hx⟩ := exists_cycleClass_eq h (e.symm (Module.AEval'.of W x))
    refine ⟨⟨v, hv⟩, ?_⟩
    simp only [b, AddMonoidHom.mk'_apply, hx, LinearEquiv.apply_symm_apply,
      LinearEquiv.symm_apply_apply]
  have hf₁ : Surjective f₁ := fun z => by
    obtain ⟨w, hw, rfl⟩ := exists_cycleClass_eq h₂ z
    obtain ⟨x, rfl⟩ := hr w
    obtain ⟨y, hy⟩ := hk (δ x) (by rw [hδr, hw])
    have hy0 : δ y = 0 := ht _ (by rw [← map_nsmul, hy, hδ])
    obtain ⟨u, rfl⟩ := hb0 (v := ⟨y, hy0⟩).1 (ht' _ (by
      rw [← map_nsmul, hb0]
      exact ⟨x, hy.symm⟩))
    have hx : δ (x - 2 • u) = 0 := by rw [map_sub, map_nsmul, hy, sub_self]
    refine ⟨⟨x - 2 • u, hx⟩, cycleClass_eq h₂ (hv := hz hx) ?_⟩
    rw [map_sub, map_nsmul, h2, sub_zero, sub_self]
    exact zero_mem _
  have hf₂ : Surjective f₂ := (Module.AEval'.of W₂).surjective.comp (hs.comp hb)
  have hf (v) : f₁ v = 0 ↔ f₂ v = 0 := by
    refine (cycleClass_eq_zero h₂ (hv := hz v.2)).trans (Iff.trans ⟨?_, ?_⟩
      ((Module.AEval'.of W₂).map_eq_zero_iff.trans (hk' _)).symm)
    · rintro ⟨w, hw⟩
      obtain ⟨x, rfl⟩ := hr w
      obtain ⟨y, hy⟩ := hk (v.1 - δ x) (by rw [map_sub, hδr, hw, sub_self])
      have hy0 : δ y = 0 := ht _ (by rw [← map_nsmul, hy, map_sub, hδ, v.2, sub_zero])
      refine ⟨b ⟨y, hy0⟩, ?_⟩
      rw [← map_nsmul, eq_comm, ← sub_eq_zero, ← map_sub, hb0]
      refine ⟨x, ?_⟩
      change δ x = v.1 - 2 • y
      rw [hy, sub_sub_cancel]
    · rintro ⟨u, hu⟩
      obtain ⟨y, rfl⟩ := hb u
      rw [← map_nsmul, eq_comm, ← sub_eq_zero, ← map_sub, hb0] at hu
      obtain ⟨x, hx⟩ := hu
      refine ⟨r x, ?_⟩
      rw [← hδr, hx]
      change r (v.1 - 2 • y.1) = r v.1
      rw [map_sub, map_nsmul, h2, sub_zero]
  -- the isomorphism
  let g := (QuotientAddGroup.quotientKerEquivOfSurjective f₁ hf₁).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq (M := f₁.ker) (N := f₂.ker) (AddSubgroup.ext hf)).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective f₂ hf₂))
  have hg (v) : g (f₁ v) = f₂ v := by
    have h1 : (QuotientAddGroup.quotientKerEquivOfSurjective f₁ hf₁).symm (f₁ v) =
        QuotientAddGroup.mk v := by
      rw [AddEquiv.symm_apply_eq]
      rfl
    simp only [g, AddEquiv.trans_apply, h1]
    rfl
  refine nonempty_linearEquiv_of_map_X_smul g fun z => ?_
  obtain ⟨v, rfl⟩ := hf₁ z
  have hv : δ (U v) = 0 := by
    rw [← Module.End.mul_apply, ← h.eq, Module.End.mul_apply, v.2, map_zero]
  have h3 : (X : (ZMod 2)[X]) • f₁ v = f₁ ⟨U v, hv⟩ := by
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    refine (Module.AEval'.X_smul_of _ _).trans (congrArg (Module.AEval'.of U₂) ?_)
    exact (hU v.1).symm
  have h4 : (X : ℤ[X]) • cycleClass h v.1 v.2 = cycleClass h (U v) hv :=
    congrArg Submodule.Quotient.mk (Subtype.ext (Module.AEval'.X_smul_of _ _))
  have h5 : b ⟨U v, hv⟩ = W (b v) := by
    have h6 : Module.AEval'.of W (b v) = e (cycleClass h v.1 v.2) := LinearEquiv.apply_symm_apply _ _
    refine (Module.AEval'.of W).injective ?_
    rw [← Module.AEval'.X_smul_of, h6, ← map_smul, h4]
    exact LinearEquiv.apply_symm_apply _ _
  rw [h3, hg, hg]
  change Module.AEval'.of W₂ (s (b ⟨U v, hv⟩)) = X • Module.AEval'.of W₂ (s (b v))
  rw [h5, hW, Module.AEval'.X_smul_of]

end Supplements.Monopole
