/-
The twists as automorphisms of a group with standard generators.
-/
import Canon.Lemmas.SU2Rep.Ergodicity.TwistFlow
import Canon.Lemmas.SU2Rep.StandardGenerators

/-!
# Twists as automorphisms of a group with standard generators

The twist of the tuple of standard generators along one of the curves, by the value of that curve,
extends to an automorphism, whose inverse is the twist by the inverse value.  Composing with it
twists the values of a homomorphism.  Combinations of these automorphisms carry one of the first
generators to each of the curves.

## Main results

* `SU2Rep.IsStandardGenerators.exists_twistAut`: the automorphism.
* `SU2Rep.IsStandardGenerators.exists_mulAut_curveValue`: each curve is the image of a first
  generator under an automorphism.
-/

open WittenVolume

namespace SU2Rep

variable {Γ : Type*} [Group Γ] {H : Type*} [Group H] {g : ℕ} {a b : Fin g → Γ}

/-- The tuple `a 0, b 0, …` indexed by handle and by position in the handle. -/
def standardTuple (a b : Fin g → Γ) : Fin g × Fin 2 → Γ := fun p => ![a p.1, b p.1] p.2

omit [Group Γ] in
/-- The first entry of a handle of the tuple. -/
@[simp] theorem standardTuple_zero (a b : Fin g → Γ) (i : Fin g) :
    standardTuple a b (i, 0) = a i := rfl

omit [Group Γ] in
/-- The second entry of a handle of the tuple. -/
@[simp] theorem standardTuple_one (a b : Fin g → Γ) (i : Fin g) :
    standardTuple a b (i, 1) = b i := rfl

/-- The relator of a tuple is the product of the commutators of its two halves. -/
theorem relator_eq_commutatorProd (x : Fin g × Fin 2 → Γ) :
    relator x g = commutatorProd (fun i => x (i, 0)) (fun i => x (i, 1)) g := rfl

/-- The values of a homomorphism on standard generators satisfy the relation. -/
theorem IsStandardGenerators.relator_comp_eq_one (hab : IsStandardGenerators a b) (ρ : Γ →* H) :
    relator (ρ ∘ standardTuple a b) g = 1 := by
  rw [relator_eq_commutatorProd]
  exact (map_commutatorProd ρ a b g).symm.trans (by rw [hab.commutatorProd_eq_one, map_one])

/-- A tuple that satisfies the relation is the tuple of values of a homomorphism. -/
theorem IsStandardGenerators.exists_hom_of_relator (hab : IsStandardGenerators a b)
    {x : Fin g × Fin 2 → H} (hx : relator x g = 1) :
    ∃ φ : Γ →* H, φ ∘ standardTuple a b = x := by
  have hB : FreeGroup.lift (Sum.elim (fun i => x (i, 0)) fun i => x (i, 1))
      (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
        (fun j : Fin g => FreeGroup.of (Sum.inr j)) g) = 1 := by
    rw [lift_commutatorProd, ← relator_eq_commutatorProd, hx]
  obtain ⟨φ, hφ⟩ := hab.exists_hom _ hB
  refine ⟨φ, funext fun p => ?_⟩
  obtain ⟨i, k⟩ := p
  fin_cases k
  · simpa using hφ (FreeGroup.of (Sum.inl i))
  · simpa using hφ (FreeGroup.of (Sum.inr i))

/-- Homomorphisms that agree on the tuple of standard generators are equal. -/
theorem IsStandardGenerators.hom_ext_tuple (hab : IsStandardGenerators a b) {φ ψ : Γ →* H}
    (h : φ ∘ standardTuple a b = ψ ∘ standardTuple a b) : φ = ψ := by
  refine hab.hom_ext ?_
  rintro (i | i)
  · exact congrFun h (i, 0)
  · exact congrFun h (i, 1)

/-- **The twist automorphism.**  For every twist curve there is an automorphism that sends the
standard generators to their twist by the value of the curve. -/
theorem IsStandardGenerators.exists_twistAut (hab : IsStandardGenerators a b) (T : TwistCurve g) :
    ∃ α : MulAut Γ,
      (α ∘ standardTuple a b =
        twistMove T (curveValue T (standardTuple a b)) (standardTuple a b)) ∧
      α.symm ∘ standardTuple a b =
        twistMove T (curveValue T (standardTuple a b))⁻¹ (standardTuple a b) := by
  set x := standardTuple a b with hx
  set γ := curveValue T x
  have hr : relator x g = 1 := by
    simpa using hab.relator_comp_eq_one (MonoidHom.id Γ)
  obtain ⟨φ, hφ⟩ := hab.exists_hom_of_relator (x := twistMove T γ x)
    ((relator_twistMove T (Commute.refl γ)).trans hr)
  obtain ⟨ψ, hψ⟩ := hab.exists_hom_of_relator (x := twistMove T γ⁻¹ x)
    ((relator_twistMove T (Commute.refl γ).inv_left).trans hr)
  have hφγ : φ γ = γ := by
    rw [map_curveValue, hφ, curveValue_twistMove T (Commute.refl γ)]
  have hψγ : ψ γ = γ := by
    rw [map_curveValue, hψ, curveValue_twistMove T (Commute.refl γ).inv_left]
  have h1 : φ.comp ψ = MonoidHom.id Γ := hab.hom_ext_tuple (by
    rw [MonoidHom.coe_comp, Function.comp_assoc, hψ, map_twistMove, map_inv, hφγ, hφ,
      twistMove_twistMove, inv_mul_cancel, twistMove_one]
    rfl)
  have h2 : ψ.comp φ = MonoidHom.id Γ := hab.hom_ext_tuple (by
    rw [MonoidHom.coe_comp, Function.comp_assoc, hφ, map_twistMove, hψγ, hψ,
      twistMove_twistMove, mul_inv_cancel, twistMove_one]
    rfl)
  exact ⟨MonoidHom.toMulEquiv φ ψ h2 h1, hφ, hψ⟩

/-- Composing a homomorphism with a twist automorphism twists its tuple of values by the value of
the curve. -/
theorem comp_comp_eq_twistMove {T : TwistCurve g} {α : MulAut Γ}
    (hα : α ∘ standardTuple a b =
      twistMove T (curveValue T (standardTuple a b)) (standardTuple a b)) (ρ : Γ →* H) :
    (ρ.comp α.toMonoidHom) ∘ standardTuple a b =
      twistMove T (curveValue T (ρ ∘ standardTuple a b)) (ρ ∘ standardTuple a b) := by
  rw [← map_curveValue, ← map_twistMove, ← hα]
  rfl

/-- An automorphism carries a first generator of a handle to the second one. -/
theorem IsStandardGenerators.exists_mulAut_apply_eq (hab : IsStandardGenerators a b) (i : Fin g) :
    ∃ α : MulAut Γ, α (a i) = b i := by
  obtain ⟨α, hα, -⟩ := hab.exists_twistAut (.first i)
  obtain ⟨β, -, hβ⟩ := hab.exists_twistAut (.second i)
  refine ⟨MulAut.conj (a i)⁻¹ * α * β.symm, ?_⟩
  have h1 : β.symm (a i) = a i * b i := by
    simpa [twistMove, curveValue] using congrFun hβ (i, 0)
  have h2 : α (a i) = a i := by simpa [twistMove, curveValue] using congrFun hα (i, 0)
  have h3 : α (b i) = b i * (a i)⁻¹ := by
    simpa [twistMove, curveValue] using congrFun hα (i, 1)
  simp [MulAut.mul_apply, h1, h2, h3, mul_assoc]

/-- **Each curve is the image of a first generator under an automorphism.** -/
theorem IsStandardGenerators.exists_mulAut_curveValue (hab : IsStandardGenerators a b)
    (T : TwistCurve g) :
    ∃ (α : MulAut Γ) (i : Fin g), α (a i) = curveValue T (standardTuple a b) := by
  cases T with
  | first i => exact ⟨1, i, rfl⟩
  | second i =>
    obtain ⟨α, hα⟩ := hab.exists_mulAut_apply_eq i
    exact ⟨α, i, hα⟩
  | mix i j hij =>
    have hne : i ≠ j := TwistCurve.ne_of_mix hij
    obtain ⟨α, hα, -⟩ := hab.exists_twistAut (.first i)
    obtain ⟨β, hβ, -⟩ := hab.exists_twistAut (.mix i j hij)
    refine ⟨(β * α)⁻¹, i, ?_⟩
    set γ := curveValue (.mix i j hij) (standardTuple a b)
    have hαγ : α γ = a i * γ := by
      have h : α γ = curveValue (.mix i j hij) (α ∘ standardTuple a b) :=
        map_curveValue α.toMonoidHom _ _
      rw [h, hα]
      simp [γ, curveValue, mixValue, twistMove, hne.symm, mul_assoc]
    have hβγ : β γ = γ := by
      have h : β γ = curveValue (.mix i j hij) (β ∘ standardTuple a b) :=
        map_curveValue β.toMonoidHom _ _
      rw [h, hβ, curveValue_twistMove _ (Commute.refl γ)]
    have hβa : β (a i) = a i * γ⁻¹ := by
      simpa [twistMove, hne, γ] using congrFun hβ (i, 0)
    have key : (β * α) γ = a i := by
      rw [MulAut.mul_apply, hαγ, map_mul, hβa, hβγ, inv_mul_cancel_right]
    rw [← key]
    exact (β * α).symm_apply_apply γ

end SU2Rep
