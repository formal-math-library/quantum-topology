/-
A potential of the intersection form on the free group.
-/
import Canon.Lemmas.StableMappingClass.Kappa.PushLift

/-!
# A potential of the intersection form

The intersection form of exponent vectors is the differential of a function on the free group: a
coordinate of a Heisenberg group.  Its value at the surface word is twice the genus.

## Main results

* `StableMappingClass.Kappa.exists_formPotential`.
-/

open scoped commutatorElement
open Surface (surfaceRelator)
open Surface.Johnson (Homology form expo genA genB)

noncomputable section

namespace StableMappingClass.Kappa

variable {g : ℕ}

/-- The differences of the values of a function with bilinear defect at a commutator. -/
theorem commutator_formPotential {q : FreeGroup (Fin g ⊕ Fin g) → ℤ}
    (hq : ∀ a b, form (expo a) (expo b) = q b - q (a * b) + q a)
    (a b : FreeGroup (Fin g ⊕ Fin g)) : q ⁅a, b⁆ = -2 * form (expo a) (expo b) := by
  have h1 : q 1 = 0 := by simpa using (hq 1 1).symm
  have hi : ∀ x, q x⁻¹ = -q x - form (expo x) (expo x) := fun x => by
    have h := hq x x⁻¹
    rw [mul_inv_cancel, h1] at h
    simp at h
    linarith
  have hs : ∀ u : Homology g, form u u = 0 := fun u => by linarith [form_flip u u]
  have e1 := hq a b
  have e2 := hq (a * b) a⁻¹
  have e3 := hq (a * b * a⁻¹) b⁻¹
  have f1 := form_flip (expo b) (expo a)
  simp only [Surface.Johnson.expo_mul, Surface.Johnson.expo_inv, map_add, map_neg,
    LinearMap.add_apply, LinearMap.neg_apply, hi, hs] at e2 e3
  rw [commutatorElement_def]
  linarith

/-- **A potential of the form.** -/
theorem exists_formPotential (g : ℕ) : ∃ q : FreeGroup (Fin g ⊕ Fin g) → ℤ,
    (∀ a b, form (expo a) (expo b) = q b - q (a * b) + q a) ∧
      q (surfaceRelator g) = 2 * g := by
  let shear : Multiplicative (Homology g) →* MulAut (Multiplicative (ℤ × Homology g)) :=
    MonoidHom.mk' (fun y =>
      { toFun := fun z => .ofAdd (z.toAdd.1 + form y.toAdd z.toAdd.2, z.toAdd.2)
        invFun := fun z => .ofAdd (z.toAdd.1 - form y.toAdd z.toAdd.2, z.toAdd.2)
        left_inv := fun z => by simp
        right_inv := fun z => by simp
        map_mul' := fun z z' => by
          rw [← ofAdd_add]
          refine congrArg Multiplicative.ofAdd (Prod.ext ?_ rfl)
          simp [map_add]
          ring }) fun y y' => MulEquiv.ext fun z => by
        refine congrArg Multiplicative.ofAdd (Prod.ext ?_ rfl)
        simp [map_add]
        ring_nf
  let f : FreeGroup (Fin g ⊕ Fin g) →* Multiplicative (ℤ × Homology g) ⋊[shear]
      Multiplicative (Homology g) :=
    FreeGroup.lift fun x => ⟨.ofAdd (0, expo (FreeGroup.of x)), .ofAdd (expo (FreeGroup.of x))⟩
  have hf : ∀ a, (f a).right.toAdd = expo a ∧ (f a).left.toAdd.2 = expo a := by
    intro a
    induction a using FreeGroup.induction_on with
    | C1 => simp
    | of x => simp [f]
    | inv_of x ih =>
      rw [map_inv, Surface.Johnson.expo_inv, SemidirectProduct.inv_right,
        SemidirectProduct.inv_left]
      refine ⟨by simp [ih.1], ?_⟩
      change -((f _).left.toAdd.2) = _
      rw [ih.2]
    | mul a b ha hb =>
      rw [map_mul, Surface.Johnson.expo_mul, SemidirectProduct.mul_right,
        SemidirectProduct.mul_left]
      refine ⟨by simp [ha.1, hb.1], ?_⟩
      change (f a).left.toAdd.2 + (f b).left.toAdd.2 = _
      rw [ha.2, hb.2]
  let q : FreeGroup (Fin g ⊕ Fin g) → ℤ := fun a => -(f a).left.toAdd.1
  have hq : ∀ a b, form (expo a) (expo b) = q b - q (a * b) + q a := by
    intro a b
    have h : (f (a * b)).left.toAdd.1 =
        (f a).left.toAdd.1 + ((f b).left.toAdd.1 + form (f a).right.toAdd (f b).left.toAdd.2) := by
      rw [map_mul, SemidirectProduct.mul_left]
      rfl
    simp only [q, h, (hf a).1, (hf b).2]
    ring
  refine ⟨q, hq, ?_⟩
  have hprod : ∀ l : List (FreeGroup (Fin g ⊕ Fin g)), (∀ x ∈ l, expo x = 0) →
      q l.prod = (l.map q).sum := by
    intro l
    induction l with
    | nil => intro; simp [q]
    | cons x l ih =>
      intro hl
      rw [List.prod_cons, List.map_cons, List.sum_cons,
        ← ih fun y hy => hl y (List.mem_cons_of_mem _ hy)]
      have h := hq x l.prod
      rw [hl x List.mem_cons_self, map_zero, LinearMap.zero_apply] at h
      linarith
  rw [surfaceRelator, hprod _ (fun x hx => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    simp), List.map_ofFn, List.sum_ofFn]
  have h2 : ∀ i, q ⁅genA i, genB (g := g) i⁆ = 2 := fun i => by
    rw [commutator_formPotential hq]
    simp [Surface.Johnson.form_single, Surface.Johnson.J_entries]
  simp only [commutatorElement_def, genA, genB] at h2
  simp only [Function.comp_apply]
  rw [Finset.sum_congr rfl fun i _ => h2 i]
  simp [mul_comm]

end StableMappingClass.Kappa
