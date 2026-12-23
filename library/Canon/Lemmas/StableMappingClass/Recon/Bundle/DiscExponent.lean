/-
Every pair of two discs has its exponent given by the intersection form.
-/
import Canon.Lemmas.StableMappingClass.Kappa.Pushes
import Mathlib.Tactic.LinearCombination

/-!
# The exponents of two discs

In the quotient of `F * ⟨c⟩` that remembers the exponent of `c`, the exponents of `F` and, after
each `c`, those of `F` again, the relations `φ (R c) = R c` and `φ c = u⁻¹ c u` express the push
`u` through the exponents of `c` in the images of the generators.  As the form is invariant and
nondegenerate, these exponents are the intersection numbers with the push: the group of two discs
is the group of the pairs with exponents given by the form.

## Main results

* `StableMappingClass.Recon.formGroup_eq_discGroup`: the two groups are equal.
-/

open scoped commutatorElement
open Surface (surfaceRelator)
open Surface.Johnson (Homology wordStabilizer form expo genA genB)
open StableMappingClass.Kappa

noncomputable section

namespace StableMappingClass.Recon

variable {g : ℕ}

/-- The shears of two copies of an abelian group. -/
def shearAct (A : Type*) [AddCommGroup A] : Multiplicative ℤ →* MulAut (Multiplicative (A × A)) :=
  MonoidHom.mk'
    (fun n => AddEquiv.toMultiplicative
      { toFun := fun z => (z.1, z.2 + n.toAdd • z.1)
        invFun := fun z => (z.1, z.2 - n.toAdd • z.1)
        left_inv := fun _ => Prod.ext rfl (add_sub_cancel_right _ _)
        right_inv := fun _ => Prod.ext rfl (sub_add_cancel _ _)
        map_add' := fun z w => Prod.ext rfl ((congrArg (z.2 + w.2 + ·)
          (zsmul_add z.1 w.1 n.toAdd)).trans (add_add_add_comm _ _ _ _)) })
    fun m n => MulEquiv.ext fun z => Multiplicative.toAdd.injective (Prod.ext rfl
      ((congrArg ((Multiplicative.toAdd z).2 + ·) (add_zsmul (Multiplicative.toAdd z).1 m.toAdd
        n.toAdd)).trans ((congrArg _ (add_comm _ _)).trans (add_assoc _ _ _).symm)))

/-- The group of the exponents of a word before and after the loops round the disc. -/
abbrev ShearGroup (g : ℕ) : Type :=
  SemidirectProduct (Multiplicative (Homology g × Homology g)) (Multiplicative ℤ)
    (shearAct (Homology g))

/-- The exponents of a word in the shear group. -/
def shearHom (g : ℕ) : DiscFree g →* ShearGroup g :=
  FreeGroup.lift fun o => o.elim (SemidirectProduct.inr (Multiplicative.ofAdd 1))
    fun x => SemidirectProduct.inl (Multiplicative.ofAdd (Finsupp.single x 1, 0))

/-- The exponents of the surface generators after the loops round the disc, summed over these. -/
def shearExp (y : DiscFree g) : Homology g :=
  (Multiplicative.toAdd (shearHom g y).left).2

/-- The value of a shear. -/
theorem toAdd_shearAct (n : Multiplicative ℤ) (z : Multiplicative (Homology g × Homology g)) :
    Multiplicative.toAdd (shearAct (Homology g) n z) =
      ((Multiplicative.toAdd z).1,
        (Multiplicative.toAdd z).2 + n.toAdd • (Multiplicative.toAdd z).1) :=
  rfl

/-- The first coordinate is the exponent after forgetting the disc and the degree that of the
disc. -/
theorem shearHom_fst (y : DiscFree g) :
    (Multiplicative.toAdd (shearHom g y).left).1 = expo (forget y) ∧
      (shearHom g y).right = discExp y := by
  induction y using FreeGroup.induction_on with
  | C1 => simp
  | of o => cases o <;> simp [shearHom, forget, discExp, Surface.Johnson.expo_of]
  | inv_of o ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨?_, by simp [h2]⟩
    rw [map_inv, map_inv, Surface.Johnson.expo_inv, ← h1, SemidirectProduct.inv_left,
      toAdd_shearAct]
    rfl
  | mul a b ha hb =>
    refine ⟨?_, by rw [map_mul, map_mul, SemidirectProduct.mul_right, ha.2, hb.2]⟩
    rw [map_mul, map_mul, Surface.Johnson.expo_mul, ← ha.1, ← hb.1, SemidirectProduct.mul_left,
      toAdd_mul, toAdd_shearAct]
    rfl

/-- The crossed sum of a product. -/
theorem shearExp_mul (a b : DiscFree g) :
    shearExp (a * b) = shearExp a + shearExp b + (discExp a).toAdd • expo (forget b) := by
  rw [← (shearHom_fst a).2, ← (shearHom_fst b).1, shearExp, map_mul, SemidirectProduct.mul_left]
  rw [toAdd_mul, toAdd_shearAct, shearExp, shearExp, Prod.snd_add]
  abel_nf

@[simp] theorem shearExp_one : shearExp (1 : DiscFree g) = 0 := by simp [shearExp]

/-- The crossed sum of an inverse. -/
theorem shearExp_inv (a : DiscFree g) :
    shearExp a⁻¹ = -shearExp a + (discExp a).toAdd • expo (forget a) := by
  have h := shearExp_mul a⁻¹ a
  rw [inv_mul_cancel, shearExp_one, map_inv, toAdd_inv, neg_smul] at h
  linear_combination (norm := abel) -h

@[simp] theorem shearExp_disc : shearExp (disc : DiscFree g) = 0 := by
  simp [shearExp, shearHom, disc]

@[simp] theorem shearExp_incl (v : FreeGroup (Fin g ⊕ Fin g)) : shearExp (incl v) = 0 := by
  induction v using FreeGroup.induction_on with
  | C1 => simp
  | of x => simp [shearExp, shearHom, incl_of]
  | inv_of x ih => rw [map_inv, shearExp_inv, ih]; simp [forget, discExp, incl_of]
  | mul a b ha hb => rw [map_mul, shearExp_mul, ha, hb]; simp

/-- The crossed sum of a commutator. -/
theorem shearExp_commutator (a b : DiscFree g) : shearExp ⁅a, b⁆ =
    (discExp a).toAdd • expo (forget b) - (discExp b).toAdd • expo (forget a) := by
  rw [commutatorElement_def, shearExp_mul, shearExp_mul, shearExp_mul, shearExp_inv, shearExp_inv]
  simp only [map_mul, map_inv, Surface.Johnson.expo_inv, toAdd_mul, toAdd_inv]
  simp only [smul_neg, add_smul, neg_smul]
  abel

/-- Commutators of exponents vanish. -/
theorem commutatorElement_multiplicativeInt (a b : Multiplicative ℤ) : ⁅a, b⁆ = 1 := by
  rw [commutatorElement_def, mul_comm a b, mul_inv_cancel_right, mul_inv_cancel]

/-- The crossed sum of a product of commutators. -/
theorem shearExp_prod_commutator {n : ℕ} (a b : Fin n → DiscFree g) :
    shearExp (List.ofFn fun i => ⁅a i, b i⁆).prod =
      ∑ i, ((discExp (a i)).toAdd • expo (forget (b i)) -
        (discExp (b i)).toAdd • expo (forget (a i))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, shearExp_mul, ih, Fin.sum_univ_succ, shearExp_commutator,
      map_commutatorElement discExp, commutatorElement_multiplicativeInt, toAdd_one, zero_smul,
      add_zero]

/-- **Every pair of two discs has its exponents given by the form.** -/
theorem hasFormExponent_of_mem_discGroup {x : DiscPair g} (hx : x ∈ discGroup g) :
    HasFormExponent x := by
  set p := expo (pushPart x) with hp
  have hR : incl (surfaceRelator g) =
      (List.ofFn fun i : Fin g => ⁅incl (genA i), incl (genB i)⁆).prod := by
    simp only [surfaceRelator, ← commutatorElement_def, map_list_prod, List.map_ofFn,
      Function.comp_def, map_commutatorElement]
  have hsum : ∑ i, ((discExp (x.right (incl (genA i)))).toAdd • expo (forgetEnd x (genB i)) -
      (discExp (x.right (incl (genB i)))).toAdd • expo (forgetEnd x (genA i))) = -p := by
    have h0 : discExp (x.right (incl (surfaceRelator g))) = 1 := by
      simp only [hR, map_list_prod, List.map_ofFn, Function.comp_def, map_commutatorElement,
        commutatorElement_multiplicativeInt]
      simp
    have h := congrArg shearExp hx.1
    rw [map_mul, hx.2, shearExp_mul, h0, toAdd_one, zero_smul, add_zero, shearExp_mul,
      shearExp_mul, shearExp_inv, shearExp_disc, shearExp_mul, shearExp_incl, shearExp_disc,
      discExp_incl, toAdd_one, zero_smul] at h
    simp only [map_mul, map_inv, toAdd_mul, toAdd_inv, discExp_disc, toAdd_ofAdd, forget_disc,
      Surface.Johnson.expo_one, smul_zero, add_zero] at h
    rw [hR, map_list_prod, List.map_ofFn] at h
    simp only [Function.comp_def, map_commutatorElement, shearExp_prod_commutator] at h
    simp only [forgetEnd_apply]
    rw [hp, pushPart]
    simp only [add_smul, neg_smul, one_smul] at h
    linear_combination (norm := abel) h
  refine hasFormExponent_of_generators fun v => ?_
  have key := congrArg (form (expo (forgetEnd x (FreeGroup.of v)))) hsum
  simp only [map_sum, map_sub, map_zsmul, map_neg, form_forgetEnd hx, genA, genB,
    Surface.Johnson.expo_of, incl_of] at key
  rw [← hp]
  rcases v with j | j <;>
    · simp [Surface.Johnson.form_single, Surface.Johnson.J_entries, Finset.sum_ite_eq] at key ⊢
      linarith

/-- **The group of two discs is the group of the pairs with exponents given by the form.** -/
theorem formGroup_eq_discGroup (g : ℕ) : formGroup g = discGroup g :=
  le_antisymm (fun _ h => h.1) fun _ h => ⟨h, hasFormExponent_of_mem_discGroup h⟩

end StableMappingClass.Recon
