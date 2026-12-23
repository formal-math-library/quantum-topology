/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Verlinde.Product
import Canon.Lemmas.Verlinde.LevelWeights
import Canon.Lemmas.Verlinde.Numbers
import Canon.Lemmas.Verlinde.AlcoveComplex.Characters
import Canon.Lemmas.Verlinde.AlcoveComplex.Product
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The Verlinde ring as the cokernel of the complex of the alcove

Let `C j` be the Cartan data of simple Lie algebras, `k j` levels and `ℓ j = k j + h j` the
shifted levels.  The function `σ ↦ A_x (t_σ) / A_ρ (t_σ)` of a weight `x` extends to a linear map
from the group of the weights to the functions on the weights of level `k`.  Its kernel is the
group of relations of the complex of the alcove and its image is the Verlinde ring.  For an
element `f` of the group ring invariant under the Weyl group it sends `e^ρ f` to the values of
`f`, so it is the quotient map of the representation ring onto the Verlinde ring.

* `Verlinde.AlcoveComplex.valueMap_single_add_rho`: the class of a weight.
* `Verlinde.AlcoveComplex.valueMap_shift`: the values of an invariant element.
* `Verlinde.AlcoveComplex.tupleCharacter`: the character of a tuple of weights.
* `Verlinde.AlcoveComplex.ker_valueMap`: the kernel.
* `Verlinde.AlcoveComplex.mem_range_valueMap_iff`: the image.
* `Verlinde.AlcoveComplex.exists_addEquiv_productRing`: the isomorphism with the cokernel.
-/

noncomputable section

namespace Verlinde.AlcoveComplex

open QuantumGroup QuantumGroup.CartanDatum

variable {J : Type*} [Fintype J] [DecidableEq J] {I : J → Type*} [∀ j, Fintype (I j)]
  [∀ j, DecidableEq (I j)] (C : ∀ j, CartanDatum (I j)) (k : J → ℕ)

/-- The shifted level `k + h^∨` of a factor. -/
def shiftedLevel (j : J) : ℕ :=
  k j + (C j).dualCoxeterNumber

/-- The shifted levels as integers. -/
def shiftedLevelInt (j : J) : ℤ :=
  (shiftedLevel C k j : ℤ)

/-- The Weyl vector of the product. -/
def productRho : ∀ j, I j → ℤ :=
  fun j => (C j).rho

/-- The character of a tuple of weights at the shifted levels, as a monoid homomorphism. -/
def productCharacter (y : ∀ j, I j → ℤ) : Multiplicative (∀ j, I j → ℤ) →* ℂ where
  toFun x := ∏ j, character (C j) (shiftedLevel C k j) (x.toAdd j) (y j)
  map_one' := Finset.prod_eq_one fun j _ => character_zero _ _
  map_mul' a b := by
    simp only [toAdd_mul, Pi.add_apply, character_add, Finset.prod_mul_distrib]

/-- The value at `y` of an element of the group ring of the weights of the product. -/
def productEval (y : ∀ j, I j → ℤ) : AddMonoidAlgebra ℤ (∀ j, I j → ℤ) →ₐ[ℤ] ℂ :=
  AddMonoidAlgebra.lift ℤ ℂ (∀ j, I j → ℤ) (productCharacter C k y)

/-- The product of the alternants of the factors. -/
def productAlternant (x y : ∀ j, I j → ℤ) : ℂ :=
  ∏ j, alternant (C j) (shiftedLevel C k j) (x j) (y j)

/-- The linear map sending a weight `x` to `σ ↦ A_x (t_σ) / A_ρ (t_σ)`. -/
def valueMap : ((∀ j, I j → ℤ) →₀ ℤ) →ₗ[ℤ] (∀ j, {σ // σ ∈ levelWeights (C j) (k j)}) → ℂ :=
  Finsupp.linearCombination ℤ fun x σ =>
    productAlternant C k x (fun j => (σ j).1 + (C j).rho) /
      productAlternant C k (productRho C) (fun j => (σ j).1 + (C j).rho)

/-- The reflection of a tuple of weights in a simple root of one factor, as an additive map. -/
def reflectionHom (w : Σ j, I j) : (∀ j, I j → ℤ) →+ (∀ j, I j → ℤ) where
  toFun x := Function.update x w.1 ((C w.1).simpleReflectionEquiv w.2 (x w.1))
  map_zero' := by rw [Pi.zero_apply, map_zero]; exact Function.update_eq_self w.1 (0 : ∀ j, I j → ℤ)
  map_add' a b := by rw [Pi.add_apply, map_add, Function.update_add]

/-- An element of the group ring is invariant when the simple reflections of all factors fix
it. -/
def IsInvariant (f : AddMonoidAlgebra ℤ (∀ j, I j → ℤ)) : Prop :=
  ∀ w : Σ j, I j, AddMonoidAlgebra.mapDomainRingHom ℤ (reflectionHom C w) f = f

/-- The translate `e^ρ f` of an element of the group ring, as a function on weights. -/
def rhoShift (f : AddMonoidAlgebra ℤ (∀ j, I j → ℤ)) : (∀ j, I j → ℤ) →₀ ℤ :=
  f.coeff.mapDomain (· + productRho C)

variable {C k} (hC : ∀ j, (C j).IsSimple)

include hC

omit [Fintype J] [DecidableEq J] [∀ j, DecidableEq (I j)] hC in
/-- A shifted level is positive. -/
theorem shiftedLevel_pos (j : J) : 0 < shiftedLevel C k j :=
  Nat.add_pos_right _ (Nat.succ_pos _)

omit [Fintype J] [DecidableEq J] [∀ j, DecidableEq (I j)] in
/-- A weight of level `k` is, after adding `ρ`, a weight of the open alcove. -/
theorem mem_levelWeights_iff_forall_wallValue_pos (j : J) (x : I j → ℤ) :
    x ∈ levelWeights (C j) (k j) ↔
      ∀ i, 0 < wallValue (C j) (shiftedLevel C k j : ℤ) i (x + (C j).rho) := by
  rw [← Finset.mem_coe, LevelWeights.coe_eq, levelWeights_eq_alcoveLong]
  constructor
  · rintro ⟨-, -, hdom, hlt⟩ (_ | i)
    · exact sub_pos.mpr hlt
    · have := hdom i
      simp only [wallValue, Pi.add_apply, rho]
      omega
  · intro h
    refine ⟨(hC j).1, (hC j).2.1, fun i => ?_, sub_pos.mp (h none)⟩
    have := h (some i)
    simp only [wallValue, Pi.add_apply, rho] at this
    omega

omit [DecidableEq J] in
/-- The denominator does not vanish on the weights of level `k`. -/
theorem productAlternant_rho_ne_zero (σ : ∀ j, {σ // σ ∈ levelWeights (C j) (k j)}) :
    productAlternant C k (productRho C) (fun j => (σ j).1 + (C j).rho) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => alternant_rho_ne_zero (hC j)
    ((mem_levelWeights_iff_forall_wallValue_pos hC j _).mp (σ j).2)

/-- The product of the alternants changes its sign under a reflection in a wall. -/
theorem productAlternant_productWallMap (w : Σ j, Option (I j)) (x y : ∀ j, I j → ℤ) :
    productAlternant C k (productWallMap C (shiftedLevelInt C k) w x) y =
      -productAlternant C k x y := by
  rw [productAlternant, productAlternant,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ w.1),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ w.1)]
  rw [productWallMap, Function.update_self, shiftedLevelInt,
    alternant_wallMap (hC _) (shiftedLevel_pos _).ne', neg_mul]
  refine congrArg (fun a => -(_ * a)) (Finset.prod_congr rfl fun j hj => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

omit [Fintype J] in
/-- A linear functional on the weights that changes its sign under the reflection in a wall
kills the invariants of that reflection. -/
theorem linearCombination_eq_zero_of_mem_relations {V : Type*} [AddCommGroup V]
    [IsAddTorsionFree V] (F : (∀ j, I j → ℤ) → V)
    (hF : ∀ w x, F (productWallMap C (shiftedLevelInt C k) w x) = -F x)
    {f : (∀ j, I j → ℤ) →₀ ℤ} (hf : f ∈ relations (invariants C (shiftedLevelInt C k))) :
    Finsupp.linearCombination ℤ F f = 0 := by
  suffices h : relations (invariants C (shiftedLevelInt C k)) ≤
      LinearMap.ker (Finsupp.linearCombination ℤ F) from h hf
  refine iSup_le fun w g hg => ?_
  have hinv : Function.Involutive (productWallMap C (shiftedLevelInt C k) w) := fun z => by
    rw [productWallMap, productWallMap, Function.update_self, wallMap_wallMap (hC _),
      Function.update_idem, Function.update_eq_self]
  have hfix : g.mapDomain (productWallMap C (shiftedLevelInt C k) w) = g := by
    ext z
    conv_lhs => rw [← hinv z, Finsupp.mapDomain_apply hinv.injective]
    exact hg w (Finset.mem_singleton_self w) z
  have hneg : Finsupp.linearCombination ℤ F g = -Finsupp.linearCombination ℤ F g := by
    conv_lhs => rw [← hfix, Finsupp.linearCombination_mapDomain]
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, ← Finsupp.sum_neg]
    exact Finsupp.sum_congr fun x _ => by rw [Function.comp_apply, hF, smul_neg]
  have h2 : (2 : ℕ) • Finsupp.linearCombination ℤ F g = 0 := by
    rw [two_nsmul]
    exact eq_neg_iff_add_eq_zero.mp hneg
  exact (smul_eq_zero_iff_right two_ne_zero).mp h2

/-- The kernel of the value map contains the relations. -/
theorem relations_le_ker_valueMap :
    relations (invariants C (shiftedLevelInt C k)) ≤ LinearMap.ker (valueMap C k) := by
  refine fun f hf => linearCombination_eq_zero_of_mem_relations hC _ (fun w x => ?_) hf
  funext σ
  rw [productAlternant_productWallMap hC, neg_div, Pi.neg_apply]

omit [Fintype J] [DecidableEq J] [∀ j, DecidableEq (I j)] hC in
/-- The weights with nonzero coefficients of an element of the part supported on the open alcove
are weights of the open alcove. -/
theorem forall_wallValue_pos_of_supported {g : (∀ j, I j → ℤ) →₀ ℤ}
    (hg : g ∈ Finsupp.supported ℤ ℤ {y : ∀ j, I j → ℤ | ∀ j, (∀ i, 0 < y j i) ∧
      (C j).corootPairing (C j).highestRoot (y j) < shiftedLevelInt C k j})
    {x : ∀ j, I j → ℤ} (hx : g x ≠ 0) (j : J) (i : Option (I j)) :
    0 < wallValue (C j) (shiftedLevel C k j : ℤ) i (x j) := by
  obtain ⟨h1, h2⟩ := hg (Finsupp.mem_support_iff.mpr hx) j
  cases i with
  | some i => exact h1 i
  | none => exact sub_pos.mpr h2

/-- **Independence of the classes of level `k`.**  The value map is injective on the weights of
the open alcove. -/
theorem eq_zero_of_valueMap_eq_zero {g : (∀ j, I j → ℤ) →₀ ℤ}
    (hg : g ∈ Finsupp.supported ℤ ℤ {y : ∀ j, I j → ℤ | ∀ j, (∀ i, 0 < y j i) ∧
      (C j).corootPairing (C j).highestRoot (y j) < shiftedLevelInt C k j})
    (h : valueMap C k g = 0) : g = 0 := by
  classical
  have : ∀ j, Finite (C j).weylGroup := fun j => (hC j).1.finite_weylGroup
  have : ∀ j, Fintype (C j).weylGroup := fun j => Fintype.ofFinite _
  let L : ((∀ j, I j → ℤ) →₀ ℤ) →ₗ[ℤ] ℂ := Finsupp.linearCombination ℤ
    fun y => ∑ x ∈ g.support, (g x : ℂ) * productAlternant C k x y
  have hsymm : ∀ x y, productAlternant C k x y = productAlternant C k y x := fun x y =>
    Finset.prod_congr rfl fun j _ => alternant_comm _ _ _
  have hL : L = 0 := by
    rw [← LinearMap.ker_eq_top, eq_top_iff,
      ← (isCompl_alcove_relations hC (ℓ := shiftedLevelInt C k)
        (fun j => Int.natCast_pos.mpr (shiftedLevel_pos j))).sup_eq_top]
    refine sup_le ?_ fun f hf => linearCombination_eq_zero_of_mem_relations hC _ (fun w y => ?_) hf
    · rw [Finsupp.supported_eq_span_single, Submodule.span_le]
      rintro _ ⟨y, hy, rfl⟩
      have hmem : ∀ j, y j - (C j).rho ∈ levelWeights (C j) (k j) := fun j => by
        rw [mem_levelWeights_iff_forall_wallValue_pos hC, sub_add_cancel]
        exact fun i => i.rec (sub_pos.mpr (hy j).2) (hy j).1
      have h1 := congrFun h fun j => ⟨_, hmem j⟩
      simp only [valueMap, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
        zsmul_eq_mul, Pi.mul_apply, Pi.intCast_apply, Pi.zero_apply, sub_add_cancel,
        ← mul_div_assoc, ← Finset.sum_div, div_eq_zero_iff] at h1
      have hne := productAlternant_rho_ne_zero hC fun j => ⟨_, hmem j⟩
      simp only [sub_add_cancel] at hne
      simpa [L] using h1.resolve_right hne
    · rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x _ => by
        rw [hsymm, productAlternant_productWallMap hC, hsymm, mul_neg]
  let v : g.support × (∀ j, (C j).weylGroup) → (∀ j, I j → ℤ) := fun p j =>
    ((p.2 j : (I j → ℤ) ≃ₗ[ℤ] (I j → ℤ))) (p.1.1 j)
  have hinj : Function.Injective fun p => productCharacter C k (v p) := by
    intro p q hpq
    have hj : ∀ j, (p.2 j : (I j → ℤ) ≃ₗ[ℤ] (I j → ℤ)) = (q.2 j : (I j → ℤ) ≃ₗ[ℤ] (I j → ℤ)) ∧
        p.1.1 j = q.1.1 j := by
      intro j
      refine eq_of_character_eq (hC j) (p.2 j).2 (q.2 j).2
        (forall_wallValue_pos_of_supported hg (Finsupp.mem_support_iff.mp p.1.2) j)
        (forall_wallValue_pos_of_supported hg (Finsupp.mem_support_iff.mp q.1.2) j)
        fun y => ?_
      have h1 := DFunLike.congr_fun hpq (Multiplicative.ofAdd (Pi.single j y))
      simp only [productCharacter, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd] at h1
      rw [Fintype.prod_eq_single j fun j' hj' => by
          rw [Pi.single_eq_of_ne hj', character_zero],
        Fintype.prod_eq_single j fun j' hj' => by
          rw [Pi.single_eq_of_ne hj', character_zero],
        Pi.single_eq_same] at h1
      rwa [character_comm, character_comm _ _ y]
    exact Prod.ext (Subtype.ext (funext fun j => (hj j).2))
      (funext fun j => Subtype.ext (hj j).1)
  have hind : LinearIndependent ℂ fun p => (productCharacter C k (v p) : _ → ℂ) :=
    (linearIndependent_monoidHom (Multiplicative (∀ j, I j → ℤ)) ℂ).comp _ hinj
  rw [Fintype.linearIndependent_iff] at hind
  have hcoef := hind (fun p => (g p.1.1 : ℂ) *
    ∏ j, (((LinearEquiv.det (p.2 j : (I j → ℤ) ≃ₗ[ℤ] (I j → ℤ)) : ℤˣ) : ℤ) : ℂ)) <| by
    funext z
    have h1 := LinearMap.congr_fun hL (Finsupp.single z.toAdd 1)
    simp only [L, Finsupp.linearCombination_single, one_smul, LinearMap.zero_apply] at h1
    rw [Finset.sum_apply, Fintype.sum_prod_type, Pi.zero_apply, ← h1,
      ← Finset.sum_attach g.support]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, productAlternant, alternant, finsum_eq_sum_of_fintype]
    rw [Fintype.prod_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.prod_mul_distrib, mul_assoc]
    refine congrArg (_ * ·) (congrArg (_ * ·) ?_)
    exact Finset.prod_congr rfl fun j _ => character_comm _ _ _
  ext x
  by_contra hx
  have := hcoef (⟨x, Finsupp.mem_support_iff.mpr hx⟩, 1)
  simp only [Pi.one_apply, Subgroup.coe_one, map_one, Units.val_one, Int.cast_one,
    Finset.prod_const_one, mul_one, Int.cast_eq_zero] at this
  exact hx this

/-- **The kernel of the value map is the group of relations.** -/
theorem ker_valueMap :
    LinearMap.ker (valueMap C k) = relations (invariants C (shiftedLevelInt C k)) := by
  refine le_antisymm (fun f hf => ?_) (relations_le_ker_valueMap hC)
  obtain ⟨g, hg, r, hr, rfl⟩ := Submodule.mem_sup.mp
    ((isCompl_alcove_relations hC (ℓ := shiftedLevelInt C k)
      (fun j => Int.natCast_pos.mpr (shiftedLevel_pos j))).sup_eq_top.ge
        (Submodule.mem_top (x := f)))
  have hg0 : valueMap C k g = 0 := by
    have h1 : valueMap C k (g + r) = 0 := hf
    rwa [map_add, relations_le_ker_valueMap hC hr, add_zero] at h1
  rwa [eq_zero_of_valueMap_eq_zero hC hg hg0, zero_add]

omit [DecidableEq J] in
/-- The value map sends `x + ρ` to the class of `x`. -/
theorem valueMap_single_add_rho (x : ∀ j, I j → ℤ) :
    valueMap C k (Finsupp.single (x + productRho C) 1) = productClass C k x := by
  funext σ
  rw [valueMap, Finsupp.linearCombination_single, one_smul, div_eq_iff
    (productAlternant_rho_ne_zero hC σ), productAlternant, productAlternant, productClass,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Pi.add_apply, productRho, ← lift_weylAlternant (hC j),
    ← (hC j).1.weylAlternant_rho_mul_weylCharacter, map_mul, lift_weylAlternant (hC j),
    mul_comm]
  congr 1
  rw [AddMonoidAlgebra.lift_apply, simpleClass]
  refine Finsupp.sum_congr fun μ _ => ?_
  rw [torusCharacter_eq_character, zsmul_eq_mul]
  rfl

omit [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] hC in
/-- An invariant element is fixed by the action of a tuple of elements of the Weyl groups. -/
theorem mapDomainRingHom_of_isInvariant {f : AddMonoidAlgebra ℤ (∀ j, I j → ℤ)}
    (hf : IsInvariant C f) (w : ∀ j, (C j).weylGroup) :
    AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.pi fun j =>
        ((w j : (I j → ℤ) ≃ₗ[ℤ] (I j → ℤ)) : (I j → ℤ) →+ (I j → ℤ)).comp
          (Pi.evalAddMonoidHom _ j)) f = f := by
  classical
  suffices h : ∀ s : Finset J, AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.pi fun j =>
      if j ∈ s then ((w j : (I j → ℤ) ≃ₗ[ℤ] (I j → ℤ)) : (I j → ℤ) →+ (I j → ℤ)).comp
        (Pi.evalAddMonoidHom _ j) else Pi.evalAddMonoidHom _ j) f = f by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (AddMonoidHom.pi fun j => if j ∈ (∅ : Finset J) then
        ((w j : (I j → ℤ) ≃ₗ[ℤ] (I j → ℤ)) : (I j → ℤ) →+ (I j → ℤ)).comp
          (Pi.evalAddMonoidHom _ j) else Pi.evalAddMonoidHom _ j) =
        AddMonoidHom.id (∀ j, I j → ℤ) := by
      refine AddMonoidHom.ext fun x => funext fun j => ?_
      simp
    rw [h0, AddMonoidAlgebra.mapDomainRingHom_id, RingHom.id_apply]
  | @insert a s ha ih =>
    have hone : ∀ v ∈ (C a).weylGroup, ∀ g : (∀ j, I j → ℤ) →+ (∀ j, I j → ℤ),
        (∀ x, g x = Function.update x a (v (x a))) →
        AddMonoidAlgebra.mapDomainRingHom ℤ g f = f := by
      intro v hv
      refine (C a).weylGroup_induction (p := fun v => ∀ g : (∀ j, I j → ℤ) →+ (∀ j, I j → ℤ),
        (∀ x, g x = Function.update x a (v (x a))) →
        AddMonoidAlgebra.mapDomainRingHom ℤ g f = f) ?_ ?_ hv
      · intro g hg
        have hid : g = AddMonoidHom.id _ := AddMonoidHom.ext fun x => by
          rw [hg, LinearEquiv.coe_one, id_eq, Function.update_eq_self, AddMonoidHom.id_apply]
        rw [hid, AddMonoidAlgebra.mapDomainRingHom_id, RingHom.id_apply]
      · intro i u _ ihu g hg
        let g' : (∀ j, I j → ℤ) →+ (∀ j, I j → ℤ) :=
          { toFun := fun x => Function.update x a (u (x a))
            map_zero' := by rw [Pi.zero_apply, map_zero]; exact Function.update_eq_self a (0 : ∀ j, I j → ℤ)
            map_add' := fun p q => by rw [Pi.add_apply, map_add, Function.update_add] }
        have hgg : g = (reflectionHom C ⟨a, i⟩).comp g' := AddMonoidHom.ext fun x => by
          simp [hg, g', reflectionHom, LinearEquiv.mul_apply]
        rw [hgg, AddMonoidAlgebra.mapDomainRingHom_comp, RingHom.comp_apply,
          ihu g' fun _ => rfl, hf ⟨a, i⟩]
    let g : (∀ j, I j → ℤ) →+ (∀ j, I j → ℤ) :=
      { toFun := fun x => Function.update x a ((w a : (I a → ℤ) ≃ₗ[ℤ] (I a → ℤ)) (x a))
        map_zero' := by rw [Pi.zero_apply, map_zero]; exact Function.update_eq_self a (0 : ∀ j, I j → ℤ)
        map_add' := fun p q => by rw [Pi.add_apply, map_add, Function.update_add] }
    have hcomp : (AddMonoidHom.pi fun j => if j ∈ insert a s then
        ((w j : (I j → ℤ) ≃ₗ[ℤ] (I j → ℤ)) : (I j → ℤ) →+ (I j → ℤ)).comp
          (Pi.evalAddMonoidHom _ j) else Pi.evalAddMonoidHom _ j) = g.comp
        (AddMonoidHom.pi fun j => if j ∈ s then
          ((w j : (I j → ℤ) ≃ₗ[ℤ] (I j → ℤ)) : (I j → ℤ) →+ (I j → ℤ)).comp
            (Pi.evalAddMonoidHom _ j) else Pi.evalAddMonoidHom _ j) := by
      refine AddMonoidHom.ext fun x => funext fun j => ?_
      by_cases hj : j = a
      · subst hj
        simp [g, ha]
      · by_cases hs : j ∈ s <;> simp [g, hj, hs]
    rw [hcomp, AddMonoidAlgebra.mapDomainRingHom_comp, RingHom.comp_apply, ih,
      hone _ (w a).2 g fun _ => rfl]

/-- **The values of an invariant element.**  The value map sends `e^ρ f` to the values of `f`. -/
theorem valueMap_shift {f : AddMonoidAlgebra ℤ (∀ j, I j → ℤ)} (hf : IsInvariant C f)
    (σ : ∀ j, {σ // σ ∈ levelWeights (C j) (k j)}) :
    valueMap C k (rhoShift C f) σ = productEval C k (fun j => (σ j).1 + (C j).rho) f := by
  classical
  have : ∀ j, Finite (C j).weylGroup := fun j => (hC j).1.finite_weylGroup
  have : ∀ j, Fintype (C j).weylGroup := fun j => Fintype.ofFinite _
  set y : ∀ j, I j → ℤ := fun j => (σ j).1 + (C j).rho with hy
  have hA : ∀ x, productAlternant C k x y = ∑ w : ∀ j, (C j).weylGroup,
      (∏ j, (((LinearEquiv.det (w j : (I j → ℤ) ≃ₗ[ℤ] (I j → ℤ)) : ℤˣ) : ℤ) : ℂ)) *
        productCharacter C k y (Multiplicative.ofAdd
          fun j => (w j : (I j → ℤ) ≃ₗ[ℤ] (I j → ℤ)) (x j)) := by
    intro x
    simp only [productAlternant, alternant, finsum_eq_sum_of_fintype, Fintype.prod_sum,
      Finset.prod_mul_distrib]
    rfl
  have hsum : valueMap C k (rhoShift C f) σ =
      (f.coeff.sum fun x m => (m : ℂ) * productAlternant C k (x + productRho C) y) /
        productAlternant C k (productRho C) y := by
    rw [valueMap, rhoShift, Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply,
      Finsupp.sum, Finset.sum_apply, Finsupp.sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ => by
      rw [Pi.smul_apply, zsmul_eq_mul, Function.comp_apply, mul_div_assoc]
  rw [hsum, div_eq_iff (productAlternant_rho_ne_zero hC σ), hA (productRho C), Finset.mul_sum]
  have hkey : ∀ w : ∀ j, (C j).weylGroup,
      productEval C k y f * productCharacter C k y (Multiplicative.ofAdd
          fun j => (w j : (I j → ℤ) ≃ₗ[ℤ] (I j → ℤ)) (productRho C j)) =
        f.coeff.sum fun x m => (m : ℂ) * productCharacter C k y (Multiplicative.ofAdd
          fun j => (w j : (I j → ℤ) ≃ₗ[ℤ] (I j → ℤ)) ((x + productRho C) j)) := by
    intro w
    conv_lhs => rw [← mapDomainRingHom_of_isInvariant hf w]
    rw [productEval, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.lift_apply,
      AddMonoidAlgebra.coeff_mapDomain, Finsupp.sum_mapDomain_index,
      Finsupp.sum_mul]
    rotate_left
    · exact fun _ => zero_smul _ _
    · exact fun _ _ _ => add_smul _ _ _
    refine Finsupp.sum_congr fun x _ => ?_
    rw [zsmul_eq_mul, mul_assoc, ← map_mul, ← ofAdd_add]
    refine congrArg (fun a => _ * productCharacter C k y (Multiplicative.ofAdd a)) (funext fun j => ?_)
    simp [map_add]
  calc
    (f.coeff.sum fun x m => (m : ℂ) * productAlternant C k (x + productRho C) y) =
        ∑ w : ∀ j, (C j).weylGroup,
          (∏ j, (((LinearEquiv.det (w j : (I j → ℤ) ≃ₗ[ℤ] (I j → ℤ)) : ℤˣ) : ℤ) : ℂ)) *
            f.coeff.sum fun x m => (m : ℂ) * productCharacter C k y (Multiplicative.ofAdd
              fun j => (w j : (I j → ℤ) ≃ₗ[ℤ] (I j → ℤ)) ((x + productRho C) j)) := by
      simp only [hA, Finsupp.sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _
    _ = _ := Finset.sum_congr rfl fun w _ => by rw [← hkey w, mul_left_comm]

variable (C) in
/-- The character of a tuple of weights: the product of the Weyl characters of the factors, each
placed on its factor. -/
def tupleCharacter (x : ∀ j, I j → ℤ) : AddMonoidAlgebra ℤ (∀ j, I j → ℤ) :=
  ∏ j, AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.single (fun j => I j → ℤ) j)
    ((C j).weylCharacter (x j))

omit [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] hC in
/-- The character of a tuple of weights is invariant. -/
theorem isInvariant_tupleCharacter (x : ∀ j, I j → ℤ) :
    IsInvariant C (tupleCharacter C x) := fun w => by
  let e : ∀ j, (I j → ℤ) →+ (∀ j, I j → ℤ) := fun j => AddMonoidHom.single (fun j => I j → ℤ) j
  rw [tupleCharacter, map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← RingHom.comp_apply, ← AddMonoidAlgebra.mapDomainRingHom_comp]
  obtain ⟨a, i⟩ := w
  by_cases hj : j = a
  · subst hj
    have hcomp : (reflectionHom C ⟨j, i⟩).comp (e j) =
        (e j).comp ((C j).simpleReflectionEquiv i : (I j → ℤ) →+ (I j → ℤ)) := by
      refine AddMonoidHom.ext fun v => ?_
      simp [reflectionHom, e, Pi.single, Function.update_idem]
    rw [hcomp, AddMonoidAlgebra.mapDomainRingHom_comp, RingHom.comp_apply,
      AddMonoidAlgebra.mapDomainRingHom_apply]
    congr 1
    exact mapDomain_weylCharacter (C j) ⟨_, (C j).simpleReflectionEquiv_mem i⟩ (x j)
  · have hcomp : (reflectionHom C ⟨a, i⟩).comp (e j) = e j := by
      refine AddMonoidHom.ext fun v => funext fun b => ?_
      by_cases hb : b = a
      · subst hb
        simp [reflectionHom, e, Pi.single_eq_of_ne (Ne.symm hj), simpleReflection]
      · simp [reflectionHom, e, hb]
    rw [hcomp]

omit hC in
/-- The values of the character of a tuple of weights are those of its class. -/
theorem productEval_tupleCharacter (x : ∀ j, I j → ℤ)
    (σ : ∀ j, {σ // σ ∈ levelWeights (C j) (k j)}) :
    productEval C k (fun j => (σ j).1 + (C j).rho) (tupleCharacter C x) = productClass C k x σ := by
  rw [tupleCharacter, map_prod, productClass]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [productEval, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.lift_apply,
    AddMonoidAlgebra.coeff_mapDomain, Finsupp.sum_mapDomain_index,
    simpleClass]
  rotate_left
  · exact fun _ => zero_smul _ _
  · exact fun _ _ _ => add_smul _ _ _
  refine Finsupp.sum_congr fun μ _ => ?_
  rw [zsmul_eq_mul, torusCharacter_eq_character]
  refine congrArg (_ * ·) ?_
  simp only [productCharacter, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
    AddMonoidHom.single_apply]
  rw [Fintype.prod_eq_single j fun j' hj' => by rw [Pi.single_eq_of_ne hj', character_zero],
    Pi.single_eq_same]
  rfl

omit hC in
/-- Every class of a dominant weight is the value of an invariant element. -/
theorem exists_isInvariant_productClass (x : ∀ j, I j → ℤ) :
    ∃ f, IsInvariant C f ∧
      ∀ σ : ∀ j, {σ // σ ∈ levelWeights (C j) (k j)},
        productEval C k (fun j => (σ j).1 + (C j).rho) f = productClass C k x σ :=
  ⟨tupleCharacter C x, isInvariant_tupleCharacter x, productEval_tupleCharacter x⟩

/-- **The image of the value map is the Verlinde ring.** -/
theorem mem_range_valueMap_iff (g : (∀ j, {σ // σ ∈ levelWeights (C j) (k j)}) → ℂ) :
    g ∈ LinearMap.range (valueMap C k) ↔ g ∈ productRing C k := by
  constructor
  · rintro ⟨f, rfl⟩
    obtain ⟨a, ha, r, hr, rfl⟩ := Submodule.mem_sup.mp
      ((isCompl_alcove_relations hC (ℓ := shiftedLevelInt C k)
        (fun j => Int.natCast_pos.mpr (shiftedLevel_pos j))).sup_eq_top.ge
          (Submodule.mem_top (x := f)))
    rw [map_add, relations_le_ker_valueMap hC hr, add_zero, ← Finsupp.sum_single a, map_finsuppSum]
    refine sum_mem fun y hy => ?_
    simp only
    rw [← Finsupp.smul_single_one, map_smul]
    refine zsmul_mem (Subring.subset_closure (?_ : valueMap C k (Finsupp.single y 1) ∈ _)) _
    refine ⟨y - productRho C, fun j => ?_, ?_⟩
    · refine (mem_levelWeights_iff_forall_wallValue_pos hC j _).mpr fun i => ?_
      rw [Pi.sub_apply, productRho, sub_add_cancel]
      exact forall_wallValue_pos_of_supported ha (Finsupp.mem_support_iff.mp hy) j i
    · rw [← valueMap_single_add_rho hC, sub_add_cancel]
  · intro hg
    suffices h : ∃ f, IsInvariant C f ∧ ∀ σ : ∀ j, {σ // σ ∈ levelWeights (C j) (k j)},
        productEval C k (fun j => (σ j).1 + (C j).rho) f = g σ by
      obtain ⟨f, hf, hfg⟩ := h
      exact ⟨rhoShift C f, funext fun σ => (valueMap_shift hC hf σ).trans (hfg σ)⟩
    induction hg using Subring.closure_induction with
    | mem g hg =>
      obtain ⟨x, -, rfl⟩ := hg
      exact exists_isInvariant_productClass x
    | zero => exact ⟨0, fun w => map_zero _, fun σ => map_zero _⟩
    | one => exact ⟨1, fun w => map_one _, fun σ => map_one _⟩
    | add a b _ _ ha hb =>
      obtain ⟨f, hf, hfa⟩ := ha
      obtain ⟨f', hf', hfb⟩ := hb
      exact ⟨f + f', fun w => by rw [map_add, hf w, hf' w], fun σ => by
        rw [map_add, hfa, hfb, Pi.add_apply]⟩
    | neg a _ ha =>
      obtain ⟨f, hf, hfa⟩ := ha
      exact ⟨-f, fun w => by rw [map_neg, hf w], fun σ => by rw [map_neg, hfa, Pi.neg_apply]⟩
    | mul a b _ _ ha hb =>
      obtain ⟨f, hf, hfa⟩ := ha
      obtain ⟨f', hf', hfb⟩ := hb
      exact ⟨f * f', fun w => by rw [map_mul, hf w, hf' w], fun σ => by
        rw [map_mul, hfa, hfb, Pi.mul_apply]⟩

/-- **The Verlinde ring is the top cohomology of the complex of the alcove.**  The cokernel of
the invariants of the single walls is the Verlinde ring, by a map that sends `x + ρ` to the
class of `x` and `e^ρ f`, for an invariant `f`, to the values of `f`. -/
theorem exists_addEquiv_productRing :
    ∃ e : (((∀ j, I j → ℤ) →₀ ℤ) ⧸ relations (invariants C (shiftedLevelInt C k))) ≃+
        productRing C k,
      (∀ x, (e (Submodule.Quotient.mk (Finsupp.single (x + productRho C) 1))).1 =
        productClass C k x) ∧
      ∀ f, IsInvariant C f → ∀ σ, (e (Submodule.Quotient.mk (rhoShift C f))).1 σ =
        productEval C k (fun j => (σ j).1 + (C j).rho) f := by
  let φ := (Submodule.quotEquivOfEq _ _ (ker_valueMap (k := k) hC).symm).trans
    (valueMap C k).quotKerEquivRange
  let r : LinearMap.range (valueMap C k) ≃+ productRing C k :=
    { toFun := fun g => ⟨g.1, (mem_range_valueMap_iff hC g.1).mp g.2⟩
      invFun := fun g => ⟨g.1, (mem_range_valueMap_iff hC g.1).mpr g.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  refine ⟨φ.toAddEquiv.trans r, fun x => ?_, fun f hf σ => ?_⟩
  · exact valueMap_single_add_rho hC x
  · exact valueMap_shift hC hf σ

end Verlinde.AlcoveComplex
