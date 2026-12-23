/-
Representations of the group with two elements: even and odd parts.
-/
import Canon.Lemmas.TensorCat.Vec
import Canon.Lemmas.TensorCat.Functor
import Mathlib.RepresentationTheory.FDRep
import Mathlib.CategoryTheory.Action.Monoidal
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.ObjectProperty.Basic
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Tactic.LinearCombination

/-!
# Parity of representations of the group with two elements

The group with two elements is taken as the units `ℤˣ = {1, -1}` of the integers, and its
finite-dimensional representations over a field `k` as Mathlib's `FDRep k ℤˣ`. A
representation is even when `-1` acts as the identity and odd when `-1` acts as minus the
identity. This file proves:

* the tensor product of representations of parities `u` and `u'` has parity `u * u'`, and
  the unit representation is even;
* when `2 ≠ 0` in `k`, there is no non-zero morphism between representations of different
  parities, and every representation is the direct sum of an even and an odd one;
* the representations of a given parity are closed under finite direct sums and
  isomorphisms and contain the zero objects;
* for each parity there is a non-zero representation of that parity;
* the even representations form a monoidal subcategory of `FDRep k ℤˣ`, and forgetting the
  action is a tensor equivalence from it to the category of finite-dimensional vector
  spaces (`isTensorEquivalent_vec_even`);
* when `2 ≠ 0` in `k`, no full and faithful functor that preserves zero morphisms goes from
  `FDRep k ℤˣ` to finite-dimensional vector spaces, so that `FDRep k ℤˣ` is not tensor
  equivalent to any full monoidal subcategory of vector spaces
  (`not_isTensorEquivalent_rep_subcategory_vec`).

This file supplies a real example for tests of gradings
of tensor categories by groups.
-/

open CategoryTheory MonoidalCategory Limits

universe u

noncomputable section

namespace TensorCat.RepParity

variable {k : Type u} [Field k]

section General

variable {G : Type} [Group G]

/-- The linear map underlying a morphism of finite-dimensional representations. -/
def lin {V W : FDRep k G} (f : V ⟶ W) : V →ₗ[k] W := f.hom.hom.hom

/-- The linear map of a morphism commutes with the action of every group element. -/
theorem lin_comm {V W : FDRep k G} (f : V ⟶ W) (g : G) (v : V) :
    lin f (V.ρ g v) = W.ρ g (lin f v) :=
  congrArg (fun t => t.hom.hom v) (f.comm g)

/-- Two morphisms of representations with the same linear map are equal. -/
theorem hom_ext_lin {V W : FDRep k G} {f g : V ⟶ W} (h : lin f = lin g) : f = g :=
  Action.Hom.ext (FGModuleCat.hom_ext h)

/-- The linear map of an identity morphism is the identity. -/
theorem lin_id (V : FDRep k G) : lin (𝟙 V) = LinearMap.id := rfl

/-- The linear map of a composite is the composite of the linear maps. -/
theorem lin_comp {U V W : FDRep k G} (f : U ⟶ V) (g : V ⟶ W) :
    lin (f ≫ g) = (lin g).comp (lin f) := rfl

/-- The linear map of the zero morphism is zero. -/
theorem lin_zero (V W : FDRep k G) : lin (0 : V ⟶ W) = 0 := rfl

/-- The linear map of a sum of morphisms is the sum of the linear maps. -/
theorem lin_add {V W : FDRep k G} (f g : V ⟶ W) : lin (f + g) = lin f + lin g := rfl

/-- The linear map of a scalar multiple of a morphism. -/
theorem lin_smul {V W : FDRep k G} (c : k) (f : V ⟶ W) : lin (c • f) = c • lin f := rfl

/-- The linear map of a finite sum of morphisms is the sum of the linear maps. -/
theorem lin_sum {V W : FDRep k G} {J : Type*} (s : Finset J) (f : J → (V ⟶ W)) :
    lin (∑ j ∈ s, f j) = ∑ j ∈ s, lin (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lin_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, lin_add, ih]

/-- A morphism of representations from an equivariant linear map. -/
def mkHom {V W : FDRep k G} (f : V →ₗ[k] W) (h : ∀ g v, f (V.ρ g v) = W.ρ g (f v)) : V ⟶ W where
  hom := FGModuleCat.ofHom f
  comm g := by
    apply FGModuleCat.hom_ext
    ext v
    exact h g v

/-- The linear map of the morphism made from an equivariant linear map is that map. -/
theorem lin_mkHom {V W : FDRep k G} (f : V →ₗ[k] W) (h : ∀ g v, f (V.ρ g v) = W.ρ g (f v)) :
    lin (mkHom f h) = f := rfl

/-- A group element acts on a tensor product of representations by the tensor product of its
actions on the factors. -/
theorem tensor_ρ_apply (V W : FDRep k G) (g : G) :
    (V ⊗ W).ρ g = TensorProduct.map (V.ρ g) (W.ρ g) := rfl

/-- Every group element acts as the identity on the unit representation. -/
theorem unit_ρ_apply (g : G) (x : (𝟙_ (FDRep k G) : FDRep k G)) :
    (𝟙_ (FDRep k G) : FDRep k G).ρ g x = x := rfl

/-- Every vector of a zero object is zero. -/
theorem eq_zero_of_isZero {V : FDRep k G} (h : IsZero V) (v : V) : v = 0 := by
  have h1 : 𝟙 V = 0 := (IsZero.iff_id_eq_zero V).1 h
  have h2 : lin (𝟙 V) v = lin (0 : V ⟶ V) v := by rw [h1]
  simpa [lin_id, lin_zero] using h2

/-- A representation all of whose vectors are zero is a zero object. -/
theorem isZero_of_forall_eq_zero {V : FDRep k G} (h : ∀ v : V, v = 0) : IsZero V := by
  rw [IsZero.iff_id_eq_zero]
  apply hom_ext_lin
  ext v
  rw [h v]
  simp

end General

section Parity

variable (k)

/-- The sign character of the group of units of the integers, with values in `k`. -/
def signChar : ℤˣ →* k := (Int.castRingHom k).toMonoidHom.comp (Units.coeHom ℤ)

/-- The sign character sends `1` to `1`. -/
theorem signChar_one : signChar k 1 = 1 := map_one _

/-- The sign character sends `-1` to `-1`. -/
theorem signChar_neg_one : signChar k (-1) = -1 := by
  simp [signChar]

/-- The square of a value of the sign character is `1`. -/
theorem signChar_mul_self (u : ℤˣ) : signChar k u * signChar k u = 1 := by
  rw [← map_mul, ← sq, Int.units_sq, map_one]

/-- Representations of the two-element group on which the non-trivial element acts by the
sign of `u`: the even representations for `u = 1`, the odd ones for `u = -1`. -/
def parity (u : ℤˣ) : ObjectProperty (FDRep k ℤˣ) :=
  fun V => ∀ v : V, V.ρ (-1) v = signChar k u • v

variable {k}

/-- A representation isomorphic to one of parity `u` has parity `u`. -/
theorem parity_of_iso {u : ℤˣ} {V W : FDRep k ℤˣ} (e : V ≅ W) (h : parity k u V) :
    parity k u W := by
  intro w
  have hw : lin e.hom (lin e.inv w) = w := congrArg (fun t => lin t w) e.inv_hom_id
  rw [← hw, ← lin_comm, h, map_smul]

/-- A zero object has every parity. -/
theorem parity_of_isZero (u : ℤˣ) {V : FDRep k ℤˣ} (h : IsZero V) : parity k u V := by
  intro v
  rw [eq_zero_of_isZero h v]
  simp

/-- The unit representation is even. -/
theorem parity_unit : parity k 1 (𝟙_ (FDRep k ℤˣ)) := by
  intro v
  rw [signChar_one, one_smul]
  rfl

/-- The tensor product of representations of parities `u` and `u'` has parity `u * u'`. -/
theorem parity_tensor {u u' : ℤˣ} {V W : FDRep k ℤˣ} (hV : parity k u V) (hW : parity k u' W) :
    parity k (u * u') (V ⊗ W) := by
  intro x
  have key : (V ⊗ W).ρ (-1) = (signChar k (u * u')) • LinearMap.id := by
    rw [tensor_ρ_apply]
    apply TensorProduct.ext'
    intro v w
    simp only [TensorProduct.map_tmul, LinearMap.smul_apply, LinearMap.id_coe, id_eq]
    rw [hV v, hW w, TensorProduct.smul_tmul_smul, map_mul]
  rw [key]
  rfl

/-- When `2 ≠ 0` in `k`, every morphism between representations of different parities is
zero. -/
theorem hom_eq_zero_of_parity_ne (h2 : (2 : k) ≠ 0) {u u' : ℤˣ} (huu : u ≠ u')
    {V W : FDRep k ℤˣ} (hV : parity k u V) (hW : parity k u' W) (f : V ⟶ W) : f = 0 := by
  apply hom_ext_lin
  ext v
  rw [lin_zero]
  have h1 : lin f (V.ρ (-1) v) = W.ρ (-1) (lin f v) := lin_comm f (-1) v
  rw [hV v, hW (lin f v), map_smul] at h1
  have hne : signChar k u - signChar k u' ≠ 0 := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or u' with rfl | rfl
    · exact absurd rfl huu
    · rw [signChar_one, signChar_neg_one]; intro h; apply h2; linear_combination h
    · rw [signChar_one, signChar_neg_one]; intro h; apply h2; linear_combination -h
    · exact absurd rfl huu
  have h3 : (signChar k u - signChar k u') • lin f v = 0 := by
    rw [sub_smul, h1, sub_self]
  simpa using (smul_eq_zero.1 h3).resolve_left hne

/-- The representations of a given parity are closed under finite direct sums: the point of a
bilimit bicone on finitely many representations of parity `u` has parity `u`. -/
theorem parity_of_bicone {u : ℤˣ} {J : Type*} [Fintype J] {Y : J → FDRep k ℤˣ} (b : Bicone Y)
    (hb : b.IsBilimit) (hY : ∀ j, parity k u (Y j)) : parity k u b.pt := by
  classical
  intro x
  have total : ∀ y : b.pt, y = ∑ j, lin (b.ι j) (lin (b.π j) y) := by
    intro y
    have h := congrArg (fun t => lin t y) (IsBilimit.total hb)
    simp only [lin_sum, lin_comp, lin_id, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.id_apply] at h
    exact h.symm
  conv_lhs => rw [total x]
  rw [map_sum]
  conv_rhs => rw [total x]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← lin_comm, hY j, map_smul]

end Parity

section Decomposition

variable (k)

/-- The character of the two-element group attached to `u`: trivial for `u = 1`, the sign
character for `u = -1`. -/
def charOf (u : ℤˣ) : ℤˣ →* k := if u = 1 then 1 else signChar k

/-- Every character sends `1` to `1`. -/
theorem charOf_one_right (u : ℤˣ) : charOf k u 1 = 1 := map_one _

/-- The character attached to `u` sends `-1` to the sign of `u`. -/
theorem charOf_neg_one_right (u : ℤˣ) : charOf k u (-1) = signChar k u := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp [charOf, signChar_one]
  · have h : ¬ ((-1 : ℤˣ) = 1) := by decide
    simp [charOf, h]

/-- The representation of the two-element group on a vector space `E` by the scalars of a
character `χ`. -/
def scalarRep (χ : ℤˣ →* k) (E : Type u) [AddCommGroup E] [Module k E] [Module.Finite k E] :
    FDRep k ℤˣ :=
  FDRep.of ((algebraMap k (Module.End k E)).toMonoidHom.comp χ)

variable {k}

/-- In a scalar representation the group element `g` acts as multiplication by `χ g`. -/
theorem scalarRep_ρ_apply (χ : ℤˣ →* k) (E : Type u) [AddCommGroup E] [Module k E]
    [Module.Finite k E] (g : ℤˣ) (x : E) :
    (scalarRep k χ E).ρ g x = χ g • x := rfl

/-- A morphism out of a scalar representation, from a linear map that intertwines the scalars
of the character with the action on the target. -/
def homOfScalarRep (χ : ℤˣ →* k) (E : Type u) [AddCommGroup E] [Module k E] [Module.Finite k E]
    (W : FDRep k ℤˣ) (f : E →ₗ[k] W) (h : ∀ g x, f (χ g • x) = W.ρ g (f x)) :
    scalarRep k χ E ⟶ W where
  hom := FGModuleCat.ofHom f
  comm g := by
    apply FGModuleCat.hom_ext
    ext x
    exact h g x

/-- A morphism into a scalar representation, from a linear map that intertwines the action on
the source with the scalars of the character. -/
def homToScalarRep (χ : ℤˣ →* k) (E : Type u) [AddCommGroup E] [Module k E] [Module.Finite k E]
    (V : FDRep k ℤˣ) (f : V →ₗ[k] E) (h : ∀ g v, f (V.ρ g v) = χ g • f v) :
    V ⟶ scalarRep k χ E where
  hom := FGModuleCat.ofHom f
  comm g := by
    apply FGModuleCat.hom_ext
    ext x
    exact h g x

/-- The eigenspace of the non-trivial element for the sign of `u`. -/
def eigen (V : FDRep k ℤˣ) (u : ℤˣ) : Submodule k V :=
  LinearMap.ker (V.ρ (-1) - signChar k u • LinearMap.id)

/-- A vector lies in the eigenspace exactly when `-1` multiplies it by the sign of `u`. -/
theorem mem_eigen {V : FDRep k ℤˣ} {u : ℤˣ} {v : V} :
    v ∈ eigen V u ↔ V.ρ (-1) v = signChar k u • v := by
  simp [eigen, sub_eq_zero]

/-- The element `-1` acts as an involution. -/
theorem ρ_neg_one_sq (V : FDRep k ℤˣ) (v : V) : V.ρ (-1) (V.ρ (-1) v) = v := by
  have h : V.ρ ((-1) * (-1)) = V.ρ (-1) * V.ρ (-1) := map_mul _ _ _
  have h1 : ((-1 : ℤˣ) * (-1)) = 1 := by decide
  rw [h1, map_one] at h
  exact (congrArg (fun t => t v) h).symm

/-- The element `1` acts as the identity. -/
theorem ρ_one (V : FDRep k ℤˣ) (v : V) : V.ρ 1 v = v := by
  rw [map_one]; rfl

/-- The vector `(v + sign(u) • (-1)·v) / 2` lies in the eigenspace for the sign of `u`. -/
theorem proj_mem_eigen (V : FDRep k ℤˣ) (u : ℤˣ) (v : V) :
    (2⁻¹ : k) • (v + signChar k u • V.ρ (-1) v) ∈ eigen V u := by
  rw [mem_eigen, map_smul, map_add, map_smul, ρ_neg_one_sq, smul_comm (signChar k u) (2⁻¹ : k),
    smul_add (signChar k u), smul_smul, signChar_mul_self, one_smul, add_comm]

/-- The homogeneous part of parity `u` of a representation: the eigenspace, with the two-element
group acting through the character attached to `u`. -/
def part (V : FDRep k ℤˣ) (u : ℤˣ) : FDRep k ℤˣ := scalarRep k (charOf k u) (eigen V u)

/-- The part of parity `u` of a representation has parity `u`. -/
theorem parity_part (V : FDRep k ℤˣ) (u : ℤˣ) : parity k u (part V u) := by
  intro x
  have h := scalarRep_ρ_apply (charOf k u) (eigen V u) (-1) x
  rw [charOf_neg_one_right] at h
  exact h

/-- The inclusion of the part of parity `u`. -/
def partι (V : FDRep k ℤˣ) (u : ℤˣ) : part V u ⟶ V :=
  homOfScalarRep (charOf k u) (eigen V u) V (eigen V u).subtype (by
    intro g x
    rcases Int.units_eq_one_or g with rfl | rfl
    · rw [charOf_one_right, one_smul, ρ_one]
    · rw [charOf_neg_one_right, map_smul]
      exact (mem_eigen.1 x.2).symm)

/-- The linear projection onto the eigenspace for the sign of `u`:
`v ↦ (v + sign(u) • (-1)·v) / 2`. -/
def projLin (V : FDRep k ℤˣ) (u : ℤˣ) : V →ₗ[k] eigen V u :=
  LinearMap.codRestrict (eigen V u) ((2⁻¹ : k) • (LinearMap.id + signChar k u • V.ρ (-1)))
    (proj_mem_eigen V u)

/-- The formula for the projection onto an eigenspace. -/
theorem projLin_apply_coe (V : FDRep k ℤˣ) (u : ℤˣ) (v : V) :
    (projLin V u v : V) = (2⁻¹ : k) • (v + signChar k u • V.ρ (-1) v) := rfl

/-- The projection onto the part of parity `u`. -/
def partπ (V : FDRep k ℤˣ) (u : ℤˣ) : V ⟶ part V u :=
  homToScalarRep (charOf k u) (eigen V u) V (projLin V u) (by
    intro g v
    apply Subtype.ext
    rw [Submodule.coe_smul, projLin_apply_coe, projLin_apply_coe]
    rcases Int.units_eq_one_or g with rfl | rfl
    · rw [charOf_one_right, one_smul, ρ_one]
    · rw [charOf_neg_one_right, ρ_neg_one_sq, smul_comm (signChar k u) (2⁻¹ : k),
        smul_add (signChar k u), smul_smul, signChar_mul_self, one_smul, add_comm])

/-- When `2 ≠ 0`, including a part and projecting back onto it is the identity. -/
theorem partι_partπ_self (V : FDRep k ℤˣ) (h2 : (2 : k) ≠ 0) (u : ℤˣ) :
    partι V u ≫ partπ V u = 𝟙 (part V u) := by
  apply hom_ext_lin
  apply LinearMap.ext
  intro x
  show projLin V u ((eigen V u).subtype x) = x
  apply Subtype.ext
  rw [projLin_apply_coe]
  have hx : V.ρ (-1) ((eigen V u).subtype x) = signChar k u • (eigen V u).subtype x :=
    mem_eigen.1 x.2
  rw [hx, smul_smul, signChar_mul_self, one_smul, ← two_smul k ((eigen V u).subtype x), smul_smul,
    inv_mul_cancel₀ h2, one_smul]
  rfl

/-- Including one part and projecting onto the other is zero. -/
theorem partι_partπ_of_ne (V : FDRep k ℤˣ) {u u' : ℤˣ} (h : u ≠ u') :
    partι V u ≫ partπ V u' = 0 := by
  apply hom_ext_lin
  apply LinearMap.ext
  intro x
  show projLin V u' ((eigen V u).subtype x) = 0
  apply Subtype.ext
  rw [projLin_apply_coe]
  have hx : V.ρ (-1) ((eigen V u).subtype x) = signChar k u • (eigen V u).subtype x :=
    mem_eigen.1 x.2
  have hs : signChar k u' * signChar k u = -1 := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or u' with rfl | rfl
    · exact absurd rfl h
    · simp [signChar_one, signChar_neg_one]
    · simp [signChar_one, signChar_neg_one]
    · exact absurd rfl h
  rw [hx, smul_smul, hs, neg_one_smul, add_neg_cancel, smul_zero]
  rfl

/-- When `2 ≠ 0`, the projections onto the even and the odd part followed by the inclusions
add up to the identity. -/
theorem partπ_partι_total (V : FDRep k ℤˣ) (h2 : (2 : k) ≠ 0) :
    ∑ u : ℤˣ, partπ V u ≫ partι V u = 𝟙 V := by
  have huniv : (Finset.univ : Finset ℤˣ) = {1, -1} := by decide
  have hne : (1 : ℤˣ) ≠ -1 := by decide
  rw [huniv, Finset.sum_pair hne]
  apply hom_ext_lin
  apply LinearMap.ext
  intro v
  show (projLin V 1 v : V) + (projLin V (-1) v : V) = v
  rw [projLin_apply_coe, projLin_apply_coe, signChar_one, signChar_neg_one, ← smul_add]
  have : v + (1 : k) • V.ρ (-1) v + (v + (-1 : k) • V.ρ (-1) v) = (2 : k) • v := by
    rw [one_smul, neg_one_smul, two_smul]; abel
  rw [this, smul_smul, inv_mul_cancel₀ h2, one_smul]

/-- When `2 ≠ 0`, a representation of the two-element group with the inclusions of and the
projections onto its even and odd parts. -/
def parityBicone (V : FDRep k ℤˣ) (h2 : (2 : k) ≠ 0) : Bicone (part V) where
  pt := V
  π := partπ V
  ι := partι V
  ι_π := by
    intro j j'
    by_cases h : j = j'
    · subst h
      rw [dif_pos rfl, eqToHom_refl]
      exact partι_partπ_self V h2 j
    · rw [dif_neg h]
      exact partι_partπ_of_ne V h

/-- The bicone of the even and odd parts is a biproduct. -/
def parityBiconeIsBilimit (V : FDRep k ℤˣ) (h2 : (2 : k) ≠ 0) : (parityBicone V h2).IsBilimit :=
  isBilimitOfTotal _ (partπ_partι_total V h2)

/-- The decomposition of a representation of the two-element group into its even and odd
parts, indexed by a finite ordinal: every representation is isomorphic to the point of a
bilimit bicone on representations of pure parity. -/
theorem exists_parity_decomposition (h2 : (2 : k) ≠ 0) (V : FDRep k ℤˣ) :
    ∃ (n : ℕ) (g : Fin n → ℤˣ) (Y : Fin n → FDRep k ℤˣ) (b : Bicone Y),
      (∀ i, parity k (g i) (Y i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (V ≅ b.pt) := by
  let e : Fin (Fintype.card ℤˣ) ≃ ℤˣ := (Fintype.equivFin ℤˣ).symm
  refine ⟨Fintype.card ℤˣ, e, part V ∘ e, (parityBicone V h2).whisker e, ?_, ?_, ?_⟩
  · intro i
    exact parity_part V (e i)
  · exact ⟨((parityBicone V h2).whiskerIsBilimitIff e).symm (parityBiconeIsBilimit V h2)⟩
  · exact ⟨Iso.refl _⟩

end Decomposition

section Scalar

variable (k)

/-- The scalar representation of a character on a non-zero space is not a zero object. -/
theorem not_isZero_scalarRep (χ : ℤˣ →* k) (E : Type u) [AddCommGroup E] [Module k E]
    [Module.Finite k E] [Nontrivial E] : ¬ IsZero (scalarRep k χ E) := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  exact hx (eq_zero_of_isZero h x)

/-- The scalar representation of the character attached to `u` has parity `u`. -/
theorem parity_scalarRep (u : ℤˣ) (E : Type u) [AddCommGroup E] [Module k E]
    [Module.Finite k E] : parity k u (scalarRep k (charOf k u) E) := by
  intro x
  have h := scalarRep_ρ_apply (charOf k u) E (-1) x
  rw [charOf_neg_one_right] at h
  exact h

/-- For each parity there is a non-zero representation of that parity: the ground field with
the two-element group acting through the corresponding character. -/
theorem exists_parity_not_isZero (u : ℤˣ) : ∃ X : FDRep k ℤˣ, parity k u X ∧ ¬ IsZero X :=
  ⟨scalarRep k (charOf k u) k, parity_scalarRep k u k, not_isZero_scalarRep k (charOf k u) k⟩

/-- The unit representation is not a zero object. -/
theorem not_isZero_unit : ¬ IsZero (𝟙_ (FDRep k ℤˣ)) := by
  intro h
  have h1 : (1 : k) = 0 := eq_zero_of_isZero (V := 𝟙_ (FDRep k ℤˣ)) h (1 : k)
  exact one_ne_zero h1

end Scalar

section Vec

/-- Between two finite-dimensional vector spaces that are not zero there is a non-zero
morphism. -/
theorem exists_hom_ne_zero_of_not_isZero {V W : FGModuleCat.{u} k} (hV : ¬ IsZero V)
    (hW : ¬ IsZero W) : ∃ g : V ⟶ W, g ≠ 0 := by
  rw [fgModuleCat_isZero_iff_finrank] at hV hW
  have hW' : ¬ Subsingleton W := fun h => hW (Module.finrank_zero_iff.2 h)
  obtain ⟨w, hw⟩ : ∃ w : W, w ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hW' ⟨fun a b => by rw [hcon a, hcon b]⟩
  let b := Module.finBasis k V
  have i : Fin (Module.finrank k V) := ⟨0, Nat.pos_of_ne_zero hV⟩
  refine ⟨FGModuleCat.ofHom (b.constr k fun _ => w), ?_⟩
  intro h
  rw [fgModuleCat_hom_eq_zero_iff] at h
  have h1 := LinearMap.congr_fun h (b i)
  change (b.constr k fun _ => w) (b i) = 0 at h1
  rw [Module.Basis.constr_basis] at h1
  exact hw h1

end Vec

section NoEmbedding

/-- When `2 ≠ 0` in `k`, there is no full and faithful functor preserving zero morphisms from
the representations of the two-element group to vector spaces: the unit and the sign
representation are non-zero with no non-zero morphism between them, which cannot happen for
two non-zero vector spaces. -/
theorem not_full_faithful_rep_vec (h2 : (2 : k) ≠ 0) (H : FDRep k ℤˣ ⥤ FGModuleCat.{u} k)
    [H.Full] [H.Faithful] [H.PreservesZeroMorphisms] : False := by
  have key : ∀ A : FDRep k ℤˣ, ¬ IsZero A → ¬ IsZero (H.obj A) := by
    intro A hA hHA
    apply hA
    rw [IsZero.iff_id_eq_zero]
    apply H.map_injective
    rw [H.map_id, H.map_zero]
    exact (IsZero.iff_id_eq_zero _).1 hHA
  obtain ⟨B, hB, hB0⟩ := exists_parity_not_isZero k (-1)
  obtain ⟨g, hg⟩ := exists_hom_ne_zero_of_not_isZero (key _ (not_isZero_unit k)) (key B hB0)
  obtain ⟨f, rfl⟩ := H.map_surjective g
  have hne : (1 : ℤˣ) ≠ -1 := by decide
  rw [hom_eq_zero_of_parity_ne h2 hne parity_unit hB f, H.map_zero] at hg
  exact hg rfl

end NoEmbedding

section Even

/-- The even representations contain the unit and are closed under tensor products. -/
instance parity_one_isMonoidal : (parity k 1).IsMonoidal where
  prop_unit := parity_unit
  prop_tensor X Y hX hY := by
    have h := parity_tensor hX hY
    rwa [mul_one] at h

variable (k)

/-- The functor from even representations to vector spaces that forgets the action. -/
abbrev evenForget : (parity k 1).FullSubcategory ⥤ FGModuleCat.{u} k :=
  (parity k 1).ι ⋙ Action.forget (FGModuleCat.{u} k) ℤˣ

/-- Every linear map between even representations is equivariant. -/
instance evenForget_full : (evenForget k).Full where
  map_surjective := by
    intro X Y f
    have hX : ∀ (g : ℤˣ) (v : X.obj), X.obj.ρ g v = v := by
      intro g v
      rcases Int.units_eq_one_or g with rfl | rfl
      · exact ρ_one X.obj v
      · rw [X.property v, signChar_one, one_smul]
    have hY : ∀ (g : ℤˣ) (v : Y.obj), Y.obj.ρ g v = v := by
      intro g v
      rcases Int.units_eq_one_or g with rfl | rfl
      · exact ρ_one Y.obj v
      · rw [Y.property v, signChar_one, one_smul]
    refine ⟨ObjectProperty.homMk (mkHom f.hom.hom fun g v => ?_), ?_⟩
    · rw [hX g v, hY g]
    · rfl

/-- Every vector space carries the trivial action of the two-element group, which is even. -/
instance evenForget_essSurj : (evenForget k).EssSurj where
  mem_essImage := by
    intro V
    have h : parity k 1 (scalarRep k (charOf k 1) V) := parity_scalarRep k 1 V
    exact ⟨⟨scalarRep k (charOf k 1) V, h⟩, ⟨Iso.refl _⟩⟩

/-- Forgetting the action is an equivalence from even representations to vector spaces. -/
instance evenForget_isEquivalence : (evenForget k).IsEquivalence where

/-- The category of finite-dimensional vector spaces is tensor equivalent to the category of
even representations of the two-element group. -/
theorem isTensorEquivalent_vec_even :
    IsTensorEquivalent k (FGModuleCat.{u} k) (parity k 1).FullSubcategory :=
  IsTensorEquivalent.symm
    ⟨evenForget k, inferInstance, IsTensorFunctor.of_isEquivalence (evenForget k), inferInstance⟩

variable {k}

/-- When `2 ≠ 0` in `k`, the representations of the two-element group are not tensor
equivalent to a full monoidal subcategory of the finite-dimensional vector spaces. -/
theorem not_isTensorEquivalent_rep_subcategory_vec (h2 : (2 : k) ≠ 0)
    (P : ObjectProperty (FGModuleCat.{u} k)) [P.IsMonoidal] :
    ¬ IsTensorEquivalent k (FDRep k ℤˣ) P.FullSubcategory := by
  rintro ⟨F, hM, hF, hE⟩
  have := hF.additive
  have := hF.faithful
  exact not_full_faithful_rep_vec h2 (F ⋙ P.ι)

end Even

end TensorCat.RepParity

end
