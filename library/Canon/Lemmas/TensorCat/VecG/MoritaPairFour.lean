/-
Two pointed fusion categories of rank four with the same Drinfeld centre.
-/
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.PointedEquivalence
import Canon.Lemmas.TensorCat.VecG.CohomologousBraided
import Canon.Lemmas.TensorCat.VecG.TwistedCenterEquivalence
import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# `Vec_{ℤ/4}` and a twisted `Vec_{ℤ/2 × ℤ/2}`

Let `ω` be the 3-cocycle `(u, u', u'') ↦ (-1) ^ (u₁ u'₂ u''₂)` on `ℤ/2 × ℤ/2`. Over the complex
numbers the Drinfeld centres of `Vec_{ℤ/4}` and of `Vec_{ℤ/2 × ℤ/2}^ω` are both pointed, with
group `ℤ/4 × ℤ/4` and quadratic form `(a, b) ↦ i ^ (a b)`: in the first the subgroup of the
`(a, 0)` and in the second the subgroup of the elements killed by `2` lies over the unit object.

* `TensorCat.VecG.MoritaPairFour.cocycle`: the cocycle `ω`.
* `TensorCat.VecG.MoritaPairFour.isBraidedEquivalent_drinfeldCenter`: the two centres are
  braided equivalent.
* `TensorCat.VecG.MoritaPairFour.not_isTensorEquivalent`: the two categories are not tensor
  equivalent.
-/

universe u v₁ v₂

open CategoryTheory MonoidalCategory groupCohomology

namespace TensorCat

namespace VecG

/-- Graded vector spaces of a group with an element whose square is not `1` are not tensor
equivalent to those of a group all of whose squares are `1`. -/
theorem not_isTensorEquivalent_of_mul_self_ne_one {k : Type u} [Field k] {G : Type v₁} [Group G]
    {G' : Type v₂} [Group G'] (ω : mulCocycles₃ G kˣ) (ω' : mulCocycles₃ G' kˣ) {g : G}
    (hg : g * g ≠ 1) (h : ∀ x : G', x * x = 1) :
    ¬ IsTensorEquivalent k (VecG k ω) (VecG k ω') := by
  rintro ⟨F, hF, -, hE⟩
  have : Simple (F.obj (single k ω g)) := simple_obj F _
  obtain ⟨i, hi⟩ := exists_iso_single_of_simple (F.obj (single k ω g))
  let e : F.obj (single k ω g) ≅ single k ω' ((F.obj (single k ω g)).deg i) :=
    (asIso (incl (F.obj (single k ω g)) i)).symm
  obtain ⟨p⟩ := nonempty_single_tensor_single_iso (k := k) (ω := ω')
    ((F.obj (single k ω g)).deg i) ((F.obj (single k ω g)).deg i)
  rw [h] at p
  obtain ⟨u'⟩ := nonempty_unit_iso_single (k := k) (ω := ω')
  obtain ⟨q⟩ := nonempty_single_tensor_single_iso (k := k) (ω := ω) g g
  obtain ⟨u⟩ := nonempty_unit_iso_single (k := k) (ω := ω)
  let j : single k ω g ⊗ single k ω g ≅ 𝟙_ (VecG k ω) := F.preimageIso
    ((Functor.Monoidal.μIso F _ _).symm ≪≫ (e ⊗ᵢ e) ≪≫ p ≪≫ u'.symm ≪≫
      Functor.Monoidal.εIso F)
  exact hg (single_iso_iff.1 ⟨q.symm ≪≫ j ≪≫ u⟩)

namespace MoritaPairFour

/-- The imaginary unit as a unit of `ℂ`. -/
noncomputable def iUnit : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero

/-- The fourth power of the imaginary unit is `1`. -/
theorem iUnit_pow_four : iUnit ^ 4 = 1 := Units.ext Complex.I_pow_four

/-- The character `n ↦ i ^ n` of `ℤ/4`. -/
noncomputable def iPow : AddChar (ZMod 4) ℂˣ := AddChar.zmodChar 4 iUnit_pow_four

/-- `i ^ n = 1` only for `n = 0` in `ℤ/4`. -/
theorem eq_zero_of_iPow_eq_one {n : ZMod 4} (h : iPow n = 1) : n = 0 := by
  have h1 := congrArg Units.val h
  rw [iPow, AddChar.zmodChar_apply, Units.val_pow_eq_pow_val] at h1
  match n, h1 with
  | 0, _ => rfl
  | 1, h1 =>
    replace h1 : Complex.I ^ 1 = 1 := h1
    simp [Complex.ext_iff] at h1
  | 2, h1 =>
    replace h1 : Complex.I ^ 2 = 1 := h1
    norm_num [Complex.ext_iff] at h1
  | 3, h1 =>
    replace h1 : Complex.I ^ 3 = 1 := h1
    norm_num [Complex.ext_iff, pow_succ] at h1

/-- The character `n ↦ i ^ n` of `ℤ/4` is injective. -/
theorem iPow_injective : Function.Injective iPow := fun a b h =>
  sub_eq_zero.1 (eq_zero_of_iPow_eq_one (by rw [AddChar.map_sub_eq_div, h, div_self']))

/-- The exponent of the cocycle. -/
def cocycleExp (u u' u'' : ZMod 2 × ZMod 2) : ZMod 4 :=
  2 * ((u.1 * u'.2 * u''.2).val : ZMod 4)

/-- The exponent of the cocycle satisfies the 3-cocycle equation. -/
theorem cocycleExp_eq : ∀ a b c d : ZMod 2 × ZMod 2,
    cocycleExp (a + b) c d + cocycleExp a b (c + d) =
      cocycleExp a b c + cocycleExp a (b + c) d + cocycleExp b c d := by
  decide +kernel

/-- The 3-cocycle `(u, u', u'') ↦ (-1) ^ (u₁ u'₂ u''₂)` on `ℤ/2 × ℤ/2`. -/
noncomputable def cocycle : mulCocycles₃ (Multiplicative (ZMod 2 × ZMod 2)) ℂˣ :=
  ⟨fun u u' u'' => iPow (cocycleExp u.toAdd u'.toAdd u''.toAdd),
    mem_mulCocycles₃.2 fun a b c d => by
      simp only [toAdd_mul, ← AddChar.map_add_eq_mul]
      rw [cocycleExp_eq]⟩

/-- The reduction modulo `2`. -/
def reduction : ZMod 4 × ZMod 4 →+ ZMod 2 × ZMod 2 :=
  (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)).toAddMonoidHom.prodMap
    (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)).toAddMonoidHom

/-- The cocycle pulled back along the reduction modulo `2`. -/
noncomputable def liftedCocycle : mulCocycles₃ (Multiplicative (ZMod 4 × ZMod 4)) ℂˣ :=
  ⟨fun x y z => iPow (cocycleExp (reduction x.toAdd) (reduction y.toAdd) (reduction z.toAdd)),
    mem_mulCocycles₃.2 fun a b c d => by
      simp only [toAdd_mul, map_add, ← AddChar.map_add_eq_mul]
      rw [cocycleExp_eq]⟩

/-- The reduction modulo `2` carries the cocycle back to its pull-back. -/
noncomputable def reductionHom : CocycleHom liftedCocycle cocycle where
  toMonoidHom := AddMonoidHom.toMultiplicative reduction
  map_cocycle _ _ _ := rfl

/-- The second projection, for the trivial cocycles. -/
noncomputable def projectionHom :
    CocycleHom (1 : mulCocycles₃ (Multiplicative (ZMod 4 × ZMod 4)) ℂˣ)
      (1 : mulCocycles₃ (Multiplicative (ZMod 4)) ℂˣ) :=
  CocycleHom.ofTrivial (AddMonoidHom.toMultiplicative (AddMonoidHom.snd (ZMod 4) (ZMod 4)))
    fun _ _ _ => rfl

/-- The pairing of `ℤ/4 × ℤ/4` with `ℤ/4`. -/
noncomputable def pairing (x : Multiplicative (ZMod 4 × ZMod 4)) (u : Multiplicative (ZMod 4)) :
    ℂˣ :=
  iPow (x.toAdd.1 * u.toAdd)

/-- The pairing with `ℤ/4` is multiplicative in each variable. -/
theorem isTwistedPairing_pairing : IsTwistedPairing projectionHom pairing :=
  isTwistedPairing_one
    (fun h h' u => by simp only [pairing, toAdd_mul, Prod.fst_add, add_mul,
      AddChar.map_add_eq_mul])
    (fun h u u' => by simp only [pairing, toAdd_mul, mul_add, AddChar.map_add_eq_mul])

/-- The exponent of the twisted pairing of `ℤ/4 × ℤ/4` with `ℤ/2 × ℤ/2`. -/
def twistedExp (x : ZMod 4 × ZMod 4) (u : ZMod 2 × ZMod 2) : ZMod 4 :=
  x.1 * (u.2.val : ZMod 4) + 2 * ((x.2.val / 2 * u.1.val : ℕ) : ZMod 4)

/-- The law of a twisted pairing in the second variable, on exponents. -/
theorem twistedExp_right : ∀ (x : ZMod 4 × ZMod 4) (u u' : ZMod 2 × ZMod 2),
    twistedExp x (u + u') = -cocycleExp (reduction x) u u' + (twistedExp x u +
      (cocycleExp u (reduction x) u' + (twistedExp x u' + -cocycleExp u u' (reduction x)))) := by
  decide +kernel

/-- The law of a twisted pairing in the first variable, on exponents. -/
theorem twistedExp_left : ∀ (x y : ZMod 4 × ZMod 4) (u : ZMod 2 × ZMod 2),
    twistedExp (x + y) u = cocycleExp (reduction x) (reduction y) u + (twistedExp y u +
      (-cocycleExp (reduction x) u (reduction y) + (twistedExp x u +
        cocycleExp u (reduction x) (reduction y)))) := by
  decide +kernel

/-- An element of `ℤ/4 × ℤ/4` is determined by its reduction and its twisted exponents. -/
theorem eq_of_twistedExp_eq : ∀ x y : ZMod 4 × ZMod 4, reduction x = reduction y →
    (∀ u, twistedExp x u = twistedExp y u) → x = y := by
  decide +kernel

/-- The twisted pairing of `ℤ/4 × ℤ/4` with `ℤ/2 × ℤ/2`. -/
noncomputable def twistedPairing (x : Multiplicative (ZMod 4 × ZMod 4))
    (u : Multiplicative (ZMod 2 × ZMod 2)) : ℂˣ :=
  iPow (twistedExp x.toAdd u.toAdd)

/-- The pairing with `ℤ/2 × ℤ/2` is a twisted pairing for the cocycle. -/
theorem isTwistedPairing_twistedPairing : IsTwistedPairing reductionHom twistedPairing := by
  constructor
  · intro h u u'
    show iPow (twistedExp h.toAdd (u * u').toAdd) =
      (iPow (cocycleExp (reduction h.toAdd) u.toAdd u'.toAdd))⁻¹ *
        (iPow (twistedExp h.toAdd u.toAdd) *
          (iPow (cocycleExp u.toAdd (reduction h.toAdd) u'.toAdd) *
            (iPow (twistedExp h.toAdd u'.toAdd) *
              (iPow (cocycleExp u.toAdd u'.toAdd (reduction h.toAdd)))⁻¹)))
    rw [toAdd_mul, twistedExp_right]
    simp only [AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv]
  · intro h h' u
    show iPow (twistedExp (h * h').toAdd u.toAdd) =
      iPow (cocycleExp (reduction h.toAdd) (reduction h'.toAdd) u.toAdd) *
        (iPow (twistedExp h'.toAdd u.toAdd) *
          ((iPow (cocycleExp (reduction h.toAdd) u.toAdd (reduction h'.toAdd)))⁻¹ *
            (iPow (twistedExp h.toAdd u.toAdd) *
              iPow (cocycleExp u.toAdd (reduction h.toAdd) (reduction h'.toAdd)))))
    rw [toAdd_mul, twistedExp_left]
    simp only [AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv]

/-- The exponent of the 2-cochain that compares the two abelian cocycles on `ℤ/4 × ℤ/4`. -/
def cochainExp (x y : ZMod 4 × ZMod 4) : ZMod 4 :=
  2 * ((x.1.val * (y.2.val / 2) : ℕ) : ZMod 4)

/-- The pulled-back cocycle is the coboundary of the cochain, on exponents. -/
theorem cochainExp_assoc : ∀ a b c : ZMod 4 × ZMod 4,
    cocycleExp (reduction a) (reduction b) (reduction c) + cochainExp b c + cochainExp a (b + c) =
      cochainExp a b + cochainExp (a + b) c := by
  decide +kernel

/-- The cochain carries one braiding to the other, on exponents. -/
theorem cochainExp_braiding : ∀ a b : ZMod 4 × ZMod 4,
    cochainExp a b + a.1 * b.2 = twistedExp a (reduction b) + cochainExp b a := by
  decide +kernel

/-- The two pointed braided categories of order sixteen are braided equivalent. -/
theorem isBraidedEquivalent_pointed :
    IsBraidedEquivalent ℂ
      (VecG ℂ (mulAbelianCocycles₃.toCocycle isTwistedPairing_pairing.abelianCocycle))
      (VecG ℂ (mulAbelianCocycles₃.toCocycle isTwistedPairing_twistedPairing.abelianCocycle)) :=
  isBraidedEquivalent_of_cohomologous (fun x y => iPow (cochainExp x.toAdd y.toAdd))
    (fun a b c => by
      show iPow (cocycleExp (reduction a.toAdd) (reduction b.toAdd) (reduction c.toAdd)) *
          iPow (cochainExp b.toAdd c.toAdd) * iPow (cochainExp a.toAdd (b * c).toAdd) =
        1 * iPow (cochainExp a.toAdd b.toAdd) * iPow (cochainExp (a * b).toAdd c.toAdd)
      simp only [one_mul, toAdd_mul, ← AddChar.map_add_eq_mul, cochainExp_assoc])
    (fun a b => by
      show iPow (cochainExp a.toAdd b.toAdd) * iPow (a.toAdd.1 * b.toAdd.2) =
        iPow (twistedExp a.toAdd (reduction b.toAdd)) * iPow (cochainExp b.toAdd a.toAdd)
      simp only [← AddChar.map_add_eq_mul, cochainExp_braiding])

/-- An element of `ℤ/4 × ℤ/4` is determined by its projection and its pairing with `ℤ/4`. -/
theorem eq_of_pairing_eq (x y : Multiplicative (ZMod 4 × ZMod 4))
    (h : projectionHom.toMonoidHom x = projectionHom.toMonoidHom y)
    (hσ : ∀ u, pairing x u = pairing y u) : x = y := by
  have h1 : x.toAdd.2 = y.toAdd.2 := congrArg Multiplicative.toAdd h
  have h2 := iPow_injective (hσ (Multiplicative.ofAdd 1))
  rw [toAdd_ofAdd, mul_one, mul_one] at h2
  exact Multiplicative.toAdd.injective (Prod.ext h2 h1)

/-- An element of `ℤ/4 × ℤ/4` is determined by its reduction and its twisted pairing. -/
theorem eq_of_twistedPairing_eq (x y : Multiplicative (ZMod 4 × ZMod 4))
    (h : reductionHom.toMonoidHom x = reductionHom.toMonoidHom y)
    (hσ : ∀ u, twistedPairing x u = twistedPairing y u) : x = y :=
  Multiplicative.toAdd.injective (eq_of_twistedExp_eq x.toAdd y.toAdd
    (congrArg Multiplicative.toAdd h)
    fun u => iPow_injective (hσ (Multiplicative.ofAdd u)))

/-- The Drinfeld centres of `Vec_{ℤ/4}` and of `Vec_{ℤ/2 × ℤ/2}^ω` are braided equivalent. -/
theorem isBraidedEquivalent_drinfeldCenter :
    IsBraidedEquivalent ℂ
      (DrinfeldCenter (VecG ℂ (1 : mulCocycles₃ (Multiplicative (ZMod 4)) ℂˣ)))
      (DrinfeldCenter (VecG ℂ cocycle)) := by
  have h₁ := isBraidedEquivalent_drinfeldCenter_of_isTwistedPairing projectionHom
    isTwistedPairing_pairing (by simp) eq_of_pairing_eq (by simp)
  have h₂ := isBraidedEquivalent_drinfeldCenter_of_isTwistedPairing reductionHom
    isTwistedPairing_twistedPairing (by simp) eq_of_twistedPairing_eq (by simp)
  exact h₁.symm.trans (isBraidedEquivalent_pointed.trans h₂)

/-- `Vec_{ℤ/4}` is not tensor equivalent to `Vec_{ℤ/2 × ℤ/2}^ω`. -/
theorem not_isTensorEquivalent :
    ¬ IsTensorEquivalent ℂ (VecG ℂ (1 : mulCocycles₃ (Multiplicative (ZMod 4)) ℂˣ))
      (VecG ℂ cocycle) :=
  not_isTensorEquivalent_of_mul_self_ne_one _ _ (g := Multiplicative.ofAdd 1) (by decide)
    (by decide)

end MoritaPairFour

end VecG

end TensorCat
