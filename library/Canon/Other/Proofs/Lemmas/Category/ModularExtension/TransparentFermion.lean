import Canon.Other.Proofs.Lemmas.Category.Modular.FermionCentralizer
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Transparent fermions

In a ribbon fusion category with positive dimensions tensoring with a transparent fermion reverses
the sign of every twist. So it fixes no simple class, and the number of simple classes is even.
-/

open CategoryTheory MonoidalCategory Limits

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  [RibbonCategory C] [IsFusionCategory ℂ C] {f : C}

namespace IsFermion

variable (hpos : HasPositiveDimensions C) (hf : IsFermion f) (hc : muegerCentre C f)

include hpos hf hc

/-- Tensoring with a transparent fermion reaches no object with the same twist. -/
theorem isEmpty_tensor_iso_of_twistScalar_eq (X Y : C) [Simple X] [Simple Y]
    (hY : twistScalar ℂ Y = twistScalar ℂ X) : ¬ Nonempty (X ⊗ f ≅ Y) := by
  rintro ⟨e⟩
  have : Finite (SimpleClass C) := IsMultifusionCategory.finite_simpleClass (k := ℂ)
  have := hf.simple
  have := hf.isInvertibleObject.simple_tensor_right X
  have h := endScalar_catTrace_twist_tensor (k := ℂ) X f
  rw [endScalar_catTrace_twist, qdim_tensor, hf.qdim_eq_one hpos, mul_one,
    hopfLinkScalar_of_centralizes ℂ ((muegerCentre_iff.1 hc X).symm), hf.qdim_eq_one hpos,
    hf.twistScalar_eq hpos, twistScalar_congr e, hY] at h
  have h' : (2 : ℂ) * (twistScalar ℂ X * qdim ℂ X) = 0 := by linear_combination h
  exact mul_ne_zero two_ne_zero (mul_ne_zero (twistScalar_ne_zero X) (qdim_simple_ne_zero X)) h'

/-- A transparent fermion moves every simple object. -/
theorem isEmpty_tensor_iso (X : C) [Simple X] : ¬ Nonempty (X ⊗ f ≅ X) :=
  hf.isEmpty_tensor_iso_of_twistScalar_eq hpos hc X X rfl

/-- With a transparent fermion the number of simple classes is even. -/
theorem even_card_simpleClass : Even (Nat.card (SimpleClass C)) := by
  have : Finite (SimpleClass C) := IsMultifusionCategory.finite_simpleClass (k := ℂ)
  cases nonempty_fintype (SimpleClass C)
  let g : SimpleClass C → SimpleClass C := fun s =>
    haveI := hf.isInvertibleObject.simple_tensor_right s.rep
    SimpleClass.mk (s.rep ⊗ f)
  have hg : ∀ s, g s ≠ s := fun s h => hf.isEmpty_tensor_iso hpos hc s.rep <| by
    have := hf.isInvertibleObject.simple_tensor_right s.rep
    exact SimpleClass.mk_eq_mk_iff.1 (h.trans (SimpleClass.mk_rep s).symm)
  have hgg : ∀ s, g (g s) = s := fun s => by
    have := hf.isInvertibleObject.simple_tensor_right s.rep
    have := hf.isInvertibleObject.simple_tensor_right (g s).rep
    obtain ⟨e⟩ := hf.nonempty_tensor_tensor_iso s.rep
    obtain ⟨r⟩ := SimpleClass.rep_mk (s.rep ⊗ f)
    exact (SimpleClass.mk_eq_mk_iff.2 ⟨(r ⊗ᵢ Iso.refl f) ≪≫ e⟩).trans (SimpleClass.mk_rep s)
  have h := Finset.sum_involution (s := Finset.univ) (f := fun _ : SimpleClass C => (1 : ZMod 2))
    (fun s _ => g s) (fun s _ => by decide) (fun s _ _ => hg s) (fun s _ => Finset.mem_univ _)
    fun s _ => hgg s
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ZMod.natCast_eq_zero_iff_even] at h
  rwa [Nat.card_eq_fintype_card]

end IsFermion

end Canon
