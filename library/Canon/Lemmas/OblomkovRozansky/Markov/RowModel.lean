/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.Markov.RowLocalisation
import Canon.Lemmas.OblomkovRozansky.WeightedCechColumns
import Mathlib.Data.Sum.Order

/-!
# Modules over the two covers of the row space in coordinates

A module with weights over the members of the two covers of the row space has a model when it is
the families, one for each of finitely many labels and each set of roots of the first row, of
polynomials in the free entries over the functions of rank `n + 1`, such that the leading
differential is that of the translations and the degree of a polynomial without such roots is read
off the weight at the first entry of the torus.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `OblomkovRozansky.Markov.JointIndex`, `OblomkovRozansky.Markov.jointFn`: the two covers as one.
* `OblomkovRozansky.Markov.IsRowModel`: the model.
* `OblomkovRozansky.Markov.IsRowClass`: a map from rank `n + 1` with a class in such coordinates.
-/

noncomputable section

open Finset MatrixFactorization MatrixFactorization.BorelSpace MvPolynomial
open LocalizedCech LocalizedCech.WeightedModule

namespace OblomkovRozansky.Markov

variable {n : ℕ}

/-- The members of the cover pulled back from rank `n + 1`, before those of the row space. -/
abbrev JointIndex (n : ℕ) : Type :=
  ChartIndex (n + 1) ⊕ₗ ChartIndex (n + 2)

variable (n) in
/-- The functions of the members. -/
def jointFn (i : JointIndex n) : rowRing n :=
  Sum.elim (fun w => ⟨_, ((rowBaseCover n).fn w).2.1.1⟩)
    (fun W => ⟨_, ((rowCover n).fn W).2.1.1⟩) (ofLex i)

variable (n) in
/-- The functions of the members as polynomials in the free entries. -/
def jointPolynomial :
    MvPolynomial (JointIndex n) ℂ →+* MvPolynomial (RowIndex n) (restrictedRing (n + 1)) :=
  ((rowRingEquiv n).symm.toAlgHom.comp (aeval (jointFn n))).toRingHom

variable (n) in
/-- The torus scaling the first entry. -/
def entryTorus (t : ℂˣ) : ScaledTorus (n + 2) 1 :=
  (fun _ i => if i = 0 then t else 1, 1)

variable {χ : JointIndex n → ScaledTorus (n + 2) 1 × ℤˣ →* ℂˣ}
  {δ : ScaledTorus (n + 2) 1 × ℤˣ →* ℂˣ} {M : WeightedModule χ δ} {κ : Type}

/-- A model of a module over the two covers: its coordinates `split`, in which the degrees of `L`
count the roots, the leading differential and the degree; at the first entry of the torus only the
members of the row space have weights. -/
structure IsRowModel (L : M.LevelSplit)
    (split : M.carrier ≃+
      (κ →₀ (Finset (Fin (n + 1)) → MvPolynomial (RowIndex n) (restrictedRing (n + 1))))) :
    Prop where
  split_smul : ∀ q m c R, split (q • m) c R = jointPolynomial n q * split m c R
  split_d₀ : ∀ m c R, split (L.d₀ m) c R =
    ∑ i ∈ R, (LocalizedCech.sign i R : MvPolynomial (RowIndex n) (restrictedRing (n + 1))) *
      mkDerivation _ (fun o => C (σ := RowIndex n) (translationVector i o))
        (split m c (R.erase i))
  split_π : ∀ q m c R, split (L.π q m) c R = if (R.card : ℤ) = q then split m c R else 0
  degree : ∀ e, ∀ m ∈ M.weightSpace e, ∀ c d, coeff d (split m c ∅) ≠ 0 →
    ∀ t : ℂˣ, e (entryTorus n t, 1) = (t ^ d.sum fun _ j => j)⁻¹
  differential_entry : ∀ t : ℂˣ, δ (entryTorus n t, 1) = 1
  base_entry : ∀ w t, χ (toLex (Sum.inl w)) (entryTorus n t, 1) = 1
  fibre_entry : ∀ W t, χ (toLex (Sum.inr W)) (entryTorus n t, 1) = t⁻¹

variable {χ₁ : ChartIndex (n + 1) → ScaledTorus (n + 1) 1 × ℤˣ →* ℂˣ}
  {δ₁ : ScaledTorus (n + 1) 1 × ℤˣ →* ℂˣ} {Q : WeightedModule χ₁ δ₁}

variable (n) in
/-- The members of rank `n + 1` among those of both covers. -/
def baseEmbedding : ChartIndex (n + 1) ↪o JointIndex n :=
  OrderEmbedding.ofMapLEIff (fun w => toLex (Sum.inl w)) fun _ _ => Sum.Lex.inl_le_inl_iff

variable (n) in
/-- The members of the row space among those of both covers. -/
def fibreEmbedding : ChartIndex (n + 2) ↪o JointIndex n :=
  OrderEmbedding.ofMapLEIff (fun W => toLex (Sum.inr W)) fun _ _ => Sum.Lex.inr_le_inr_iff

variable (n) in
/-- The members of the row space as a set of members of both covers. -/
abbrev fibreSet : Finset (JointIndex n) :=
  Finset.univ.map (fibreEmbedding n).toEmbedding

/-- A map from a module of rank `n + 1` and a class with numerators `num` in coordinates: the map
gives constants at no root of the first row, and the class multiplies. -/
structure IsRowClass
    (split : M.carrier ≃+
      (κ →₀ (Finset (Fin (n + 1)) → MvPolynomial (RowIndex n) (restrictedRing (n + 1)))))
    (splitBase : Q.carrier ≃+ (κ →₀ restrictedRing (n + 1)))
    (g : Q.carrier →ₗ[MvPolynomial (ChartIndex (n + 1)) ℂ]
      (M.comapIndex (baseEmbedding n)).carrier)
    (h : Finset (JointIndex n) → Module.End (MvPolynomial (JointIndex n) ℂ) M.carrier)
    (num : Finset (ChartIndex (n + 2)) →
      MvPolynomial (RowIndex n) (restrictedRing (n + 1))) : Prop where
  splitBase_smul : ∀ q a c, C (σ := RowIndex n) (splitBase (q • a) c) =
    jointPolynomial n (rename (baseEmbedding n) q) * C (splitBase a c)
  split_map : ∀ a c R, split (g a) c R = if R = ∅ then C (splitBase a c) else 0
  split_class : ∀ (K : Finset (ChartIndex (n + 2))) m c R,
    split (h (K.map (fibreEmbedding n).toEmbedding) m) c R = num K * split m c R

end OblomkovRozansky.Markov
