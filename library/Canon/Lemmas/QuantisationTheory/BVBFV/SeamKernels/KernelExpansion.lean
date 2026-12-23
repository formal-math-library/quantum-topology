/-
Dependences on seam fields expanded in integrals of regular factors.
-/
import Canon.FieldTheory.BVBFV.SeamPairing
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.Gluing.GraphSign
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.PieceForm

/-!
# Expansions of the dependence on seam fields

The coefficient of a state on `k` fields of one letter on the seam, in front of given variables, is
to be a finite sum over graphs of a constant, a sign of the degrees of the fields and the integral
of the product of the fields with regular factors.  The sign is the part of the Koszul sign that is
not a function of the total degree of the fields.

## Main definitions

* `QuantisationTheory.BVBFV.degreePairSign`: the sign.
* `QuantisationTheory.BVBFV.HasSeamExpansionWith`: the expansion, with a given number of more points.
* `QuantisationTheory.BVBFV.HasSeamExpansion`: the expansion.

## Main results

* `QuantisationTheory.BVBFV.HasSeamExpansionWith.sum`: combinations of expansions.
* `QuantisationTheory.BVBFV.exists_contractionSign_mul_degreePairSign`: the signs of both pieces
  along the seam with the sign of Wick's rule depend on the degrees through their sum only.

This file contains lemmas and auxiliary definitions only.
-/

open Finset
open scoped Manifold ContDiff
open _root_.BVBFV (PolarisedManifold GaugeData PointFactor formsOn compositeDegree
  configurationIntegral contractionSign interleavingSign)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {k : ℕ}

/-- The sign of the form degrees `u` of fields of one letter against the parameters of later
ones. -/
def degreePairSign (n : ℕ) (inA : Bool) (u : Fin k → ℕ) : ℂ :=
  ((((∑ x, ∑ y ∈ Finset.univ.filter (fun y => x < y),
    (u x : ℤ) * (compositeDegree n inA 1 - (u y : ℤ))).negOnePow : ℤˣ) : ℤ))

variable {n : ℕ}

/-- The values `val` of degrees `u`, forms on `A` and powers of `ħ` are finite sums of constants
times `degreePairSign` times integrals of the forms in front of regular factors of order `K`, with
`m` more points on the boundary, each term in one power and of one total degree. -/
def HasSeamExpansionWith (P : PolarisedManifold n) (G : GaugeData n P.M P.N) (inA : Bool)
    (A : Set P.N) (K m : ℕ)
    (val : (u : Fin k → ℕ) → (∀ r, formsOn P A (u r)) → ℤ → ℂ) : Prop :=
  ∃ (T : ℕ) (ex : Fin T → ℤ) (D : Fin T → ℕ)
    (L : Fin T → List (PointFactor n K (k + m) P.M P.N)) (z : Fin T → ℂ),
    (∀ t, ∀ j ∈ L t, j.IsRegular) ∧
    ∀ (u : Fin k → ℕ), (∀ r, u r ≤ n) → ∀ (β : ∀ r, formsOn P A (u r)) (e : ℤ),
      val u β e = ∑ t ∈ Finset.univ.filter (fun t => ex t = e ∧ (∑ r, u r) + D t = k * n),
        z t * degreePairSign n inA u *
          configurationIntegral P.orientation P.boundaryOrientation
            (frontIntegrand (factorForms G (L t)) (q := u) fun r => (β r).1)

/-- The values `val` have such an expansion with some number of more points. -/
def HasSeamExpansion (P : PolarisedManifold n) (G : GaugeData n P.M P.N) (inA : Bool)
    (A : Set P.N) (K : ℕ)
    (val : (u : Fin k → ℕ) → (∀ r, formsOn P A (u r)) → ℤ → ℂ) : Prop :=
  ∃ m, HasSeamExpansionWith P G inA A K m val

section Combination

variable {P : PolarisedManifold n} {G : GaugeData n P.M P.N} {inA : Bool} {A : Set P.N} {K m : ℕ}

/-- A factor of the total degree of the fields is absorbed. -/
theorem HasSeamExpansionWith.mul_degree
    {val : (u : Fin k → ℕ) → (∀ r, formsOn P A (u r)) → ℤ → ℂ}
    (h : HasSeamExpansionWith P G inA A K m val) (E : ℕ → ℂ)
    {val' : (u : Fin k → ℕ) → (∀ r, formsOn P A (u r)) → ℤ → ℂ}
    (h' : ∀ u, (∀ r, u r ≤ n) → ∀ β e, val' u β e = E (∑ r, u r) * val u β e) :
    HasSeamExpansionWith P G inA A K m val' := by
  obtain ⟨T, ex, D, L, z, hL, hval⟩ := h
  refine ⟨T, ex, D, L, fun t => E (k * n - D t) * z t, hL, fun u hu β e => ?_⟩
  rw [h' u hu, hval u hu, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hD := (Finset.mem_filter.1 ht).2.2
  dsimp only
  rw [show k * n - D t = ∑ r, u r by omega]
  ring

/-- **Combinations of expansions**, shifted in the powers of `ħ`. -/
theorem HasSeamExpansionWith.sum {τ : Type*} [Fintype τ]
    {val : τ → (u : Fin k → ℕ) → (∀ r, formsOn P A (u r)) → ℤ → ℂ}
    (h : ∀ t, HasSeamExpansionWith P G inA A K m (val t)) (c : τ → ℂ) (d : τ → ℤ)
    {val' : (u : Fin k → ℕ) → (∀ r, formsOn P A (u r)) → ℤ → ℂ}
    (h' : ∀ u, (∀ r, u r ≤ n) → ∀ β e, val' u β e = ∑ t, c t * val t u β (e - d t)) :
    HasSeamExpansionWith P G inA A K m val' := by
  classical
  choose T ex D L z hL hval using h
  let e' := Fintype.equivFin (Σ t, Fin (T t))
  refine ⟨_, fun s => ex _ (e'.symm s).2 + d (e'.symm s).1, fun s => D _ (e'.symm s).2,
    fun s => L _ (e'.symm s).2, fun s => c (e'.symm s).1 * z _ (e'.symm s).2,
    fun s => hL _ (e'.symm s).2, fun u hu β e => ?_⟩
  rw [h' u hu, Finset.sum_filter, Equiv.sum_comp e'.symm (fun s : Σ t, Fin (T t) =>
    if ex s.1 s.2 + d s.1 = e ∧ (∑ r, u r) + D s.1 s.2 = k * n then
      c s.1 * z s.1 s.2 * degreePairSign n inA u *
        configurationIntegral P.orientation P.boundaryOrientation
          (frontIntegrand (factorForms G (L s.1 s.2)) (q := u) fun r => (β r).1) else 0),
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hval t u hu, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [eq_sub_iff_add_eq, mul_assoc]

end Combination

/-- **The signs of both pieces and of Wick's rule** depend on the degrees only through their sum. -/
theorem exists_contractionSign_mul_degreePairSign (n k : ℕ) (d : ℤ) :
    ∃ C : ℕ → ℂ, ∀ q : Fin k → Fin (n + 1),
      contractionSign n q d * interleavingSign n q *
          (degreePairSign n false (fun r => (q r : ℕ)) *
            degreePairSign n true fun r => n - (q r : ℕ)) = C (∑ r, (q r : ℕ)) := by
  set t : ℕ → ℤ := fun s => (k : ℤ) * ((n : ℤ) - 1) - s
  refine ⟨fun s => ((((((n : ℤ) + 1) * (k.choose 2 : ℤ) + t s * ((k : ℤ) + 1) +
    t s * (d - t s) - (k : ℤ) * n * t s).negOnePow : ℤˣ) : ℤ) : ℂ), fun q => ?_⟩
  have hle : ∀ r, (q r : ℕ) ≤ n := fun r => Nat.le_of_lt_succ (q r).2
  have ht : t (∑ r, (q r : ℕ)) = ∑ i, ((n : ℤ) - 1 - (q i : ℕ)) := by
    simp [t, Finset.sum_sub_distrib, mul_sub]
  have h := _root_.BVBFV.contractionSign_mul_interleavingSign n q (t (∑ r, (q r : ℕ))) 0 0
    (by rw [ht])
  have hc₁ : compositeDegree n false 1 = (n : ℤ) - 1 := by simp [compositeDegree]
  have hc₂ : compositeDegree n true 1 = 1 := by simp [compositeDegree]
  have key : ∀ a b : ℤ, ((((a.negOnePow : ℤˣ) : ℤ) : ℂ) = (((b.negOnePow : ℤˣ) : ℤ) : ℂ)) ↔
      (a : ZMod 2) = b := fun a b => by
    rw [Int.cast_inj, Units.val_inj, Int.negOnePow_eq_iff, even_iff_two_dvd]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).symm.trans (by rw [Int.cast_sub, sub_eq_zero])
  have hsub : ∀ a b : ZMod 2, a - b = a + b := by decide
  have hneg : ((∑ x, ∑ y ∈ Finset.univ.filter (fun y => x < y),
      (((n - (q x : ℕ) : ℕ) : ℤ) * (1 - ((n - (q y : ℕ) : ℕ) : ℤ))) : ℤ) : ZMod 2) =
      ((∑ x, ∑ y ∈ Finset.univ.filter (fun y => x < y),
        (((n : ℤ) - (q x : ℕ)) * ((n : ℤ) - 1 - (q y : ℕ))) : ℤ) : ZMod 2) := by
    push_cast [Nat.cast_sub (hle _)]
    simp only [hsub]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have hS : ((∑ i, ((n + 1 + (q i : ℕ) : ℕ) : ℤ) : ℤ) : ZMod 2) =
      (t (∑ r, (q r : ℕ)) : ℤ) := by
    rw [ht]
    push_cast
    simp only [hsub]
  have hR : (∑ i, (q i : ℤ)) + ∑ i, ((n : ℤ) - (q i : ℕ)) = (k : ℤ) * n := by
    rw [← Finset.sum_add_distrib]
    simp
  simp only [contractionSign, interleavingSign, degreePairSign, hc₁, hc₂, ← Int.cast_mul,
    ← Units.val_mul, ← Int.negOnePow_add, key, ← hR] at h ⊢
  simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_zero, hneg] at h ⊢
  linear_combination h + ((d : ZMod 2) - (t (∑ r, (q r : ℕ)) : ℤ)) * hS

end QuantisationTheory.BVBFV
