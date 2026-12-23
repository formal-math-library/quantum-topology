import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Canon.Braid.Positive
import Canon.Braid.Torus
import Canon.Braid.BlockCrossing
import Canon.Braid.Closure
import Canon.Soergel.Rouquier
import Canon.Soergel.Homotopy
import Canon.Soergel.Hochschild
import Canon.Soergel.LinkHomology
import Canon.TorusLinkHomology.EliasHogancamp
import Canon.TorusLinkHomology.Variables
import Canon.TorusLinkHomology.HogancampMellit
import Canon.TorusLinkHomology.Expansion
import Canon.Lemmas.Soergel.Invariance
import Canon.Lemmas.Soergel.Hochschild
import Canon.Lemmas.Soergel.Crossing
import Canon.Lemmas.Soergel.TorusInduction.FamilyExpansion
import Canon.Lemmas.Braid.Torus
import Canon.Lemmas.TorusLinkHomology.DegreeZeroFamily
import Canon.Lemmas.TorusLinkHomology.Expansion
import Canon.Lemmas.TorusLinkHomology.HogancampMellit

/-!
# From the ranks of one braid word to the theorems on torus links

The theorems of Elias and Hogancamp on the full twist and of Hogancamp and Mellit on the torus
braids are stated for every braid word of the braid in question, and they carry further clauses:
homotopy invariance, vanishing in odd homological degrees, an identity between torus braids or
between the polynomials `p(v, w)`, and the passage to links. This file derives each full statement
from its core, the computation of the ranks of the triply graded homology for ONE word of the
braid. The further clauses follow from results that are already in the library:

* words of the same braid have homotopy equivalent Rouquier complexes
  (`Soergel.homotopyEquivalent_rouquierEH_of_mk_eq`,
  `Soergel.homotopyEquivalent_rouquierHM_of_mk_eq`),
  and homotopy equivalent complexes have isomorphic triply graded homology;
* the expansions of `f_v` and of `p(v, w)` have no term with an odd power of `T`, and the
  expansion of the rational function `f_v` is the power series `EliasHogancamp.series v`
  (`EliasHogancamp.expansionCoeff_family`);
* the full twist is the torus braid with as many twists as strands (`Braid.torusBraid_self`);
* `p(0ᵐ⁺¹, 0ⁿ⁺¹) = (1 - q)⁻¹ p(10ᵐ, 10ⁿ)` (`HogancampMellit.poly_replicate_succ`);
* the homology of a braid word is a triply graded homology of every closure of its braid.

## Main results

* `Soergel.TorusAssembly.fullTwist`: Theorems 1.6 and 4.22 of Elias and Hogancamp from the ranks
  for one word of the full twist.
* `Soergel.TorusAssembly.zeroFullTwist`: their Theorem 1.9 from the same ranks.
* `Soergel.TorusAssembly.torusBraid`, `Soergel.TorusAssembly.blockCrossing`: Theorem 1.2 of
  Hogancamp and Mellit, for the braids `(σ_1 ⋯ σ_{m-1})ⁿ` and `X_{m,n}`, from the ranks for one
  word.
-/

namespace Soergel

namespace TorusAssembly

open scoped Manifold

/-- The coefficients of the series `f(Q², Q⁻²A, T²Q⁻²)` at odd powers of `T` vanish. -/
theorem qatCoeff_eq_zero_of_odd (f : PowerSeries (MvPolynomial (Fin 2) ℤ)) (i j : ℤ) {k : ℤ}
    (hk : Odd k) : EliasHogancamp.qatCoeff f i j k = 0 := by
  unfold EliasHogancamp.qatCoeff EliasHogancamp.qatIndex
  rw [if_neg]
  rintro ⟨-, -, -, h, -⟩
  rw [Int.odd_iff] at hk
  omega

/-- A finite-dimensional rational vector space whose dimension, as an integer, is zero has only
one element. -/
theorem subsingleton_of_finrank_rat {V : Type} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    (h : (Module.finrank ℚ V : ℤ) = 0) : Subsingleton V :=
  Module.finrank_zero_iff.mp (by exact_mod_cast h)

/-- A free abelian group of finite rank whose rank, as a rational number, is zero has only one
element. -/
theorem subsingleton_of_finrank_int {V : Type} [AddCommGroup V] [Module ℤ V] [Module.Free ℤ V]
    [Module.Finite ℤ V] (h : (Module.finrank ℤ V : ℚ) = 0) : Subsingleton V :=
  Module.finrank_zero_iff.mp (by exact_mod_cast h)

/-- The ranks for one word of the full twist pass to every word: if for one braid word `w₀` of the
full twist on `n` strands the triply graded homology of the Rouquier complex over `ℚ` is
finite-dimensional in every tridegree, with dimensions the coefficients of the series of the zero
sequence of length `n`, then the same holds for every word `w` of the full twist. -/
theorem finrank_HHH_rouquierEH_of_word (n : ℕ) (w₀ : List (Fin (n - 1) × Bool))
    (hw₀ : Braid.BraidGroup.mk n (FreeGroup.mk w₀) = Braid.garside n ^ 2)
    (h₀ : ∀ i j k : ℤ, Module.Finite ℚ (HHH (rouquierEH ℚ n w₀) i j k) ∧
      (Module.finrank ℚ (HHH (rouquierEH ℚ n w₀) i j k) : ℤ) =
        EliasHogancamp.qatCoeff (EliasHogancamp.series (List.replicate n false)) i j k)
    (w : List (Fin (n - 1) × Bool))
    (hw : Braid.BraidGroup.mk n (FreeGroup.mk w) = Braid.garside n ^ 2) (i j k : ℤ) :
    Module.Finite ℚ (HHH (rouquierEH ℚ n w) i j k) ∧
      (Module.finrank ℚ (HHH (rouquierEH ℚ n w) i j k) : ℤ) =
        EliasHogancamp.qatCoeff (EliasHogancamp.series (List.replicate n false)) i j k := by
  obtain ⟨e⟩ := (homotopyEquivalent_rouquierEH_of_mk_eq ℚ n w w₀
    (hw.trans hw₀.symm)).nonempty_linearEquiv_HHH i j k
  have := (h₀ i j k).1
  exact ⟨Module.Finite.equiv e.symm, by rw [e.finrank_eq, (h₀ i j k).2]⟩

/-- **Elias–Hogancamp, Theorems 1.6 and 4.22, from one word.** Suppose that for one braid word
`w₀` of the full twist on `n` strands the triply graded homology of the Rouquier complex over `ℚ`
is finite-dimensional in every tridegree, with dimensions the coefficients of the series of the
zero sequence of length `n`. Then the full statement holds for every word `w` of the full twist:
homotopy equivalence with the complex of every other word, dimensions the coefficients of the
expansion of the rational function `f_{0ⁿ}`, vanishing in odd homological degrees, the
identification of the full twist with the torus braid, and the passage to the closures. -/
theorem fullTwist (n : ℕ) (w₀ : List (Fin (n - 1) × Bool))
    (hw₀ : Braid.BraidGroup.mk n (FreeGroup.mk w₀) = Braid.garside n ^ 2)
    (h₀ : ∀ i j k : ℤ, Module.Finite ℚ (HHH (rouquierEH ℚ n w₀) i j k) ∧
      (Module.finrank ℚ (HHH (rouquierEH ℚ n w₀) i j k) : ℤ) =
        EliasHogancamp.qatCoeff (EliasHogancamp.series (List.replicate n false)) i j k)
    (w : List (Fin (n - 1) × Bool))
    (hw : Braid.BraidGroup.mk n (FreeGroup.mk w) = Braid.garside n ^ 2) :
    (∀ w' : List (Fin (n - 1) × Bool),
        Braid.BraidGroup.mk n (FreeGroup.mk w') = Braid.garside n ^ 2 →
        (rouquierEH ℚ n w).HomotopyEquivalent (rouquierEH ℚ n w')) ∧
      (∀ i j k : ℤ, Module.Finite ℚ (HHH (rouquierEH ℚ n w) i j k) ∧
        (Module.finrank ℚ (HHH (rouquierEH ℚ n w) i j k) : ℚ) =
          HogancampMellit.expansionCoeff (EliasHogancamp.family (List.replicate n false)) i j k) ∧
      (∀ i j k : ℤ, Odd k → Subsingleton (HHH (rouquierEH ℚ n w) i j k)) ∧
      Braid.garside n ^ 2 = Braid.torusBraid n n ∧
      ∀ (m : ℕ) (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m),
        Braid.IsClosure (Braid.torusBraid n n) L → IsLinkHomology ℚ L (HHH (rouquierEH ℚ n w)) := by
  have key := finrank_HHH_rouquierEH_of_word n w₀ hw₀ h₀ w hw
  refine ⟨fun w' hw' => homotopyEquivalent_rouquierEH_of_mk_eq ℚ n w w' (hw.trans hw'.symm),
    fun i j k => ⟨(key i j k).1, ?_⟩, fun i j k hk => ?_, (Braid.torusBraid_self n).symm,
    fun m L hL => ?_⟩
  · rw [EliasHogancamp.expansionCoeff_family, ← (key i j k).2, Int.cast_natCast]
  · have := (key i j k).1
    exact subsingleton_of_finrank_rat
      ((key i j k).2.trans (qatCoeff_eq_zero_of_odd _ i j hk))
  · refine ⟨n, w, 0, 0, 0, ?_, fun i j l => ?_⟩
    · rw [hw, ← Braid.torusBraid_self n]
      exact hL
    · rw [add_zero, add_zero, add_zero]
      exact ⟨LinearEquiv.refl ℚ _⟩

/-- **Elias–Hogancamp, Theorem 1.9, from one word.** Suppose that for one braid word `w₀` of the
full twist on `n` strands the triply graded homology of the Rouquier complex over `ℚ` is
finite-dimensional in every tridegree, with dimensions the coefficients of the series of the zero
sequence of length `n`. Then for every word `w` of the full twist the part of Hochschild degree
zero is finite-dimensional, with dimensions the coefficients of the series
`∑_σ t ^ (a σ + b σ) * q ^ (c σ)` over all functions `σ : {1, …, n} → ℕ`. -/
theorem zeroFullTwist (n : ℕ) (w₀ : List (Fin (n - 1) × Bool))
    (hw₀ : Braid.BraidGroup.mk n (FreeGroup.mk w₀) = Braid.garside n ^ 2)
    (h₀ : ∀ i j k : ℤ, Module.Finite ℚ (HHH (rouquierEH ℚ n w₀) i j k) ∧
      (Module.finrank ℚ (HHH (rouquierEH ℚ n w₀) i j k) : ℤ) =
        EliasHogancamp.qatCoeff (EliasHogancamp.series (List.replicate n false)) i j k)
    (w : List (Fin (n - 1) × Bool))
    (hw : Braid.BraidGroup.mk n (FreeGroup.mk w) = Braid.garside n ^ 2) (i k : ℤ) :
    Module.Finite ℚ (HHH (rouquierEH ℚ n w) i 0 k) ∧
      (Module.finrank ℚ (HHH (rouquierEH ℚ n w) i 0 k) : ℤ) =
        EliasHogancamp.qatCoeff
          (PowerSeries.mk fun d => ∑ σ ∈ Finset.Nat.antidiagonalTuple n d,
            MvPolynomial.X 1 ^
              ((∑ᶠ m : ℕ, (Finset.univ.filter fun l => σ l = m).card.choose 2) +
                (Finset.univ.filter fun p : Fin n × Fin n =>
                  p.1 < p.2 ∧ σ p.2 = σ p.1 + 1).card))
          i 0 k :=
  have key := finrank_HHH_rouquierEH_of_word n w₀ hw₀ h₀ w hw i 0 k
  ⟨key.1, key.2.trans (EliasHogancamp.DegreeZeroFamily.qatCoeff_series_replicate_false n i k)⟩

/-- The triply graded homology of the Rouquier complex of a braid word, in the normalisation of
Hogancamp and Mellit, is a triply graded homology of every link that the braid closes to. -/
theorem isLinkHomology_HHH_rouquierHM (k : Type) [CommRing k] {n m : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (w : List (Fin (n - 1) × Bool))
    (hL : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) L) :
    IsLinkHomology k L (HHH (rouquierHM k n w)) := by
  refine ⟨n, w, -(w.map fun x => if x.2 then (1 : ℤ) else -1).sum, 0,
    (w.map fun x => if x.2 then (1 : ℤ) else -1).sum, hL, fun i j l => ?_⟩
  obtain ⟨f⟩ := Crossing.HHH_rouquierEH_nonempty_linearEquiv k n w
    (i + -(w.map fun x => if x.2 then (1 : ℤ) else -1).sum) j
    (l + (w.map fun x => if x.2 then (1 : ℤ) else -1).sum)
  rw [neg_add_cancel_right, add_sub_cancel_right] at f
  rw [add_zero]
  exact ⟨f.symm⟩

/-- Freeness, finiteness and the rank of an abelian group pass along an isomorphism that is linear
for any two structures of module over the integers on the two groups; the conclusion is for the
canonical structures. -/
theorem free_finite_finrank_of_linearEquiv {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (iM : Module ℤ M) (iN : Module ℤ N)
    (e : @LinearEquiv ℤ ℤ _ _ (RingHom.id ℤ) (RingHom.id ℤ) _ _ M N _ _ iM iN) (c : ℚ)
    (h : @Module.Free ℤ N _ _ (AddCommGroup.toIntModule N) ∧
      @Module.Finite ℤ N _ _ (AddCommGroup.toIntModule N) ∧
      (@Module.finrank ℤ N _ _ (AddCommGroup.toIntModule N) : ℚ) = c) :
    @Module.Free ℤ M _ _ (AddCommGroup.toIntModule M) ∧
      @Module.Finite ℤ M _ _ (AddCommGroup.toIntModule M) ∧
      (@Module.finrank ℤ M _ _ (AddCommGroup.toIntModule M) : ℚ) = c := by
  obtain rfl : iM = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  obtain rfl : iN = AddCommGroup.toIntModule N := Subsingleton.elim _ _
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨Module.Free.of_equiv e.symm, Module.Finite.equiv e.symm, by rw [e.finrank_eq, h3]⟩

/-- Transport of the ranks along words of the same braid, in the normalisation of Hogancamp and
Mellit over the integers: if the homology of one word is free of finite rank in every tridegree,
with ranks given by a function `c`, then so is the homology of every other word of the braid. -/
theorem free_finite_finrank_of_mk_eq {n : ℕ} (w₀ w : List (Fin (n - 1) × Bool))
    (h : Braid.BraidGroup.mk n (FreeGroup.mk w) = Braid.BraidGroup.mk n (FreeGroup.mk w₀))
    (c : ℤ → ℤ → ℤ → ℚ)
    (h₀ : ∀ i j k : ℤ, Module.Free ℤ (HHH (rouquierHM ℤ n w₀) i j k) ∧
      Module.Finite ℤ (HHH (rouquierHM ℤ n w₀) i j k) ∧
      (Module.finrank ℤ (HHH (rouquierHM ℤ n w₀) i j k) : ℚ) = c i j k) (i j k : ℤ) :
    Module.Free ℤ (HHH (rouquierHM ℤ n w) i j k) ∧
      Module.Finite ℤ (HHH (rouquierHM ℤ n w) i j k) ∧
      (Module.finrank ℤ (HHH (rouquierHM ℤ n w) i j k) : ℚ) = c i j k := by
  obtain ⟨e⟩ := (homotopyEquivalent_rouquierHM_of_mk_eq ℤ n w w₀ h).nonempty_linearEquiv_HHH i j k
  exact free_finite_finrank_of_linearEquiv _ _ e _ (h₀ i j k)

/-- **Hogancamp–Mellit, Theorem 1.2, for the braid `(σ_1 ⋯ σ_{m-1})ⁿ`, from one word.** Suppose
that for one braid word `w₀` of the torus braid on `m ≥ 1` strands with `n` twists the triply
graded homology of the Rouquier complex over `ℤ` is free of finite rank in every tridegree, with
ranks the coefficients of the expansion of `p(0ᵐ, 0ⁿ)`. Then the full statement holds for every
word `w` of that braid. -/
theorem torusBraid (m n : ℕ) (hm : 1 ≤ m) (w₀ : List (Fin (m - 1) × Bool))
    (hw₀ : Braid.BraidGroup.mk m (FreeGroup.mk w₀) = Braid.torusBraid m n)
    (h₀ : ∀ i j k : ℤ, Module.Free ℤ (HHH (rouquierHM ℤ m w₀) i j k) ∧
      Module.Finite ℤ (HHH (rouquierHM ℤ m w₀) i j k) ∧
      (Module.finrank ℤ (HHH (rouquierHM ℤ m w₀) i j k) : ℚ) =
        HogancampMellit.expansionCoeff
          (HogancampMellit.poly (List.replicate m false) (List.replicate n false)) i j k)
    (w : List (Fin (m - 1) × Bool))
    (hw : Braid.BraidGroup.mk m (FreeGroup.mk w) = Braid.torusBraid m n) :
    (∀ i j k : ℤ, Module.Free ℤ (HHH (rouquierHM ℤ m w) i j k) ∧
        Module.Finite ℤ (HHH (rouquierHM ℤ m w) i j k) ∧
        (Module.finrank ℤ (HHH (rouquierHM ℤ m w) i j k) : ℚ) =
          HogancampMellit.expansionCoeff
            (HogancampMellit.poly (List.replicate m false) (List.replicate n false)) i j k) ∧
      (1 ≤ n → HogancampMellit.poly (List.replicate m false) (List.replicate n false) =
        (1 - algebraMap (MvPolynomial (Fin 3) ℚ) (FractionRing (MvPolynomial (Fin 3) ℚ))
          (MvPolynomial.X 0))⁻¹ *
          HogancampMellit.poly (true :: List.replicate (m - 1) false)
            (true :: List.replicate (n - 1) false)) := by
  refine ⟨free_finite_finrank_of_mk_eq w₀ w (hw.trans hw₀.symm) _ h₀, fun hn => ?_⟩
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact HogancampMellit.poly_replicate_succ m' n'

/-- **Hogancamp–Mellit, Theorem 1.2 and Corollary 1.4, for the braid `X_{m,n}`, from one word.**
Suppose that for one braid word `w₀` of the braid `X_{m,n}` on `m + n` strands the triply graded
homology of the Rouquier complex over `ℤ` is free of finite rank in every tridegree, with ranks the
coefficients of the expansion of `p(0ᵐ, 0ⁿ)`. Then the full statement holds for every word `w` of
that braid: the same ranks, vanishing in odd homological degrees, the identity for `p(0ᵐ, 0ⁿ)`,
and the passage to the closures. -/
theorem blockCrossing (m n : ℕ) (w₀ : List (Fin (m + n - 1) × Bool))
    (hw₀ : Braid.BraidGroup.mk (m + n) (FreeGroup.mk w₀) = Braid.blockCrossing m n)
    (h₀ : ∀ i j k : ℤ, Module.Free ℤ (HHH (rouquierHM ℤ (m + n) w₀) i j k) ∧
      Module.Finite ℤ (HHH (rouquierHM ℤ (m + n) w₀) i j k) ∧
      (Module.finrank ℤ (HHH (rouquierHM ℤ (m + n) w₀) i j k) : ℚ) =
        HogancampMellit.expansionCoeff
          (HogancampMellit.poly (List.replicate m false) (List.replicate n false)) i j k)
    (w : List (Fin (m + n - 1) × Bool))
    (hw : Braid.BraidGroup.mk (m + n) (FreeGroup.mk w) = Braid.blockCrossing m n) :
    (∀ i j k : ℤ, Module.Free ℤ (HHH (rouquierHM ℤ (m + n) w) i j k) ∧
        Module.Finite ℤ (HHH (rouquierHM ℤ (m + n) w) i j k) ∧
        (Module.finrank ℤ (HHH (rouquierHM ℤ (m + n) w) i j k) : ℚ) =
          HogancampMellit.expansionCoeff
            (HogancampMellit.poly (List.replicate m false) (List.replicate n false)) i j k) ∧
      (∀ i j k : ℤ, Odd k → Subsingleton (HHH (rouquierHM ℤ (m + n) w) i j k)) ∧
      (1 ≤ m → 1 ≤ n → HogancampMellit.poly (List.replicate m false) (List.replicate n false) =
        (1 - algebraMap (MvPolynomial (Fin 3) ℚ) (FractionRing (MvPolynomial (Fin 3) ℚ))
          (MvPolynomial.X 0))⁻¹ *
          HogancampMellit.poly (true :: List.replicate (m - 1) false)
            (true :: List.replicate (n - 1) false)) ∧
      ∀ (c : ℕ) (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) c),
        Braid.IsClosure (Braid.blockCrossing m n) L →
          IsLinkHomology ℤ L (HHH (rouquierHM ℤ (m + n) w)) := by
  have key := free_finite_finrank_of_mk_eq w₀ w (hw.trans hw₀.symm) _ h₀
  refine ⟨key, fun i j k hk => ?_, fun hm hn => ?_, fun c L hL => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := key i j k
    refine subsingleton_of_finrank_int (h3.trans ?_)
    refine HogancampMellit.expansionCoeff_eq_zero_of_not_even
      (HogancampMellit.poly_mem_coeffSemiring _ _ ?_) i j (Int.not_even_iff_odd.mpr hk)
    rw [HogancampMellit.count_true_replicate_false, HogancampMellit.count_true_replicate_false]
  · obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact HogancampMellit.poly_replicate_succ m' n'
  · have hL' : Braid.IsClosure (Braid.BraidGroup.mk (m + n) (FreeGroup.mk w)) L := by
      rw [hw]
      exact hL
    have h := isLinkHomology_HHH_rouquierHM ℤ w hL'
    convert h
    exact Subsingleton.elim _ _

end TorusAssembly

end Soergel
