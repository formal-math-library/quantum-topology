/-
Finitely many minimal non-degenerate extensions of a braided fusion category.
-/
import Canon.Lemmas.Links3.ModularExtension.DimensionCriterion
import Canon.Lemmas.ModularExtension.EquivalentExtension
import Canon.Lemmas.ModularExtension.Finiteness.Embedding
import Canon.Lemmas.ModularExtension.Finiteness.Rank
import Canon.Lemmas.TensorCat.RankFiniteness.BraidedAssembly
import Canon.Lemmas.TensorCat.RankFiniteness.BraidedBound
import Canon.ModularExtension.MinimalClasses

/-!
# Finitely many minimal non-degenerate extensions

A braided fusion category `C` over the complex numbers has, up to equivalence, only finitely many
minimal non-degenerate extensions `(M, ι)`: the global dimension of `M` is that of `C` times that of
the Müger centre of `C`, so the rank of `M` is bounded; there are finitely many braided fusion
categories of given rank, and finitely many tensor embeddings of `C` in each.

## Main result

* `TensorCat.finite_minimalMext`
-/

open CategoryTheory MonoidalCategory

universe v u

namespace TensorCat

/-- **A braided fusion category over the complex numbers has finitely many classes of minimal
non-degenerate extensions.** -/
theorem finite_minimalMext (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [BraidedCategory C] [IsFusion ℂ C] : Finite (MinimalMext C) := by
  by_contra hinf
  have : Infinite (MinimalMext C) := not_finite_iff_infinite.1 hinf
  let E (x : MinimalMext C) : MinimalExtension C := x.out
  have hE (x y : MinimalMext C) (h : IsEquivalentExtension (E x).ι (E y).ι) : x = y := by
    rw [← Quot.out_eq x, ← Quot.out_eq y]
    exact Quot.sound h
  -- infinitely many of the extensions have the same rank
  obtain ⟨_⟩ := IsMultitensor.rigid (k := ℂ) (C := C)
  obtain ⟨R, hR⟩ := exists_rank_le_of_globalDim_eq.{0, v, u}
    (globalDim ℂ C * globalDim ℂ (mugerCenter C).FullSubcategory)
  have hrank (x : MinimalMext C) : rank (E x).carrier < R + 1 := by
    obtain ⟨_⟩ := IsMultitensor.rigid (k := ℂ) (C := (E x).carrier)
    exact Nat.lt_succ_of_le (hR (E x).carrier
      ((Published3.isMinimalExtension_iff_globalDim_eq (E x).ι
        (E x).isMinimalExtension.hasTrivialMugerCenter).1 (E x).isMinimalExtension))
  obtain ⟨r, hr⟩ := Finite.exists_infinite_fiber fun x => (⟨_, hrank x⟩ : Fin (R + 1))
  -- infinitely many of these are braided equivalent
  obtain ⟨L, hL⟩ := exists_FPdimCat_le_of_rank_braided.{0, v, u} ℂ r
  obtain ⟨N, hN⟩ := exists_bound_isBraidedEquivalent_of_FPdimCat_le.{v, u} r L hL
  let X : Set (MinimalMext C) := (fun x => (⟨_, hrank x⟩ : Fin (R + 1))) ⁻¹' {r}
  let S : Setoid X := ⟨fun x y => IsBraidedEquivalent ℂ (E x).carrier (E y).carrier,
    fun _ => IsBraidedEquivalent.refl ℂ _, fun h => h.symm, fun h h' => h.trans h'⟩
  have : Finite (Quotient S) := by
    by_contra hS
    have : Infinite (Quotient S) := not_finite_iff_infinite.1 hS
    let g := Infinite.natEmbedding (Quotient S)
    obtain ⟨i, j, hij, h⟩ := hN (fun i : Fin (N + 1) => (E (g i).out).carrier)
      fun i => congrArg Fin.val (g i).out.2
    exact hij (Fin.ext (g.injective (Quotient.out_equiv_out.1 h)))
  have : Infinite X := hr
  obtain ⟨q, hq⟩ := Finite.exists_infinite_fiber (Quotient.mk S)
  -- two of the embeddings in one of the categories are monoidally isomorphic
  have hF (x : Quotient.mk S ⁻¹' {q}) : IsBraidedEquivalent ℂ (E x).carrier (E q.out).carrier :=
    Quotient.exact (x.2.trans q.out_eq.symm)
  choose F _ hF _ using hF
  have (x : Quotient.mk S ⁻¹' {q}) : (F x).Additive := (hF x).additive
  have (x : Quotient.mk S ⁻¹' {q}) : (F x).Linear ℂ := (hF x).linear
  obtain ⟨x, y, hxy, e, he⟩ := exists_isMonoidalIso_of_infinite ℂ
    (fun x : Quotient.mk S ⁻¹' {q} => (E x).ι ⋙ F x) fun x => inferInstance
  exact hxy (Subtype.ext (Subtype.ext (hE _ _
    (((IsEquivalentExtension.comp_equivalence _ (F x)).trans (IsEquivalentExtension.of_iso e)).trans
      (IsEquivalentExtension.comp_equivalence _ (F y)).symm))))

end TensorCat
