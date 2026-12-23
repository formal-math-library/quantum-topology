/-
Words of crossings in the Temperley–Lieb category and the representation of the braid group.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.Stacking.CrossingWord
import Canon.Lemmas.Links3.Proofs.TemperleyLieb.Algebra
import Canon.Lemmas.TemperleyLieb.Models
import Canon.Lemmas.TemperleyLieb.Presentation
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.Algebra
import Canon.Skein.Braid.Representation

/-!
# Words of crossings

The proofs attach to a word of neighbouring places the composite of the resolved crossings there, in
a Temperley–Lieb category of planar matchings, the first letter at the bottom. It is the product of
the elements `A + A⁻¹ eₖ` of the presented Temperley–Lieb algebra, for every loop value. Officially
a braid acts through that algebra by `TemperleyLieb.braidRep`. For the loop value `-A² - A⁻²`, for
which the crossings are units, the composite of a word is the official value of the braid with that
word, read from the top.

## Main results

* `CrossingWord.exists_algEquiv`: the presented algebra and the algebra of planar matchings.
* `CrossingWord.exists_algEquiv_crossingWord_eq_prod`: words of crossings, for every loop value.
* `CrossingWord.exists_algEquiv_crossingWord`: words of crossings and braids.
-/

noncomputable section

open CategoryTheory

namespace Published3.Links.CrossingWord

universe u

variable {R : Type u} [CommRing R]

/-- The presented Temperley–Lieb algebra is the algebra of diagrams, with the same generators. -/
theorem exists_algEquiv (δ : R) (n : ℕ) :
    ∃ Φ : _root_.TemperleyLieb R δ n ≃ₐ[R] Canon.TemperleyLieb δ n,
      ∀ i, Φ (_root_.TemperleyLieb.e R δ n i) = Canon.TL.e δ i := by
  let f : _root_.TemperleyLieb R δ n →ₐ[R] Canon.TemperleyLieb δ n :=
    TemperleyLieb.Model.lift δ n (Canon.TL.e δ) (fun i => Canon.TL.e_mul_self i)
      (fun i j h => Canon.TL.e_mul_e_mul_e (by omega)) fun i j h => Canon.TL.e_comm (.inl h)
  have hf : ∀ i, f (_root_.TemperleyLieb.e R δ n i) = Canon.TL.e δ i := fun i =>
    TemperleyLieb.Model.lift_e ..
  obtain ⟨g, hg⟩ := TemperleyLiebB.TL.exists_algHom_of_relations (k := R) (δ := δ) (n := n)
    (fun i => if hi : i < n - 1 then _root_.TemperleyLieb.e R δ n ⟨i, hi⟩ else 0)
    (fun i hi => by
      rw [dif_pos (by omega : i < n - 1)]
      exact TemperleyLieb.e_sq δ n _)
    (fun i j hi hj hij => by
      rw [dif_pos (by omega : i < n - 1), dif_pos (by omega : j < n - 1)]
      exact TemperleyLieb.e_triple δ n (by simp only; omega))
    (fun i j hi hj hij => by
      rw [dif_pos (by omega : i < n - 1), dif_pos (by omega : j < n - 1)]
      exact TemperleyLieb.e_comm δ n (by simp only; omega))
  have hg' : ∀ i : Fin (n - 1), (g.comp (TemperleyLieb.algEquiv δ n).symm.toAlgHom)
      (Canon.TL.e δ i) = _root_.TemperleyLieb.e R δ n i := fun i => by
    have hi : (i : ℕ) + 1 < n := by omega
    refine (congrArg g ((TemperleyLieb.algEquiv δ n).symm_apply_eq.2
      (TemperleyLieb.algEquiv_gen δ i hi).symm)).trans ((hg i hi).trans (dif_pos i.2))
  refine ⟨AlgEquiv.ofAlgHom f (g.comp (TemperleyLieb.algEquiv δ n).symm.toAlgHom) ?_ ?_, hf⟩
  · refine AlgHom.ext_of_adjoin_eq_top (Canon.TL.adjoin_range_e δ) ?_
    rintro _ ⟨i, rfl⟩
    exact (congrArg f (hg' i)).trans (hf i)
  · refine RingQuot.ringQuot_ext' R _ _ (FreeAlgebra.hom_ext (funext fun i => ?_))
    exact (congrArg (g.comp (TemperleyLieb.algEquiv δ n).symm.toAlgHom) (hf i)).trans (hg' i)

/-- The value of the representation on a generator. -/
theorem braidRep_sigma (A : Rˣ) {n : ℕ} (k : Fin (n - 1)) :
    (_root_.TemperleyLieb.braidRep n A (BraidGroup.sigma k)).val =
      (A : R) • 1 + ((A⁻¹ : Rˣ) : R) • _root_.TemperleyLieb.e R _ n k :=
  congrArg Units.val (PresentedGroup.toGroup.of _)

/-- **Words of crossings.** For every loop value there is an isomorphism from the presented
Temperley–Lieb algebra to that of planar matchings which keeps the generators and sends the product
of the elements `A + A⁻¹ eₖ`, over the letters of a word, to the composite of the crossings of the
word. The first letter of the word is the lowest crossing, so it is the last factor. -/
theorem exists_algEquiv_crossingWord_eq_prod (A : Rˣ) (δ : R) (n : ℕ) :
    ∃ Φ : _root_.TemperleyLieb R δ n ≃ₐ[R] Canon.TemperleyLieb δ n,
      (∀ i, Φ (_root_.TemperleyLieb.e R δ n i) = Canon.TL.e δ i) ∧
      ∀ w : List (Fin (n - 1)), Canon.TL.crossingWord A δ w =
        Φ ((w.map fun k => (A : R) • (1 : _root_.TemperleyLieb R δ n) +
          ((A⁻¹ : Rˣ) : R) • _root_.TemperleyLieb.e R δ n k).reverse.prod) := by
  obtain ⟨Φ, hΦ⟩ := exists_algEquiv δ n
  refine ⟨Φ, hΦ, fun w => ?_⟩
  induction w using List.reverseRecOn with
  | nil => exact (map_one Φ).symm
  | append_singleton w k ih =>
    have hk : Canon.TL.crossingAt A δ k = Φ ((A : R) • (1 : _root_.TemperleyLieb R δ n) +
        ((A⁻¹ : Rˣ) : R) • _root_.TemperleyLieb.e R δ n k) := by
      rw [map_add, map_smul, map_smul, map_one, hΦ]
      rfl
    rw [Canon.TL.crossingWord_concat, ih, hk, List.map_append, List.reverse_append,
      List.prod_append, map_mul]
    simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.prod_singleton, End.mul_def]

/-- The official value of the braid of a word is the product of the elements `A + A⁻¹ eₖ`. -/
theorem braidRep_prod (A : Rˣ) {n : ℕ} (w : List (Fin (n - 1))) :
    (_root_.TemperleyLieb.braidRep n A (w.map BraidGroup.sigma).prod).val =
      (w.map fun k => (A : R) • 1 + ((A⁻¹ : Rˣ) : R) • _root_.TemperleyLieb.e R _ n k).prod := by
  induction w with
  | nil => exact congrArg Units.val (map_one (_root_.TemperleyLieb.braidRep n A))
  | cons k w ih =>
    rw [List.map_cons, List.prod_cons, map_mul, Units.val_mul, ih, braidRep_sigma, List.map_cons,
      List.prod_cons]

/-- **Words of crossings are braids.** For the loop value `-A² - A⁻²` there is an isomorphism from
the presented Temperley–Lieb algebra to that of planar matchings which keeps the generators and
sends the official value of a braid to the composite of the crossings of its word. The first letter
of the word is the lowest crossing, so it is the last factor of the braid. -/
theorem exists_algEquiv_crossingWord (A : Rˣ) (n : ℕ) :
    ∃ Φ : _root_.TemperleyLieb R (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) n ≃ₐ[R]
        Canon.TemperleyLieb (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) n,
      (∀ i, Φ (_root_.TemperleyLieb.e R _ n i) = Canon.TL.e _ i) ∧
      ∀ w : List (Fin (n - 1)), Canon.TL.crossingWord A _ w =
        Φ (_root_.TemperleyLieb.braidRep n A (w.map BraidGroup.sigma).reverse.prod) := by
  obtain ⟨Φ, hΦ, h⟩ :=
    exists_algEquiv_crossingWord_eq_prod A (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) n
  refine ⟨Φ, hΦ, fun w => (h w).trans (congrArg Φ ?_)⟩
  rw [← List.map_reverse, ← List.map_reverse, braidRep_prod]

end Published3.Links.CrossingWord
