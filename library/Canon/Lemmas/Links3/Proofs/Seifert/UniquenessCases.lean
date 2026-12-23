/-
The cases in the uniqueness of Seifert fibrations up to isotopy.
-/
import Canon.Lemmas.Links3.Proofs.Seifert.SymbolEulerNumber
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Large.Assembly
import Canon.Published3.Seifert.UniquenessCases

/-!
# The cases of the uniqueness of Seifert fibrations

The list of exceptions, the fibrations over a sphere with three cone points, and those among them
whose Euler number is not zero, in the proof of uniqueness and in the library.

## Main results

* `Published3.Links.Seifert.isIsotopyExcluded_iff`
* `Published3.Links.Seifert.isTriangle_iff`
* `Published3.Links.Seifert.isSmallBase_iff`
-/

open Manifold3 Published3.Seifert

namespace Published3.Links.Seifert

variable {I : SeifertSymbol}

/-- The base is the sphere with three cone points. -/
theorem isTriangle_iff : SeifertIsotopy.IsTriangle I ↔ HasTriangleBase I :=
  Iff.rfl

/-- The base is the sphere with three cone points, and the Euler number is not zero. -/
theorem isSmallBase_iff : I.IsSmallBase ↔ IsSmallTriangle I := by
  simp only [SeifertSymbol.IsSmallBase, IsSmallTriangle, HasTriangleBase, and_assoc,
    SymbolEulerNumber.symbolEulerNumber_eq, neg_ne_zero]

/-- Of three numbers at least two are `2` if and only if they are `2`, `2` and some `n`. -/
theorem card_eq_three_and_le_count_iff {s : Multiset ℕ} :
    Multiset.card s = 3 ∧ 2 ≤ s.count 2 ↔ ∃ n, s = {2, 2, n} := by
  constructor
  · rintro ⟨h, h2⟩
    obtain ⟨t, rfl⟩ := Multiset.le_iff_exists_add.1 (Multiset.le_count_iff_replicate_le.1 h2)
    rw [Multiset.card_add, Multiset.card_replicate] at h
    obtain ⟨n, rfl⟩ := Multiset.card_eq_one.1 (by omega : Multiset.card t = 1)
    exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩
    exact ⟨rfl, Multiset.le_count_iff_replicate_le.2 (Multiset.le_add_right _ {n})⟩

/-- The first entries are `n` times `a` exactly for `n` pairs that all begin with `a`. -/
theorem map_fst_eq_replicate_iff {s : Multiset (ℕ × ℤ)} {n a : ℕ} :
    s.map Prod.fst = Multiset.replicate n a ↔ Multiset.card s = n ∧ ∀ x ∈ s, x.1 = a := by
  rw [Multiset.eq_replicate, Multiset.card_map, Multiset.forall_mem_map_iff]

/-- **The list of exceptions** to the uniqueness up to isotopy. -/
theorem isIsotopyExcluded_iff : I.IsIsotopyExcluded ↔ IsIsotopyException I := by
  have h3 := card_eq_three_and_le_count_iff (s := I.pairs.map Prod.fst)
  rw [Multiset.card_map] at h3
  have h4 : I.pairs.map Prod.fst = {2, 2, 2, 2} ↔ _ := map_fst_eq_replicate_iff (n := 4)
  have h2 : I.pairs.map Prod.fst = {2, 2} ↔ _ := map_fst_eq_replicate_iff (n := 2)
  refine or_congr_right (or_congr (and_congr_right fun _ => and_congr_right fun _ => h3)
    (or_congr_right (and_congr (SymbolEulerNumber.symbolEulerNumber_eq I ▸ neg_eq_zero.symm) ?_)))
  rw [h4, h2, Multiset.card_eq_zero]
  exact iff_of_eq (by ac_rfl)

end Published3.Links.Seifert
