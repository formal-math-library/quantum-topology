import Canon.Lemmas.Links3.NormalSurface.ProductBlock
import Canon.Lemmas.Links3.Proofs.NormalSurface.FlatSurface
import Canon.Lemmas.NormalSurfaces.Crushing.ParallelFibres

/-!
# The rooms between parallel normal discs in the proofs and officially

`NormalSurfaces.ParallelCell x` numbers the rooms between consecutive discs of one type in all
tetrahedra of a triangulation, where `x (t, k)` is the number of the discs of the type `k` in the
tetrahedron `t`, and `NormalSurfaces.parallelSet η` is a room without two slabs of the thickness
`η`.  For `η = 0` the rooms are the official product blocks of the tetrahedra, cut along the flat
discs.

## Main results

* `Published3.Links.ProductBlock.isProductBlock_parallelSet`: the rooms are product blocks.
* `Published3.Links.ProductBlock.existsUnique_parallelCell`: every product block is one room.
-/

open NormalSurface NormalSurfaces Set

namespace Published3.Links.ProductBlock

variable {τ : Type} {g : TetrahedralGluing τ} {x : τ × Fin 10 → ℕ}

/-- The flat discs in a tetrahedron are numbered in their order. -/
theorem exists_isStack (hx : IsFlatCoordinates g x) (t : τ) :
    ∃ c : (Σ k : Fin 7, Fin (x (t, k.castLE (by norm_num)))) → Fin 4 → ℝ, FlatBlock.IsStack c ∧
      ∀ p y, affineValue (c p) y = discLevel x t p.1 (y : Fin 4 → ℝ) - ((p.2 : ℕ) + 1) := by
  choose w hw hneg hpos using FlatSurface.exists_discLevel_eq hx t
  have hc (p : Σ k : Fin 7, Fin (x (t, k.castLE (by norm_num)))) (y : stdSimplex ℝ (Fin 4)) :
      affineValue (fun i => w p.1 i - ((p.2 : ℕ) + 1)) y =
        discLevel x t p.1 (y : Fin 4 → ℝ) - ((p.2 : ℕ) + 1) := by
    simp only [hw, affineValue, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, coord_sum,
      mul_one, mul_comm (w _ _)]
  refine ⟨_, ⟨fun p i hi => ?_, fun p i hi => ?_, fun {p q y} hp hq => ?_,
    fun {k i j} hij y hy => ?_⟩, hc⟩
  · have := hneg p.1 i hi
    have : (0 : ℝ) ≤ (p.2 : ℕ) := Nat.cast_nonneg _
    linarith
  · have := hpos p.1 i hi
    have : ((p.2 : ℕ) : ℝ) < x (t, p.1.castLE (by norm_num)) := by exact_mod_cast p.2.isLt
    linarith
  · rw [hc, sub_eq_zero] at hp hq
    by_contra hne
    refine disjoint_left.1 (hx.disjoint_flatPiece p.2.isLt q.2.isLt ?_) (mem_flatPiece_iff.2 hp)
      (mem_flatPiece_iff.2 hq)
    obtain ⟨k, i⟩ := p
    obtain ⟨l, j⟩ := q
    rintro ⟨rfl, e⟩
    exact hne (congrArg _ (Fin.ext e))
  · rw [hc, sub_eq_zero] at hy
    rw [hc, hy]
    have : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij
    linarith

/-- The flat discs and the regions between them. -/
theorem wall_eq_and_region_eq {t : τ}
    {c : (Σ k : Fin 7, Fin (x (t, k.castLE (by norm_num)))) → Fin 4 → ℝ}
    (hc : ∀ p y, affineValue (c p) y = discLevel x t p.1 (y : Fin 4 → ℝ) - ((p.2 : ℕ) + 1)) :
    FlatBlock.wall c = flatBand x t {0} ∧
      ∀ q, FlatBlock.region c q = parallelSet 0 (⟨t, q⟩ : ParallelCell x) := by
  constructor
  · ext y
    simp only [FlatBlock.wall, hc, flatBand, mem_ofPred_eq, mem_singleton_iff, Sigma.exists,
      Fin.exists_iff, exists_prop]
  · intro q
    ext y
    simp only [FlatBlock.region, parallelSet, hc, mem_ofPred_eq, mem_Icc, sub_nonneg, add_zero,
      sub_zero, tsub_le_iff_right, zero_add]
    push_cast
    rw [add_assoc ((q.2 : ℕ) : ℝ) 1 1, one_add_one_eq_two]

/-- **The rooms** of the proofs are product blocks of the tetrahedra cut along the flat discs. -/
theorem isProductBlock_parallelSet (hx : IsFlatCoordinates g x) (P : ParallelCell x) :
    IsProductBlock (flatBand x P.1 {0}) (parallelSet 0 P) := by
  obtain ⟨c, hc, hc'⟩ := exists_isStack hx P.1
  obtain ⟨h1, h2⟩ := wall_eq_and_region_eq hc'
  rw [← h1, ← h2 P.2]
  exact hc.isProductBlock_region P.2

/-- Every product block of a tetrahedron cut along the flat discs is exactly one room. -/
theorem existsUnique_parallelCell (hx : IsFlatCoordinates g x) {t : τ}
    {B : Set (stdSimplex ℝ (Fin 4))} (hB : IsProductBlock (flatBand x t {0}) B) :
    ∃! q, B = parallelSet 0 (⟨t, q⟩ : ParallelCell x) := by
  obtain ⟨c, hc, hc'⟩ := exists_isStack hx t
  obtain ⟨h1, h2⟩ := wall_eq_and_region_eq hc'
  obtain ⟨q, rfl⟩ := hc.exists_eq_region (h1 ▸ hB)
  exact ⟨q, h2 q, fun q' e => hc.region_injective ((h2 q').trans e.symm)⟩

end Published3.Links.ProductBlock
