/-
Parallel copies of a vertical annulus in a thickened surface are powers for the stacking product.
-/
import Canon.Lemmas.Skein.Algebra
import Canon.Lemmas.Skein.Cable
import Canon.Lemmas.Skein.VerticalBandFamily

/-!
# Parallel copies of a vertical annulus are powers

Let `γ` be a simple closed curve of a surface `F`. In the thickened surface `F × ℝ` the vertical
annulus over `γ` is the product of `γ` with the interval `[-1, 1]` of heights, and `k` parallel
copies of it are the products of `γ` with the `k` intervals of `Skein.parallelStrip k`. Stacking
the vertical annulus below `k` parallel copies gives a link that is joined by an isotopy of bands
to `k + 1` parallel copies. Hence the class of `k` parallel copies in the skein algebra of `F` is
the `k`-th power of the class of the annulus.

## Main statements

* `Skein.exists_framedLink_prod_parallelStrip`: the `k` parallel copies form a framed link.
* `Skein.bandIsotopic_stack_prod_parallelStrip`: `k` parallel copies stacked above the annulus
  are joined to `k + 1` parallel copies by an isotopy of bands.
* `Skein.mk_prod_parallelStrip_eq_pow`: the class of `k` parallel copies is the `k`-th power of
  the class of the annulus in the skein algebra.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

open Height

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The lower end of a parallel strip lies below its upper end. -/
theorem strip_lower_lt_upper {k : ℕ} (hk : 0 < k) (j : ℕ) :
    -1 + 4 * (j : ℝ) / (2 * (k : ℝ) - 1) < -1 + (4 * (j : ℝ) + 2) / (2 * (k : ℝ) - 1) := by
  have h := two_mul_natCast_sub_one_pos hk
  have h2 : 4 * (j : ℝ) / (2 * (k : ℝ) - 1) < (4 * (j : ℝ) + 2) / (2 * (k : ℝ) - 1) :=
    div_lt_div_of_pos_right (lt_add_of_pos_right _ zero_lt_two) h
  exact add_lt_add_of_le_of_lt (by norm_num) h2

/-- The parallel strips are in increasing order: the upper end of a strip lies below the lower
end of every later strip. -/
theorem strip_upper_lt_lower {k : ℕ} (hk : 0 < k) {i j : ℕ} (hij : i < j) :
    -1 + (4 * (i : ℝ) + 2) / (2 * (k : ℝ) - 1) < -1 + 4 * (j : ℝ) / (2 * (k : ℝ) - 1) := by
  have h := two_mul_natCast_sub_one_pos hk
  have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  have h2 : (4 * (i : ℝ) + 2) / (2 * (k : ℝ) - 1) < 4 * (j : ℝ) / (2 * (k : ℝ) - 1) :=
    div_lt_div_of_pos_right (by linarith) h
  exact add_lt_add_of_le_of_lt (by norm_num) h2

omit [TopologicalSpace F] in
/-- The product of a set with the parallel strips is the union of its products with the
intervals of heights of the strips. -/
theorem prod_parallelStrip_eq_iUnion (S : Set F) (k : ℕ) :
    S ×ˢ parallelStrip k = ⋃ j : Fin k, S ×ˢ
      Icc (-1 + 4 * ((j : ℕ) : ℝ) / (2 * (k : ℝ) - 1))
        (-1 + (4 * ((j : ℕ) : ℝ) + 2) / (2 * (k : ℝ) - 1)) := by
  ext ⟨x, t⟩
  simp only [mem_prod, mem_iUnion, mem_parallelStrip_iff_Icc]
  constructor
  · rintro ⟨hx, j, hj, ht⟩
    exact ⟨⟨j, hj⟩, hx, ht⟩
  · rintro ⟨j, hx, ht⟩
    exact ⟨hx, j, j.2, ht⟩

/-- The `k` parallel copies of the vertical annulus over a simple closed curve of `F` form a
framed link of the thickened surface. -/
theorem exists_framedLink_prod_parallelStrip [T2Space F] [IsManifold I ∞ F] {γ : ℝ → F}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hγp : Function.Periodic γ 1) (himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0)
    (hinj : ∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k) (hint : ∀ t, I.IsInteriorPoint (γ t))
    (k : ℕ) :
    ∃ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      (L : Set (F × ℝ)) = range γ ×ˢ parallelStrip k := by
  obtain ⟨n, β, hβ, h⟩ := exists_isBandFamily_iUnion_prod_Icc (I := I) (γ := fun _ : Fin k => γ)
    (a := fun j => -1 + 4 * ((j : ℕ) : ℝ) / (2 * (k : ℝ) - 1))
    (b := fun j => -1 + (4 * ((j : ℕ) : ℝ) + 2) / (2 * (k : ℝ) - 1))
    (fun j => strip_lower_lt_upper (Nat.zero_lt_of_lt j.2) j) (fun _ => hγ) (fun _ => hγp)
    (fun _ => himm) (fun _ => hinj)
    (fun i j hij _ => by
      have hk : 0 < k := Nat.zero_lt_of_lt i.2
      rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h) : (i : ℕ) ≠ j) with h | h
      · exact Or.inl (strip_upper_lt_lower hk h)
      · exact Or.inr (strip_upper_lt_lower hk h))
    (fun _ => hint)
  refine ⟨⟨_, n, β, hβ, h⟩, ?_⟩
  rw [prod_parallelStrip_eq_iUnion]
  rfl

/-- Stacking `k` parallel copies of the vertical annulus over a simple closed curve above the
annulus gives a framed link that is joined to `k + 1` parallel copies by an isotopy of bands. -/
theorem bandIsotopic_stack_prod_parallelStrip {γ : ℝ → F} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hγp : Function.Periodic γ 1) (himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0)
    (hinj : ∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k) (hint : ∀ t, I.IsInteriorPoint (γ t))
    (k : ℕ) {K Lk L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hK : (K : Set (F × ℝ)) = range γ ×ˢ Icc (-1) 1)
    (hLk : (Lk : Set (F × ℝ)) = range γ ×ˢ parallelStrip k)
    (hL : (L : Set (F × ℝ)) = range γ ×ˢ parallelStrip (k + 1)) :
    (Lk.stack K).BandIsotopic L := by
  have hk1 : 0 < k + 1 := Nat.succ_pos k
  refine FramedLink.bandIsotopic_of_iUnion_prod_Icc (γ := fun _ : Fin (k + 1) => γ)
    (a := Fin.cases (down (-1)) fun j : Fin k =>
      up (-1 + 4 * ((j : ℕ) : ℝ) / (2 * (k : ℝ) - 1)))
    (b := Fin.cases (down 1) fun j : Fin k =>
      up (-1 + (4 * ((j : ℕ) : ℝ) + 2) / (2 * (k : ℝ) - 1)))
    (a' := fun j => -1 + 4 * ((j : ℕ) : ℝ) / (2 * ((k + 1 : ℕ) : ℝ) - 1))
    (b' := fun j => -1 + (4 * ((j : ℕ) : ℝ) + 2) / (2 * ((k + 1 : ℕ) : ℝ) - 1))
    ?_ (fun j => strip_lower_lt_upper hk1 j) (fun _ => hγ) (fun _ => hγp) (fun _ => himm)
    (fun _ => hinj) ?_ (fun _ => hint) ?_ ?_
  · intro i
    induction i using Fin.cases with
    | zero => exact strictMono_down (by norm_num)
    | succ j => exact strictMono_up (strip_lower_lt_upper (Nat.zero_lt_of_lt j.2) j)
  · have key : ∀ i j : Fin (k + 1), i < j →
        (Fin.cases (down 1) (fun j : Fin k =>
            up (-1 + (4 * ((j : ℕ) : ℝ) + 2) / (2 * (k : ℝ) - 1))) i : ℝ) <
          (Fin.cases (down (-1)) (fun j : Fin k =>
            up (-1 + 4 * ((j : ℕ) : ℝ) / (2 * (k : ℝ) - 1))) j : ℝ) ∧
        -1 + (4 * ((i : ℕ) : ℝ) + 2) / (2 * ((k + 1 : ℕ) : ℝ) - 1) <
          -1 + 4 * ((j : ℕ) : ℝ) / (2 * ((k + 1 : ℕ) : ℝ) - 1) := by
      intro i j hij
      refine ⟨?_, strip_upper_lt_lower hk1 hij⟩
      induction j using Fin.cases with
      | zero => exact absurd hij (Fin.not_lt_zero i)
      | succ j =>
        induction i using Fin.cases with
        | zero => exact (down_neg 1).trans (up_pos _)
        | succ i =>
          exact strictMono_up (strip_upper_lt_lower (Nat.zero_lt_of_lt j.2)
            (Fin.succ_lt_succ_iff.1 hij))
    intro i j hij _
    rcases lt_or_gt_of_ne hij with h | h
    · exact Or.inl (key i j h)
    · exact Or.inr (key j i h)
  · rw [FramedLink.coe_stack, hLk, hK, prodMap_image_prod, prodMap_image_prod, image_id,
      contDiff_down.continuous.image_Icc_of_strictMono strictMono_down]
    ext ⟨x, y⟩
    simp only [mem_union, mem_prod, mem_image, mem_iUnion]
    constructor
    · rintro (⟨hx, t, ht, rfl⟩ | ⟨hx, hy⟩)
      · obtain ⟨j, hj, ht'⟩ := mem_parallelStrip_iff_Icc.1 ht
        refine ⟨Fin.succ ⟨j, hj⟩, hx, ?_⟩
        have h := mem_image_of_mem up ht'
        rw [contDiff_up.continuous.image_Icc_of_strictMono strictMono_up] at h
        exact h
      · exact ⟨0, hx, hy⟩
    · rintro ⟨i, hx, hy⟩
      induction i using Fin.cases with
      | zero => exact Or.inr ⟨hx, hy⟩
      | succ j =>
        have h : y ∈ up '' Icc (-1 + 4 * ((j : ℕ) : ℝ) / (2 * (k : ℝ) - 1))
            (-1 + (4 * ((j : ℕ) : ℝ) + 2) / (2 * (k : ℝ) - 1)) := by
          rw [contDiff_up.continuous.image_Icc_of_strictMono strictMono_up]
          exact hy
        obtain ⟨t, ht, rfl⟩ := h
        exact Or.inl ⟨hx, t, mem_parallelStrip_iff_Icc.2 ⟨j, j.2, ht⟩, rfl⟩
  · rw [hL, prod_parallelStrip_eq_iUnion]

variable [FiniteDimensional ℝ E] [IsManifold I ∞ F]

/-- In the skein algebra of a surface, the class of `k` parallel copies of the vertical annulus
over a simple closed curve is the `k`-th power of the class of the annulus. -/
theorem mk_prod_parallelStrip_eq_pow [T2Space F] (o : Manifold.Orientation I F) (R : Type*)
    [CommRing R]
    (A : Rˣ) {γ : ℝ → F} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hγp : Function.Periodic γ 1)
    (himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0) (hinj : ∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k)
    (hint : ∀ t, I.IsInteriorPoint (γ t)) {K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hK : (K : Set (F × ℝ)) = range γ ×ˢ Icc (-1) 1) (k : ℕ)
    (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ))
    (hL : (L : Set (F × ℝ)) = range γ ×ˢ parallelStrip k) :
    SkeinModule.mk (thickenedOrientation o) R A L =
      SkeinModule.mk (thickenedOrientation o) R A K ^ k := by
  induction k generalizing L with
  | zero =>
    have h : L = ∅ := FramedLink.ext (by rw [hL, parallelStrip_zero, prod_empty]; rfl)
    rw [h, pow_zero, SkeinAlgebra.one_def]
  | succ k ih =>
    obtain ⟨Lk, hLk⟩ := exists_framedLink_prod_parallelStrip hγ hγp himm hinj hint k
    rw [pow_succ, ← ih Lk hLk, SkeinAlgebra.mk_mul_mk]
    exact (SkeinModule.mk_eq_of_isotopic (thickenedOrientation o) R A
      (bandIsotopic_stack_prod_parallelStrip hγ hγp himm hinj hint k hK hLk hL).isotopic).symm

end Skein
