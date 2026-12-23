import Canon.Lemmas.Skein.BigonHeightExchange
import Canon.Lemmas.Skein.BigonCounit
import Canon.Lemmas.Skein.BigonLevels
import Canon.Lemmas.QuantumGroup.OqSL2.Twist

/-!
# The twist of two parallel arcs in the bigon

Two parallel arcs across the bigon whose heights are exchanged on the left edge are, in the
stated skein algebra, the two flat arcs with the same states up to the scalar `q` or `q⁻¹`,
provided the lower arc has the larger or the same state on the left edge
(`Skein.Bigon.mk_levelTangle_twist`).

The height exchange relation resolves the product of two arcs into the twisted arcs and a
remainder; the coproduct cuts the twisted arcs along the middle line into twisted arcs and flat
arcs; and an isomorphism with `O_{q²}(SL(2))` that sends the four single arcs to the four
generators turns these two facts into the hypotheses of
`QuantumGroup.OqSL2.twist_of_skein`.
-/

open scoped Manifold TensorProduct
open Set QuantumGroup

noncomputable section

namespace Skein

namespace Bigon

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- The heights `0, 3` are separated by `1`. -/
private theorem separated_wide₂ :
    ∀ i j : Fin 2, i ≠ j → 1 ≤ |(![0, 3] : Fin 2 → ℝ) i - ![0, 3] j| := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp at h ⊢

/-- The heights over the middle line of two arcs that go from the heights `1, 0` to the heights
`0, 3` are separated by `1`. -/
private theorem separated_mid₂ : ∀ i j : Fin 2, i ≠ j →
    1 ≤ |midHeights (![1, 0] : Fin 2 → ℝ) ![0, 3] i - midHeights ![1, 0] ![0, 3] j| := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [midHeights] at h ⊢ <;> norm_num

/-- The class of two flat parallel arcs is the product of the classes of the upper and of the
lower arc. -/
private theorem mk_levelTangle_flat₂ (η₀ η₁ μ₀ μ₁ : ℤˣ) :
    StatedSkein.mk orientation R r
        (levelTangle ![0, 1] ![0, 1] ![0, 1] injective_levels₂ separated_flat₂ separated_flat₂
          (endLabels ![η₀, η₁] ![μ₀, μ₁])) =
      StatedSkein.mk orientation R r (arcs.tangle 1 ![η₁] ![μ₁]) *
        StatedSkein.mk orientation R r (arcs.tangle 1 ![η₀] ![μ₀]) := by
  have key : ∀ (y : Fin 2 → ℝ) (hy : Function.Injective y)
      (hL : ∀ i j, i ≠ j → 1 ≤ |y i - y j|), y = ![0, 1] →
      levelTangle y y y hy hL hL (endLabels ![η₀, η₁] ![μ₀, μ₁]) =
        levelTangle ![0, 1] ![0, 1] ![0, 1] injective_levels₂ separated_flat₂ separated_flat₂
          (endLabels ![η₀, η₁] ![μ₀, μ₁]) := by
    rintro y hy hL rfl
    rfl
  have hflat : flat 2 = ![0, 1] := by
    funext j
    fin_cases j <;> simp [flat]
  have e : arcs.tangle 1 ![η₀, η₁] ![μ₀, μ₁] =
      levelTangle ![0, 1] ![0, 1] ![0, 1] injective_levels₂ separated_flat₂ separated_flat₂
        (endLabels ![η₀, η₁] ![μ₀, μ₁]) :=
    (arcs_one_eq_levelTangle _ _).trans (key (flat 2) _ _ hflat)
  refine (congrArg (StatedSkein.mk orientation R r) e).symm.trans
    ((mk_arcs_one_succ (n := 1) R r ![η₀, η₁] ![μ₀, μ₁]).trans ?_)
  congr 3 <;> funext j <;> fin_cases j <;> rfl

variable (φ : StatedSkein orientation R r ≃ₐ[R] OqSL2 R (r ^ 4))
  (hφ : φ (StatedSkein.mk orientation R r (arcs.tangle 1 ![1] ![1])) = OqSL2.a ∧
    φ (StatedSkein.mk orientation R r (arcs.tangle 1 ![1] ![-1])) = OqSL2.b ∧
    φ (StatedSkein.mk orientation R r (arcs.tangle 1 ![-1] ![1])) = OqSL2.c ∧
    φ (StatedSkein.mk orientation R r (arcs.tangle 1 ![-1] ![-1])) = OqSL2.d)

include hφ in
/-- The image of two flat parallel arcs is the product of the generators of the upper and of
the lower arc. -/
private theorem algEquiv_mk_levelTangle_flat₂ (η₀ η₁ μ₀ μ₁ : ℤˣ) :
    φ (StatedSkein.mk orientation R r
        (levelTangle ![0, 1] ![0, 1] ![0, 1] injective_levels₂ separated_flat₂ separated_flat₂
          (endLabels ![η₀, η₁] ![μ₀, μ₁]))) =
      OqSL2.signGen η₁ μ₁ * OqSL2.signGen η₀ μ₀ := by
  rw [mk_levelTangle_flat₂, map_mul, algEquiv_mk_arcs_single R r φ hφ,
    algEquiv_mk_arcs_single R r φ hφ]

variable (Δ : StatedSkein orientation R r →ₐ[R] ⨂[R] _ : Fin 2, StatedSkein orientation R r)
  (hΔ : IsCoproduct R r Δ)

include hφ hΔ in
/-- Two parallel arcs whose heights are exchanged on the left edge are cut along the middle
line into two such arcs and two flat arcs: their class is the sum, over the states `ν₀`, `ν₁`
on the middle line, of the classes of the flat arcs with the states `ν`, `μ`, with the counits
of the twisted arcs with the states `ζ`, `ν` as coefficients. -/
private theorem mk_levelTangle_twist₂_eq_sum (ζ₀ ζ₁ μ₀ μ₁ : ℤˣ) :
    StatedSkein.mk orientation R r
        (levelTangle ![0, 1] ![1, 0] ![0, 1] injective_levels₂ separated_twist₂ separated_flat₂
          (endLabels ![ζ₀, ζ₁] ![μ₀, μ₁])) =
      ∑ ν₀ : ℤˣ, ∑ ν₁ : ℤˣ,
        OqSL2.counit (φ (StatedSkein.mk orientation R r
          (levelTangle ![0, 1] ![1, 0] ![0, 1] injective_levels₂ separated_twist₂ separated_flat₂
            (endLabels ![ζ₀, ζ₁] ![ν₀, ν₁])))) •
        StatedSkein.mk orientation R r
          (levelTangle ![0, 1] ![0, 1] ![0, 1] injective_levels₂ separated_flat₂ separated_flat₂
            (endLabels ![ν₀, ν₁] ![μ₀, μ₁])) := by
  have e03 : ∀ i j : Fin 2, (![0, 1] : Fin 2 → ℝ) i < ![0, 1] j ↔
      (![0, 3] : Fin 2 → ℝ) i < ![0, 3] j := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num
  have emid : ∀ i j : Fin 2, midHeights (![1, 0] : Fin 2 → ℝ) ![0, 3] i <
      midHeights ![1, 0] ![0, 3] j ↔ (![0, 1] : Fin 2 → ℝ) i < ![0, 1] j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [midHeights] <;> norm_num
  have e1 := StatedSkein.mk_eq_of_isotopic (o := orientation) (R := R) (r := r)
    (isotopic_levelTangle injective_levels₂ separated_twist₂ separated_flat₂ injective_levels₂
      separated_twist₂ separated_wide₂ (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) e03
      (endLabels ![ζ₀, ζ₁] ![μ₀, μ₁]))
  have eL : ∀ ν : Fin 2 → ℤˣ, StatedSkein.mk orientation R r
      (levelTangle ![0, 1] ![1, 0] (midHeights ![1, 0] ![0, 3]) injective_levels₂
        separated_twist₂ separated_mid₂ (endLabels ![ζ₀, ζ₁] ν)) =
      StatedSkein.mk orientation R r
        (levelTangle ![0, 1] ![1, 0] ![0, 1] injective_levels₂ separated_twist₂ separated_flat₂
          (endLabels ![ζ₀, ζ₁] ν)) := fun ν =>
    StatedSkein.mk_eq_of_isotopic (isotopic_levelTangle injective_levels₂ separated_twist₂
      separated_mid₂ injective_levels₂ separated_twist₂ separated_flat₂ (fun _ _ => Iff.rfl)
      (fun _ _ => Iff.rfl) emid _)
  have eR : ∀ ν : Fin 2 → ℤˣ, StatedSkein.mk orientation R r
      (levelTangle ![0, 1] (midHeights ![1, 0] ![0, 3]) ![0, 3] injective_levels₂
        separated_mid₂ separated_wide₂ (endLabels ν ![μ₀, μ₁])) =
      StatedSkein.mk orientation R r
        (levelTangle ![0, 1] ![0, 1] ![0, 1] injective_levels₂ separated_flat₂ separated_flat₂
          (endLabels ν ![μ₀, μ₁])) := fun ν =>
    StatedSkein.mk_eq_of_isotopic (isotopic_levelTangle injective_levels₂ separated_mid₂
      separated_wide₂ injective_levels₂ separated_flat₂ separated_flat₂ (fun _ _ => Iff.rfl)
      emid (fun i j => (e03 i j).symm) _)
  rw [e1, mk_levelTangle_eq_sum_counit R r φ hφ Δ hΔ injective_levels₂ separated_twist₂
    separated_wide₂ separated_mid₂]
  simp only [eL, eR]
  rw [← (piFinTwoEquiv fun _ => ℤˣ).symm.sum_comp, Fintype.sum_prod_type]
  rfl

include hφ hΔ in
/-- **The twist of two parallel arcs.**  Two parallel arcs whose heights are exchanged on the
left edge, the lower arc having there the larger or the same state, are the two flat arcs
with the same states, up to the scalar `q` (equal states) or `q⁻¹` (different states). -/
theorem mk_levelTangle_twist (ζ₀ ζ₁ μ₀ μ₁ : ℤˣ) (h : ζ₁ ≤ ζ₀) :
    StatedSkein.mk orientation R r
        (levelTangle ![0, 1] ![1, 0] ![0, 1] injective_levels₂ separated_twist₂ separated_flat₂
          (endLabels ![ζ₀, ζ₁] ![μ₀, μ₁])) =
      (if ζ₀ = ζ₁ then ((r ^ 2 : Rˣ) : R) else (((r ^ 2)⁻¹ : Rˣ) : R)) •
        StatedSkein.mk orientation R r
          (levelTangle ![0, 1] ![0, 1] ![0, 1] injective_levels₂ separated_flat₂ separated_flat₂
            (endLabels ![ζ₀, ζ₁] ![μ₀, μ₁])) := by
  obtain ⟨Y, hY1, hY2, hY3, hY4⟩ := exists_heightExchange R r
  have key := OqSL2.twist_of_skein r
    (fun ζ₀ ζ₁ μ₀ μ₁ => φ (StatedSkein.mk orientation R r
      (levelTangle ![0, 1] ![1, 0] ![0, 1] injective_levels₂ separated_twist₂ separated_flat₂
        (endLabels ![ζ₀, ζ₁] ![μ₀, μ₁]))))
    (fun η₀ η₁ μ₀ μ₁ => φ (Y η₀ η₁ μ₀ μ₁))
    (fun η₀ η₁ μ₀ μ₁ => by
      rw [← algEquiv_mk_levelTangle_flat₂ R r φ hφ, hY1, map_add, map_smul, map_smul])
    (fun ζ₀ ζ₁ μ₀ μ₁ => by
      beta_reduce
      conv_lhs => rw [mk_levelTangle_twist₂_eq_sum R r φ hφ Δ hΔ]
      simp only [map_sum, map_smul, algEquiv_mk_levelTangle_flat₂ R r φ hφ])
    (fun s μ₀ μ₁ => by simp only [hY2, map_zero])
    (fun s => by simp only [hY3, map_zero])
    (by simp only [hY4, map_smul, map_one])
  apply φ.injective
  rw [map_smul, algEquiv_mk_levelTangle_flat₂ R r φ hφ]
  rcases Int.units_eq_one_or ζ₀ with rfl | rfl <;> rcases Int.units_eq_one_or ζ₁ with rfl | rfl
  · rw [if_pos rfl]
    exact key.1 1 μ₀ μ₁
  · rw [if_neg (by decide)]
    exact key.2 μ₀ μ₁
  · exact absurd h (by decide)
  · rw [if_pos rfl]
    exact key.1 (-1) μ₀ μ₁

end Bigon

end Skein
