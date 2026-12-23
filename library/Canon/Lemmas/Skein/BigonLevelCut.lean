/-
Cutting classes of parallel arcs of the bigon that are indexed by a finite set.
-/
import Canon.Lemmas.Skein.BigonLevelClass
import Canon.Lemmas.Skein.BigonTwist

/-!
# Cutting classes of parallel arcs

The class `Skein.Bigon.levelClass R r s y hl hr η μ` of the parallel arcs of the bigon indexed by
a finite set `s` depends only on the order of the levels `y`, of the left heights `hl` and of the
right heights `hr` on `s`, and on the states `η`, `μ`.  This file cuts such classes along the
middle line of the bigon, where the heights are the means of the left and of the right heights.

## Main results

* `Skein.Bigon.counit_levelClass_flat`: the counit of flat parallel arcs is `1` if every arc has
  the same state at its two ends, and `0` otherwise.
* `Skein.Bigon.levelClass_eq_smul_of_counit`: if the counits of the left halves of parallel arcs
  vanish unless the states on the middle line are the states on the left edge, the class of the
  arcs is a multiple of the class of their right half.
* `Skein.Bigon.levelClass_pair_twist`: two parallel arcs whose heights are exchanged on the left
  edge are the two flat arcs up to a power of `q`.
-/

open scoped Manifold TensorProduct
open Set QuantumGroup

noncomputable section

namespace Skein

namespace Bigon

variable {ι : Type*}

/-- Finitely many different real numbers differ by at least `1` after multiplication by any
large enough factor. -/
theorem exists_forall_one_le_mul_abs_sub {s : Finset ι} {h : ι → ℝ} (hh : Set.InjOn h s) :
    ∃ N₀ : ℝ, 0 < N₀ ∧ ∀ N, N₀ ≤ N → ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ N * |h i - h j| := by
  have hnn : ∀ i j, 0 ≤ |h i - h j|⁻¹ := fun i j => inv_nonneg.2 (abs_nonneg _)
  refine ⟨1 + ∑ i ∈ s, ∑ j ∈ s, |h i - h j|⁻¹, ?_, ?_⟩
  · have : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, |h i - h j|⁻¹ :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hnn i j
    linarith
  · intro N hN i hi j hj hij
    have hpos : 0 < |h i - h j| := abs_pos.2 (sub_ne_zero.2 fun e => hij (hh hi hj e))
    have h1 : |h i - h j|⁻¹ ≤ ∑ j ∈ s, |h i - h j|⁻¹ :=
      Finset.single_le_sum (f := fun j => |h i - h j|⁻¹) (fun j _ => hnn i j) hj
    have h2 : ∑ j ∈ s, |h i - h j|⁻¹ ≤ ∑ i ∈ s, ∑ j ∈ s, |h i - h j|⁻¹ :=
      Finset.single_le_sum (f := fun i => ∑ j ∈ s, |h i - h j|⁻¹)
        (fun i _ => Finset.sum_nonneg fun j _ => hnn i j) hi
    calc (1 : ℝ) = |h i - h j|⁻¹ * |h i - h j| := (inv_mul_cancel₀ hpos.ne').symm
      _ ≤ N * |h i - h j| := mul_le_mul_of_nonneg_right (by linarith) hpos.le

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- The class of parallel arcs for equal levels, heights and states. -/
theorem mk_levelTangle_congr {n : ℕ} {y hl hr y' hl' hr' : Fin n → ℝ}
    {σ σ' : Fin n → Bool → ℤˣ} (hy : Function.Injective y)
    (hL : ∀ i j, i ≠ j → 1 ≤ |hl i - hl j|) (hR : ∀ i j, i ≠ j → 1 ≤ |hr i - hr j|)
    (hy' : Function.Injective y') (hL' : ∀ i j, i ≠ j → 1 ≤ |hl' i - hl' j|)
    (hR' : ∀ i j, i ≠ j → 1 ≤ |hr' i - hr' j|) (ey : y = y') (el : hl = hl') (er : hr = hr')
    (eσ : σ = σ') :
    StatedSkein.mk orientation R r (levelTangle y hl hr hy hL hR σ) =
      StatedSkein.mk orientation R r (levelTangle y' hl' hr' hy' hL' hR' σ') := by
  subst ey el er eσ
  rfl

variable (φ : StatedSkein orientation R r ≃ₐ[R] OqSL2 R (r ^ 4))
  (hφ : φ (StatedSkein.mk orientation R r (arcs.tangle 1 ![1] ![1])) = OqSL2.a ∧
    φ (StatedSkein.mk orientation R r (arcs.tangle 1 ![1] ![-1])) = OqSL2.b ∧
    φ (StatedSkein.mk orientation R r (arcs.tangle 1 ![-1] ![1])) = OqSL2.c ∧
    φ (StatedSkein.mk orientation R r (arcs.tangle 1 ![-1] ![-1])) = OqSL2.d)

include hφ in
/-- The counit of flat parallel arcs, whose heights on both edges are in the order of the
levels: `1` if every arc has the same state at its two ends, `0` otherwise. -/
theorem counit_levelClass_flat [DecidableEq ι] {s : Finset ι} {y : ι → ℝ} (hy : Set.InjOn y s)
    (η ν : ι → ℤˣ) :
    OqSL2.counit (φ (levelClass R r s y y y η ν)) = if ∀ i ∈ s, ν i = η i then 1 else 0 := by
  induction s using Finset.induction_on_max_value y with
  | empty => simp [levelClass_empty]
  | insert a s ha hmax ih =>
    have hys : Set.InjOn y s := hy.mono (by simp)
    have hlt : ∀ i ∈ ({a} : Finset ι), ∀ j ∈ s, y j < y i := by
      intro i hi j hj
      rw [Finset.mem_singleton] at hi
      subst hi
      refine lt_of_le_of_ne (hmax j hj) fun e => ha ?_
      have := hy (by simp [hj]) (by simp) e
      exact this ▸ hj
    have hy' : Set.InjOn y ↑(({a} : Finset ι) ∪ s) := by
      rwa [← Finset.insert_eq]
    rw [Finset.insert_eq, levelClass_union R r η ν hy' hlt hlt, map_mul, map_mul, ih hys,
      levelClass_singleton, counit_mk_arcs_single R r φ hφ, ← Finset.insert_eq]
    simp only [Finset.forall_mem_insert]
    by_cases h1 : η a = ν a
    · simp [h1]
    · have h1' : ¬ν a = η a := fun e => h1 e.symm
      simp [h1, h1']

variable (Δ : StatedSkein orientation R r →ₐ[R] ⨂[R] _ : Fin 2, StatedSkein orientation R r)
  (hΔ : IsCoproduct R r Δ)

include hφ hΔ in
/-- **Cutting off a left half with diagonal counit.**  Let the heights of parallel arcs be
`b + w` on the left edge and `b - w` on the right edge, so that they are `b` over the middle
line.  If the counit of the left half with the states `η`, `ν` is `c` when `ν = η` on `s` and
`0` otherwise, the class of the arcs is `c` times the class of the right half with the states
`η`, `μ`. -/
theorem levelClass_eq_smul_of_counit {s : Finset ι} {y b w : ι → ℝ} {η : ι → ℤˣ} (μ : ι → ℤˣ)
    (c : R) (hy : Set.InjOn y s) (hb : Set.InjOn b s) (ha : Set.InjOn (fun i => b i + w i) s)
    (hc : Set.InjOn (fun i => b i - w i) s)
    (h : ∀ ν : ι → ℤˣ, OqSL2.counit (φ (levelClass R r s y (fun i => b i + w i) b η ν)) =
      if ∀ i ∈ s, ν i = η i then c else 0) :
    levelClass R r s y (fun i => b i + w i) (fun i => b i - w i) η μ =
      c • levelClass R r s y b (fun i => b i - w i) η μ := by
  classical
  -- a factor that separates the three families of heights
  obtain ⟨Na, hNa, hNa'⟩ := exists_forall_one_le_mul_abs_sub ha
  obtain ⟨Nb, hNb, hNb'⟩ := exists_forall_one_le_mul_abs_sub hb
  obtain ⟨Nc, hNc, hNc'⟩ := exists_forall_one_le_mul_abs_sub hc
  obtain ⟨N, hN, hNa'', hNb'', hNc''⟩ : ∃ N : ℝ, 0 < N ∧ Na ≤ N ∧ Nb ≤ N ∧ Nc ≤ N :=
    ⟨Na + Nb + Nc, by positivity, by linarith, by linarith, by linarith⟩
  -- the enumeration of `s`
  let e : Fin s.card → ι := fun k => (s.equivFin.symm k : ι)
  have he : ∀ k, e k ∈ s := fun k => (s.equivFin.symm k).2
  have hinj : Function.Injective e := fun k l hkl =>
    s.equivFin.symm.injective (Subtype.ext hkl)
  have hs : ∀ i, i ∈ s ↔ ∃ k, e k = i := fun i =>
    ⟨fun hi => ⟨s.equivFin ⟨i, hi⟩, by simp [e]⟩, fun ⟨k, hk⟩ => hk ▸ he k⟩
  -- the heights multiplied by `N`
  let A : ι → ℝ := fun i => N * (b i + w i)
  let B : ι → ℝ := fun i => N * b i
  let C : ι → ℝ := fun i => N * (b i - w i)
  have hyI : Function.Injective fun k => y (e k) := fun k l hkl => hinj (hy (he k) (he l) hkl)
  have hA : ∀ k l, k ≠ l → 1 ≤ |A (e k) - A (e l)| := fun k l hkl => by
    have := hNa' N hNa'' (e k) (he k) (e l) (he l) fun h => hkl (hinj h)
    simpa only [A, ← mul_sub, abs_mul, abs_of_pos hN] using this
  have hB : ∀ k l, k ≠ l → 1 ≤ |B (e k) - B (e l)| := fun k l hkl => by
    have := hNb' N hNb'' (e k) (he k) (e l) (he l) fun h => hkl (hinj h)
    simpa only [B, ← mul_sub, abs_mul, abs_of_pos hN] using this
  have hC : ∀ k l, k ≠ l → 1 ≤ |C (e k) - C (e l)| := fun k l hkl => by
    have := hNc' N hNc'' (e k) (he k) (e l) (he l) fun h => hkl (hinj h)
    simpa only [C, ← mul_sub, abs_mul, abs_of_pos hN] using this
  have hmid : midHeights (fun k => A (e k)) (fun k => C (e k)) = fun k => B (e k) := by
    funext k
    simp only [midHeights, A, B, C]
    ring
  have hM : ∀ k l, k ≠ l → 1 ≤ |midHeights (fun k => A (e k)) (fun k => C (e k)) k -
      midHeights (fun k => A (e k)) (fun k => C (e k)) l| := by
    rw [hmid]
    exact hB
  -- multiplication by `N` keeps the order
  have oA : ∀ i ∈ s, ∀ j ∈ s, (b i + w i < b j + w j ↔ A i < A j) := fun i _ j _ =>
    (mul_lt_mul_iff_right₀ hN).symm
  have oB : ∀ i ∈ s, ∀ j ∈ s, (b i < b j ↔ B i < B j) := fun i _ j _ =>
    (mul_lt_mul_iff_right₀ hN).symm
  have oC : ∀ i ∈ s, ∀ j ∈ s, (b i - w i < b j - w j ↔ C i < C j) := fun i _ j _ =>
    (mul_lt_mul_iff_right₀ hN).symm
  have oy : ∀ i ∈ s, ∀ j ∈ s, (y i < y j ↔ y i < y j) := fun _ _ _ _ => Iff.rfl
  -- the states on the middle line, extended to all indices
  let ext : (Fin s.card → ℤˣ) → ι → ℤˣ := fun ν' i =>
    if hi : i ∈ s then ν' (s.equivFin ⟨i, hi⟩) else 1
  have hext : ∀ ν' k, ext ν' (e k) = ν' k := fun ν' k => by
    simp [ext, e]
  have hext' : ∀ ν', (∀ i ∈ s, ext ν' i = η i) ↔ ν' = fun k => η (e k) := fun ν' => by
    constructor
    · intro hν
      funext k
      rw [← hext ν' k, hν _ (he k)]
    · rintro rfl i hi
      obtain ⟨k, rfl⟩ := (hs i).1 hi
      exact hext (fun k => η (e k)) k
  calc levelClass R r s y (fun i => b i + w i) (fun i => b i - w i) η μ
      = levelClass R r s y A C η μ :=
        levelClass_congr R r oy oA oC (fun _ _ => rfl) fun _ _ => rfl
    _ = StatedSkein.mk orientation R r (levelTangle (fun k => y (e k)) (fun k => A (e k))
          (fun k => C (e k)) hyI hA hC (endLabels (fun k => η (e k)) fun k => μ (e k))) :=
        (mk_levelTangle_eq_levelClass R r e s hs y A C η μ hyI hA hC).symm
    _ = ∑ ν' : Fin s.card → ℤˣ,
          OqSL2.counit (φ (StatedSkein.mk orientation R r
            (levelTangle (fun k => y (e k)) (fun k => A (e k))
              (midHeights (fun k => A (e k)) fun k => C (e k)) hyI hA hM
              (endLabels (fun k => η (e k)) ν')))) •
          StatedSkein.mk orientation R r
            (levelTangle (fun k => y (e k)) (midHeights (fun k => A (e k)) fun k => C (e k))
              (fun k => C (e k)) hyI hM hC (endLabels ν' fun k => μ (e k))) :=
        mk_levelTangle_eq_sum_counit R r φ hφ Δ hΔ hyI hA hC hM _ _
    _ = ∑ ν' : Fin s.card → ℤˣ, (if ν' = fun k => η (e k) then c else 0) •
          levelClass R r s y b (fun i => b i - w i) η μ := by
        refine Finset.sum_congr rfl fun ν' _ => ?_
        have e1 : StatedSkein.mk orientation R r
            (levelTangle (fun k => y (e k)) (fun k => A (e k))
              (midHeights (fun k => A (e k)) fun k => C (e k)) hyI hA hM
              (endLabels (fun k => η (e k)) ν')) =
            levelClass R r s y (fun i => b i + w i) b η (ext ν') := by
          rw [mk_levelTangle_congr R r hyI hA hM hyI hA hB rfl rfl hmid
            (show endLabels (fun k => η (e k)) ν' =
              endLabels (fun k => η (e k)) fun k => ext ν' (e k) by
                rw [funext (hext ν')]),
            mk_levelTangle_eq_levelClass R r e s hs y A B η (ext ν') hyI hA hB]
          exact (levelClass_congr R r oy oA oB (fun _ _ => rfl) fun _ _ => rfl).symm
        have e2 : StatedSkein.mk orientation R r
            (levelTangle (fun k => y (e k)) (midHeights (fun k => A (e k)) fun k => C (e k))
              (fun k => C (e k)) hyI hM hC (endLabels ν' fun k => μ (e k))) =
            levelClass R r s y b (fun i => b i - w i) (ext ν') μ := by
          rw [mk_levelTangle_congr R r hyI hM hC hyI hB hC rfl hmid rfl
            (show endLabels ν' (fun k => μ (e k)) =
              endLabels (fun k => ext ν' (e k)) fun k => μ (e k) by
                rw [funext (hext ν')]),
            mk_levelTangle_eq_levelClass R r e s hs y B C (ext ν') μ hyI hB hC]
          exact (levelClass_congr R r oy oB oC (fun _ _ => rfl) fun _ _ => rfl).symm
        rw [e1, e2, h (ext ν')]
        by_cases hν : ν' = fun k => η (e k)
        · rw [if_pos hν, if_pos ((hext' ν').2 hν)]
          congr 1
          exact levelClass_congr R r oy (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
            ((hext' ν').2 hν) fun _ _ => rfl
        · rw [if_neg hν, if_neg fun h' => hν ((hext' ν').1 h'), zero_smul, zero_smul]
    _ = c • levelClass R r s y b (fun i => b i - w i) η μ := by
        rw [Finset.sum_eq_single (fun k => η (e k)) (fun ν' _ hν => by rw [if_neg hν, zero_smul])
          (fun hne => absurd (Finset.mem_univ _) hne), if_pos rfl]

include hφ hΔ in
/-- **The twist of two arcs.**  Two parallel arcs `i` below `j` whose heights are exchanged on
the left edge, with `η j ≤ η i`, are the two flat arcs up to the scalar `q` (equal left states)
or `q⁻¹` (different left states). -/
theorem levelClass_pair_twist [DecidableEq ι] {i j : ι} {y hl hr : ι → ℝ} (hy : y i < y j)
    (hl' : hl j < hl i) (hr' : hr i < hr j) {η : ι → ℤˣ} (μ : ι → ℤˣ) (hη : η j ≤ η i) :
    levelClass R r {i, j} y hl hr η μ =
      (if η i = η j then ((r ^ 2 : Rˣ) : R) else (((r ^ 2)⁻¹ : Rˣ) : R)) •
        levelClass R r {i, j} y y y η μ := by
  have hij : i ≠ j := fun e => by
    rw [e] at hy
    exact lt_irrefl _ hy
  -- the enumeration of the two arcs, and the heights `0, 1` and `1, 0` on them
  let g : Fin 2 → ι := ![i, j]
  have hs : ∀ x, x ∈ ({i, j} : Finset ι) ↔ ∃ k, g k = x := fun x => by
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.exists_fin_two, g,
      Matrix.cons_val_zero, Matrix.cons_val_one, eq_comm]
  let Y : ι → ℝ := fun x => if x = i then 0 else 1
  let Z : ι → ℝ := fun x => if x = i then 1 else 0
  have hYg : (fun k => Y (g k)) = ![0, 1] := by
    funext k
    fin_cases k <;> simp [Y, g, hij.symm]
  have hZg : (fun k => Z (g k)) = ![1, 0] := by
    funext k
    fin_cases k <;> simp [Z, g, hij.symm]
  have hη' : (fun k => η (g k)) = ![η i, η j] := by
    funext k
    fin_cases k <;> simp [g]
  have hμ' : (fun k => μ (g k)) = ![μ i, μ j] := by
    funext k
    fin_cases k <;> simp [g]
  have hYI : Function.Injective fun k => Y (g k) := hYg ▸ injective_levels₂
  have hYs : ∀ k l, k ≠ l → 1 ≤ |Y (g k) - Y (g l)| := by
    have := separated_flat₂
    rw [← hYg] at this
    exact this
  have hZs : ∀ k l, k ≠ l → 1 ≤ |Z (g k) - Z (g l)| := by
    have := separated_twist₂
    rw [← hZg] at this
    exact this
  have hlab : endLabels (fun k => η (g k)) (fun k => μ (g k)) =
      endLabels ![η i, η j] ![μ i, μ j] := by
    rw [hη', hμ']
  -- the orders of the levels and heights on the two arcs
  have oy : ∀ a ∈ ({i, j} : Finset ι), ∀ b ∈ ({i, j} : Finset ι), (y a < y b ↔ Y a < Y b) := by
    intro a ha b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp [Y, hij.symm, hy, not_lt.2 hy.le]
  have ol : ∀ a ∈ ({i, j} : Finset ι), ∀ b ∈ ({i, j} : Finset ι), (hl a < hl b ↔ Z a < Z b) := by
    intro a ha b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp [Z, hij.symm, hl', not_lt.2 hl'.le]
  have or' : ∀ a ∈ ({i, j} : Finset ι), ∀ b ∈ ({i, j} : Finset ι), (hr a < hr b ↔ Y a < Y b) := by
    intro a ha b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp [Y, hij.symm, hr', not_lt.2 hr'.le]
  have e1 : levelClass R r {i, j} y hl hr η μ =
      StatedSkein.mk orientation R r
        (levelTangle ![0, 1] ![1, 0] ![0, 1] injective_levels₂ separated_twist₂ separated_flat₂
          (endLabels ![η i, η j] ![μ i, μ j])) := by
    rw [levelClass_congr R r oy ol or' (fun _ _ => rfl) fun _ _ => rfl,
      ← mk_levelTangle_eq_levelClass R r g {i, j} hs Y Z Y η μ hYI hZs hYs]
    exact mk_levelTangle_congr R r _ _ _ _ _ _ hYg hZg hYg hlab
  have e2 : levelClass R r {i, j} y y y η μ =
      StatedSkein.mk orientation R r
        (levelTangle ![0, 1] ![0, 1] ![0, 1] injective_levels₂ separated_flat₂ separated_flat₂
          (endLabels ![η i, η j] ![μ i, μ j])) := by
    rw [levelClass_congr R r oy oy oy (fun _ _ => rfl) fun _ _ => rfl,
      ← mk_levelTangle_eq_levelClass R r g {i, j} hs Y Y Y η μ hYI hYs hYs]
    exact mk_levelTangle_congr R r _ _ _ _ _ _ hYg hYg hYg hlab
  rw [e1, e2]
  exact mk_levelTangle_twist R r φ hφ Δ hΔ (η i) (η j) (μ i) (μ j) hη

end Bigon

end Skein
