/-
Lifts of piecewise affine maps of tori.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.PiecesOn
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusChart.Periods
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Data.Sign.Defs

/-!
# Lifts of maps of tori with boundedly many pieces

Let two tori have flat coordinates with boundedly many affine pieces.  A map between them with
boundedly many pieces lifts to the plane.  On each pair of cells of the pieces the lift moves no
further than the square of periods, so its size on the square is bounded, and so is the number of
its pieces there: it is the section of the second chart moved by boundedly many lattice points.

## Main definitions and results

* `LowDimensionalTopology.Tower.IsTorusChart`: flat coordinates with pieces, and a section.
* `LowDimensionalTopology.Tower.IsTorusChart.abs_sub_le`: the size of a lift.
* `LowDimensionalTopology.Tower.IsTorusChart.exists_periodMap`: the linear map of the periods.
* `LowDimensionalTopology.Tower.IsTorusChart.hasPiecesOn_lift`: the pieces of a bounded lift.
* `LowDimensionalTopology.Tower.IsTorusChart.periods_eq_of_homotopy`: periods under homotopy.
-/

open Set Complex

noncomputable section

namespace LowDimensionalTopology.Tower

/-- Flat coordinates of a torus with `N` pieces on the square, and a section with `N` pieces. -/
structure IsTorusChart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (N : ℕ) (T : Set E)
    (c : ℂ → E) (d : E → ℂ) : Prop where
  continuous : Continuous c
  range_eq : range c = T
  eq_iff : ∀ z w, c z = c w ↔ ∃ a b : ℤ, z - w = a + b * I
  piecesMap : HasPiecesOn N c (Icc 0 1 ×ℂ Icc 0 1)
  piecesSection : HasPiecesOn N d T
  section_spec : ∀ x ∈ T, c (d x) = x ∧ d x ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- A continuous map with pieces on a convex set is affine on convex cells numbered by signs. -/
theorem exists_cells [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] {K : ℕ} {f : V → W}
    {X : Set V} (h : HasPiecesOn K f X) (hX : Convex ℝ X) (hf : ContinuousOn f X) :
    ∃ C : (Fin (Module.finrank ℝ W * K ^ 2) → SignType) → Set V,
      (∀ σ, Convex ℝ (C σ) ∧ C σ ⊆ X ∧ ∃ A : V →ᵃ[ℝ] W, EqOn f A (C σ)) ∧
      ∀ x ∈ X, ∃ σ, x ∈ C σ := by
  obtain ⟨ψ, hψ⟩ := h.exists_functions
  let C : (Fin (Module.finrank ℝ W * K ^ 2) → SignType) → Set V :=
    fun σ => X ∩ ⋂ q, ψ q ⁻¹' {r | SignType.sign r = σ q}
  have hconv : ∀ s, Convex ℝ {r : ℝ | SignType.sign r = s} := fun s => by
    rcases s with _ | _ | _
    · simp only [SignType.zero_eq_zero, sign_eq_zero_iff, ofPred_eq_eq_singleton]
      exact convex_singleton 0
    · simp only [SignType.neg_eq_neg_one, sign_eq_neg_one_iff]
      exact convex_Iio 0
    · simp only [SignType.pos_eq_one, sign_eq_one_iff]
      exact convex_Ioi 0
  have hC : ∀ σ, Convex ℝ (C σ) := fun σ =>
    hX.inter (convex_iInter fun q => (hconv (σ q)).affine_preimage (ψ q))
  refine ⟨C, fun σ => ⟨hC σ, inter_subset_left, ?_⟩,
    fun x hx => ⟨fun q => SignType.sign (ψ q x), hx, mem_iInter.2 fun q => rfl⟩⟩
  rcases (C σ).eq_empty_or_nonempty with h0 | h0
  · exact ⟨AffineMap.const ℝ V 0, by simp [h0]⟩
  refine hψ _ inter_subset_left h0 (hC σ).isPreconnected (hf.mono inter_subset_left) fun q => ?_
  have hs : ∀ x ∈ C σ, SignType.sign (ψ q x) = σ q := fun x hx => mem_iInter.1 hx.2 q
  cases hσ : σ q
  · exact .inr (.inr fun x hx => sign_eq_zero_iff.1 ((hs x hx).trans hσ))
  · exact .inr (.inl fun x hx => sign_eq_neg_one_iff.1 ((hs x hx).trans hσ))
  · exact .inl fun x hx => sign_eq_one_iff.1 ((hs x hx).trans hσ)

/-- A continuous function on a connected space covered by `k` sets on which it varies by at most
one varies by at most `2 * k`. -/
theorem abs_sub_le_of_cover {ι Y : Type*} [Fintype ι] [TopologicalSpace Y] [PreconnectedSpace Y]
    {F : Y → ℝ} (hF : Continuous F) (S : ι → Set Y) (hcov : ∀ y, ∃ i, y ∈ S i)
    (hS : ∀ i, ∀ y ∈ S i, ∀ y' ∈ S i, |F y - F y'| ≤ 1) (y y' : Y) :
    |F y - F y'| ≤ 2 * Fintype.card ι := by
  wlog hle : F y' ≤ F y generalizing y y'
  · rw [abs_sub_comm]
    exact this y' y (le_of_not_ge hle)
  rw [abs_of_nonneg (sub_nonneg.2 hle)]
  by_contra hlt
  have hj : ∀ j : Fin (Fintype.card ι + 1), ∃ x, F x = F y' + 2 * (j : ℕ) := fun j => by
    have hj' : ((j : ℕ) : ℝ) ≤ Fintype.card ι := by exact_mod_cast j.is_le
    exact intermediate_value_univ y' y hF ⟨by simp, by linarith⟩
  choose x hx using hj
  choose i hi using fun j => hcov (x j)
  obtain ⟨j, k, hjk, he⟩ := Fintype.exists_ne_map_eq_of_card_lt i (by simp)
  have h1 := hS _ _ (hi j) _ (he ▸ hi k)
  rw [hx, hx, show F y' + 2 * (j : ℕ) - (F y' + 2 * (k : ℕ)) =
    ((2 * ((j : ℕ) - (k : ℕ) : ℤ) : ℤ) : ℝ) by push_cast; ring, ← Int.cast_abs] at h1
  have h2 : |(2 * ((j : ℕ) - (k : ℕ) : ℤ))| ≤ 1 := by exact_mod_cast h1
  rw [abs_le] at h2
  exact hjk (Fin.ext (by omega))

/-- The lattice point below a point of the plane brings it to the square. -/
theorem sub_floor_mem_square (z : ℂ) :
    z - ((⌊z.re⌋ : ℂ) + ⌊z.im⌋ * I) ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1 := by
  simp [mem_reProdIm, Int.self_sub_floor, Int.fract_nonneg, (Int.fract_lt_one _).le]

/-- The lattice points up to `R` in each coordinate. -/
abbrev LatticeBox (R : ℕ) : Type :=
  ↥(Finset.Icc (-(R : ℤ)) R) × ↥(Finset.Icc (-(R : ℤ)) R)

/-- The number of lattice points up to `R`. -/
theorem card_latticeBox (R : ℕ) : Fintype.card (LatticeBox R) = (2 * R + 1) ^ 2 := by
  simp only [LatticeBox, Fintype.card_prod, Fintype.card_coe, Int.card_Icc]
  rw [show ((R : ℤ) + 1 - -R).toNat = 2 * R + 1 by omega, sq]

/-- An integer within one of a number of size at most `R`. -/
theorem mem_Icc_of_abs {R : ℕ} {r : ℝ} {a : ℤ} (hr : |r| ≤ R) (ha : |r - a| ≤ 1) :
    a ∈ Finset.Icc (-((R + 1 : ℕ) : ℤ)) ((R + 1 : ℕ) : ℤ) := by
  rw [abs_le] at hr ha
  have h1 : ((-((R + 1 : ℕ) : ℤ) : ℤ) : ℝ) ≤ a := by push_cast; linarith
  have h2 : (a : ℝ) ≤ (((R + 1 : ℕ) : ℤ) : ℝ) := by push_cast; linarith
  exact Finset.mem_Icc.2 ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- Two points of the unit interval differ by at most one. -/
theorem abs_sub_le_one {r s : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    |r - s| ≤ 1 :=
  abs_le.2 ⟨by linarith [hr.1, hs.2], by linarith [hr.2, hs.1]⟩

namespace IsTorusChart

variable {N : ℕ} {L : Set W} {c : ℂ → W} {d : W → ℂ} (hL : IsTorusChart N L c d)
include hL

/-- The chart takes values in the torus. -/
theorem apply_mem (z : ℂ) : c z ∈ L :=
  hL.range_eq ▸ mem_range_self z

/-- The chart is periodic. -/
theorem apply_add (z : ℂ) (a b : ℤ) : c (z + (a + b * I)) = c z :=
  (hL.eq_iff _ _).2 ⟨a, b, by ring⟩

/-- The square covers the torus. -/
theorem image_square : c '' (Icc 0 1 ×ℂ Icc 0 1) = L :=
  Subset.antisymm (image_subset_iff.2 fun z _ => hL.apply_mem z)
    fun x hx => ⟨d x, (hL.section_spec x hx).2, (hL.section_spec x hx).1⟩

/-- A map of the torus is continuous if it is continuous in the coordinates. -/
theorem continuousOn_of_comp {Y : Type*} [TopologicalSpace Y] {g : W → Y}
    (hg : Continuous (g ∘ c)) : ContinuousOn g L :=
  hL.image_square ▸ continuousOn_image_of_comp (isCompact_Icc.reProdIm isCompact_Icc)
    hL.continuous.continuousOn hg.continuousOn

/-- The pieces of the chart on a box. -/
theorem hasPiecesOn_box (R : ℕ) :
    HasPiecesOn ((2 * (R + 1) + 1) ^ 2 * (N * 1)) c {z | |z.re| ≤ R ∧ |z.im| ≤ R} := by
  rw [← card_latticeBox]
  let v : LatticeBox (R + 1) → ℂ := fun p => ((p.1 : ℤ) : ℂ) + (p.2 : ℤ) * I
  let τ : LatticeBox (R + 1) → ℂ →ᵃ[ℝ] ℂ := fun p =>
    AffineMap.id ℝ ℂ - AffineMap.const ℝ ℂ (v p)
  refine hasPiecesOn_of_cover (fun p => c ∘ τ p)
    (fun p => {z | z - v p ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1})
    (fun p => hL.piecesMap.comp (hasPiecesOn_affine (τ p) _) fun z hz => by simpa [τ] using hz)
    fun z hz => ?_
  have hfl : ∀ r : ℝ, |r - ⌊r⌋| ≤ 1 := fun r => by
    rw [Int.self_sub_floor, Int.abs_fract]
    exact (Int.fract_lt_one r).le
  refine ⟨(⟨⌊z.re⌋, mem_Icc_of_abs hz.1 (hfl _)⟩, ⟨⌊z.im⌋, mem_Icc_of_abs hz.2 (hfl _)⟩),
    sub_floor_mem_square z, ?_⟩
  simp only [Function.comp_apply, τ, v]
  exact (hL.eq_iff _ _).2 ⟨⌊z.re⌋, ⌊z.im⌋, by simp⟩

/-- The chart stays one with more pieces. -/
theorem mono {N' : ℕ} (hN : N ≤ N') : IsTorusChart N' L c d :=
  { hL with piecesMap := hL.piecesMap.mono hN, piecesSection := hL.piecesSection.mono hN }

/-- Two lifts of one map differ by a constant. -/
theorem sub_eq_sub {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y] {u v : Y → ℂ}
    (hu : Continuous u) (hv : Continuous v) (h : ∀ y, c (u y) = c (v y)) (y y' : Y) :
    u y - v y = u y' - v y' := by
  have hint : ∀ y, ∃ a b : ℤ, u y - v y = a + b * I := fun y => (hL.eq_iff _ _).1 (h y)
  apply Complex.ext
  · exact eq_of_intValued (H := fun y => (u y - v y).re) (by fun_prop)
      (fun y => by obtain ⟨a, b, e⟩ := hint y; exact ⟨a, by simp [e]⟩) y y'
  · exact eq_of_intValued (H := fun y => (u y - v y).im) (by fun_prop)
      (fun y => by obtain ⟨a, b, e⟩ := hint y; exact ⟨b, by simp [e]⟩) y y'

/-- Maps of the plane to the torus lift to the plane. -/
theorem exists_lift {γ : ℂ → W} (hγ : Continuous γ) (hγL : ∀ z, γ z ∈ L) :
    ∃ f : C(ℂ, ℂ), (∀ z, c (f z) = γ z) ∧ f 0 ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1 := by
  have hcoord : ∀ (p : ℂ →L[ℝ] ℝ), (∀ a b : ℤ, ∃ m : ℤ, p (a + b * I) = m) →
      ∃ F : C(ℂ, ℝ), F 0 = p (d (γ 0)) ∧ ∀ z, ∃ m : ℤ, F z = p (d (γ z)) + m := by
    intro p hp
    let ξ : W → Circle := fun x => Circle.exp (2 * Real.pi * p (d x))
    have hξ : ∀ w, ξ (c w) = Circle.exp (2 * Real.pi * p w) := fun w => by
      obtain ⟨a, b, hab⟩ := (hL.eq_iff _ _).1 (hL.section_spec _ (hL.apply_mem w)).1
      obtain ⟨m, hm⟩ := hp a b
      refine exp_turn_eq.2 ⟨m, ?_⟩
      rw [← hm, ← map_add, ← hab]
      simp
    have hξc : ContinuousOn ξ L := hL.continuousOn_of_comp (by
      rw [show ξ ∘ c = fun w => Circle.exp (2 * Real.pi * p w) from funext hξ]
      fun_prop)
    obtain ⟨F, ⟨h0, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
      ⟨ξ ∘ γ, hξc.comp_continuous hγ hγL⟩ 0 (2 * Real.pi * p (d (γ 0))) rfl
    refine ⟨⟨fun z => F z / (2 * Real.pi), by fun_prop⟩, ?_, fun z => exp_turn_eq.1 ?_⟩
    · show F 0 / (2 * Real.pi) = _
      rw [h0]
      field_simp
    · show Circle.exp (2 * Real.pi * (F z / (2 * Real.pi))) = _
      rw [show 2 * Real.pi * (F z / (2 * Real.pi)) = F z by field_simp]
      exact congrFun hF z
  obtain ⟨F₁, h₁, hF₁⟩ := hcoord reCLM fun a _ => ⟨a, by simp⟩
  obtain ⟨F₂, h₂, hF₂⟩ := hcoord imCLM fun _ b => ⟨b, by simp⟩
  refine ⟨⟨fun z => (F₁ z : ℂ) + F₂ z * I, by fun_prop⟩, fun z => ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hF₁ z
    obtain ⟨b, hb⟩ := hF₂ z
    refine Eq.trans ((hL.eq_iff _ _).2 ⟨a, b, ?_⟩) (hL.section_spec _ (hγL z)).1
    apply Complex.ext <;> simp [ha, hb]
  · have h := (hL.section_spec _ (hγL 0)).2
    simpa [h₁, h₂, mem_reProdIm] using h

/-- **The size of a lift.**  On the square a lift of a map with `K` pieces varies boundedly in each
coordinate: on each pair of cells it stays in a translate of one cell of the chart. -/
theorem abs_sub_le [FiniteDimensional ℝ W] {γ : ℂ → W} {K : ℕ} (hγ : Continuous γ)
    (hK : HasPiecesOn K γ (Icc 0 1 ×ℂ Icc 0 1)) {f : C(ℂ, ℂ)} (hf : ∀ z, c (f z) = γ z)
    {z w : ℂ} (hz : z ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1)
    (hw : w ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1) :
    let M := 2 * 3 ^ (Module.finrank ℝ W * K ^ 2 + Module.finrank ℝ W * N ^ 2)
    |(f z).re - (f w).re| ≤ (M : ℕ) ∧ |(f z).im - (f w).im| ≤ (M : ℕ) := by
  have hQ : Convex ℝ (Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1) :=
    ((convex_Icc 0 1).linear_preimage reCLM.toLinearMap).inter
      ((convex_Icc 0 1).linear_preimage imCLM.toLinearMap)
  obtain ⟨C, hC, hCcov⟩ := exists_cells hK hQ hγ.continuousOn
  obtain ⟨D, hD, hDcov⟩ := exists_cells hL.piecesMap hQ hL.continuous.continuousOn
  have := isPreconnected_iff_preconnectedSpace.1 hQ.isPreconnected
  let ι := (Fin (Module.finrank ℝ W * K ^ 2) → SignType) ×
    (Fin (Module.finrank ℝ W * N ^ 2) → SignType)
  let S : ι → Set (Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1) :=
    fun p => {y | (y : ℂ) ∈ C p.1 ∧ ∃ u ∈ D p.2, c u = γ y}
  have hcov : ∀ y, ∃ p, y ∈ S p := fun y => by
    obtain ⟨u, hu, hcu⟩ : γ y ∈ c '' (Icc 0 1 ×ℂ Icc 0 1) := by
      rw [hL.image_square, ← hf]
      exact hL.apply_mem _
    obtain ⟨σ, hσ⟩ := hCcov y y.2
    obtain ⟨τ, hτ⟩ := hDcov u hu
    exact ⟨(σ, τ), hσ, u, hτ, hcu⟩
  have key : ∀ (q : ℂ →L[ℝ] ℝ), (∀ a b : ℤ, ∃ m : ℤ, q (a + b * I) = m) →
      (∀ u ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1,
        |q u - q u'| ≤ 1) → |q (f z) - q (f w)| ≤ 2 * Fintype.card ι := by
    intro q hint hbd
    refine abs_sub_le_of_cover (F := fun y : (Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1 : Set ℂ) => q (f y))
      (by fun_prop) S hcov ?_ ⟨z, hz⟩ ⟨w, hw⟩
    rintro p y ⟨hy, u, hu, hcu⟩ y' ⟨hy', u', hu', hcu'⟩
    obtain ⟨A, hA⟩ := (hC p.1).2.2
    obtain ⟨B, hB⟩ := (hD p.2).2.2
    have hdiff : ∀ r : unitInterval, ∃ m : ℤ, q (f (AffineMap.lineMap (y : ℂ) (y' : ℂ) (r : ℝ))) -
        q (AffineMap.lineMap u u' (r : ℝ)) = m := fun r => by
      obtain ⟨a, b, hab⟩ := (hL.eq_iff (f (AffineMap.lineMap (y : ℂ) (y' : ℂ) (r : ℝ)))
        (AffineMap.lineMap u u' (r : ℝ))).1 (by
          rw [hf, hA ((hC p.1).1.lineMap_mem hy hy' r.2), hB ((hD p.2).1.lineMap_mem hu hu' r.2),
            AffineMap.apply_lineMap, AffineMap.apply_lineMap, ← hA hy, ← hA hy', ← hB hu,
            ← hB hu', hcu, hcu'])
      obtain ⟨m, hm⟩ := hint a b
      exact ⟨m, by rw [← map_sub, hab, hm]⟩
    have heq := eq_of_intValued (by fun_prop) hdiff 0 1
    simp only [Set.Icc.coe_zero, Set.Icc.coe_one, AffineMap.lineMap_apply_zero,
      AffineMap.lineMap_apply_one] at heq
    have := hbd u ((hD p.2).2.1 hu) u' ((hD p.2).2.1 hu')
    rwa [show q (f y) - q (f y') = q u - q u' by linarith]
  have hcard : (2 * Fintype.card ι : ℕ) =
      2 * 3 ^ (Module.finrank ℝ W * K ^ 2 + Module.finrank ℝ W * N ^ 2) := by
    simp [ι, pow_add, show Fintype.card SignType = 3 from rfl]
  refine ⟨?_, ?_⟩ <;> simp only [← hcard] <;> push_cast
  · exact key reCLM (fun a _ => ⟨a, by simp⟩) fun u hu u' hu' => abs_sub_le_one hu.1 hu'.1
  · exact key imCLM (fun _ b => ⟨b, by simp⟩) fun u hu u' hu' => abs_sub_le_one hu.2 hu'.2

/-- A lift is moved by the lattice by a linear map. -/
theorem exists_periodMap {γ : ℂ → W} (hγ : ∀ z (a b : ℤ), γ (z + (a + b * I)) = γ z)
    {f : C(ℂ, ℂ)} (hf : ∀ z, c (f z) = γ z) :
    ∃ A : ℂ →L[ℝ] ℂ, (∀ z (a b : ℤ), f (z + (a + b * I)) = f z + A (a + b * I)) ∧
      (∀ a b : ℤ, ∃ m n : ℤ, A (a + b * I) = m + n * I) ∧
      ∀ z, A z = z.re • (f 1 - f 0) + z.im • (f I - f 0) := by
  have hstep : ∀ (a b : ℤ), ∃ m n : ℤ, ∀ z, f (z + (a + b * I)) = f z + (m + n * I) := by
    intro a b
    have hint : ∀ z, ∃ m n : ℤ, f (z + (a + b * I)) - f z = m + n * I := fun z =>
      (hL.eq_iff _ _).1 (by rw [hf, hf, hγ])
    obtain ⟨m, n, hmn⟩ := hint 0
    refine ⟨m, n, fun z => sub_eq_iff_eq_add'.1 (hmn ▸ Complex.ext ?_ ?_)⟩
    · exact eq_of_intValued (H := fun z => (f (z + (a + b * I)) - f z).re) (by fun_prop)
        (fun z => by obtain ⟨m, n, h⟩ := hint z; exact ⟨m, by simp [h]⟩) z 0
    · exact eq_of_intValued (H := fun z => (f (z + (a + b * I)) - f z).im) (by fun_prop)
        (fun z => by obtain ⟨m, n, h⟩ := hint z; exact ⟨n, by simp [h]⟩) z 0
  choose m n hmn using hstep
  let k : ℤ × ℤ →+ ℂ := AddMonoidHom.mk' (fun p => f (p.1 + p.2 * I) - f 0) fun p q => by
    have h1 := hmn p.1 p.2 (q.1 + q.2 * I)
    have h2 := hmn p.1 p.2 0
    rw [zero_add] at h2
    have e : (((p + q).1 : ℤ) : ℂ) + ((p + q).2 : ℤ) * I =
        (q.1 + q.2 * I) + (p.1 + p.2 * I) := by
      simp only [Prod.fst_add, Prod.snd_add]; push_cast; ring
    rw [e, h1, h2]
    ring
  let A : ℂ →L[ℝ] ℂ := reCLM.smulRight (f 1 - f 0) + imCLM.smulRight (f I - f 0)
  have hA : ∀ a b : ℤ, A (a + b * I) = f (a + b * I) - f 0 := fun a b => by
    have : k (a, b) = a • k (1, 0) + b • k (0, 1) := by
      rw [← map_zsmul, ← map_zsmul, ← map_add]
      simp
    simpa [k, A] using this.symm
  have hA' : ∀ a b : ℤ, A (a + b * I) = m a b + n a b * I := fun a b => by
    have := hmn a b 0
    rw [zero_add] at this
    rw [hA, this, add_sub_cancel_left]
  exact ⟨A, fun z a b => by rw [hA', hmn], fun a b => ⟨_, _, hA' a b⟩, fun z => rfl⟩

/-- The pieces of a bounded lift: the section moved by lattice points. -/
theorem hasPiecesOn_lift {γ : ℂ → W} {K R : ℕ} {X : Set ℂ} (hγ : HasPiecesOn K γ X)
    {f : ℂ → ℂ} (hf : ∀ z ∈ X, c (f z) = γ z)
    (hR : ∀ z ∈ X, |(f z).re| ≤ R ∧ |(f z).im| ≤ R) :
    HasPiecesOn ((2 * (R + 1) + 1) ^ 2 * (1 * (N * K))) f X := by
  have hγL : ∀ z ∈ X, γ z ∈ L := fun z hz => hf z hz ▸ hL.apply_mem _
  rw [← card_latticeBox]
  let v : LatticeBox (R + 1) → ℂ := fun p => ((p.1 : ℤ) : ℂ) + (p.2 : ℤ) * I
  let τ : LatticeBox (R + 1) → ℂ →ᵃ[ℝ] ℂ := fun p =>
    AffineMap.id ℝ ℂ + AffineMap.const ℝ ℂ (v p)
  refine hasPiecesOn_of_cover (fun p => τ p ∘ d ∘ γ) (fun _ => X)
    (fun p => (hasPiecesOn_affine (τ p) univ).comp (hL.piecesSection.comp hγ hγL)
      (mapsTo_univ _ _)) fun z hz => ?_
  obtain ⟨a, b, hab⟩ := (hL.eq_iff (f z) (d (γ z))).1
    ((hf z hz).trans (hL.section_spec _ (hγL z hz)).1.symm)
  obtain ⟨h1, h2⟩ := hR z hz
  obtain ⟨⟨h3, h4⟩, h5, h6⟩ := (hL.section_spec _ (hγL z hz)).2
  have hre : |(f z).re - a| ≤ 1 := by
    have := congrArg Complex.re hab
    simp at this
    rw [abs_le]; constructor <;> linarith
  have him : |(f z).im - b| ≤ 1 := by
    have := congrArg Complex.im hab
    simp at this
    rw [abs_le]; constructor <;> linarith
  refine ⟨(⟨a, mem_Icc_of_abs h1 hre⟩, ⟨b, mem_Icc_of_abs h2 him⟩), hz, ?_⟩
  simp only [Function.comp_apply, τ, v]
  linear_combination (norm := (simp; ring)) hab

/-- **Bounded lifts.**  A map of tori with `N` pieces has a lift whose size and pieces on the square
are bounded. -/
theorem exists_boundedLift [FiniteDimensional ℝ W] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : Set E} {a : ℂ → E} {b : E → ℂ} (hT : IsTorusChart N T a b)
    {φ : E → W} (hφ : ContinuousOn φ T) (hφm : MapsTo φ T L) (hφN : HasPiecesOn N φ T) :
    let M := 4 * 3 ^ (Module.finrank ℝ W * (N * N) ^ 2 + Module.finrank ℝ W * N ^ 2) + 1
    ∃ (f : C(ℂ, ℂ)) (A : ℂ →L[ℝ] ℂ), (∀ z, c (f z) = φ (a z)) ∧
      (∀ z (p q : ℤ), f (z + (p + q * I)) = f z + A (p + q * I)) ∧
      (∀ p q : ℤ, ∃ m n : ℤ, A (p + q * I) = m + n * I) ∧
      (∀ z ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1, |(f z).re| ≤ (M : ℕ) ∧ |(f z).im| ≤ (M : ℕ) ∧
        |(A z).re| ≤ (M : ℕ) ∧ |(A z).im| ≤ (M : ℕ)) ∧
      HasPiecesOn ((2 * (M + 1) + 1) ^ 2 * (1 * (N * (N * N)))) f (Icc 0 1 ×ℂ Icc 0 1) := by
  intro M
  have hγ : Continuous (φ ∘ a) := hφ.comp_continuous hT.continuous hT.apply_mem
  have hγN : HasPiecesOn (N * N) (φ ∘ a) (Icc 0 1 ×ℂ Icc 0 1) :=
    hφN.comp hT.piecesMap fun z _ => hT.apply_mem z
  obtain ⟨f, hf, hf0⟩ := hL.exists_lift hγ fun z => hφm (hT.apply_mem z)
  obtain ⟨A, hAf, hAint, hAv⟩ := hL.exists_periodMap
    (γ := φ ∘ a) (fun z p q => congrArg φ (hT.apply_add z p q)) hf
  let K := 3 ^ (Module.finrank ℝ W * (N * N) ^ 2 + Module.finrank ℝ W * N ^ 2)
  have hK : (0 : ℝ) ≤ K := K.cast_nonneg
  have hMK : ((M : ℕ) : ℝ) = 4 * K + 1 := by simp [M, K]
  have hvar : ∀ z ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1,
      |(f z).re - (f w).re| ≤ 2 * K ∧ |(f z).im - (f w).im| ≤ 2 * K := fun z hz w hw => by
    simpa [K] using hL.abs_sub_le hγ hγN hf hz hw
  have h0 : (0 : ℂ) ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1 := by simp [mem_reProdIm]
  have hfQ : ∀ z ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1, |(f z).re| ≤ M ∧ |(f z).im| ≤ M :=
      fun z hz => by
    obtain ⟨h1, h2⟩ := hvar z hz 0 h0
    obtain ⟨h3, h4⟩ := hf0
    simp only [mem_preimage, mem_Icc] at h3 h4
    rw [hMK]
    constructor <;> rw [abs_le] at * <;> constructor <;> linarith
  refine ⟨f, A, hf, hAf, hAint, fun z hz => ⟨(hfQ z hz).1, (hfQ z hz).2, ?_⟩,
    hL.hasPiecesOn_lift hγN (fun z _ => hf z) hfQ⟩
  obtain ⟨h1, h2⟩ := hvar 1 (by simp [mem_reProdIm]) 0 h0
  obtain ⟨h3, h4⟩ := hvar I (by simp [mem_reProdIm]) 0 h0
  obtain ⟨⟨z1, z2⟩, z3, z4⟩ := hz
  rw [hMK, hAv]
  simp only [Complex.real_smul, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, Complex.sub_re, Complex.sub_im]
  constructor <;> refine (abs_add_le _ _).trans ?_ <;>
    rw [abs_mul, abs_mul, abs_of_nonneg z1, abs_of_nonneg z3] <;>
    nlinarith [mul_le_mul z2 h1 (abs_nonneg _) zero_le_one,
      mul_le_mul z2 h2 (abs_nonneg _) zero_le_one, mul_le_mul z4 h3 (abs_nonneg _) zero_le_one,
      mul_le_mul z4 h4 (abs_nonneg _) zero_le_one]

/-- Homotopic maps of tori have the same periods. -/
theorem periods_eq_of_homotopy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : Set E}
    {a : ℂ → E} {b : E → ℂ} (hT : IsTorusChart N T a b) {G : E × ℝ → W}
    (hG : ContinuousOn G (T ×ˢ Icc 0 1)) (hGm : MapsTo G (T ×ˢ Icc 0 1) L) {f f' : C(ℂ, ℂ)}
    (hf : ∀ z, c (f z) = G (a z, 0)) (hf' : ∀ z, c (f' z) = G (a z, 1)) (p q : ℤ) :
    f (p + q * I) - f 0 = f' (p + q * I) - f' 0 := by
  set v : ℂ := p + q * I
  let γ : ℂ → W := fun w => G (a (w.re • v), projIcc (0 : ℝ) 1 zero_le_one w.im)
  have hmem : ∀ w : ℂ, (a (w.re • v), (projIcc (0 : ℝ) 1 zero_le_one w.im : ℝ)) ∈
      T ×ˢ Icc (0 : ℝ) 1 := fun w => ⟨hT.apply_mem _, Subtype.coe_prop _⟩
  obtain ⟨F, hF, -⟩ := hL.exists_lift (γ := γ) (hG.comp_continuous
    ((hT.continuous.comp (by fun_prop)).prodMk
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_im))) hmem)
    fun w => hGm (hmem w)
  have hav : a v = a 0 := (hT.eq_iff v 0).2 ⟨p, q, sub_zero v⟩
  have h0 := hL.sub_eq_sub (u := fun r : ℝ => F r) (v := fun r : ℝ => f (r • v))
    (by fun_prop) (by fun_prop) (fun r => by simp [hF, hf, γ]) 1 0
  have h1 := hL.sub_eq_sub (u := fun r : ℝ => F (r + I)) (v := fun r : ℝ => f' (r • v))
    (by fun_prop) (by fun_prop) (fun r => by simp [hF, hf', γ]) 1 0
  have h2 := hL.sub_eq_sub (u := fun t : ℝ => F (1 + t * I)) (v := fun t : ℝ => F (t * I))
    (by fun_prop) (by fun_prop) (fun t => by simp [hF, γ, hav]) 1 0
  simp only [one_smul, zero_smul, Complex.ofReal_one, Complex.ofReal_zero, zero_add, one_mul,
    zero_mul, add_zero] at h0 h1 h2
  linear_combination h1 - h0 - h2

end IsTorusChart

end LowDimensionalTopology.Tower
