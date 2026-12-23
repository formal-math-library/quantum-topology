/-
Simple closed curves crossing a cut system of a surface: the crossing word determines the span
of the framed links over the curve.
-/
import Canon.Lemmas.Skein.FiniteGeneration.CellContraction
import Canon.Lemmas.Skein.FiniteGeneration.CrossingReparam
import Canon.Lemmas.Skein.FiniteGeneration.CutCells

/-!
# Simple closed curves with the same crossings of a cut system

Let `cs` be a cut system of a surface `F` (`Skein.CutSystem`) and let `K₁`, `K₂` be two simple
closed curves of `F` which meet the graph of `cs` at `l ≥ 1` parameters each, in one period.
If the two curves agree near their crossings with the graph, the `t`-th crossing of one being
matched with the `t`-th crossing of the other, then the framed links of `F × ℝ` whose core is
the flat lift of `K₁` and those whose core is the flat lift of `K₂` span the same submodule of
the skein module.  After a change of parameter the two curves agree near the equally spaced
parameters `t / l`; between two of these each curve runs inside one cell, the same for both, and
the cells are contracted onto their centres (`Skein.Fibred.coreSpan_eq_of_eqOn_nhds`).

## Main results

* `Skein.Fibred.coreSpan_eq_of_eqOn_marks`: two simple closed curves which agree near their
  crossings with the graph of a cut system span the same submodule.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.Fibred

/-- The translates by integers of the multiples `t / l`, `t < l`, of `1 / l` are the integer
multiples of `1 / l`. -/
theorem exists_fin_div_add_intCast_iff {l : ℕ} (hl : 0 < l) (r : ℝ) :
    (∃ t : Fin l, ∃ m : ℤ, r = (t : ℝ) / l + m) ↔ ∃ k : ℤ, r = (k : ℝ) / l := by
  have hl0 : (l : ℝ) ≠ 0 := by positivity
  constructor
  · rintro ⟨t, m, rfl⟩
    refine ⟨(t : ℤ) + m * l, ?_⟩
    push_cast
    field_simp
  · rintro ⟨k, rfl⟩
    have h1 : 0 ≤ k % (l : ℤ) := Int.emod_nonneg k (by exact_mod_cast hl.ne')
    have h2 : k % (l : ℤ) < l := Int.emod_lt_of_pos k (by exact_mod_cast hl)
    refine ⟨⟨(k % (l : ℤ)).toNat, by omega⟩, k / (l : ℤ), ?_⟩
    have h3 : ((k % (l : ℤ)).toNat : ℝ) = ((k % (l : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg h1
    have h4 : (k : ℝ) = ((k % (l : ℤ) : ℤ) : ℝ) + (l : ℝ) * ((k / (l : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast (Int.emod_add_mul_ediv k l).symm
    rw [h3, h4]
    field_simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- **Curves which agree near their crossings with a cut system.**  Let `K₁`, `K₂` be simple
closed curves of the surface `F` which meet the graph of the cut system `cs` exactly at the
parameters `s₁ t`, resp. `s₂ t`, `t < l`, up to integers, where `l ≥ 1` and
`s₁ 0 < … < s₁ (l - 1) < s₁ 0 + 1`, and the same for `s₂`.  If `K₁ (s₁ t + x) = K₂ (s₂ t + x)`
for every `t` and all small `x`, then the framed links of `F × ℝ` with the flat lift of `K₁` as
core and those with the flat lift of `K₂` as core span the same submodule of the skein module. -/
theorem coreSpan_eq_of_eqOn_marks [T2Space F] [IsManifold I ∞ F] (cs : CutSystem I F)
    (o : Manifold.Orientation (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (R : Type*) [CommRing R] (A : Rˣ)
    {K₁ K₂ : ℝ → F} (hK₁ : IsCoreSystem I (fun _ : Fin 1 => K₁))
    (hK₂ : IsCoreSystem I (fun _ : Fin 1 => K₂)) {l : ℕ} (hl : 0 < l) {s₁ s₂ : Fin l → ℝ}
    (hs₁ : StrictMono s₁) (hs₂ : StrictMono s₂) (hs₁' : ∀ t t', s₁ t' < s₁ t + 1)
    (hs₂' : ∀ t t', s₂ t' < s₂ t + 1)
    (hcross₁ : ∀ r, K₁ r ∈ cs.graph ↔ ∃ t, ∃ m : ℤ, r = s₁ t + m)
    (hcross₂ : ∀ r, K₂ r ∈ cs.graph ↔ ∃ t, ∃ m : ℤ, r = s₂ t + m) {d : ℝ} (hd : 0 < d)
    (h : ∀ t x, |x| ≤ d → K₁ (s₁ t + x) = K₂ (s₂ t + x)) :
    coreSpan o R A (fun (_ : Fin 1) r => (K₁ r, (0 : ℝ))) =
      coreSpan o R A (fun (_ : Fin 1) r => (K₂ r, (0 : ℝ))) := by
  obtain ⟨c₁, hc₁, H₁⟩ := exists_reparam_equally_spaced hl hs₁ hs₁'
  obtain ⟨c₂, hc₂, H₂⟩ := exists_reparam_equally_spaced hl hs₂ hs₂'
  have hc0 : 0 < min c₁ c₂ := lt_min hc₁ hc₂
  obtain ⟨θ₁, hθ₁, hθ₁1, hθ₁m, hθ₁', hθ₁s⟩ := H₁ _ hc0 (min_le_left _ _)
  obtain ⟨θ₂, hθ₂, hθ₂1, hθ₂m, hθ₂', hθ₂s⟩ := H₂ _ hc0 (min_le_right _ _)
  set c := min c₁ c₂ with hc
  -- the curves in the new parameters
  have hK₁' : IsCoreSystem I (fun _ : Fin 1 => fun r => K₁ (θ₁ r)) :=
    hK₁.comp_reparam (ρ := fun _ => θ₁) (fun _ => hθ₁) (fun _ => hθ₁1) fun _ => hθ₁'
  have hK₂' : IsCoreSystem I (fun _ : Fin 1 => fun r => K₂ (θ₂ r)) :=
    hK₂.comp_reparam (ρ := fun _ => θ₂) (fun _ => hθ₂) (fun _ => hθ₂1) fun _ => hθ₂'
  have e₁ : coreSpan o R A (fun (_ : Fin 1) r => (K₁ (θ₁ r), (0 : ℝ))) =
      coreSpan o R A (fun (_ : Fin 1) r => (K₁ r, (0 : ℝ))) :=
    coreSpan_comp_reparam o R A
      (hK₁.prodMk (h := fun _ _ => 0) (fun _ => contDiff_const) fun _ _ => rfl) hθ₁ hθ₁1 hθ₁'
  have e₂ : coreSpan o R A (fun (_ : Fin 1) r => (K₂ (θ₂ r), (0 : ℝ))) =
      coreSpan o R A (fun (_ : Fin 1) r => (K₂ r, (0 : ℝ))) :=
    coreSpan_comp_reparam o R A
      (hK₂.prodMk (h := fun _ _ => 0) (fun _ => contDiff_const) fun _ _ => rfl) hθ₂ hθ₂1 hθ₂'
  rw [← e₁, ← e₂]
  obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
  set L : ℝ := ((l' + 1 : ℕ) : ℝ) with hL
  have hL0 : 0 < L := by rw [hL]; exact_mod_cast hl
  -- the crossing parameters of the new curves are the multiples of `1 / L`
  have hθ₁0 : ∀ t : Fin (l' + 1), θ₁ ((t : ℝ) / L) = s₁ t := fun t => by
    have := hθ₁s t 0 (by rw [abs_zero]; positivity)
    rwa [add_zero, mul_zero, add_zero] at this
  have hθ₂0 : ∀ t : Fin (l' + 1), θ₂ ((t : ℝ) / L) = s₂ t := fun t => by
    have := hθ₂s t 0 (by rw [abs_zero]; positivity)
    rwa [add_zero, mul_zero, add_zero] at this
  have hcr₁ : ∀ r, K₁ (θ₁ r) ∈ cs.graph ↔ ∃ k : ℤ, r = (k : ℝ) / L := fun r => by
    rw [hcross₁, exists_eq_add_intCast_comp_iff hθ₁1 hθ₁m.injective hθ₁0,
      exists_fin_div_add_intCast_iff hl]
  have hcr₂ : ∀ r, K₂ (θ₂ r) ∈ cs.graph ↔ ∃ k : ℤ, r = (k : ℝ) / L := fun r => by
    rw [hcross₂, exists_eq_add_intCast_comp_iff hθ₂1 hθ₂m.injective hθ₂0,
      exists_fin_div_add_intCast_iff hl]
  have hmarks : ∀ r : ℝ, (∀ (t : Fin (l' + 1)) (m : ℤ), r ≠ (t : ℝ) / L + m) ↔
      ∀ k : ℤ, r ≠ (k : ℝ) / L := fun r => by
    have := (exists_fin_div_add_intCast_iff hl r).not
    push Not at this
    exact this
  -- the curves agree near the multiples of `1 / L`
  set δ : ℝ := min (1 / (4 * L)) (d / (c * L)) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ1 : δ ≤ 1 / (4 * L) := min_le_left _ _
  have hδ2 : δ ≤ d / (c * L) := min_le_right _ _
  have hper₁ : ∀ (r : ℝ) (k : ℤ), K₁ (θ₁ (r + k)) = K₁ (θ₁ r) := fun r k =>
    hK₁'.apply_add_intCast 0 r k
  have hper₂ : ∀ (r : ℝ) (k : ℤ), K₂ (θ₂ (r + k)) = K₂ (θ₂ r) := fun r k =>
    hK₂'.apply_add_intCast 0 r k
  have hagree : ∀ (k : ℤ) (x : ℝ), |x| ≤ δ → K₁ (θ₁ (k / L + x)) = K₂ (θ₂ (k / L + x)) := by
    intro k x hx
    obtain ⟨t, m, hk⟩ := (exists_fin_div_add_intCast_iff hl ((k : ℝ) / L)).2 ⟨k, rfl⟩
    have hx1 : |x| ≤ 1 / (4 * L) := hx.trans hδ1
    have hx2 : |c * L * x| ≤ d := by
      rw [abs_mul, abs_of_pos (mul_pos hc0 hL0)]
      have := hx.trans hδ2
      rw [le_div_iff₀ (mul_pos hc0 hL0)] at this
      linarith
    have e : (k : ℝ) / L + x = (t : ℝ) / L + x + m := by rw [hk]; ring
    rw [e, hper₁, hper₂, hθ₁s t x hx1, hθ₂s t x hx1]
    exact h t _ hx2
  set N : Set ℝ := {r | ∃ k : ℤ, |r - k / L| < δ} with hN
  have hNopen : IsOpen N := by
    have : N = ⋃ k : ℤ, {r : ℝ | |r - k / L| < δ} := by
      ext r
      simp [hN]
    rw [this]
    exact isOpen_iUnion fun k => isOpen_lt (by fun_prop) continuous_const
  have hNper : ∀ r, r + 1 ∈ N ↔ r ∈ N := by
    intro r
    have hLL : L / L = 1 := div_self hL0.ne'
    have hLc : (((l' + 1 : ℕ) : ℤ) : ℝ) = L := by
      rw [hL]
      norm_cast
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k - (l' + 1 : ℕ), ?_⟩
      have e : r - ((k - (l' + 1 : ℕ) : ℤ) : ℝ) / L = r + 1 - k / L := by
        rw [Int.cast_sub, hLc, sub_div, hLL]
        ring
      rwa [e]
    · rintro ⟨k, hk⟩
      refine ⟨k + (l' + 1 : ℕ), ?_⟩
      have e : r + 1 - ((k + (l' + 1 : ℕ) : ℤ) : ℝ) / L = r - k / L := by
        rw [Int.cast_add, hLc, add_div, hLL]
        ring
      rwa [e]
  have hKN : ∀ r ∈ N, K₁ (θ₁ r) = K₂ (θ₂ r) := by
    rintro r ⟨k, hk⟩
    have := hagree k (r - k / L) hk.le
    rwa [add_sub_cancel] at this
  -- off the marks the curves run in the cells
  have hU₁ : ∀ r : ℝ, (∀ k : ℤ, r ≠ (k : ℝ) / L) → K₁ (θ₁ r) ∈ cs.cells := fun r hr =>
    cs.mem_cells_of_notMem_graph (hK₁'.2.2.2.2 0 r) fun hG => by
      obtain ⟨k, hk⟩ := (hcr₁ r).1 hG
      exact hr k hk
  have hU₂ : ∀ r : ℝ, (∀ k : ℤ, r ≠ (k : ℝ) / L) → K₂ (θ₂ r) ∈ cs.cells := fun r hr =>
    cs.mem_cells_of_notMem_graph (hK₂'.2.2.2.2 0 r) fun hG => by
      obtain ⟨k, hk⟩ := (hcr₂ r).1 hG
      exact hr k hk
  refine coreSpan_eq_of_eqOn_nhds o R A cs.isOpen_cells
    (fun q hq => cs.isInteriorPoint_of_mem_cells hq) cs.contMDiffOn_cellRetract
    cs.cellRetract_one (fun r _ q hq => cs.cellRetract_mem_cells r hq) hK₁' hK₂'
    (fun t : Fin (l' + 1) => (t : ℝ) / L) hNopen hNper (fun t => ⟨(t : ℕ), ?_⟩) hKN ?_
    (fun r hr => ⟨hU₁ r ((hmarks r).1 hr), hU₂ r ((hmarks r).1 hr)⟩) fun r hr => ?_
  · simpa using hδ0
  · -- the first mark is a crossing
    intro hmem
    have hG : K₁ (θ₁ (((0 : Fin (l' + 1)) : ℕ) / L)) ∈ cs.graph := (hcr₁ _).2 ⟨0, by simp⟩
    exact disjoint_left.1 cs.disjoint_cells_graph hmem hG
  · -- between two marks both curves stay in one cell, the same for both
    have hr' := (hmarks r).1 hr
    set k : ℤ := ⌊r * L⌋ with hk
    have hk1 : (k : ℝ) / L < r := by
      rw [div_lt_iff₀ hL0]
      refine lt_of_le_of_ne (Int.floor_le _) fun heq => hr' k ?_
      rw [heq, mul_div_cancel_right₀ _ hL0.ne']
    have hk2 : r < ((k : ℝ) + 1) / L := by
      rw [lt_div_iff₀ hL0]
      exact Int.lt_floor_add_one _
    set J : Set ℝ := Ioo ((k : ℝ) / L) (((k : ℝ) + 1) / L) with hJ
    have hJmarks : ∀ r' ∈ J, ∀ k' : ℤ, r' ≠ (k' : ℝ) / L := by
      rintro r' ⟨h1, h2⟩ k' rfl
      rw [div_lt_div_iff_of_pos_right hL0] at h1 h2
      have h1' : k < k' := by exact_mod_cast h1
      have h2' : k' < k + 1 := by exact_mod_cast h2
      omega
    have hJ₁ : K₁ ∘ θ₁ '' J ⊆ cs.cells := by
      rintro _ ⟨r', hr', rfl⟩
      exact hU₁ r' (hJmarks r' hr')
    have hJ₂ : K₂ ∘ θ₂ '' J ⊆ cs.cells := by
      rintro _ ⟨r', hr', rfl⟩
      exact hU₂ r' (hJmarks r' hr')
    have hrJ : r ∈ J := ⟨hk1, hk2⟩
    obtain ⟨j₁, hj₁⟩ := cs.exists_subset_range_cell
      (isPreconnected_Ioo.image _ (hK₁'.1 0).continuous.continuousOn) ⟨_, r, hrJ, rfl⟩ hJ₁
    obtain ⟨j₂, hj₂⟩ := cs.exists_subset_range_cell
      (isPreconnected_Ioo.image _ (hK₂'.1 0).continuous.continuousOn) ⟨_, r, hrJ, rfl⟩ hJ₂
    -- a common point near the left end
    have hδL : δ / 2 < 1 / L := by
      have : 1 / (4 * L) < 1 / L := by
        rw [div_lt_div_iff₀ (by positivity) hL0]
        linarith
      linarith
    have hpJ : (k : ℝ) / L + δ / 2 ∈ J := by
      refine ⟨by linarith, ?_⟩
      rw [add_div]
      linarith
    have hp : K₁ (θ₁ (k / L + δ / 2)) = K₂ (θ₂ (k / L + δ / 2)) :=
      hagree k (δ / 2) (by rw [abs_of_pos (by positivity)]; linarith)
    have hp₂ : K₁ (θ₁ (k / L + δ / 2)) ∈ range (cs.cell j₂) := by
      rw [hp]
      exact hj₂ ⟨_, hpJ, rfl⟩
    have hjj : j₁ = j₂ := cs.eq_of_mem_range_cell (hj₁ ⟨_, hpJ, rfl⟩) hp₂
    subst hjj
    exact cs.cellRetract_zero_eq (hj₁ ⟨r, hrJ, rfl⟩) (hj₂ ⟨r, hrJ, rfl⟩)

end Skein.Fibred
