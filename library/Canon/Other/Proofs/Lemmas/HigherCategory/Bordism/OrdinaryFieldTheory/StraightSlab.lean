import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.ElementFamily
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.StraightExistence

/-!
# Elements cut out by straight embeddings

An element at `⦋1⦌` is a straight slab of a bordism when it is the continued image of a straight
embedding between its outer third points. Every bordism has one over every short enough pair of
intervals about any two times, and its two ends are then the thickenings of the embedded ends.

## Main definitions

* `Canon.Bordism.IsStraightSlab`;
* `Canon.Bordism.thirdsGrid`: two intervals with given outer third points.

## Main results

* `Canon.Bordism.IsStraightSlab.isEmbeddedBordism`;
* `Canon.Bordism.exists_isStraightSlab`.
-/

open CategoryTheory Simplicial Opposite Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Canon.Bordism

variable {d : ℕ} {M N : ClosedManifold d}

/-- The element `v` is the continued image of a straight embedding of `W` between its outer third
points, with ends parametrised by `a` and `b`. -/
def IsStraightSlab {k₁ : Fin 1 → ℕ} (v : BordismFamilyOfDim (d + 1) 1 1 k₁ 0)
    (W : UnorientedBordism M N) (a : M.carrier → ℕ → ℝ) (b : N.carrier → ℕ → ℝ) : Prop :=
  let I := v.intervals 0
  let s : TopologicalSimplex 0 := stdSimplex.vertex 0
  let c₀ := (2 * I.lo 0 s + I.hi 0 s) / 3
  let c₁ := (I.lo (Fin.last (k₁ 0)) s + 2 * I.hi (Fin.last (k₁ 0)) s) / 3
  ∃ (η : ℝ) (ι : W.carrier → (ℕ → ℝ) × ℝ)
    (h : IsElementData W v.intervals (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ c₀) (fun _ ↦ c₁) η
      (fun _ ↦ ι)),
    IsStraight W a b c₀ c₁ η ι ∧ elementFamily h = v

/-- A straight slab is an embedded bordism. -/
theorem IsStraightSlab.isEmbeddedBordism {k₁ : Fin 1 → ℕ}
    {v : BordismFamilyOfDim (d + 1) 1 1 k₁ 0} {W : UnorientedBordism M N}
    {a : M.carrier → ℕ → ℝ} {b : N.carrier → ℕ → ℝ} (h : IsStraightSlab v W a b) :
    IsEmbeddedBordism v W a b := by
  obtain ⟨η, ι, he, hst, hv⟩ := h
  have := isEmbeddedBordism_elementFamily he hst.exists_isSmoothEmbedding rfl rfl
  rwa [hv] at this

/-- The interval `[c₀ - u, c₀ + 2u]` followed by copies of `[c₁ - 2u, c₁ + u]`; the outer third
points are `c₀` and, when there is more than one interval, `c₁`. -/
def thirdsGrid {c₀ c₁ u : ℝ} (hc : c₀ + 2 * u ≤ c₁ - 2 * u) (hu : 0 < u) (k : Fin 1 → ℕ)
    (l : ℕ) : IntervalGrid k l := fun _ ↦
  { lo := fun j _ ↦ if (j : ℕ) = 0 then c₀ - u else c₁ - 2 * u
    hi := fun j _ ↦ if (j : ℕ) = 0 then c₀ + 2 * u else c₁ + u
    continuous_lo := fun _ ↦ continuous_const
    continuous_hi := fun _ ↦ continuous_const
    lo_lt_hi := fun j _ ↦ by split_ifs <;> linarith
    monotone_lo := fun _ i j hij ↦ by
      have : (i : ℕ) ≤ j := hij
      dsimp only
      split_ifs <;> first | linarith | omega
    monotone_hi := fun _ i j hij ↦ by
      have : (i : ℕ) ≤ j := hij
      dsimp only
      split_ifs <;> first | linarith | omega }

/-- Over short enough intervals about two times every bordism has a straight slab; at an index of
the first or of the last interval its restrictions are thickenings of the embedded ends. -/
theorem exists_isStraightSlab (W : UnorientedBordism M N) {a : M.carrier → ℕ → ℝ}
    {b : N.carrier → ℕ → ℝ}
    (ha : ∃ R : ℕ, (∀ x j, R ≤ j → a x j = 0) ∧
      _root_.Manifold.IsSmoothEmbedding (𝓡 d) 𝓘(ℝ, Fin R → ℝ) ∞ fun x (j : Fin R) ↦ a x j)
    (hb : ∃ R : ℕ, (∀ x j, R ≤ j → b x j = 0) ∧
      _root_.Manifold.IsSmoothEmbedding (𝓡 d) 𝓘(ℝ, Fin R → ℝ) ∞ fun x (j : Fin R) ↦ b x j)
    {c₀ c₁ : ℝ} (hc : c₀ < c₁) :
    ∃ η > 0, ∀ (u : ℝ) (hu : 0 < u), u ≤ η → ∀ hgap : c₀ + 2 * u ≤ c₁ - 2 * u,
      ∀ (k : Fin 1 → ℕ), k 0 ≠ 0 →
      ∃ v : BordismFamilyOfDim (d + 1) 1 1 k (SimplexCategory.mk 0).len,
        IsStraightSlab v W a b ∧ v.intervals = thirdsGrid hgap hu k 0 ∧
        (∀ {k' : Fin 1 → ℕ} (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : ⦋0⦌ ⟶ ⦋0⦌),
          (g 0 (Fin.last (k' 0)) : ℕ) = 0 → IsThickening (v.reindex some g f) M a) ∧
        ∀ {k' : Fin 1 → ℕ} (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : ⦋0⦌ ⟶ ⦋0⦌),
          (g 0 0 : ℕ) ≠ 0 → IsThickening (v.reindex some g f) N b := by
  obtain ⟨η, ι, hst⟩ := exists_isStraight W ha hb hc
  have hη := hst.pos
  have hsep := hst.separated
  obtain ⟨R, hR⟩ := hst.exists_immersed
  refine ⟨η / 4, by linarith, fun u hu hle hgap k hk ↦ ?_⟩
  set I : IntervalGrid k 0 := thirdsGrid hgap hu k 0
  have hdata : IsElementData W I (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ c₀) (fun _ ↦ c₁) η
      (fun _ ↦ ι) :=
    .of_intervals (isSimplexFamily_const hR) continuous_const continuous_const
      (fun _ ↦ hst.toIsProductEnded) fun s j ↦ by
        simp only [I, thirdsGrid]
        split_ifs
        · exact .inl (by linarith)
        · exact .inr (by linarith)
  refine ⟨elementFamily hdata, ?_, rfl, fun {k'} g f hg ↦ ?_, fun {k'} g f hg ↦ ?_⟩
  · have h0 : (2 * (I 0).lo 0 (stdSimplex.vertex 0) + (I 0).hi 0 (stdSimplex.vertex 0)) / 3 =
        c₀ := by
      simp only [I, thirdsGrid, Fin.val_zero, if_true]
      ring
    have h1 : ((I 0).lo (Fin.last (k 0)) (stdSimplex.vertex 0) +
        2 * (I 0).hi (Fin.last (k 0)) (stdSimplex.vertex 0)) / 3 = c₁ := by
      simp only [I, thirdsGrid, Fin.val_last, if_neg hk]
      ring
    simp only [IsStraightSlab, elementFamily_intervals, h0, h1]
    exact ⟨η, ι, hdata, hst, rfl⟩
  · rw [elementFamily_reindex hdata g f, elementFamily_eq_thickening_in _ fun s ↦ by
      simp only [IntervalGrid.reindex, IntervalFamily.reindex, comp_apply, I, thirdsGrid, hg,
        if_true]
      linarith]
    exact isThickening_thickeningFamily _ _ (stdSimplex.vertex 0) ha
  · rw [elementFamily_reindex hdata g f, elementFamily_eq_thickening_out _ fun s ↦ by
      simp only [IntervalGrid.reindex, IntervalFamily.reindex, comp_apply, I, thirdsGrid,
        if_neg hg]
      linarith]
    exact isThickening_thickeningFamily _ _ (stdSimplex.vertex 0) hb

end Canon.Bordism
