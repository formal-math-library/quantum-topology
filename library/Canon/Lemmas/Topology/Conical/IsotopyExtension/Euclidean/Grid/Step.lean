/-
One more cell of the grid.
-/
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Euclidean.Grid.CellIsotopy

/-!
# One more cell

If short isotopies have grid solutions near some cells and short extension over balls holds for
the normal coordinates of a further cell, whose proper faces are among the cells, then they have
grid solutions near the cells and the further one.

## Main results

* `Topology.EuclideanFactor.GridExtendable.insert`.
-/

open Set Filter

noncomputable section

namespace Topology

open PartialFamily CubicalGrid EuclideanFactor

variable {Y : ConicallySmoothStratifiedSpace}

namespace EuclideanFactor

variable {m : ℕ} {P : EuclideanFactor (Fin m → ℝ) Y}

/-- The points deep inside a cell. -/
def cellCore (a : ℝ) (z : Fin m → ℤ) (g : ℝ) : Set (Fin m → ℝ) :=
  {x | ∀ i, |x i - a * z i| < if Odd (z i) then a - g else g}

theorem cellCore_subset_box {a g r : ℝ} {z : Fin m → ℤ} (hg : 0 ≤ g) (hgr : g ≤ r) :
    cellCore a z g ⊆ box a z r := fun x hx i => by
  refine (hx i).trans_le ?_
  rcases Int.even_or_odd (z i) with hi | hi
  · rw [halfWidth_even hi, if_neg (Int.not_odd_iff_even.2 hi)]
    linarith
  · rw [halfWidth_odd hi, if_pos hi]
    linarith

/-- The move which solves one cell for the isotopy left over by a flow; it stands still at the
parameters at which the isotopy stands still over the cell. -/
theorem exists_cellMove {z : Fin m → ℤ} {a r h₁ h' : ℝ} (hr : 0 < r) (hra : r ≤ a / 2)
    (hh : h₁ < h')
    (habs : (P.normalFactor (normalAxes z) (centre a z) (a - r / 2) h₁).AbsoluteExtension) :
    ∃ r' > 0, r' ≤ r / 8 ∧ ∀ ε₂ > 0, ∃ δ' > 0,
      ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] (H Φ : PartialFamily (ℝ × E) Y) (U K K₁ : Set E)
      (B : Set (Fin m → ℝ)) (S : Set (Fin m → ℤ)) (W : Set Y.carrier) (h ρ δ ε : ℝ),
      (∀ f, IsFace f z → f ≠ z → f ∈ S) → box a z (a / 2) ⊆ B → K₁ ⊆ U → IsCompact K →
        K ⊆ interior K₁ → P.IsShortIsotopy H U B ∅ h ρ δ → h ≤ h₁ →
        P.GridSolution H.clamp.mulTime Φ a B S (Icc (0 : ℝ) 1 ×ˢ K₁) W r ε →
        W ⊆ P.domain ∩ P.height ⁻¹' Iio h₁ → 0 < ε → ε ≤ r / 16 → 0 < δ → δ ≤ r / 16 →
        δ + ε ≤ δ' →
        ∃ Ψ : PartialFamily E Y, Ψ.IsMove ∧
          (∀ e, H.TrivialAt e ∨ P.IsStill H a B z e → ∀ y, Ψ.fn (e, y) = y) ∧
          (∀ e y, y ∉ P.over (cellCore a z (3 * r / 8)) ∩ P.height ⁻¹' Iio h' →
            Ψ.fn (e, y) = y) ∧
          (∀ e, ∀ y ∈ P.domain, ∀ i,
            Close a (3 * r / 8) ε₂ (P.coord y i) (P.coord (Ψ.fn (e, y)) i)) ∧
          ∀ e ∈ K, ∀ y ∈ P.over (box a z r'),
            Φ.fn ((1, e), Ψ.fn (e, y)) = H.fn ((1, e), y) := by
  have ha : 0 < a := by linarith
  obtain ⟨Λ, hΛ, habs⟩ := habs
  obtain ⟨η, hη, hηh, hηr⟩ : ∃ η > 0, η ≤ h' - h₁ ∧ η ≤ r / 8 :=
    ⟨min (h' - h₁) (r / 8), lt_min (by linarith) (by linarith), min_le_left _ _, min_le_right _ _⟩
  have hr' : r / (8 * Λ) ≤ r / 8 := div_le_div_of_nonneg_left hr.le (by norm_num) (by linarith)
  refine ⟨r / (8 * Λ), by positivity, hr', fun ε₂ hε₂ => ?_⟩
  obtain ⟨δ', hδ', hsol⟩ := habs (normalCoord (normalAxes z) (centre a z)) (r / 4) 0 η ε₂
    (by linarith) hη hε₂
  refine ⟨δ', hδ', fun E _ _ _ H Φ U K K₁ B S W h ρ δ ε hfaces hzB hK₁U hK hKK₁ hs hh₁ hΦ hW hε
      hεr hδ hδr hδε => ?_⟩
  obtain ⟨G, hG, hGtriv, hGR⟩ := P.exists_cellIsotopy hr hra hfaces hzB hK₁U hs hh₁ hΦ hW hε hεr
    hδ hδr
  obtain ⟨Ψ, hΨ, hΨε⟩ := hsol E G (interior K₁) K isOpen_interior hK hKK₁
    (IsShortIsotopy.mono _ hG subset_rfl subset_rfl subset_rfl le_rfl le_rfl hδε)
  set Q := P.normalFactor (normalAxes z) (centre a z) (a - r / 2) h₁
  set V := Q.over (Metric.ball (normalCoord (normalAxes z) (centre a z)) (r / 4)) ∩
    Q.height ⁻¹' Iio η
  have hsupp : V ⊆ P.over (cellCore a z (3 * r / 8)) ∩ P.height ⁻¹' Iio h' := by
    rintro y ⟨⟨hy, hy'⟩, hh'⟩
    obtain ⟨h1, h2⟩ := max_lt_iff.1 (show max (P.height y - h₁)
      (tangentDist (normalAxes z) (centre a z) (P.coord y) - (a - r / 2)) < η from hh')
    refine ⟨⟨hy, fun i => ?_⟩, show P.height y < h' by linarith⟩
    split_ifs with hi
    · exact (abs_le_tangentDist (c := centre a z) _
        fun h => Int.not_even_iff_odd.2 hi (mem_normalAxes.1 h)).trans_lt (by linarith)
    · exact (abs_lt_of_mem_normalWindow hy' (Int.not_odd_iff_even.1 hi)).trans_le (by linarith)
  refine ⟨Ψ, hΨ.isMove, fun e he => hΨ.trivial e (hGtriv e he),
    fun e y hy => hΨ.eq_self (e, y) fun h => hy (hsupp h.2), fun e y hy i => ?_,
    fun e he y hy => ?_⟩
  · by_cases hyV : y ∈ V
    · have hw : Ψ.fn (e, y) ∈ V :=
        ((hΨ.isMove.mk_fn_mem_iff hΨ.eq_self (e, y)).2 ⟨trivial, hyV⟩).2
      have h1 := (hsupp hyV).1.2 i
      have h2 := (hsupp hw).1.2 i
      rcases Int.even_or_odd (z i) with hi | hi
      · obtain ⟨j, rfl⟩ := exists_orderEmbOfFin_eq (mem_normalAxes.2 hi)
        refine Or.inl ((le_of_eq (abs_sub_comm _ _)).trans_lt ?_)
        rw [← Real.dist_eq]
        exact (dist_le_pi_dist _ _ j).trans_lt (hΨε e y hy)
      · rw [if_pos hi] at h1 h2
        exact Or.inr ⟨z i, hi, h1.le, h2.le⟩
    · rw [show Ψ.fn (e, y) = y from hΨ.eq_self (e, y) fun h => hyV h.2]
      exact Close.refl hε₂ _
  · have hwin : normalCoord (normalAxes z) (P.coord y) ∈
        Metric.closedBall (normalCoord (normalAxes z) (centre a z)) (r / 4 / Λ) := by
      refine (dist_pi_le_iff (by positivity)).2 fun j => ?_
      have hi : Even (z ((normalAxes z).orderEmbOfFin rfl j)) :=
        mem_normalAxes.1 (Finset.orderEmbOfFin_mem _ rfl j)
      have := hy.2 ((normalAxes z).orderEmbOfFin rfl j)
      rw [halfWidth_even hi, zero_add] at this
      rw [Real.dist_eq]
      refine this.le.trans ?_
      rw [div_div]
      exact div_le_div_of_nonneg_left hr.le (by positivity) (by linarith)
    have hyX : y ∈ P.over (normalWindow a z (r / 4) ∩ box a z (r / 2)) :=
      ⟨hy.1, (Metric.mem_closedBall.1 hwin).trans_lt (div_lt_self (by linarith) hΛ),
        box_mono (by linarith) hy.2⟩
    have hex := (hΨ.exact_near (e, y) ⟨he, hy.1, hwin⟩).self_of_nhds
    rw [hex.2, hGR e (hKK₁ he) y hyX]
    exact hΦ.fn_leftOver_one hs (hK₁U (interior_subset (hKK₁ he)))
      (over_mono ((box_mono (by linarith)).trans hzB) hy)

/-- **One more cell.** -/
theorem GridExtendable.insert {a : ℝ} (ha : 0 < a) {B : Set (Fin m → ℝ)} {S : Set (Fin m → ℤ)}
    {z : Fin m → ℤ} (hS : P.GridExtendable a B S)
    (habs : ∀ t h, (P.normalFactor (normalAxes z) (centre a z) t h).AbsoluteExtension)
    (hfaces : ∀ f, IsFace f z → f ≠ z → f ∈ S) (hnew : ∀ f ∈ S, ¬IsFace z f)
    (hzB : box a z (a / 2) ⊆ B) : P.GridExtendable a B (Insert.insert z S) := by
  intro h h' hh'
  obtain ⟨h₁, hh₁, h₁h'⟩ : ∃ h₁, h < h₁ ∧ h₁ < h' := exists_between hh'
  obtain ⟨r, hr, hra, hS'⟩ := hS h h₁ hh₁
  obtain ⟨r', hr', hr'r, hcell⟩ := exists_cellMove hr hra h₁h' (habs (a - r / 2) h₁)
  refine ⟨r', hr', hr'r.trans (by linarith), fun ε hε => ?_⟩
  obtain ⟨ε₀, hε₀, hε₀ε, hε₀r⟩ : ∃ ε₀ > 0, ε₀ ≤ ε ∧ ε₀ ≤ r / 8 :=
    ⟨min ε (r / 8), lt_min hε (by linarith), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨δ', hδ', hcell⟩ := hcell (ε₀ / 2) (by linarith)
  obtain ⟨ε₁, hε₁, hε₁₀, hε₁δ⟩ : ∃ ε₁ > 0, ε₁ ≤ ε₀ / 2 ∧ ε₁ ≤ δ' / 2 :=
    ⟨min (ε₀ / 2) (δ' / 2), lt_min (by linarith) (by linarith), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨δS, hδS, hS'⟩ := hS' ε₁ hε₁
  obtain ⟨δ, hδ, hδS', hδ'', hδr⟩ : ∃ δ > 0, δ ≤ δS ∧ δ ≤ δ' / 2 ∧ δ ≤ r / 16 :=
    ⟨min δS (min (δ' / 2) (r / 16)), lt_min hδS (lt_min (by linarith) (by linarith)),
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨δ, hδ, fun E _ _ _ H U K hU hK hKU hs => ?_⟩
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨K₁, hK₁, hKK₁, hK₁U⟩ := exists_compact_between hK hU hKU
  obtain ⟨Φ, hΦ⟩ := hS' (ℝ × E) H.clamp.mulTime (univ ×ˢ U) (Icc (0 : ℝ) 1 ×ˢ K₁)
    (isOpen_univ.prod hU) (isCompact_Icc.prod hK₁) (prod_mono (subset_univ _) hK₁U)
    (IsShortIsotopy.mono _ hs subset_rfl subset_rfl subset_rfl le_rfl le_rfl hδS').clamp_mulTime
  -- the move of the new cell
  obtain ⟨Ψ, hΨm, hΨt, hΨs, hΨc, hΨe⟩ := hcell E H Φ U K K₁ B S _ h 1 δ ε₁ hfaces hzB hK₁U hK
    hKK₁ hs hh₁.le hΦ (fun y hy => ⟨hy.1.1, hy.2⟩) hε₁ (by linarith) hδ hδr (by linarith)
  -- away from the core of the new cell it stands still
  have haway : ∀ f, ¬IsFace z f → ∀ e, ∀ y ∈ P.over (box a f r'), Ψ.fn (e, y) = y :=
    fun f hf e y hy => hΨs e y fun h =>
      hf (isFace_of_mem ha (by linarith) (by linarith) h.1.2 hy.2)
  refine ⟨Ψ.trans (Φ.pullback (fun e => (1, e)) (contDiff_atTime 1)),
    hΨm.trans (hΦ.isMove.pullback _), fun e he y => ?_, fun e y hy => ?_, fun e y hy i => ?_,
    fun e f hf y hy => ?_, fun e he f hf hfB y hy => ?_⟩
  all_goals rw [fn_trans (hΨm.mem_source _), pullback_fn]
  · rw [hΨt e (Or.inl he)]
    exact hΦ.trivial (1, e) (fun _ y hy => he.clamp _ y hy) y
  · rw [hΨs e y fun h => hy ⟨over_mono ((cellCore_subset_box (by linarith)
      (by linarith)).trans hzB) h.1, h.2⟩]
    exact hΦ.eq_self _ y fun h => hy ⟨h.1, h₁h'.trans' h.2⟩
  · have hw : Ψ.fn (e, y) ∈ P.domain := (P.mem_domain_fn_iff hΨm
      (W := P.over (cellCore a z (3 * r / 8)) ∩ P.height ⁻¹' Iio h') (fun y hy => hy.1.1)
      hΨs e y).2 hy
    exact ((hΨc e y hy i).trans ha (hΦ.close _ _ hw i) (by linarith) hε₁ hr' (by linarith)
      (by linarith)).mono le_rfl (by linarith)
  · have hy' : Ψ.fn (e, y) = y :=
      Classical.byCases (fun h : IsFace z f => hΨt e (Or.inr (hf.of_isFace ha.le h)) y)
        fun h => haway f h e y hy
    rw [hy']
    exact hΦ.skip _ f (hf.clamp_mulTime 1) y (over_mono (box_mono (by linarith)) hy)
  · rcases hf with rfl | hf
    · exact hΨe e he y hy
    · rw [haway f (hnew f hf) e y hy, hΦ.exact_near (1, e)
        ⟨right_mem_Icc.2 zero_le_one, interior_subset (hKK₁ he)⟩ f hf hfB y
        (over_mono (box_mono (by linarith)) hy)]
      simp [PartialFamily.mulTime]

end EuclideanFactor

end Topology
