/-
Regular cells of a manifold with Seifert blocks from cells of its compact pants part.
-/
import Canon.Lemmas.Manifold3.SeifertBlocks.Cells.GridCells
import Canon.Lemmas.Topology.RegularCells.Extend

/-!
# Capping the cells of the pants part

Cells of the pants part whose open cells on the boundary tori are those of the grids, together
with two discs and two balls in each solid torus, are regular cells of the manifold.

* `Manifold3.SeifertBlocks.cappedCells`: the regular cells.
* `Manifold3.SeifertBlocks.below_disc_of_meridians`,
  `Manifold3.SeifertBlocks.below_ball_of_bands`, `Manifold3.SeifertBlocks.below_disc_ball`: cells in
  the boundaries of the discs and balls.
-/

open Metric Set Real
open scoped Manifold ContDiff
open Gauge.SeifertTorsion (Cap nodeRep capIndex meridians bands)

noncomputable section

namespace Manifold3.SeifertBlocks

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : SeifertBlocks o α β a b) (hβ : ∀ i, 0 < β i) (h : ℕ)

/-- The dimensions of the discs and balls. -/
abbrev capDim : Cap ⊕ Cap → ℕ := Sum.elim (fun _ => 2) fun _ => 3

/-- The cubes of the discs and balls. -/
def capCell : ∀ c : Cap ⊕ Cap, (Fin (capDim c) → ℝ) → M
  | .inl c => B.discCell hβ h c
  | .inr c => B.ballCell hβ h c

variable {h}

/-- A point of an open disc or ball: its values of `t` lie in the half turn after that of the
cell, at the start exactly for a disc. -/
theorem exists_of_mem_image_capCell {c : Cap ⊕ Cap} {x : M}
    (hx : x ∈ B.capCell hβ h c '' ball 0 1) :
    ∃ (t : ℝ) (w : ℂ), ‖w‖ < 1 ∧ B.capShear hβ h (Sum.elim id id c).1 (t, w) = x ∧
      (capIndex (Sum.elim id id c).2 : ℝ) * π ≤ t ∧
          t < ((capIndex (Sum.elim id id c).2 : ℝ) + 1) * π ∧
      (t = (capIndex (Sum.elim id id c).2 : ℝ) * π ↔ c.isLeft) := by
  rcases c with c | c
  · replace hx := (B.image_discCell_ball hβ (h := h) c).subset hx
    obtain ⟨⟨t, w⟩, ⟨(rfl : t = _), hw⟩, rfl⟩ := hx
    exact ⟨_, w, mem_ball_zero_iff.1 hw, rfl, le_rfl, by simp [add_mul, pi_pos], by simp⟩
  · replace hx := (B.image_ballCell_ball hβ (h := h) c).subset hx
    obtain ⟨⟨t, w⟩, ⟨⟨h1, h2⟩, hw⟩, rfl⟩ := hx
    exact ⟨t, w, mem_ball_zero_iff.1 hw, rfl, h1.le, h2, by simpa using h1.ne'⟩

variable {n : ℕ} {mid : Fin (n + 1)} {C : Type*} {dim : C → ℕ}
  {cell : ∀ c, (Fin (dim c) → ℝ) → M}
  (hpants : Topology.IsCellPartition (B.pants '' (univ ×ˢ holedPants)) dim cell)
  (grid : Fin 3 → Bool → Bool → Fin (n + 1) → Fin (n + 1) → C)
  (hdim : ∀ i f g j y, dim (grid i f g j y) = f.toNat + g.toNat)
  (hgrid : ∀ i f g j y, cell (grid i f g j y) '' ball 0 1 =
    B.openGridCell (n + 1) i f g (nodeRep j, ((y : ℕ) : ℤ)))
  (hmid : 2 * (mid : ℕ) = n + 1) (hw : ∀ i, (B.endSlope hβ i).width ≤ ((mid : ℕ) : ℤ))

/-- The regular cells: those of the pants part, the discs and the balls. -/
def cappedCells : Topology.RegularCells M (C ⊕ (Cap ⊕ Cap)) :=
  hpants.extend (cell' := B.capCell hβ (mid : ℕ))
    (fun c => by
      rcases c with c | c
      · exact (B.continuous_discCell hβ hw c).continuousOn
      · exact (B.continuous_ballCell hβ hw c).continuousOn)
    (fun c => by
      rcases c with c | c
      · exact B.injOn_discCell hβ hw c
      · exact B.injOn_ballCell hβ hw c)
    (fun c v hv => by
      obtain ⟨t, w, hw1, he, -⟩ := B.exists_of_mem_image_capCell hβ (mem_image_of_mem _ hv)
      rintro ⟨⟨φ, z⟩, ⟨-, hz⟩, hφ⟩
      exact B.capShear_ne_pants hβ _ t φ hw1 hz (he.trans hφ.symm))
    (fun x hx => by
      rcases B.exists_eq_pants_or_capShear hβ hw x with ⟨φ, z, hz, rfl⟩ | ⟨i, t, w, hw1, rfl⟩
      · exact absurd ⟨(φ, z), ⟨mem_univ _, hz⟩, rfl⟩ hx
      have key : ∀ c₁ c₂ : Cap ⊕ Cap,
          B.capShear hβ (mid : ℕ) i (t, w) ∈ B.capCell hβ (mid : ℕ) c₁ '' ball 0 1 →
          B.capShear hβ (mid : ℕ) i (t, w) ∈ B.capCell hβ (mid : ℕ) c₂ '' ball 0 1 → c₁ = c₂ := by
        intro c₁ c₂ h₁ h₂
        obtain ⟨t₁, w₁, n₁, e₁, a₁, b₁, d₁⟩ := B.exists_of_mem_image_capCell hβ h₁
        obtain ⟨t₂, w₂, n₂, e₂, a₂, b₂, d₂⟩ := B.exists_of_mem_image_capCell hβ h₂
        obtain ⟨hi, -, k, hk⟩ :=
          (B.capShear_eq_iff hβ hw (p := (t₁, w₁)) (q := (t₂, w₂)) n₁.le n₂.le).1
            (e₁.trans e₂.symm)
        simp only at hk
        have hc : ∀ d : Cap ⊕ Cap, (capIndex (Sum.elim id id d).2 : ℝ) ∈ Icc (0 : ℝ) 1 := by
          intro d
          cases (Sum.elim id id d).2 <;> simp [capIndex]
        obtain ⟨l₁, u₁⟩ := hc c₁
        obtain ⟨l₂, u₂⟩ := hc c₂
        obtain rfl : k = 0 := by
          have : |(k : ℝ)| < 1 := abs_lt.2 ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
          exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
        obtain rfl : t₁ = t₂ := by push_cast at hk; linarith
        have hb : (Sum.elim id id c₁).2 = (Sum.elim id id c₂).2 := by
          cases h : (Sum.elim id id c₁).2 <;> cases h' : (Sum.elim id id c₂).2 <;>
            simp [capIndex, h, h'] at a₁ b₁ a₂ b₂ ⊢ <;> linarith
        rw [hb] at d₁
        rcases c₁ with ⟨i₁, q₁⟩ | ⟨i₁, q₁⟩ <;> rcases c₂ with ⟨i₂, q₂⟩ | ⟨i₂, q₂⟩ <;>
          simp only [Sum.elim_inl, Sum.elim_inr, id, Sum.isLeft_inl, Sum.isLeft_inr,
            Bool.false_eq_true, iff_true, iff_false] at d₁ d₂ hi hb <;>
          first
          | exact congrArg Sum.inl (Prod.ext hi hb)
          | exact congrArg Sum.inr (Prod.ext hi hb)
          | exact absurd d₁ d₂
          | exact absurd d₂ d₁
      obtain ⟨b, hb | hb⟩ := B.exists_mem_image_ball hβ hw i t hw1
      · exact ⟨.inl (i, b), hb, fun c' hc' => key _ _ hc' hb⟩
      · exact ⟨.inr (i, b), hb, fun c' hc' => key _ _ hc' hb⟩)
    (fun c v hv => by
      have hband : ∀ (i : Fin 3) (k l : ℤ) (m : ℕ) (S : Set M) (y : M), 3 ≤ m ∨ (m = 2 ∧ k = l) →
          y ∈ B.gridPoint (n + 1) i '' {x | 0 ≤ (B.endSlope hβ i).height (mid : ℕ) k x ∧
            (B.endSlope hβ i).height (mid : ℕ) l x ≤ 0} →
          B.gridPoint (n + 1) i '' {x | 0 ≤ (B.endSlope hβ i).height (mid : ℕ) k x ∧
            (B.endSlope hβ i).height (mid : ℕ) l x ≤ 0} ⊆ S →
          ∃ f : C ⊕ (Cap ⊕ Cap), Sum.elim dim capDim f < m ∧
            y ∈ Topology.extendCell cell (B.capCell hβ (mid : ℕ)) f '' ball 0 1 ∧
            Topology.extendCell cell (B.capCell hβ (mid : ℕ)) f '' ball 0 1 ⊆ S := by
        intro i k l m S y hm hy hS
        obtain ⟨f, g, j, z, h1, h2, h3⟩ := B.exists_openGridCell_subset_band hβ i k l hy
        refine ⟨.inl (grid i f g j z), ?_, ?_, ?_⟩
        · show dim (grid i f g j z) < m
          rw [hdim]
          rcases hm with hm | ⟨rfl, hkl⟩
          · cases f <;> cases g <;> simp <;> omega
          · exact h3 hkl
        · show y ∈ cell (grid i f g j z) '' ball 0 1
          rwa [hgrid]
        · show cell (grid i f g j z) '' ball 0 1 ⊆ S
          rw [hgrid]
          exact h2.trans hS
      rcases c with ⟨i, b⟩ | ⟨i, b⟩
      · refine hband i (capIndex b) (capIndex b) 2 _ _ (Or.inr ⟨rfl, rfl⟩) ?_ ?_
        · have hv' : B.discCell hβ (mid : ℕ) (i, b) v ∈
            B.discCell hβ (mid : ℕ) (i, b) '' sphere 0 1 :=
            mem_image_of_mem _ hv
          rw [B.image_discCell_sphere hβ hw, hmid] at hv'
          exact image_mono (fun x (hx : _ = (0 : ℝ)) => show _ ∧ _ from ⟨hx.ge, hx.le⟩) hv'
        · show _ ⊆ B.discCell hβ (mid : ℕ) (i, b) '' sphere 0 1
          rw [B.image_discCell_sphere hβ hw, hmid]
          exact image_mono fun x hx => le_antisymm hx.2 hx.1
      · have hv' : B.ballCell hβ (mid : ℕ) (i, b) v ∈
          B.ballCell hβ (mid : ℕ) (i, b) '' sphere 0 1 :=
          mem_image_of_mem _ hv
        have hsub := B.image_ballCell_sphere hβ hw (i, b)
        rw [hsub, hmid] at hv'
        have hnext : B.capShear hβ (mid : ℕ) i '' ({((capIndex b : ℝ) + 1) * π} ×ˢ ball (0 : ℂ) 1) =
            B.discCell hβ (mid : ℕ) (i, !b) '' ball 0 1 := by
          rw [B.image_discCell_ball hβ]
          simp only [singleton_prod, image_image]
          refine image_congr fun w _ => ?_
          cases b
          · simp [capIndex]
          · simp only [capIndex, cond_true, Bool.not_true, cond_false, Int.cast_one, Int.cast_zero,
              zero_mul]
            rw [show ((1 : ℝ) + 1) * π = 0 + ((1 : ℤ) : ℝ) * (2 * π) by push_cast; ring,
              B.capShear_add_int hβ (by omega)]
        show ∃ f, _ ∧ B.ballCell hβ (mid : ℕ) (i, b) v ∈ _ ∧
          _ ⊆ B.ballCell hβ (mid : ℕ) (i, b) '' sphere 0 1
        rcases hv' with (hv' | hv') | hv'
        · refine ⟨.inr (.inl (i, b)), show 2 < 3 by norm_num, ?_, ?_⟩
          · show _ ∈ B.discCell hβ (mid : ℕ) (i, b) '' ball 0 1
            rwa [B.image_discCell_ball hβ]
          · show B.discCell hβ (mid : ℕ) (i, b) '' ball 0 1 ⊆ _
            rw [B.image_discCell_ball hβ, hsub]
            exact subset_union_left.trans subset_union_left
        · refine ⟨.inr (.inl (i, !b)), show 2 < 3 by norm_num, ?_, ?_⟩
          · show _ ∈ B.discCell hβ (mid : ℕ) (i, !b) '' ball 0 1
            rwa [← hnext]
          · show B.discCell hβ (mid : ℕ) (i, !b) '' ball 0 1 ⊆ _
            rw [← hnext, hsub]
            exact subset_union_right.trans subset_union_left
        · refine hband i (capIndex b) (capIndex b + 1) 3 _ _ (Or.inl le_rfl) hv' ?_
          rw [hsub, hmid]
          exact subset_union_right)

/-- The cells in the chain of a meridian are below its disc. -/
theorem below_disc_of_meridians (i : Fin 3) (j y : Fin (n + 1)) (c : Cap) :
    (meridians (B.endSlope hβ) (1 : Fin 3 → ℤ) mid (Sum.inl (Sum.inl (i, j), y)) c ≠ 0 →
      (B.cappedCells hβ hpants grid hdim hgrid hmid hw).Below (.inl (grid i true false j y))
        (.inr (.inl c))) ∧
    (meridians (B.endSlope hβ) (1 : Fin 3 → ℤ) mid (Sum.inr ((i, j), y)) c ≠ 0 →
      (B.cappedCells hβ hpants grid hdim hgrid hmid hw).Below (.inl (grid i false true j y))
        (.inr (.inl c))) := by
  obtain ⟨h1, h2⟩ := B.openGridCell_subset_discCell hβ hmid hw i j y c
  exact ⟨fun hne => (hgrid i true false j y).trans_subset (h1 hne),
    fun hne => (hgrid i false true j y).trans_subset (h2 hne)⟩

/-- The squares in the chain of a band are below its ball. -/
theorem below_ball_of_bands (i : Fin 3) (j y : Fin (n + 1)) (c : Cap)
    (hne : bands (B.endSlope hβ) (1 : Fin 3 → ℤ) mid (Sum.inr (Sum.inl (i, j), y)) c ≠ 0) :
    (B.cappedCells hβ hpants grid hdim hgrid hmid hw).Below (.inl (grid i true true j y))
      (.inr (.inr c)) :=
  (hgrid i true true j y).trans_subset (B.openGridCell_subset_ballCell hβ hmid hw i j y c hne)

/-- Both discs of a solid torus are below both of its balls. -/
theorem below_disc_ball (i : Fin 3) (d e : Bool) :
    (B.cappedCells hβ hpants grid hdim hgrid hmid hw).Below (.inr (.inl (i, d)))
      (.inr (.inr (i, e))) := by
  show B.discCell hβ (mid : ℕ) (i, d) '' ball 0 1 ⊆ B.ballCell hβ (mid : ℕ) (i, e) '' sphere 0 1
  rw [B.image_discCell_ball hβ, B.image_ballCell_sphere hβ hw]
  cases d <;> cases e
  · exact subset_union_left.trans subset_union_left
  · refine subset_trans ?_ (subset_union_right.trans subset_union_left)
    simp only [singleton_prod, image_image]
    refine (image_congr fun w _ => ?_).subset
    simp only [capIndex, cond_true, cond_false, Int.cast_one, Int.cast_zero, zero_mul]
    rw [show ((1 : ℝ) + 1) * π = 0 + ((1 : ℤ) : ℝ) * (2 * π) by push_cast; ring,
      B.capShear_add_int hβ (by omega)]
  · refine subset_trans ?_ (subset_union_right.trans subset_union_left)
    simp [capIndex]
  · exact subset_union_left.trans subset_union_left

end Manifold3.SeifertBlocks
