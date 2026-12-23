/-
Collared systems of cores over the plane triangle, and their general position by a cut-off shear.
-/
import Canon.Lemmas.QuantumTrace.Unique.CoreGeneric
import Canon.Lemmas.Skein.Wall.GermSlice

/-!
# General position of collared cores by a cut-off shear

The cores of the bands of a collared tangle over a smooth triangle are, in plane coordinates,
finitely many closed curves and arcs of `ℝ² × ℝ` (`Skein.IsCollaredCores`); the arcs run on
collar lines at constant heights near their ends.  For a generic small vector `w` the shadows
of these curves after the cut-off shear (`Skein.shearedShadow`) are immersed curves with
transverse double points and without triple points (`Skein.IsCollaredCores.exists_shear`):
where the shear is linear this is the genericity of the direction `(-w, 1)`, and in the zone
where it is cut off only the first parts of the collar lines are seen, which stay pairwise
disjoint and disjoint from everything else.
-/

open scoped Manifold ContDiff Topology
open Set Surface

noncomputable section

namespace Skein

/-- The period of a core: `1` for a closed core and `0` for an arc. -/
def corePeriod {n m : ℕ} : Fin n ⊕ Fin m → ℝ :=
  Sum.elim (fun _ => 1) fun _ => 0

/-- Two parameters of the cores are the same point of the tangle exactly when they are
parameters of one core and differ by an integer multiple of its period. -/
theorem sameParam_iff_corePeriod {n m : ℕ} (κ κ' : Fin n ⊕ Fin m) (τ τ' : ℝ) :
    KRel.SameParam κ κ' τ τ' ↔ κ = κ' ∧ ∃ z : ℤ, τ - τ' = z * corePeriod κ := by
  unfold KRel.SameParam
  refine and_congr_right fun _ => ?_
  rcases κ with i | j
  · simp only [corePeriod, Sum.elim_inl, mul_one, Sum.isLeft_inl, true_and]
    constructor
    · rintro (h | ⟨z, hz⟩)
      · exact ⟨0, by rw [h]; simp⟩
      · exact ⟨-z, by rw [hz]; push_cast; ring⟩
    · rintro ⟨z, hz⟩
      exact Or.inr ⟨-z, by push_cast; linarith⟩
  · simp only [corePeriod, Sum.elim_inr, mul_zero, Sum.isLeft_inr, Bool.false_eq_true,
      false_and, or_false, exists_const, sub_eq_zero]

/-- The curves `G κ` of `ℝ² × ℝ` (plane coordinates and height) are the cores of a collared
system of bands over the plane triangle: closed curves of period `1` over the open triangle,
and arcs which, for the parameters up to `δ` and from `1 - δ` on, run on collar lines of the
triangle at constant heights and speeds (beyond `[0, 1]` they leave the triangle along these
lines); the curves are regular and embedded, and different ends lie on different collar
lines. -/
structure IsCollaredCores {n m : ℕ}
    (G : Fin n ⊕ Fin m → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ)
    (k : Fin m → Bool → Fin 3) (t c h : Fin m → Bool → ℝ) (δ : ℝ) : Prop where
  contDiff : ∀ κ, ContDiff ℝ ∞ (G κ)
  periodic : ∀ i τ, G (Sum.inl i) (τ + 1) = G (Sum.inl i) τ
  deriv_loop : ∀ i τ, deriv (G (Sum.inl i)) τ ≠ 0
  deriv_arc : ∀ j, ∀ τ ∈ Ioo (0 : ℝ) 1, deriv (G (Sum.inr j)) τ ≠ 0
  loop_pos : ∀ i τ idx, 0 < planeToTriangle (G (Sum.inl i) τ).1 idx
  arc_pos : ∀ j, ∀ τ ∈ Icc δ (1 - δ), ∀ idx, 0 < planeToTriangle (G (Sum.inr j) τ).1 idx
  δ_pos : 0 < δ
  δ_le : δ ≤ 1 / 4
  c_pos : ∀ j b, 0 < c j b
  lt_t : ∀ j b, c j b * δ < t j b
  t_lt : ∀ j b, t j b < 1
  collar_false : ∀ j τ, τ ≤ δ →
    G (Sum.inr j) τ = (collarPlane (k j false) (t j false) (c j false * τ), h j false)
  collar_true : ∀ j τ, 1 - δ ≤ τ →
    G (Sum.inr j) τ = (collarPlane (k j true) (t j true) (c j true * (1 - τ)), h j true)
  ends_ne : ∀ j b j' b', k j b = k j' b' → t j b = t j' b' → j = j' ∧ b = b'
  injective : ∀ κ κ' τ τ', τ ∈ KRel.coreDom (n := n) (m := m) κ →
    τ' ∈ KRel.coreDom (n := n) (m := m) κ' → G κ τ = G κ' τ' →
    κ = κ' ∧ ∃ z : ℤ, τ - τ' = z * corePeriod κ

namespace IsCollaredCores

variable {n m : ℕ} {G : Fin n ⊕ Fin m → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
  {k : Fin m → Bool → Fin 3} {t c h : Fin m → Bool → ℝ} {δ : ℝ}

/-- The heights of the cores are bounded. -/
theorem exists_abs_height_le (hG : IsCollaredCores G k t c h δ) :
    ∃ Z : ℝ, 0 < Z ∧ ∀ κ τ, |(G κ τ).2| ≤ Z := by
  have hcont : ∀ κ, Continuous fun τ => |(G κ τ).2| := fun κ =>
    (continuous_snd.comp (hG.contDiff κ).continuous).abs
  have h1 : ∀ κ, ∃ C : ℝ, ∀ τ ∈ Icc (0 : ℝ) 1, |(G κ τ).2| ≤ C := fun κ => by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont κ).continuousOn
    exact ⟨C, fun τ hτ => by simpa using hC τ hτ⟩
  choose C hC using h1
  obtain ⟨M, hM⟩ := (Set.finite_range C).bddAbove
  have hZ : 0 < |M| + 1 := by positivity
  have hCZ : ∀ κ, C κ ≤ |M| + 1 := fun κ =>
    (hM (mem_range_self κ)).trans ((le_abs_self M).trans (by linarith))
  refine ⟨|M| + 1, hZ, fun κ τ => ?_⟩
  rcases κ with i | j
  · have hper : Function.Periodic (G (Sum.inl i)) 1 := hG.periodic i
    obtain ⟨y, hy, hxy⟩ := hper.exists_mem_Ico₀ one_pos τ
    rw [hxy]
    exact (hC _ y ⟨hy.1, hy.2.le⟩).trans (hCZ _)
  · have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hδ := hG.δ_pos
    rcases le_total τ 0 with hτ | hτ
    · have e1 := hG.collar_false j τ (by linarith)
      have e2 := hG.collar_false j 0 hδ.le
      have : (G (Sum.inr j) τ).2 = (G (Sum.inr j) 0).2 := by rw [e1, e2]
      rw [this]
      exact (hC _ 0 h0).trans (hCZ _)
    rcases le_total τ 1 with hτ1 | hτ1
    · exact (hC _ τ ⟨hτ, hτ1⟩).trans (hCZ _)
    · have e1 := hG.collar_true j τ (by linarith)
      have e2 := hG.collar_true j 1 (by linarith)
      have : (G (Sum.inr j) τ).2 = (G (Sum.inr j) 1).2 := by rw [e1, e2]
      rw [this]
      exact (hC _ 1 h1).trans (hCZ _)

/-- Away from the collars the shadows of the cores stay at a positive distance from the sides
of the triangle. -/
theorem exists_le_planeToTriangle (hG : IsCollaredCores G k t c h δ) :
    ∃ d₁ : ℝ, 0 < d₁ ∧ (∀ i τ idx, d₁ ≤ planeToTriangle (G (Sum.inl i) τ).1 idx) ∧
      ∀ j, ∀ τ ∈ Icc δ (1 - δ), ∀ idx, d₁ ≤ planeToTriangle (G (Sum.inr j) τ).1 idx := by
  have hcont : ∀ κ idx, Continuous fun τ => planeToTriangle (G κ τ).1 idx := fun κ idx =>
    (continuous_apply idx).comp (continuous_planeToTriangle.comp
      (continuous_fst.comp (hG.contDiff κ).continuous))
  have h1 : ∀ p : Fin n × Fin 3, ∃ d : ℝ, 0 < d ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, d ≤ planeToTriangle (G (Sum.inl p.1) τ).1 p.2 := fun p =>
    KRel.exists_pos_forall_le_of_isCompact isCompact_Icc (hcont _ _).continuousOn
      fun τ _ => hG.loop_pos p.1 τ p.2
  have h2 : ∀ p : Fin m × Fin 3, ∃ d : ℝ, 0 < d ∧
      ∀ τ ∈ Icc δ (1 - δ), d ≤ planeToTriangle (G (Sum.inr p.1) τ).1 p.2 := fun p =>
    KRel.exists_pos_forall_le_of_isCompact isCompact_Icc (hcont _ _).continuousOn
      fun τ hτ => hG.arc_pos p.1 τ hτ p.2
  choose dl hdl hdl' using h1
  choose da hda hda' using h2
  obtain ⟨d₁, hd₁, hle⟩ := NormalBand.exists_pos_forall_le (Sum.elim dl da) (by
    rintro (p | p)
    · exact hdl p
    · exact hda p)
  refine ⟨d₁, hd₁, fun i τ idx => ?_, fun j τ hτ idx => ?_⟩
  · have hper : Function.Periodic (G (Sum.inl i)) 1 := hG.periodic i
    obtain ⟨y, hy, hxy⟩ := hper.exists_mem_Ico₀ one_pos τ
    rw [hxy]
    exact (hle (Sum.inl (i, idx))).trans (hdl' (i, idx) y ⟨hy.1, hy.2.le⟩)
  · exact (hle (Sum.inr (j, idx))).trans (hda' (j, idx) τ hτ)

end IsCollaredCores

end Skein
