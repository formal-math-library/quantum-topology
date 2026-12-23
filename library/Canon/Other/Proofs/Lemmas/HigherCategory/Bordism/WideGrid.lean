import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.IsNormalCell
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.StraightenedFramed
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.VertexPaths

/-!
# Grids of wide bands

Straightening a vertex of framed bordisms at a level with at most two intervals in each direction
gives one over the unit cube whose outer bands are wider than a third; a vertex on such a grid is
joined to the same one cut by narrower bands.

## Main definitions

* `Canon.Bordism.IntervalGrid.IsWide`: grids on the unit cube with bands of a given width.

## Main results

* `Canon.Bordism.exists_isWide`: each vertex is joined to one on a wide grid.
* `Canon.Bordism.exists_intervals_eq_bandGrid`: the passage to the grid of bands.
-/

open CategoryTheory Opposite Set Simplicial
attribute [local instance] Canon.TopologicalSimplex.uniqueZero

namespace Canon.Bordism

variable {n : ℕ} {v : MultiSimplex n}

/-- A grid on the unit cube each of whose outer intervals contains the band of width `q` at its
end. -/
def IntervalGrid.IsWide {l : ℕ} {k : Fin n → ℕ} (q : ℝ) (I : IntervalGrid k l) : Prop :=
  ∀ i s, ((I i).lo 0 s = 0 ∧ (I i).hi (Fin.last _) s = 1) ∧
    q ≤ (I i).hi 0 s ∧ (I i).lo (Fin.last _) s ≤ 1 - q

namespace IntervalGrid.IsWide

variable {l : ℕ} {k : Fin n → ℕ} {q : ℝ} {I : IntervalGrid k l}

/-- The box of a wide grid is the unit cube. -/
theorem mem_box_iff (h : I.IsWide q) {x : (Fin n → ℝ) × TopologicalSimplex l} :
    x ∈ I.box ↔ ∀ i, x.1 i ∈ Ioo (0 : ℝ) 1 := by
  simp only [IntervalGrid.box, mem_ofPred_eq, (h _ _).1.1, (h _ _).1.2]

/-- A time in a band lies in an interval. -/
theorem exists_mem_Icc (h : I.IsWide q) {i : Fin n} {s : TopologicalSimplex l} {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (hb : t ≤ q ∨ 1 - q ≤ t) :
    ∃ j, t ∈ Icc ((I i).lo j s) ((I i).hi j s) := by
  obtain ⟨⟨h₀, h₁⟩, hhi, hlo⟩ := h i s
  rcases hb with hb | hb
  · exact ⟨0, h₀ ▸ ht.1.le, hb.trans hhi⟩
  · exact ⟨Fin.last _, hlo.trans hb, h₁.symm ▸ ht.2.le⟩

/-- With one interval in a direction every time in the unit interval lies in it. -/
theorem mem_Icc_of_eq_zero (h : I.IsWide q) {i : Fin n} (hk : k i = 0)
    {s : TopologicalSimplex l} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    t ∈ Icc ((I i).lo 0 s) ((I i).hi 0 s) := by
  obtain ⟨⟨h₀, h₁⟩, -⟩ := h i s
  have e : Fin.last (k i) = 0 := Fin.ext (by simpa using hk)
  rw [e] at h₁
  exact ⟨h₀ ▸ ht.1.le, h₁.symm ▸ ht.2.le⟩

end IntervalGrid.IsWide

/-- Each vertex with at most two intervals in each direction is joined to one on a grid with bands
wider than a third. -/
theorem exists_isWide (hv : ∀ i, (v i).len ≤ 1)
    (σ : StructuredFamily (framingStructure n) 1 (fun i ↦ (v i).len) ⦋0⦌) :
    ∃ τ : StructuredFamily (framingStructure n) 1 (fun i ↦ (v i).len) ⦋0⦌,
      SSet.π₀.mk (X := ((PBordFr n).level 1).obj (op v)) τ = SSet.π₀.mk σ ∧
      ∃ q, 1 / 3 < q ∧ q ≤ 1 / 2 ∧ τ.family.intervals.IsWide q := by
  let σ₁ := σ.constPath
  let I₁ := σ₁.family.intervals
  let Is : Fin 1 → IntervalGrid (fun i ↦ (v i).len) (SimplexCategory.mk 1).len := fun _ ↦ I₁
  let η := StructuredFamily.straightened Is (I₁.combine (IntervalGrid.common Is) edgeTime) id
    σ₁.family.part σ₁.family.isBordismFamily edgeTime (.const _ 0) (fun _ ↦ .const _ 0)
    (fun _ ↦ rfl) Subsingleton.pairwise σ₁.partFraming
  have hstart : η.endAt 1 = σ := StructuredFamily.endAt_one_eq fun s hs ↦
    StructuredFamily.sameMember_straightened_zero σ₁ (IntervalGrid.combine_eq_left _ _ hs)
      (fun _ _ ↦ Iff.rfl) (fun _ _ _ _ ↦ rfl) hs rfl fun _ ↦ rfl
  refine ⟨η.endAt 0, (π₀_mk_endAt η).symm.trans (congrArg _ hstart), ?_⟩
  have hgrid : ∀ i, ((η.endAt 0).family.intervals i).lo 0 default = 0 ∧
      ((η.endAt 0).family.intervals i).hi (Fin.last _) default = 1 ∧
      1 / 3 < ((η.endAt 0).family.intervals i).hi 0 default ∧
      ((η.endAt 0).family.intervals i).lo (Fin.last _) default < 2 / 3 := by
    intro i
    have hu : (edgeTime (TopologicalSimplex.map (SimplexCategory.δ 0 : ⦋0⦌ ⟶ ⦋1⦌) default) : ℝ)
        = 1 := Subtype.ext_iff.1 (edgeTime_δ_zero _)
    have e := IntervalGrid.combine_eq_right I₁ (IntervalGrid.common Is) hu i
    obtain ⟨hr, -, -⟩ := IntervalFamily.radius_spec (fun β ↦ Is β i)
      (TopologicalSimplex.map (SimplexCategory.δ 0 : ⦋0⦌ ⟶ ⦋1⦌) default)
    refine ⟨(e 0).1.trans ?_, (e _).2.trans ?_, lt_of_lt_of_eq ?_ (e 0).2.symm,
      lt_of_eq_of_lt (e _).1 ?_⟩
    all_goals simp only [IntervalGrid.common, IntervalFamily.common, OrderHom.id_coe, id_eq,
      if_true]
    · rcases (Nat.le_one_iff_eq_zero_or_eq_one.1 (hv i)) with h | h
      · rw [if_pos (Fin.ext (by simp [h]))]
        norm_num
      · rw [if_neg fun e ↦ by have := congrArg Fin.val e; simp at this; omega]
        simp only [h, Fin.val_zero]
        norm_num
        linarith
    · rcases (Nat.le_one_iff_eq_zero_or_eq_one.1 (hv i)) with h | h
      · rw [if_pos (Fin.ext (by simp [h]))]
        norm_num
      · rw [if_neg fun e ↦ by have := congrArg Fin.val e; simp at this; omega]
        simp only [h, Fin.val_last]
        norm_num
        linarith
  obtain ⟨q, hq, hq₂, hqi⟩ : ∃ q : ℝ, 1 / 3 < q ∧ q ≤ 1 / 2 ∧ ∀ i,
      q ≤ ((η.endAt 0).family.intervals i).hi 0 default ∧
      ((η.endAt 0).family.intervals i).lo (Fin.last _) default ≤ 1 - q := by
    have : ∀ᶠ q in nhdsWithin (1 / 3 : ℝ) (Ioi (1 / 3)), q ≤ 1 / 2 ∧ ∀ i,
        q ≤ ((η.endAt 0).family.intervals i).hi 0 default ∧
        ((η.endAt 0).family.intervals i).lo (Fin.last _) default ≤ 1 - q := by
      refine nhdsWithin_le_nhds (Filter.Eventually.and (eventually_le_nhds (by norm_num))
        (Filter.eventually_all.2 fun i ↦ Filter.Eventually.and
          (eventually_le_nhds (hgrid i).2.2.1) ?_))
      exact (eventually_le_nhds (show (1 / 3 : ℝ) <
        1 - ((η.endAt 0).family.intervals i).lo (Fin.last _) default by
          linarith [(hgrid i).2.2.2])).mono fun x hx ↦ by linarith
    obtain ⟨q, ⟨h₁, h₂⟩, hq⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨q, hq, h₁, h₂⟩
  exact ⟨q, hq, hq₂, fun i s ↦ by
    rw [Subsingleton.elim s default]
    exact ⟨⟨(hgrid i).1, (hgrid i).2.1⟩, hqi i⟩⟩

/-- A vertex on a wide grid is joined to one with the same family and framing on the grid of
bands. -/
theorem exists_intervals_eq_bandGrid {q : ℝ} (hq : 1 / 4 ≤ q) (hv : ∀ i, (v i).len ≤ 1)
    (σ : StructuredFamily (framingStructure n) 1 (fun i ↦ (v i).len) ⦋0⦌)
    (hσ : σ.family.intervals.IsWide q) :
    ∃ τ : StructuredFamily (framingStructure n) 1 (fun i ↦ (v i).len) ⦋0⦌,
      SSet.π₀.mk (X := ((PBordFr n).level 1).obj (op v)) τ = SSet.π₀.mk σ ∧
      τ.family.intervals = bandGrid _ 0 ∧
      ∃ h : τ.family.total = σ.family.total, ∀ p : τ.family.total,
        (τ.str : Framing τ.family.total).vec p =
          (σ.str : Framing σ.family.total).vec ⟨p.1, h ▸ p.2⟩ := by
  let σ₁ := σ.constPath
  let I₁ := σ₁.family.intervals
  let K : IntervalGrid (fun i ↦ (v i).len) (SimplexCategory.mk 1).len :=
    I₁.combine (bandGrid _ _) edgeTime
  have hI : ∀ i s, ((I₁ i).lo 0 s = 0 ∧ (I₁ i).hi (Fin.last _) s = 1) ∧
      q ≤ (I₁ i).hi 0 s ∧ (I₁ i).lo (Fin.last _) s ≤ 1 - q := fun i s ↦ by
    simp only [I₁, σ₁, StructuredFamily.intervals_constPath_lo,
      StructuredFamily.intervals_constPath_hi]
    exact hσ i default
  have hsub : ∀ i j s, (I₁ i).lo j s ≤ (K i).lo j s ∧ (K i).hi j s ≤ (I₁ i).hi j s := by
    intro i j s
    obtain ⟨⟨h₀, h₁⟩, hhi, hlo⟩ := hI i s
    obtain ⟨hu₀, hu₁⟩ := (edgeTime s).2
    have key : (I₁ i).lo j s ≤ (bandGrid (fun i ↦ (v i).len) _ i).lo j s ∧
        (bandGrid (fun i ↦ (v i).len) _ i).hi j s ≤ (I₁ i).hi j s := by
      have hj : j = 0 ∨ j = Fin.last _ := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hv i) with h | h
        · exact Or.inl (Fin.ext (by
            have : (j : ℕ) < (v i).len + 1 := j.2
            simp only [Fin.val_zero]
            omega))
        · rcases Nat.eq_zero_or_pos (j : ℕ) with h' | h'
          · exact Or.inl (Fin.ext h')
          · exact Or.inr (Fin.ext (by
              have : (j : ℕ) < (v i).len + 1 := j.2
              simp only [Fin.val_last]
              omega))
      rcases hj with rfl | rfl
      · refine ⟨h₀.trans_le (bandIntervals_lo_zero _ _ s).ge, ?_⟩
        show (if (0 : Fin ((v i).len + 1)) = 0 ∧ (v i).len ≠ 0 then (1 / 4 : ℝ) else 1) ≤ _
        split_ifs with h
        · linarith
        · have e : Fin.last (v i).len = 0 := Fin.ext (by simpa using h)
          rw [e] at h₁
          rw [h₁]
      · refine ⟨?_, (bandIntervals_hi_last _ _ s).trans_le h₁.ge⟩
        show _ ≤ (if Fin.last (v i).len = 0 then (0 : ℝ) else 3 / 4)
        split_ifs with h
        · rw [h, h₀]
        · linarith
    constructor <;>
      nlinarith [mul_le_mul_of_nonneg_left key.1 hu₀, mul_le_mul_of_nonneg_left key.2 hu₀,
        show (K i).lo j s = (1 - (edgeTime s : ℝ)) * (I₁ i).lo j s +
          edgeTime s * (bandGrid (fun i ↦ (v i).len) _ i).lo j s from rfl,
        show (K i).hi j s = (1 - (edgeTime s : ℝ)) * (I₁ i).hi j s +
          edgeTime s * (bandGrid (fun i ↦ (v i).len) _ i).hi j s from rfl]
  have hbox : K.box = I₁.box := by
    ext x
    refine forall_congr' fun i ↦ ?_
    obtain ⟨⟨h₀, h₁⟩, -⟩ := hI i x.2
    simp only [K, IntervalGrid.combine, IntervalFamily.combine, bandGrid, bandIntervals_lo_zero,
      bandIntervals_hi_last, h₀, h₁]
    ring_nf
  let F : BordismFamily n 1 (fun i ↦ (v i).len) (SimplexCategory.mk 1).len :=
    { intervals := K
      part := σ₁.family.part
      isBordismFamily := fun β ↦
        have h := σ₁.family.isBordismFamily β
        { mem_box := fun p hp ↦ hbox ▸ h.mem_box p hp
          exists_chart := h.exists_chart
          isClosed := fun p hp hb ↦ h.isClosed p hp (hbox ▸ hb)
          proper := fun C hC hCK ↦ h.proper C hC (hbox ▸ hCK)
          bounded := h.bounded
          submersive := fun p hp i j hij ↦ h.submersive p hp i j
            ⟨(hsub i j p.2).1.trans hij.1, hij.2.trans (hsub i j p.2).2⟩ }
      disjoint := σ₁.family.disjoint }
  let η : StructuredFamily (framingStructure n) 1 (fun i ↦ (v i).len) ⦋1⦌ := ⟨F, σ₁.str⟩
  have hstart : η.endAt 1 = σ := StructuredFamily.endAt_one_eq fun s hs ↦
    ⟨⟨IntervalGrid.combine_eq_left _ _ hs, fun _ _ ↦ Iff.rfl⟩, fun _ _ _ ↦ rfl⟩
  have hmem : ∀ p, p ∈ (η.endAt 0).family.total ↔ p ∈ σ.family.total := by
    rintro ⟨e, s⟩
    rw [Subsingleton.elim s default]
    exact ((StructuredFamily.sameMember_reindex η _ default).1.mem_total_iff e).trans
      StructuredFamily.mem_total_constPath
  refine ⟨η.endAt 0, (π₀_mk_endAt η).symm.trans (congrArg _ hstart), ?_, Set.ext hmem,
    fun p ↦ ?_⟩
  · funext i
    have hu : ∀ s : TopologicalSimplex 0,
        (edgeTime (TopologicalSimplex.map (SimplexCategory.δ 0 : ⦋0⦌ ⟶ ⦋1⦌) s) : ℝ) = 1 :=
      fun s ↦ Subtype.ext_iff.1 (edgeTime_δ_zero s)
    ext t s
    · exact (IntervalGrid.combine_eq_right I₁ (bandGrid _ _) (hu s) i t).1
    · exact (IntervalGrid.combine_eq_right I₁ (bandGrid _ _) (hu s) i t).2
  · refine congrArg (σ.str : Framing σ.family.total).vec (Subtype.ext (Prod.ext rfl ?_))
    exact Subsingleton.elim _ _

end Canon.Bordism
