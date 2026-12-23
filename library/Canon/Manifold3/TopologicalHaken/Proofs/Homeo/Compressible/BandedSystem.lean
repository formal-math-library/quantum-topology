/-
The core of the discs of a banded list is the list.
-/
import Canon.Lemmas.LowDimensionalTopology.Topology.StubAbsorption
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.BandedPrisms

/-!
# The core of a banded list

What the middle levels of the prisms leave is the list with a stub of each prism on each triangle
of the bands.  The stubs are absorbed by the tetrahedra over the triangles, so the core is the
space of the list.

## Main definitions and results

* `LowDimensionalTopology.DiscDatum.lensPoint`, `lensPoint_mem_iff`, `exists_open_lens`.
* `LowDimensionalTopology.DiscDatum.exists_bandedCore`: the homeomorphism of the core.
-/

open Set Metric Function Topology AbstractSimplicialComplex
open Manifold3 (tetrahedraSpace IsTetrahedronList)
open LowDimensionalTopology.TriangleDisc (weight)

noncomputable section

namespace LowDimensionalTopology.DiscDatum

open CylinderPush (Disc)

variable {P : ℕ × List (List ℕ)} {bands : List (List ℕ)}

/-- The coordinates of the lens on a triangle of a band and of the stub under it. -/
def lensPoint (P : ℕ × List (List ℕ)) (bands : List (List ℕ)) (w : Fin (P.1 + 1))
    (k : Fin bands.length × Bool) (p : ℂ × ℝ) : Fin (P.1 + 1) → ℝ :=
  if 0 ≤ p.2 then Prism.weighted (endCorner P bands k) (weight (1 - p.2) p.1) + Pi.single w p.2
  else bandPoint P bands k.1 p.1 (if k.2 then 1 + p.2 / 4 else -p.2 / 4)

theorem continuousOn_lensPoint (P : ℕ × List (List ℕ)) (bands : List (List ℕ))
    (w : Fin (P.1 + 1)) (k : Fin bands.length × Bool) :
    ContinuousOn (lensPoint P bands w k) LensStub.body := by
  have hle : Continuous fun p : ℂ × ℝ =>
      Prism.weighted (endCorner P bands k) (weight (1 - p.2) p.1) +
        (Pi.single w p.2 : Fin (P.1 + 1) → ℝ) := by
    refine ((Prism.continuous_weighted _).comp (continuous_pi fun j =>
      (TriangleDisc.continuous_weight j).comp ((continuous_const.sub continuous_snd).prodMk
        continuous_fst))).add (continuous_pi fun i => ?_)
    by_cases h : i = w
    · subst h; simpa using continuous_snd
    · simpa [Pi.single_apply, h] using continuous_const
  have hge : Continuous fun p : ℂ × ℝ =>
      bandPoint P bands k.1 p.1 (if k.2 then 1 + p.2 / 4 else -p.2 / 4) := by
    refine (Prism.continuous_point (corner P bands k.1)).comp
      ((continuous_fst (X := ℂ) (Y := ℝ)).prodMk (?_ : Continuous fun p : ℂ × ℝ =>
        if k.2 then 1 + p.2 / 4 else -p.2 / 4))
    cases k.2 <;> simp <;> fun_prop
  refine ContinuousOn.if (fun p ⟨hp, hfr⟩ => ?_) hle.continuousOn hge.continuousOn
  have h0 : p.2 = 0 := (show (0 : ℝ) = p.2 from frontier_le_subset_eq
    (f := fun _ : ℂ × ℝ => (0 : ℝ)) (g := fun q : ℂ × ℝ => q.2) continuous_const continuous_snd
    hfr).symm
  have hz : ‖p.1‖ ≤ 1 := hp.2.1
  rw [h0]
  have := bandPoint_end P bands k hz
  cases hk : k.2 <;> simp [hk] at this ⊢ <;> simp [this, Prism.corner]

variable {w : Fin (P.1 + 1)} {k : Fin bands.length × Bool}

/-- The coordinates of a point of a lens. -/
theorem lensPoint_apply (hP : IsTetrahedronList P) (hB : isBands P bands = true)
    (hw : ∀ j, endCorner P bands k j ≠ w) {p : ℂ × ℝ} (hp : 0 ≤ p.2) :
    (∀ j, lensPoint P bands w k p (endCorner P bands k j) = weight (1 - p.2) p.1 j) ∧
      lensPoint P bands w k p w = p.2 ∧
      ∀ v, (∀ j, endCorner P bands k j ≠ v) → v ≠ w → lensPoint P bands w k p v = 0 := by
  have hinj : Injective (endCorner P bands k) := fun j j' h =>
    endPlace_injective k.2 (corner_injective' hP hB k.1 h)
  simp only [lensPoint, hp, if_true, Pi.add_apply]
  refine ⟨fun j => ?_, ?_, fun v hv hvw => ?_⟩
  · rw [Prism.weighted_corner hinj, Pi.single_eq_of_ne (hw j), add_zero]
  · rw [Prism.weighted_off _ hw, Pi.single_eq_same, zero_add]
  · rw [Prism.weighted_off _ hv, Pi.single_eq_of_ne hvw, add_zero]

/-- The height in the prism of a point of a stub. -/
theorem stub_height {b : Bool} {v : ℝ} (h1 : -1 ≤ v) (h2 : v < 0) :
    (if b then 1 + v / 4 else -v / 4) ∈ Ioo (0 : ℝ) 1 := by
  cases b <;> constructor <;> simp <;> linarith

/-- The height in the prism of a point of a stub. -/
def stubHeight (b : Bool) (v : ℝ) : ℝ := if b then 1 + v / 4 else -v / 4

theorem stubHeight_mem {b : Bool} {v : ℝ} (h1 : -1 ≤ v) (h2 : v < 0) :
    stubHeight b v ∈ Ioo (0 : ℝ) 1 := stub_height h1 h2

/-- Under the floor a lens point is a point of the stub. -/
theorem lensPoint_stub (w : Fin (P.1 + 1)) (k : Fin bands.length × Bool) {p : ℂ × ℝ}
    (h : p.2 < 0) :
    lensPoint P bands w k p = bandPoint P bands k.1 p.1 (stubHeight k.2 p.2) := by
  simp only [lensPoint, stubHeight, not_le.2 h, if_false]

/-- A point of the body above the floor has its radius below one less its height. -/
theorem norm_le_of_body {p : ℂ × ℝ} (hp : p ∈ LensStub.body) : ‖p.1‖ ≤ 1 - p.2 := by
  linarith [hp.2.2]

variable (hP : IsTetrahedronList P) (hB : isBands P bands = true)
include hP hB

/-- A triangle of a band has three corners. -/
theorem endCorner_injective (k : Fin bands.length × Bool) : Injective (endCorner P bands k) :=
  fun _ _ h => endPlace_injective k.2 (corner_injective' hP hB k.1 h)

variable {M : List ℕ} (hMP : M ∈ P.2) (hwne : ∀ j, endCorner P bands k j ≠ w)
  (hset : (Finset.univ.filter fun v : Fin (P.1 + 1) => (v : ℕ) ∈ M) =
    insert w (Finset.univ.image (endCorner P bands k)))
include hwne

/-- Strictly below the top all three weights are positive. -/
theorem lensPoint_pos {p : ℂ × ℝ} (hp : p ∈ LensStub.body) (h0 : 0 ≤ p.2)
    (hlt : ‖p.1‖ + p.2 < 1) (j : Fin 3) :
    0 < lensPoint P bands w k p (endCorner P bands k j) := by
  rw [(lensPoint_apply hP hB hwne h0).1 j]
  refine (TriangleDisc.weight_nonneg_iff.2 (norm_le_of_body hp) j).lt_of_ne fun h => hlt.ne ?_
  linarith [(TriangleDisc.exists_weight_eq_zero_iff (norm_le_of_body hp)).1 ⟨j, h.symm⟩]

include hMP hset

/-- The lens lies in its member, and so in the list. -/
theorem lensPoint_mem_member {p : ℂ × ℝ} (hp : p ∈ LensStub.body) (h0 : 0 ≤ p.2) :
    lensPoint P bands w k p ∈ tetrahedraSpace P ∧
      ∀ v, lensPoint P bands w k p v ≠ 0 → (v : ℕ) ∈ M := by
  obtain ⟨hc', hw', hoff⟩ := lensPoint_apply hP hB hwne h0
  have hq := TriangleDisc.weight_nonneg_iff.2 (norm_le_of_body hp)
  have hsupp : ∀ v : Fin (P.1 + 1), (v : ℕ) ∉ M → lensPoint P bands w k p v = 0 := fun v hv => by
    have hv' : v ∉ Finset.univ.filter fun v : Fin (P.1 + 1) => (v : ℕ) ∈ M := by simpa using hv
    rw [hset, Finset.mem_insert, not_or] at hv'
    exact hoff v (fun j h => hv'.2 (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))) hv'.1
  refine ⟨mem_tetrahedraSpace_of_member hMP ⟨⟨fun v => ?_, ?_⟩,
      fun v hv => hsupp v (by simpa using hv)⟩, fun v hv => by_contra fun h => hv (hsupp v h)⟩
  · by_cases hv : ∃ j, endCorner P bands k j = v
    · obtain ⟨j, rfl⟩ := hv
      exact (hq j).trans_eq (hc' j).symm
    · by_cases hvw : v = w
      · rw [hvw, hw']
        exact h0
      · exact (hoff v (not_exists.1 hv) hvw).ge
  · simp only [lensPoint, h0, if_true, Pi.add_apply, Finset.sum_add_distrib,
      Prism.weighted_apply]
    rw [Finset.sum_comm]
    simp [TriangleDisc.sum_weight]

/-- The coordinates meet the list above the floor alone. -/
theorem lensPoint_mem_iff {p : ℂ × ℝ} (hp : p ∈ LensStub.body) :
    lensPoint P bands w k p ∈ tetrahedraSpace P ↔ 0 ≤ p.2 :=
  ⟨fun h => not_lt.1 fun hlt => bandPoint_notMem hP hB k.1 hp.2.1 (stubHeight_mem hp.1 hlt)
    (lensPoint_stub w k hlt ▸ h), fun h => (lensPoint_mem_member hP hB hMP hwne hset hp h).1⟩

/-- The open lens is open in the list. -/
theorem exists_open_lens
    (huniq : ∀ M' ∈ P.2, (∀ j, (endCorner P bands k j : ℕ) ∈ M') →
      (Finset.univ.filter fun v : Fin (P.1 + 1) => (v : ℕ) ∈ M') =
        Finset.univ.filter fun v : Fin (P.1 + 1) => (v : ℕ) ∈ M) :
    ∃ O, IsOpen O ∧ O ∩ tetrahedraSpace P = lensPoint P bands w k ''
      {p | p ∈ LensStub.body ∧ 0 ≤ p.2 ∧ ‖p.1‖ + p.2 < 1} := by
  refine ⟨{x | ∀ j, 0 < x (endCorner P bands k j)}, ?_, ?_⟩
  · rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply _)
  ext x
  constructor
  · rintro ⟨hpos', hx⟩
    obtain ⟨M', hM', hx'⟩ := mem_iUnion₂.1 hx
    have hsub : ∀ j, (endCorner P bands k j : ℕ) ∈ M' := fun j => by
      by_contra hno
      exact (hpos' j).ne' (hx'.2 _ (by simpa using hno))
    have hoff : ∀ v, (∀ j, endCorner P bands k j ≠ v) → v ≠ w → x v = 0 := fun v hv hvw =>
      hx'.2 v (by
        rw [huniq M' hM' hsub, hset, Finset.mem_insert, Finset.mem_image, not_or]
        exact ⟨hvw, fun ⟨j, _, hj⟩ => hv j hj⟩)
    obtain ⟨z, hz, hzq⟩ := TriangleDisc.exists_weight_eq fun j => (hpos' j).le
    have hw0 : 0 ≤ x w := hx'.1.1 _
    have hsum : (∑ j, x (endCorner P bands k j)) + x w = 1 := by
      rw [← hx'.1.2, ← Finset.sum_subset (Finset.subset_univ
          (insert w (Finset.univ.image (endCorner P bands k)))) fun v _ hv => by
            rw [Finset.mem_insert, Finset.mem_image, not_or] at hv
            exact hoff v (fun j hj => hv.2 ⟨j, Finset.mem_univ j, hj⟩) hv.1,
        Finset.sum_insert (fun h => by
          obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h
          exact hwne j hj),
        Finset.sum_image fun a _ b _ h => endCorner_injective hP hB k h, add_comm]
    have hρ : ∑ j, x (endCorner P bands k j) = 1 - x w := by linarith
    rw [hρ] at hz hzq
    have hp : (z, x w) ∈ LensStub.body := ⟨by linarith, by linarith, by linarith⟩
    refine ⟨(z, x w), ⟨hp, hw0, lt_of_le_of_ne hp.2.2 fun h => ?_⟩, ?_⟩
    · obtain ⟨j, hj⟩ := (TriangleDisc.exists_weight_eq_zero_iff hz).2
        (show ‖z‖ = 1 - x w by linarith)
      exact (hpos' j).ne' ((hzq j).symm.trans hj)
    · funext v
      obtain ⟨hc', hw', hoff'⟩ := lensPoint_apply hP hB hwne (p := (z, x w)) hw0
      by_cases hv : ∃ j, endCorner P bands k j = v
      · obtain ⟨j, rfl⟩ := hv
        exact (hc' j).trans (hzq j)
      · by_cases hvw : v = w
        · exact hvw ▸ hw'
        · exact (hoff' v (not_exists.1 hv) hvw).trans (hoff v (not_exists.1 hv) hvw).symm
  · rintro ⟨p, ⟨hp, h0, hlt⟩, rfl⟩
    exact ⟨lensPoint_pos hP hB hwne hp h0 hlt,
      (lensPoint_mem_member hP hB hMP hwne hset hp h0).1⟩

omit hMP hwne hset

/-- Two stubs meet only in one band at one end. -/
theorem lensPoint_stub_injective {w w' : Fin (P.1 + 1)} {k l : Fin bands.length × Bool}
    {p q : ℂ × ℝ} (hp : p ∈ LensStub.body) (hq : q ∈ LensStub.body) (hp0 : p.2 < 0)
    (hq0 : q.2 < 0) (h : lensPoint P bands w k p = lensPoint P bands w' l q) :
    k = l ∧ p = q := by
  rw [lensPoint_stub w k hp0, lensPoint_stub w' l hq0] at h
  have he := @prismMap_injective P bands hP hB
    (k.1, ⟨p.1, mem_closedBall_zero_iff.2 hp.2.1⟩,
      ⟨stubHeight k.2 p.2, Ioo_subset_Icc_self (stubHeight_mem hp.1 hp0)⟩)
    (l.1, ⟨q.1, mem_closedBall_zero_iff.2 hq.2.1⟩,
      ⟨stubHeight l.2 q.2, Ioo_subset_Icc_self (stubHeight_mem hq.1 hq0)⟩) (Subtype.ext h)
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at he
  obtain ⟨hi, hz, hh⟩ := he
  have := hp.1
  have := hq.1
  have hb : k.2 = l.2 := by
    cases hk : k.2 <;> cases hl : l.2 <;> simp [stubHeight, hk, hl] at hh ⊢ <;> linarith
  refine ⟨Prod.ext hi hb, Prod.ext hz ?_⟩
  rw [hb] at hh
  cases hl : l.2 <;> simp [stubHeight, hl] at hh <;> linarith

/-- **The core of the discs of a banded list is the space of the list**: each end goes onto the
middle of its triangle, and what is off the open triangles is fixed. -/
theorem exists_bandedCore :
    ∃ Θ : (bandedDiscs hP hB).core ≃ₜ tetrahedraSpace P,
      (∀ (i : Fin bands.length) (b : Bool) (z : Disc) (x : (bandedDiscs hP hB).core),
        (x : tetrahedraSpace (banded P bands)) =
            (bandedDiscs hP hB).band (i, z, if b then 1 else -1) →
          (Θ x : Fin (P.1 + 1) → ℝ) =
            Prism.corner (endCorner P bands (i, b)) ((1 / 2 : ℝ) • (z : ℂ))) ∧
      ∀ x : (bandedDiscs hP hB).core,
        (x : tetrahedraSpace (banded P bands)).1 ∈ tetrahedraSpace P →
        (∀ k, ∃ j, (x : tetrahedraSpace (banded P bands)).1 (endCorner P bands k j) = 0) →
          (Θ x : Fin (P.1 + 1) → ℝ) = (x : tetrahedraSpace (banded P bands)).1 := by
  choose M w hMP hwne _hwcorner hset huniq using fun k => exists_endMember (P := P) hP hB k
  set e : Fin bands.length × Bool → ℂ × ℝ → Fin (P.1 + 1) → ℝ := fun k =>
    lensPoint P bands (w k) k with he
  have hmem : ∀ k, ∀ p ∈ LensStub.body, (e k p ∈ tetrahedraSpace P ↔ 0 ≤ p.2) := fun k p hp =>
    lensPoint_mem_iff hP hB (hMP k) (hwne k) (hset k) hp
  have hsign : ∀ k l, ∀ p ∈ LensStub.body, ∀ q ∈ LensStub.body, e k p = e l q →
      (0 ≤ p.2 ↔ 0 ≤ q.2) := fun k l p hp q hq h => by
    rw [← hmem k p hp, ← hmem l q hq, h]
  obtain ⟨Θ₀, hΘ₀, hΘfix⟩ := LensStub.exists_absorption
    (ι := Fin bands.length × Bool) (isCompact_listSpace P) (e := e)
    (fun k => continuousOn_lensPoint P bands (w k) k)
    (fun k p hp q hq h => by
      rcases lt_or_ge p.2 0 with h0 | h0
      · exact (lensPoint_stub_injective hP hB hp hq h0 (lt_of_not_ge fun hq0 =>
          h0.not_ge ((hsign k k p hp q hq h).2 hq0)) h).2
      · have hq0 := (hsign k k p hp q hq h).1 h0
        obtain ⟨hcp, hwp, -⟩ := lensPoint_apply hP hB (hwne k) h0
        obtain ⟨hcq, hwq, -⟩ := lensPoint_apply hP hB (hwne k) hq0
        simp only [he] at h
        rw [h] at hcp hwp
        exact Prod.ext (TriangleDisc.weight_injective fun j => (hcp j).symm.trans (hcq j)).2
          (hwp.symm.trans hwq))
    hmem
    (fun k l p hp q hq h hlt => by
      rcases lt_or_ge p.2 0 with h0 | h0
      · exact (lensPoint_stub_injective hP hB hp hq h0 (lt_of_not_ge fun hq0 =>
          h0.not_ge ((hsign k l p hp q hq h).2 hq0)) h).1
      · have hq0 := (hsign k l p hp q hq h).1 h0
        have hk0 : (endCorner P bands k 0 : ℕ) ∈ M l := by
          refine (lensPoint_mem_member hP hB (hMP l) (hwne l) (hset l) hq hq0).2 _ ?_
          simp only [he] at h
          rw [← h]
          exact (lensPoint_pos hP hB (hwne k) hp h0 hlt 0).ne'
        refine eq_of_mem_endCorner hP hB (hMP l) hk0 (j' := 0) ?_
        have hin : endCorner P bands l 0 ∈
            Finset.univ.filter fun v : Fin (P.1 + 1) => (v : ℕ) ∈ M l := by
          rw [hset l]
          exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ 0))
        simpa using hin)
    (fun k => exists_open_lens hP hB (hMP k) (hwne k) (hset k) (huniq k))
  obtain ⟨-, hmono, -, hl1, hl2⟩ := level_facts
  have hlevel : ∀ t : ℝ, |t| < 1 ↔ level t ∈ Ioo (1 / 4 : ℝ) (3 / 4) := fun t => by
    rw [abs_lt, ← hl2, ← hl1, mem_Ioo, hmono.lt_iff_lt, hmono.lt_iff_lt]
  have hcore : Subtype.val '' (bandedDiscs hP hB).core =
      tetrahedraSpace P ∪ ⋃ k, e k '' LensStub.body := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      by_cases hyP : y.1 ∈ tetrahedraSpace P
      · exact Or.inl hyP
      obtain ⟨q, rfl⟩ : y ∈ range (bandMap hP hB) := (range_bandMap hP hB).ge hyP
      have hq' := mt (hlevel q.2.2).2 fun h => hy ⟨q, h, rfl⟩
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at hq'
      obtain ⟨hl0, hl1'⟩ := level_mem_Ioo q.2.2
      have hn := norm_disc_le q.2.1
      refine Or.inr (mem_iUnion.2 ?_)
      rcases hq' with h | h
      · refine ⟨(q.1, false), ((q.2.1 : ℂ), -(4 * level q.2.2)),
          ⟨show -1 ≤ -(4 * level q.2.2) by linarith, hn,
            show ‖(q.2.1 : ℂ)‖ + -(4 * level q.2.2) ≤ 1 by linarith⟩, ?_⟩
        rw [he]
        dsimp only
        rw [lensPoint_stub _ _ (show -(4 * level q.2.2) < 0 by linarith)]
        show bandPoint P bands q.1 q.2.1 _ = bandPoint P bands q.1 q.2.1 (level q.2.2)
        congr 1
        simp [stubHeight]
      · refine ⟨(q.1, true), ((q.2.1 : ℂ), -(4 * (1 - level q.2.2))),
          ⟨show -1 ≤ -(4 * (1 - level q.2.2)) by linarith, hn,
            show ‖(q.2.1 : ℂ)‖ + -(4 * (1 - level q.2.2)) ≤ 1 by linarith⟩, ?_⟩
        rw [he]
        dsimp only
        rw [lensPoint_stub _ _ (show -(4 * (1 - level q.2.2)) < 0 by linarith)]
        show bandPoint P bands q.1 q.2.1 _ = bandPoint P bands q.1 q.2.1 (level q.2.2)
        congr 1
        simp [stubHeight]
        ring
    · rintro (hx | hx)
      · exact ⟨⟨x, tetrahedraSpace_subset_banded hP hB hx⟩, fun ⟨q, _, hq⟩ =>
          bandMap_notMem hP hB q
            (show (bandMap hP hB q).1 ∈ tetrahedraSpace P from (congrArg Subtype.val hq).symm ▸ hx),
          rfl⟩
      · obtain ⟨k, p, hp, rfl⟩ := mem_iUnion.1 hx
        rcases lt_or_ge p.2 0 with h0 | h0
        · have hs := stubHeight_mem (b := k.2) hp.1 h0
          let r : Fin bands.length × Disc × Icc (0 : ℝ) 1 :=
            (k.1, ⟨p.1, mem_closedBall_zero_iff.2 hp.2.1⟩, ⟨_, Ioo_subset_Icc_self hs⟩)
          refine ⟨prismMap hP hB r, fun ⟨q, hq, hqe⟩ => ?_, (lensPoint_stub _ k h0).symm⟩
          have hsame := congrArg (fun r => (r.2.2 : ℝ)) (prismMap_injective hP hB
            (show prismMap hP hB (q.1, q.2.1, levelPoint q.2.2) = prismMap hP hB r from hqe))
          have hq' := (hlevel q.2.2).1 hq
          simp only [levelPoint, r] at hsame
          rw [hsame] at hq'
          have := hp.1
          cases hk : k.2 <;> simp [stubHeight, hk] at hq' <;> linarith [hq'.1, hq'.2]
        · exact ⟨⟨_, tetrahedraSpace_subset_banded hP hB ((hmem k p hp).2 h0)⟩, fun ⟨q, _, hq⟩ =>
            bandMap_notMem hP hB q (show (bandMap hP hB q).1 ∈ tetrahedraSpace P from
              (congrArg Subtype.val hq).symm ▸ (hmem k p hp).2 h0), rfl⟩
  let Θ : (bandedDiscs hP hB).core ≃ₜ tetrahedraSpace P :=
    ((IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr hcore)).trans Θ₀
  refine ⟨Θ, fun i b z x hx => ?_, fun x hxP hzero => ?_⟩
  · show (Θ₀ _ : Fin (P.1 + 1) → ℝ) = _
    have hz := norm_disc_le z
    have hp : ((z : ℂ), (-1 : ℝ)) ∈ LensStub.body :=
      ⟨le_rfl, hz, show ‖(z : ℂ)‖ + -1 ≤ 1 by linarith⟩
    refine (hΘ₀ (i, b) _ _ hp (by
      show (x : tetrahedraSpace (banded P bands)).1 = e (i, b) ((z : ℂ), -1)
      rw [hx, he]
      dsimp only
      rw [lensPoint_stub _ _ (show ((z : ℂ), (-1 : ℝ)).2 < 0 by norm_num)]
      show bandPoint P bands i z (level (if b then 1 else -1)) = bandPoint P bands i z _
      congr 1
      cases b <;> norm_num [stubHeight, hl1, hl2])).trans ?_
    have habs : LensStub.absorb ((z : ℂ), -1) = ((1 / 2 : ℝ) • (z : ℂ), 0) := by
      refine Prod.ext ?_ ?_
      · show LensStub.factor ‖(z : ℂ)‖ (-1) • (z : ℂ) = _
        rw [LensStub.factor, max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith)
          (by positivity)), add_zero]
      · show min ((-1 + 1) / 2 : ℝ) (1 - ‖(z : ℂ)‖) = 0
        rw [min_eq_left (by linarith)]
        norm_num
    simp [he, lensPoint, habs, Prism.corner]
  · show (Θ₀ _ : Fin (P.1 + 1) → ℝ) = _
    refine hΘfix _ fun k p hp hxe => ?_
    replace hxe : (x : tetrahedraSpace (banded P bands)).1 = e k p := hxe
    have h0 : 0 ≤ p.2 := (hmem k p hp).1 (hxe ▸ hxP)
    refine le_antisymm hp.2.2 (not_lt.1 fun hlt => ?_)
    obtain ⟨j, hj⟩ := hzero k
    exact (lensPoint_pos hP hB (hwne k) hp h0 hlt j).ne' ((congrFun hxe _).symm.trans hj)

end LowDimensionalTopology.DiscDatum

end
