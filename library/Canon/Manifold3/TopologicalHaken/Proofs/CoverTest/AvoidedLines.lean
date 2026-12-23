/-
Lines between given pairs of labels, and their lifts to listed covers.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.CoverTest.CoverSpace
import Canon.Other.Proofs.Manifold.ThreeManifold.EmbeddedSurface

/-!
# Lines that a rim avoids

Pairs of labels mark lines of the space of a list: the points with weights on the labels of one
pair only.  The marked lines of a listed double cover that lie over those of the pairs of the base
are the lines of the lifted pairs.  The boundary without the marked lines is open in the boundary.

## Main definitions and results

* `NormalSurfaces.Haken.avoidedLines`, `coverPairs`, `openRim`.
* `NormalSurfaces.Haken.mem_avoidedLines_coverList`: the lines of the lifted pairs are those over
  the lines.
-/

open Set Topology Canon Manifold3

namespace NormalSurfaces.Haken

/-- The points with weights on the labels of one of the pairs only. -/
def avoidedLines (N : ℕ) (z : List (ℕ × ℕ)) : Set (Fin N → ℝ) :=
  {x | ∃ p ∈ z, ∀ i : Fin N, x i ≠ 0 → (i : ℕ) = p.1 ∨ (i : ℕ) = p.2}

/-- The marked lines are closed. -/
theorem isClosed_avoidedLines (N : ℕ) (z : List (ℕ × ℕ)) : IsClosed (avoidedLines N z) := by
  have : avoidedLines N z = ⋃ p ∈ z.toFinset,
      ⋂ i : {i : Fin N // ¬((i : ℕ) = p.1 ∨ (i : ℕ) = p.2)}, {x : Fin N → ℝ | x i = 0} := by
    ext x
    simp only [avoidedLines, mem_ofPred_eq, mem_iUnion, mem_iInter, List.mem_toFinset,
      exists_prop, Subtype.forall]
    exact exists_congr fun p => and_congr_right fun _ => forall_congr' fun i => not_imp_comm
  rw [this]
  exact isClosed_biUnion_finset fun p _ =>
    isClosed_iInter fun i => isClosed_eq (continuous_apply _) continuous_const

/-- The pairs of labels over given pairs in a double cover. -/
def coverPairs (z : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  z.flatMap fun p => [(2 * p.1, 2 * p.2), (2 * p.1, 2 * p.2 + 1), (2 * p.1 + 1, 2 * p.2),
    (2 * p.1 + 1, 2 * p.2 + 1)]

/-- The pairs over given pairs are those that halve to them. -/
theorem mem_coverPairs {z : List (ℕ × ℕ)} {a b : ℕ} :
    (a, b) ∈ coverPairs z ↔ (a / 2, b / 2) ∈ z := by
  simp only [coverPairs, List.mem_flatMap, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
    or_false]
  constructor
  · rintro ⟨⟨u, v⟩, hp, h⟩
    rwa [show a / 2 = u by omega, show b / 2 = v by omega]
  · exact fun h => ⟨_, h, by dsimp only; omega⟩

/-- The pairs over given pairs are primitive recursive. -/
theorem primrec_coverPairs : Primrec coverPairs := by
  have hu : Primrec fun q : List (ℕ × ℕ) × (ℕ × ℕ) => 2 * q.2.1 :=
    Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd)
  have hv : Primrec fun q : List (ℕ × ℕ) × (ℕ × ℕ) => 2 * q.2.2 :=
    Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)
  have hu' := Primrec.succ.comp hu
  have hv' := Primrec.succ.comp hv
  exact Primrec.list_flatMap Primrec.id
    (Primrec.list_cons.comp (Primrec.pair hu hv) (Primrec.list_cons.comp (Primrec.pair hu hv')
      (Primrec.list_cons.comp (Primrec.pair hu' hv) (Primrec.list_cons.comp
        (Primrec.pair hu' hv') (Primrec.const []))))).to₂

variable {c : ℕ × List (List ℕ)} {s : List ℕ} {z : List (ℕ × ℕ)}

/-- A point of a listed cover has weight on one label over each label at most. -/
theorem eq_of_baseLabel_eq {y : Fin ((coverList c s).1 + 1) → ℝ}
    (hy : y ∈ tetrahedraSpace (coverList c s)) {k k' : Fin ((coverList c s).1 + 1)}
    (hk : y k ≠ 0) (hk' : y k' ≠ 0) (h : (k : ℕ) / 2 = (k' : ℕ) / 2) : k = k' := by
  obtain ⟨l', hl', hyl⟩ := mem_iUnion₂.1 hy
  obtain ⟨l, hl, i, hi, rfl⟩ := mem_coverList.1 hl'
  have hmem : ∀ {a : Fin ((coverList c s).1 + 1)}, y a ≠ 0 →
      (a : ℕ) ∈ liftMember c s i l := fun {a} ha => by
    by_contra hn
    exact ha (hyl.2 a fun hf => hn (Finset.mem_filter.1 hf).2)
  obtain ⟨u, -, hu⟩ := List.mem_map.1 (hmem hk)
  obtain ⟨v, -, hv⟩ := List.mem_map.1 (hmem hk')
  have : u = v := by omega
  exact Fin.ext (by subst this; omega)

/-- **The lines of the lifted pairs lie over the lines.** -/
theorem mem_avoidedLines_coverList
    {y : Fin ((coverList c s).1 + 1) → ℝ} (hy : y ∈ tetrahedraSpace (coverList c s))
    {x : Fin (c.1 + 1) → ℝ}
    (hx : ∀ v, x v = y (coverLabel c s v 0) + y (coverLabel c s v 1)) :
    y ∈ avoidedLines ((coverList c s).1 + 1) (coverPairs z) ↔ x ∈ avoidedLines (c.1 + 1) z := by
  have h0 : ∀ k, 0 ≤ y k := by
    obtain ⟨l', -, hyl⟩ := mem_iUnion₂.1 hy
    exact hyl.1.1
  have hsupp : ∀ v, x v ≠ 0 ↔ ∃ k, y k ≠ 0 ∧ (k : ℕ) / 2 = v := fun v => by
    constructor
    · intro hv
      by_contra hn
      push Not at hn
      refine hv ?_
      rw [hx]
      have h2 : ∀ i : ZMod 2, y (coverLabel c s v i) = 0 := fun i => by
        by_contra hne
        refine hn _ hne ?_
        have := ZMod.val_lt i
        simp only [coverLabel]
        omega
      rw [h2, h2, add_zero]
    · rintro ⟨k, hk, hkv⟩ hv
      obtain ⟨w, i, rfl⟩ := exists_eq_coverLabel k
      have : w = v := Fin.ext (by
        have := ZMod.val_lt i
        simp only [coverLabel] at hkv
        omega)
      subst this
      rw [hx, add_eq_zero_iff_of_nonneg (h0 _) (h0 _)] at hv
      rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) i with rfl | rfl
      exacts [hk hv.1, hk hv.2]
  constructor
  · rintro ⟨⟨a, b⟩, hp, h⟩
    refine ⟨_, mem_coverPairs.1 hp, fun v hv => ?_⟩
    obtain ⟨k, hk, hkv⟩ := (hsupp v).1 hv
    exact (h k hk).imp (fun e => by rw [← hkv, e]) fun e => by rw [← hkv, e]
  · rintro ⟨⟨u, v⟩, hp, h⟩
    have hlift : ∀ w : ℕ, ∃ a, a / 2 = w ∧ ∀ k : Fin ((coverList c s).1 + 1),
        y k ≠ 0 → (k : ℕ) / 2 = w → (k : ℕ) = a := fun w => by
      by_cases hw : ∃ k : Fin ((coverList c s).1 + 1), y k ≠ 0 ∧ (k : ℕ) / 2 = w
      · obtain ⟨k₀, hk₀, e⟩ := hw
        exact ⟨k₀, e, fun k hk hkw => by rw [eq_of_baseLabel_eq hy hk hk₀ (hkw.trans e.symm)]⟩
      · exact ⟨2 * w, by omega, fun k hk hkw => absurd ⟨k, hk, hkw⟩ hw⟩
    obtain ⟨a, ha, hau⟩ := hlift u
    obtain ⟨b, hb, hbv⟩ := hlift v
    refine ⟨(a, b), mem_coverPairs.2 (by rw [ha, hb]; exact hp), fun k hk => ?_⟩
    exact (h (baseLabel c s k) ((hsupp _).2 ⟨k, hk, rfl⟩)).imp (hau k hk) (hbv k hk)

/-- The boundary of the space of a list without the marked lines. -/
def openRim (c : ℕ × List (List ℕ)) (z : List (ℕ × ℕ)) : Set (tetrahedraSpace c) :=
  manifoldBoundary 3 (tetrahedraSpace c) \ Subtype.val ⁻¹' avoidedLines (c.1 + 1) z

end NormalSurfaces.Haken
