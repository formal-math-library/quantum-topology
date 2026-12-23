/-
Returning pieces of a curve with a cut structure.
-/
import Canon.Lemmas.Surface.NormalCurve
import Canon.Lemmas.Surface.IdealTriangulation

/-!
# Returning pieces and the cut structure

A closed curve of a triangulated surface has no returning piece
(`Surface.IdealTriangulation.HasNoReturn`) when no piece of it which runs in an open face
between two points of the edges comes back to the side of the face from which it started.  For
a curve with a cut structure (`Surface.IdealTriangulation.IsCutStructure`) these pieces are
the pieces between consecutive cut times, so the condition says that every piece of the cut
structure ends on another side than the one it starts from.

## Main statement

* `Surface.IdealTriangulation.IsCutStructure.hasNoReturn_iff`
-/

open Set

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {lam : IdealTriangulation S F E}

/-- For a closed curve with a cut structure, having no returning piece means that every piece
of the cut structure ends on another side of its face than the one it starts from. -/
theorem IsCutStructure.hasNoReturn_iff {γ : ℝ → S} {m : ℕ} {t : ℤ → ℝ} {f : ℤ → F}
    {a b : ℤ → Fin 3} {y : ℤ → ℝ → Fin 3 → ℝ} (hc : lam.IsCutStructure γ m t f a b y) :
    lam.HasNoReturn γ ↔ ∀ j, a j ≠ b j := by
  have hlt : ∀ j, t j < t (j + 1) := fun j => hc.strictMono (lt_add_one j)
  constructor
  · -- the piece `y j` is a path as in the definition
    intro hN j hab
    refine hN (f j) (a j) (y j) (t j) (t (j + 1)) (hlt j) (hc.contDiffOn j).continuousOn
      (hc.lift j) (hc.pos_of_mem_Ioo j) (hc.start j) ?_
    rw [hab]
    exact hc.stop j
  · intro hab f₁ k y₁ t₁ t₂ h12 hy₁ hl₁ hp₁ hk hk2
    -- the two ends of the path are cut times
    obtain ⟨h₁, hγ₁⟩ := hl₁ t₁ (left_mem_Icc.2 h12.le)
    obtain ⟨h₂, hγ₂⟩ := hl₁ t₂ (right_mem_Icc.2 h12.le)
    obtain ⟨j, rfl⟩ := (hc.mem_edgeSet_iff t₁).1
      ⟨_, hγ₁ ▸ lam.faceMap_mem_edgeSet (x := ⟨y₁ t₁, h₁⟩) hk⟩
    obtain ⟨j', rfl⟩ := (hc.mem_edgeSet_iff t₂).1
      ⟨_, hγ₂ ▸ lam.faceMap_mem_edgeSet (x := ⟨y₁ t₂, h₂⟩) hk2⟩
    -- consecutive ones, because the path runs in the open triangle in between
    have hjj : j < j' := hc.strictMono.lt_iff_lt.1 h12
    obtain rfl : j' = j + 1 := by
      by_contra hne
      have hj1 : j + 1 < j' := lt_of_le_of_ne (Int.add_one_le_iff.2 hjj) (Ne.symm hne)
      have hmem : t (j + 1) ∈ Ioo (t j) (t j') := ⟨hlt j, hc.strictMono hj1⟩
      obtain ⟨h₃, hγ₃⟩ := hl₁ _ (Ioo_subset_Icc_self hmem)
      obtain ⟨e, he⟩ := (hc.mem_edgeSet_iff (t (j + 1))).2 ⟨j + 1, rfl⟩
      exact lam.faceMap_notMem_edgeSet_of_pos (x := ⟨y₁ (t (j + 1)), h₃⟩) (hp₁ _ hmem) e
        (hγ₃ ▸ he)
    -- the path is the piece `y j`: in the open triangle, then at the ends by continuity
    have hopen : EqOn y₁ (y j) (Ioo (t j) (t (j + 1))) := fun s hs => by
      obtain ⟨h₃, hγ₃⟩ := hl₁ s (Ioo_subset_Icc_self hs)
      obtain ⟨h₄, hγ₄⟩ := hc.lift j s (Ioo_subset_Icc_self hs)
      exact congrArg Subtype.val
        (lam.eq_of_faceMap_eq_of_pos (x := ⟨y₁ s, h₃⟩) (hp₁ s hs) (hγ₃.trans hγ₄.symm)).2
    have hclosed : EqOn y₁ (y j) (Icc (t j) (t (j + 1))) :=
      hopen.of_subset_closure hy₁ (hc.contDiffOn j).continuousOn Ioo_subset_Icc_self
        (by rw [closure_Ioo (hlt j).ne])
    -- so it starts on the side `a j` and ends on the side `b j`
    have hstart : y j (t j) (k + 2) = 0 := by
      rw [← hclosed (left_mem_Icc.2 (hlt j).le)]
      exact hk
    have hstop : y j (t (j + 1)) (k + 2) = 0 := by
      rw [← hclosed (right_mem_Icc.2 (hlt j).le)]
      exact hk2
    have ha : a j = k :=
      side_unique (hc.lift j _ (left_mem_Icc.2 (hlt j).le)).1 (hc.start j) hstart
    have hb : b j = k :=
      side_unique (hc.lift j _ (right_mem_Icc.2 (hlt j).le)).1 (hc.stop j) hstop
    exact hab j (ha.trans hb.symm)

end IdealTriangulation

end Surface
