/-
Numberings of the vertices and darts of a finite graph of groups.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphGroup.Basic
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Numberings of finite graphs of groups

The vertices of a finite graph of groups are numbered by their height in the spanning tree, and
the pairs of opposite darts with the darts of the tree first: dart `k` of the tree ends at vertex
`k + 1` and starts below.

## Main results

* `LowDimensionalTopology.GraphGroup.exists_numbering`.
-/

noncomputable section

namespace LowDimensionalTopology.GraphGroup

universe u

variable {K : Type u} [_root_.Group K] {V D : Type}

/-- **The vertices and the pairs of opposite darts are numbered along the tree.** -/
theorem exists_numbering [Finite V] [Finite D] (Γ : GraphGroup K V D) :
    ∃ (N E : ℕ) (eV : Fin N ≃ V) (eD : Fin E × Bool ≃ D), 0 < N ∧ N ≤ E + 1 ∧
      (∀ k b, Γ.rev (eD (k, b)) = eD (k, !b)) ∧
      (∀ k : Fin E, (k : ℕ) + 1 < N → (eV.symm (Γ.src (eD (k, true))) : ℕ) ≤ k ∧
        (eV.symm (Γ.tgt (eD (k, true))) : ℕ) = k + 1) ∧
      ∀ d, (∃ v h, Γ.parent v h = d) ↔ ∃ k : Fin E, (k : ℕ) + 1 < N ∧ d = eD (k, true) := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite D
  -- the vertices by height
  obtain ⟨N, eV, hmono⟩ : ∃ (N : ℕ) (eV : Fin N ≃ V), Monotone fun i => Γ.rank (eV i) :=
    ⟨_, (Tuple.sort fun i => Γ.rank ((Fintype.equivFin V).symm i)).trans
      (Fintype.equivFin V).symm, Tuple.monotone_sort fun i => Γ.rank ((Fintype.equivFin V).symm i)⟩
  have hlt : ∀ v h, (eV.symm (Γ.src (Γ.parent v h)) : ℕ) < eV.symm v := fun v h => by
    by_contra! hle
    have h1 := hmono (show eV.symm v ≤ eV.symm (Γ.src (Γ.parent v h)) from hle)
    simp only [eV.apply_symm_apply] at h1
    exact absurd (Γ.rank_parent v h) (not_lt.2 h1)
  have hpos : 0 < N := Fin.pos (eV.symm Γ.root)
  have hzero : eV ⟨0, hpos⟩ = Γ.root := by
    by_contra h
    have h2 := hlt _ h
    simp at h2
  -- the edges
  have hne : ∀ k : Fin (N - 1), eV ⟨k + 1, by omega⟩ ≠ Γ.root := fun k h => by
    simpa using congrArg Fin.val (eV.injective (h.trans hzero.symm))
  let T : Fin (N - 1) → D := fun k => Γ.parent _ (hne k)
  have hT : ∀ v h, ∃ k, T k = Γ.parent v h := fun v h => by
    have hv0 : (eV.symm v : ℕ) ≠ 0 := fun h0 => h <| by
      rw [← hzero, ← show eV.symm v = ⟨0, hpos⟩ from Fin.ext h0, eV.apply_symm_apply]
    have := (eV.symm v).2
    refine ⟨⟨(eV.symm v : ℕ) - 1, by omega⟩, ?_⟩
    have hv : eV ⟨(eV.symm v : ℕ) - 1 + 1, by omega⟩ = v := by
      refine (congrArg eV (Fin.ext ?_)).trans (eV.apply_symm_apply v)
      show (eV.symm v : ℕ) - 1 + 1 = eV.symm v
      omega
    simp only [T, hv]
  have hTinj : ∀ k l, T k = T l → k = l := fun k l h => by
    have h1 := congrArg (fun d => Γ.src (Γ.rev d)) h
    simp only [T, Γ.src_rev_parent] at h1
    exact Fin.ext (by simpa using congrArg Fin.val (eV.injective h1))
  have hTrev : ∀ k l, T k ≠ Γ.rev (T l) := fun k l h => by
    have h1 : Γ.src (T k) = Γ.src (Γ.rev (T l)) := congrArg _ h
    have h2 : Γ.src (T l) = Γ.src (Γ.rev (T k)) := by rw [h, Γ.rev_rev]
    simp only [T, Γ.src_rev_parent] at h1 h2
    have a := hlt _ (hne k)
    have b := hlt _ (hne l)
    rw [h1, eV.symm_apply_apply, eV.symm_apply_apply] at a
    rw [h2, eV.symm_apply_apply, eV.symm_apply_apply] at b
    simp only at a b
    omega
  let i : D → ℕ := fun d => Fintype.equivFin D d
  let S := {d // (∀ k, T k ≠ d ∧ T k ≠ Γ.rev d) ∧ i d < i (Γ.rev d)}
  let g : Fin (N - 1 + Fintype.card S) → D := fun k =>
    Fin.addCases T (fun s => ((Fintype.equivFin S).symm s).1) k
  let f : Fin (N - 1 + Fintype.card S) × Bool → D := fun x =>
    bif x.2 then g x.1 else Γ.rev (g x.1)
  have hginj : ∀ k l, g k = g l → k = l := fun k l => by
    induction k using Fin.addCases with
    | left k =>
      induction l using Fin.addCases with
      | left l => simpa [g] using hTinj k l
      | right l =>
        exact fun e => absurd (by simpa [g] using e) (((Fintype.equivFin S).symm l).2.1 k).1
    | right k =>
      induction l using Fin.addCases with
      | left l =>
        exact fun e => absurd (by simpa [g] using e.symm) (((Fintype.equivFin S).symm k).2.1 l).1
      | right l => simp [g, ← Subtype.ext_iff]
  have hgrev : ∀ k l, g k ≠ Γ.rev (g l) := fun k l => by
    induction k using Fin.addCases with
    | left k =>
      induction l using Fin.addCases with
      | left l => simpa [g] using hTrev k l
      | right l => simpa [g] using (((Fintype.equivFin S).symm l).2.1 k).2
    | right k =>
      induction l using Fin.addCases with
      | left l =>
        simp only [g, Fin.addCases_left, Fin.addCases_right]
        intro e
        exact (((Fintype.equivFin S).symm k).2.1 l).2 (by rw [e, Γ.rev_rev])
      | right l =>
        simp only [g, Fin.addCases_right]
        intro e
        have h1 := ((Fintype.equivFin S).symm k).2.2
        have h2 := ((Fintype.equivFin S).symm l).2.2
        rw [e, Γ.rev_rev] at h1
        omega
  have hbij : Function.Bijective f := by
    refine ⟨?_, fun d => ?_⟩
    · rintro ⟨k, _ | _⟩ ⟨l, _ | _⟩ e
      · have e' := congrArg Γ.rev (show Γ.rev (g k) = Γ.rev (g l) from e)
        rw [Γ.rev_rev, Γ.rev_rev] at e'
        rw [hginj k l e']
      · exact absurd (show g l = Γ.rev (g k) from e.symm) (hgrev l k)
      · exact absurd (show g k = Γ.rev (g l) from e) (hgrev k l)
      · rw [hginj k l e]
    · by_cases h1 : ∃ k, T k = d
      · obtain ⟨k, rfl⟩ := h1
        exact ⟨(Fin.castAdd _ k, true), by simp [f, g]⟩
      by_cases h2 : ∃ k, T k = Γ.rev d
      · obtain ⟨k, hk⟩ := h2
        exact ⟨(Fin.castAdd _ k, false), by simp [f, g, hk, Γ.rev_rev]⟩
      have hd' : i d ≠ i (Γ.rev d) := fun e =>
        Γ.rev_ne d ((Fintype.equivFin D).injective (Fin.ext e)).symm
      push Not at h1 h2
      rcases lt_or_gt_of_ne hd' with hd | hd
      · exact ⟨(Fin.natAdd _ (Fintype.equivFin S ⟨d, fun k => ⟨h1 k, h2 k⟩, hd⟩), true),
          by simp [f, g]⟩
      · exact ⟨(Fin.natAdd _ (Fintype.equivFin S ⟨Γ.rev d,
          fun k => ⟨h2 k, by rw [Γ.rev_rev]; exact h1 k⟩, by rwa [Γ.rev_rev]⟩), false),
          by simp [f, g, Γ.rev_rev]⟩
  have htree : ∀ k : Fin (N - 1 + Fintype.card S), ∀ hk : (k : ℕ) + 1 < N,
      g k = T ⟨k, by omega⟩ := fun k hk => by
    conv_lhs => rw [show k = Fin.castAdd _ ⟨k, by omega⟩ from Fin.ext rfl]
    exact Fin.addCases_left _
  refine ⟨N, _, eV, Equiv.ofBijective f hbij, hpos, by omega,
    fun k b => by cases b <;> simp [f, Γ.rev_rev], fun k hk => ?_, fun d => ⟨?_, ?_⟩⟩
  · have hp : g k = Γ.parent _ (hne ⟨k, by omega⟩) := htree k hk
    have := hlt _ (hne ⟨k, by omega⟩)
    simp only [Equiv.ofBijective_apply, f, cond_true, hp, GraphGroup.tgt, Γ.src_rev_parent,
      Equiv.symm_apply_apply] at this ⊢
    exact ⟨Nat.lt_succ_iff.1 this, trivial⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨k, hk⟩ := hT v hv
    exact ⟨⟨k, by omega⟩, show (k : ℕ) + 1 < N by omega,
      hk.symm.trans (htree ⟨k, by omega⟩ (show (k : ℕ) + 1 < N by omega)).symm⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨_, hne ⟨k, by omega⟩, (htree k hk).symm⟩

end LowDimensionalTopology.GraphGroup

end
