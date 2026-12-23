/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.CabledKernel
import Canon.Lemmas.SkeinStructure.LoopExpansion.CrossingChange.SelfTwist

/-!
# The ring above a changed crossing

The element of a ring on three places, cabled to a band of two edges and the two edges of a ring
with a bead on the downward one, is the factor of this ring with the powers of the chord of the
band.  A power of the crossing element of the band is the exponential of a multiple of this chord.

## Main results

* `SkeinStructure.LoopExpansion.isRingFactor_band`: the factor of the ring.
* `SkeinStructure.LoopExpansion.component_pullU_rMatrix_zpow`: the terms of the power.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi Jacobi.TangleSpace StrandChord StrandChord.CompletedChordAlgebra GradedCompletion

variable {k : Type*} [Field k] [CharZero k] {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}
  {u : ι → Bool} {comp : ι → Fin (m + 1)} {o : Fin (m + 1) → List ι}

/-- **The factor of a ring round a band.**  The edges `e 0` and `e 1` are those of the band, the
edges `e 2` and `e 3` those of the ring. -/
theorem isRingFactor_band (hc : IsCutting o) (ho : ∀ s, s ∈ o (comp s)) {i : Fin m}
    {e : Fin 4 → ι} {f : ι → Option (Fin 4)} (hf : Function.IsPartialInv e f)
    (h0 : comp (e 0) ≠ i.succ) (h1 : comp (e 1) ≠ i.succ)
    (hring : ∀ s, comp s = i.succ ↔ s = e 2 ∨ s = e 3) (hu2 : u (e 2) = false)
    (hu3 : u (e 3) = true) (R : CompletedChordAlgebra k (Fin 3))
    (β : CompletedChordAlgebra k (Fin 1))
    (hX : ∀ d, ringClass (component (ChordAlgebra.degreePart k (Fin 3)) d
        (R * CompletedChordAlgebra.pull k (beadOn 1) β)) -
      colourToStrand (component (degreePart k (besideColour (Fin 1))) d
        (kernel k (besideColour (Fin 1)) (some 0) none (Option.some_ne_none 0)
          (besideColour_none (Fin 1)))) ∈
        rotationDefects k (fun _ : Option (Fin 1) => SiteKind.interval) none) :
    IsRingFactor u comp o i
      (CompletedChordAlgebra.pull k (fun s => (f s).bind ![some 0, some 0, some 1, some 2]) R *
        CompletedChordAlgebra.pull k (beadOn (e 2)) β)
      fun n => CompletedChordAlgebra.pull k (fun s => (f s).bind ![some 0, some 0, none, none])
        (CompletedChordAlgebra.ofDiagram k ((Diagram.chord (0 : Fin 1) 0) ^ n)) := by
  have hfe : ∀ j, f (e j) = some j := fun j => (hf j _).2 rfl
  have hinj : ∀ j j', e j = e j' → j = j' := fun j j' h =>
    Option.some.inj ((hfe j).symm.trans ((congrArg f h).trans (hfe j')))
  set cab : ι → Option (Fin 3) := fun s => (f s).bind ![some 0, some 0, some 1, some 2]
  set band : ι → Option (Fin 1) := fun s => (f s).bind ![some 0, some 0, none, none]
  have hbead : CompletedChordAlgebra.pull k cab (CompletedChordAlgebra.pull k (beadOn 1) β) =
      CompletedChordAlgebra.pull k (beadOn (e 2)) β := by
    rw [CompletedChordAlgebra.pull_pull]
    congr 2
    funext s
    rcases hs : f s with _ | j
    · have : s ≠ e 2 := fun h => by simp [h, hfe] at hs
      simp [cab, hs, beadOn, this]
    · obtain rfl := (hf j s).1 hs
      have h2 : e j = e 2 ↔ j = 2 := ⟨hinj _ _, congrArg e⟩
      simp only [cab, hs, Option.bind_some]
      fin_cases j <;> simp_all [beadOn]
  set b : {s // comp s ≠ i.succ} → Option (Fin 1) := fun t => band t.1
  have hband : band = fun s =>
      (if h : comp s ≠ i.succ then some (⟨s, h⟩ : {s // comp s ≠ i.succ}) else none).bind b := by
    funext s
    by_cases hs : comp s ≠ i.succ
    · simp [hs, b]
    · rw [dif_neg hs]
      rcases (hring s).1 (not_not.1 hs) with rfl | rfl <;> simp [band, hfe]
  have hcab : ∀ t : {s // comp s ≠ i.succ}, cab t.1 = (b t).map fun _ => 0 := by
    rintro ⟨s, hs⟩
    rcases hj : f s with _ | j
    · simp [cab, b, band, hj]
    · obtain rfl := (hf j s).1 hj
      have h2 : j ≠ 2 := fun h => hs ((hring _).2 (Or.inl (congrArg e h)))
      have h3 : j ≠ 3 := fun h => hs ((hring _).2 (Or.inr (congrArg e h)))
      simp only [cab, b, band, hj, Option.bind_some]
      fin_cases j <;> simp_all
  have hP : (o i.succ).IsRotated [e 2, e 3] := by
    have hne : e 2 ≠ e 3 := fun h => absurd (hinj _ _ h) (by decide)
    have hp : (o i.succ).Perm [e 2, e 3] :=
      (List.perm_ext_iff_of_nodup (hc.nodup _) (by simp [hne])).2 fun s => by
        rw [mem_ring_iff hc ho, hring]
        simp
    have hlen := hp.length_eq
    match hl : o i.succ, hlen with
    | [a, c], _ =>
      rw [hl] at hp
      have ha : a = e 2 ∨ a = e 3 := by simpa using hp.mem_iff.1 (List.mem_cons_self ..)
      have hc' : c = e 2 ∨ c = e 3 := by simpa using hp.mem_iff.1 (by simp : c ∈ [a, c])
      have hac : a ≠ c := by simpa using hp.nodup_iff.2 (by simp [hne] : [e 2, e 3].Nodup)
      rcases ha with rfl | rfl <;> rcases hc' with rfl | rfl
      all_goals first
        | exact absurd rfl hac
        | exact List.IsRotated.refl _
        | exact ⟨1, rfl⟩
  rw [← hbead, ← map_mul, hband]
  exact isRingFactor_pull hc ho (isRingPieces_offRing hc ho i.succ) hP hu2 hu3
    (by simp [cab, hfe]) (by simp [cab, hfe]) hcab _ hX

omit [CharZero k] in
/-- **The terms of a power of the crossing element of a band.** -/
theorem component_pullU_rMatrix_zpow [Algebra ℚ k] (band : ι → Option (Fin 1)) (z : ℤ) (d : ℕ) :
    component (ChordAlgebra.degreePart k ι) d
        (pullU k band (rMatrix k (0 : Fin 1) 0 ^ z)).val =
      (algebraMap ℚ k (z / 2) ^ d / d.factorial) • component (ChordAlgebra.degreePart k ι) d
        (CompletedChordAlgebra.pull k band
          (CompletedChordAlgebra.ofDiagram k ((Diagram.chord (0 : Fin 1) 0) ^ d))) := by
  rw [val_pullU, val_rMatrix_zpow, component_exp_smul_band,
    CompletedChordAlgebra.component_pull, CompletedChordAlgebra.component_ofDiagram,
    if_pos (Diagram.degree_chord_pow 0 0 d).symm, map_pow (ChordAlgebra.of k (Fin 1)), map_inv₀,
    map_natCast, inv_mul_eq_div]

omit [CharZero k] in
/-- The power of the chord of a band has one degree. -/
theorem component_pull_ofDiagram_chord_pow_of_ne (band : ι → Option (Fin 1)) {n d : ℕ}
    (hd : d ≠ n) : component (ChordAlgebra.degreePart k ι) d (CompletedChordAlgebra.pull k band
      (CompletedChordAlgebra.ofDiagram k ((Diagram.chord (0 : Fin 1) 0) ^ n))) = 0 := by
  rw [CompletedChordAlgebra.component_pull, CompletedChordAlgebra.component_ofDiagram,
    if_neg (by rw [Diagram.degree_chord_pow]; exact hd), map_zero]

end SkeinStructure.LoopExpansion

end
