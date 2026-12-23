import Canon.StandardForms.AssociatorIndependence

/-!
# Reading the pieces off lists of points

When strands are glued to intervals and circles in the order of lists of points, one list for
each line, the series on the skeleton does not see from which of its points a circle is listed.

## Main results

* `StandardForms.AssociatorIndependence.mk_glue_eq_of_isRotated`: lists that differ by rotations
  on the circles give the same series.
-/

open StrandChord
open StrandChord.CompletedChordAlgebra (glue)

namespace StandardForms.AssociatorIndependence

variable {R : Type*} [CommRing R] {a c : ℕ} {ι α : Type*} [DecidableEq ι] [BEq α] [LawfulBEq α]

/-- The place of an entry in a list, from its place in the rotated list. -/
theorem idxOf_eq_rotate_add_mod {l : List α} (hl : l.Nodup) {x : α} (hx : x ∈ l) (m : ℕ) :
    l.idxOf x = ((l.rotate m).idxOf x + m) % l.length := by
  have hk := List.idxOf_lt_length_of_mem ((List.mem_rotate (n := m)).2 hx)
  have h := List.getElem_idxOf hk
  rw [List.getElem_rotate] at h
  conv_lhs => rw [← h, hl.idxOf_getElem]

/-- One circle is read from another of its points. -/
theorem mk_glue_update_rotate {comp : ι → Fin a ⊕ Fin c} {key : ι → α}
    (hkey : Function.Injective key) {o : Fin a ⊕ Fin c → List α} (ho : ∀ l, (o l).Nodup)
    (hmem : ∀ s, key s ∈ o (comp s)) (r : ι → Bool) (j : Fin c) (m : ℕ)
    (X : CompletedChordAlgebra R ι) :
    TangleSeries.mk (glue R (fun s => (comp s, (o (comp s)).idxOf (key s))) r X) =
      TangleSeries.mk (glue R (fun s => (comp s,
        (Function.update o (.inr j) ((o (.inr j)).rotate m) (comp s)).idxOf (key s))) r X) := by
  set L := o (.inr j) with hL
  set o' := Function.update o (.inr j) (L.rotate m) with ho'
  have hj : o' (.inr j) = L.rotate m := Function.update_self ..
  have hne : ∀ l, l ≠ .inr j → o' l = o l := fun l h => Function.update_of_ne h ..
  have hmem' : ∀ s, key s ∈ o' (comp s) := by
    intro s
    by_cases h : comp s = .inr j
    · rw [h, hj, List.mem_rotate, hL, ← h]
      exact hmem s
    · rw [hne _ h]
      exact hmem s
  have inj : ∀ (q : Fin a ⊕ Fin c → List α), (∀ s, key s ∈ q (comp s)) →
      Function.Injective fun s => (comp s, (q (comp s)).idxOf (key s)) := by
    intro q hq s t h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    rw [← h₁] at h₂
    exact hkey ((List.idxOf_inj (hq s)).1 h₂)
  -- the place before the rotation, from the place after it
  have place : ∀ s, comp s = .inr j → (o' (comp s)).idxOf (key s) < L.length ∧
      ((o (comp s)).idxOf (key s) = (o' (comp s)).idxOf (key s) + m % L.length ∨
        (o (comp s)).idxOf (key s) + L.length = (o' (comp s)).idxOf (key s) + m % L.length) ∧
      (o (comp s)).idxOf (key s) < L.length := by
    intro s h
    have hx : key s ∈ L := by rw [hL, ← h]; exact hmem s
    rw [h, hj, idxOf_eq_rotate_add_mod (ho _) hx m, ← Nat.add_mod_mod]
    have hk : (L.rotate m).idxOf (key s) < L.length :=
      (List.length_rotate L m) ▸ List.idxOf_lt_length_of_mem (List.mem_rotate.2 hx)
    refine ⟨hk, ?_, Nat.mod_lt _ (Nat.zero_lt_of_lt hk)⟩
    have hm : m % L.length < L.length := Nat.mod_lt _ (by omega)
    rcases lt_or_ge ((L.rotate m).idxOf (key s) + m % L.length) L.length with hlt | hge
    · exact .inl (Nat.mod_eq_of_lt hlt)
    · refine .inr ?_
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt] <;> omega
  refine (Submodule.Quotient.eq _).2 ?_
  simp only [seriesRotationRel, Submodule.mem_iInf, Submodule.mem_comap]
  refine fun d => glue_sub_glue_mem_rotationRel (j := j) (inj o hmem) (inj o' hmem') r
    {s | m % L.length ≤ (o (comp s)).idxOf (key s)} ?_ (fun _ => rfl) ?_ X d
  · intro s t hs ht hst htt
    simp only [Set.mem_ofPred_eq] at hst htt
    have := place s hs
    have := place t ht
    simp only
    omega
  · intro s t hst hlt hside
    simp only [Set.mem_ofPred_eq] at hst hlt hside ⊢
    by_cases h : comp s = .inr j
    · have := place s h
      have := place t (hst ▸ h)
      have := hside h
      omega
    · rw [hne _ h, hne _ (hst ▸ h)]
      exact hlt

/-- **Circles may be read from any of their points.**  If the lists `o` and `o'` agree on the
intervals and differ by rotations on the circles, the strands glued in the orders of the two give
the same series on the skeleton. -/
theorem mk_glue_eq_of_isRotated {comp : ι → Fin a ⊕ Fin c} {key : ι → α}
    (hkey : Function.Injective key) {o o' : Fin a ⊕ Fin c → List α} (ho : ∀ l, (o l).Nodup)
    (hmem : ∀ s, key s ∈ o (comp s)) (harc : ∀ i, o' (.inl i) = o (.inl i))
    (hcirc : ∀ j, o (.inr j) ~r o' (.inr j)) (r : ι → Bool) :
    TangleSeries.mk ∘ₗ glue R (fun s => (comp s, (o (comp s)).idxOf (key s))) r =
      TangleSeries.mk ∘ₗ glue R (fun s => (comp s, (o' (comp s)).idxOf (key s))) r := by
  classical
  refine LinearMap.ext fun X => ?_
  let q : Finset (Fin c) → Fin a ⊕ Fin c → List α := fun S =>
    Sum.elim (fun i => o (.inl i)) fun j => if j ∈ S then o' (.inr j) else o (.inr j)
  have hq₀ : q ∅ = o := funext fun l => by cases l <;> simp [q]
  have hq₁ : q Finset.univ = o' := funext fun l => by
    cases l with
    | inl i => exact (harc i).symm
    | inr j => simp [q]
  have hrot : ∀ S j, (q S (.inr j) ~r o (.inr j)) := fun S j => by
    simp only [q, Sum.elim_inr]
    split_ifs
    · exact (hcirc j).symm
    · exact List.IsRotated.refl _
  have hnd : ∀ S l, (q S l).Nodup := fun S l => by
    cases l with
    | inl i => exact ho _
    | inr j => exact (hrot S j).nodup_iff.2 (ho _)
  have hm : ∀ S s, key s ∈ q S (comp s) := fun S s => by
    have h := hmem s
    cases hs : comp s with
    | inl i => rw [hs] at h; exact h
    | inr j => rw [hs] at h; exact (hrot S j).mem_iff.2 h
  have key' : ∀ S, TangleSeries.mk (glue R (fun s => (comp s, (o (comp s)).idxOf (key s))) r X) =
      TangleSeries.mk (glue R (fun s => (comp s, (q S (comp s)).idxOf (key s))) r X) := by
    intro S
    induction S using Finset.induction_on with
    | empty => rw [hq₀]
    | insert j S hjS ih =>
      obtain ⟨m, hjm⟩ := hcirc j
      have hq : q (insert j S) = Function.update (q S) (.inr j) ((q S (.inr j)).rotate m) := by
        funext l
        cases l with
        | inl i => rw [Function.update_of_ne Sum.inl_ne_inr]; rfl
        | inr k =>
          by_cases hk : k = j
          · subst hk
            simp [q, hjS, hjm]
          · rw [Function.update_of_ne (fun h => hk (Sum.inr_injective h))]
            simp [q, hk]
      rw [ih, hq]
      exact mk_glue_update_rotate hkey (hnd S) (hm S) r j m X
  simpa [hq₁] using key' Finset.univ

end StandardForms.AssociatorIndependence
