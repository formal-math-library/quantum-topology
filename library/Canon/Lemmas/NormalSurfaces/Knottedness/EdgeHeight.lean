/-
Heights along all edges from heights along the boundary.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.GapValue
import Canon.Lemmas.NormalSurfaces.Knottedness.HeightPattern

/-!
# Heights along the edges

Let values at the corners be given that agree round each corner and across gluing. Values along the
edges of the boundary that change by one at points and start and end at the values of the corners
are those of a height along all edges: an edge without boundary falls from the value at its tail
to zero and rises to that at its head.

## Main results

* `PatternedComplex.exists_edgeHeight`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable {C : PatternedComplex} {count : Fin C.size → ℕ}

/-- What is kept by flipping and by gluing holds on whole classes of darts. -/
theorem iff_of_circleSetoid {S : Fin C.size → Prop}
    (hstep : ∀ d, S d → S (C.flip d) ∧ S (C.glue d)) {d d' : Fin C.size}
    (hdd : circleSetoid C.flip C.glue d d') : S d ↔ S d' := by
  induction hdd with
  | rel u u' e =>
    rcases e with rfl | rfl
    · exact ⟨fun h => (hstep u h).1, fun h => C.flip_flip u ▸ (hstep _ h).1⟩
    · exact ⟨fun h => (hstep u h).2, fun h => C.glue_glue u ▸ (hstep _ h).2⟩
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- A circle of darts has a boundary dart, or only glued ones. -/
private theorem exists_or_forall_glued (d : Fin C.size) :
    (∃ e, C.kind e ≠ .glued ∧ circleSetoid C.flip C.glue d e) ∨
      ∀ e, circleSetoid C.flip C.glue d e → C.kind e = .glued := by
  by_cases h : ∃ e, C.kind e ≠ .glued ∧ circleSetoid C.flip C.glue d e
  · exact .inl h
  · exact .inr fun e he => by_contra fun hk => h ⟨e, hk, he⟩

section Values

variable (hflip : ∀ d, count (C.flip d) = count d) (hglue : ∀ d, count (C.glue d) = count d)
  {G : Place count → ℤ}
  (hGflip : ∀ x y : Place count, y.1 = C.flip x.1 → x.2.1 + y.2.1 = count x.1 → G y = G x)
  (hGglue : ∀ x y : Place count, C.kind x.1 = .glued → y.1 = C.glue x.1 →
    x.2.1 + y.2.1 = count x.1 → G y = G x)
include hflip hglue hGflip hGglue

/-- A gap seen on a flipped or glued dart is one of the dart. -/
private theorem exists_place_back {d : Fin C.size} {y : Place count}
    (hy : y.1 = C.flip d ∨ (C.kind d = .glued ∧ y.1 = C.glue d)) :
    ∃ x : Place count, x.1 = d ∧ x.2.1 + y.2.1 = count d ∧ G y = G x := by
  have hlt : y.2.1 < count d + 1 := lt_of_lt_of_eq y.2.2 <| by
    rcases hy with e | ⟨-, e⟩ <;> rw [e]
    exacts [by rw [hflip], by rw [hglue]]
  refine ⟨⟨d, ⟨count d - y.2.1, by omega⟩⟩, rfl, by simp only; omega, ?_⟩
  rcases hy with e | ⟨hk, e⟩
  exacts [hGflip _ y e (by simp only; omega), hGglue _ y hk e (by simp only; omega)]

/-- Values that come from boundary heights, or from distances on the other edges, are never
negative and change by one at a point. -/
private theorem nonneg_and_step {gc : Fin C.size → ℤ} {v : Fin C.size → ℕ → ℤ}
    (hGv : ∀ x, C.kind x.1 ≠ .glued → G x = v x.1 x.2.1)
    (hGw : ∀ x : Place count, (∀ e, circleSetoid C.flip C.glue x.1 e → C.kind e = .glued) →
      G x = |(x.2.1 : ℤ) - gc x.1|)
    (hstep : ∀ e, C.kind e ≠ .glued → ∀ i < count e, v e (i + 1) = v e i + 1 ∨
      v e (i + 1) = v e i - 1)
    (hnn : ∀ e, C.kind e ≠ .glued → ∀ i ≤ count e, 0 ≤ v e i) :
    ∀ d, (∀ x : Place count, x.1 = d → 0 ≤ G x) ∧
      ∀ x y : Place count, x.1 = d → y.1 = d → y.2.1 = x.2.1 + 1 →
        G y = G x + 1 ∨ G y = G x - 1 := by
  let S : Fin C.size → Prop := fun d => (∀ x : Place count, x.1 = d → 0 ≤ G x) ∧
    ∀ x y : Place count, x.1 = d → y.1 = d → y.2.1 = x.2.1 + 1 →
      G y = G x + 1 ∨ G y = G x - 1
  have hrev : ∀ d d', (d' = C.flip d ∨ (C.kind d = .glued ∧ d' = C.glue d)) → S d → S d' := by
    intro d d' hd' hS
    have hb : ∀ y : Place count, y.1 = d' →
        ∃ x : Place count, x.1 = d ∧ x.2.1 + y.2.1 = count d ∧ G y = G x := fun y hy =>
      exists_place_back hflip hglue hGflip hGglue (by rw [hy]; exact hd')
    refine ⟨fun y hy => ?_, fun x y hx hy hxy => ?_⟩
    · obtain ⟨x, hx, -, he⟩ := hb y hy
      exact he ▸ hS.1 x hx
    · obtain ⟨x', hx', hsx, hex⟩ := hb x hx
      obtain ⟨y', hy', hsy, hey⟩ := hb y hy
      have := hS.2 y' x' hy' hx' (by omega)
      omega
  intro d
  rcases exists_or_forall_glued d with ⟨e, he, hde⟩ | hb
  · refine (iff_of_circleSetoid (S := S) (fun u hu => ⟨hrev u _ (.inl rfl) hu, ?_⟩) hde).2
      ⟨fun x hx => ?_, fun x y hx hy hxy => ?_⟩
    · by_cases hk : C.kind u = .glued
      · exact hrev u _ (.inr ⟨hk, rfl⟩) hu
      · rwa [C.glue_eq_self hk]
    · have : x.2.1 < count e + 1 := lt_of_lt_of_eq x.2.2 (by rw [hx])
      rw [hGv x (by rwa [hx]), show v x.1 x.2.1 = v e x.2.1 from congrArg (fun u => v u _) hx]
      exact hnn e he _ (by omega)
    · have : y.2.1 < count e + 1 := lt_of_lt_of_eq y.2.2 (by rw [hy])
      rw [hGv x (by rwa [hx]), hGv y (by rwa [hy]),
        show v x.1 x.2.1 = v e x.2.1 from congrArg (fun u => v u _) hx,
        show v y.1 y.2.1 = v e (x.2.1 + 1) from congrArg₂ v hy hxy]
      exact hstep e he _ (by omega)
  · refine ⟨fun x hx => by rw [hGw x (by rwa [hx])]; exact abs_nonneg _,
      fun x y hx hy hxy => ?_⟩
    rw [hGw x (by rwa [hx]), hGw y (by rwa [hy]), show gc x.1 = gc d from congrArg gc hx,
      show gc y.1 = gc d from congrArg gc hy, hxy]
    push_cast
    rcases le_or_gt (gc d) x.2.1 with hle | hlt
    · rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]
      omega
    · rw [abs_of_nonpos (by omega), abs_of_nonpos (by omega)]
      omega

end Values

/-- **Heights along all edges from those along the boundary.** -/
theorem exists_edgeHeight (hflip : ∀ d, count (C.flip d) = count d)
    (hglue : ∀ d, count (C.glue d) = count d) {gc : Fin C.size → ℤ} (hgc0 : ∀ d, 0 ≤ gc d)
    (hrot : ∀ d, gc (C.rot d) = gc d)
    (hgcglue : ∀ d, C.kind d = .glued → gc (C.next (C.glue d)) = gc d)
    {v : Fin C.size → ℕ → ℤ}
    (hzero : ∀ e, C.kind e ≠ .glued → v e 0 = gc e)
    (hlast : ∀ e, C.kind e ≠ .glued → v e (count e) = gc (C.flip e))
    (hmate : ∀ e, C.kind e ≠ .glued → ∀ i ≤ count e,
      v (C.boundaryMate e) (count e - i) = v e i)
    (hstep : ∀ e, C.kind e ≠ .glued → ∀ i < count e, v e (i + 1) = v e i + 1 ∨
      v e (i + 1) = v e i - 1)
    (hnn : ∀ e, C.kind e ≠ .glued → ∀ i ≤ count e, 0 ≤ v e i)
    (hbridge : ∀ d, (∀ e, circleSetoid C.flip C.glue d e → C.kind e = .glued) →
      (count d : ℤ) = gc d + gc (C.flip d)) :
    ∃ G : Place count → ℤ, IsHeight G ∧ (∀ x, 0 ≤ G x) ∧
      (∀ x y : Place count, y.1 = C.flip x.1 → x.2.1 + y.2.1 = count x.1 → G y = G x) ∧
      (∀ x y : Place count, C.kind x.1 = .glued → y.1 = C.glue x.1 →
        x.2.1 + y.2.1 = count x.1 → G y = G x) ∧
      (∀ x, C.kind x.1 ≠ .glued → G x = v x.1 x.2.1) ∧
      ∀ x : Place count, (∀ e, circleSetoid C.flip C.glue x.1 e → C.kind e = .glued) →
        G x = |(x.2.1 : ℤ) - gc x.1| := by
  have hhead : ∀ d, gc (C.next d) = gc (C.flip d) := fun d => by rw [next_apply, hrot]
  have hglueHead : ∀ d, C.kind d = .glued →
      gc (C.glue d) = gc (C.flip d) ∧ gc (C.flip (C.glue d)) = gc d := fun d hd => by
    have h₁ := hgcglue (C.glue d) (by rw [C.kind_glue, hd])
    rw [C.glue_glue, hhead] at h₁
    exact ⟨h₁.symm, by rw [← hhead]; exact hgcglue d hd⟩
  obtain ⟨G, hGflip, hGglue, hGv, hGw⟩ := exists_gapValue hflip hglue
    (fun x => v x.1 x.2.1) (fun x => |(x.2.1 : ℤ) - gc x.1|)
    (fun x y hx hy hsum => by
      show v y.1 y.2.1 = v x.1 x.2.1
      rw [← hmate x.1 hx x.2.1 (by omega)]
      exact congrArg₂ v hy (by omega))
    (fun x y hx hy hsum => by
      have hc := hbridge x.1 hx
      have hy' : gc y.1 = gc (C.flip x.1) := by
        rcases hy with e | e <;> rw [e]
        exact (hglueHead _ (hx x.1 (Setoid.refl' _ _))).1
      have hs : (x.2.1 : ℤ) + y.2.1 = count x.1 := by exact_mod_cast hsum
      show |(y.2.1 : ℤ) - gc y.1| = |(x.2.1 : ℤ) - gc x.1|
      rw [hy', show (y.2.1 : ℤ) - gc (C.flip x.1) = -((x.2.1 : ℤ) - gc x.1) by omega, abs_neg])
  -- the values at the two ends of an edge
  have hends : ∀ d (x : Place count), x.1 = d →
      (x.2.1 = 0 → G x = gc d) ∧ (x.2.1 = count d → G x = gc (C.flip d)) := by
    let E : Fin C.size → Prop := fun d => ∀ x : Place count, x.1 = d →
      (x.2.1 = 0 → G x = gc d) ∧ (x.2.1 = count d → G x = gc (C.flip d))
    have hE : ∀ d, E d → E (C.flip d) ∧ E (C.glue d) := by
      intro d hd
      refine ⟨fun y hy => ?_, ?_⟩
      · obtain ⟨x, hx, hsum, he⟩ := exists_place_back hflip hglue hGflip hGglue (d := d) (.inl hy)
        refine ⟨fun h0 => ?_, fun h1 => ?_⟩
        · rw [he]; exact (hd x hx).2 (by omega)
        · rw [he, C.flip_flip]; rw [hflip] at h1; exact (hd x hx).1 (by omega)
      · by_cases hk : C.kind d = .glued
        · intro y hy
          obtain ⟨x, hx, hsum, he⟩ := exists_place_back hflip hglue hGflip hGglue (d := d) (.inr ⟨hk, hy⟩)
          refine ⟨fun h0 => ?_, fun h1 => ?_⟩
          · rw [he, (hglueHead d hk).1]; exact (hd x hx).2 (by omega)
          · rw [he, (hglueHead d hk).2]; rw [hglue] at h1; exact (hd x hx).1 (by omega)
        · rwa [C.glue_eq_self hk]
    intro d
    rcases exists_or_forall_glued d with ⟨e, he, hde⟩ | hb
    · refine (iff_of_circleSetoid hE hde).2 fun x hx => ?_
      rw [hGv x (by rwa [hx]), show v x.1 x.2.1 = v e x.2.1 from congrArg (fun u => v u _) hx]
      exact ⟨fun h0 => h0 ▸ hzero e he, fun h1 => h1 ▸ hlast e he⟩
    · intro x hx
      rw [hGw x (by rwa [hx]), show gc x.1 = gc d from congrArg gc hx]
      have hc := hbridge d hb
      have h0 := hgc0 d
      have h1 := hgc0 (C.flip d)
      refine ⟨fun e => ?_, fun e => ?_⟩ <;> rw [e]
      · rw [Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg h0]
      · rw [hc, add_sub_cancel_left, abs_of_nonneg h1]
  have hedge := fun d => nonneg_and_step hflip hglue hGflip hGglue hGv hGw hstep hnn d
  refine ⟨G, ⟨fun d => ?_, fun p => ?_⟩, fun x => (hedge x.1).1 x rfl, hGflip, hGglue, hGv, hGw⟩
  · rw [(hends (C.next d) _ rfl).1 rfl, (hends d _ rfl).2 rfl, hhead]
  · exact (hedge p.1).2 p.before p.place rfl rfl rfl

end NormalSurfaces.Knottedness.PatternedComplex
