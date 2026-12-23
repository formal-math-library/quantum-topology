/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Pattern.Restrict

/-!
# The regions after filling

Filling points of a state joins regions only through neighbours: two coloured points of a face lie
in one region of the filled state exactly when a chain of old regions and of coloured neighbours
connects them (`NormalSurfaces.State.rel_fill_iff`).  The point is that such chains never cross,
`NormalSurfaces.eqvGen_of_crossing`.
-/

open Relation

namespace NormalSurfaces

/-- The sides of a chord do not depend on which of two chords is read as the chord, when the four
ends differ. -/
theorem SameSide.flip {p q r s : ℕ} (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s)
    (h : SameSide p q r s) : SameSide r s p q := by
  unfold SameSide at h ⊢
  omega

/-- Two chords with a common end make up the chord of their other ends. -/
theorem SameSide.concat {a b c r s : ℕ} (h : SameSide a b r s) (h' : SameSide b c r s) :
    SameSide a c r s := by
  unfold SameSide at h h' ⊢
  by_cases h1 : a < r <;> by_cases h2 : b < r <;> by_cases h3 : c < r <;> by_cases h4 : a < s <;>
    by_cases h5 : b < s <;> by_cases h6 : c < s <;>
    simp_all <;> omega

/-- A walk across a chord meets one of its ends or has a step across it. -/
theorem exists_step_across {α : Type*} {S : α → α → Prop} {k : α → ℕ} {r s : α} {a b : α}
    (h : EqvGen S a b) :
    ¬ SameSide (k a) (k b) (k r) (k s) →
      (EqvGen S a r ∨ EqvGen S a s) ∨
        ∃ x y, S x y ∧ EqvGen S a x ∧ x ≠ r ∧ x ≠ s ∧ y ≠ r ∧ y ≠ s ∧
          ¬ SameSide (k x) (k y) (k r) (k s) := by
  induction h with
  | rel a b hab =>
    intro hc
    by_cases har : a = r
    · exact Or.inl (Or.inl (har ▸ EqvGen.refl a))
    by_cases has : a = s
    · exact Or.inl (Or.inr (has ▸ EqvGen.refl a))
    by_cases hbr : b = r
    · exact Or.inl (Or.inl (hbr ▸ EqvGen.rel a b hab))
    by_cases hbs : b = s
    · exact Or.inl (Or.inr (hbs ▸ EqvGen.rel a b hab))
    exact Or.inr ⟨a, b, hab, EqvGen.refl a, har, has, hbr, hbs, hc⟩
  | refl a => exact fun hc => absurd (sameSide_self _ _ _) hc
  | symm a b hab ih =>
    intro hc
    have hba := EqvGen.symm _ _ hab
    rcases ih (fun e => hc e.swap) with (e | e) | ⟨x, y, hxy, hax, hrest⟩
    · exact Or.inl (Or.inl (EqvGen.trans _ _ _ hba e))
    · exact Or.inl (Or.inr (EqvGen.trans _ _ _ hba e))
    · exact Or.inr ⟨x, y, hxy, EqvGen.trans _ _ _ hba hax, hrest⟩
  | trans a b c hab hbc ih₁ ih₂ =>
    intro hc
    by_cases h₁ : SameSide (k a) (k b) (k r) (k s)
    · have h₂ : ¬ SameSide (k b) (k c) (k r) (k s) := fun h₂ => hc (h₁.concat h₂)
      rcases ih₂ h₂ with (e | e) | ⟨x, y, hxy, hbx, hrest⟩
      · exact Or.inl (Or.inl (EqvGen.trans _ _ _ hab e))
      · exact Or.inl (Or.inr (EqvGen.trans _ _ _ hab e))
      · exact Or.inr ⟨x, y, hxy, EqvGen.trans _ _ _ hab hbx, hrest⟩
    · exact ih₁ h₁

/-- **Chains without crossing steps do not cross.** -/
theorem eqvGen_of_crossing {α : Type*} {S : α → α → Prop} {k : α → ℕ}
    (hk : ∀ ⦃x y u⦄, S x y → ∀ ⦃v⦄, S u v → x ≠ u → x ≠ v → y ≠ u → y ≠ v →
      ¬ SameSide (k x) (k y) (k u) (k v) → EqvGen S x u)
    (hinj : Function.Injective k)
    {a b r s : α} (hab : EqvGen S a b) (hrs : EqvGen S r s)
    (hc : ¬ SameSide (k a) (k b) (k r) (k s)) : EqvGen S a r := by
  rcases exists_step_across (r := r) (s := s) hab hc with
    (e | e) | ⟨x, y, hxy, hax, hxr, hxs, hyr, hys, hc'⟩
  · exact e
  · exact EqvGen.trans _ _ _ e (EqvGen.symm _ _ hrs)
  have hc'' : ¬ SameSide (k r) (k s) (k x) (k y) := fun e =>
    hc' (e.flip (hinj.ne hxr.symm) (hinj.ne hyr.symm) (hinj.ne hxs.symm) (hinj.ne hys.symm))
  rcases exists_step_across (r := x) (s := y) hrs hc'' with
    (e | e) | ⟨u, v, huv, hru, hux, huy, hvx, hvy, huv'⟩
  · exact EqvGen.trans _ _ _ hax (EqvGen.symm _ _ e)
  · exact EqvGen.trans _ _ _ hax (EqvGen.trans _ _ _ (EqvGen.rel _ _ hxy) (EqvGen.symm _ _ e))
  · exact EqvGen.trans _ _ _ hax
      (EqvGen.trans _ _ _ (EqvGen.symm _ _ (hk huv hxy hux huy hvx hvy huv'))
        (EqvGen.symm _ _ hru))

namespace Point

variable {N : ℕ}

/-- No chord between other points of the face separates two neighbours. -/
theorem sameSide_of_adj {a : Fin 4} {p q r s : Point N} (hp : p.OnFace a) (hq : q.OnFace a)
    (hr : r.OnFace a) (hs : s.OnFace a) (hrs : r.Adj s) (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s) : SameSide (p.key a) (q.key a) (r.key a) (s.key a) := by
  have hpr : p.key a ≠ r.key a := fun e => hpr (key_injective hp hr e)
  have hps : p.key a ≠ s.key a := fun e => hps (key_injective hp hs e)
  have hqr : q.key a ≠ r.key a := fun e => hqr (key_injective hq hr e)
  have hqs : q.key a ≠ s.key a := fun e => hqs (key_injective hq hs e)
  have hpK := key_lt hp
  have hqK := key_lt hq
  rcases key_of_adj hr hs hrs with e | e | ⟨e, e'⟩ | ⟨e, e'⟩
  · rw [e] at hps hqs ⊢
    exact sameSide_succ hpr hqr hps hqs
  · rw [e] at hpr hqr ⊢
    exact (sameSide_succ hps hqs hpr hqr).symm
  · have := sameSide_wrap hpK hqK (by omega) (by omega) (by omega) (by omega)
    rwa [← e', Nat.add_sub_cancel, ← e] at this
  · have := sameSide_wrap hpK hqK (by omega) (by omega) (by omega) (by omega)
    rw [← e', Nat.add_sub_cancel, ← e] at this
    exact this.symm

end Point

namespace State

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ} (Q : State g N) {P : τ → Set (Point N)}

/-- One step in a face of a state with the points `P` filled in: an old region, or two coloured
neighbours. -/
def FillStep (P : τ → Set (Point N)) (f : τ × Fin 4) (x y : Point N) : Prop :=
  Q.rel f x y ∨ x.OnFace f.2 ∧ y.OnFace f.2 ∧ x.Adj y ∧
    (x ∈ Q.pts f.1 ∨ x ∈ P f.1) ∧ (y ∈ Q.pts f.1 ∨ y ∈ P f.1)

/-- The ends of a step are coloured points of the face after filling. -/
theorem FillStep.mem {Q : State g N} {f : τ × Fin 4} {x y : Point N} (h : Q.FillStep P f x y) :
    (x.OnFace f.2 ∧ (x ∈ Q.pts f.1 ∨ x ∈ P f.1)) ∧
      (y.OnFace f.2 ∧ (y ∈ Q.pts f.1 ∨ y ∈ P f.1)) := by
  rcases h with h | ⟨hx, hy, -, hxm, hym⟩
  · obtain ⟨hx, hy, hxm, hym⟩ := Q.rel_mem' h
    exact ⟨⟨hx, Or.inl hxm⟩, hy, Or.inl hym⟩
  · exact ⟨⟨hx, hxm⟩, hy, hym⟩

/-- A chain of steps stays at coloured points of the face, unless it stands still. -/
theorem eqvGen_fillStep_mem {f : τ × Fin 4} {x y : Point N}
    (h : EqvGen (Q.FillStep P f) x y) :
    x = y ∨ (x.OnFace f.2 ∧ (x ∈ Q.pts f.1 ∨ x ∈ P f.1)) ∧
      (y.OnFace f.2 ∧ (y ∈ Q.pts f.1 ∨ y ∈ P f.1)) := by
  induction h with
  | rel x y h => exact Or.inr h.mem
  | refl x => exact Or.inl rfl
  | symm x y _ ih => exact ih.imp Eq.symm And.symm
  | trans x y z _ _ ih ih' =>
    rcases ih with rfl | ⟨hx, hy⟩
    · exact ih'
    · rcases ih' with rfl | ⟨-, hz⟩
      · exact Or.inr ⟨hx, hy⟩
      · exact Or.inr ⟨hx, hz⟩

/-- Two steps that cross start in one region. -/
theorem eqvGen_of_fillStep_crossing {f : τ × Fin 4} {x y u v : Point N}
    (hxy : Q.FillStep P f x y) (huv : Q.FillStep P f u v) (hxu : x ≠ u) (hxv : x ≠ v)
    (hyu : y ≠ u) (hyv : y ≠ v)
    (hc : ¬ SameSide (x.key f.2) (y.key f.2) (u.key f.2) (v.key f.2)) :
    EqvGen (Q.FillStep P f) x u := by
  obtain ⟨⟨hx, -⟩, hy, -⟩ := hxy.mem
  obtain ⟨⟨hu, -⟩, hv, -⟩ := huv.mem
  rcases huv with h' | ⟨-, -, hadj, -, -⟩
  · rcases hxy with h | ⟨-, -, hadj, -, -⟩
    · exact EqvGen.rel _ _ (Or.inl (Q.noncrossing f x y u v h h' hc))
    · refine absurd ((Point.sameSide_of_adj hu hv hx hy hadj hxu.symm hyu.symm hxv.symm
        hyv.symm).flip ?_ ?_ ?_ ?_) hc <;> intro e
      · exact hxu (Point.key_injective hu hx e).symm
      · exact hyu (Point.key_injective hu hy e).symm
      · exact hxv (Point.key_injective hv hx e).symm
      · exact hyv (Point.key_injective hv hy e).symm
  · exact absurd (Point.sameSide_of_adj hx hy hu hv hadj hxu hxv hyu hyv) hc

/-- **The regions after filling** are the chains of old regions and coloured neighbours. -/
theorem rel_fill_iff (hP : IsGlueInvariant g P) {f : τ × Fin 4} {p q : Point N} :
    (Q.fill P hP).rel f p q ↔ p.OnFace f.2 ∧ (p ∈ Q.pts f.1 ∨ p ∈ P f.1) ∧
      EqvGen (Q.FillStep P f) p q := by
  constructor
  swap
  · rintro ⟨hp, hpm, h⟩
    induction h with
    | rel x y h =>
      rcases h with h | ⟨hx, hy, hadj, hxm, hym⟩
      · exact (Q.le_fill hP).2 f _ _ h
      · exact (Q.fill P hP).rel_adj f _ _ hx hy hadj ((Q.mem_fill_pts hP).2 hxm)
          ((Q.mem_fill_pts hP).2 hym)
    | refl x => exact (Q.fill P hP).rel_refl f _ hp ((Q.mem_fill_pts hP).2 hpm)
    | symm x y h ih =>
      refine (Q.fill P hP).rel_symm f _ _ ?_
      rcases Q.eqvGen_fillStep_mem h with rfl | h'
      · exact ih hp hpm
      · exact ih h'.1.1 h'.1.2
    | trans x y z hxy _ ih ih' =>
      refine (Q.fill P hP).rel_trans f _ y _ (ih hp hpm) ?_
      rcases Q.eqvGen_fillStep_mem hxy with rfl | h'
      · exact ih' hp hpm
      · exact ih' h'.2.1 h'.2.2
  intro h
  -- the chains form a state that contains the old one and the filled points
  let R : State g N :=
    { pts := fun t => {p | p ∈ Q.pts t ∨ p ∈ P t}
      rel := fun f p q => p.OnFace f.2 ∧ (p ∈ Q.pts f.1 ∨ p ∈ P f.1) ∧
        EqvGen (Q.FillStep P f) p q
      mem_map := fun f p hp => or_congr (Q.mem_map f p hp) (hP f p hp)
      rel_map := fun f p q hh => by
        refine ⟨g.vertexMap_self f ▸ Point.onFace_map_iff.2 hh.1,
          hh.2.1.imp (Q.mem_map f p hh.1).1 (hP f p hh.1).1, ?_⟩
        obtain ⟨-, -, h⟩ := hh
        induction h with
        | rel x y h =>
          refine EqvGen.rel _ _ (h.imp (Q.rel_map f x y) ?_)
          rintro ⟨hx, hy, hadj, hxm, hym⟩
          exact ⟨g.vertexMap_self f ▸ Point.onFace_map_iff.2 hx,
            g.vertexMap_self f ▸ Point.onFace_map_iff.2 hy, hadj.map _,
            hxm.imp (Q.mem_map f x hx).1 (hP f x hx).1, hym.imp (Q.mem_map f y hy).1 (hP f y hy).1⟩
        | refl x => exact EqvGen.refl _
        | symm x y _ ih => exact EqvGen.symm _ _ ih
        | trans x y z _ _ ih ih' => exact EqvGen.trans _ _ _ ih ih'
      rel_mem := fun f p q h => ⟨h.1, h.2.1⟩
      rel_refl := fun f p hp hpm => ⟨hp, hpm, EqvGen.refl _⟩
      rel_symm := fun f p q ⟨hp, hpm, h⟩ => by
        rcases Q.eqvGen_fillStep_mem h with rfl | h'
        · exact ⟨hp, hpm, h⟩
        · exact ⟨h'.2.1, h'.2.2, EqvGen.symm _ _ h⟩
      rel_trans := fun f p q r h h' => ⟨h.1, h.2.1, EqvGen.trans _ _ _ h.2.2 h'.2.2⟩
      rel_adj := fun f p q hp hq ha hpm hqm =>
        ⟨hp, hpm, EqvGen.rel _ _ (Or.inr ⟨hp, hq, ha, hpm, hqm⟩)⟩
      noncrossing := fun f p q r s h h' hc => ⟨h.1, h.2.1, by
        have hq : q.OnFace f.2 := by
          rcases Q.eqvGen_fillStep_mem h.2.2 with rfl | e
          exacts [h.1, e.2.1]
        -- off the face the key is continued injectively beyond the rim
        classical
        let k : Point N → ℕ := fun x =>
          if x.OnFace f.2 then x.key f.2 else 3 * (N + 1) + (Finite.equivFin (Point N) x : ℕ)
        have hk : ∀ x : Point N, x.OnFace f.2 → k x = x.key f.2 := fun x hx => if_pos hx
        have hs : s.OnFace f.2 := by
          rcases Q.eqvGen_fillStep_mem h'.2.2 with rfl | e
          exacts [h'.1, e.2.1]
        refine eqvGen_of_crossing (S := Q.FillStep P f) (k := k) ?_ ?_ h.2.2 h'.2.2
          (by rwa [hk p h.1, hk q hq, hk r h'.1, hk s hs])
        · intro x y u hxy v huv hxu hxv hyu hyv hc
          rw [hk x hxy.mem.1.1, hk y hxy.mem.2.1, hk u huv.mem.1.1, hk v huv.mem.2.1] at hc
          exact Q.eqvGen_of_fillStep_crossing hxy huv hxu hxv hyu hyv hc
        · intro x y e
          simp only [k] at e
          split_ifs at e with hx hy hy
          · exact Point.key_injective hx hy e
          · have := Point.key_lt hx
            omega
          · have := Point.key_lt hy
            omega
          · exact (Finite.equivFin (Point N)).injective (Fin.ext (by omega))⟩ }
  have hle : Q.fill P hP ≤ R := (Q.fill_le_iff hP).2
    ⟨⟨fun t p hp => Or.inl hp, fun f p q e =>
      ⟨(Q.rel_mem f p q e).1, Or.inl (Q.rel_mem f p q e).2, EqvGen.rel _ _ (Or.inl e)⟩⟩,
      fun t p hp => Or.inr hp⟩
  exact hle.2 f p q h

end State

end NormalSurfaces
