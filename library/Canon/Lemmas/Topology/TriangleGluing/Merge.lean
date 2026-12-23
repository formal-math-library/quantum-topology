/-
Removal of a vertex of degree three from a gluing of triangles.
-/
import Canon.Lemmas.Topology.TriangleGluing.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Tactic.FinCases

/-!
# Removal of a vertex of degree three

Three triangles around a vertex, the `k`th having it as its corner `k`, are replaced by one
triangle whose side `k` is the outer side of the `k`th.  A sphere stays one, with one vertex and
two triangles fewer.
-/

open Equiv

namespace ClosedTriangleGluing

variable {τ : Type}

/-- The three triangles `inr k` surround their common vertex, at the corner `k` of the `k`th. -/
def CanMerge (L : ClosedTriangleGluing (τ ⊕ Fin 3)) : Prop :=
  ∀ k l : Fin 3, k ≠ l → L.partner (.inr k, l) = (.inr l, k) ∧ L.map (.inr k, l) = swap k l

/-- The side of the three triangles that a side of the merged triangle is. -/
def sideUp : (τ ⊕ Unit) × Fin 3 → (τ ⊕ Fin 3) × Fin 3
  | (.inl t, a) => (.inl t, a)
  | (.inr _, k) => (.inr k, k)

/-- The side of the merged triangle that an outer side becomes. -/
def sideDown : (τ ⊕ Fin 3) × Fin 3 → (τ ⊕ Unit) × Fin 3
  | (.inl t, a) => (.inl t, a)
  | (.inr _, a) => (.inr (), a)

/-- The side is not a spoke. -/
def IsRim (s : (τ ⊕ Fin 3) × Fin 3) : Prop :=
  ∀ k, s.1 = .inr k → s.2 = k

/-- A merged side is a rim side. -/
theorem isRim_sideUp (s : (τ ⊕ Unit) × Fin 3) : IsRim (sideUp s) := by
  obtain ⟨t | u, a⟩ := s <;> simp [IsRim, sideUp]

/-- Merging undoes its inverse. -/
theorem sideDown_sideUp (s : (τ ⊕ Unit) × Fin 3) :
    sideDown (sideUp s) = s ∧ (sideUp s).2 = s.2 := by
  obtain ⟨t | u, a⟩ := s <;> simp [sideUp, sideDown]

/-- The inverse of merging undoes it on rim sides. -/
theorem sideUp_sideDown {s : (τ ⊕ Fin 3) × Fin 3} (h : IsRim s) :
    sideUp (sideDown s) = s ∧ (sideDown s).2 = s.2 := by
  obtain ⟨t | k, a⟩ := s
  · simp [sideUp, sideDown]
  · obtain rfl : a = k := h k rfl
    simp [sideUp, sideDown]

/-- Merging sends the corner of a triangle to that of its image. -/
theorem sideDown_mk (x : τ ⊕ Fin 3) (b : Fin 3) :
    sideDown (x, b) = (x.map id fun _ => (), b) := by
  cases x <;> rfl

variable {L : ClosedTriangleGluing (τ ⊕ Fin 3)}

/-- The partner of a rim side is a rim side. -/
theorem CanMerge.isRim_partner (h : L.CanMerge) {s : (τ ⊕ Fin 3) × Fin 3} (hs : IsRim s) :
    IsRim (L.partner s) := by
  intro k hk
  by_contra hne
  obtain ⟨hp, -⟩ := h k (L.partner s).2 (Ne.symm hne)
  rw [← hk, Prod.mk.eta, L.partner_partner] at hp
  exact hne ((congrArg Prod.snd hp).symm.trans (hs _ (congrArg Prod.fst hp))).symm

/-- The gluing with the three triangles merged into one. -/
def CanMerge.merge (h : L.CanMerge) : ClosedTriangleGluing (τ ⊕ Unit) where
  partner s := sideDown (L.partner (sideUp s))
  map s := L.map (sideUp s)
  partner_partner s := by
    rw [(sideUp_sideDown (h.isRim_partner (isRim_sideUp s))).1, L.partner_partner,
      (sideDown_sideUp s).1]
  partner_ne s he := by
    have := congrArg sideUp he
    rw [(sideUp_sideDown (h.isRim_partner (isRim_sideUp s))).1] at this
    exact L.partner_ne _ this
  map_self s := by
    rw [(sideUp_sideDown (h.isRim_partner (isRim_sideUp s))).2, ← L.map_self,
      (sideDown_sideUp s).2]
  map_partner s := by
    rw [(sideUp_sideDown (h.isRim_partner (isRim_sideUp s))).1, L.map_partner]

/-- The merged gluing at a rim side. -/
theorem CanMerge.merge_sideDown (h : L.CanMerge) {s : (τ ⊕ Fin 3) × Fin 3} (hs : IsRim s) :
    h.merge.partner (sideDown s) = sideDown (L.partner s) ∧ h.merge.map (sideDown s) = L.map s :=
  ⟨congrArg (fun x => sideDown (L.partner x)) (sideUp_sideDown hs).1,
    congrArg L.map (sideUp_sideDown hs).1⟩

/-- Corners at the rim are one vertex in the three triangles. -/
theorem CanMerge.vertexAt_rim (h : L.CanMerge) {k l b : Fin 3} (hk : k ≠ b) (hl : l ≠ b) :
    L.vertexAt (.inr k, b) = L.vertexAt (.inr l, b) := by
  by_cases hkl : k = l
  · rw [hkl]
  have := L.vertexAt_map (t := .inr k) (a := l) (b := b) hl
  simp only [(h k l hkl).1, (h k l hkl).2, swap_apply_of_ne_of_ne hk.symm hl.symm] at this
  exact this.symm

/-- The corners at the middle are one vertex. -/
theorem CanMerge.vertexAt_middle (h : L.CanMerge) (k : Fin 3) :
    L.vertexAt (.inr k, k) = L.vertexAt (.inr 0, 0) := by
  by_cases hk : k = 0
  · rw [hk]
  have := L.vertexAt_map (t := .inr 0) (a := k) (b := 0) hk
  simpa [(h 0 k (Ne.symm hk)).1, (h 0 k (Ne.symm hk)).2] using this

/-- The three triangles have one vertex more. -/
noncomputable def CanMerge.vertexEquiv (h : L.CanMerge) : L.Vertex ≃ Option h.merge.Vertex where
  toFun := open Classical in Quot.lift
    (fun c => if c.1.elim (fun _ => False) (fun k => k = c.2) then none
      else some (h.merge.vertexAt (sideDown c)))
    fun c d hcd => by
      obtain ⟨a, ha, rfl⟩ := hcd
      by_cases hs : IsRim (c.1, a)
      · have hc : ¬c.1.elim (fun _ => False) (fun k => k = c.2) := by
          intro e
          rcases hc1 : c.1 with t | k
          · simp [hc1] at e
          · simp only [hc1, Sum.elim_inr] at e
            exact ha ((hs k hc1).trans e)
        have hd : ¬(L.partner (c.1, a)).1.elim (fun _ => False)
            (fun k => k = L.map (c.1, a) c.2) := by
          intro e
          rcases hc1 : (L.partner (c.1, a)).1 with t | k
          · simp [hc1] at e
          · simp only [hc1, Sum.elim_inr] at e
            exact L.map_ne ha ((h.isRim_partner hs k hc1).trans e)
        simp only [if_neg hc, if_neg hd]
        refine congrArg some ?_
        have := h.merge.vertexAt_map (t := (sideDown (c.1, a)).1) (a := a) (b := c.2) ha
        have hm : ((sideDown (c.1, a)).1, a) = sideDown (c.1, a) := by rw [sideDown_mk]
        simp only [hm, h.merge_sideDown hs] at this
        rw [← Prod.mk.eta (p := c)]
        simp only [sideDown_mk] at this ⊢
        rw [← this]
        congr 1
        obtain ⟨y, x⟩ := L.partner (c.1, a)
        rw [sideDown_mk]
      · simp only [IsRim, not_forall] at hs
        obtain ⟨k, hk, hne⟩ := hs
        obtain ⟨c1, b⟩ := c
        obtain rfl : c1 = .inr k := hk
        obtain ⟨hp, hm⟩ := h k a (Ne.symm hne)
        dsimp only at ha ⊢
        rw [hp, hm]
        by_cases hb : k = b
        · subst hb
          simp
        · simp [hb, swap_apply_of_ne_of_ne (Ne.symm hb) (Ne.symm ha), ha, sideDown]
  invFun
    | none => L.vertexAt (.inr 0, 0)
    | some v => Quot.lift
        (fun c => L.vertexAt (Sum.elim (fun t => (.inl t, c.2))
          (fun _ => (.inr (c.2 + 1), c.2)) c.1))
        (fun c d hcd => by
          obtain ⟨a, ha, rfl⟩ := hcd
          have hr := h.isRim_partner (isRim_sideUp (c.1, a))
          have hb : (L.partner (sideUp (c.1, a))).2 ≠ L.map (sideUp (c.1, a)) c.2 := by
            rw [← L.map_self, (sideDown_sideUp _).2]
            exact fun e => ha ((L.map _).injective e)
          have h1 := L.vertexAt_map (t := (sideUp (c.1, a)).1) (a := (sideUp (c.1, a)).2)
            (b := c.2) (by rw [(sideDown_sideUp _).2]; exact ha)
          simp only [Prod.mk.eta] at h1
          simp only [CanMerge.merge]
          refine Eq.trans (Eq.trans ?_ h1.symm) ?_
          · obtain ⟨t | u, b⟩ := c
            · rfl
            · exact h.vertexAt_rim (by dsimp only; clear ha h1 hr hb; revert b; decide) ha
          · rcases hp : L.partner (sideUp (c.1, a)) with ⟨t | m, x⟩
            · simp [sideDown]
            · rw [hp] at hr hb
              obtain rfl : x = m := hr m rfl
              simp only [sideDown, Sum.elim_inr]
              refine h.vertexAt_rim hb ?_
              generalize (L.map (sideUp (c.1, a))) c.2 = y
              fin_cases y <;> decide) v
  left_inv v := by
    obtain ⟨⟨t | k, b⟩, rfl⟩ := L.exists_vertexAt v
    · simp [vertexAt, sideDown]
      rfl
    · by_cases hb : k = b
      · subst hb
        simpa [vertexAt] using (h.vertexAt_middle k).symm
      · simpa [vertexAt, hb, sideDown] using
          h.vertexAt_rim (k := b + 1) (by fin_cases b <;> decide) hb
  right_inv v := by
    obtain _ | v := v
    · simp [vertexAt]
    · obtain ⟨⟨t | u, b⟩, rfl⟩ := h.merge.exists_vertexAt v
      · simp [vertexAt, sideDown]
      · have : b + 1 ≠ b := by fin_cases b <;> decide
        simp [vertexAt, sideDown, this]

/-- Merging keeps a sphere. -/
theorem CanMerge.isSphere_merge [Finite τ] (h : L.CanMerge) (hL : L.IsSphere) :
    h.merge.IsSphere where
  euler := by
    have e := hL.euler
    have : Finite h.merge.Vertex := Finite.of_surjective h.merge.vertexAt h.merge.exists_vertexAt
    rw [Nat.card_congr h.vertexEquiv, Finite.card_option] at e
    simp only [Nat.card_sum, Nat.card_unique, Nat.card_eq_fintype_card (α := Fin 3),
      Fintype.card_fin] at e ⊢
    omega
  connected x y := by
    let g : τ ⊕ Fin 3 → τ ⊕ Unit := Sum.map id fun _ => ()
    have hg : ∀ s, (sideDown s).1 = g s.1 := by rintro ⟨t | k, a⟩ <;> rfl
    have key : ∀ u v, Relation.ReflTransGen L.Adjacent u v →
        Relation.ReflTransGen h.merge.Adjacent (g u) (g v) := by
      intro u v huv
      induction huv with
      | refl => exact .refl
      | @tail p q _ hpq ih =>
        refine ih.trans ?_
        obtain ⟨a, rfl⟩ := hpq
        by_cases hs : IsRim (p, a)
        · refine .single ⟨(sideDown (p, a)).2, ?_⟩
          rw [← hg (p, a), Prod.mk.eta, ← hg (L.partner (p, a))]
          simp [CanMerge.merge, (sideUp_sideDown hs).1]
        · simp only [IsRim, not_forall] at hs
          obtain ⟨k, hk, hne⟩ := hs
          obtain rfl : p = .inr k := hk
          rw [(h k a (Ne.symm hne)).1]
          exact .refl
    have hsurj : ∀ z, ∃ u, g u = z := by
      rintro (t | u)
      exacts [⟨.inl t, rfl⟩, ⟨.inr 0, rfl⟩]
    obtain ⟨u, rfl⟩ := hsurj x
    obtain ⟨v, rfl⟩ := hsurj y
    exact key u v (hL.connected u v)

end ClosedTriangleGluing
