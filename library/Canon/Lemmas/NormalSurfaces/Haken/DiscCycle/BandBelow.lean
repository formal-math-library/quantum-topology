/-
The translates of a band, below.
-/
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.SameSides
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.TraceBand

/-!
# Bands below

The regions below a band are whole patches.  As the translates of a band have no end inside it
and one side at a shared end, they end below exactly at the two curves, on opposite sides of
twins, and upstairs the regions over them are the translates of the band, side by side.

## Main results

* `NormalSurfaces.Haken.Naming.exists_traceSetoid_lift`: trace curves lift.
* `NormalSurfaces.Haken.Naming.IsTraceBand.jumpsIn_shadow`: where the band below ends.
* `NormalSurfaces.Haken.Naming.IsTraceBand.exists_below`: the band below.
-/

open NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken.Naming

variable {τ G : Type} [Group G] {g : TetrahedralGluing τ} {κ : τ × Fin 4 → G}
  {x : τ × Fin 10 → ℕ} {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)}
  {N : Naming g hx} {hκ : ∀ f, κ f * κ (g.partner f) = 1}

/-- Trace curves go below. -/
theorem traceSetoid_below {a b : CellFlag (liftCoordinates G x) × ℕ}
    (h : (N.lift hκ).traceSetoid a b) :
    N.traceSetoid (flagBelow a.1, a.2) (flagBelow b.1, b.2) := by
  induction h with
  | rel a b h => exact Relation.EqvGen.rel _ _ (N.traceStep_below hκ h)
  | refl a => exact Setoid.refl' _ _
  | symm a b _ ih => exact Setoid.symm' _ ih
  | trans a b c _ _ ih ih' => exact Setoid.trans' _ ih ih'

/-- **Trace curves lift.** -/
theorem exists_traceSetoid_lift (N : Naming g hx) (hκ : ∀ f, κ f * κ (g.partner f) = 1)
    {q r : CellFlag x × ℕ} (h : N.traceSetoid q r) {a : CellFlag (liftCoordinates G x) × ℕ}
    (ha : (flagBelow a.1, a.2) = q) :
    ∃ b, (flagBelow b.1, b.2) = r ∧ (N.lift hκ).traceSetoid a b := by
  have move : ∀ {c d : CellFlag (liftCoordinates G x) × ℕ},
      (flagBelow c.1, c.2) = (flagBelow d.1, d.2) → ∃ k, translateRegion k c = d :=
    fun {c d} e => (exists_eq_translate (congrArg Prod.fst e)).imp fun k hk =>
      Prod.ext hk.symm (congrArg Prod.snd e :)
  suffices H : ∃ c d, (flagBelow c.1, c.2) = q ∧ (flagBelow d.1, d.2) = r ∧
      (N.lift hκ).traceSetoid c d by
    obtain ⟨c, d, hc, hd, hcd⟩ := H
    obtain ⟨k, rfl⟩ := move (hc.trans ha.symm)
    exact ⟨translateRegion k d, hd, N.traceSetoid_translate hκ k hcd⟩
  clear ha a
  induction h with
  | refl q => exact ⟨(liftFlag q.1 1, q.2), _, rfl, rfl, Setoid.refl' _ _⟩
  | symm q r _ ih =>
    obtain ⟨c, d, hc, hd, h⟩ := ih
    exact ⟨d, c, hd, hc, Setoid.symm' _ h⟩
  | trans q r s _ _ ih ih' =>
    obtain ⟨c, d, hc, hd, h⟩ := ih
    obtain ⟨c', d', hc', hd', h'⟩ := ih'
    obtain ⟨k, rfl⟩ := move (hc'.trans hd.symm)
    exact ⟨c, translateRegion k d', hc, hd', Setoid.trans' _ h (N.traceSetoid_translate hκ k h')⟩
  | rel q r h =>
    obtain ⟨φ, v⟩ := q
    rcases h with ⟨hs, rfl⟩ | ⟨hs, rfl⟩ | ⟨hs, rfl⟩
    · exact ⟨(liftFlag φ 1, v), ((liftFlag φ 1).endFlip, v), rfl, rfl,
        .rel _ _ (Or.inl ⟨(N.crossesSide_lift hκ 0 1 (liftFlag φ 1) v).2 hs, rfl⟩)⟩
    · refine ⟨(liftFlag φ 1, v), ((liftFlag φ 1).sideFlip, _), rfl, ?_,
        .rel _ _ (Or.inr (Or.inl ⟨(N.crossesSide_lift hκ 0 2 (liftFlag φ 1) v).2 hs, rfl⟩))⟩
      refine Prod.ext (flagBelow_sideFlip _) ?_
      dsimp only
      rw [N.total_lift hκ, (sideHeight_flagBelow _ _ v).2]
      rfl
    · exact ⟨(liftFlag φ 1, v),
        ((liftGluing g κ hκ).sheetFlip (lift_matching hκ hx) (liftFlag φ 1), v), rfl, rfl,
        .rel _ _ (Or.inr (Or.inr ⟨(N.crossesSide_lift hκ 1 2 (liftFlag φ 1) v).2 hs, rfl⟩))⟩

/-- Where the regions below a set end, some translate of the set ends on the same side. -/
theorem exists_jumpsIn_of_shadow {U : CellFlag (liftCoordinates G x) × ℕ → Bool}
    {a : CellFlag (liftCoordinates G x) × ℕ} {i : Bool}
    (ha : jumpsIn (fun r => shadow U (flagBelow r.1, r.2)) a)
    (hi : shadow U (traceSide (flagBelow a.1, a.2) i) = true) :
    ∃ k, jumpsIn U (translateRegion k a) ∧ U (traceSide (translateRegion k a) i) = true := by
  rw [← Regluing.flagBelow_traceSide] at hi
  obtain ⟨k, hk⟩ := (shadow_below U _).1 hi
  refine ⟨k, (jumpsIn_iff U _ i).2 fun e => (jumpsIn_iff _ a i).1 ha (hi.trans ?_), hk⟩
  refine ((shadow_below U (traceSide a (!i))).2 ⟨k, ?_⟩).symm
  show U (traceSide (translateRegion k a) (!i)) = true
  rw [← e]
  exact hk

namespace IsTraceBand

variable {p : CellFlag (liftCoordinates G x) × ℕ} {U : CellFlag (liftCoordinates G x) × ℕ → Bool}
  (hU : N.IsTraceBand hκ p U)

include hU

/-- **The band below ends exactly below the translates of its ends**, and there on one side. -/
theorem jumpsIn_shadow {a : CellFlag (liftCoordinates G x) × ℕ}
    (ha : (N.lift hκ).IsTrace a.1 a.2) :
    jumpsIn (shadow U) (flagBelow a.1, a.2) ↔ ∃ k, jumpsIn U (translateRegion k a) := by
  have at_side : ∀ k i, U (translateRegion k (traceSide a i)) =
      U (traceSide (translateRegion k a) i) := fun _ _ => rfl
  constructor
  · intro h
    obtain ⟨i, hi, hi'⟩ : ∃ i, shadow U (traceSide (flagBelow a.1, a.2) i) = true ∧
        shadow U (traceSide (flagBelow a.1, a.2) (!i)) = false :=
      (by decide : ∀ v : Bool → Bool, v true ≠ v false → ∃ i, v i = true ∧ v (!i) = false)
        (fun i => shadow U (traceSide (flagBelow a.1, a.2) i)) ((jumpsIn_iff _ _ true).1 h)
    rw [← Regluing.flagBelow_traceSide] at hi hi'
    obtain ⟨k, hk⟩ := (shadow_below U _).1 hi
    refine ⟨k, (jumpsIn_iff U _ i).2 fun e => ?_⟩
    rw [at_side, e, ← at_side] at hk
    exact Bool.false_ne_true (hi'.symm.trans ((shadow_below U _).2 ⟨k, hk⟩))
  · rintro ⟨k, hk⟩
    have hak : (N.lift hκ).IsTrace (translateRegion k a).1 (translateRegion k a).2 :=
      (N.isTrace_translate hκ k a).2 ha
    obtain ⟨i, hi, hi'⟩ : ∃ i, U (traceSide (translateRegion k a) i) = true ∧
        U (traceSide (translateRegion k a) (!i)) = false :=
      (by decide : ∀ v : Bool → Bool, v true ≠ v false → ∃ i, v i = true ∧ v (!i) = false)
        (fun i => U (traceSide (translateRegion k a) i)) ((jumpsIn_iff _ _ true).1 hk)
    rw [jumpsIn_iff _ _ i, ← Regluing.flagBelow_traceSide, ← Regluing.flagBelow_traceSide,
      (shadow_below U (traceSide a i)).2 ⟨k, hi⟩]
    intro e
    obtain ⟨l, hl⟩ := (shadow_below U (traceSide a (!i))).1 e.symm
    -- the translate that moves the first trace to the second
    have hm : translateRegion (l * k⁻¹) (translateRegion k a) = translateRegion l a := by
      rw [translateRegion_mul, inv_mul_cancel_right]
    have hal : (N.lift hκ).IsTrace (translateRegion l a).1 (translateRegion l a).2 :=
      (N.isTrace_translate hκ l a).2 ha
    by_cases hj : jumpsIn U (translateRegion l a)
    · have hsame := hU.same (l * k⁻¹) (translateRegion k a) (!i) hak hk (hm.symm ▸ hj)
      rw [hm, hi', ← at_side, hl] at hsame
      exact Bool.false_ne_true hsame.symm
    · have hUl : U (translateRegion l a) = true := by
        have hsame : U (translateRegion l a) =
            U ((translateRegion l a).1, (translateRegion l a).2 + 1) := not_not.1 hj
        rw [at_side] at hl
        unfold traceSide at hl
        split_ifs at hl
        exacts [hl, hsame.trans hl]
      refine hU.inner (k * l⁻¹) _ hal hj hUl ?_
      rwa [translateRegion_mul, inv_mul_cancel_right]

/-- The band below ends exactly at the two curves. -/
theorem jumpsIn_shadow_iff {q : CellFlag x × ℕ}
    (hq : N.IsTrace q.1 q.2) :
    jumpsIn (shadow U) q ↔
      N.traceSetoid (flagBelow p.1, p.2) q ∨ N.traceSetoid (N.twin (flagBelow p.1, p.2)) q := by
  constructor
  · intro h
    have ha : (N.lift hκ).IsTrace (liftFlag q.1 (1 : G)) q.2 := (N.isTrace_lift hκ _ _).2 hq
    obtain ⟨k, hk⟩ := (hU.jumpsIn_shadow (a := (liftFlag q.1 (1 : G), q.2)) ha).1 h
    rcases (hU.jump _ ((N.isTrace_translate hκ k (liftFlag q.1 (1 : G), q.2)).2 ha)).1 hk with e | e
    · exact Or.inl (traceSetoid_below e)
    · refine Or.inr ?_
      rw [← N.twin_below hκ]
      exact traceSetoid_below e
  · intro h
    have : ∃ b, (flagBelow b.1, b.2) = q ∧
        ((N.lift hκ).traceSetoid p b ∨ (N.lift hκ).traceSetoid ((N.lift hκ).twin p) b) := by
      rcases h with h | h
      · exact (N.exists_traceSetoid_lift hκ h rfl).imp fun b hb => ⟨hb.1, Or.inl hb.2⟩
      · exact (N.exists_traceSetoid_lift hκ h (N.twin_below hκ p)).imp fun b hb =>
          ⟨hb.1, Or.inr hb.2⟩
    obtain ⟨b, rfl, hb⟩ := this
    have htb : (N.lift hκ).IsTrace b.1 b.2 := (N.isTrace_lift hκ _ _).2 hq
    exact (hU.jumpsIn_shadow htb).2
      ⟨1, by rw [translateRegion_one]; exact (hU.jump b htb).2 hb⟩

/-- **On a component of the regions over the band below every translate is in the band or out.** -/
theorem eq_of_bandSetoid {a b : CellFlag (liftCoordinates G x) × ℕ}
    (h : (N.lift hκ).bandSetoid (fun r => shadow U (flagBelow r.1, r.2)) a b) (k : G) :
    U (translateRegion k a) = U (translateRegion k b) := by
  induction h with
  | rel a b h =>
    rcases h with h | ⟨q, j, hq, hn, rfl, rfl⟩
    · exact hU.patch _ _ (N.patchSetoid_translate hκ k h)
    · by_contra e
      exact hn ((hU.jumpsIn_shadow hq).2 ⟨k, (jumpsIn_iff U _ j).2 e⟩)
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans ih'

/-- A way inside the band is a way over the band below, at every translate. -/
theorem bandSetoid_shadow {c d : CellFlag (liftCoordinates G x) × ℕ}
    (h : (N.lift hκ).bandSetoid U c d) (k : G) :
    U c = U d ∧ (U c = true → (N.lift hκ).bandSetoid
      (fun r => shadow U (flagBelow r.1, r.2)) (translateRegion k c) (translateRegion k d)) := by
  induction h with
  | rel c d h =>
    rcases h with h | ⟨q, j, hq, hn, rfl, rfl⟩
    · exact ⟨hU.patch _ _ h, fun _ => .rel _ _ (Or.inl (N.patchSetoid_translate hκ k h))⟩
    · have e : U (traceSide q j) = U (traceSide q (!j)) :=
        not_not.1 fun e => hn ((jumpsIn_iff U q j).2 e)
      refine ⟨e, fun hc => .rel _ _ (Or.inr ⟨translateRegion k q, j,
        (N.isTrace_translate hκ k q).2 hq, fun hj => ?_, rfl, rfl⟩)⟩
      refine (jumpsIn_iff _ _ j).1 hj ?_
      show shadow U (flagBelow (traceSide q j).1, (traceSide q j).2) =
        shadow U (flagBelow (traceSide q (!j)).1, (traceSide q (!j)).2)
      rw [(shadow_below U (traceSide q j)).2 ⟨1, by rwa [translateRegion_one]⟩,
        (shadow_below U (traceSide q (!j))).2 ⟨1, by rwa [translateRegion_one, ← e]⟩]
  | refl c => exact ⟨rfl, fun _ => Setoid.refl' _ _⟩
  | symm c d _ ih => exact ⟨ih.1.symm, fun hd => Setoid.symm' _ (ih.2 (ih.1.trans hd))⟩
  | trans c d e _ _ ih ih' =>
    exact ⟨ih.1.trans ih'.1,
      fun hc => Setoid.trans' _ (ih.2 hc) (ih'.2 (ih.1.symm.trans hc))⟩

/-- **The band below**: the data of the regluing outside a side. -/
theorem exists_below (hp : (N.lift hκ).IsTrace p.1 p.2) :
    ∃ V : CellFlag x × ℕ → Bool,
      (∀ q r, N.patchSetoid q r → V q = V r) ∧
      (∀ q, N.IsTrace q.1 q.2 → (jumpsIn V q ↔
        N.traceSetoid (flagBelow p.1, p.2) q ∨ N.traceSetoid (N.twin (flagBelow p.1, p.2)) q)) ∧
      (∀ q j, N.IsTrace q.1 q.2 → jumpsIn V q → V (traceSide q j) = true →
        V (traceSide (N.twin q) (!j)) = true) ∧
      (∀ a b i j, (N.lift hκ).IsTrace a.1 a.2 → (N.lift hκ).IsTrace b.1 b.2 →
        jumpsIn (fun r => V (flagBelow r.1, r.2)) a → jumpsIn (fun r => V (flagBelow r.1, r.2)) b →
        V (traceSide (flagBelow a.1, a.2) i) = true →
        V (traceSide (flagBelow b.1, b.2) j) = true →
        (N.lift hκ).bandSetoid (fun r => V (flagBelow r.1, r.2)) (traceSide a i) (traceSide b j) →
        (N.lift hκ).traceSetoid a b ∨ (N.lift hκ).traceSetoid ((N.lift hκ).twin a) b) ∧
      ∀ a i, (N.lift hκ).IsTrace a.1 a.2 → jumpsIn (fun r => V (flagBelow r.1, r.2)) a →
        V (traceSide (flagBelow a.1, a.2) i) = true →
        (N.lift hκ).bandSetoid (fun r => V (flagBelow r.1, r.2)) (traceSide a i)
          (traceSide ((N.lift hκ).twin a) (!i)) := by
  refine ⟨shadow U, fun q r h => shadow_patch hκ hU.patch h,
    fun q hq => hU.jumpsIn_shadow_iff hq, fun q j hq hj h => ?_,
    fun a b i j ha hb hja hjb hi hj hab => ?_, fun a i ha hja hi => ?_⟩
  · obtain ⟨k, hk, hk'⟩ := exists_jumpsIn_of_shadow (a := (liftFlag q.1 (1 : G), q.2)) hj h
    have ha : (N.lift hκ).IsTrace (liftFlag q.1 (1 : G)) q.2 := (N.isTrace_lift hκ _ _).2 hq
    have := hU.fold _ j ((N.isTrace_translate hκ k (liftFlag q.1 (1 : G), q.2)).2 ha) hk hk'
    rw [N.twin_translate hκ] at this
    have h' := (shadow_below U (traceSide ((N.lift hκ).twin (liftFlag q.1 (1 : G), q.2)) (!j))).2
      ⟨k, this⟩
    rwa [Regluing.flagBelow_traceSide, N.twin_below hκ] at h'
  · obtain ⟨k, hka, hka'⟩ := exists_jumpsIn_of_shadow hja hi
    have hkb : U (traceSide (translateRegion k b) j) = true :=
      (hU.eq_of_bandSetoid hab k).symm.trans hka'
    have hkb' : jumpsIn U (translateRegion k b) := (jumpsIn_iff U _ j).2 fun e => by
      refine (jumpsIn_iff _ b j).1 hjb ?_
      show shadow U (flagBelow (traceSide b j).1, (traceSide b j).2) =
        shadow U (flagBelow (traceSide b (!j)).1, (traceSide b (!j)).2)
      rw [(shadow_below U (traceSide b j)).2 ⟨k, hkb⟩,
        (shadow_below U (traceSide b (!j))).2 ⟨k, e ▸ hkb⟩]
    have hta := (N.isTrace_translate hκ k a).2 ha
    have htb := (N.isTrace_translate hκ k b).2 hb
    have h : (N.lift hκ).traceSetoid (translateRegion k a) (translateRegion k b) ∨
        (N.lift hκ).traceSetoid ((N.lift hκ).twin (translateRegion k a)) (translateRegion k b) := by
      rcases (hU.jump _ hta).1 hka with h₁ | h₁ <;> rcases (hU.jump _ htb).1 hkb' with h₂ | h₂
      · exact Or.inl (Setoid.trans' _ (Setoid.symm' _ h₁) h₂)
      · exact Or.inr (Setoid.trans' _ (Setoid.symm' _ ((N.lift hκ).twin_traceSetoid h₁)) h₂)
      · have := (N.lift hκ).twin_traceSetoid h₁
        rw [(N.lift hκ).twin_twin hp] at this
        exact Or.inr (Setoid.trans' _ (Setoid.symm' _ this) h₂)
      · exact Or.inl (Setoid.trans' _ (Setoid.symm' _ h₁) h₂)
    rw [N.twin_translate hκ] at h
    refine h.imp (fun h => ?_) fun h => ?_ <;>
      simpa only [translateRegion_inv_translateRegion] using N.traceSetoid_translate hκ k⁻¹ h
  · obtain ⟨k, hka, hka'⟩ := exists_jumpsIn_of_shadow hja hi
    have h := (hU.bandSetoid_shadow
      (hU.connected _ i ((N.isTrace_translate hκ k a).2 ha) hka hka') k⁻¹).2 hka'
    rw [N.twin_translate hκ] at h
    have back : ∀ (c : CellFlag (liftCoordinates G x) × ℕ) l,
        translateRegion k⁻¹ (traceSide (translateRegion k c) l) = traceSide c l := fun c l =>
      translateRegion_inv_translateRegion k (traceSide c l)
    rwa [back, back] at h

end IsTraceBand

end NormalSurfaces.Haken.Naming
