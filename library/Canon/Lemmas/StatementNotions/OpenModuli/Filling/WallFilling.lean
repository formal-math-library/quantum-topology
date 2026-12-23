/-
A tree of walls whose regions have trivial stabilisers gives a filling system.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.Descent
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.FinitePolygon
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.WallTree

/-!
# Filling systems from walls

The lifts of disjoint arcs that cut a surface into discs form a tree of walls on which the deck
group acts, and no element but the identity preserves a region. The pairs of ends of the walls, with
the sides of the boundary, are a filling system.

## Main definitions

* `StatementNotions.OpenModuli.wallPairs`: the pairs of different ends and the sides of the boundary.

## Main results

* `StatementNotions.OpenModuli.IsWallTree.isFilling`.
-/

open FareySet

namespace StatementNotions.OpenModuli

variable {Λ V G C : Type*} [Group G] [CircularOrder C] [MulAction G C]

/-- The pairs of different ends of walls, and the pairs of neighbours in `C`. -/
def wallPairs (a b : Λ → C) : Set (Sym2 C) :=
  {s | ∃ x y, s = s(x, y) ∧ x ≠ y ∧ ((∃ l, s(a l, b l) = s(x, y)) ∨ ∀ z, ¬ sbtw x z y)}

variable {a b : Λ → C} {x y : C}

/-- Neighbours cross no pair. -/
theorem not_crosses_of_neighbours (h : ∀ z, ¬ sbtw x z y) (s : Sym2 C) : ¬ Crosses s(x, y) s := by
  induction s using Sym2.ind with
  | _ e f =>
    rw [crosses_iff]
    rintro (⟨h1, -⟩ | ⟨h1, -⟩) <;> exact h _ h1

/-- Two points see each other if no wall separates them. -/
theorem sees_wallPairs_iff : Sees (wallPairs a b) x y ↔ ∀ l, ¬ Crosses s(a l, b l) s(x, y) := by
  constructor
  · intro h l hc
    exact h _ ⟨a l, b l, rfl, fun e => hc.not_isDiag_left (by simpa using e), Or.inl ⟨l, rfl⟩⟩ hc
  · rintro h _ ⟨u, v, rfl, -, ⟨l, hl⟩ | huv⟩ hc
    · exact h l (hl ▸ hc)
    · exact not_crosses_of_neighbours huv _ hc

namespace IsWallTree

variable {τ : Λ → V → Bool} {c : Λ → C → Bool} {n : Λ → Bool → V} {A : C → V → Prop}
  (h : IsWallTree a b τ c n A)

include h

/-- Ends of walls do not cross. -/
theorem not_crosses (l m : Λ) : ¬ Crosses s(a l, b l) s(a m, b m) := by
  intro hc
  by_cases hlm : l = m
  · exact not_crosses_self _ (hlm ▸ hc)
  have h1 : ∀ w, w = a m ∨ w = b m → w ≠ a l ∧ w ≠ b l := by
    intro w hw
    constructor <;> rintro rfl
    · exact not_crosses_of_mem (Sym2.mem_mk_left _ _) (Sym2.mem_iff.2 hw) hc
    · exact not_crosses_of_mem (Sym2.mem_mk_right _ _) (Sym2.mem_iff.2 hw) hc
  obtain ⟨h2, h3⟩ := h1 _ (Or.inl rfl)
  obtain ⟨h4, h5⟩ := h1 _ (Or.inr rfl)
  exact (h.crosses l _ _ h2 h3 h4 h5).1 hc
    ((h.eq_of_access l _ _ (h.access_left m true) h2 h3).symm.trans
      (h.eq_of_access l _ _ (h.access_right m true) h4 h5))

/-- Cusps that are reached from one region see each other. -/
theorem sees_of_access {v w : V} (hv : A x v) (hw : A y w) (hvw : ∀ l, τ l v = τ l w) :
    Sees (wallPairs a b) x y := by
  refine sees_wallPairs_iff.2 fun l hc => ?_
  have h1 : ∀ u, u = x ∨ u = y → u ≠ a l ∧ u ≠ b l := by
    intro u hu
    constructor <;> rintro rfl
    · exact not_crosses_of_mem (Sym2.mem_mk_left _ _) (Sym2.mem_iff.2 hu) hc
    · exact not_crosses_of_mem (Sym2.mem_mk_right _ _) (Sym2.mem_iff.2 hu) hc
  obtain ⟨h2, h3⟩ := h1 x (Or.inl rfl)
  obtain ⟨h4, h5⟩ := h1 y (Or.inr rfl)
  refine (h.crosses l _ _ h2 h3 h4 h5).1 hc ?_
  rw [← h.eq_of_access l _ _ hv h2 h3, ← h.eq_of_access l _ _ hw h4 h5, hvw]

/-- The region at a cusp has a second cusp. -/
theorem exists_access_ne {x y : C} (hxy : y ≠ x) :
    ∃ v w z, z ≠ x ∧ A x v ∧ A z w ∧ ∀ l, τ l v = τ l w := by
  obtain ⟨v, hv⟩ := h.exists_access x
  obtain ⟨w, hw⟩ := h.exists_access y
  induction hN : {l | τ l v ≠ τ l w}.ncard using Nat.strong_induction_on generalizing v w y with
  | _ N ih =>
    subst hN
    by_cases hall : ∀ l, τ l v = τ l w
    · exact ⟨v, w, y, hxy, hv, hw, hall⟩
    push Not at hall
    obtain ⟨l, hl⟩ := hall
    by_cases hx : a l = x
    · have hs := h.step (σ := fun m => τ m w) (fun _ _ => ⟨w, rfl, rfl⟩) hl
      exact ih _ (Set.ncard_lt_ncard hs (h.finite v w)) hxy _ (hx ▸ h.access_left l _) w hw rfl
    · have hs := h.step (σ := fun m => τ m v) (v := w) (fun _ _ => ⟨v, rfl, rfl⟩) (Ne.symm hl)
      refine ih _ ?_ hx v hv (n l (τ l v)) (h.access_left l _) rfl
      have h1 : ∀ u, {m | τ m v ≠ τ m u} = {m | τ m u ≠ τ m v} := fun u => by
        ext m
        exact ne_comm
      rw [h1, h1]
      exact Set.ncard_lt_ncard hs (h.finite w v)

/-- **The walls of a system of arcs that cuts a surface into discs form a filling system.** -/
theorem isFilling [IsFareyAction G C] (hC : ∀ x : C, IsFreePart G x) (hne : ∀ x : C, ∃ y, y ≠ x)
    {M : ℕ} (hM : ∀ F : Finset (Sym2 C), (∀ s ∈ F, ¬ s.IsDiag) →
      (∀ s ∈ F, ∀ t ∈ F, ∀ g : G, ¬ Crosses s (Sym2.map (fun c => g • c) t)) →
      (∀ s ∈ F, ∀ t ∈ F, ∀ g : G, Sym2.map (fun c => g • c) s = t → s = t) → F.card ≤ M)
    (hsmul : ∀ (g : G) l, ∃ m, s(g • a l, g • b l) = s(a m, b m)) (act : G → V → V)
    (hA : ∀ g x v, A x v → A (g • x) (act g v))
    (hτ : ∀ g v w, (∀ l, τ l v = τ l w) → ∀ l, τ l (act g v) = τ l (act g w))
    (hfree : ∀ g v, (∀ l, τ l (act g v) = τ l v) → g = 1) : IsFilling G (wallPairs a b) := by
  have hsm : ∀ (g : G) (x y : C), s(x, y) ∈ wallPairs a b → s(g • x, g • y) ∈ wallPairs a b := by
    rintro g x y ⟨u, v, huv, hne, hw⟩
    refine ⟨g • u, g • v, by simpa using congrArg (Sym2.map (g • ·)) huv,
      (MulAction.injective g).ne hne, hw.imp ?_ fun hz z hc => hz (g⁻¹ • z) ?_⟩
    · rintro ⟨l, hl⟩
      obtain ⟨m, hm⟩ := hsmul g l
      exact ⟨m, by rw [← hm]; simpa using congrArg (Sym2.map (g • ·)) hl⟩
    · rw [← sbtw_smul_iff g]
      simpa using hc
  have hself : ∀ q, Sees (wallPairs a b) q q := fun q => Sees.refl _ q
  refine ⟨?_, hsm, ?_, ?_, fun x => ?_, fun x y => ?_, fun x y z hxy hyz hzx h₁ h₂ h₃ => ?_⟩
  · rintro x y ⟨u, v, huv, hne, -⟩ rfl
    exact hne (by
      rcases Sym2.eq_iff.1 huv with ⟨e, e'⟩ | ⟨e, e'⟩
      exacts [e.symm.trans e', e'.symm.trans e])
  · rintro _ ⟨u, v, rfl, -, ⟨l, hl⟩ | huv⟩ _ ⟨u', v', rfl, -, ⟨m, hm⟩ | huv'⟩
    · rw [← hl, ← hm]
      exact h.not_crosses l m
    · exact fun hc => not_crosses_of_neighbours huv' _ hc.symm
    · exact not_crosses_of_neighbours huv _
    · exact not_crosses_of_neighbours huv _
  · exact fun x y hxy hz => ⟨x, y, rfl, hxy, Or.inr hz⟩
  · -- every point is the end of a pair
    rcases hC x with ⟨g, hg, hgx⟩ | ⟨⟨y, hyx, hy⟩, -⟩
    swap
    · exact ⟨y, x, y, rfl, hyx.symm, Or.inr hy⟩
    by_contra hno
    push Not at hno
    have hloop : ∀ l, a l = x ∨ b l = x → a l = x ∧ b l = x := by
      intro l hl
      by_contra hc
      rcases hl with hl | hl
      · exact hno (b l) ⟨x, b l, rfl, fun e => hc ⟨hl, e.symm⟩, Or.inl ⟨l, by rw [hl]⟩⟩
      · exact hno (a l) ⟨x, a l, rfl, fun e => hc ⟨e.symm, hl⟩,
          Or.inl ⟨l, by rw [hl, Sym2.eq_swap]⟩⟩
    obtain ⟨y, hyx⟩ := hne x
    obtain ⟨v, w, z, hzx, hv, hw, hvw⟩ := h.exists_access_ne hyx
    refine hg (hfree g v fun l => ?_)
    by_cases hl : a l = x ∨ b l = x
    · obtain ⟨h1, h2⟩ := hloop l hl
      have hgz : g • z ≠ x := fun e => hzx (MulAction.injective g (e.trans hgx.symm))
      rw [hτ g v w hvw l, hvw l, h.eq_of_access l _ _ hw (h1 ▸ hzx) (h2 ▸ hzx),
        h.eq_of_access l _ _ (hA g z w hw) (h1 ▸ hgz) (h2 ▸ hgz)]
      by_contra hc
      refine ((h.crosses l _ _ (h1 ▸ hgz) (h2 ▸ hgz) (h1 ▸ hzx) (h2 ▸ hzx)).2 hc).not_isDiag_left ?_
      simp [h1, h2]
    · push Not at hl
      rw [h.eq_of_access l _ _ hv hl.1.symm hl.2.symm,
        h.eq_of_access l _ _ (hgx ▸ hA g x v hv) hl.1.symm hl.2.symm]
  · -- finitely many pairs separate two points
    obtain ⟨v, hv⟩ := h.exists_access x
    obtain ⟨w, hw⟩ := h.exists_access y
    refine ((h.finite v w).image fun l => s(a l, b l)).subset ?_
    rintro _ ⟨⟨p, q, rfl, -, ⟨l, hl⟩ | hpq⟩, hc⟩
    · refine ⟨l, ?_, hl⟩
      rw [← hl] at hc
      have h1 : ∀ u, u = x ∨ u = y → u ≠ a l ∧ u ≠ b l := by
        intro u hu
        constructor <;> rintro rfl
        · exact not_crosses_of_mem (Sym2.mem_mk_left _ _) (Sym2.mem_iff.2 hu) hc
        · exact not_crosses_of_mem (Sym2.mem_mk_right _ _) (Sym2.mem_iff.2 hu) hc
      obtain ⟨h2, h3⟩ := h1 x (Or.inl rfl)
      obtain ⟨h4, h5⟩ := h1 y (Or.inr rfl)
      show τ l v ≠ τ l w
      rw [h.eq_of_access l _ _ hv h2 h3, h.eq_of_access l _ _ hw h4 h5]
      exact (h.crosses l _ _ h2 h3 h4 h5).1 hc
    · exact (not_crosses_of_neighbours hpq _ hc).elim
  · -- polygons are finite
    obtain ⟨σ, hσ⟩ := h.exists_region hxy hyz hzx (sees_wallPairs_iff.1 h₁)
      (sees_wallPairs_iff.1 h₂) (sees_wallPairs_iff.1 h₃)
    have hσ' : ∀ q, Sees (wallPairs a b) x q ∧ Sees (wallPairs a b) y q ∧ Sees (wallPairs a b) z q →
        ∃ v, A q v ∧ ∀ l, τ l v = σ l := fun q hq =>
      hσ q (sees_wallPairs_iff.1 hq.1) (sees_wallPairs_iff.1 hq.2.1) (sees_wallPairs_iff.1 hq.2.2)
    have hpair : ∀ u ∈ {w | Sees (wallPairs a b) x w ∧ Sees (wallPairs a b) y w ∧
        Sees (wallPairs a b) z w}, ∀ v ∈ {w | Sees (wallPairs a b) x w ∧ Sees (wallPairs a b) y w ∧
        Sees (wallPairs a b) z w}, Sees (wallPairs a b) u v := fun u hu v hv =>
      Sees.of_three hxy hyz hzx hu.1 hu.2.1 hu.2.2 hv.1 hv.2.1 hv.2.2
    have hx : x ∈ {w | Sees (wallPairs a b) x w ∧ Sees (wallPairs a b) y w ∧
        Sees (wallPairs a b) z w} := ⟨hself x, h₁.symm, h₃⟩
    have hy : y ∈ {w | Sees (wallPairs a b) x w ∧ Sees (wallPairs a b) y w ∧
        Sees (wallPairs a b) z w} := ⟨h₁, hself y, h₂.symm⟩
    have hz : z ∈ {w | Sees (wallPairs a b) x w ∧ Sees (wallPairs a b) y w ∧
        Sees (wallPairs a b) z w} := ⟨h₃.symm, h₂, hself z⟩
    refine finite_of_rigid hsm hM hpair (fun w p hp q hq r hr hpq hqr hrp hpw hqw hrw => ?_)
      fun g p hp q hq r hr hpq hqr hrp hgp hgq hgr => ?_
    · exact ⟨Sees.of_three hpq hqr hrp (hpair p hp x hx) (hpair q hq x hx) (hpair r hr x hx) hpw hqw
        hrw, Sees.of_three hpq hqr hrp (hpair p hp y hy) (hpair q hq y hy) (hpair r hr y hy) hpw hqw
        hrw, Sees.of_three hpq hqr hrp (hpair p hp z hz) (hpair q hq z hz) (hpair r hr z hz) hpw hqw
        hrw⟩
    · obtain ⟨vp, hvp, hvp'⟩ := hσ' p hp
      obtain ⟨vq, hvq, hvq'⟩ := hσ' q hq
      obtain ⟨vr, hvr, hvr'⟩ := hσ' r hr
      -- a vertex that is not an end of the wall shows the side of the translated region
      have key : ∀ l u v, u ∈ {w | Sees (wallPairs a b) x w ∧ Sees (wallPairs a b) y w ∧
          Sees (wallPairs a b) z w} → A u v → u ≠ a l → u ≠ b l → τ l v = σ l := by
        intro l u v hu hv hua hub
        obtain ⟨v', hv', hσv⟩ := hσ' u hu
        rw [h.eq_of_access l u v hv hua hub, ← hσv l, h.eq_of_access l u v' hv' hua hub]
      have hinj := MulAction.injective g (β := C)
      refine hfree g vp fun l => ?_
      rw [hvp' l]
      by_cases h1 : g • p ≠ a l ∧ g • p ≠ b l
      · exact key l _ _ hgp (hA g p vp hvp) h1.1 h1.2
      by_cases h2 : g • q ≠ a l ∧ g • q ≠ b l
      · rw [hτ g vp vq (fun l => (hvp' l).trans (hvq' l).symm) l]
        exact key l _ _ hgq (hA g q vq hvq) h2.1 h2.2
      · rw [hτ g vp vr (fun l => (hvp' l).trans (hvr' l).symm) l]
        have h3 := hinj.ne hpq
        have h4 := hinj.ne hqr
        have h5 := hinj.ne hrp
        refine key l _ _ hgr (hA g r vr hvr) ?_ ?_ <;> grind

end IsWallTree

end StatementNotions.OpenModuli
