/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Pattern.Band
import Canon.Lemmas.NormalSurfaces.Pattern.FillRel

/-!
# Bands after filling

Filling the same points on both sides of a band leaves a band at the same points, or makes the
two states equal.

* `NormalSurfaces.State.IsBandAt.fill`: the band after filling.
-/

open Relation

namespace NormalSurfaces.State

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ} {Q R : State g N} {f : τ × Fin 4}
  {p r : Point N}

/-- **Filling a band** gives a band at the same points, or nothing. -/
theorem IsBandAt.fill (h : IsBandAt Q R f p r) {P : τ → Set (Point N)}
    (hP : IsGlueInvariant g P) :
    R.fill P hP = Q.fill P hP ∨ IsBandAt (Q.fill P hP) (R.fill P hP) f p r := by
  set A := Q.fill P hP with hA
  set B := R.fill P hP with hB
  have hAB : A ≤ B := (fill_le_iff _ hP).2
    ⟨h.le.trans (R.le_fill hP), fun t x hx => (R.mem_fill_pts hP).2 (Or.inr hx)⟩
  have hpts : B.pts = A.pts := funext fun t => Set.ext fun x => by
    rw [R.mem_fill_pts hP, Q.mem_fill_pts hP, h.pts_eq]
  have hoff : ∀ k, k ≠ f → k ≠ g.partner f → B.rel k = A.rel k := fun k hk hk' => by
    funext x y
    simp only [hA, hB, rel_fill_iff, h.pts_eq,
      show R.FillStep P k = Q.FillStep P k by
        funext u v; simp only [FillStep, h.pts_eq, h.rel_eq k hk hk']]
  have hp := (Q.le_fill hP).2 f p p h.rel_left
  have hr := (Q.le_fill hP).2 f r r h.rel_right
  have t : ∀ {x y z}, A.rel f x y → A.rel f y z → A.rel f x z := A.rel_trans f _ _ _
  have s : ∀ {x y}, A.rel f x y → A.rel f y x := A.rel_symm f _ _
  let J : Point N → Point N → Prop := fun x y =>
    A.rel f x y ∨ A.rel f x p ∧ A.rel f r y ∨ A.rel f x r ∧ A.rel f p y
  have hsymm : ∀ {x y}, J x y → J y x := by
    rintro x y (e | ⟨e, e'⟩ | ⟨e, e'⟩)
    exacts [Or.inl (s e), Or.inr (Or.inr ⟨s e', s e⟩), Or.inr (Or.inl ⟨s e', s e⟩)]
  have htrans : ∀ {x y z}, J x y → J y z → J x z := by
    rintro x y z (e | ⟨e, e'⟩ | ⟨e, e'⟩) (d | ⟨d, d'⟩ | ⟨d, d'⟩)
    exacts [Or.inl (t e d), Or.inr (Or.inl ⟨t e d, d'⟩), Or.inr (Or.inr ⟨t e d, d'⟩),
      Or.inr (Or.inl ⟨e, t e' d⟩), Or.inl (t e (t (s (t e' d)) d')), Or.inl (t e d'),
      Or.inr (Or.inr ⟨e, t e' d⟩), Or.inl (t e d'), Or.inl (t e (t (s (t e' d)) d'))]
  have hchain : ∀ {x y}, B.rel f x y → J x y := by
    intro x y hxy
    obtain ⟨hx, hxm, e⟩ := (R.rel_fill_iff hP).1 hxy
    clear hxy
    induction e with
    | rel u v e =>
      rcases e with e | ⟨hu, hv, hadj, hum, hvm⟩
      · rcases (h.rel_iff u v).1 e with e | ⟨e, e'⟩ | ⟨e, e'⟩
        · exact Or.inl ((Q.le_fill hP).2 f _ _ e)
        · exact Or.inr (Or.inl ⟨(Q.le_fill hP).2 f _ _ e, (Q.le_fill hP).2 f _ _ e'⟩)
        · exact Or.inr (Or.inr ⟨(Q.le_fill hP).2 f _ _ e, (Q.le_fill hP).2 f _ _ e'⟩)
      · rw [h.pts_eq] at hum hvm
        exact Or.inl (A.rel_adj f u v hu hv hadj ((Q.mem_fill_pts hP).2 hum)
          ((Q.mem_fill_pts hP).2 hvm))
    | refl u => exact Or.inl (A.rel_refl f u hx ((Q.mem_fill_pts hP).2 (h.pts_eq ▸ hxm)))
    | symm u v e ih =>
      rcases R.eqvGen_fillStep_mem e with rfl | e'
      exacts [ih hx hxm, hsymm (ih e'.1.1 e'.1.2)]
    | trans u v w e e' ih ih' =>
      rcases R.eqvGen_fillStep_mem e with rfl | d
      exacts [ih' hx hxm, htrans (ih hx hxm) (ih' d.2.1 d.2.2)]
  have hiff : ∀ x y, B.rel f x y ↔ J x y := fun x y => ⟨hchain, by
    have hpr : B.rel f p r := (R.le_fill hP).2 f p r
      ((h.rel_iff p r).2 (Or.inr (Or.inl ⟨h.rel_left, h.rel_right⟩)))
    rintro (e | ⟨e, e'⟩ | ⟨e, e'⟩)
    · exact hAB.2 f _ _ e
    · exact B.rel_trans f _ _ _ (hAB.2 f _ _ e) (B.rel_trans f _ _ _ hpr (hAB.2 f _ _ e'))
    · exact B.rel_trans f _ _ _ (hAB.2 f _ _ e)
        (B.rel_trans f _ _ _ (B.rel_symm f _ _ hpr) (hAB.2 f _ _ e'))⟩
  by_cases hpr : A.rel f p r
  · refine Or.inl (le_antisymm ?_ hAB)
    have hf : ∀ x y, B.rel f x y → A.rel f x y := fun x y e => by
      rcases hchain e with e | ⟨e, e'⟩ | ⟨e, e'⟩
      exacts [e, t e (t hpr e'), t e (t (s hpr) e')]
    refine ⟨fun t x hx => hpts ▸ hx, fun k x y e => ?_⟩
    by_cases hk : k = f
    · exact hk ▸ hf x y (hk ▸ e)
    by_cases hk' : k = g.partner f
    · subst hk'
      have back := B.rel_map _ x y e
      rw [g.partner_partner, g.vertexMap_partner] at back
      simpa [← Point.map_mul] using A.rel_map f _ _ (hf _ _ back)
    · exact hoff k hk hk' ▸ e
  · exact Or.inr ⟨hp, hr, hpr, hpts, hoff, hiff⟩

end NormalSurfaces.State
