/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Pattern.Points
import Mathlib.Tactic.LinearCombination

/-!
# Places on a rim near one corner

The points of a face that lie nearer to a corner than given places on its two edges make an arc
of the rim round that corner, so chords with ends on that arc and chords with ends off it do not
cross.

This file contains lemmas and auxiliary definitions only.
-/

namespace NormalSurfaces

namespace Point

variable {N : ℕ}

/-- The point of a corner, or of one edge at it. -/
theorem eq_corner_or_exists_other (p : Point N) {b : Fin 4} (hb : 0 < p.1 b) :
    (p.1 b = N + 1 ∧ ∀ c, c ≠ b → p.1 c = 0) ∨
      ∃ d, d ≠ b ∧ 0 < p.1 d ∧ p.1 b + p.1 d = N + 1 ∧ ∀ c, c ≠ b → c ≠ d → p.1 c = 0 := by
  classical
  by_cases h : ∀ c, c ≠ b → p.1 c = 0
  · exact Or.inl ⟨(Finset.sum_eq_single b (fun c _ hc => h c hc) (by simp)).symm.trans p.2.1, h⟩
  · push Not at h
    obtain ⟨d, hdb, hd⟩ := h
    obtain ⟨u, v, h0⟩ := p.2.2
    have key : ∀ u v b d c : Fin 4, d ≠ b → (b = u ∨ b = v) → (d = u ∨ d = v) → c ≠ b → c ≠ d →
        c ≠ u ∧ c ≠ v := by decide
    have mem : ∀ {c}, 0 < p.1 c → c = u ∨ c = v := fun {c} hc => by
      by_contra! hne
      exact hc.ne' (h0 c hne.1 hne.2)
    have hz : ∀ c, c ≠ b → c ≠ d → p.1 c = 0 := fun c hcb hcd =>
      let k := key u v b d c hdb (mem hb) (mem (Nat.pos_of_ne_zero hd)) hcb hcd
      h0 c k.1 k.2
    exact Or.inr ⟨d, hdb, Nat.pos_of_ne_zero hd,
      (Finset.sum_eq_add b d hdb.symm (fun c _ hc => hz c hc.1 hc.2) (by simp) (by simp)).symm.trans
        p.2.1, hz⟩

/-- The point `r` is not as near to the corner `b` as `p`, on each edge that they share. -/
def Beyond (b : Fin 4) (p r : Point N) : Prop :=
  r.1 b = 0 ∨ r.1 b < p.1 b ∨ ∃ c, c ≠ b ∧ 0 < r.1 c ∧ p.1 c = 0 ∧ p.1 b ≤ N

/-- The numbers of the triples beyond a given one on the arc from it to the middle corner lie off
that arc. -/
theorem rimNumber_off {x y : Fin 3 → ℕ}
    (hx : x 0 + x 1 + x 2 = N + 1 ∧ (x 0 = 0 ∨ x 1 = 0 ∨ x 2 = 0))
    (hy : y 0 + y 1 + y 2 = N + 1 ∧ (y 0 = 0 ∨ y 1 = 0 ∨ y 2 = 0)) (hpos : 0 < x 1)
    (hb : y 1 = 0 ∨ y 1 < x 1 ∨ (x 1 ≤ N ∧ (0 < y 0 ∧ x 0 = 0 ∨ 0 < y 2 ∧ x 2 = 0))) :
    (rimNumber (N + 1) y < rimNumber (N + 1) x ∨ N + 1 < rimNumber (N + 1) y) ∧
      (rimNumber (N + 1) y < N + 1 ∨ rimNumber (N + 1) x < rimNumber (N + 1) y) := by
  obtain ⟨hxs, hxz⟩ := hx
  obtain ⟨hys, hyz⟩ := hy
  by_cases h2 : x 2 = 0
  · rw [show rimNumber (N + 1) x = x 1 by simp [rimNumber, h2]]
    by_cases k2 : y 2 = 0
    · rw [show rimNumber (N + 1) y = y 1 by simp [rimNumber, k2]]
      clear hxz hyz
      omega
    by_cases k0 : y 0 = 0
    · rw [show rimNumber (N + 1) y = N + 1 + y 2 by simp [rimNumber, k2, k0]]
      clear hxz hyz
      omega
    · rw [show rimNumber (N + 1) y = 2 * (N + 1) + y 0 by simp [rimNumber, k2, k0]]
      clear hxz hb
      omega
  · have h0 : x 0 = 0 := by omega
    rw [show rimNumber (N + 1) x = N + 1 + x 2 by simp [rimNumber, h2, h0]]
    by_cases k2 : y 2 = 0
    · rw [show rimNumber (N + 1) y = y 1 by simp [rimNumber, k2]]
      clear hxz hyz
      omega
    by_cases k0 : y 0 = 0
    · rw [show rimNumber (N + 1) y = N + 1 + y 2 by simp [rimNumber, k2, k0]]
      clear hxz hyz
      omega
    · rw [show rimNumber (N + 1) y = 2 * (N + 1) + y 0 by simp [rimNumber, k2, k0]]
      clear hxz hb
      omega

/-- **Chords of an arc round a corner** do not separate places off the arc. -/
theorem sameSide_of_beyond {a b : Fin 4} {p q r s : Point N} (hba : b ≠ a)
    (hpa : p.OnFace a) (hqa : q.OnFace a) (hra : r.OnFace a) (hsa : s.OnFace a)
    (hp : 0 < p.1 b) (hq : 0 < q.1 b) (hpr : p.Beyond b r) (hps : p.Beyond b s)
    (hqr : q.Beyond b r) (hqs : q.Beyond b s) :
    SameSide (p.key a) (q.key a) (r.key a) (s.key a) := by
  have ne : ∀ {x y : Point N}, 0 < x.1 b → x.Beyond b y → x ≠ y := by
    intro x y hx h e
    subst e
    rcases h with h | h | ⟨c, _, h, h', _⟩ <;> omega
  let σ : Equiv.Perm (Fin 4) := Equiv.swap b (a.succAbove 1)
  have hσa : σ a = a := Equiv.swap_apply_of_ne_of_ne hba.symm (Fin.succAbove_ne a 1).symm
  have hσb : σ b = a.succAbove 1 := Equiv.swap_apply_left _ _
  rw [← sameSide_map_iff (σ := σ) hpa hqa hra hsa (ne hp hpr) (ne hp hps) (ne hq hqr) (ne hq hqs),
    hσa]
  have hface : ∀ {x : Point N}, x.OnFace a → (x.map σ).OnFace a := fun {x} hx => by
    simpa [hσa] using (onFace_map_iff (σ := σ) (p := x)).2 hx
  have beyond : ∀ {x y : Point N}, x.Beyond b y →
      (x.map σ).Beyond (a.succAbove 1) (y.map σ) := by
    rintro x y (h | h | ⟨c, hc, h, h', h''⟩)
    · exact Or.inl (by rw [← hσb, map_apply]; exact h)
    · exact Or.inr (Or.inl (by rw [← hσb, map_apply, map_apply]; exact h))
    · exact Or.inr (Or.inr ⟨σ c, hσb ▸ σ.injective.ne hc, by rwa [map_apply], by rwa [map_apply],
        by rwa [← hσb, map_apply]⟩)
  suffices H : ∀ p q r s : Point N, p.OnFace a → q.OnFace a → r.OnFace a → s.OnFace a →
      0 < p.1 (a.succAbove 1) → 0 < q.1 (a.succAbove 1) →
      p.Beyond (a.succAbove 1) r → p.Beyond (a.succAbove 1) s →
      q.Beyond (a.succAbove 1) r → q.Beyond (a.succAbove 1) s →
      SameSide (p.key a) (q.key a) (r.key a) (s.key a) from
    H _ _ _ _ (hface hpa) (hface hqa) (hface hra) (hface hsa) (by rwa [← hσb, map_apply])
      (by rwa [← hσb, map_apply]) (beyond hpr) (beyond hps) (beyond hqr) (beyond hqs)
  intro p q r s hpa hqa hra hsa hp hq hpr hps hqr hqs
  -- the arc of a point reaches from its number to that of the corner, `N + 1`
  have off : ∀ {x y : Point N}, x.OnFace a → y.OnFace a → 0 < x.1 (a.succAbove 1) →
      x.Beyond (a.succAbove 1) y →
      (y.key a < x.key a ∨ N + 1 < y.key a) ∧ (y.key a < N + 1 ∨ x.key a < y.key a) := by
    intro x y hx hy hpos hb
    have hb' : y.1 (a.succAbove 1) = 0 ∨ y.1 (a.succAbove 1) < x.1 (a.succAbove 1) ∨
        (x.1 (a.succAbove 1) ≤ N ∧ (0 < y.1 (a.succAbove 0) ∧ x.1 (a.succAbove 0) = 0 ∨
          0 < y.1 (a.succAbove 2) ∧ x.1 (a.succAbove 2) = 0)) := by
      rcases hb with h | h | ⟨c, hc, h, h', h''⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq (x := c) (y := a)
          (fun e => by rw [e, hy] at h; omega)
        refine Or.inr (Or.inr ⟨h'', ?_⟩)
        match i with
        | 0 => exact Or.inl ⟨h, h'⟩
        | 1 => exact absurd rfl hc
        | 2 => exact Or.inr ⟨h, h'⟩
    exact rimNumber_off hx.weights hy.weights hpos hb'
  have hpr' := off hpa hra hp hpr
  have hps' := off hpa hsa hp hps
  have hqr' := off hqa hra hq hqr
  have hqs' := off hqa hsa hq hqs
  unfold SameSide
  omega

/-- **A chord across a corner separates** the places nearer to the corner from those farther. -/
theorem not_sameSide_of_straddles {a b d e : Fin 4} {u u' r s : Point N} (hab : b ≠ a)
    (had : d ≠ a) (hae : e ≠ a) (hbd : b ≠ d) (hbe : b ≠ e) (hde : d ≠ e) (hua : u.OnFace a)
    (hua' : u'.OnFace a) (hra : r.OnFace a) (hsa : s.OnFace a) (hu : u.1 e = 0) (hu' : u'.1 d = 0)
    (hrb : 0 < r.1 b)
    (hr : r.1 e = 0 → u.1 b < r.1 b) (hr' : r.1 d = 0 → u'.1 b < r.1 b)
    (hs : s.1 e = 0 → s.1 b < u.1 b) (hs' : s.1 d = 0 → s.1 b < u'.1 b) :
    ¬ SameSide (u.key a) (u'.key a) (r.key a) (s.key a) := by
  have ne : u ≠ r ∧ u ≠ s ∧ u' ≠ r ∧ u' ≠ s :=
    ⟨fun h => (hr (h ▸ hu)).ne (h ▸ rfl), fun h => (hs (h ▸ hu)).ne (h ▸ rfl),
      fun h => (hr' (h ▸ hu')).ne (h ▸ rfl), fun h => (hs' (h ▸ hu')).ne (h ▸ rfl)⟩
  obtain ⟨π, rfl, rfl, rfl, hπa⟩ : ∃ π : Equiv.Perm (Fin 4), π.symm (a.succAbove 0) = d ∧
      π.symm (a.succAbove 1) = b ∧ π.symm (a.succAbove 2) = e ∧ π a = a := by
    have key : ∀ a b d e : Fin 4, b ≠ a → d ≠ a → e ≠ a → b ≠ d → b ≠ e → d ≠ e →
        ∃ π : Equiv.Perm (Fin 4), π.symm (a.succAbove 0) = d ∧ π.symm (a.succAbove 1) = b ∧
          π.symm (a.succAbove 2) = e ∧ π a = a := by
      decide +kernel
    exact key a b d e hab had hae hbd hbe hde
  have hface : ∀ {x : Point N}, x.OnFace a → (x.map π).OnFace a := fun {x} hx => by
    simpa [hπa] using (onFace_map_iff (σ := π) (p := x)).2 hx
  rw [← sameSide_map_iff (σ := π) hua hua' hra hsa ne.1 ne.2.1 ne.2.2.1 ne.2.2.2, hπa]
  obtain ⟨u1, u2⟩ := (hface hua).weights
  obtain ⟨v1, v2⟩ := (hface hua').weights
  obtain ⟨r1, r2⟩ := (hface hra).weights
  obtain ⟨s1, s2⟩ := (hface hsa).weights
  change (u.map π).1 (a.succAbove 2) = 0 at hu
  change (u'.map π).1 (a.succAbove 0) = 0 at hu'
  change 0 < (r.map π).1 (a.succAbove 1) at hrb
  change (r.map π).1 (a.succAbove 2) = 0 →
    (u.map π).1 (a.succAbove 1) < (r.map π).1 (a.succAbove 1) at hr
  change (r.map π).1 (a.succAbove 0) = 0 →
    (u'.map π).1 (a.succAbove 1) < (r.map π).1 (a.succAbove 1) at hr'
  change (s.map π).1 (a.succAbove 2) = 0 →
    (s.map π).1 (a.succAbove 1) < (u.map π).1 (a.succAbove 1) at hs
  change (s.map π).1 (a.succAbove 0) = 0 →
    (s.map π).1 (a.succAbove 1) < (u'.map π).1 (a.succAbove 1) at hs'
  have ku : (u.map π).key a = (u.map π).1 (a.succAbove 1) := by simp [key, rimNumber, hu]
  have ku' : (u'.map π).key a = 2 * (N + 1) - (u'.map π).1 (a.succAbove 1) := by
    simp only [key, rimNumber]
    split_ifs <;> omega
  have kr : (u.map π).key a < (r.map π).key a ∧ (r.map π).key a < (u'.map π).key a := by
    rw [ku, ku']
    simp only [key, rimNumber]
    split_ifs <;> omega
  have ks : (s.map π).key a < (u.map π).key a ∨ (u'.map π).key a < (s.map π).key a := by
    rw [ku, ku']
    simp only [key, rimNumber]
    split_ifs <;> omega
  unfold SameSide
  omega

end Point

end NormalSurfaces
