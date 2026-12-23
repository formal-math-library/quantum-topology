/-
Reading a map of the points above a height from the angles and levels of the cone.
-/
import Canon.Lemmas.Surface.Collar.ConeAngle

/-!
# Back from the cone

A map of a point `u` of the line and of the share of the way from the height at `u` up to the top
which takes one value at the shares `0` of two points that the tree makes one is a map of the
angle and the level in the cone.

These are auxiliary definitions for the proof of the classification of mapping classes; none of
them is a notion of a source.

* `Surface.Collar.share`, `Surface.Collar.coneBack`: the share and the map on the cone.
-/

noncomputable section

open Set Function
open scoped Topology

namespace Surface.Collar

variable {W H : ℝ} {δ : ℝ → ℝ} {Z : Type*} {P : ℝ → ℝ → Z}

/-- The share of the way from the height at `u` to the top which the level `s` has come. -/
def share (δ : ℝ → ℝ) (H u s : ℝ) : ℝ :=
  (s - δ u) / (H - δ u)

/-- The value at the angle `θ` and the share `σ` of the top level of a map of the points above the
height. -/
def coneBack (P : ℝ → ℝ → Z) (δ : ℝ → ℝ) (H θ σ : ℝ) : Z :=
  let u := Classical.epsilon fun u => δ u ≤ σ * H ∧ (σ = 0 ∨ angle δ H u (σ * H) = θ)
  P u (share δ H u (σ * H))

theorem share_self (u : ℝ) : share δ H u (δ u) = 0 := by
  simp [share]

theorem share_mem {u s : ℝ} (hH : δ u < H) (hu : δ u ≤ s) (hs : s ≤ H) :
    share δ H u s ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (sub_nonneg.2 hu) (sub_pos.2 hH).le,
    (div_le_one (sub_pos.2 hH)).2 (by linarith)⟩

theorem share_lerp {u : ℝ} (hH : δ u < H) (l : ℝ) :
    share δ H u (δ u + l * (H - δ u)) = l := by
  rw [share, add_sub_cancel_left, mul_div_cancel_right₀ _ (sub_pos.2 hH).ne']

theorem coneBack_zero (θ θ' : ℝ) : coneBack P δ H θ 0 = coneBack P δ H θ' 0 := by
  simp [coneBack]

namespace IsHeight

variable (h : IsHeight W δ) (hH : ∀ u, δ u < H)

include h hH

theorem exists_back {σ : ℝ} (hσ : 0 ≤ σ) (θ : ℝ) :
    ∃ u, δ u ≤ σ * H ∧ (σ = 0 ∨ angle δ H u (σ * H) = θ) := by
  rcases hσ.eq_or_lt with rfl | h0
  · obtain ⟨z, hz⟩ := h.exists_zero
    exact ⟨z, by simp [hz], .inl rfl⟩
  · obtain ⟨u, hu, e⟩ := h.exists_angle_eq hH (mul_pos h0 (h.top_pos hH)) θ
    exact ⟨u, hu, .inr e⟩

variable (hP : ∀ u v, δ u = δ v → (∀ w ∈ uIcc u v, δ u ≤ δ w) → P u 0 = P v 0)

include hP

/-- Every point above the height over the angle and the level gives the value. -/
theorem coneBack_eq {θ σ u : ℝ} (hσ : 0 ≤ σ) (hu : δ u ≤ σ * H)
    (hθ : σ = 0 ∨ angle δ H u (σ * H) = θ) :
    coneBack P δ H θ σ = P u (share δ H u (σ * H)) := by
  obtain ⟨hv, hvθ⟩ := Classical.epsilon_spec (h.exists_back hH hσ θ)
  set v := Classical.epsilon fun u => δ u ≤ σ * H ∧ (σ = 0 ∨ angle δ H u (σ * H) = θ)
  show P v (share δ H v (σ * H)) = _
  have hx : coneX δ v (σ * H) = coneX δ u (σ * H) := by
    rcases hσ.eq_or_lt with e | e
    · rw [← e, zero_mul, coneX_zero, coneX_zero]
    · exact (h.angle_eq_iff hH (mul_pos e (h.top_pos hH)).ne').1
        ((hvθ.resolve_left e.ne').trans (hθ.resolve_left e.ne').symm)
  rcases (h.coneX_eq_iff hv hu).1 hx with e | ⟨e1, e2, hb⟩
  · rw [e]
  · rw [← e1, share_self, e1, ← e2, share_self]
    exact hP v u (e1.trans e2.symm) fun w hw => e1.trans_le (hb w hw)

theorem coneBack_angle {u s : ℝ} (hu : δ u ≤ s) :
    coneBack P δ H (angle δ H u s) (s / H) = P u (share δ H u s) := by
  have hpos := h.top_pos hH
  have e : s / H * H = s := div_mul_cancel₀ _ hpos.ne'
  rw [h.coneBack_eq hH hP (div_nonneg ((h.nonneg u).trans hu) hpos.le) (u := u) (by rwa [e])
    (.inr (by rw [e])), e]

theorem coneBack_top (θ : ℝ) : coneBack P δ H θ 1 = P θ 1 := by
  rw [h.coneBack_eq hH hP zero_le_one (u := θ) (by rw [one_mul]; exact (hH θ).le)
    (.inr (by rw [one_mul]; exact h.angle_top hH θ)), one_mul, share,
    div_self (sub_pos.2 (hH θ)).ne']

theorem coneBack_shift (a θ : ℝ) {σ : ℝ} (hσ : 0 ≤ σ) :
    coneBack (fun u l => P (u + a) l) (fun v => δ (v + a)) H θ σ =
      coneBack P δ H (θ + a) σ := by
  obtain ⟨u, hu, hθ⟩ := h.exists_back hH hσ (θ + a)
  rw [h.coneBack_eq hH hP hσ hu hθ, (h.translate a).coneBack_eq (fun _ => hH _)
    (P := fun u l => P (u + a) l) (fun v w e hb => hP _ _ e fun x hx => by
      have hx' : x - a ∈ uIcc v w := by
        rcases mem_uIcc.1 hx with ⟨p, q⟩ | ⟨p, q⟩
        · exact mem_uIcc.2 (.inl ⟨by linarith, by linarith⟩)
        · exact mem_uIcc.2 (.inr ⟨by linarith, by linarith⟩)
      simpa using hb _ hx')
    hσ (u := u - a) (by simpa using hu) ?_]
  · simp [share]
  · rcases hσ.eq_or_lt with e | e
    · exact .inl e.symm
    · refine .inr ?_
      rw [h.angle_shift hH a _ (mul_pos e (h.top_pos hH)), sub_add_cancel,
        hθ.resolve_left e.ne', add_sub_cancel_right]

end IsHeight

end Surface.Collar

end
