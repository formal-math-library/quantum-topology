/-
The curtains of the lenses of the polygon of a normal form.
-/
import Canon.Lemmas.Vassiliev.LensFamily.Shift

/-!
# The curtains of the lenses

The properties of a lens family that concern the curtains of the lenses of the polygon of a
normal form: an edge meets at most one lens, the edges over a curtain run counterclockwise,
and the vertical projection is injective on the union of the lens edges.
-/

open scoped Manifold ContDiff

namespace Vassiliev

open PolyLink Knot

variable {k : ℕ}

/-- A window of smaller half-width is contained in a window of larger half-width. -/
theorem NearMod.mono {r r' a t : ℝ} (h : NearMod r a t) (hr : r ≤ r') :
    NearMod r' a t := by
  obtain ⟨m, hm⟩ := h
  exact ⟨m, hm.trans hr⟩

/-- A parameter close to `a` is in the window of `a`. -/
theorem nearMod_of_abs_le {r a t : ℝ} (h : |t - a| ≤ r) : NearMod r a t :=
  ⟨0, by simpa using h⟩

namespace IsLensPolygon

variable {κ : ℝ → R3} {ζ : Fin k → ℝ → ℝ} {a b : Fin k → ℝ} {up : Fin k → Bool} {η μ : ℝ}
  {x y : Fin k → R3} {N : ℕ} {P : PolyLink 1} {v : ℤ → R3} {ρ e ν ρ₃ : ℝ}

/-- **An edge meets at most one lens.** -/
theorem eq_of_lensD_ne (h : IsLensPolygon κ ζ a b up η μ x y N P v ρ e ν ρ₃) {l l' : Fin k}
    {ed : R3 × R3} (he : ed ∈ P.edges)
    (hl : lensD N v ζ up l ed.1 ≠ 0 ∨ lensD N v ζ up l ed.2 ≠ 0)
    (hl' : lensD N v ζ up l' ed.1 ≠ 0 ∨ lensD N v ζ up l' ed.2 ≠ 0) : l = l' := by
  obtain ⟨j, rfl⟩ := (h.edges ed).1 he
  have hη := h.windowed.eta_pos
  obtain ⟨t, ht, hpt⟩ := h.exists_param_of_lens hl (le_refl 0) zero_le_one
  obtain ⟨t', ht', hpt'⟩ := h.exists_param_of_lens hl' (le_refl 0) zero_le_one
  obtain ⟨m, hm⟩ := h.inj t t' (hpt.trans hpt'.symm)
  by_contra hne
  refine h.windowed.sep_aa l l' hne t (nearMod_of_abs_le (ht.trans (by linarith))) ⟨m, ?_⟩
  have e1 : t - a l' - m * (2 * Real.pi) = t' - a l' := by linarith
  rw [e1]
  exact ht'.trans (by linarith)

/-- **An edge with a point on a vertical line through a curtain runs counterclockwise.** -/
theorem pos_of_sameProj_curtain (h : IsLensPolygon κ ζ a b up η μ x y N P v ρ e ν ρ₃) {l : Fin k}
    {p : R3} (hp : p ∈ P.curtain (lensD N v ζ up) l) {ed : R3 × R3} (he : ed ∈ P.edges) {z : R3}
    (hz : z ∈ segment ℝ ed.1 ed.2) (hs : SameProj z p) : 0 < cross2 ed.1 ed.2 := by
  have hη := h.windowed.eta_pos
  have hmesh := h.mesh
  have hmp := h.mesh_pos
  have hN' : (0 : ℝ) < N := by exact_mod_cast h.pos
  obtain ⟨ed₁, t, -, -, ht, -, hpt⟩ := h.exists_param_of_mem_curtain hp
  obtain ⟨j, rfl, s, h0, h1, -, rfl⟩ := h.exists_param_of_mem_segment he hz
  have key : ∀ m : ℤ, |2 * Real.pi * j / N + s * (2 * Real.pi / N) - m * (2 * Real.pi) - a l| ≤
        3 * η ∨
      |2 * Real.pi * j / N + s * (2 * Real.pi / N) - m * (2 * Real.pi) - b l| ≤ 3 * η →
      0 < cross2 (v j) (v (j + 1)) := by
    intro m hm
    have e1 : 2 * Real.pi * ((j + -m * N : ℤ) : ℝ) / N =
        2 * Real.pi * j / N - m * (2 * Real.pi) := by
      push_cast
      field_simp
      ring
    have h2 := h.cross_pos l (j + -m * N) (by
      rw [e1]
      rcases hm with hm | hm
      · left
        rw [abs_le] at hm ⊢
        constructor <;> nlinarith [hm.1, hm.2]
      · right
        rw [abs_le] at hm ⊢
        constructor <;> nlinarith [hm.1, hm.2])
    rw [apply_add_int_mul h.periodic,
      show j + -m * (N : ℤ) + 1 = (j + 1) + -m * N by ring, apply_add_int_mul h.periodic] at h2
    exact h2
  rcases h.nearMod_of_sameProj (ht.trans (by linarith)) (hpt.symm.trans hs.symm) with
    ⟨m, hm⟩ | ⟨m, hm⟩
  · exact key m (Or.inl (by
      rw [show 2 * Real.pi * j / N + s * (2 * Real.pi / N) - m * (2 * Real.pi) - a l =
        2 * Real.pi * j / N + s * (2 * Real.pi / N) - a l - m * (2 * Real.pi) by ring]
      exact hm))
  · exact key m (Or.inr (by
      rw [show 2 * Real.pi * j / N + s * (2 * Real.pi / N) - m * (2 * Real.pi) - b l =
        2 * Real.pi * j / N + s * (2 * Real.pi / N) - b l - m * (2 * Real.pi) by ring]
      exact hm))

/-- **The projection is injective on the union of the lens edges.** -/
theorem eq_of_sameProj_lens (h : IsLensPolygon κ ζ a b up η μ x y N P v ρ e ν ρ₃) {l l' : Fin k}
    {ed ed' : R3 × R3} (he : ed ∈ P.edges)
    (hl : lensD N v ζ up l ed.1 ≠ 0 ∨ lensD N v ζ up l ed.2 ≠ 0) (he' : ed' ∈ P.edges)
    (hl' : lensD N v ζ up l' ed'.1 ≠ 0 ∨ lensD N v ζ up l' ed'.2 ≠ 0) {p p' : R3}
    (hp : p ∈ segment ℝ ed.1 ed.2) (hp' : p' ∈ segment ℝ ed'.1 ed'.2) (hs : SameProj p p') :
    p = p' := by
  have hη := h.windowed.eta_pos
  obtain ⟨j, rfl⟩ := (h.edges ed).1 he
  obtain ⟨j', rfl⟩ := (h.edges ed').1 he'
  rw [segment_eq_image_lineMap] at hp hp'
  obtain ⟨s, ⟨h0, h1⟩, rfl⟩ := hp
  obtain ⟨s', ⟨h0', h1'⟩, rfl⟩ := hp'
  obtain ⟨t, ht, hpt⟩ := h.exists_param_of_lens hl h0 h1
  obtain ⟨t', ht', hpt'⟩ := h.exists_param_of_lens hl' h0' h1'
  rw [← hpt, ← hpt'] at hs ⊢
  rcases h.nearMod_of_sameProj (ht.trans (by linarith)) hs with ⟨m, hm⟩ | hb
  · have hll : l = l' := by
      by_contra hne
      exact h.windowed.sep_aa l' l (Ne.symm hne) t' (nearMod_of_abs_le (ht'.trans (by linarith)))
        ⟨m, hm.trans (by linarith)⟩
    subst hll
    have e1 : t = t' - m * (2 * Real.pi) :=
      h.eq_of_sameProj_a (ht.trans (by linarith))
        (by
          rw [show t' - m * (2 * Real.pi) - a l = t' - a l - m * (2 * Real.pi) by ring]
          exact hm.trans (by linarith))
        (by rw [polyPath_sub_int_mul h.periodic]; exact hs)
    rw [e1, polyPath_sub_int_mul h.periodic]
  · exact absurd (hb.mono (by linarith))
      (h.windowed.sep_ab l' l t' (nearMod_of_abs_le (ht'.trans (by linarith))))

end IsLensPolygon

end Vassiliev
