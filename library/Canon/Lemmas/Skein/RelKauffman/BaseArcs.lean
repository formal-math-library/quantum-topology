/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RelKauffman.BaseDefs
import Canon.Lemmas.Skein.RelKauffman.GatedGerm

/-!
# The arcs of a gated family

The parameter circle of a band of a gated family with windows is cut by the middle parts of
its windows into arcs.  Every arc begins in a window, where the band enters the cylinder, runs
along the radial collar of a framed point down to the radius `5/8`, then over the open disc of
radius `5/8`, and ends along the radial collar of another framed point, in the window where the
band leaves the cylinder.

## Main results

* `Skein.RelKauffmanCylinder.IsGated.entryAt_add_abs_mul`,
  `Skein.RelKauffmanCylinder.IsGated.exitAt_sub_abs_mul`: the parameters near the two ends of
  an arc as strip parameters of the windows.
* `Skein.RelKauffmanCylinder.IsGated.apply_entry`, `Skein.RelKauffmanCylinder.IsGated.apply_exit`:
  the band along the two ends of an arc, inside the windows.
* `Skein.RelKauffmanCylinder.IsGated.vertProj_core_entry`,
  `Skein.RelKauffmanCylinder.IsGated.vertProj_core_exit`: the core along the two ends of an
  arc, down to the radius `5/8`.
* `Skein.RelKauffmanCylinder.IsGated.isArc_unique`,
  `Skein.RelKauffmanCylinder.IsGated.exists_isArc_exit`,
  `Skein.RelKauffmanCylinder.IsGated.isArc_unique_left`: every window begins one arc and ends
  one arc.
* `Skein.RelKauffmanCylinder.IsGated.innerStart_lt_innerEnd`: the two ends of an arc do not
  overlap.
* `Skein.RelKauffmanCylinder.IsGated.exists_isArc_inner`,
  `Skein.RelKauffmanCylinder.IsGated.not_inWindow_of_inner`: the inner parts of the arcs are the
  complement of the extended windows on the bands with windows.
* `Skein.RelKauffmanCylinder.arc_cases`, `Skein.RelKauffmanCylinder.arcLo_lt_arcHi`,
  `Skein.RelKauffmanCylinder.IsGated.arcLo_injective`: the two framed points of an arc are
  different, and different arcs have different smaller framed points.
* `Skein.RelKauffmanCylinder.IsGapFamily.exists_next`, `Skein.RelKauffmanCylinder.arcMatching`,
  `Skein.RelKauffmanCylinder.arcMatching_arcLo`: the matching of the framed points by the arcs.
-/

open scoped Manifold ContDiff

open Set Diagram

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

open KauffmanSphere (E3 coreLink)

variable {n : ℕ} {θ : Fin (2 * n) → ℝ} {w : ℝ} {σ : Fin n → ℝ × ℝ → E3}

/-! ### The framed points of the arcs -/

section Gates

variable {n k : ℕ}

/-- The strip of a framed point: the `g`-th framed point is an end of the strip `g / 2`. -/
def stripOf (g : Fin (2 * n)) : Fin n := ⟨g / 2, by omega⟩

/-- The framed point of the entry of a window is an end of its strip. -/
@[simp]
theorem stripOf_entryGate (cW : Fin n → ℝ) (j : Fin n) : stripOf (entryGate cW j) = j := by
  by_cases h : 0 < cW j
  · simp only [stripOf, entryGate, if_pos h, gateB]
    exact Fin.ext (by simp only; omega)
  · simp only [stripOf, entryGate, if_neg h, gateA]
    exact Fin.ext (by simp only; omega)

/-- The framed point of the exit of a window is an end of its strip. -/
@[simp]
theorem stripOf_exitGate (cW : Fin n → ℝ) (j : Fin n) : stripOf (exitGate cW j) = j := by
  by_cases h : 0 < cW j
  · simp only [stripOf, exitGate, if_pos h, gateA]
    exact Fin.ext (by simp only; omega)
  · simp only [stripOf, exitGate, if_neg h, gateB]
    exact Fin.ext (by simp only; omega)

/-- The framed point of an entry is not the framed point of an exit. -/
theorem entryGate_ne_exitGate (cW : Fin n → ℝ) (j j' : Fin n) :
    entryGate cW j ≠ exitGate cW j' := by
  intro h
  have hv := congrArg Fin.val h
  by_cases h1 : 0 < cW j <;> by_cases h2 : 0 < cW j' <;>
    simp only [entryGate, exitGate, h1, h2, if_true, if_false, gateA, gateB] at hv
  · omega
  · have hjj : j = j' := Fin.ext (by omega)
    exact h2 (hjj ▸ h1)
  · have hjj : j = j' := Fin.ext (by omega)
    exact h1 (hjj ▸ h2)
  · omega

/-- Different windows have different framed points of entry. -/
theorem entryGate_injective (cW : Fin n → ℝ) : Function.Injective (entryGate cW) := by
  intro j j' h
  have hv := congrArg Fin.val h
  by_cases h1 : 0 < cW j <;> by_cases h2 : 0 < cW j' <;>
    simp only [entryGate, h1, h2, if_true, if_false, gateA, gateB] at hv <;>
    exact Fin.ext (by omega)

/-- Different windows have different framed points of exit. -/
theorem exitGate_injective (cW : Fin n → ℝ) : Function.Injective (exitGate cW) := by
  intro j j' h
  have hv := congrArg Fin.val h
  by_cases h1 : 0 < cW j <;> by_cases h2 : 0 < cW j' <;>
    simp only [exitGate, h1, h2, if_true, if_false, gateA, gateB] at hv <;>
    exact Fin.ext (by omega)

/-- Every framed point is the entry or the exit of the window of its strip. -/
theorem eq_entryGate_or_eq_exitGate (cW : Fin n → ℝ) (g : Fin (2 * n)) :
    g = entryGate cW (stripOf g) ∨ g = exitGate cW (stripOf g) := by
  have h2 : (g : ℕ) % 2 = 0 ∨ (g : ℕ) % 2 = 1 := Nat.mod_two_eq_zero_or_one g
  by_cases hc : 0 < cW (stripOf g)
  · rcases h2 with h | h
    · right
      rw [exitGate, if_pos hc]
      exact Fin.ext (by simp only [gateA, stripOf]; omega)
    · left
      rw [entryGate, if_pos hc]
      exact Fin.ext (by simp only [gateB, stripOf]; omega)
  · rcases h2 with h | h
    · left
      rw [entryGate, if_neg hc]
      exact Fin.ext (by simp only [gateA, stripOf]; omega)
    · right
      rw [exitGate, if_neg hc]
      exact Fin.ext (by simp only [gateB, stripOf]; omega)

/-- The two framed points of an arc, in their order, and the side of the standard band along
which the arc runs. -/
theorem arc_cases (cW : Fin n → ℝ) (j j' : Fin n) :
    (entryGate cW j < exitGate cW j' ∧ arcLo cW j j' = entryGate cW j ∧
        arcHi cW j j' = exitGate cW j' ∧ arcSign cW j j' = 1) ∨
      (exitGate cW j' < entryGate cW j ∧ arcLo cW j j' = exitGate cW j' ∧
        arcHi cW j j' = entryGate cW j ∧ arcSign cW j j' = -1) := by
  rcases lt_or_gt_of_ne (entryGate_ne_exitGate cW j j') with h | h
  · exact Or.inl ⟨h, min_eq_left h.le, max_eq_right h.le, if_pos h⟩
  · exact Or.inr ⟨h, min_eq_right h.le, max_eq_left h.le, if_neg (not_lt.2 h.le)⟩

/-- The smaller framed point of an arc is smaller than the larger one. -/
theorem arcLo_lt_arcHi (cW : Fin n → ℝ) (j j' : Fin n) : arcLo cW j j' < arcHi cW j j' := by
  rcases arc_cases cW j j' with ⟨h, h1, h2, -⟩ | ⟨h, h1, h2, -⟩ <;> rw [h1, h2] <;> exact h

/-! ### The matching of the arcs -/

/-- The framed point at the other end of the arc through a framed point, for the bijection `ν`
sending every window to the window at which the arc after it ends. -/
def arcPartner (cW : Fin n → ℝ) (ν : Fin n ≃ Fin n) (g : Fin (2 * n)) : Fin (2 * n) :=
  if g = entryGate cW (stripOf g) then exitGate cW (ν (stripOf g))
  else entryGate cW (ν.symm (stripOf g))

/-- The partner of the framed point of an entry is the framed point of the exit of the arc. -/
theorem arcPartner_entryGate (cW : Fin n → ℝ) (ν : Fin n ≃ Fin n) (j : Fin n) :
    arcPartner cW ν (entryGate cW j) = exitGate cW (ν j) := by
  rw [arcPartner, stripOf_entryGate, if_pos rfl]

/-- The partner of the framed point of an exit is the framed point of the entry of the arc. -/
theorem arcPartner_exitGate (cW : Fin n → ℝ) (ν : Fin n ≃ Fin n) (j : Fin n) :
    arcPartner cW ν (exitGate cW j) = entryGate cW (ν.symm j) := by
  rw [arcPartner, stripOf_exitGate, if_neg (entryGate_ne_exitGate cW j j).symm]

/-- The partner of the partner of a framed point is the framed point. -/
theorem arcPartner_involutive (cW : Fin n → ℝ) (ν : Fin n ≃ Fin n) :
    Function.Involutive (arcPartner cW ν) := by
  intro g
  rcases eq_entryGate_or_eq_exitGate cW g with h | h
  · rw [h, arcPartner_entryGate, arcPartner_exitGate, Equiv.symm_apply_apply]
  · rw [h, arcPartner_exitGate, arcPartner_entryGate, Equiv.apply_symm_apply]

/-- No framed point is its own partner. -/
theorem arcPartner_ne (cW : Fin n → ℝ) (ν : Fin n ≃ Fin n) (g : Fin (2 * n)) :
    arcPartner cW ν g ≠ g := by
  rcases eq_entryGate_or_eq_exitGate cW g with h | h
  · rw [h, arcPartner_entryGate]
    exact (entryGate_ne_exitGate cW _ _).symm
  · rw [h, arcPartner_exitGate]
    exact entryGate_ne_exitGate cW _ _

/-- **The matching of the arcs**: the framed point at which an arc begins is matched with the
framed point at which it ends. -/
def arcMatching (cW : Fin n → ℝ) (ν : Fin n ≃ Fin n) : Matching n :=
  ⟨(arcPartner_involutive cW ν).toPerm _, by
    refine ⟨Equiv.ext fun g => ?_, fun g => ?_⟩
    · rw [Equiv.Perm.mul_apply, Function.Involutive.coe_toPerm, arcPartner_involutive cW ν g,
        Equiv.Perm.one_apply]
    · rw [Function.Involutive.coe_toPerm]
      exact arcPartner_ne cW ν g⟩

/-- The matching of the arcs sends every framed point to its partner. -/
theorem arcMatching_apply (cW : Fin n → ℝ) (ν : Fin n ≃ Fin n) (g : Fin (2 * n)) :
    (arcMatching cW ν).1 g = arcPartner cW ν g := rfl

/-- The matching of the arcs sends the smaller framed point of an arc to the larger one. -/
theorem arcMatching_arcLo (cW : Fin n → ℝ) (ν : Fin n ≃ Fin n) (j : Fin n) :
    (arcMatching cW ν).1 (arcLo cW j (ν j)) = arcHi cW j (ν j) := by
  rw [arcMatching_apply]
  rcases arc_cases cW j (ν j) with ⟨-, h1, h2, -⟩ | ⟨-, h1, h2, -⟩
  · rw [h1, h2, arcPartner_entryGate]
  · rw [h1, h2, arcPartner_exitGate, Equiv.symm_apply_apply]

/-- Different arcs have different smaller framed points. -/
theorem arcLo_injective (cW : Fin n → ℝ) (ν : Fin n ≃ Fin n) :
    Function.Injective fun j => arcLo cW j (ν j) := by
  intro j₁ j₂ h
  simp only at h
  rcases arc_cases cW j₁ (ν j₁) with ⟨-, h1, -, -⟩ | ⟨-, h1, -, -⟩ <;>
    rcases arc_cases cW j₂ (ν j₂) with ⟨-, h2, -, -⟩ | ⟨-, h2, -, -⟩ <;> rw [h1, h2] at h
  · have := congrArg stripOf h
    rwa [stripOf_entryGate, stripOf_entryGate] at this
  · exact absurd h (entryGate_ne_exitGate cW _ _)
  · exact absurd h.symm (entryGate_ne_exitGate cW _ _)
  · have := congrArg stripOf h
    rw [stripOf_exitGate, stripOf_exitGate] at this
    exact ν.injective this

/-- For a family of gaps, the window at which the arc after a window ends is a bijective
function of that window. -/
theorem IsGapFamily.exists_next {iW : Fin n → Fin k} {ent ext : Fin n → ℝ}
    (h : IsGapFamily iW ent ext) :
    ∃ (ν : Fin n ≃ Fin n) (μ : Fin n → ℤ), ∀ j, iW (ν j) = iW j ∧
      ent j + arcLen iW ent ext j = ext (ν j) + μ j := by
  choose ν μ hν hμ using exists_add_arcLen_eq iW ent ext
  have hinj : Function.Injective ν := by
    intro j₁ j₂ h12
    have e1 := hμ j₁
    have e2 := hμ j₂
    rw [← h12] at e2
    have hi : iW j₁ = iW j₂ := (hν j₁).symm.trans (by rw [h12]; exact hν j₂)
    exact (h.arc_disjoint (u := ent j₁ + arcLen iW ent ext j₁) (m := μ j₂ - μ j₁) hi
      (by linarith [h.arcLen_pos j₁]) le_rfl (by push_cast; linarith [h.arcLen_pos j₂])
      (by push_cast; linarith)).1
  exact ⟨Equiv.ofBijective ν ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩, μ,
    fun j => ⟨hν j, hμ j⟩⟩

end Gates

/-! ### The arcs of a gated family -/


/-- The strip parameters at the distance `d ≤ 3/8` from the two ends of a window, on either side,
are parameters of the extended window. -/
private theorem strip_param_mem {e d : ℝ} (he : |e| = 1) (hd0 : 0 ≤ d) (hd : d ≤ 3 / 8) :
    (-(1 / 8) ≤ 1 / 2 + e * (1 / 4 + d) ∧ 1 / 2 + e * (1 / 4 + d) ≤ 9 / 8) ∧
      -(1 / 8) ≤ 1 / 2 - e * (1 / 4 + d) ∧ 1 / 2 - e * (1 / 4 + d) ≤ 9 / 8 := by
  rcases (abs_eq zero_le_one).1 he with h | h <;> rw [h] <;>
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The strip parameters after the entry and before the exit of one window differ. -/
private theorem strip_param_ne {e d d' : ℝ} (he : |e| = 1) (hd : 0 ≤ d) (hd' : 0 ≤ d') :
    1 / 2 + e * (1 / 4 + d) ≠ 1 / 2 - e * (1 / 4 + d') := by
  rcases (abs_eq zero_le_one).1 he with h | h <;> rw [h] <;> intro hc <;> linarith

namespace IsGated

variable {k : ℕ} {Ψ : Fin k → ℝ × ℝ → E3} {iW : Fin n → Fin k} {tW cW eW : Fin n → ℝ}

/-- The parameter at the distance `d` after the entry of a window, as a strip parameter. -/
theorem entryAt_add_abs_mul (hg : IsGated σ Ψ iW tW cW eW) (l : Fin n) (d : ℝ) :
    entryAt tW cW l + |cW l| * d = tW l + cW l * (1 / 2 + eW l * (1 / 4 + d)) := by
  rcases hg.sign_cases l with ⟨h, he⟩ | ⟨h, he⟩
  · rw [entryAt, if_pos h, abs_of_pos h, he]
    ring
  · rw [entryAt, if_neg h.not_gt, abs_of_neg h, he]
    ring

/-- The parameter at the distance `d` before the exit of a window, as a strip parameter. -/
theorem exitAt_sub_abs_mul (hg : IsGated σ Ψ iW tW cW eW) (l : Fin n) (d : ℝ) :
    exitAt tW cW l - |cW l| * d = tW l + cW l * (1 / 2 - eW l * (1 / 4 + d)) := by
  rcases hg.sign_cases l with ⟨h, he⟩ | ⟨h, he⟩
  · rw [exitAt, if_pos h, abs_of_pos h, he]
    ring
  · rw [exitAt, if_neg h.not_gt, abs_of_neg h, he]
    ring

/-- The arc after a window ends at one window only, with one integer of periods. -/
theorem isArc_unique (hθ : IsStdAngles θ w) (hσ : IsOuterStrips θ w σ)
    (hg : IsGated σ Ψ iW tW cW eW) {j j' j'' : Fin n} {m m'' : ℤ}
    (h : IsArc iW tW cW j j' m) (h' : IsArc iW tW cW j j'' m'') : j' = j'' ∧ m = m'' := by
  have e1 := hg.exitAt_sub_abs_mul j' 0
  have e2 := hg.exitAt_sub_abs_mul j'' 0
  rw [mul_zero, sub_zero] at e1 e2
  have hx := strip_param_mem (hg.sign j').2 le_rfl (by norm_num)
  have hx' := strip_param_mem (hg.sign j'').2 le_rfl (by norm_num)
  have heq : tW j' + cW j' * (1 / 2 - eW j' * (1 / 4 + 0)) + m =
      tW j'' + cW j'' * (1 / 2 - eW j'' * (1 / 4 + 0)) + m'' := by
    rw [← e1, ← e2, ← h.2, ← h'.2]
  obtain ⟨rfl, -⟩ := hg.extWindow_unique hθ hσ (h.1.trans h'.1.symm) hx.2.1 hx.2.2 hx'.2.1
    hx'.2.2 heq
  refine ⟨rfl, ?_⟩
  have hm : (m : ℝ) = m'' := by linarith [h.2, h'.2]
  exact_mod_cast hm

/-- **The inner part of an arc is not empty**: the extended windows at the two ends of an arc do
not overlap. -/
theorem innerStart_lt_innerEnd (hθ : IsStdAngles θ w) (hσ : IsOuterStrips θ w σ)
    (hg : IsGated σ Ψ iW tW cW eW) {j j' : Fin n} {m : ℤ} (h : IsArc iW tW cW j j' m) :
    innerStart tW cW j < innerEnd iW tW cW j j' := by
  by_contra hcon
  rw [not_lt] at hcon
  have hc1 : 0 < |cW j| := abs_pos.2 (hg.cW_ne_zero j)
  have hc2 : 0 < |cW j'| := abs_pos.2 (hg.cW_ne_zero j')
  have hℓ := (hg.isGapFamily hσ).arcLen_pos j
  have harc := h.2
  unfold innerStart innerEnd at hcon
  set ℓ := arcLen iW (entryAt tW cW) (exitAt tW cW) j with hℓdef
  rcases le_or_gt (entryAt tW cW j + ℓ) (entryAt tW cW j + 3 / 8 * |cW j|) with hA | hB
  · -- the exit of the arc lies in the extended window of its entry
    have hd0 : 0 ≤ ℓ / |cW j| := (div_pos hℓ hc1).le
    have hd1 : ℓ / |cW j| ≤ 3 / 8 := by
      rw [div_le_iff₀ hc1]
      linarith
    have e1 := hg.entryAt_add_abs_mul j (ℓ / |cW j|)
    have e2 := hg.exitAt_sub_abs_mul j' 0
    rw [mul_div_cancel₀ _ hc1.ne'] at e1
    rw [mul_zero, sub_zero] at e2
    have hx := strip_param_mem (hg.sign j).2 hd0 hd1
    have hx' := strip_param_mem (hg.sign j').2 le_rfl (by norm_num)
    have heq : tW j + cW j * (1 / 2 + eW j * (1 / 4 + ℓ / |cW j|)) + ((0 : ℤ) : ℝ) =
        tW j' + cW j' * (1 / 2 - eW j' * (1 / 4 + 0)) + m := by
      rw [← e1, ← e2, Int.cast_zero, add_zero]
      exact harc
    obtain ⟨rfl, hxx⟩ := hg.extWindow_unique hθ hσ h.1.symm hx.1.1 hx.1.2 hx'.2.1 hx'.2.2 heq
    exact strip_param_ne (hg.sign j).2 hd0 le_rfl hxx
  · -- the end of the extended window of the entry lies in the extended window of the exit
    set d' := (entryAt tW cW j + ℓ - (entryAt tW cW j + 3 / 8 * |cW j|)) / |cW j'| with hd'
    have hd0 : 0 ≤ d' := (div_pos (by linarith) hc2).le
    have hd1 : d' ≤ 3 / 8 := by
      rw [hd', div_le_iff₀ hc2]
      linarith
    have e1 := hg.entryAt_add_abs_mul j (3 / 8)
    have e2 := hg.exitAt_sub_abs_mul j' d'
    have hmul : |cW j'| * d' = entryAt tW cW j + ℓ - (entryAt tW cW j + 3 / 8 * |cW j|) := by
      rw [hd', mul_div_cancel₀ _ hc2.ne']
    have hx := strip_param_mem (hg.sign j).2 (by norm_num : (0 : ℝ) ≤ 3 / 8) le_rfl
    have hx' := strip_param_mem (hg.sign j').2 hd0 hd1
    have heq : tW j + cW j * (1 / 2 + eW j * (1 / 4 + 3 / 8)) + ((0 : ℤ) : ℝ) =
        tW j' + cW j' * (1 / 2 - eW j' * (1 / 4 + d')) + m := by
      rw [← e1, ← e2, hmul, Int.cast_zero, add_zero]
      linarith
    obtain ⟨rfl, hxx⟩ := hg.extWindow_unique hθ hσ h.1.symm hx.1.1 hx.1.2 hx'.2.1 hx'.2.2 heq
    exact strip_param_ne (hg.sign j).2 (by norm_num) hd0 hxx

/-- **Outside the extended windows a band with windows runs through the inner parts of its
arcs.** -/
theorem exists_isArc_inner (hσ : IsOuterStrips θ w σ) (hg : IsGated σ Ψ iW tW cW eW) {i : Fin k}
    {u : ℝ} (hi : ∃ l, iW l = i) (hu : ¬ InWindow iW tW cW (-(1 / 8)) (9 / 8) i u) :
    ∃ (j j' : Fin n) (m m' : ℤ), IsArc iW tW cW j j' m ∧ iW j = i ∧
      innerStart tW cW j < u + m' ∧ u + m' < innerEnd iW tW cW j j' := by
  obtain ⟨j, m', hj, h1, h2⟩ := (hg.isGapFamily hσ).exists_mem_arc hi (fun l m hl h3 h4 => by
    obtain ⟨x, hx⟩ := hg.exists_param l (u - m)
    have hx' := (hg.exitAt_lt_iff l x).mp ⟨by rw [hx]; linarith, by rw [hx]; linarith⟩
    exact hu ⟨l, m, x, hl, by linarith [hx'.1], by linarith [hx'.2], by rw [hx]; ring⟩)
  obtain ⟨j', m, hj', he⟩ := exists_add_arcLen_eq iW (entryAt tW cW) (exitAt tW cW) j
  have hc1 : 0 < |cW j| := abs_pos.2 (hg.cW_ne_zero j)
  have hc2 : 0 < |cW j'| := abs_pos.2 (hg.cW_ne_zero j')
  refine ⟨j, j', m, m', ⟨hj', he⟩, hj, ?_, ?_⟩
  · by_contra hcon
    rw [not_lt, innerStart] at hcon
    have hd0 : 0 ≤ (u + m' - entryAt tW cW j) / |cW j| := div_nonneg (by linarith) hc1.le
    have hd1 : (u + m' - entryAt tW cW j) / |cW j| ≤ 3 / 8 := by
      rw [div_le_iff₀ hc1]
      linarith
    have e1 := hg.entryAt_add_abs_mul j ((u + m' - entryAt tW cW j) / |cW j|)
    rw [mul_div_cancel₀ _ hc1.ne'] at e1
    have hx := strip_param_mem (hg.sign j).2 hd0 hd1
    refine hu ⟨j, -m', _, hj, hx.1.1, hx.1.2, ?_⟩
    rw [← e1]
    push_cast
    ring
  · by_contra hcon
    rw [not_lt, innerEnd] at hcon
    set ℓ := arcLen iW (entryAt tW cW) (exitAt tW cW) j with hℓdef
    have hd0 : 0 ≤ (entryAt tW cW j + ℓ - (u + m')) / |cW j'| := div_nonneg (by linarith) hc2.le
    have hd1 : (entryAt tW cW j + ℓ - (u + m')) / |cW j'| ≤ 3 / 8 := by
      rw [div_le_iff₀ hc2]
      linarith
    have e2 := hg.exitAt_sub_abs_mul j' ((entryAt tW cW j + ℓ - (u + m')) / |cW j'|)
    rw [mul_div_cancel₀ _ hc2.ne'] at e2
    have hx := strip_param_mem (hg.sign j').2 hd0 hd1
    refine hu ⟨j', m - m', _, hj'.trans hj, hx.2.1, hx.2.2, ?_⟩
    rw [← e2]
    push_cast
    linarith

/-- Different arcs have different smaller framed points. -/
theorem arcLo_injective (hσ : IsOuterStrips θ w σ) (hg : IsGated σ Ψ iW tW cW eW)
    {j₁ j₁' j₂ j₂' : Fin n} {m₁ m₂ : ℤ} (h₁ : IsArc iW tW cW j₁ j₁' m₁)
    (h₂ : IsArc iW tW cW j₂ j₂' m₂) (h : arcLo cW j₁ j₁' = arcLo cW j₂ j₂') : j₁ = j₂ := by
  have hgap := hg.isGapFamily hσ
  unfold arcLo at h
  rcases min_choice (entryGate cW j₁) (exitGate cW j₁') with e1 | e1 <;>
    rcases min_choice (entryGate cW j₂) (exitGate cW j₂') with e2 | e2 <;> rw [e1, e2] at h
  · exact entryGate_injective cW h
  · exact absurd h (entryGate_ne_exitGate cW j₁ j₂')
  · exact absurd h.symm (entryGate_ne_exitGate cW j₂ j₁')
  · have hjj : j₁' = j₂' := exitGate_injective cW h
    subst hjj
    have h3 := h₁.2
    have h4 := h₂.2
    exact (hgap.arc_disjoint (h₁.1.symm.trans h₂.1)
      (u := entryAt tW cW j₁ + arcLen iW (entryAt tW cW) (exitAt tW cW) j₁) (m := m₂ - m₁)
      (by linarith [hgap.arcLen_pos j₁]) le_rfl
      (by push_cast; linarith [hgap.arcLen_pos j₂]) (by push_cast; linarith)).1

/-! ### The band along the two ends of an arc -/

/-- After an entry, inside the window, the band is the radial collar of the framed point of
the entry, run through against its direction. -/
theorem apply_entry (hg : IsGated σ Ψ iW tW cW eW) (hσ : IsOuterStrips θ w σ) (j : Fin n)
    {d t : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 1 / 4) (ht : |t| ≤ 1) :
    Ψ (iW j) (entryAt tW cW j + |cW j| * d, t) =
      RelKauffmanCylinder.collar (θ (entryGate cW j)) w (1 - d) (-t) := by
  rw [hg.entryAt_add_abs_mul j d]
  rcases hg.sign_cases j with ⟨h, he⟩ | ⟨h, he⟩
  · have e := hg.apply_window j 0 (x := 1 / 2 + 1 * (1 / 4 + d)) (by linarith) (by linarith) ht
    rw [Int.cast_zero, add_zero, he, one_mul t, hσ.finish j _ _ (by linarith)] at e
    rw [he, e, entryGate, if_pos h]
    congr 1
    ring
  · have e := hg.apply_window j 0 (x := 1 / 2 + -1 * (1 / 4 + d)) (by linarith) (by linarith)
      ht
    rw [Int.cast_zero, add_zero, he, neg_one_mul t, hσ.start j _ _ (by linarith)] at e
    rw [he, e, entryGate, if_neg h.not_gt]
    congr 1
    ring

/-- Before an exit, inside the window, the band is the radial collar of the framed point of the
exit, run through along its direction. -/
theorem apply_exit (hg : IsGated σ Ψ iW tW cW eW) (hσ : IsOuterStrips θ w σ) (j : Fin n)
    (m : ℤ) {d t : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 1 / 4) (ht : |t| ≤ 1) :
    Ψ (iW j) (exitAt tW cW j - |cW j| * d + m, t) =
      RelKauffmanCylinder.collar (θ (exitGate cW j)) w (1 - d) t := by
  rw [hg.exitAt_sub_abs_mul j d]
  rcases hg.sign_cases j with ⟨h, he⟩ | ⟨h, he⟩
  · have e := hg.apply_window j m (x := 1 / 2 - 1 * (1 / 4 + d)) (by linarith) (by linarith) ht
    rw [he, one_mul t, hσ.start j _ _ (by linarith)] at e
    rw [he, e, exitGate, if_pos h]
    congr 1
    ring
  · have e := hg.apply_window j m (x := 1 / 2 - -1 * (1 / 4 + d)) (by linarith) (by linarith)
      ht
    rw [he, neg_one_mul t, hσ.finish j _ _ (by linarith), neg_neg] at e
    rw [he, e, exitGate, if_neg h.not_gt]
    congr 1
    ring

/-- After an entry the core runs over the ray of the framed point of the entry, down to the
radius `5/8`: at the distance `d` from the lateral surface it is over the point of radius
`1 - d`. -/
theorem vertProj_core_entry (hg : IsGated σ Ψ iW tW cW eW) (hσ : IsOuterStrips θ w σ)
    (j : Fin n) {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 3 / 8) :
    vertProj (Ψ (iW j) (entryAt tW cW j + |cW j| * d, 0)) =
      vertProj (RelKauffmanCylinder.collar (θ (entryGate cW j)) w (1 - d) 0) := by
  rw [hg.entryAt_add_abs_mul j d]
  rcases hg.sign_cases j with ⟨h, he⟩ | ⟨h, he⟩
  · rw [he, hg.vertProj_core j (by linarith) (by linarith), hσ.finish j _ _ (by linarith),
      entryGate, if_pos h, neg_zero]
    congr 2
    ring
  · rw [he, hg.vertProj_core j (by linarith) (by linarith), hσ.start j _ _ (by linarith),
      entryGate, if_neg h.not_gt]
    congr 2
    ring

/-- Before an exit the core runs over the ray of the framed point of the exit, from the radius
`5/8` on: at the distance `d` from the lateral surface it is over the point of radius
`1 - d`. -/
theorem vertProj_core_exit (hg : IsGated σ Ψ iW tW cW eW) (hσ : IsOuterStrips θ w σ)
    (j : Fin n) (m : ℤ) {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 3 / 8) :
    vertProj (Ψ (iW j) (exitAt tW cW j - |cW j| * d + m, 0)) =
      vertProj (RelKauffmanCylinder.collar (θ (exitGate cW j)) w (1 - d) 0) := by
  rw [hg.band.apply_add_int, hg.exitAt_sub_abs_mul j d]
  rcases hg.sign_cases j with ⟨h, he⟩ | ⟨h, he⟩
  · rw [he, hg.vertProj_core j (by linarith) (by linarith), hσ.start j _ _ (by linarith),
      exitGate, if_pos h]
    congr 2
    ring
  · rw [he, hg.vertProj_core j (by linarith) (by linarith), hσ.finish j _ _ (by linarith),
      exitGate, if_neg h.not_gt, neg_zero]
    congr 2
    ring

/-! ### Every window ends one arc -/

/-- Every window ends an arc. -/
theorem exists_isArc_exit (hg : IsGated σ Ψ iW tW cW eW) (hσ : IsOuterStrips θ w σ)
    (l : Fin n) : ∃ (j : Fin n) (m : ℤ), IsArc iW tW cW j l m := by
  obtain ⟨j, m, hj, he⟩ := (hg.isGapFamily hσ).exists_add_arcLen_eq_exit l
  exact ⟨j, m, hj.symm, he⟩

/-- A window ends one arc only, with one integer of periods. -/
theorem isArc_unique_left (hσ : IsOuterStrips θ w σ) (hg : IsGated σ Ψ iW tW cW eW)
    {j₁ j₂ j' : Fin n} {m₁ m₂ : ℤ} (h₁ : IsArc iW tW cW j₁ j' m₁)
    (h₂ : IsArc iW tW cW j₂ j' m₂) : j₁ = j₂ ∧ m₁ = m₂ := by
  have hgap := hg.isGapFamily hσ
  have hp₁ := hgap.arcLen_pos j₁
  have hp₂ := hgap.arcLen_pos j₂
  have e₁ := h₁.2
  have e₂ := h₂.2
  obtain ⟨e, hm⟩ := hgap.arc_disjoint (j := j₁) (j' := j₂) (h₁.1.symm.trans h₂.1)
    (u := entryAt tW cW j₁ + arcLen iW (entryAt tW cW) (exitAt tW cW) j₁) (m := m₂ - m₁)
    (by linarith) le_rfl (by push_cast; linarith) (by push_cast; linarith)
  exact ⟨e, by omega⟩

/-! ### The inner parts of the arcs and the extended windows -/

/-- A strip parameter of an extended window outside the open middle part of the window is at a
distance at most `3/8` from the lateral surface, after the entry or before the exit. -/
theorem exists_entry_or_exit (hg : IsGated σ Ψ iW tW cW eW) (l : Fin n) {x : ℝ}
    (hx : -(1 / 8) ≤ x) (hx1 : x ≤ 9 / 8) (hmid : ¬ (1 / 4 < x ∧ x < 3 / 4)) :
    (∃ d, 0 ≤ d ∧ d ≤ 3 / 8 ∧ tW l + cW l * x = entryAt tW cW l + |cW l| * d) ∨
      ∃ d, 0 ≤ d ∧ d ≤ 3 / 8 ∧ tW l + cW l * x = exitAt tW cW l - |cW l| * d := by
  have hcases : x ≤ 1 / 4 ∨ 3 / 4 ≤ x := by
    rcases le_or_gt x (1 / 4) with h4 | h4
    · exact Or.inl h4
    · exact Or.inr (not_lt.1 fun h5 => hmid ⟨h4, h5⟩)
  rcases hg.sign_cases l with ⟨-, he⟩ | ⟨-, he⟩
  · rcases hcases with h4 | h4
    · refine Or.inr ⟨1 / 4 - x, by linarith, by linarith, ?_⟩
      rw [hg.exitAt_sub_abs_mul l, he]
      ring
    · refine Or.inl ⟨x - 3 / 4, by linarith, by linarith, ?_⟩
      rw [hg.entryAt_add_abs_mul l, he]
      ring
  · rcases hcases with h4 | h4
    · refine Or.inl ⟨1 / 4 - x, by linarith, by linarith, ?_⟩
      rw [hg.entryAt_add_abs_mul l, he]
      ring
    · refine Or.inr ⟨x - 3 / 4, by linarith, by linarith, ?_⟩
      rw [hg.exitAt_sub_abs_mul l, he]
      ring

/-- **The inner part of an arc meets no extended window.** -/
theorem not_inWindow_of_inner (hθ : IsStdAngles θ w) (hσ : IsOuterStrips θ w σ)
    (hg : IsGated σ Ψ iW tW cW eW) {j j' : Fin n} {m : ℤ} (h : IsArc iW tW cW j j' m) {s : ℝ}
    {m' : ℤ} (h1 : innerStart tW cW j < s + m') (h2 : s + m' < innerEnd iW tW cW j j') :
    ¬ InWindow iW tW cW (-(1 / 8)) (9 / 8) (iW j) s := by
  rintro ⟨l, z, x, hl, hx, hx1, hs⟩
  have hgap := hg.isGapFamily hσ
  have hcj : 0 < |cW j| := abs_pos.2 (hg.cW_ne_zero j)
  have hcj' : 0 < |cW j'| := abs_pos.2 (hg.cW_ne_zero j')
  have hcl : 0 < |cW l| := abs_pos.2 (hg.cW_ne_zero l)
  rw [innerStart] at h1
  rw [innerEnd] at h2
  have hu1 : entryAt tW cW j < s + m' := by linarith
  have hu2 : s + m' < entryAt tW cW j + arcLen iW (entryAt tW cW) (exitAt tW cW) j := by
    linarith
  by_cases hmid : 1 / 4 < x ∧ x < 3 / 4
  · have hx' := (hg.exitAt_lt_iff l x).mpr hmid
    exact hgap.not_gap_lt hl (z + m') (by push_cast; linarith [hx'.1])
      (by push_cast; linarith [hx'.2])
  rcases hg.exists_entry_or_exit l hx hx1 hmid with ⟨d, hd0, hd1, he⟩ | ⟨d, hd0, hd1, he⟩
  · -- after the entry of the window `l`: the parameter lies in the arc which begins there
    obtain ⟨l', ml, hl'⟩ := exists_add_arcLen_eq iW (entryAt tW cW) (exitAt tW cW) l
    have hlt := hg.innerStart_lt_innerEnd hθ hσ (j := l) (j' := l') (m := ml) hl'
    rw [innerStart, innerEnd] at hlt
    have hcl' : 0 < |cW l'| := abs_pos.2 (hg.cW_ne_zero l')
    have hd : |cW l| * d ≤ 3 / 8 * |cW l| := by nlinarith
    have hd' : 0 ≤ |cW l| * d := mul_nonneg hcl.le hd0
    obtain ⟨rfl, hz⟩ := hgap.arc_disjoint (j := j) (j' := l) hl.symm (u := s + m')
      (m := -(z + m')) hu1.le hu2.le (by push_cast; linarith) (by push_cast; linarith)
    have hz' : ((z + m' : ℤ) : ℝ) = 0 := by
      have : z + m' = 0 := by omega
      exact_mod_cast this
    push_cast at hz'
    linarith
  · -- before the exit of the window `l`: the parameter lies in the arc which ends there
    obtain ⟨j₀, m₀, h₀⟩ := hg.exists_isArc_exit hσ l
    have hlt := hg.innerStart_lt_innerEnd hθ hσ h₀
    rw [innerStart, innerEnd] at hlt
    have hcj₀ : 0 < |cW j₀| := abs_pos.2 (hg.cW_ne_zero j₀)
    have hd : |cW l| * d ≤ 3 / 8 * |cW l| := by nlinarith
    have hd' : 0 ≤ |cW l| * d := mul_nonneg hcl.le hd0
    have e₀ := h₀.2
    obtain ⟨rfl, hz⟩ := hgap.arc_disjoint (j := j) (j' := j₀) (hl.symm.trans h₀.1)
      (u := s + m') (m := m₀ - (z + m')) hu1.le hu2.le (by push_cast; linarith)
      (by push_cast; linarith)
    obtain ⟨rfl, rfl⟩ := hg.isArc_unique hθ hσ h₀ h
    have hz' : ((m₀ - (z + m') : ℤ) : ℝ) = 0 := by exact_mod_cast hz
    push_cast at hz'
    linarith

end IsGated

end RelKauffmanCylinder

end Skein
