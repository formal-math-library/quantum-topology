/-
The cobordism that caps a pair of parallels off and bears it anew, for every cable.
-/
import Canon.Lemmas.StatementNotions.CapCup
import Canon.Models.StatementNotions.Shapes.Constructor

/-!
# The cobordism `⌣ ∘ ⌢` exists

The old strands, the arc at the radii from `1/2` to `5/8` and the arc at the radii from `3/4` to
`1` are a profile of the cable with a further pair, so that they have a diagram.

## Main results

* `StatementNotions.exists_capCupDiagram`: the cobordism in every cable with a further pair.
-/

open scoped Manifold ContDiff
open Lasagna Lasagna.Shape Metric Set

noncomputable section

namespace StatementNotions

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- **The curves are a profile** of the cable with a further pair. -/
theorem isProfile_capCup (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) :
    IsProfile (1 / 2) (addPair k i) (addPair k i) (capCupComp k i) (capCupCurve k i) := by
  have hflip : ∀ u ∈ Icc (0 : ℝ) 1, 1 - u ∈ Icc (0 : ℝ) 1 := fun u hu =>
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hhalf : ∀ s ∈ Icc (0 : ℝ) 1, Real.pi * Real.cos (Real.pi * s) = 0 → s = 1 / 2 := by
    intro s hs h
    have h0 := (mul_eq_zero.1 h).resolve_left Real.pi_pos.ne'
    refine mul_left_cancel₀ Real.pi_pos.ne' (Real.injOn_cos
      ⟨mul_nonneg Real.pi_pos.le hs.1, mul_le_of_le_one_right Real.pi_pos.le hs.2⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ ?_)
    rw [h0, show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  have hrow : ∀ (a : Strand k), ∃ u₀ u₁ : ℝ, (u₀ = 0 ∨ u₀ = 1) ∧ (u₁ = 0 ∨ u₁ = 1) ∧
      shellRadius a.direction u₀ = 1 / 2 ∧ shellRadius a.direction u₁ = 1 := fun a => by
    rcases a.direction_eq with h | h
    · exact ⟨0, 1, .inl rfl, .inr rfl, by simp only [shellRadius, h]; ring,
        by simp only [shellRadius, h]; ring⟩
    · exact ⟨1, 0, .inr rfl, .inl rfl, by simp only [shellRadius, h]; ring,
        by simp only [shellRadius, h]; ring⟩
  refine ⟨contDiff_capCupCurve k i, fun x u hu => capCupCurve_mem_Icc k i x hu, fun x u hu => ?_,
    fun x u hu h => ?_, fun x y u hu v hv hc h => capCupCurve_injective k i hu hv hc h,
    fun x u hu => ?_, fun a => ?_, fun a => ?_⟩
  · rcases x with a | _ | _
    · show shellRadius a.direction u ∈ Ioo (1 / 2 : ℝ) 1
      rcases a.direction_eq with h | h <;> simp only [shellRadius, h] <;>
        constructor <;> linarith [hu.1, hu.2]
    · exact ⟨(radius_bounds_of_mem_Ioo hu).1,
        (radius_bounds (Ioo_subset_Icc_self hu)).1.2.trans_lt (by norm_num)⟩
    · have hu' : 1 - u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      exact ⟨lt_of_lt_of_le (by norm_num) (radius_bounds (Ioo_subset_Icc_self hu')).2.1,
        (radius_bounds_of_mem_Ioo hu').2⟩
  · rw [(hasDerivAt_capCupCurve k i x u).deriv] at h ⊢
    rcases x with a | _ | _
    · exact absurd h (div_ne_zero a.direction_ne_zero two_ne_zero)
    · obtain rfl := hhalf u hu (by simpa using h)
      exact (deriv_pairArc_half_re k i).ne
    · have h' := hhalf _ (hflip u hu) (by simpa using h)
      simp only [h', Complex.neg_re]
      exact (neg_pos.2 (deriv_pairArc_half_re k i)).ne'
  · rw [(hasDerivAt_capCupCurve k i x u).deriv]
    rcases x with a | _ | _
    · have hpos : 0 < (Strand.old i a).direction * (a.direction / 2) := by
        rw [(Strand.old_spec k i a).2.2]
        rcases a.direction_eq with h | h <;> norm_num [h]
      have hru : shellRadius a.direction u = 1 / 2 ∨ shellRadius a.direction u = 1 := by
        rcases hu with rfl | rfl <;> rcases a.direction_eq with h | h <;>
          simp only [shellRadius, h] <;> first | (left; ring1) | (right; ring1)
      rcases hru with h | h
      · exact .inl ⟨Strand.old i a, (Strand.old_spec k i a).1.symm,
          Prod.ext h (Strand.old_spec k i a).2.1.symm, hpos⟩
      · exact .inr ⟨Strand.old i a, (Strand.old_spec k i a).1.symm,
          Prod.ext h (Strand.old_spec k i a).2.1.symm, hpos⟩
    · rcases hu with rfl | rfl
      · refine .inl ⟨Strand.newPos k i, rfl, Prod.ext (by simp [capCupCurve, cappedRadius])
          (pairArc_ends k i).1, ?_⟩
        simpa [(Strand.direction_new k i).1] using Real.pi_pos
      · refine .inl ⟨Strand.newNeg k i, rfl, Prod.ext (by simp [capCupCurve, cappedRadius])
          (pairArc_ends k i).2, ?_⟩
        simpa [(Strand.direction_new k i).2, neg_div] using Real.pi_pos
    · rcases hu with rfl | rfl
      · refine .inr ⟨Strand.newNeg k i, rfl, Prod.ext (by simp [capCupCurve, bornRadius])
          (by simpa [capCupCurve] using (pairArc_ends k i).2), ?_⟩
        simpa [(Strand.direction_new k i).2, neg_div] using Real.pi_pos
      · refine .inr ⟨Strand.newPos k i, rfl, Prod.ext (by simp [capCupCurve, bornRadius])
          (by simpa [capCupCurve] using (pairArc_ends k i).1), ?_⟩
        simpa [(Strand.direction_new k i).1] using Real.pi_pos
  · rcases Strand.old_or_new k i a with ⟨b, rfl⟩ | rfl | rfl
    · obtain ⟨u, -, hu, -, h, -⟩ := hrow b
      exact ⟨.inl b, u, hu, (Strand.old_spec k i b).1.symm,
        Prod.ext h (Strand.old_spec k i b).2.1.symm⟩
    · exact ⟨.inr false, 0, .inl rfl, rfl, Prod.ext (by simp [capCupCurve, cappedRadius])
        (pairArc_ends k i).1⟩
    · exact ⟨.inr false, 1, .inr rfl, rfl, Prod.ext (by simp [capCupCurve, cappedRadius])
        (pairArc_ends k i).2⟩
  · rcases Strand.old_or_new k i a with ⟨b, rfl⟩ | rfl | rfl
    · obtain ⟨-, u, -, hu, -, h⟩ := hrow b
      exact ⟨.inl b, u, hu, (Strand.old_spec k i b).1.symm,
        Prod.ext h (Strand.old_spec k i b).2.1.symm⟩
    · exact ⟨.inr true, 1, .inr rfl, rfl, Prod.ext (by simp [capCupCurve, bornRadius])
        (by simpa [capCupCurve] using (pairArc_ends k i).1)⟩
    · exact ⟨.inr true, 0, .inl rfl, rfl, Prod.ext (by simp [capCupCurve, bornRadius])
        (by simpa [capCupCurve] using (pairArc_ends k i).2)⟩

/-- The points of the curves of a cobordism: the old strands and the two annuli. -/
theorem carrier_capCup (T : Knot.Tube L) (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) :
    carrier T (ofCurves (capCupComp k i) (capCupCurve k i)) =
      strandCylinders T (fun (a : Strand k) _ => a.point) ∪
        (pairAnnulus T k i cappedRadius ∪ pairAnnulus T k i bornRadius) := by
  rw [← tubeSheets_capCup]
  ext x
  constructor
  · rintro ⟨_, _, _, ⟨a, u, hu, c, -, e⟩, t, rfl⟩
    cases e
    exact ⟨a, t, u, hu, rfl⟩
  · rintro ⟨a, t, u, hu, rfl⟩
    exact ⟨_, _, _, ⟨a, u, hu, 1, one_pos, rfl⟩, t, rfl⟩

/-- The framing of the curves of a cobordism. -/
theorem normal_capCup (T : Knot.Tube L) (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) :
    normal T (ofCurves (capCupComp k i) (capCupCurve k i)) =
      strandCylinderField T (fun (a : Strand k) _ => a.point) ∪
        (pairAnnulusField T k i cappedRadius ∪ pairAnnulusField T k i bornRadius) := by
  ext x
  constructor
  · rintro ⟨_, _, _, ⟨a | _ | _, u, hu, c, -, e⟩, t, rfl⟩ <;> cases e
    · exact .inl ⟨a, t, _, capCupCurve_mem_Icc k i (.inl a) hu, shellVector_normal _ _ _ _⟩
    · exact .inr (.inl ⟨t, u, hu, shellVector_normal _ _ _ _⟩)
    · exact .inr (.inr ⟨t, 1 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩,
        shellVector_normal _ _ _ _⟩)
  · rintro (⟨a, t, ρ, hρ, rfl⟩ | ⟨t, s, hs, rfl⟩ | ⟨t, s, hs, rfl⟩)
    · obtain ⟨u, hu, h⟩ := exists_shellRadius_eq a hρ
      exact ⟨_, _, _, ⟨.inl a, u, hu, 1, one_pos, rfl⟩, t, by
        rw [← h]; exact (shellVector_normal _ _ _ _).symm⟩
    · exact ⟨_, _, _, ⟨.inr false, s, hs, 1, one_pos, rfl⟩, t, (shellVector_normal _ _ _ _).symm⟩
    · refine ⟨_, _, _, ⟨.inr true, 1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, 1, one_pos,
        rfl⟩, t, ?_⟩
      simp only [capCupCurve, sub_sub_cancel]
      exact (shellVector_normal _ _ _ _).symm

/-- **The cobordism `⌣ ∘ ⌢` exists** in every cable with a further pair of parallels. -/
theorem exists_capCupDiagram (T : Knot.Tube L) (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) :
    ∃ E : Diagram (fun _ : Unit => cable T (addPair k i)) (cable T (addPair k i)),
      IsCapCup T i E := by
  obtain ⟨E, hb, hE⟩ := (isProfile_capCup k i).exists_diagram T (by norm_num)
  exact ⟨E, fun p _ => hb p, hE.carrier_eq.trans (carrier_capCup T k i),
    hE.normal_eq.trans (normal_capCup T k i)⟩

end StatementNotions

end
