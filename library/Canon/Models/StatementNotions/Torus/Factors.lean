/-
The cobordism `⌣ ∘ ⌢` as a composite of the born pair and the capped pair.
-/
import Canon.Models.StatementNotions.CapCup
import Canon.Models.StatementNotions.Shapes.Stack
import Canon.Models.StatementNotions.Torus.Family

/-!
# The two halves of `⌣ ∘ ⌢`

The cobordism `⌣ ∘ ⌢` of a cable is cut at a radius between its two annuli.  The inner part caps the
pair off, the outer part bears it anew.  Composed in the other order the two parts are the old
parallels and the torus over the loop of the pair.

## Main results

* `StatementNotions.exists_factors`: the two parts and both composites.
-/

open scoped Manifold ContDiff Topology DirectSum
open Lasagna Lasagna.Shape Metric Set Function Filter

noncomputable section

namespace StatementNotions

universe v w

variable {m : ℕ} {k k₁ k₂ : (Fin m → ℕ) × (Fin m → ℕ)} {i : Fin m}

/-- **Parallels and one arc make a profile.**  The parallels stand still, the arc ends on the other
parallels of the inner and the outer cable. -/
theorem isProfile_arc {r : ℝ} (hr : r < 1) (e₁ : Strand k → Strand k₁)
    (he₁ : ∀ a, (e₁ a).1 = a.1 ∧ (e₁ a).point = a.point ∧ (e₁ a).direction = a.direction)
    (e₂ : Strand k → Strand k₂)
    (he₂ : ∀ a, (e₂ a).1 = a.1 ∧ (e₂ a).point = a.point ∧ (e₂ a).direction = a.direction)
    {M : ℝ → ℝ × ℂ} (hM : ContDiff ℝ ∞ M) (hrad : ∀ u ∈ Icc (0 : ℝ) 1, (M u).1 ∈ Icc r 1)
    (hrad' : ∀ u ∈ Ioo (0 : ℝ) 1, (M u).1 ∈ Ioo r 1)
    (hre : ∀ u ∈ Icc (0 : ℝ) 1, (deriv M u).1 = 0 → (deriv M u).2.re ≠ 0)
    (hinj : InjOn M (Icc 0 1))
    (hoff : ∀ a : Strand k, a.1 = i → ∀ u ∈ Icc (0 : ℝ) 1, (M u).2 ≠ a.point)
    (hend : ∀ u : ℝ, u = 0 ∨ u = 1 →
      (∃ a : Strand k₁, i = a.1 ∧ M u = (r, a.point) ∧ 0 < a.direction * (deriv M u).1) ∨
      ∃ a : Strand k₂, i = a.1 ∧ M u = (1, a.point) ∧ 0 < a.direction * (deriv M u).1)
    (hs₁ : ∀ a : Strand k₁, (∃ b, e₁ b = a) ∨
      ∃ u : ℝ, (u = 0 ∨ u = 1) ∧ i = a.1 ∧ M u = (r, a.point))
    (hs₂ : ∀ a : Strand k₂, (∃ b, e₂ b = a) ∨
      ∃ u : ℝ, (u = 0 ∨ u = 1) ∧ i = a.1 ∧ M u = (1, a.point)) :
    IsProfile r k₁ k₂ (layerComp fun _ : Unit => i)
      (layerCurves r k (constPath k) (fun _ => M) (fun _ => 0) fun _ => 1) := by
  have hr' : 0 < 1 - r := by linarith
  have hM1 : ∀ u, layerCurves r k (constPath k) (fun _ : Unit => M) (fun _ => 0) (fun _ => 1)
      (.inr ()) u = M u := fun u => by simp [layerCurves]
  have hM2 : layerCurves r k (constPath k) (fun _ : Unit => M) (fun _ => 0) (fun _ => 1)
      (.inr ()) = M := funext hM1
  have hda : ∀ (a : Strand k) u, deriv (layerCurves r k (constPath k) (fun _ : Unit => M)
      (fun _ => 0) (fun _ => 1) (.inl a)) u = (a.direction * (1 - r)) • ((1 : ℝ), (0 : ℂ)) := by
    intro a u
    refine (deriv_layerCurves (fun _ => differentiable_const _)
      (fun _ => hM.differentiable (by simp)) _ u).trans ?_
    simp
  have hsr : ∀ (a : Strand k), ∀ u ∈ Icc (0 : ℝ) 1, strandRadius r a u ∈ Icc r 1 := by
    intro a u hu
    rcases a.direction_eq with h | h <;> simp only [strandRadius, h] <;>
      constructor <;> nlinarith [hu.1, hu.2]
  have hrow : ∀ a : Strand k, ∃ u₀ u₁ : ℝ, (u₀ = 0 ∨ u₀ = 1) ∧ (u₁ = 0 ∨ u₁ = 1) ∧
      strandRadius r a u₀ = r ∧ strandRadius r a u₁ = 1 := fun a => by
    rcases a.direction_eq with h | h
    · exact ⟨0, 1, .inl rfl, .inr rfl, by simp only [strandRadius, h]; ring,
        by simp only [strandRadius, h]; ring⟩
    · exact ⟨1, 0, .inr rfl, .inl rfl, by simp only [strandRadius, h]; ring,
        by simp only [strandRadius, h]; ring⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun a => ?_, fun a => ?_⟩
  · rintro (a | _)
    · have h : ContDiff ℝ ∞ (strandRadius r a) :=
        contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))
      exact h.prodMk contDiff_const
    · rw [hM2]
      exact hM
  · rintro (a | _) u hu
    · exact hsr a u hu
    · rw [hM1]
      exact hrad u hu
  · rintro (a | _) u hu
    · show strandRadius r a u ∈ Ioo r 1
      rcases a.direction_eq with h | h <;> simp only [strandRadius, h] <;>
        constructor <;> nlinarith [hu.1, hu.2]
    · rw [hM1]
      exact hrad' u hu
  · rintro (a | _) u hu h
    · rw [hda] at h
      simp [a.direction_ne_zero, hr'.ne'] at h
    · rw [hM2] at h ⊢
      exact hre u hu h
  · rintro (a | _) (b | _) u hu v hv hc h
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      obtain rfl := Strand.point_injective hc h2
      refine ⟨rfl, ?_⟩
      simp only [layerCurves, strandRadius, add_right_inj, mul_eq_mul_left_iff, sub_left_inj] at h1
      exact h1.resolve_right (mul_ne_zero a.direction_ne_zero hr'.ne')
    · rw [hM1] at h
      exact absurd (congrArg Prod.snd h).symm (hoff a hc v hv)
    · rw [hM1] at h
      exact absurd (congrArg Prod.snd h) (hoff b hc.symm u hu)
    · rw [hM1, hM1] at h
      exact ⟨rfl, hinj hu hv h⟩
  · rintro (a | _) u hu
    · rw [hda]
      have hpos : 0 < a.direction * (a.direction * (1 - r)) := by
        rcases a.direction_eq with h | h <;> simp [h, hr']
      have hru : strandRadius r a u = r ∨ strandRadius r a u = 1 := by
        rcases hu with rfl | rfl <;> rcases a.direction_eq with h | h <;>
          simp only [strandRadius, h] <;> first | (left; ring1) | (right; ring1)
      rcases hru with h | h
      · exact .inl ⟨e₁ a, (he₁ a).1.symm, Prod.ext h (he₁ a).2.1.symm, by
          rw [(he₁ a).2.2]; simpa using hpos⟩
      · exact .inr ⟨e₂ a, (he₂ a).1.symm, Prod.ext h (he₂ a).2.1.symm, by
          rw [(he₂ a).2.2]; simpa using hpos⟩
    · rw [hM2]
      exact hend u hu
  · rcases hs₁ a with ⟨b, rfl⟩ | ⟨u, hu, hj, he⟩
    · obtain ⟨u, -, hu, -, h, -⟩ := hrow b
      exact ⟨.inl b, u, hu, (he₁ b).1.symm, Prod.ext h (he₁ b).2.1.symm⟩
    · exact ⟨.inr (), u, hu, hj, by rw [hM1, he]⟩
  · rcases hs₂ a with ⟨b, rfl⟩ | ⟨u, hu, hj, he⟩
    · obtain ⟨-, u, -, hu, -, h⟩ := hrow b
      exact ⟨.inl b, u, hu, (he₂ b).1.symm, Prod.ext h (he₂ b).2.1.symm⟩
    · exact ⟨.inr (), u, hu, hj, by rw [hM1, he]⟩

/-- A curve run at another speed sweeps the same arc. -/
theorem arc_reparam {M M' : ℝ → ℝ × ℂ} (hM : Differentiable ℝ M) (hM' : Differentiable ℝ M')
    {a b α β : ℝ} (hab : a < b) (hα : 0 < α) (h : ∀ u ∈ Icc a b, M u = M' (α * u + β)) :
    arc i M (Icc a b) = arc i M' ((fun u => α * u + β) '' Icc a b) := by
  have hd : ∀ u ∈ Icc a b, deriv M u = α • deriv M' (α * u + β) := fun u hu => by
    have h1 : HasDerivAt (fun u : ℝ => α * u + β) α u := by
      simpa using ((hasDerivAt_id u).const_mul α).add_const β
    exact (uniqueDiffOn_Icc hab u hu).eq_deriv _ (hM u).hasDerivAt.hasDerivWithinAt
      (((hM' _).hasDerivAt.scomp u h1).hasDerivWithinAt.congr h (h u hu))
  ext q
  constructor
  · rintro ⟨u, hu, c, hc, rfl⟩
    exact ⟨_, mem_image_of_mem _ hu, c * α, mul_pos hc hα, by rw [h u hu, hd u hu, smul_smul]⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, c, hc, rfl⟩
    refine ⟨u, hu, c / α, div_pos hc hα, ?_⟩
    rw [h u hu, hd u hu, smul_smul, div_mul_cancel₀ c hα.ne']

variable (k i)

/-- The arc of the inner part, from one new parallel to the other. -/
def cappedCurve (u : ℝ) : ℝ × ℂ := (16 / 11 * cappedRadius u, pairArc k i u)

/-- The arc of the outer part, run backwards. -/
def bornBack (u : ℝ) : ℝ × ℂ := (bornRadius (1 - u), pairArc k i (1 - u))

theorem differentiable_curves :
    Differentiable ℝ (cappedCurve k i) ∧ Differentiable ℝ (bornBack k i) := by
  constructor
  · have h := (contDiff_capCupCurve k i (.inr false)).differentiable (by simp)
    exact (h.fst.const_mul _).prodMk h.snd
  · exact (contDiff_capCupCurve k i (.inr true)).differentiable (by simp)

/-- **The loop of the pair** consists of the two arcs. -/
theorem arc_pairLoop :
    arc i (pairLoop k i 0) univ = arc i (cappedCurve k i) (Icc 0 1) ∪
      arc i (fun u => (8 / 11 * (bornBack k i u).1, (bornBack k i u).2)) (Icc 0 1) := by
  have hL := isLoopFamily_pairLoop k i
  have hd : Differentiable ℝ (pairLoop k i 0) :=
    (hL.isLoop 0 (by simp)).contDiff.differentiable (by simp)
  have hb : Differentiable ℝ fun u => (8 / 11 * (bornBack k i u).1, (bornBack k i u).2) :=
    ((differentiable_curves k i).2.fst.const_mul _).prodMk (differentiable_curves k i).2.snd
  have h1 : arc i (pairLoop k i 0) univ =
      arc i (pairLoop k i 0) (Icc 0 (1 / 2) ∪ Icc (1 / 2) 1) := by
    rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
    refine subset_antisymm ?_ fun q ⟨u, _, h⟩ => ⟨u, mem_univ u, h⟩
    rintro _ ⟨u, -, c, hc, rfl⟩
    have hp : Periodic (pairLoop k i 0) (⌊u⌋ : ℝ) := by simpa using (hL.periodic 0).int_mul ⌊u⌋
    have e : (fun v => pairLoop k i 0 (v + ⌊u⌋)) = pairLoop k i 0 := funext hp
    have hu : deriv (pairLoop k i 0) (Int.fract u) = deriv (pairLoop k i 0) u := by
      conv_lhs => rw [← e, deriv_comp_add_const, Int.fract_add_floor]
    refine ⟨Int.fract u, ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩, c, hc, ?_⟩
    rw [hu, ← hp (Int.fract u), Int.fract_add_floor]
  have hI : ∀ a b : ℝ,
      (fun u => 2 * u + b) '' Icc a (a + 1 / 2) = Icc (2 * a + b) (2 * a + b + 1) := by
    intro a b
    rw [image_affine_Icc' two_pos]
    ring_nf
  have e1 : ∀ u ∈ Icc (0 : ℝ) (1 / 2), pairLoop k i 0 u = cappedCurve k i (2 * u + 0) := by
    intro u hu
    have hc : Real.arccos (Real.cos (2 * Real.pi * u)) = 2 * Real.pi * u :=
      Real.arccos_cos (by have := hu.1; positivity) (by nlinarith [hu.2, Real.pi_pos])
    refine Prod.ext ?_ ?_
    · simp only [pairLoop, cappedCurve, cappedRadius]
      ring_nf
    · simp only [pairLoop, cappedCurve, pairArc, pairTime, hc]
      rw [sub_zero, one_smul, zero_smul, add_zero]
      congr 2
      field_simp
      ring
  have e2 : ∀ u ∈ Icc (1 / 2 : ℝ) 1, pairLoop k i 0 u =
      (8 / 11 * (bornBack k i (2 * u + -1)).1, (bornBack k i (2 * u + -1)).2) := by
    intro u hu
    have hc : Real.arccos (Real.cos (2 * Real.pi * u)) = 2 * Real.pi - 2 * Real.pi * u := by
      rw [← Real.cos_two_pi_sub]
      exact Real.arccos_cos (by nlinarith [hu.2, Real.pi_pos]) (by nlinarith [hu.1, Real.pi_pos])
    refine Prod.ext ?_ ?_
    · have hs : Real.sin (Real.pi * (1 - (2 * u + -1))) = -Real.sin (2 * Real.pi * u) := by
        rw [← Real.sin_two_pi_sub]
        ring_nf
      simp only [pairLoop, bornBack, bornRadius, hs]
      ring
    · simp only [pairLoop, bornBack, pairArc, pairTime, hc]
      rw [sub_zero, one_smul, zero_smul, add_zero]
      congr 2
      field_simp
      ring
  rw [h1, arc_union, arc_reparam hd (differentiable_curves k i).1 (by norm_num) two_pos e1,
    arc_reparam hd hb (by norm_num) two_pos e2]
  have h0 := hI 0 0
  have h2 := hI (1 / 2) (-1)
  norm_num at h0 h2
  norm_num [h0, h2]

variable {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (T : Knot.Tube L)

/-- The inner part of the cobordism caps the pair off. -/
theorem exists_cappedDiagram :
    ∃ C : Diagram (fun _ : Unit => cable T (addPair k i)) (cable T k),
      (∀ x, (C.ball ()).toFun x = (8 / 11 : ℝ) • x) ∧
      C.surface.HasShape T
        (strands k (constPath k) (Icc (8 / 11) 1) ∪ arc i (cappedCurve k i) (Icc 0 1)) := by
  have hcd := (contDiff_capCupCurve k i (.inr false))
  have hM : ContDiff ℝ ∞ (cappedCurve k i) := (contDiff_const.mul hcd.fst).prodMk hcd.snd
  have hd : ∀ u, deriv (cappedCurve k i) u =
      (16 / 11 * (Real.pi * Real.cos (Real.pi * u) / 8), deriv (pairArc k i) u) := fun u =>
    (((hasDerivAt_radius u).1.const_mul (16 / 11)).prodMk
      ((contDiff_pairArc k i).differentiable (by simp) u).hasDerivAt).deriv
  have hpos : (cappedCurve k i 0 = (8 / 11, (Strand.newPos k i).point)) ∧
      0 < (Strand.newPos k i).direction * (deriv (cappedCurve k i) 0).1 :=
    ⟨Prod.ext (by norm_num [cappedCurve, cappedRadius]) (pairArc_ends k i).1, by
      rw [hd, (Strand.direction_new k i).1]
      have := Real.pi_pos
      simp only [mul_zero, Real.cos_zero]
      positivity⟩
  have hneg : (cappedCurve k i 1 = (8 / 11, (Strand.newNeg k i).point)) ∧
      0 < (Strand.newNeg k i).direction * (deriv (cappedCurve k i) 1).1 :=
    ⟨Prod.ext (by norm_num [cappedCurve, cappedRadius]) (pairArc_ends k i).2, by
      rw [hd, (Strand.direction_new k i).2]
      have := Real.pi_pos
      simp only [mul_one, Real.cos_pi]
      linarith⟩
  have h := isProfile_arc (i := i) (r := 8 / 11) (by norm_num) (Strand.old i) (Strand.old_spec k i)
    id (fun a => ⟨rfl, rfl, rfl⟩) hM
    (fun u hu => by
      have := (radius_bounds hu).1
      constructor <;> simp only [cappedCurve] <;> linarith [this.1, this.2])
    (fun u hu => by
      have h1 := (radius_bounds (Ioo_subset_Icc_self hu)).1.2
      have h2 := (radius_bounds_of_mem_Ioo hu).1
      constructor <;> simp only [cappedCurve] <;> linarith)
    (fun u hu h0 => by
      have h1 := (isProfile_capCup k i).re_ne_zero (.inr false) u hu
      rw [(hasDerivAt_capCupCurve k i (.inr false) u).deriv] at h1
      rw [hd] at h0 ⊢
      exact h1 (by linarith))
    (fun u hu v hv e => by
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      exact (capCupCurve_injective k i (x := .inr false) (y := .inr false) hu hv rfl
        (Prod.ext (mul_left_cancel₀ (by norm_num) e1) e2)).2)
    (fun a ha u _ e => BornSphere.bornArc_ne_point k i (smoothTransition_mem_Icc u) ha e)
    (by
      rintro u (rfl | rfl)
      · exact .inl ⟨_, rfl, hpos⟩
      · exact .inl ⟨_, rfl, hneg⟩)
    (fun a => by
      rcases Strand.old_or_new k i a with h | rfl | rfl
      exacts [.inl h, .inr ⟨0, .inl rfl, rfl, hpos.1⟩, .inr ⟨1, .inr rfl, rfl, hneg.1⟩])
    fun a => .inl ⟨a, rfl⟩
  obtain ⟨C, hb, hC⟩ := h.exists_diagram T (by norm_num)
  rw [ofCurves_layers (w := constPath k) (by norm_num) (fun _ => one_pos)
    (fun _ => differentiable_const _) fun _ => hM.differentiable (by simp), iUnion_const] at hC
  exact ⟨C, hb, hC⟩

/-- The outer part of the cobordism bears the pair. -/
theorem exists_bornDiagram :
    ∃ B : Diagram (fun _ : Unit => cable T k) (cable T (addPair k i)),
      (∀ x, (B.ball ()).toFun x = (11 / 16 : ℝ) • x) ∧
      B.surface.HasShape T
        (strands k (constPath k) (Icc (11 / 16) 1) ∪ arc i (bornBack k i) (Icc 0 1)) := by
  have hM : ContDiff ℝ ∞ (bornBack k i) := contDiff_capCupCurve k i (.inr true)
  have hflip : ∀ u ∈ Icc (0 : ℝ) 1, 1 - u ∈ Icc (0 : ℝ) 1 := fun u hu =>
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hP := isProfile_capCup k i
  have hpos : (bornBack k i 1 = (1, (Strand.newPos k i).point)) ∧
      0 < (Strand.newPos k i).direction * (deriv (bornBack k i) 1).1 :=
    ⟨Prod.ext (by norm_num [bornBack, bornRadius])
      (by simpa [bornBack] using (pairArc_ends k i).1), by
      rw [show bornBack k i = capCupCurve k i (.inr true) from rfl,
        (hasDerivAt_capCupCurve k i (.inr true) 1).deriv, (Strand.direction_new k i).1]
      have := Real.pi_pos
      simp only [sub_self, mul_zero, Real.cos_zero]
      positivity⟩
  have hneg : (bornBack k i 0 = (1, (Strand.newNeg k i).point)) ∧
      0 < (Strand.newNeg k i).direction * (deriv (bornBack k i) 0).1 :=
    ⟨Prod.ext (by norm_num [bornBack, bornRadius])
      (by simpa [bornBack] using (pairArc_ends k i).2), by
      rw [show bornBack k i = capCupCurve k i (.inr true) from rfl,
        (hasDerivAt_capCupCurve k i (.inr true) 0).deriv, (Strand.direction_new k i).2]
      have := Real.pi_pos
      simp only [sub_zero, mul_one, Real.cos_pi]
      linarith⟩
  have h := isProfile_arc (i := i) (r := 11 / 16) (by norm_num) id (fun a => ⟨rfl, rfl, rfl⟩)
    (Strand.old i) (Strand.old_spec k i) hM
    (fun u hu => by
      have := (radius_bounds (hflip u hu)).2
      exact ⟨le_trans (by norm_num) this.1, this.2⟩)
    (fun u hu => by
      have h1 := (radius_bounds (hflip u (Ioo_subset_Icc_self hu))).2.1
      exact ⟨lt_of_lt_of_le (by norm_num) h1,
        (radius_bounds_of_mem_Ioo ⟨by linarith [hu.2], by linarith [hu.1]⟩).2⟩)
    (fun u hu => hP.re_ne_zero (.inr true) u hu)
    (fun u hu v hv e => (capCupCurve_injective k i (x := .inr true) (y := .inr true) hu hv rfl e).2)
    (fun a ha u _ e => BornSphere.bornArc_ne_point k i (smoothTransition_mem_Icc (1 - u)) ha e)
    (by
      rintro u (rfl | rfl)
      · exact .inr ⟨_, rfl, hneg⟩
      · exact .inr ⟨_, rfl, hpos⟩)
    (fun a => .inl ⟨a, rfl⟩)
    fun a => by
      rcases Strand.old_or_new k i a with h | rfl | rfl
      exacts [.inl h, .inr ⟨1, .inr rfl, rfl, hpos.1⟩, .inr ⟨0, .inl rfl, rfl, hneg.1⟩]
  obtain ⟨B, hb, hB⟩ := h.exists_diagram T (by norm_num)
  rw [ofCurves_layers (w := constPath k) (by norm_num) (fun _ => one_pos)
    (fun _ => differentiable_const _) fun _ => hM.differentiable (by simp), iUnion_const] at hB
  exact ⟨B, hb, hB⟩

/-- The curves of the cobordism are the parallels and the two arcs. -/
theorem ofCurves_capCup : ofCurves (capCupComp k i) (capCupCurve k i) =
    strands k (constPath k) (Icc (1 / 2) 1) ∪
      (arc i (capCupCurve k i (.inr false)) (Icc 0 1) ∪ arc i (bornBack k i) (Icc 0 1)) := by
  have e : capCupCurve k i = layerCurves (1 / 2) k (constPath k)
      (fun b : Bool => capCupCurve k i (.inr b)) (fun _ => 0) fun _ => 1 := by
    funext x u
    rcases x with a | b
    · refine Prod.ext ?_ rfl
      simp only [capCupCurve, layerCurves, shellRadius, strandRadius]
      ring
    · simp [layerCurves]
  have h := ofCurves_layers (r := 1 / 2) (k := k) (w := constPath k) (comp := fun _ : Bool => i)
    (M := fun b => capCupCurve k i (.inr b)) (by norm_num) (lo := fun _ => 0) (hi := fun _ => 1)
    (fun _ => one_pos) (fun _ => differentiable_const _)
    fun b => (contDiff_capCupCurve k i (.inr b)).differentiable (by simp)
  rw [← e] at h
  exact h.trans (congrArg (strands k (constPath k) (Icc (1 / 2) 1) ∪ ·)
    (iSup_bool_eq.trans (union_comm _ _)))

variable {R : Type w} [CommRing R] {N : ℕ}

/-- **The two halves of `⌣ ∘ ⌢`.**  The cobordism acts by the composite `b ∘ c` of two maps, and the
composite `c ∘ b` is the map of the old parallels with the torus over the loop of the pair. -/
theorem exists_factors (A : Theory.{v} R N) :
    ∃ (b : (⨁ d, A.space (cable T k) d) →ₗ[R] ⨁ d, A.space (cable T (addPair k i)) d)
      (c : (⨁ d, A.space (cable T (addPair k i)) d) →ₗ[R] ⨁ d, A.space (cable T k) d),
      (∃ E, IsCapCup T i E ∧ A.totalMap E = b ∘ₗ c) ∧
      ∀ D : Diagram (fun _ : Unit => cable T k) (cable T k),
        (∀ x, (D.ball ()).toFun x = (1 / 2 : ℝ) • x) →
        D.surface.HasShape T
          (strands k (constPath k) (Icc (1 / 2) 1) ∪ arc i (pairLoop k i 0) univ) →
        A.totalMap D = c ∘ₗ b := by
  obtain ⟨C, hCb, hC⟩ := exists_cappedDiagram k i T
  obtain ⟨B, hBb, hB⟩ := exists_bornDiagram k i T
  obtain ⟨E, hEb, hE⟩ := (isProfile_capCup k i).exists_diagram T (by norm_num)
  have hd := differentiable_curves k i
  refine ⟨A.totalMap B, A.totalMap C, ⟨E, ⟨fun p _ => hEb p,
    hE.carrier_eq.trans (carrier_capCup T k i), hE.normal_eq.trans (normal_capCup T k i)⟩, ?_⟩,
    fun D hDb hD => ?_⟩
  · refine A.totalMap_comp C B E hCb hBb (fun x => by rw [hEb]; norm_num) hC hB hE ?_
    rw [ofCurves_capCup, scale_union, scale_strands_const k (by norm_num), scale_arc _ _ _ _ hd.1]
    have e : (fun u => (11 / 16 * (cappedCurve k i u).1, (cappedCurve k i u).2)) =
        capCupCurve k i (.inr false) := funext fun u => Prod.ext (by
      simp only [cappedCurve, capCupCurve]; ring) rfl
    rw [e, ← strands_Icc_union k (w := constPath k) (show (1 / 2 : ℝ) ≤ 11 / 16 by norm_num)
      (show (11 / 16 : ℝ) ≤ 1 by norm_num)]
    norm_num
    ext q
    simp only [mem_union]
    tauto
  · refine A.totalMap_comp B C D hBb hCb (fun x => by rw [hDb]; norm_num) hB hC hD ?_
    rw [arc_pairLoop, scale_union, scale_strands_const k (by norm_num), scale_arc _ _ _ _ hd.2,
      ← strands_Icc_union k (w := constPath k) (show (1 / 2 : ℝ) ≤ 8 / 11 by norm_num)
      (show (8 / 11 : ℝ) ≤ 1 by norm_num)]
    norm_num
    ext q
    simp only [mem_union]
    tauto

end StatementNotions

end
