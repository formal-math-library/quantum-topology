/-
Flat discs across a ribbon: small circles along a family of frames, and the connectedness of the
positive frames.
-/
import Canon.RibbonGraph.Diagram
import Canon.Lemmas.RibbonGraph.Det3
import Canon.Lemmas.Tangle.Unfolding
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Frames across a ribbon

A frame across the ribbon `ρ` of a ribbon diagram is a parameter `s` in `(0, 1)` and two vectors
`u`, `v` of space which form, with the velocity of the ribbon at `s` in its direction, a
right-handed basis.

* `RibbonGraphB.det3_combinations`: the determinant of combinations of the vectors of a frame.
* `RibbonGraphB.Diagram.eventually_circle_notMem`: along a continuous family of frames, all
  circles of small radius in the planes of the frames miss the diagram and lie in any given open
  set containing the diagram inside the open cube.
* `RibbonGraphB.Diagram.frames_rel`: a transitive relation between frames which holds between the
  two ends of every continuous family of frames holds between any two frames: the frames across
  a ribbon are connected by continuous families.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-- The determinant of three continuous functions is continuous. -/
theorem continuous_det3 {X : Type*} [TopologicalSpace X] {a b c : X → ℝ × ℝ × ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous fun x => det3 (a x) (b x) (c x) := by
  unfold det3
  fun_prop

/-- The determinant of two vectors, the first of which is a combination of the frame `a`, `b`
and the vector `c`, and the second another one. -/
theorem det3_combinations (a b c : ℝ × ℝ × ℝ) (α β l γ δ m : ℝ) :
    det3 (α • a + β • b + l • c) (γ • a + δ • b + m • c) c = (α * δ - β * γ) * det3 a b c := by
  simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- Cramer's rule in space: the coordinates of a vector in a basis. -/
theorem exists_combination_of_det3_ne_zero {a b c : ℝ × ℝ × ℝ} (h : det3 a b c ≠ 0)
    (q : ℝ × ℝ × ℝ) : ∃ x y z : ℝ, q = x • a + y • b + z • c := by
  refine ⟨det3 q b c / det3 a b c, det3 a q c / det3 a b c, det3 a b q / det3 a b c, ?_⟩
  rw [← smul_right_injective _ h |>.eq_iff, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
    mul_div_cancel₀ _ h, mul_div_cancel₀ _ h, mul_div_cancel₀ _ h]
  ext <;> simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] <;> ring

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} (D : Diagram A B) (ρ : Fin D.graph.ribbons)

/-- A point of a ribbon at a parameter other than its two ends lies in the open cube. -/
theorem strand_mem_openCube_of_mem_Ioo {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    D.strand ρ s ∈ openCube :=
  D.strand_mem_openCube ρ s ⟨hs.1.le, hs.2.le⟩ fun e _ he => by
    cases e <;> simp [level] at he <;> linarith [hs.1, hs.2]

/-- **Small circles along a family of frames.**  Let `S τ`, `U τ`, `V τ` be a continuous family
of frames across the ribbon `ρ` and `O` an open set which contains the part of the diagram in the
open cube.  For all small radii `t > 0` the circles with radii `t U τ`, `t V τ` around the points
`S τ` of the ribbon lie in `O` and miss the diagram, for all `τ` at once. -/
theorem eventually_circle_notMem {O : Set (ℝ × ℝ × ℝ)} (hO : IsOpen O)
    (hsub : D.support ∩ openCube ⊆ O) {S : unitInterval → ℝ} {U V : unitInterval → ℝ × ℝ × ℝ}
    (hS : Continuous S) (hU : Continuous U) (hV : Continuous V) (hSI : ∀ τ, S τ ∈ Ioo (0 : ℝ) 1)
    (hdet : ∀ τ, det3 (U τ) (V τ) (deriv (D.strand ρ) (S τ)) ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ (τ : unitInterval) (x y : ℝ), x ^ 2 + y ^ 2 = 1 →
      D.strand ρ (S τ) + (t * x) • U τ + (t * y) • V τ ∈ O ∧
        D.strand ρ (S τ) + (t * x) • U τ + (t * y) • V τ ∉ D.support := by
  classical
  have hγ : ContDiff ℝ ∞ (D.strand ρ) := D.strand_contDiff ρ
  have hγc : Continuous (D.strand ρ) := hγ.continuous
  -- the parameters of the circle form a compact set
  have hK : IsCompact ((univ : Set unitInterval) ×ˢ {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 = 1}) := by
    refine isCompact_univ.prod ?_
    refine ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
      (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).of_isClosed_subset
      (isClosed_eq (by fun_prop) continuous_const) fun q hq => ?_
    simp only [mem_ofPred_eq] at hq
    exact ⟨⟨by nlinarith [sq_nonneg q.2], by nlinarith [sq_nonneg q.2]⟩,
      ⟨by nlinarith [sq_nonneg q.1], by nlinarith [sq_nonneg q.1]⟩⟩
  let P : unitInterval × (ℝ × ℝ) → ℝ → Prop := fun z t => 0 < t →
    D.strand ρ (S z.1) + (t * z.2.1) • U z.1 + (t * z.2.2) • V z.1 ∈ O ∧
      (z.2.1 ^ 2 + z.2.2 ^ 2 = 1 →
        D.strand ρ (S z.1) + (t * z.2.1) • U z.1 + (t * z.2.2) • V z.1 ∉ D.support)
  suffices h : ∀ z ∈ (univ : Set unitInterval) ×ˢ {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 = 1},
      ∀ᶠ w : (unitInterval × (ℝ × ℝ)) × ℝ in 𝓝 (z, 0), P w.1 w.2 by
    have h' : ∀ᶠ t in 𝓝 (0 : ℝ),
        ∀ z ∈ (univ : Set unitInterval) ×ˢ {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 = 1}, P z t :=
      hK.eventually_forall_of_forall_eventually (P := fun t z => P z t) fun z hz =>
        (continuous_swap.tendsto (((0 : ℝ), z))).eventually (h z hz)
    filter_upwards [nhdsWithin_le_nhds h', self_mem_nhdsWithin] with t ht htpos τ x y hxy
    obtain ⟨h1, h2⟩ := ht (τ, x, y) ⟨mem_univ _, hxy⟩ htpos
    exact ⟨h1, h2 hxy⟩
  rintro ⟨τ₀, x₀, y₀⟩ ⟨-, hq₀⟩
  -- the derivative of the height over the plane of the frame is not zero near the centre
  have hg : Continuous fun p : unitInterval × ℝ =>
      det3 (U p.1) (V p.1) (deriv (D.strand ρ) p.2) :=
    continuous_det3 (hU.comp continuous_fst) (hV.comp continuous_fst)
      ((hγ.continuous_deriv (by simp)).comp continuous_snd)
  obtain ⟨N₁, hN₁, N₂, hN₂, hN⟩ : ∃ N₁ ∈ 𝓝 τ₀, ∃ N₂ ∈ 𝓝 (S τ₀), ∀ τ ∈ N₁, ∀ s ∈ N₂,
      det3 (U τ) (V τ) (deriv (D.strand ρ) s) ≠ 0 := by
    have h := hg.continuousAt.eventually_ne (x := (τ₀, S τ₀)) (hdet τ₀)
    rw [Filter.Eventually, nhds_prod_eq, Filter.mem_prod_iff] at h
    obtain ⟨N₁, h1, N₂, h2, h3⟩ := h
    exact ⟨N₁, h1, N₂, h2, fun τ hτ s hs => h3 (mk_mem_prod hτ hs)⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hN₂
  set K : Set (ℝ × ℝ × ℝ) := D.strand ρ '' (Icc 0 1 \ Ioo (S τ₀ - δ) (S τ₀ + δ)) ∪
    ((⋃ r : {r : Fin D.graph.ribbons // r ≠ ρ}, D.strand r '' Icc 0 1) ∪
      ⋃ c, D.plaque c '' unitSquare) with hKdef
  have hKc : IsCompact K := by
    have h1 : IsCompact (D.strand ρ '' (Icc 0 1 \ Ioo (S τ₀ - δ) (S τ₀ + δ))) :=
      (isCompact_Icc.diff isOpen_Ioo).image hγc
    have h2 : IsCompact (⋃ r : {r : Fin D.graph.ribbons // r ≠ ρ}, D.strand r '' Icc 0 1) :=
      isCompact_iUnion fun r => isCompact_Icc.image (D.strand_contDiff r.1).continuous
    have h3 : IsCompact (⋃ c, D.plaque c '' unitSquare) :=
      isCompact_iUnion fun c =>
        (isCompact_Icc.prod isCompact_Icc).image (D.plaque_contDiff c).continuous
    exact h1.union (h2.union h3)
  have hs₀ : S τ₀ ∈ Icc (0 : ℝ) 1 := ⟨(hSI τ₀).1.le, (hSI τ₀).2.le⟩
  have hpK : D.strand ρ (S τ₀) ∉ K := by
    rintro (⟨s, ⟨hs, hsI⟩, hsp⟩ | h | h)
    · rcases (D.strand_injective ρ ρ s (S τ₀) hs hs₀ hsp).2 with h1 | h1
      · exact hsI (h1 ▸ ⟨by linarith, by linarith⟩)
      · have h2 : |s - S τ₀| < 1 :=
          abs_lt.2 ⟨by linarith [hs.1, (hSI τ₀).2], by linarith [hs.2, (hSI τ₀).1]⟩
        rw [h1.2] at h2
        exact lt_irrefl _ h2
    · obtain ⟨r, s, hs, hsp⟩ := mem_iUnion.1 h
      exact r.2 (D.strand_injective r ρ s (S τ₀) hs hs₀ hsp).1
    · obtain ⟨c, q, hq, hqp⟩ := mem_iUnion.1 h
      obtain ⟨e, top, -, he, -⟩ := D.strand_plaque ρ c (S τ₀) q hs₀ hq hqp.symm
      cases e <;> simp [level] at he <;> linarith [(hSI τ₀).1, (hSI τ₀).2]
  have hpt : Continuous fun w : (unitInterval × (ℝ × ℝ)) × ℝ =>
      D.strand ρ (S w.1.1) + (w.2 * w.1.2.1) • U w.1.1 + (w.2 * w.1.2.2) • V w.1.1 := by
    fun_prop
  have htend : Tendsto (fun w : (unitInterval × (ℝ × ℝ)) × ℝ =>
      D.strand ρ (S w.1.1) + (w.2 * w.1.2.1) • U w.1.1 + (w.2 * w.1.2.2) • V w.1.1)
      (𝓝 ((τ₀, x₀, y₀), 0)) (𝓝 (D.strand ρ (S τ₀))) := by
    simpa using hpt.tendsto ((τ₀, x₀, y₀), (0 : ℝ))
  have hfirst : Tendsto (fun w : (unitInterval × (ℝ × ℝ)) × ℝ => w.1.1)
      (𝓝 ((τ₀, x₀, y₀), 0)) (𝓝 τ₀) :=
    (continuous_fst.comp continuous_fst).tendsto _
  have hp : D.strand ρ (S τ₀) ∈ O :=
    hsub ⟨Or.inl (mem_iUnion.2 ⟨ρ, S τ₀, hs₀, rfl⟩),
      D.strand_mem_openCube_of_mem_Ioo ρ (hSI τ₀)⟩
  filter_upwards [htend.eventually (hO.mem_nhds hp),
    htend.eventually (hKc.isClosed.isOpen_compl.mem_nhds hpK), hfirst.eventually hN₁,
    hfirst.eventually (hS.continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (sub_lt_self _ hδ) (lt_add_of_pos_right _ hδ)))]
    with ⟨⟨τ, x, y⟩, t⟩ hwO hwK hτN hτI htpos
  refine ⟨hwO, fun hxy hmem => hwK ?_⟩
  rcases hmem with h | h
  · obtain ⟨r, s, hs, hrs⟩ := mem_iUnion.1 h
    by_cases hr : r = ρ
    · subst hr
      by_cases hsI : s ∈ Ioo (S τ₀ - δ) (S τ₀ + δ)
      · exfalso
        -- the height over the plane of the frame is injective near the centre
        have hτI' : S τ ∈ Ioo (S τ₀ - δ) (S τ₀ + δ) := hτI
        have hF : ∀ a, HasDerivAt (fun a => det3 (U τ) (V τ) (D.strand r a))
            (det3 (U τ) (V τ) (deriv (D.strand r) a)) a := by
          intro a
          have e : ∀ q, det3 (U τ) (V τ) q = TangleB.dotL (TangleB.cross (U τ) (V τ)) q := by
            intro q
            simp only [det3, TangleB.dotL_apply, TangleB.cross]
            ring
          simp only [e]
          exact (TangleB.dotL (TangleB.cross (U τ) (V τ))).hasFDerivAt.comp_hasDerivAt a
            (hγ.differentiable (by simp) a).hasDerivAt
        have hne : ∀ a ∈ Ioo (S τ₀ - δ) (S τ₀ + δ),
            det3 (U τ) (V τ) (deriv (D.strand r) a) ≠ 0 := fun a ha =>
          hN τ hτN a (hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]
                                exact ⟨by linarith [ha.1], by linarith [ha.2]⟩))
        have hval : det3 (U τ) (V τ) (D.strand r s) = det3 (U τ) (V τ) (D.strand r (S τ)) := by
          rw [hrs, det3_add_right, det3_add_right]
          have h1 := det3_combination (U τ) (V τ) (t * x) (t * y)
          rw [det3_add_right] at h1
          linarith
        have hss : s = S τ := by
          by_contra hne'
          rcases lt_or_gt_of_ne hne' with hlt | hlt
          · obtain ⟨a, ha, ha0⟩ := exists_hasDerivAt_eq_zero hlt
              (continuous_det3 continuous_const continuous_const hγc).continuousOn hval
              fun a _ => hF a
            exact hne a ⟨by linarith [ha.1, hsI.1], by linarith [ha.2, hτI'.2]⟩ ha0
          · obtain ⟨a, ha, ha0⟩ := exists_hasDerivAt_eq_zero hlt
              (continuous_det3 continuous_const continuous_const hγc).continuousOn hval.symm
              fun a _ => hF a
            exact hne a ⟨by linarith [ha.1, hτI'.1], by linarith [ha.2, hsI.2]⟩ ha0
        rw [hss] at hrs
        have hzero : (t * x) • U τ + (t * y) • V τ = 0 := by
          have := hrs.symm
          rwa [add_assoc, add_eq_left] at this
        have hd : det3 (U τ) (V τ) (deriv (D.strand r) (S τ)) ≠ 0 := hdet τ
        have h1 : det3 ((t * x) • U τ + (t * y) • V τ) (V τ) (deriv (D.strand r) (S τ)) =
            (t * x) * det3 (U τ) (V τ) (deriv (D.strand r) (S τ)) := by
          simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        have h2 : det3 (U τ) ((t * x) • U τ + (t * y) • V τ) (deriv (D.strand r) (S τ)) =
            (t * y) * det3 (U τ) (V τ) (deriv (D.strand r) (S τ)) := by
          simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        rw [hzero] at h1 h2
        simp only [det3, Prod.fst_zero, Prod.snd_zero, zero_mul, mul_zero, sub_zero,
          add_zero] at h1 h2
        have hx : x = 0 := by
          rcases mul_eq_zero.1 h1.symm with h | h
          · exact (mul_eq_zero.1 h).resolve_left htpos.ne'
          · exact absurd h hd
        have hy : y = 0 := by
          rcases mul_eq_zero.1 h2.symm with h | h
          · exact (mul_eq_zero.1 h).resolve_left htpos.ne'
          · exact absurd h hd
        rw [hx, hy] at hxy
        norm_num at hxy
      · exact Or.inl ⟨s, ⟨hs, hsI⟩, hrs⟩
    · exact Or.inr (Or.inl (mem_iUnion.2
        ⟨(⟨r, hr⟩ : {r : Fin D.graph.ribbons // r ≠ ρ}), s, hs, hrs⟩))
  · exact Or.inr (Or.inr h)

/-- **The frames across a ribbon are connected.**  A transitive relation between frames across
the ribbon `ρ` that holds between the two ends of every continuous family of frames holds
between any two frames.  The family moves the centre along the ribbon with the framing and its
cross product with the velocity as frame; at a fixed centre it removes the components along the
velocity, turns the first radius onto the first radius of that frame and then moves linearly. -/
theorem frames_rel {R : ℝ × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → Prop}
    (htrans : ∀ a b c : ℝ × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), b.1 ∈ Ioo (0 : ℝ) 1 →
      0 < det3 b.2.1 b.2.2 (outward (D.graph.dir ρ) • deriv (D.strand ρ) b.1) →
      R a b → R b c → R a c)
    (hpath : ∀ (S : unitInterval → ℝ) (U V : unitInterval → ℝ × ℝ × ℝ), Continuous S →
      Continuous U → Continuous V → (∀ τ, S τ ∈ Ioo (0 : ℝ) 1) →
      (∀ τ, 0 < det3 (U τ) (V τ) (outward (D.graph.dir ρ) • deriv (D.strand ρ) (S τ))) →
      R (S 0, U 0, V 0) (S 1, U 1, V 1))
    {s s' : ℝ} {u v u' v' : ℝ × ℝ × ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hs' : s' ∈ Ioo (0 : ℝ) 1)
    (h : 0 < det3 u v (outward (D.graph.dir ρ) • deriv (D.strand ρ) s))
    (h' : 0 < det3 u' v' (outward (D.graph.dir ρ) • deriv (D.strand ρ) s')) :
    R (s, u, v) (s', u', v') := by
  set σ := outward (D.graph.dir ρ) with hσ
  have hσ2 : σ ^ 2 = 1 := by
    rw [hσ]
    cases D.graph.dir ρ <;> simp [outward]
  have hγ : ContDiff ℝ ∞ (D.strand ρ) := D.strand_contDiff ρ
  -- the standard frame
  set a : ℝ → ℝ × ℝ × ℝ := fun x => D.framing ρ x with ha
  set b : ℝ → ℝ × ℝ × ℝ := fun x =>
    σ • TangleB.cross (deriv (D.strand ρ) x) (D.framing ρ x) with hb
  have hac : Continuous a := (D.framing_contDiff ρ).continuous
  have hbc : Continuous b := by
    have hdc : Continuous (deriv (D.strand ρ)) := hγ.continuous_deriv (by simp)
    have hfc : Continuous (D.framing ρ) := (D.framing_contDiff ρ).continuous
    simp only [hb, TangleB.cross]
    fun_prop
  have hab : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < det3 (a x) (b x) (σ • deriv (D.strand ρ) x) := by
    intro x hx
    have hpos := TangleB.dotL_cross_self_pos (D.framing_independent ρ x ⟨hx.1.le, hx.2.le⟩)
    have e : det3 (a x) (b x) (σ • deriv (D.strand ρ) x) =
        σ ^ 2 * TangleB.dotL (TangleB.cross (deriv (D.strand ρ) x) (D.framing ρ x))
          (TangleB.cross (deriv (D.strand ρ) x) (D.framing ρ x)) := by
      simp only [ha, hb, det3, TangleB.dotL_apply, TangleB.cross, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]
      ring
    rw [e, hσ2, one_mul]
    exact hpos
  -- the two directions between a frame and the standard frame at the same centre
  have key : ∀ (x : ℝ) (p q : ℝ × ℝ × ℝ), x ∈ Ioo (0 : ℝ) 1 →
      0 < det3 p q (σ • deriv (D.strand ρ) x) →
      R (x, p, q) (x, a x, b x) ∧ R (x, a x, b x) (x, p, q) := by
    intro x p q hx hpq
    have hx0 := hab x hx
    set c := σ • deriv (D.strand ρ) x with hc
    obtain ⟨α, β, l, hp⟩ := exists_combination_of_det3_ne_zero hx0.ne' p
    obtain ⟨γ, δ, m, hq⟩ := exists_combination_of_det3_ne_zero hx0.ne' q
    have hM : 0 < α * δ - β * γ := by
      rw [hp, hq, det3_combinations] at hpq
      exact (pos_iff_pos_of_mul_pos hpq).2 hx0
    set z : ℂ := ⟨α, β⟩ with hz
    have hz0 : z ≠ 0 := by
      intro h0
      have h1 : α = 0 := congrArg Complex.re h0
      have h2 : β = 0 := congrArg Complex.im h0
      rw [h1, h2] at hM
      simp at hM
    have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
    set θ := Complex.arg z with hθ
    have hcos : ‖z‖ * Real.cos θ = α := Complex.norm_mul_cos_arg z
    have hsin : ‖z‖ * Real.sin θ = β := Complex.norm_mul_sin_arg z
    set c₀ := γ * Real.cos θ + δ * Real.sin θ with hc₀
    set d₀ := -γ * Real.sin θ + δ * Real.cos θ with hd₀
    have hd₀' : ‖z‖ * d₀ = α * δ - β * γ := by
      rw [hd₀, ← hcos, ← hsin]
      ring
    have hd₀pos : 0 < d₀ := (pos_iff_pos_of_mul_pos (hd₀'.symm ▸ hM)).1 hn
    have hlin : ∀ (f : ℝ → ℝ × ℝ × ℝ) (g : ℝ → ℝ × ℝ × ℝ), Continuous f → Continuous g →
        (∀ τ ∈ Icc (0 : ℝ) 1, 0 < det3 (f τ) (g τ) c) →
        R (x, f 0, g 0) (x, f 1, g 1) ∧ R (x, f 1, g 1) (x, f 0, g 0) := by
      intro f g hf hg hpos
      constructor
      · simpa using hpath (fun _ => x) (fun τ => f τ) (fun τ => g τ) continuous_const
          (hf.comp continuous_subtype_val) (hg.comp continuous_subtype_val) (fun _ => hx)
          fun τ => hpos τ τ.2
      · simpa using hpath (fun _ => x) (fun τ => f (1 - τ)) (fun τ => g (1 - τ)) continuous_const
          (hf.comp (by fun_prop)) (hg.comp (by fun_prop)) (fun _ => hx)
          fun τ => hpos (1 - τ) ⟨by linarith [τ.2.2], by linarith [τ.2.1]⟩
    -- first stage: remove the components along the velocity
    obtain ⟨A₁, A₁'⟩ := hlin (fun τ => α • a x + β • b x + ((1 - τ) * l) • c)
      (fun τ => γ • a x + δ • b x + ((1 - τ) * m) • c) (by fun_prop) (by fun_prop)
      fun τ _ => by rw [det3_combinations]; exact mul_pos hM hx0
    -- second stage: turn the first radius
    let φ : ℝ → ℝ := fun τ => (1 - τ) * θ
    obtain ⟨A₂, A₂'⟩ := hlin
      (fun τ => (‖z‖ * Real.cos (φ τ)) • a x + (‖z‖ * Real.sin (φ τ)) • b x + (0 : ℝ) • c)
      (fun τ => (c₀ * Real.cos (φ τ) - d₀ * Real.sin (φ τ)) • a x +
        (c₀ * Real.sin (φ τ) + d₀ * Real.cos (φ τ)) • b x + (0 : ℝ) • c)
      (by fun_prop) (by fun_prop)
      fun τ _ => by
        rw [det3_combinations]
        refine mul_pos ?_ hx0
        have e : ‖z‖ * Real.cos (φ τ) * (c₀ * Real.sin (φ τ) + d₀ * Real.cos (φ τ)) -
            ‖z‖ * Real.sin (φ τ) * (c₀ * Real.cos (φ τ) - d₀ * Real.sin (φ τ)) =
            ‖z‖ * d₀ * (Real.cos (φ τ) ^ 2 + Real.sin (φ τ) ^ 2) := by ring
        rw [e, Real.cos_sq_add_sin_sq, mul_one]
        exact mul_pos hn hd₀pos
    -- third stage: move linearly
    obtain ⟨A₃, A₃'⟩ := hlin
      (fun τ => ((1 - τ) * ‖z‖ + τ) • a x + (0 : ℝ) • b x + (0 : ℝ) • c)
      (fun τ => ((1 - τ) * c₀) • a x + ((1 - τ) * d₀ + τ) • b x + (0 : ℝ) • c)
      (by fun_prop) (by fun_prop)
      fun τ hτ => by
        rw [det3_combinations, zero_mul, sub_zero]
        refine mul_pos (mul_pos ?_ ?_) hx0
        · rcases eq_or_lt_of_le hτ.1 with h0 | h0
          · rw [← h0]
            simpa using hn
          · nlinarith [hτ.2]
        · rcases eq_or_lt_of_le hτ.1 with h0 | h0
          · rw [← h0]
            simpa using hd₀pos
          · nlinarith [hτ.2]
    have hγ' : c₀ * Real.cos θ - d₀ * Real.sin θ = γ := by
      rw [hc₀, hd₀]
      linear_combination γ * Real.cos_sq_add_sin_sq θ
    have hδ' : c₀ * Real.sin θ + d₀ * Real.cos θ = δ := by
      rw [hc₀, hd₀]
      linear_combination δ * Real.cos_sq_add_sin_sq θ
    simp only [φ, sub_zero, sub_self, one_mul, zero_mul, hcos, hsin, hγ', hδ', Real.cos_zero,
      Real.sin_zero, mul_one, mul_zero, zero_smul, add_zero, zero_add, one_smul, sub_self]
      at A₁ A₁' A₂ A₂' A₃ A₃'
    rw [← hp, ← hq] at A₁ A₁'
    have m₁ : 0 < det3 (α • a x + β • b x) (γ • a x + δ • b x) c := by
      have e := det3_combinations (a x) (b x) c α β 0 γ δ 0
      simp only [zero_smul, add_zero] at e
      rw [e]
      exact mul_pos hM hx0
    have m₂ : 0 < det3 (‖z‖ • a x) (c₀ • a x + d₀ • b x) c := by
      have e := det3_combinations (a x) (b x) c ‖z‖ 0 0 c₀ d₀ 0
      simp only [zero_smul, add_zero, zero_mul, sub_zero] at e
      rw [e]
      exact mul_pos (mul_pos hn hd₀pos) hx0
    exact ⟨htrans _ _ _ hx m₁ A₁ (htrans _ _ _ hx m₂ A₂ A₃),
      htrans _ _ _ hx m₁ (htrans _ _ _ hx m₂ A₃' A₂') A₁'⟩
  -- move the centre
  have hmid : R (s, a s, b s) (s', a s', b s') := by
    have hSI : ∀ τ : unitInterval, (1 - (τ : ℝ)) * s + τ * s' ∈ Ioo (0 : ℝ) 1 := by
      intro τ
      rcases eq_or_lt_of_le τ.2.1 with h0 | h0
      · rw [← h0]
        simpa using hs
      · constructor
        · nlinarith [hs.1, hs'.1, τ.2.2, mul_pos h0 hs'.1]
        · nlinarith [hs.2, hs'.2, τ.2.2, mul_pos h0 (sub_pos.2 hs'.2)]
    simpa using hpath (fun τ => (1 - (τ : ℝ)) * s + τ * s')
      (fun τ => a ((1 - (τ : ℝ)) * s + τ * s')) (fun τ => b ((1 - (τ : ℝ)) * s + τ * s'))
      (by fun_prop) (hac.comp (by fun_prop)) (hbc.comp (by fun_prop)) hSI fun τ => hab _ (hSI τ)
  exact htrans _ _ _ hs (hab s hs) (key s u v hs h).1
    (htrans _ _ _ hs' (hab s' hs') hmid (key s' u' v' hs' h').2)

end Diagram

end RibbonGraphB
