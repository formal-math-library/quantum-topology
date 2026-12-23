/-
The fibre circle of a topological tube is a small circle round the core in a chart.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.Lifting

/-!
# Meridians of topological tubes

Let `ν` be an open embedding of `S¹ × ℂ` and `e` an open embedding of `ℂ × ℝ` in a space, both
meeting a set `K` in their axis and in one point of it. Then the small fibre circles of `ν` there
are homotopic off `K` to circles round the axis of `e`, run once in one of the two senses. A
surface that meets a tube in rays carries the question whether a power of a fibre circle is one of
its loops from one point of the rays to all of them.

## Main results

* `SkeinStructure.exists_tube_fibre_homotopic`
* `SkeinStructure.eq_zero_of_fibre_homotopic`
-/

open Set Topology Metric
open scoped Real unitInterval

namespace SkeinStructure

variable {X : Type*} [TopologicalSpace X] {ν : Circle × ℂ → X} {e : ℂ × ℝ → X} {K : Set X}

/-- The case of a chart inside the tube. -/
theorem exists_tube_fibre_homotopic_of_subset (hν : IsOpenEmbedding ν) (he : IsOpenEmbedding e)
    (hνK : ∀ q, ν q ∈ K ↔ q.2 = 0) (heK : ∀ p, e p ∈ K ↔ p.1 = 0) (hsub : range e ⊆ range ν)
    {z : Circle} (h0 : ν (z, 0) ∈ range e) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ r ∈ Ioo 0 ε, ∀ w : Circle,
      ∃ a τ, a ≠ 0 ∧
      e (a, τ) = ν (z, (r : ℂ) * w) ∧ ∀ (j : ℤ) (y : ↥Kᶜ) (δ μ : Path y y),
        (∀ t, (δ t : X) = ν (z, (r : ℂ) * (w * Circle.exp (2 * π * j * t) : Circle))) →
        (∀ t, (μ t : X) = e (a * Circle.exp (2 * π * (s * j : ℤ) * t), τ)) → δ.Homotopic μ := by
  have hcov := Complex.isCoveringMap_exp
  let pr := (hν.toOpenPartialHomeomorph ν).symm
  have hpr : ∀ q, pr (ν q) = q := fun q => hν.toOpenPartialHomeomorph_left_inv
  have hprc : ContinuousOn pr (range ν) := by
    have := pr.continuousOn
    rwa [OpenPartialHomeomorph.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target] at this
  have hW : ∀ p : ℂ × ℝ, (pr (e (Complex.exp p.1, p.2))).2 ≠ 0 := fun p h => by
    obtain ⟨q, hq⟩ := hsub (mem_range_self (Complex.exp p.1, p.2))
    rw [← hq, hpr] at h
    exact Complex.exp_ne_zero p.1 ((heK _).1 (hq ▸ (hνK q).2 h))
  let G : C(ℂ × ℝ, {w : ℂ // w ≠ 0}) := ⟨fun p => ⟨_, hW p⟩,
    (continuous_snd.comp (hprc.comp_continuous (he.continuous.comp (by fun_prop))
      fun p => hsub (mem_range_self _))).subtype_mk _⟩
  obtain ⟨Θ, ⟨-, hΘ⟩, -⟩ := hcov.existsUnique_continuousMap_lifts G 0 (Complex.log (G 0).1)
    (Subtype.ext (Complex.exp_log (G 0).2))
  have hΘ' : ∀ p, Complex.exp (Θ p) = (G p).1 := fun p => congrArg Subtype.val (congr_fun hΘ p)
  -- one turn round the axis of the chart turns `l` times round the core of the tube
  obtain ⟨l, hl⟩ : ∃ l : ℤ, Θ (2 * π * Complex.I, 0) = Θ 0 + l * (2 * π * Complex.I) :=
    Complex.exp_eq_exp_iff_exists_int.1 (by
      simp [hΘ', G, Complex.exp_two_pi_mul_I])
  have hstep : ∀ c τ, Θ (c + 2 * π * Complex.I, τ) = Θ (c, τ) + l * (2 * π * Complex.I) := by
    intro c τ
    exact congr_fun (hcov.eq_of_comp_eq (g₁ := fun p : ℂ × ℝ => Θ (p.1 + 2 * π * Complex.I, p.2))
      (g₂ := fun p => Θ p + l * (2 * π * Complex.I)) (by fun_prop) (by fun_prop)
      (funext fun p => Subtype.ext (by
        show Complex.exp (Θ _) = Complex.exp (Θ p + _)
        simp [Complex.exp_add, hΘ', G, Complex.exp_int_mul_two_pi_mul_I,
          Complex.exp_two_pi_mul_I])) 0 (by simpa using hl)) (c, τ)
  have hturn : ∀ (k : ℤ) c τ,
      Θ (c + k * (2 * π * Complex.I), τ) = Θ (c, τ) + (k * l : ℤ) * (2 * π * Complex.I) := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ i ih =>
      intro c τ
      rw [show c + ((i : ℤ) + 1 : ℤ) * (2 * π * Complex.I) =
        c + i * (2 * π * Complex.I) + 2 * π * Complex.I by push_cast; ring, hstep]
      have := ih c τ
      push_cast at this ⊢
      rw [this]
      ring
    | pred i ih =>
      intro c τ
      have h := hstep (c + (-(i : ℤ) - 1 : ℤ) * (2 * π * Complex.I)) τ
      rw [show c + (-(i : ℤ) - 1 : ℤ) * (2 * π * Complex.I) + 2 * π * Complex.I =
        c + (-(i : ℤ) : ℤ) * (2 * π * Complex.I) by push_cast; ring, ih] at h
      push_cast at h ⊢
      linear_combination -h
  -- a fibre circle near the core, seen in the chart
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    ((he.isOpen_range.preimage (hν.continuous.comp (Continuous.prodMk_right z))).mem_nhds h0)
  have key : ∀ r ∈ Ioo (0 : ℝ) ε, ∀ w : Circle, ∃ a τ, a ≠ 0 ∧ e (a, τ) = ν (z, (r : ℂ) * w) ∧
      ∀ j : ℤ, ∃ k : ℤ, j = k * l ∧ ∀ (y : ↥Kᶜ) (δ μ : Path y y),
        (∀ t, (δ t : X) = ν (z, (r : ℂ) * (w * Circle.exp (2 * π * j * t) : Circle))) →
        (∀ t, (μ t : X) = e (a * Circle.exp (2 * π * k * t), τ)) → δ.Homotopic μ := by
    intro r hr w
    have hnear : ∀ v : Circle, ν (z, (r : ℂ) * v) ∈ range e := fun v => hball (by
      simp [abs_of_pos hr.1, Circle.norm_coe, hr.2])
    choose g hg using hnear
    have hgc : Continuous g := he.isEmbedding.continuous_iff.2 (by
      rw [show e ∘ g = fun v : Circle => ν (z, (r : ℂ) * v) from funext hg]
      exact hν.continuous.comp (by fun_prop))
    have hg0 : ∀ v, (g v).1 ≠ 0 := fun v h => by
      have := (hνK _).1 (hg v ▸ (heK _).2 h)
      simp [hr.1.ne'] at this
    refine ⟨(g w).1, (g w).2, hg0 w, hg w, fun j => ?_⟩
    let γ : C(I, {u : ℂ // u ≠ 0}) :=
      ⟨fun t => ⟨(g (w * Circle.exp (2 * π * j * t))).1, hg0 _⟩, by fun_prop⟩
    have hγ0 : γ 0 = ⟨Complex.exp (Complex.log (g w).1), Complex.exp_ne_zero _⟩ := Subtype.ext (by
      simp [γ, Complex.exp_log (hg0 w)])
    let c := hcov.liftPath γ _ hγ0
    have hc : ∀ t, Complex.exp (c t) = (g (w * Circle.exp (2 * π * j * t))).1 := fun t =>
      congrArg Subtype.val (congr_fun (hcov.liftPath_lifts γ _ hγ0) t)
    have hc0 : c 0 = Complex.log (g w).1 := hcov.liftPath_zero γ _ hγ0
    have hw1 : w * Circle.exp (2 * π * j) = w := by
      rw [Circle.exp_eq_one.2 ⟨j, by ring⟩, mul_one]
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (show Complex.exp (c 1) = Complex.exp (c 0) by simp [hc, hw1])
    let p : C(I, ℂ × ℝ) := ⟨fun t => (c t, (g (w * Circle.exp (2 * π * j * t))).2), by fun_prop⟩
    have hval : ∀ t,
        (G (p t)).1 = (r : ℂ) * (w * Circle.exp (2 * π * j * t) : Circle) := fun t => by
      show (pr (e (Complex.exp (c t), (g (w * Circle.exp (2 * π * j * t))).2))).2 = _
      rw [hc, Prod.mk.eta, hg, hpr]
    refine ⟨k, ?_, fun y δ μ hδ hμ => ?_⟩
    · have h := hcov.eq_of_comp_eq (g₁ := fun t => Θ (p t))
        (g₂ := fun t : I => Θ (p 0) + ((2 * π * j * t : ℝ) : ℂ) * Complex.I) (by fun_prop)
        (by fun_prop) (funext fun t => Subtype.ext (by
          show Complex.exp (Θ (p t)) = Complex.exp (Θ (p 0) + _)
          rw [Complex.exp_add, hΘ', hΘ', hval, hval, ← Circle.coe_exp]
          simp [mul_assoc])) 0 (by simp)
      have h1 := congr_fun h 1
      have hp1 : p 1 = (c 0 + k * (2 * π * Complex.I), (p 0).2) := by
        simp [p, hk, hw1]
      rw [hp1, hturn, show (c 0, (p 0).2) = p 0 from rfl, add_right_inj] at h1
      have h2 : ((k * l : ℤ) : ℂ) * (2 * π * Complex.I) = (j : ℂ) * (2 * π * Complex.I) :=
        h1.trans (by simp; ring)
      exact_mod_cast (mul_right_cancel₀ Complex.two_pi_I_ne_zero h2).symm
    · let Q : C(ℂ × ℝ, ↥Kᶜ) :=
        ⟨fun q => ⟨e (Complex.exp q.1, q.2), fun h => Complex.exp_ne_zero _ ((heK _).1 h)⟩,
          (he.continuous.comp (by fun_prop)).subtype_mk _⟩
      let q₁ : Path (p 0) (p 1) := ⟨p, rfl, rfl⟩
      let q₂ : Path (p 0) (p 1) :=
        { toFun := fun t => (c 0 + ((2 * π * k * t : ℝ) : ℂ) * Complex.I, (p 0).2)
          continuous_toFun := by fun_prop
          source' := by simp [p]
          target' := by
            simp only [p, ContinuousMap.coe_mk, Icc.coe_one, Icc.coe_zero, mul_one, mul_zero,
              Circle.exp_zero, hw1, hk]
            push_cast
            ring_nf }
      have hy : ∀ t : I, (t = 0 ∨ t = 1) → y = Q (p t) := fun t ht => Subtype.ext (by
        have : (δ t : X) = y := by rcases ht with rfl | rfl <;> simp
        rw [← this, hδ]
        show _ = e (Complex.exp (c t), (g (w * Circle.exp (2 * π * j * t))).2)
        rw [hc, Prod.mk.eta, hg])
      have h := ((SimplyConnectedSpace.paths_homotopic q₁ q₂).map Q).pathCast
        (hy 0 (.inl rfl)) (hy 1 (.inr rfl))
      convert h using 1
      · ext t
        show (δ t : X) = e (Complex.exp (c t), (g (w * Circle.exp (2 * π * j * t))).2)
        rw [hc, Prod.mk.eta, hg, hδ]
      · ext t
        show (μ t : X) = e (Complex.exp (c 0 + _), (g (w * Circle.exp (2 * π * j * (0 : ℝ)))).2)
        rw [hμ, Complex.exp_add, hc0, Complex.exp_log (hg0 w), ← Circle.coe_exp]
        simp
  obtain ⟨a, τ, -, -, h1⟩ := key (ε / 2) ⟨by linarith, by linarith⟩ 1
  obtain ⟨k, hk, -⟩ := h1 1
  have hl1 : l = 1 ∨ l = -1 := Int.eq_one_or_neg_one_of_mul_eq_one (by rw [mul_comm, ← hk])
  refine ⟨ε, hε, l, hl1, fun r hr w => ?_⟩
  obtain ⟨a, τ, ha, hae, h⟩ := key r hr w
  refine ⟨a, τ, ha, hae, fun j y δ μ hδ hμ => ?_⟩
  obtain ⟨k, rfl, hk⟩ := h j
  refine hk y δ μ hδ fun t => ?_
  rw [hμ, show l * (k * l) = k by rcases hl1 with rfl | rfl <;> ring]

/-- **Meridians of topological tubes.** Near a point of their common axis the fibre circles of a
tube are homotopic, off the set, to circles round the axis of a chart, with one sense for all. -/
theorem exists_tube_fibre_homotopic (hν : IsOpenEmbedding ν) (he : IsOpenEmbedding e)
    (hνK : ∀ q, ν q ∈ K ↔ q.2 = 0) (heK : ∀ p, e p ∈ K ↔ p.1 = 0) {z : Circle}
    (h0 : e (0, 0) = ν (z, 0)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ r ∈ Ioo 0 ε, ∀ w : Circle,
      ∃ a τ, a ≠ 0 ∧
      e (a, τ) = ν (z, (r : ℂ) * w) ∧ ∀ (j : ℤ) (y : ↥Kᶜ) (δ μ : Path y y),
        (∀ t, (δ t : X) = ν (z, (r : ℂ) * (w * Circle.exp (2 * π * j * t) : Circle))) →
        (∀ t, (μ t : X) = e (a * Circle.exp (2 * π * (s * j : ℤ) * t), τ)) → δ.Homotopic μ := by
  obtain ⟨η, hη, hηsub⟩ := Metric.mem_nhds_iff.1
    ((hν.isOpen_range.preimage he.continuous).mem_nhds (show (0, 0) ∈ e ⁻¹' range ν from
      ⟨(z, 0), h0.symm⟩))
  let b := OpenPartialHomeomorph.univBall (0 : ℂ) η
  let b' := OpenPartialHomeomorph.univBall (0 : ℝ) η
  have hb : IsOpenEmbedding (Prod.map b b') := by
    refine (b.prod b').isOpenEmbedding (eq_univ_iff_forall.2 fun p => ?_)
    simp [b, b']
  have hmem : ∀ p : ℂ × ℝ, Prod.map b b' p ∈ ball (0, 0) η := fun p => by
    rw [← ball_prod_same]
    constructor
    · exact (OpenPartialHomeomorph.univBall_target (0 : ℂ) hη) ▸
        b.map_source (x := p.1) (by simp [b])
    · exact (OpenPartialHomeomorph.univBall_target (0 : ℝ) hη) ▸
        b'.map_source (x := p.2) (by simp [b'])
  have hb0 : ∀ u, b u = 0 ↔ u = 0 := fun u => by
    refine ⟨fun h => ?_, fun h => by simp [b, h, OpenPartialHomeomorph.univBall_apply_zero]⟩
    exact b.injOn (by simp [b]) (by simp [b])
      (h.trans (OpenPartialHomeomorph.univBall_apply_zero (0 : ℂ) η).symm)
  obtain ⟨ε, hε, s, hs, h⟩ := exists_tube_fibre_homotopic_of_subset (z := z) hν (he.comp hb) hνK
    (fun p => (heK _).trans (hb0 p.1)) (range_subset_iff.2 fun p => hηsub (hmem p))
    ⟨(0, 0), by simp [h0, b, b', OpenPartialHomeomorph.univBall_apply_zero]⟩
  refine ⟨ε, hε, s, hs, fun r hr w => ?_⟩
  obtain ⟨a, τ, ha, hae, hhom⟩ := h r hr w
  refine ⟨b a, b' τ, fun h => ha ((hb0 a).1 h), hae, fun j y δ μ hδ hμ => hhom j y δ μ hδ
    fun t => ?_⟩
  rw [hμ]
  have key : ∀ (u : ℂ) (v : Circle), b (u * v) = b u * v := fun u v => by
    simp only [b, OpenPartialHomeomorph.univBall, dif_pos hη]
    show OpenPartialHomeomorph.unitBallBall (0 : ℂ) η hη
        (OpenPartialHomeomorph.univUnitBall (u * v)) =
      OpenPartialHomeomorph.unitBallBall (0 : ℂ) η hη (OpenPartialHomeomorph.univUnitBall u) * v
    simp only [OpenPartialHomeomorph.unitBallBall_apply, OpenPartialHomeomorph.univUnitBall_apply,
      norm_mul, Circle.norm_coe, mul_one, vadd_eq_add, add_zero, Complex.real_smul]
    ring
  simp only [Function.comp_apply, Prod.map_apply, key]

/-- If at one point of the rays in which `F` meets the tube `ν` no loop of `F \\ K` is homotopic
off `K` to a non-zero power of the fibre circle, then this holds at every point of the rays. -/
theorem eq_zero_of_fibre_homotopic (hν : Continuous ν) (hνK : ∀ q, ν q ∈ K ↔ q.2 = 0)
    {F : Set X} {u : C(Circle, Circle)}
    (hF : ∀ (z : Circle) (w : ℂ), ‖w‖ ≤ 1 → (ν (z, w) ∈ F ↔ w = (‖w‖ : ℂ) * (u z : ℂ)))
    {z₀ : Circle} {r₀ : ℝ} (hr₀ : r₀ ∈ Ioc 0 1)
    (h₀ : ∀ (j : ℤ) (y : ↥(F \ K)) (γ : Path y y) (δ : Path (⟨y, y.2.2⟩ : ↥Kᶜ) ⟨y, y.2.2⟩),
      (y : X) = ν (z₀, (r₀ : ℂ) * u z₀) →
      (∀ t, (δ t : X) = ν (z₀, (r₀ : ℂ) * (u z₀ * Circle.exp (2 * π * j * t) : Circle))) →
      (γ.map (f := fun y => (⟨y, y.2.2⟩ : ↥Kᶜ)) (by fun_prop)).Homotopic δ → j = 0)
    (j : ℤ) (z : Circle) {r : ℝ} (hr : r ∈ Ioc 0 1) (y : ↥(F \ K)) (γ : Path y y)
    (δ : Path (⟨y, y.2.2⟩ : ↥Kᶜ) ⟨y, y.2.2⟩) (hy : (y : X) = ν (z, (r : ℂ) * u z))
    (hδ : ∀ t, (δ t : X) = ν (z, (r : ℂ) * (u z * Circle.exp (2 * π * j * t) : Circle)))
    (h : (γ.map (f := fun y => (⟨y, y.2.2⟩ : ↥Kᶜ)) (by fun_prop)).Homotopic δ) : j = 0 := by
  obtain ⟨a, ha⟩ := Circle.exp_surjective z
  obtain ⟨b, hb⟩ := Circle.exp_surjective z₀
  -- the ray points along the segment from one point to the other
  let A : I → ℝ := fun s => (1 - (s : ℝ)) * a + s * b
  let ρ : I → ℝ := fun s => (1 - (s : ℝ)) * r + s * r₀
  have hρ : ∀ s, 0 < ρ s ∧ ρ s ≤ 1 := fun s => by
    obtain ⟨s0, s1⟩ := s.2
    have := hr.1; have := hr.2; have := hr₀.1; have := hr₀.2
    constructor <;> simp only [ρ] <;> rcases le_total r r₀ with hle | hle <;> nlinarith
  have hoff : ∀ s (v : Circle), ν (Circle.exp (A s), (ρ s : ℂ) * v) ∉ K := fun s v hv => by
    have := (hνK _).1 hv
    simp [(hρ s).1.ne'] at this
  let Q : C(I × I, ↥Kᶜ) := ⟨fun q => ⟨ν (Circle.exp (A q.1),
      (ρ q.1 : ℂ) * (u (Circle.exp (A q.1)) * Circle.exp (2 * π * j * q.2) : Circle)), hoff _ _⟩,
    (hν.comp (by fun_prop)).subtype_mk _⟩
  have hc : ∀ s, ν (Circle.exp (A s), (ρ s : ℂ) * u (Circle.exp (A s))) ∈ F \ K := fun s =>
    ⟨(hF _ _ (by simp [abs_of_pos (hρ s).1, Circle.norm_coe, (hρ s).2])).2
      (by simp [abs_of_pos (hρ s).1, Circle.norm_coe]), hoff s _⟩
  have hper : Circle.exp (2 * π * j) = 1 := Circle.exp_eq_one.2 ⟨j, by ring⟩
  let y₀ : ↥(F \ K) := ⟨_, hc 1⟩
  let c : Path y y₀ :=
    { toFun := fun s => ⟨_, hc s⟩
      continuous_toFun := (hν.comp (by fun_prop)).subtype_mk _
      source' := Subtype.ext (by simp [A, ρ, ha, hy])
      target' := rfl }
  let i : C(↥(F \ K), ↥Kᶜ) := ⟨fun y => ⟨y, y.2.2⟩, by fun_prop⟩
  let δ₀ : Path (i y₀) (i y₀) :=
    { toFun := fun t => Q (1, t)
      continuous_toFun := by fun_prop
      source' := Subtype.ext (by simp [Q, i, y₀])
      target' := Subtype.ext (by
        show ν _ = ν _
        rw [Icc.coe_one, mul_one, hper, mul_one]) }
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩
  have hsq : (δ.trans (c.map i.continuous)).Homotopic ((c.map i.continuous).trans δ₀) := by
    have hq := (SimplyConnectedSpace.paths_homotopic
      (((Path.refl (0 : I)).prod ⟨⟨id, continuous_id⟩, rfl, rfl⟩).trans
        ((⟨⟨id, continuous_id⟩, rfl, rfl⟩ : Path (0 : I) 1).prod (Path.refl 1)))
      (((⟨⟨id, continuous_id⟩, rfl, rfl⟩ : Path (0 : I) 1).prod (Path.refl 0)).trans
        ((Path.refl (1 : I)).prod ⟨⟨id, continuous_id⟩, rfl, rfl⟩))).map Q
    rw [Path.map_trans, Path.map_trans] at hq
    have he : ∀ s : I, (⟨y, y.2.2⟩ : ↥Kᶜ) = Q (0, 0) ∧ i y₀ = Q (1, 1) := fun _ =>
      ⟨Subtype.ext (by simp [Q, A, ρ, ha, hy]), δ₀.target.symm⟩
    convert hq.pathCast (he 0).1 (he 0).2 using 1 <;> ext t <;>
      simp only [Path.cast_coe, Path.trans_apply] <;> split_ifs
    · show (δ _ : X) = ((Q (0, _) : ↥Kᶜ) : X)
      rw [hδ]
      simp [Q, A, ρ, ha]
    · show (c _ : X) = ν (Circle.exp (A _),
        (ρ _ : ℂ) * (u (Circle.exp (A _)) * Circle.exp (2 * π * j * ((1 : I) : ℝ)) : Circle))
      rw [Icc.coe_one, mul_one, hper, mul_one]
      rfl
    · show (c _ : X) = ν (Circle.exp (A _),
        (ρ _ : ℂ) * (u (Circle.exp (A _)) * Circle.exp (2 * π * j * ((0 : I) : ℝ)) : Circle))
      rw [Icc.coe_zero, mul_zero, Circle.exp_zero, mul_one]
      rfl
    · rfl
  refine h₀ j y₀ (c.symm.trans (γ.trans c)) δ₀ ?_ (fun t => ?_) ?_
  · show ν (Circle.exp (A 1), (ρ 1 : ℂ) * u (Circle.exp (A 1))) = _
    simp [A, ρ, hb]
  · show ν _ = _
    simp [A, ρ, hb]
  · rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
    refine ((Path.Homotopic.refl _).hcomp ((h.hcomp (.refl _)).trans hsq)).trans ?_
    exact (Path.Homotopic.symm ⟨Path.Homotopy.transAssoc _ _ _⟩).trans
      (((Path.Homotopic.symm ⟨Path.Homotopy.reflSymmTrans _⟩).hcomp (.refl δ₀)).trans
        ⟨Path.Homotopy.reflTrans δ₀⟩)

end SkeinStructure
