import Canon.Other.Proofs.Lemmas.Knot.GridLinking
import Canon.Other.Proofs.Lemmas.KnotPolynomial.SeifertPairing.Winding
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.TietzeExtension

/-!
# Linking realises the windings of a map to `ℝ / ℤ`

For a compact set `F` in space with path-connected complement and a map `f` of `F` to `ℝ / ℤ`,
some class of first homology of the complement links each loop in `F` as often as `f` winds along
it. The class is the cycle of the dual grid that is dual to the coboundary of a lift of `f` on a
fine grid.

## Main results

* `Canon.exists_class_dualCycle`: the class of a chain whose dual cycle is divisible near the set
* `Canon.exists_linkingWith_eq`
-/

noncomputable section

open Set Real Filter
open scoped Topology

namespace Canon

namespace GridPolygon

open GridChains GaussIntegral

/-- A map to `ℝ / ℤ` on a compact set extends continuously to an open set around it. -/
theorem exists_extension {F : Set E3} (hF : IsCompact F) (f : C(↥F, AddCircle (1 : ℝ))) :
    ∃ (W : Set E3) (q : E3 → AddCircle (1 : ℝ)), IsOpen W ∧ F ⊆ W ∧ ContinuousOn q W ∧
      ∀ x (hx : x ∈ F), q x = f ⟨x, hx⟩ := by
  classical
  let e := AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hF.isClosed
    (⟨fun x => (e (f x) : ℂ), by fun_prop⟩ : C(↥F, ℂ))
  have hgF : ∀ x (hx : x ∈ F), g x = (e (f ⟨x, hx⟩) : ℂ) := fun x hx =>
    congrArg (fun k : C(↥F, ℂ) => k ⟨x, hx⟩) hg
  let W := {x | g x ≠ 0}
  have hnorm : ∀ x : W, ‖g x / (‖g x‖ : ℂ)‖ = 1 := fun x => by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 x.2)]
  let q : E3 → AddCircle (1 : ℝ) := fun x => if h : x ∈ W then
    e.symm ⟨g x / (‖g x‖ : ℂ), mem_sphere_zero_iff_norm.2 (hnorm ⟨x, h⟩)⟩ else 0
  refine ⟨W, q, isOpen_ne.preimage g.continuous,
    fun x hx => by show g x ≠ 0; rw [hgF x hx]; exact Circle.coe_ne_zero _, ?_, fun x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : Continuous fun x : W => e.symm (⟨g x / (‖g x‖ : ℂ),
        mem_sphere_zero_iff_norm.2 (hnorm x)⟩ : Circle) :=
      e.symm.continuous.comp ((Continuous.div (by fun_prop) (by fun_prop) fun x =>
        Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 x.2)).subtype_mk _)
    convert this using 1
    funext x
    simp [q, x.2]
  · have hxW : x ∈ W := by show g x ≠ 0; rw [hgF x hx]; exact Circle.coe_ne_zero _
    simp only [q, dif_pos hxW]
    apply e.injective
    refine (e.apply_symm_apply _).trans (Subtype.ext ?_)
    show g x / (‖g x‖ : ℂ) = _
    rw [hgF x hx, Circle.norm_coe, Complex.ofReal_one, div_one]

/-- The lattice points of the grid near a compact set. -/
theorem finite_near {F : Set E3} (hF : IsCompact F) {h : ℝ} (hh : 0 < h) (r : ℝ) :
    {v : Fin 3 → ℤ | ∃ x ∈ F, dist (gridPoint h v) x < r}.Finite := by
  obtain ⟨C, hC⟩ := hF.isBounded.exists_norm_le
  set B := ⌈(C + r) / h⌉ with hB
  refine (Finite.pi fun _ => (finite_Icc (-B) B)).subset fun v ⟨x, hx, hd⟩ i _ => ?_
  have h1 : |h * v i| ≤ C + r := by
    have h2 : ‖gridPoint h v‖ ≤ C + r := by
      have := norm_le_norm_add_norm_sub' (gridPoint h v) x
      rw [← dist_eq_norm] at this
      linarith [hC x hx]
    simpa using (PiLp.norm_apply_le (gridPoint h v) i).trans h2
  rw [abs_mul, abs_of_pos hh] at h1
  have h3 : |(v i : ℝ)| ≤ (C + r) / h := by rw [le_div_iff₀ hh]; linarith
  have h4 : |(v i : ℝ)| ≤ B := h3.trans (Int.le_ceil _)
  exact abs_le.1 (by exact_mod_cast h4)

/-- The turn of a path of two halves is the sum of the turns. -/
theorem pathTurn_trans {X : Type*} [TopologicalSpace X] {f : X → AddCircle (1 : ℝ)}
    (hf : Continuous f) {a b c : X} (p : Path a b) (q : Path b c) :
    pathTurn (fun t => f ((p.trans q).extend t)) =
      pathTurn (fun t => f (p.extend t)) + pathTurn fun t => f (q.extend t) := by
  have hc : Continuous fun t => f ((p.trans q).extend t) := hf.comp (Path.continuous_extend _)
  obtain ⟨θ, hθ, hl⟩ := exists_addCircle_lift hc
  rw [pathTurn_eq hc hθ.continuousOn fun t _ => hl t,
    pathTurn_eq (g := fun t => f (p.extend t)) (hf.comp (Path.continuous_extend _))
      (θ := fun t => θ (t / 2)) (by fun_prop) (fun t ht => by
      rw [hl, Path.extend_trans_of_le_half _ _ (by linarith [ht.2])]
      congr 2; ring),
    pathTurn_eq (g := fun t => f (q.extend t)) (hf.comp (Path.continuous_extend _))
      (θ := fun t => θ ((1 + t) / 2)) (by fun_prop) (fun t ht => by
      rw [hl, Path.extend_trans_of_half_le _ _ (by linarith [ht.1])]
      congr 2; ring)]
  norm_num

/-- The turn of a path run backwards. -/
theorem pathTurn_symm {X : Type*} [TopologicalSpace X] {f : X → AddCircle (1 : ℝ)}
    (hf : Continuous f) {a b : X} (p : Path a b) :
    pathTurn (fun t => f (p.symm.extend t)) = -pathTurn fun t => f (p.extend t) := by
  have hc : Continuous fun t => f (p.extend t) := hf.comp (Path.continuous_extend _)
  obtain ⟨θ, hθ, hl⟩ := exists_addCircle_lift hc
  rw [pathTurn_eq hc hθ.continuousOn fun t _ => hl t,
    pathTurn_eq (g := fun t => f (p.symm.extend t)) (hf.comp (Path.continuous_extend _))
      (θ := fun t => θ (1 - t)) (by fun_prop) (fun t _ => by rw [hl, Path.extend_symm_apply])]
  norm_num

/-- The linking with a curve is the turn of its solid angle along a loop. -/
theorem linkingWith_homologyClass {γ : ℝ → E3} (hγ : ContDiff ℝ 1 γ)
    (hγp : Function.Periodic γ 1) {X : Type*} [TopologicalSpace X] (f : C(X, E3))
    (hf : ∀ y s, γ s ≠ f y) {x : X} (p : Path x x) :
    (linkingWith hγ hγp f hf x
        (abelianizedClass (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))) : ℝ) =
      pathTurn fun t => solidAngle γ (f (p.extend t)) := by
  set c := angleAlong hγ hγp f hf with hc
  set e : ((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' {c x} :=
    ⟨_, (QuotientAddGroup.mk_surjective _).choose_spec⟩
  have hcont : Continuous fun t => c (p.extend t) := c.continuous.comp (Path.continuous_extend _)
  obtain ⟨θ, hθ, hl⟩ := exists_addCircle_lift hcont
  have h0 : ((θ 0 : ℝ) : AddCircle (1 : ℝ)) = c x := by rw [hl, Path.extend_zero]
  let Θ : C(unitInterval, ℝ) := ⟨fun t => θ t + ((e : ℝ) - θ 0), by fun_prop⟩
  have hΘ : ∀ t, ((Θ t : ℝ) : AddCircle (1 : ℝ)) = (p.map c.continuous) t := fun t => by
    show ((θ t + ((e : ℝ) - θ 0) : ℝ) : AddCircle (1 : ℝ)) = c (p t)
    rw [AddCircle.coe_add, AddCircle.coe_sub, h0, hl, show ((e : ℝ) : AddCircle (1 : ℝ)) = c x
      from e.2, sub_self, add_zero, Path.extend_apply _ t.2]
  have hturn := turns_eq e (p.map c.continuous) Θ hΘ (by simp [Θ])
  rw [show (fun t => solidAngle γ (f (p.extend t))) = fun t => c (p.extend t) from rfl,
    pathTurn_eq hcont hθ.continuousOn fun t _ => hl t]
  have : Θ 1 - Θ 0 = θ 1 - θ 0 := by simp [Θ]; ring
  rw [← this, ← hturn]
  rfl

/-- The solid angle is continuous in a continuously differentiable family of loops. -/
theorem continuous_solidAngle_family {H : ℝ → ℝ → E3} {x : ℝ → E3}
    (hH : Continuous (Function.uncurry H)) (hH' : Continuous fun p : ℝ × ℝ => deriv (H p.1) p.2)
    (hd : ∀ u, ContDiff ℝ 1 (H u)) (hp : ∀ u, Function.Periodic (H u) 1) (hx : Continuous x)
    (hne : ∀ u s t, H u s ≠ x t) :
    Continuous (Function.uncurry fun u t => solidAngle (H u) (x t)) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨u₀, t₀⟩
  obtain ⟨ha, hpole⟩ := poleDirection_spec (hd u₀) (fun s => hne u₀ s t₀)
  set a := poleDirection (H u₀) (x t₀)
  have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 (u₀, t₀), ∀ s ∈ Icc (0 : ℝ) 1,
      ‖x p.2 - H p.1 s‖ + @inner ℝ _ _ a (x p.2 - H p.1 s) ≠ 0 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
    have hc : Continuous fun z : (ℝ × ℝ) × ℝ =>
        ‖x z.1.2 - H z.1.1 z.2‖ + @inner ℝ _ _ a (x z.1.2 - H z.1.1 z.2) := by
      have h1 : Continuous fun z : (ℝ × ℝ) × ℝ => H z.1.1 z.2 :=
        hH.comp (by fun_prop : Continuous fun z : (ℝ × ℝ) × ℝ => (z.1.1, z.2))
      fun_prop
    exact (hc.continuousAt (x := ((u₀, t₀), s))).eventually_ne (hpole s)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hpole' : ∀ p ∈ Metric.ball (u₀, t₀) ε, IsPole (H p.1) (fun _ => x p.2) a 0 :=
      fun p hp' s => by
    obtain ⟨s', hs', he⟩ := (hp p.1).exists_mem_Ico₀ one_pos s
    rw [he]
    exact hball p hp' s' (Ico_subset_Icc_self hs')
  have hc : Continuous fun p : Metric.ball (u₀, t₀) ε => potential (H p.1.1) a (x p.1.2) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : Metric.ball (u₀, t₀) ε) s =>
        polePotential a (x p.1.2 - H p.1.1 s) (deriv (H p.1.1) s)) ?_ 0 1
    simp only [Function.uncurry_def, polePotential, triple_def]
    have h1 : Continuous fun z : Metric.ball (u₀, t₀) ε × ℝ => H z.1.1.1 z.2 :=
      hH.comp (by fun_prop : Continuous fun z : Metric.ball (u₀, t₀) ε × ℝ => (z.1.1.1, z.2))
    have h2 : Continuous fun z : Metric.ball (u₀, t₀) ε × ℝ => deriv (H z.1.1.1) z.2 :=
      hH'.comp (by fun_prop : Continuous fun z : Metric.ball (u₀, t₀) ε × ℝ => (z.1.1.1, z.2))
    refine Continuous.div (by fun_prop) (by fun_prop) fun z => ?_
    exact mul_ne_zero (norm_ne_zero_iff.2 (sub_ne_zero.2 (hne _ _ _).symm))
      (hpole' _ z.1.2 z.2)
  have hon : ContinuousOn (fun p : ℝ × ℝ => ((potential (H p.1) a (x p.2) / (4 * π) : ℝ) :
      AddCircle (1 : ℝ))) (Metric.ball (u₀, t₀) ε) :=
    continuousOn_iff_continuous_domRestrict.2
      ((AddCircle.continuous_mk' 1).comp (hc.div_const _))
  refine (hon.continuousAt (Metric.ball_mem_nhds _ hε)).congr ?_
  filter_upwards [Metric.ball_mem_nhds _ hε] with p hp'
  exact (solidAngle_eq (hd p.1) (hp p.1) (fun s => hne _ s _) ha (hpole' p hp')).symm

/-- A linear form in the segments of a dual cycle sees the boundary of each dual square. -/
theorem dualCycle_sum (k : Edge →₀ ℤ) (T : Edge → ℝ) :
    ((dualCycle k).sum fun s n => (n : ℝ) * T s) =
      k.sum fun e n => (n : ℝ) * (T (dualSides e 0) + T (dualSides e 1) - T (dualSides e 2) -
        T (dualSides e 3)) := by
  let Φ : (Edge →₀ ℤ) →ₗ[ℤ] ℝ := Finsupp.lsum ℕ fun s => LinearMap.toSpanSingleton ℤ ℝ (T s)
  have hΦ : ∀ N : Edge →₀ ℤ, Φ N = N.sum fun s n => n • T s := fun N => rfl
  have h1 : ∀ s : Edge, Φ (Finsupp.single s 1) = T s := fun s => by
    rw [hΦ, Finsupp.sum_single_index (by exact zero_smul ℤ _), one_smul]
  simp only [← zsmul_eq_mul]
  rw [← hΦ, dualCycle, map_finsuppSum]
  refine Finsupp.sum_congr fun e _ => ?_
  simp only [map_smul, dualBoundary, map_sub, map_add, h1]
  rfl

/-- Neighbouring points of the grid are within twice the mesh of each other. -/
theorem dist_gridPoint_step_le {h : ℝ} (hh : 0 < h) (v : Fin 3 → ℤ) (r : Fin 3) :
    dist (gridPoint h (v + step r)) (gridPoint h v) ≤ 2 * h := by
  rw [dist_eq_norm]
  refine norm_le_of_abs_le fun b => ?_
  rcases eq_or_ne b r with rfl | hb
  · simp [step, mul_add, abs_of_pos hh]
  · simp [step, Pi.single_eq_of_ne hb, hh.le]

/-- The far end of a dual segment, as a lattice point, is near every point of the segment. -/
theorem dist_gridPoint_dualSeg_le {h : ℝ} (hh : 0 < h) {c : Fin 3 → ℤ} {b : Fin 3} {y : E3}
    (hy : y ∈ segment ℝ (dualPoint h c) (dualPoint h (c + step b))) :
    dist (gridPoint h (c + step b)) y ≤ 4 * h := by
  rw [dist_eq_norm]
  refine (norm_le_of_abs_le (r := 2 * h) fun a => ?_).trans (by linarith)
  rcases eq_or_ne a b with rfl | ha
  · obtain ⟨l, u⟩ := dualSeg_coord_self hh hy
    simp [step, abs_le]
    constructor <;> nlinarith
  · have := dualSeg_coord hy ha
    simp [step, Pi.single_eq_of_ne ha, this, abs_le]
    constructor <;> nlinarith

/-- A curve stays close to itself for short times, uniformly. -/
theorem exists_uniform_dist_lt {γ : ℝ → E3} (hγ : Continuous γ) (hγp : Function.Periodic γ 1)
    {h : ℝ} (hh : 0 < h) :
    ∃ δ > 0, ∀ t t' : ℝ, |t' - t| ≤ δ → dist (γ t') (γ t) < h := by
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := (-1 : ℝ)) (b := 2)).uniformContinuousOn_of_continuous
      hγ.continuousOn) h hh
  refine ⟨min (δ / 2) 1, lt_min (by linarith) one_pos, fun t t' ht => ?_⟩
  have e : ∀ x, γ (x - ⌊t⌋) = γ x := fun x => by simpa using hγp.sub_int_mul_eq (n := ⌊t⌋) (x := x)
  have a1 := abs_le.1 (ht.trans (min_le_left _ _))
  have a2 := abs_le.1 (ht.trans (min_le_right _ _))
  have f1 := Int.floor_le t
  have f2 := Int.lt_floor_add_one t
  rw [← e t', ← e t]
  refine hu _ ⟨by linarith, by linarith⟩ _ ⟨by linarith, by linarith⟩ ?_
  rw [Real.dist_eq, show t' - ⌊t⌋ - (t - ⌊t⌋) = t' - t by ring, abs_lt]
  constructor <;> linarith

/-- The grid walk that follows a sequence of lattice points, one coordinate at a time. -/
def gridWalk (base : ℤ → Fin 3 → ℤ) (n : ℤ) (b : Fin 3) : ℤ :=
  if ((b : ℕ) : ℤ) < n % 3 then base (n / 3 + 1) b else base (n / 3) b

/-- Consecutive points of a walk are equal or neighbours. -/
theorem gridWalk_succ {base : ℤ → Fin 3 → ℤ} (hbase : ∀ m b, |base (m + 1) b - base m b| ≤ 1)
    (n : ℤ) : ∃ r, gridWalk base (n + 1) = gridWalk base n ∨
      gridWalk base (n + 1) = gridWalk base n + step r ∨
      gridWalk base n = gridWalk base (n + 1) + step r := by
  have h0 : 0 ≤ n % 3 ∧ n % 3 < 3 := ⟨Int.emod_nonneg _ (by norm_num),
    Int.emod_lt_of_pos _ (by norm_num)⟩
  refine ⟨⟨(n % 3).toNat, by omega⟩, ?_⟩
  set r : Fin 3 := ⟨(n % 3).toNat, by omega⟩ with hr
  have hrv : ((r : ℕ) : ℤ) = n % 3 := by simp [hr]; omega
  have key : ∀ b, b ≠ r → gridWalk base (n + 1) b = gridWalk base n b := by
    intro b hb
    have hb' : ((b : ℕ) : ℤ) ≠ n % 3 := fun e => hb (Fin.ext (by omega))
    have := b.2
    unfold gridWalk
    rcases (show n % 3 = 2 ∨ n % 3 < 2 by omega) with e | e
    · rw [if_neg (by omega), if_pos (by omega), show (n + 1) / 3 = n / 3 + 1 by omega]
    · rw [show (n + 1) / 3 = n / 3 by omega]
      split_ifs <;> first | rfl | omega
  have kr : gridWalk base (n + 1) r = base (n / 3 + 1) r ∧ gridWalk base n r = base (n / 3) r := by
    unfold gridWalk
    rw [if_neg (by omega : ¬((r : ℕ) : ℤ) < n % 3)]
    rcases (show n % 3 = 2 ∨ n % 3 < 2 by omega) with e | e
    · rw [if_neg (by omega), show (n + 1) / 3 = n / 3 + 1 by omega]; exact ⟨rfl, rfl⟩
    · rw [if_pos (by omega), show (n + 1) / 3 = n / 3 by omega]; exact ⟨rfl, rfl⟩
  have hd := abs_le.1 (hbase (n / 3) r)
  rcases (show base (n / 3 + 1) r = base (n / 3) r ∨ base (n / 3 + 1) r = base (n / 3) r + 1 ∨
      base (n / 3) r = base (n / 3 + 1) r + 1 by omega) with e | e | e
  · left
    funext b
    rcases eq_or_ne b r with hb | hb
    · subst hb; rw [kr.1, kr.2, e]
    · exact key b hb
  · right; left
    funext b
    rcases eq_or_ne b r with hb | hb
    · subst hb; simp [kr.1, kr.2, e, step]
    · simp [key b hb, step, Pi.single_eq_of_ne hb]
  · right; right
    funext b
    rcases eq_or_ne b r with hb | hb
    · subst hb; simp [kr.1, kr.2, e, step]
    · simp [key b hb, step, Pi.single_eq_of_ne hb]

/-- Every loop follows a walk of the grid closely. -/
theorem exists_gridWalk {γ : ℝ → E3} (hγ : Continuous γ) (hγp : Function.Periodic γ 1)
    {h : ℝ} (hh : 0 < h) :
    ∃ (N : ℕ) (w : ℤ → Fin 3 → ℤ), 0 < N ∧ Function.Periodic w N ∧
      (∀ n, ∃ r, w (n + 1) = w n ∨ w (n + 1) = w n + step r ∨ w n = w (n + 1) + step r) ∧
      (∀ n, ∃ t, dist (gridPoint h (w n)) (γ t) ≤ 6 * h) ∧
      ∀ t, dist (polygon N (fun n => gridPoint h (w n)) t) (γ t) ≤ 6 * h := by
  obtain ⟨δ, hδ, hu⟩ := exists_uniform_dist_lt hγ hγp hh
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN0 : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hN0' : 0 < N := by exact_mod_cast hN0
  have hNd : 1 / (N : ℝ) ≤ δ := by
    rw [div_le_iff₀ hN0]; rw [div_lt_iff₀ hδ] at hN; linarith
  set base : ℤ → Fin 3 → ℤ := fun m b => ⌊γ (m / N) b / h⌋ with hbase
  have hco : ∀ (x y : E3) b, |x b - y b| ≤ dist x y := fun x y b => by
    rw [dist_eq_norm, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (x - y) b
  have hstep : ∀ m b, |base (m + 1) b - base m b| ≤ 1 := fun m b => by
    have h1 : |γ ((m + 1 : ℤ) / N) b - γ (m / N) b| < h :=
      lt_of_le_of_lt (hco _ _ b) (hu _ _ (by
        rw [← sub_div]; push_cast; rw [add_sub_cancel_left, abs_of_pos (by positivity)]
        exact hNd))
    obtain ⟨l, u⟩ := abs_lt.1 h1
    simp only [hbase]
    have f1 := Int.floor_le (γ (m / N) b / h)
    have f2 := Int.lt_floor_add_one (γ (m / N) b / h)
    have f3 := Int.floor_le (γ ((m + 1 : ℤ) / N) b / h)
    have f4 := Int.lt_floor_add_one (γ ((m + 1 : ℤ) / N) b / h)
    have d1 : γ ((m + 1 : ℤ) / N) b / h < γ (m / N) b / h + 1 := by
      rw [div_add_one hh.ne', div_lt_div_iff_of_pos_right hh]; linarith
    have d2 : γ (m / N) b / h < γ ((m + 1 : ℤ) / N) b / h + 1 := by
      rw [div_add_one hh.ne', div_lt_div_iff_of_pos_right hh]; linarith
    rw [abs_le]
    constructor
    · have : ((⌊γ (m / N) b / h⌋ : ℤ) : ℝ) < ((⌊γ ((m + 1 : ℤ) / N) b / h⌋ + 2 : ℤ) : ℝ) := by
        push_cast at *; linarith
      have := Int.cast_lt.1 this
      omega
    · have : ((⌊γ ((m + 1 : ℤ) / N) b / h⌋ : ℤ) : ℝ) < ((⌊γ (m / N) b / h⌋ + 2 : ℤ) : ℝ) := by
        push_cast at *; linarith
      have := Int.cast_lt.1 this
      omega
  have hnear : ∀ (m : ℤ) b, |h * base m b - γ (m / N) b| ≤ h := fun m b => by
    have f1 := Int.floor_le (γ (m / N) b / h)
    have f2 := Int.lt_floor_add_one (γ (m / N) b / h)
    rw [le_div_iff₀ hh] at f1
    rw [div_lt_iff₀ hh] at f2
    simp only [hbase]
    rw [abs_le]; constructor <;> nlinarith
  have hwalk : ∀ (n : ℤ) (m : ℤ) b, (n / 3 = m ∨ (n / 3 = m + 1 ∧ n % 3 = 0)) →
      |h * gridWalk base n b - γ (m / N) b| ≤ 2 * h := fun n m b hnm => by
    have h1 : |γ ((m + 1 : ℤ) / N) b - γ (m / N) b| ≤ h :=
      (lt_of_le_of_lt (hco _ _ b) (hu _ _ (by
        rw [← sub_div]; push_cast; rw [add_sub_cancel_left, abs_of_pos (by positivity)]
        exact hNd))).le
    have e : gridWalk base n b = base m b ∨ gridWalk base n b = base (m + 1) b := by
      unfold gridWalk
      rcases hnm with e | ⟨e, e0⟩
      · rw [e]; split_ifs <;> simp
      · rw [if_neg (by omega), e]; simp
    rcases e with e | e <;> rw [e]
    · linarith [hnear m b]
    · have := hnear (m + 1) b
      rw [abs_le] at *
      constructor <;> linarith
  refine ⟨3 * N, gridWalk base, by omega, fun n => ?_, gridWalk_succ hstep,
    fun n => ⟨(n / 3 : ℤ) / N, ?_⟩, fun t => ?_⟩
  · funext b
    have e1 : (n + (3 * N : ℕ)) / 3 = n / 3 + N := by omega
    have e2 : (n + (3 * N : ℕ)) % 3 = n % 3 := by omega
    have hb : ∀ m, base (m + N) b = base m b := fun m => by
      simp only [hbase]
      push_cast
      rw [add_div, div_self hN0.ne', hγp]
    unfold gridWalk
    rw [e1, e2, show n / 3 + (N : ℤ) + 1 = n / 3 + 1 + N by ring, hb, hb]
  · rw [dist_eq_norm]
    refine (norm_le_of_abs_le (r := 2 * h) fun b => ?_).trans (by linarith)
    simpa using hwalk n (n / 3) b (Or.inl rfl)
  · set M := ((3 * N : ℕ) : ℝ) * t with hM
    set n := ⌊M⌋ with hn
    set m := n / 3 with hm
    have ht : |t - m / N| ≤ δ := by
      refine le_trans ?_ hNd
      have f1 := Int.floor_le M
      have f2 := Int.lt_floor_add_one M
      rw [← hn, hM] at f1 f2
      have g1 : ((3 * m : ℤ) : ℝ) ≤ (n : ℤ) := by exact_mod_cast (by omega : 3 * m ≤ n)
      have g2 : ((n : ℤ) : ℝ) ≤ ((3 * m + 2 : ℤ) : ℝ) := by
        exact_mod_cast (by omega : n ≤ 3 * m + 2)
      push_cast at f1 f2 g1 g2
      rw [show t - (m : ℝ) / N = (t * N - m) / N by field_simp, abs_div, abs_of_pos hN0,
        div_le_div_iff_of_pos_right hN0, abs_le]
      constructor <;> linarith
    have hb : ∀ b, |polygon (3 * N) (fun n => gridPoint h (gridWalk base n)) t b - γ t b| ≤ 3 * h :=
      fun b => by
      have hseg := coord_mem_of_segment
        (polygon_mem (3 * N) (fun n => gridPoint h (gridWalk base n)) t) b
      simp only [← hM, ← hn, gridPoint_apply] at hseg
      obtain ⟨a1, a2⟩ := abs_le.1 (hwalk n m b (Or.inl hm.symm))
      obtain ⟨b1, b2⟩ := abs_le.1 (hwalk (n + 1) m b (by omega))
      obtain ⟨c1, c2⟩ := abs_lt.1 (lt_of_le_of_lt (hco _ _ b) (hu _ _ ht))
      rw [mem_uIcc] at hseg
      rw [abs_le]
      rcases hseg with ⟨l, u⟩ | ⟨l, u⟩ <;> constructor <;> linarith
    rw [dist_eq_norm]
    refine (norm_le_of_abs_le (r := 3 * h) fun b => ?_).trans (by linarith)
    simpa using hb b

/-! ### The class dual to a lifted grid function -/

variable {F : Set E3} {h : ℝ}

/-- A polygon of the grid misses the dual segments. -/
theorem polygon_ne_dualSeg (hh : 0 < h) {N : ℕ} {w : ℤ → Fin 3 → ℤ}
    (hstep : ∀ n, ∃ r, w (n + 1) = w n ∨ w (n + 1) = w n + step r ∨ w n = w (n + 1) + step r)
    {y : E3} {c : Fin 3 → ℤ} {b : Fin 3}
    (hy : y ∈ segment ℝ (dualPoint h c) (dualPoint h (c + step b))) (t : ℝ) :
    polygon N (fun n => gridPoint h (w n)) t ≠ y := by
  set p : ℤ → E3 := fun n => gridPoint h (w n) with hp
  have hgrid : ∃ v i, polygon N p t ∈ segment ℝ (gridPoint h v) (gridPoint h (v + step i)) := by
    have hm := polygon_mem N p t
    obtain ⟨r, e | e | e⟩ := hstep ⌊(N : ℝ) * t⌋
    · refine ⟨w ⌊(N : ℝ) * t⌋, r, ?_⟩
      simp only [hp, e, segment_same, mem_singleton_iff] at hm
      simp only [hp, hm]
      exact left_mem_segment ℝ _ _
    · exact ⟨_, r, by rw [← e]; exact hm⟩
    · refine ⟨w (⌊(N : ℝ) * t⌋ + 1), r, ?_⟩
      rw [← e, segment_symm]
      exact hm
  obtain ⟨v, i, hv⟩ := hgrid
  exact fun e => gridSeg_ne_dualSeg hh hv (e ▸ hy)

/-- The linking of the dual cycle with a grid polygon is the sum of the values of the chain on the
steps of the polygon, signed by their direction. -/
theorem sum_dualCycle_eq_sum (hh : 0 < h) (k : Edge →₀ ℤ) {N : ℕ} {w : ℤ → Fin 3 → ℤ}
    (hN : 0 < N) (hw : Function.Periodic w N) (f : ℤ → ℝ)
    (hf : ∀ n, ∃ r, (w (n + 1) = w n ∧ f n = 0) ∨
      (w (n + 1) = w n + step r ∧ f n = k (w n, r)) ∨
      (w n = w (n + 1) + step r ∧ f n = -k (w (n + 1), r))) :
    ((dualCycle k).sum fun s n => (n : ℝ) *
        segTurn (solidAngle (polygon N fun n => gridPoint h (w n))) (dualPoint h s.1)
          (dualPoint h (s.1 + step s.2))) = ∑ j ∈ Finset.range N, f j := by
  set p : ℤ → E3 := fun n => gridPoint h (w n) with hp
  set a := polygon N p with ha
  have hpp : Function.Periodic p N := fun n => by simp only [hp, hw n]
  have hdual : ∀ s t (c : Fin 3 → ℤ) (b : Fin 3),
      s ∈ segment ℝ (dualPoint h c) (dualPoint h (c + step b)) → a t ≠ s := fun s t c b hs =>
    polygon_ne_dualSeg hh (fun n => (hf n).imp fun r hr =>
      hr.imp And.left (Or.imp And.left And.left)) hs t
  have hd : ∀ e, AreDisjointLoops a (dualLoop h e) := fun e =>
    ⟨contDiff_polygon _ _, contDiff_dualLoop _ _, periodic_polygon hpp, periodic_dualLoop _ _,
      fun s t he => by
      obtain ⟨j, hj⟩ := dualLoop_mem h e t
      exact hdual _ s _ _ hj he⟩
  -- around each dual square the turns give the linking number
  have hside : ∀ e, segTurn (solidAngle a) (dualPoint h (dualSides e 0).1)
        (dualPoint h ((dualSides e 0).1 + step (dualSides e 0).2)) +
      segTurn (solidAngle a) (dualPoint h (dualSides e 1).1)
        (dualPoint h ((dualSides e 1).1 + step (dualSides e 1).2)) -
      segTurn (solidAngle a) (dualPoint h (dualSides e 2).1)
        (dualPoint h ((dualSides e 2).1 + step (dualSides e 2).2)) -
      segTurn (solidAngle a) (dualPoint h (dualSides e 3).1)
        (dualPoint h ((dualSides e 3).1 + step (dualSides e 3).2)) =
      linkingNumber (hd e) := by
    rintro ⟨v, i⟩
    obtain ⟨η, hη, hηl, hηd⟩ := exists_lift_solidAngle (hd (v, i))
    have hc : Continuous fun t => solidAngle a (dualLoop h (v, i) t) := by
      simp only [← hηl]; exact (AddCircle.continuous_mk' 1).comp hη
    have hsum := sum_segTurn_eq (f := solidAngle a) (by norm_num) hc hη hηl
    rw [hηd] at hsum
    have hsw : ∀ (c : Fin 3 → ℤ) b, segTurn (solidAngle a) (dualPoint h (c + step b))
        (dualPoint h c)
        = -segTurn (solidAngle a) (dualPoint h c) (dualPoint h (c + step b)) := fun c b =>
      segTurn_swap fun x hx => (continuousAt_solidAngle (contDiff_polygon _ _)
        (periodic_polygon hpp)
        fun t => hdual x t c b hx).continuousWithinAt
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsum
    simp [quadCorner] at hsum
    have w2 := hsw (v - step (i + 1)) (i + 1)
    have w3 := hsw (v - step (i + 1) - step (i + 2)) (i + 2)
    rw [sub_add_cancel] at w2
    rw [show v - step (i + 1) - step (i + 2) + step (i + 2) = v - step (i + 1) by abel] at w3
    rw [w2, w3] at hsum
    simp only [dualSides, Matrix.cons_val]
    rw [show v - step (i + 1) - step (i + 2) + step (i + 1) = v - step (i + 2) by abel,
      sub_add_cancel, sub_add_cancel,
      show v - step (i + 1) - step (i + 2) + step (i + 2) = v - step (i + 1) by abel]
    linarith
  rw [dualCycle_sum k fun s =>
    segTurn (solidAngle a) (dualPoint h s.1) (dualPoint h (s.1 + step s.2))]
  simp only [hside]
  -- each linking number is a sum of turns along the walk
  have hlink : ∀ e, (linkingNumber (hd e) : ℝ) =
      ∑ j ∈ Finset.range N, segTurn (solidAngle (dualLoop h e)) (p j) (p (j + 1)) := fun e => by
    rw [show linkingNumber (hd e) = linkingNumber (hd e).symm from linkingNumber_comm _]
    obtain ⟨η, hη, hηl, hηd⟩ := exists_lift_solidAngle (hd e).symm
    rw [← hηd]
    refine (sum_segTurn_eq hN ?_ hη hηl).symm
    simp only [← ha, ← hηl]; exact (AddCircle.continuous_mk' 1).comp hη
  simp only [hlink]
  -- the difference from the values of the chain is a gradient
  set G : Edge → ℝ := fun e' => k.sum fun e n =>
    (n : ℝ) * (gridTurn (solidAngle (dualLoop h e)) h e' - edgeCount e e') with hG
  obtain ⟨φ, hφ⟩ := exists_potential G fun v i => by
    have e : squareSum G v i (i + 1) = k.sum fun e n => (n : ℝ) *
        (squareSum (gridTurn (solidAngle (dualLoop h e)) h) v i (i + 1) -
          squareSum (edgeCount e) v i (i + 1)) := by
      simp only [squareSum, hG, Finsupp.sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e]
    simp [squareSum_gridTurn hh]
  have hcount : ∀ e' : Edge, (k.sum fun e n => (n : ℝ) * edgeCount e e') = k e' := fun e' => by
    rw [Finsupp.sum_eq_single e']
    · simp [edgeCount]
    · intro e _ hne; simp [edgeCount, Finsupp.single_eq_of_ne (Ne.symm hne)]
    · simp [edgeCount]
  have hkT : ∀ v i, (k.sum fun e n => (n : ℝ) * gridTurn (solidAngle (dualLoop h e)) h (v, i)) =
      φ (v + step i) - φ v + k (v, i) := fun v i => by
    rw [← hφ v i, hG, ← hcount (v, i), ← Finsupp.sum_add]
    exact Finsupp.sum_congr fun _ _ => by ring
  have hkey : ∀ n : ℤ, (k.sum fun e m => (m : ℝ) *
      segTurn (solidAngle (dualLoop h e)) (p n) (p (n + 1))) - f n =
        φ (w (n + 1)) - φ (w n) := fun n => by
    obtain ⟨r, ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩⟩ := hf n
    · simp [hp, e, he, segTurn_self, Finsupp.sum]
    · simp only [hp, e, he]
      change (k.sum fun e m => (m : ℝ) * gridTurn (solidAngle (dualLoop h e)) h (w n, r)) - _ = _
      rw [hkT]
      ring
    · have hsw : ∀ e', segTurn (solidAngle (dualLoop h e')) (p n) (p (n + 1)) =
          -gridTurn (solidAngle (dualLoop h e')) h (w (n + 1), r) := fun e' => by
        simp only [hp, gridTurn, e]
        exact segTurn_swap (continuousOn_solidAngle_dualLoop h e' fun x hx =>
          dualLoop_ne_gridSeg hh e' hx)
      have hk' := hkT (w (n + 1)) r
      simp only [hsw, he, mul_neg, Finsupp.sum] at hk' ⊢
      rw [Finset.sum_neg_distrib, hk', e]
      ring
  have hswap : (k.sum fun e m => (m : ℝ) * ∑ j ∈ Finset.range N,
      segTurn (solidAngle (dualLoop h e)) (p j) (p (j + 1))) =
      ∑ j ∈ Finset.range N, k.sum fun e m => (m : ℝ) *
        segTurn (solidAngle (dualLoop h e)) (p j) (p (j + 1)) := by
    simp only [Finsupp.sum, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hswap, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  simp only [hkey]
  have := Finset.sum_range_sub (fun j : ℕ => φ (w j)) N
  push_cast at this
  rw [this]
  have := hw 0
  simp only [zero_add] at this
  simp [this]

/-- The linking of the dual cycle with a grid polygon is the turn of the map along it. -/
theorem sum_dualCycle_eq (hh : 0 < h) {q : E3 → AddCircle (1 : ℝ)} {W : Set E3}
    (hq : ContinuousOn q W) (k : Edge →₀ ℤ) (A : (Fin 3 → ℤ) → ℝ)
    {N : ℕ} {w : ℤ → Fin 3 → ℤ} (hN : 0 < N) (hw : Function.Periodic w N)
    (hstep : ∀ n, ∃ r, w (n + 1) = w n ∨ w (n + 1) = w n + step r ∨ w n = w (n + 1) + step r)
    (hexact : ∀ n r, (k (w n, r) : ℝ) = gridTurn q h (w n, r) - (A (w n + step r) - A (w n)))
    (hseg : ∀ n r, segment ℝ (gridPoint h (w n)) (gridPoint h (w n + step r)) ⊆ W)
    {θ : ℝ → ℝ} (hθ : Continuous θ)
    (hl : ∀ t, (θ t : AddCircle (1 : ℝ)) = q (polygon N (fun n => gridPoint h (w n)) t)) :
    ((dualCycle k).sum fun s n => (n : ℝ) *
        segTurn (solidAngle (polygon N fun n => gridPoint h (w n))) (dualPoint h s.1)
          (dualPoint h (s.1 + step s.2))) = θ 1 - θ 0 := by
  set p : ℤ → E3 := fun n => gridPoint h (w n) with hp
  rw [sum_dualCycle_eq_sum hh k hN hw
    (fun n => segTurn q (p n) (p (n + 1)) - (A (w (n + 1)) - A (w n))) fun n => ?_]
  · rw [Finset.sum_sub_distrib,
      sum_segTurn_eq hN (((AddCircle.continuous_mk' 1).comp hθ).congr hl) hθ hl]
    have := Finset.sum_range_sub (fun j : ℕ => A (w j)) N
    push_cast at this
    rw [this]
    have := hw 0
    simp only [zero_add] at this
    simp [this]
  · obtain ⟨r, e | e | e⟩ := hstep n
    · exact ⟨r, Or.inl ⟨e, by simp [hp, e, segTurn_self]⟩⟩
    · refine ⟨r, Or.inr (Or.inl ⟨e, ?_⟩)⟩
      rw [hexact n r]
      simp only [hp, e]
      rfl
    · refine ⟨r, Or.inr (Or.inr ⟨e, ?_⟩)⟩
      rw [hexact (n + 1) r]
      simp only [hp, e, gridTurn]
      rw [segTurn_swap (hq.mono (hseg (n + 1) r))]
      ring

end GridPolygon

/-- A curve in a set misses the points outside it. -/
theorem ne_of_mem_of_mem_compl {F : Set (EuclideanSpace ℝ (Fin 3))}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγF : ∀ s, γ s ∈ F) (y : ↥Fᶜ) (s : ℝ) :
    γ s ≠ (y : EuclideanSpace ℝ (Fin 3)) := fun e => y.2 (by
  show (y : EuclideanSpace ℝ (Fin 3)) ∈ F
  rw [← e]; exact hγF s)

open GridPolygon GridChains GaussIntegral in
/-- For a chain on the edges of a grid whose dual cycle is divisible by `m` near a compact set `F`,
some class of first homology of the complement links a loop in `F` modulo `m` as the dual cycle
links any loop off the dual grid that follows it closely. -/
theorem exists_class_dualCycle {F : Set (EuclideanSpace ℝ (Fin 3))}
    (hM : IsPathConnected Fᶜ) (x₀ : ↥Fᶜ) {h : ℝ} (hh : 0 < h) (k : Edge →₀ ℤ) (m : ℤ)
    (hfar : ∀ c b, ¬m ∣ dualCycle k (c, b) → ∀ x ∈ F,
      ∀ y ∈ segment ℝ (dualPoint h c) (dualPoint h (c + step b)), 16 * h ≤ dist y x) :
    ∃ z : AbelianizedFundamentalGroup ↥Fᶜ x₀, ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3))
      (hγ : ContDiff ℝ 1 γ)
      (hγp : Function.Periodic γ 1) (hγF : ∀ s, γ s ∈ F) (a : ℝ → EuclideanSpace ℝ (Fin 3)),
      ContDiff ℝ 1 a → Function.Periodic a 1 → (∀ t, dist (a t) (γ t) ≤ 6 * h) →
      (∀ c b, ∀ y ∈ segment ℝ (dualPoint h c) (dualPoint h (c + step b)), ∀ t, a t ≠ y) →
      ∀ K : ℤ, (dualCycle k).sum (fun s n => (n : ℝ) * segTurn (solidAngle a) (dualPoint h s.1)
          (dualPoint h (s.1 + step s.2))) = K →
        m ∣ linkingWith hγ hγp ⟨Subtype.val, continuous_subtype_val⟩
          (ne_of_mem_of_mem_compl hγF) x₀ z - K := by
  classical
  set D := dualCycle k with hD
  set S := D.support.filter fun s => ¬m ∣ D s with hS
  let Far : (Fin 3 → ℤ) → Prop := fun c => ∀ x ∈ F, 16 * h ≤ dist (dualPoint h c) x
  have hmem : ∀ c, Far c → dualPoint h c ∈ Fᶜ := fun c hc hcF => by
    have := hc _ hcF
    rw [dist_self] at this
    linarith
  have hS' : ∀ s ∈ S, Far s.1 ∧ Far (s.1 + step s.2) ∧
      segment ℝ (dualPoint h s.1) (dualPoint h (s.1 + step s.2)) ⊆ Fᶜ := by
    rintro ⟨c, b⟩ hs
    have hd := hfar c b (Finset.mem_filter.1 hs).2
    refine ⟨fun x hx => hd x hx _ (left_mem_segment ℝ _ _),
      fun x hx => hd x hx _ (right_mem_segment ℝ _ _), fun y hy hyF => ?_⟩
    have := hd y hyF y hy
    rw [dist_self] at this
    linarith
  have := isPathConnected_iff_pathConnectedSpace.1 hM
  let P : ∀ (c : Fin 3 → ℤ) (_ : dualPoint h c ∈ Fᶜ), Path x₀ (⟨dualPoint h c, ‹_›⟩ : ↥Fᶜ) :=
    fun c hc => PathConnectedSpace.somePath _ _
  let seg : ∀ s (hs : s ∈ S), Path (⟨dualPoint h s.1, hmem _ (hS' s hs).1⟩ : ↥Fᶜ)
      ⟨dualPoint h (s.1 + step s.2), hmem _ (hS' s hs).2.1⟩ := fun s hs =>
    { toFun := fun t => ⟨segPath (dualPoint h s.1) (dualPoint h (s.1 + step s.2)) t,
        (hS' s hs).2.2 (segPath_mem _ _ _)⟩
      continuous_toFun := ((continuous_segPath _ _).comp continuous_subtype_val).subtype_mk _
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp) }
  refine ⟨∑ s ∈ S.attach, D s.1 • abelianizedClass (FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk ((P _ (hmem _ (hS' s.1 s.2).1)).trans
      ((seg s.1 s.2).trans (P _ (hmem _ (hS' s.1 s.2).2.1)).symm)))), ?_⟩
  intro γ hγ hγp hγF a had hap haclose hane K hK
  let ι : C(↥Fᶜ, EuclideanSpace ℝ (Fin 3)) := ⟨Subtype.val, continuous_subtype_val⟩
  have hι : ∀ (y : ↥Fᶜ) s, γ s ≠ ι y := ne_of_mem_of_mem_compl hγF
  set g : ↥Fᶜ → AddCircle (1 : ℝ) := fun y => solidAngle γ (ι y) with hg
  have hgc : Continuous g := (angleAlong hγ hγp ι hι).continuous
  let U : (Fin 3 → ℤ) → ℝ := fun c => if hc : dualPoint h c ∈ Fᶜ then
    pathTurn (fun t => g ((P c hc).extend t)) else 0
  set T : (ℝ → EuclideanSpace ℝ (Fin 3)) → Edge → ℝ := fun a s =>
    segTurn (solidAngle a) (dualPoint h s.1) (dualPoint h (s.1 + step s.2)) with hT
  -- the deformation of the loop
  set cl := fun u : ℝ => max 0 (min 1 u) with hcl
  set H := fun u s => γ s + cl u • (a s - γ s) with hH
  have hHd : ∀ u, ContDiff ℝ 1 (H u) := fun u => hγ.add ((had.sub hγ).const_smul (cl u))
  have hHp : ∀ u, Function.Periodic (H u) 1 := fun u s => by simp [hH, hγp s, hap s]
  have hHclose : ∀ u s, dist (H u s) (γ s) ≤ 6 * h := fun u s => by
    rw [dist_eq_norm, show H u s - γ s = cl u • (a s - γ s) by simp [hH], norm_smul,
      Real.norm_eq_abs,
      abs_of_nonneg (le_max_left _ _), ← dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg (max_le zero_le_one (min_le_left _ _))).trans
      (haclose s)
  have hHc : Continuous (Function.uncurry H) := by
    have h1 := hγ.continuous
    have h2 := had.continuous
    simp only [hH, hcl, Function.uncurry_def]; fun_prop
  have hH' : Continuous fun p : ℝ × ℝ => deriv (H p.1) p.2 := by
    have e : ∀ u s, deriv (H u) s = deriv γ s + cl u • (deriv a s - deriv γ s) := fun u s =>
      ((hγ.differentiable one_ne_zero s).hasDerivAt.add
        (((had.differentiable one_ne_zero s).hasDerivAt.sub
          (hγ.differentiable one_ne_zero s).hasDerivAt).const_smul (cl u))).deriv
    have h1 := hγ.continuous_deriv le_rfl
    have h2 := had.continuous_deriv le_rfl
    simp only [e, hcl]; fun_prop
  have hH0 : H 0 = γ := funext fun s => by simp [hH, hcl]
  have hH1 : H 1 = a := funext fun s => by simp [hH, hcl]
  have hne : ∀ s ∈ S, ∀ u t y,
      y ∈ segment ℝ (dualPoint h s.1) (dualPoint h (s.1 + step s.2)) → H u t ≠ y :=
    fun s hs u t y hy e => by
      have := hfar s.1 s.2 (Finset.mem_filter.1 hs).2 (γ t) (hγF t) y hy
      linarith [hHclose u t, e ▸ this]
  -- lifts of the solid angles at the dual points, along the deformation and at its end
  have hθ : ∀ c, Far c → ∃ θ : ℝ → ℝ, Continuous θ ∧
      ∀ u, (θ u : AddCircle (1 : ℝ)) = solidAngle (H u) (dualPoint h c) := fun c hc => by
    have hF' : ∀ u s (_ : ℝ), H u s ≠ dualPoint h c := fun u s _ e => by
      have := hc (γ s) (hγF s)
      rw [← e] at this
      linarith [hHclose u s]
    have hcont := (continuous_solidAngle_family (x := fun _ => dualPoint h c) hHc hH' hHd hHp
      continuous_const hF').comp (by fun_prop : Continuous fun u : ℝ => (u, (0 : ℝ)))
    simp only [Function.comp_def, Function.uncurry_def] at hcont
    exact exists_addCircle_lift hcont
  choose θ hθc hθl using hθ
  obtain ⟨g₀, hg₀⟩ := QuotientAddGroup.mk_surjective (g x₀)
  have hU : ∀ c, dualPoint h c ∈ Fᶜ →
      ((U c + g₀ : ℝ) : AddCircle (1 : ℝ)) = solidAngle γ (dualPoint h c) := fun c hc => by
    simp only [U, dif_pos hc]
    rw [AddCircle.coe_add, coe_pathTurn (g := fun t => g ((P c hc).extend t))
      (hgc.comp (Path.continuous_extend _)), show ((g₀ : ℝ) : AddCircle (1 : ℝ)) = g x₀ from hg₀,
      Path.extend_one, Path.extend_zero, sub_add_cancel]
    rfl
  choose L hL using fun c =>
    QuotientAddGroup.mk_surjective (solidAngle a (dualPoint h c))
  let Λ : (Fin 3 → ℤ) → ℝ := fun c =>
    if hc : Far c then θ c hc 1 - θ c hc 0 + (U c + g₀) else L c
  have hΛ : ∀ c, (Λ c : AddCircle (1 : ℝ)) = solidAngle a (dualPoint h c) := fun c => by
    by_cases hc : Far c
    · simp only [Λ, dif_pos hc]
      rw [AddCircle.coe_add, AddCircle.coe_sub, hθl, hθl, hU c (hmem c hc), hH0, hH1,
        sub_add_cancel]
    · simp only [Λ, dif_neg hc]
      exact hL c
  have hint : ∀ s : Edge, ∃ n : ℤ, T a s - (Λ (s.1 + step s.2) - Λ s.1) = n := fun s => by
    have hcast : ((T a s - (Λ (s.1 + step s.2) - Λ s.1) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [AddCircle.coe_sub, AddCircle.coe_sub, hΛ, hΛ,
        show T a s = segTurn _ _ _ from rfl, coe_segTurn fun x hx =>
          (continuousAt_solidAngle had hap fun t => hane s.1 s.2 x hx t).continuousWithinAt,
        sub_self]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 hcast
    exact ⟨n, by simpa using hn.symm⟩
  choose N hN using hint
  have hsum : (∑ s ∈ D.support, D s * N s) = K := by
    have hends : (D.sum fun s n => (n : ℝ) * (Λ (s.1 + step s.2) - Λ s.1)) = 0 := by
      simpa [zsmul_eq_mul] using dualCycle_sum_ends k Λ
    have : ((∑ s ∈ D.support, D s * N s : ℤ) : ℝ) = K := by
      rw [← hK, ← sub_zero (D.sum fun s n => (n : ℝ) * segTurn (solidAngle a) (dualPoint h s.1)
        (dualPoint h (s.1 + step s.2))), ← hends, ← Finsupp.sum_sub, Finsupp.sum, Int.cast_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Int.cast_mul, ← hN, mul_sub]
    exact_mod_cast this
  have hval : ∀ s : {s // s ∈ S}, linkingWith hγ hγp ι hι x₀ (abelianizedClass
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((P _ (hmem _ (hS' s.1 s.2).1)).trans ((seg s.1 s.2).trans
          (P _ (hmem _ (hS' s.1 s.2).2.1)).symm))))) = N s.1 := by
    rintro ⟨s, hs⟩
    obtain ⟨hb, he, hsub⟩ := hS' s hs
    have hsegT : pathTurn (fun t => g ((seg s hs).extend t)) = T γ s := by
      refine pathTurn_congr (hgc.comp (Path.continuous_extend _))
        (continuous_comp_segPath ((fun x hx => (continuousAt_solidAngle hγ hγp fun t e =>
          hsub hx (by rw [← e]; exact hγF t)).continuousWithinAt))) fun t ht => ?_
      show g ((seg s hs).extend t) = _
      rw [Path.extend_apply _ ht]
      rfl
    -- along the deformation the turn differs from the change of the lifts by a fixed integer
    set Φ := fun u => T (H u) s - ((θ _ he u - θ _ he 0 + U (s.1 + step s.2)) -
      (θ _ hb u - θ _ hb 0 + U s.1)) with hΦ
    have hΦc : Continuous Φ := by
      have h1 : Continuous fun u => T (H u) s := continuous_pathTurn
        (continuous_solidAngle_family hHc hH' hHd hHp (continuous_segPath _ _)
          fun u t t' => hne s hs u t _ (segPath_mem _ _ _))
      have h2 := hθc _ hb
      have h3 := hθc _ he
      exact h1.sub ((((h3.sub continuous_const).add continuous_const).sub
        ((h2.sub continuous_const).add continuous_const)))
    have hΦint : ∀ u, ∃ n : ℤ, Φ u = n := fun u => by
      have hcast : ((Φ u : ℝ) : AddCircle (1 : ℝ)) = 0 := by
        have eb := hU _ (hmem _ hb)
        have ee := hU _ (hmem _ he)
        simp only [hΦ, AddCircle.coe_add, AddCircle.coe_sub] at eb ee ⊢
        rw [show T (H u) s = segTurn _ _ _ from rfl, coe_segTurn fun x hx =>
          (continuousAt_solidAngle (hHd u) (hHp u) fun t => hne s hs u t x hx).continuousWithinAt,
          hθl, hθl, hθl, hθl, hH0, ← eb, ← ee]
        abel
      obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 hcast
      exact ⟨n, by simpa using hn.symm⟩
    choose n hn using hΦint
    have hc : Continuous fun u => (n u : ℝ) := by simpa only [← hn] using hΦc
    have h01 : Φ 0 = Φ 1 := by
      rw [hn, hn, show n 0 = n 1 from PreconnectedSpace.constant inferInstance
        (Int.isClosedEmbedding_coe_real.continuous_iff.2 hc)]
    have h0 : Φ 0 = T γ s - (U (s.1 + step s.2) - U s.1) := by
      simp only [hΦ, hH0]; ring
    have h1 : Φ 1 = N s := by
      rw [← hN]
      simp only [hΦ, hH1, Λ, dif_pos hb, dif_pos he]
      ring
    refine Int.cast_injective (α := ℝ) ?_
    rw [linkingWith_homologyClass, pathTurn_trans hgc, pathTurn_trans hgc, pathTurn_symm hgc,
      hsegT, ← h1, ← h01, h0]
    simp only [U, dif_pos (hmem _ hb), dif_pos (hmem _ he)]
    ring
  have hlink : linkingWith hγ hγp ι hι x₀ (∑ s ∈ S.attach, D s.1 • abelianizedClass
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((P _ (hmem _ (hS' s.1 s.2).1)).trans ((seg s.1 s.2).trans
          (P _ (hmem _ (hS' s.1 s.2).2.1)).symm))))) = ∑ s ∈ S, D s * N s := by
    rw [map_sum]
    conv_rhs => rw [← Finset.sum_attach]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_zsmul, smul_eq_mul, hval]
  rw [hlink, ← hsum, ← Finset.sum_filter_add_sum_filter_not D.support (fun s => ¬m ∣ D s),
    sub_add_cancel_left, dvd_neg]
  exact Finset.dvd_sum fun s hs => dvd_mul_of_dvd_left (not_not.1 (Finset.mem_filter.1 hs).2) _

open GridPolygon GridChains GaussIntegral in
/-- **Duality by linking.** For a compact set `F` with path-connected complement and a map `f` of
`F` to `ℝ / ℤ`, a class in the first homology of the complement links each loop in `F` as often
as `f` winds along it. -/
theorem exists_linkingWith_eq {F : Set (EuclideanSpace ℝ (Fin 3))} (hF : IsCompact F)
    (hM : IsPathConnected Fᶜ) (x₀ : ↥Fᶜ) (f : C(↥F, AddCircle (1 : ℝ))) :
    ∃ z : AbelianizedFundamentalGroup ↥Fᶜ x₀, ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3))
      (hγ : ContDiff ℝ 1 γ)
      (hγp : Function.Periodic γ 1) (hγF : ∀ s, γ s ∈ F) (θ : ℝ → ℝ), Continuous θ →
      (∀ t, (θ t : AddCircle (1 : ℝ)) = f ⟨γ t, hγF t⟩) →
      (linkingWith hγ hγp ⟨Subtype.val, continuous_subtype_val⟩
        (ne_of_mem_of_mem_compl hγF) x₀ z : ℝ) =
          θ 1 - θ 0 := by
  classical
  obtain ⟨W, q, hWo, hFW, hq, hqf⟩ := exists_extension hF f
  obtain ⟨δ, hδ, hδW⟩ := hF.exists_cthickening_subset_open hWo hFW
  set h := δ / 80 with hh'
  have hh : 0 < h := by positivity
  have hball : ∀ x ∈ F, Metric.closedBall x (80 * h) ⊆ W := fun x hx y hy => hδW <| by
    rw [Metric.mem_cthickening_iff]
    refine le_trans (Metric.infEDist_le_edist_of_mem hx) ?_
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (le_trans hy (by linarith))
  have hA : ∀ v, ∃ a : ℝ, (a : AddCircle (1 : ℝ)) = q (gridPoint h v) := fun v =>
    QuotientAddGroup.mk_surjective _
  choose A hA using hA
  set near := fun v => ∃ x ∈ F, dist (gridPoint h v) x < 30 * h with hnear
  set k₀ : Edge → ℤ := fun e => if near e.1 then
    round (gridTurn q h e - (A (e.1 + step e.2) - A e.1)) else 0 with hk₀
  let k : Edge →₀ ℤ := Finsupp.ofSupportFinite k₀
    (((finite_near hF hh (30 * h)).prod finite_univ).subset fun e he =>
      ⟨by by_contra hn; exact he (by simp only [hk₀]; exact if_neg hn), mem_univ _⟩)
  have hsb := dist_gridPoint_step_le hh
  have hsegW : ∀ v, near v → ∀ r, segment ℝ (gridPoint h v) (gridPoint h (v + step r)) ⊆ W := by
    rintro v ⟨x, hx, hd⟩ r
    refine ((convex_closedBall x (80 * h)).segment_subset ?_ ?_).trans (hball x hx)
    · rw [Metric.mem_closedBall]; linarith
    · rw [Metric.mem_closedBall]
      linarith [dist_triangle (gridPoint h (v + step r)) (gridPoint h v) x, hsb v r]
  have hexact : ∀ v, near v → ∀ r,
      (k (v, r) : ℝ) = gridTurn q h (v, r) - (A (v + step r) - A v) := by
    intro v hv r
    have hmem : ((gridTurn q h (v, r) - (A (v + step r) - A v) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [AddCircle.coe_sub, AddCircle.coe_sub, hA, hA,
        show gridTurn q h (v, r) = segTurn q _ _ from rfl, coe_segTurn (hq.mono (hsegW v hv r)),
        sub_self]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 hmem
    rw [show k (v, r) = k₀ (v, r) from rfl]
    simp only [hk₀, if_pos hv, ← hn, zsmul_eq_mul, mul_one, round_intCast]
  have hfar : ∀ c b, dualCycle k (c, b) ≠ 0 → ∀ x ∈ F,
      ∀ y ∈ segment ℝ (dualPoint h c) (dualPoint h (c + step b)), 16 * h ≤ dist y x := by
    intro c b hne x hx y hy
    set v := c + step b with hv
    have hvy : dist (gridPoint h v) y ≤ 4 * h := dist_gridPoint_dualSeg_le hh hy
    by_contra hlt
    have hclose : dist (gridPoint h v) x < 20 * h := by
      linarith [dist_triangle (gridPoint h v) y x, not_le.1 hlt]
    refine hne ?_
    rw [dualCycle_apply, ← hv]
    set i := b + 1
    set j := b + 2
    have hvn : near v := ⟨x, hx, by linarith⟩
    have hvi : ∀ r, near (v + step r) := fun r => ⟨x, hx, by
      linarith [dist_triangle (gridPoint h (v + step r)) (gridPoint h v) x, hsb v r]⟩
    obtain ⟨η, hη, -, -⟩ := exists_lift_segTurn (convex_closedBall x (80 * h))
      ⟨x, Metric.mem_closedBall_self (by positivity)⟩ (hq.mono (hball x hx))
    have m : ∀ {u}, dist (gridPoint h u) x < 30 * h →
        gridPoint h u ∈ Metric.closedBall x (80 * h) := fun hu => by
      rw [Metric.mem_closedBall]; linarith
    have m0 := m (u := v) (by linarith)
    have m1 : ∀ r, gridPoint h (v + step r) ∈ Metric.closedBall x (80 * h) := fun r =>
      m (by linarith [dist_triangle (gridPoint h (v + step r)) (gridPoint h v) x, hsb v r])
    have m2 := m (u := v + step i + step j) (by
      linarith [dist_triangle (gridPoint h (v + step i + step j)) (gridPoint h (v + step i)) x,
        dist_triangle (gridPoint h (v + step i)) (gridPoint h v) x, hsb (v + step i) j, hsb v i])
    have : ((squareSum (⇑k) v i j : ℤ) : ℝ) = 0 := by
      simp only [squareSum, Int.cast_add, Int.cast_sub, hexact v hvn, hexact _ (hvi _), gridTurn]
      rw [show v + step j + step i = v + step i + step j by abel, hη _ m0 _ (m1 i),
        hη _ (m1 i) _ m2, hη _ (m1 j) _ m2, hη _ m0 _ (m1 j)]
      ring
    exact_mod_cast this
  obtain ⟨z, hz⟩ := exists_class_dualCycle hM x₀ hh k 0 fun c b hne =>
    hfar c b (by simpa using hne)
  refine ⟨z, fun γ hγ hγp hγF θ hθ hθl => ?_⟩
  obtain ⟨N, w, hN, hwp, hwstep, hwclose, hpclose⟩ := exists_gridWalk hγ.continuous hγp hh
  set a := polygon N (fun n => gridPoint h (w n)) with ha
  have hnearw : ∀ n, near (w n) := fun n => by
    obtain ⟨t, ht⟩ := hwclose n
    exact ⟨γ t, hγF t, by linarith⟩
  have haW : ∀ t, a t ∈ W := fun t => hball _ (hγF t) (by
    rw [Metric.mem_closedBall]; linarith [hpclose t])
  have hap : Function.Periodic a 1 := periodic_polygon fun n => by simp only [hwp n]
  have had : ContDiff ℝ 1 a := contDiff_polygon _ _
  have hqa : Continuous fun t => q (a t) := hq.comp_continuous had.continuous haW
  obtain ⟨η, hη, hηl⟩ := exists_addCircle_lift hqa
  obtain ⟨K, hK⟩ : ∃ K : ℤ, η 1 - η 0 = K := by
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1
      (show ((η 1 - η 0 : ℝ) : AddCircle (1 : ℝ)) = 0 by
        rw [AddCircle.coe_sub, hηl, hηl, show a 1 = a 0 by simpa using hap 0, sub_self])
    exact ⟨n, by simpa using hn.symm⟩
  have hlk := hz γ hγ hγp hγF a had hap hpclose
    (fun c b y hy => polygon_ne_dualSeg hh hwstep hy) K
    ((sum_dualCycle_eq hh hq k A hN hwp hwstep (fun n r => hexact _ (hnearw n) r)
      (fun n r => hsegW _ (hnearw n) r) hη hηl).trans hK)
  rw [zero_dvd_iff, sub_eq_zero] at hlk
  rw [hlk, ← hK]
  set cl := fun u : ℝ => max 0 (min 1 u) with hcl
  set H := fun u s => γ s + cl u • (a s - γ s) with hH
  refine (lift_sub_eq_of_homotopy (G := fun u t => q (H u t))
    (hq.comp_continuous (f := Function.uncurry H) ?_ fun p => hball _ (hγF p.2) ?_)
    ?_ hθ hη ?_ ?_).symm
  · have h1 := hγ.continuous
    have h2 := had.continuous
    simp only [hH, hcl, Function.uncurry_def]; fun_prop
  · rw [Metric.mem_closedBall, dist_eq_norm, Function.uncurry_def]
    dsimp only
    rw [show H p.1 p.2 - γ p.2 = cl p.1 • (a p.2 - γ p.2) by simp [hH], norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _), ← dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg (max_le zero_le_one (min_le_left _ _))).trans
      ((hpclose p.2).trans (by linarith))
  · intro u
    simp only [hH, show a 1 = a 0 by simpa using hap 0, show γ 1 = γ 0 by simpa using hγp 0]
  · intro t
    simp [hθl, hH, hcl, hqf _ (hγF t)]
  · intro t
    simp [hηl, hH, hcl]

end Canon
