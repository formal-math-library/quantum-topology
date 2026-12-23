import Canon.Topology.Knot.RibbonTangle.Core
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible

open Set Topology
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- Isotopy of ribbon tangles is reflexive: the constant isotopy, no renumbering and no
reparametrisation. -/
theorem isotopic_refl (T : RibbonTangle Lab) : T.Isotopic T := by
  refine ⟨rfl, rfl, Prod.snd, Equiv.refl _, Equiv.refl _, fun _ => Homeomorph.refl _,
    fun _ => Homeomorph.refl _, contDiff_snd,
    fun t => ⟨id, contDiff_id, fun p => rfl, fun p => rfl⟩, fun p => rfl,
    ⟨1, one_pos, fun _ _ _ => rfl⟩, fun c => ?_, fun b p => rfl, fun j p => rfl,
    fun j => ⟨fun z => rfl, ⟨ContinuousMap.fst, fun θ s => rfl, fun s => ?_⟩⟩⟩
  · cases c <;> rfl
  · exact (zero_add _).symm

/-- A continuous real function on a preconnected space whose values are integer multiples of
`2π` is constant. -/
theorem eq_of_forall_mem {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {D : X → ℝ} (hD : Continuous D) (hZ : ∀ x, ∃ n : ℤ, D x = n * (2 * Real.pi)) (x y : X) :
    D x = D y := by
  have hpi := Real.pi_pos
  have hS : IsPreconnected (range D) := isPreconnected_range hD
  have key : ∀ (x y : X) (m n : ℤ), D x = m * (2 * Real.pi) → D y = n * (2 * Real.pi) →
      m < n → False := by
    intro x y m n hm hn hmn
    have hmn' : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
    obtain ⟨z, hz⟩ := hS.Icc_subset (mem_range_self x) (mem_range_self y)
      (show (2 * m + 1) * Real.pi ∈ Icc (D x) (D y) from
        ⟨by rw [hm]; nlinarith, by rw [hn]; nlinarith⟩)
    obtain ⟨k, hk⟩ := hZ z
    have h1 : (2 * m + 1 : ℝ) = 2 * k := by
      have : (2 * m + 1) * Real.pi = (2 * k) * Real.pi := by rw [← hz, hk]; ring
      exact mul_right_cancel₀ hpi.ne' this
    have h2 : (2 * m + 1 : ℤ) = 2 * k := by exact_mod_cast h1
    omega
  obtain ⟨m, hm⟩ := hZ x
  obtain ⟨n, hn⟩ := hZ y
  rcases lt_trichotomy m n with h | rfl | h
  · exact (key x y m n hm hn h).elim
  · rw [hm, hn]
  · exact (key y x n m hn hm h).elim

/-- A continuous real function on a preconnected space whose values are integer multiples of
`2π`, and which takes the value `2π` somewhere, is `2π` everywhere. -/
theorem eq_two_pi_of_forall_mem {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {D : X → ℝ} (hD : Continuous D) (hZ : ∀ x, ∃ n : ℤ, D x = n * (2 * Real.pi)) {x₀ : X}
    (h₀ : D x₀ = 2 * Real.pi) (x : X) : D x = 2 * Real.pi :=
  (eq_of_forall_mem hD hZ x x₀).trans h₀

/-- An angle lift `Θ` of a self-map of the annulus that turns once over `[0, 2π]` at every level
turns once over every interval of length `2π`: `Θ (x + 2π, s) = Θ (x, s) + 2π`. -/
theorem lift_add_two_pi (ρ : Circle × I → Circle × I) (Θ : C(ℝ × I, ℝ))
    (hΘ : ∀ θ s, (ρ (Circle.exp θ, s)).1 = Circle.exp (Θ (θ, s)))
    (h2 : ∀ s, Θ (2 * Real.pi, s) = Θ (0, s) + 2 * Real.pi) (x : ℝ) (s : I) :
    Θ (x + 2 * Real.pi, s) = Θ (x, s) + 2 * Real.pi := by
  have hD : Continuous fun p : ℝ × I => Θ (p.1 + 2 * Real.pi, p.2) - Θ p := by fun_prop
  have hZ : ∀ p : ℝ × I, ∃ n : ℤ, Θ (p.1 + 2 * Real.pi, p.2) - Θ p = n * (2 * Real.pi) := by
    intro p
    have h := hΘ (p.1 + 2 * Real.pi) p.2
    rw [Circle.exp_add_two_pi, hΘ p.1 p.2] at h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h.symm
    exact ⟨m, by rw [hm]; ring⟩
  have h0 : Θ ((0 : ℝ) + 2 * Real.pi, s) - Θ (0, s) = 2 * Real.pi := by
    rw [zero_add, h2]; ring
  have := eq_two_pi_of_forall_mem hD hZ (x₀ := ((0 : ℝ), s)) h0 (x, s)
  linarith

/-- The same lift turns `n` times over every interval of length `2πn`, for every integer `n`. -/
theorem lift_add_int_mul (ρ : Circle × I → Circle × I) (Θ : C(ℝ × I, ℝ))
    (hΘ : ∀ θ s, (ρ (Circle.exp θ, s)).1 = Circle.exp (Θ (θ, s)))
    (h2 : ∀ s, Θ (2 * Real.pi, s) = Θ (0, s) + 2 * Real.pi) (x : ℝ) (s : I) (n : ℤ) :
    Θ (x + n * (2 * Real.pi), s) = Θ (x, s) + n * (2 * Real.pi) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h := lift_add_two_pi ρ Θ hΘ h2 (x + (k : ℝ) * (2 * Real.pi)) s
    push_cast at ih ⊢
    rw [ih] at h
    rw [show x + (k + 1) * (2 * Real.pi) = x + k * (2 * Real.pi) + 2 * Real.pi by ring, h]
    ring
  | pred k ih =>
    have h := lift_add_two_pi ρ Θ hΘ h2 (x + (-(k : ℝ) - 1) * (2 * Real.pi)) s
    rw [show x + (-(k : ℝ) - 1) * (2 * Real.pi) + 2 * Real.pi = x + -(k : ℝ) * (2 * Real.pi) by
      ring] at h
    push_cast at ih ⊢
    linarith

/-- A self-homeomorphism of the annulus that keeps the side `s = 0` and turns once there maps the
side circle onto itself: every `(z, 0)` is the image of some `(exp θ, 0)`. -/
theorem exists_side_preimage (ρ : Circle × I ≃ₜ Circle × I) (hside : ∀ z, (ρ (z, 0)).2 = 0)
    (Θ : C(ℝ × I, ℝ)) (hΘ : ∀ θ s, (ρ (Circle.exp θ, s)).1 = Circle.exp (Θ (θ, s)))
    (h2 : ∀ s, Θ (2 * Real.pi, s) = Θ (0, s) + 2 * Real.pi) (z : Circle) :
    ∃ θ : ℝ, ρ (Circle.exp θ, 0) = (z, 0) := by
  have hpi := Real.pi_pos
  obtain ⟨w, rfl⟩ := Circle.exp_surjective z
  set a := Θ (0, 0)
  set k := ⌊(w - a) / (2 * Real.pi)⌋
  have hk1 : (k : ℝ) ≤ (w - a) / (2 * Real.pi) := Int.floor_le _
  have hk2 : (w - a) / (2 * Real.pi) < k + 1 := Int.lt_floor_add_one _
  have h2pi : 0 < 2 * Real.pi := by linarith
  rw [le_div_iff₀ h2pi] at hk1
  rw [div_lt_iff₀ h2pi] at hk2
  have hc : ContinuousOn (fun θ : ℝ => Θ (θ, 0)) (Icc 0 (2 * Real.pi)) :=
    (by fun_prop : Continuous fun θ : ℝ => Θ (θ, 0)).continuousOn
  obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc h2pi.le hc
    (show w - k * (2 * Real.pi) ∈ Icc (Θ (0, 0)) (Θ (2 * Real.pi, 0)) from
      ⟨by linarith, by rw [h2]; linarith⟩)
  refine ⟨θ, Prod.ext ?_ (hside _)⟩
  rw [hΘ, show Θ (θ, 0) = w - k * (2 * Real.pi) from hθ]
  exact Circle.exp_eq_exp.2 ⟨-k, by push_cast; ring⟩

/-- The inverse of a self-homeomorphism of the annulus that keeps the side `s = 0` and turns once
keeps the side `s = 0` and turns once: its angle has a continuous lift (the lifting property of
the covering `Circle.exp` over the simply connected plane), and the lift turns once because,
on the side circle, it inverts the lift of the homeomorphism. -/
theorem symm_side_and_lift (ρ : Circle × I ≃ₜ Circle × I) (hside : ∀ z, (ρ (z, 0)).2 = 0)
    (Θ : C(ℝ × I, ℝ)) (hΘ : ∀ θ s, (ρ (Circle.exp θ, s)).1 = Circle.exp (Θ (θ, s)))
    (h2 : ∀ s, Θ (2 * Real.pi, s) = Θ (0, s) + 2 * Real.pi) :
    (∀ z, (ρ.symm (z, 0)).2 = 0) ∧ ∃ Θ' : C(ℝ × I, ℝ),
      (∀ θ s, (ρ.symm (Circle.exp θ, s)).1 = Circle.exp (Θ' (θ, s))) ∧
      ∀ s, Θ' (2 * Real.pi, s) = Θ' (0, s) + 2 * Real.pi := by
  have hpi := Real.pi_pos
  have hside' : ∀ z, (ρ.symm (z, 0)).2 = 0 := fun z => by
    obtain ⟨θ, hθ⟩ := exists_side_preimage ρ hside Θ hΘ h2 z
    rw [← hθ, Homeomorph.symm_apply_apply]
  refine ⟨hside', ?_⟩
  let f : C(ℝ × ℝ, Circle) :=
    ⟨fun q => (ρ.symm (Circle.exp q.1, projIcc 0 1 zero_le_one q.2)).1,
      continuous_fst.comp (ρ.symm.continuous.comp
        ((Circle.exp.continuous.comp continuous_fst).prodMk
          (continuous_projIcc.comp continuous_snd)))⟩
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (f (0, 0))
  obtain ⟨L, ⟨-, hL⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f (0, 0) e₀ he₀
  let Θ' : C(ℝ × I, ℝ) := ⟨fun p => L (p.1, (p.2 : ℝ)),
    L.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩
  have hΘ' : ∀ θ s, (ρ.symm (Circle.exp θ, s)).1 = Circle.exp (Θ' (θ, s)) := fun θ s => by
    have h := congrFun hL (θ, (s : ℝ))
    simp only [Function.comp_apply] at h
    show _ = Circle.exp (L (θ, (s : ℝ)))
    rw [h]
    show (ρ.symm (Circle.exp θ, s)).1 = (ρ.symm (Circle.exp θ, projIcc 0 1 zero_le_one s)).1
    rw [projIcc_val]
  refine ⟨Θ', hΘ', ?_⟩
  have hZ : ∀ s : I, ∃ n : ℤ, Θ' (2 * Real.pi, s) - Θ' (0, s) = n * (2 * Real.pi) := fun s => by
    have h := hΘ' (2 * Real.pi) s
    rw [Circle.exp_two_pi, ← Circle.exp_zero, hΘ'] at h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h.symm
    exact ⟨m, by rw [hm]; ring⟩
  have hback : ∀ θ : ℝ, Circle.exp (Θ (Θ' (θ, 0), 0)) = Circle.exp θ := fun θ => by
    have hs : ρ.symm (Circle.exp θ, 0) = (Circle.exp (Θ' (θ, 0)), 0) :=
      Prod.ext (hΘ' θ 0) (hside' _)
    have := congrArg (fun q => (ρ q).1) hs
    simp only [Homeomorph.apply_symm_apply] at this
    rw [← hΘ, ← this]
  have hh : ∀ θ : ℝ, ∃ n : ℤ, Θ (Θ' (θ, 0), 0) - θ = n * (2 * Real.pi) := fun θ => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hback θ)
    exact ⟨m, by rw [hm]; ring⟩
  have hhc : Continuous fun θ : ℝ => Θ (Θ' (θ, 0), 0) - θ := by fun_prop
  have hconst := eq_of_forall_mem hhc hh (2 * Real.pi) 0
  obtain ⟨d, hd⟩ := hZ 0
  have hL2 : Θ' (2 * Real.pi, 0) = Θ' (0, 0) + d * (2 * Real.pi) := by linarith
  simp only [hL2, lift_add_int_mul ρ Θ hΘ h2, sub_zero] at hconst
  have hd1 : (d : ℝ) * (2 * Real.pi) = 1 * (2 * Real.pi) := by linarith
  have hd1' : (d : ℝ) = 1 := mul_right_cancel₀ (by positivity) hd1
  have hd1'' : d = 1 := by exact_mod_cast hd1'
  intro s
  have := eq_two_pi_of_forall_mem (X := I) (D := fun s => Θ' (2 * Real.pi, s) - Θ' (0, s))
    (by fun_prop) hZ (x₀ := 0) (by rw [hd, hd1'']; simp) s
  linarith

/-- Isotopy of ribbon tangles is symmetric: the isotopy `t ↦ φ₁⁻¹ ∘ φ_{1-t}` runs from the
identity to `φ₁⁻¹`, with the inverse renumberings and the inverse reparametrisations. -/
theorem isotopic_symm {T T' : RibbonTangle Lab} (h : T.Isotopic T') : T'.Isotopic T := by
  obtain ⟨hs, ht, φ, eb, ea, ρb, ρa, hφ, hinv, h0, ⟨ε, hε, hfix⟩, hl, hb, ha, hρ⟩ := h
  obtain ⟨ψ₁, hψ₁, hψ₁1, hψ₁2⟩ := hinv 1
  refine ⟨hs.symm, ht.symm, fun p => ψ₁ (φ (1 - p.1, p.2)), eb.symm, ea.symm,
    fun b => (ρb (eb.symm b)).symm, fun j => (ρa (ea.symm j)).symm,
    hψ₁.comp (hφ.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)),
    fun t => ?_, fun p => ?_, ⟨ε, hε, fun t p hp => ?_⟩, fun c => ?_, fun b p => ?_,
    fun j p => ?_, fun j => ?_⟩
  · obtain ⟨ψ, hψ, hψ1, hψ2⟩ := hinv (1 - t)
    refine ⟨fun q => ψ (φ (1, q)), hψ.comp (hφ.comp (contDiff_const.prodMk contDiff_id)),
      fun p => ?_, fun q => ?_⟩
    · simp only [hψ₁2, hψ1]
    · simp only [hψ2, hψ₁1]
  · show ψ₁ (φ (1 - 0, p)) = p
    rw [sub_zero, hψ₁1]
  · show ψ₁ (φ (1 - t, p)) = p
    rw [hfix (1 - t) p hp]
    have := hψ₁1 p
    rwa [hfix 1 p hp] at this
  · have := hl (Sum.map eb.symm ea.symm c)
    rw [Sum.map_map, Equiv.self_comp_symm, Equiv.self_comp_symm, Sum.map_id_id] at this
    exact this.symm
  · show ψ₁ (φ (1 - 1, T'.toFun (.inl (b, p)))) = _
    rw [sub_self, h0]
    have := hb (eb.symm b) ((ρb (eb.symm b)).symm p)
    rw [Equiv.apply_symm_apply, Homeomorph.apply_symm_apply] at this
    rw [← this, hψ₁1]
  · show ψ₁ (φ (1 - 1, T'.toFun (.inr (j, p)))) = _
    rw [sub_self, h0]
    have := ha (ea.symm j) ((ρa (ea.symm j)).symm p)
    rw [Equiv.apply_symm_apply, Homeomorph.apply_symm_apply] at this
    rw [← this, hψ₁1]
  · obtain ⟨hside, Θ, hΘ, hΘ2⟩ := hρ (ea.symm j)
    exact symm_side_and_lift (ρa (ea.symm j)) hside Θ hΘ hΘ2

/-- Isotopy of ribbon tangles is transitive: the isotopy `t ↦ φ'_t ∘ φ_t`, the composite
renumberings, and the composite reparametrisations; on an annulus the composite angle lift is
`(θ, s) ↦ Θ' (Θ (θ, s), s')` with `s'` the side coordinate of the first reparametrisation. -/
theorem isotopic_trans {T T' T'' : RibbonTangle Lab} (h : T.Isotopic T')
    (h' : T'.Isotopic T'') : T.Isotopic T'' := by
  obtain ⟨hs, ht, φ, eb, ea, ρb, ρa, hφ, hinv, h0, ⟨ε, hε, hfix⟩, hl, hb, ha, hρ⟩ := h
  obtain ⟨hs', ht', φ', eb', ea', ρb', ρa', hφ', hinv', h0', ⟨ε', hε', hfix'⟩, hl', hb', ha',
    hρ'⟩ := h'
  refine ⟨hs.trans hs', ht.trans ht', fun p => φ' (p.1, φ p), eb.trans eb', ea.trans ea',
    fun b => (ρb b).trans (ρb' (eb b)), fun j => (ρa j).trans (ρa' (ea j)),
    hφ'.comp (contDiff_fst.prodMk hφ), fun t => ?_, fun p => ?_, ⟨min ε ε', lt_min hε hε',
      fun t p hp => ?_⟩, fun c => ?_, fun b p => ?_, fun j p => ?_, fun j => ?_⟩
  · obtain ⟨ψ, hψ, hψ1, hψ2⟩ := hinv t
    obtain ⟨ψ', hψ', hψ1', hψ2'⟩ := hinv' t
    refine ⟨ψ ∘ ψ', hψ.comp hψ', fun p => ?_, fun p => ?_⟩
    · simp only [Function.comp_apply, hψ1', hψ1]
    · simp only [Function.comp_apply, hψ2, hψ2']
  · simp only [h0, h0']
  · have hp1 : p.2.2 < ε ∨ 1 - ε < p.2.2 := by
      rcases hp with hp | hp
      · exact Or.inl (lt_of_lt_of_le hp (min_le_left _ _))
      · exact Or.inr (lt_of_le_of_lt (by linarith [min_le_left ε ε']) hp)
    have hp2 : p.2.2 < ε' ∨ 1 - ε' < p.2.2 := by
      rcases hp with hp | hp
      · exact Or.inl (lt_of_lt_of_le hp (min_le_right _ _))
      · exact Or.inr (lt_of_le_of_lt (by linarith [min_le_right ε ε']) hp)
    simp only [hfix t p hp1, hfix' t p hp2]
  · rw [← hl c, ← hl' (Sum.map eb ea c), Sum.map_map]
    rfl
  · simp only [hb, hb']
    rfl
  · simp only [ha, ha']
    rfl
  · obtain ⟨hside, Θ, hΘ, hΘ2⟩ := hρ j
    obtain ⟨hside', Θ', hΘ', hΘ2'⟩ := hρ' (ea j)
    have hsplit : ∀ θ (s : I), ρa j (Circle.exp θ, s) =
        (Circle.exp (Θ (θ, s)), (ρa j (Circle.exp θ, s)).2) := fun θ s =>
      Prod.ext (hΘ θ s) rfl
    refine ⟨fun z => ?_, ⟨⟨fun p => Θ' (Θ p, (ρa j (Circle.exp p.1, p.2)).2), by
      fun_prop⟩, fun θ s => ?_, fun s => ?_⟩⟩
    · show (ρa' (ea j) (ρa j (z, 0))).2 = 0
      have : ρa j (z, 0) = ((ρa j (z, 0)).1, 0) := Prod.ext rfl (hside z)
      rw [this, hside']
    · show (ρa' (ea j) (ρa j (Circle.exp θ, s))).1 = _
      rw [hsplit θ s, hΘ']
      rfl
    · show Θ' (Θ (2 * Real.pi, s), (ρa j (Circle.exp (2 * Real.pi), s)).2) =
        Θ' (Θ (0, s), (ρa j (Circle.exp 0, s)).2) + 2 * Real.pi
      rw [hΘ2, Circle.exp_two_pi, ← Circle.exp_zero,
        lift_add_two_pi (ρa' (ea j)) Θ' hΘ' hΘ2']

/-- Isotopy of ribbon tangles is an equivalence relation. -/
theorem isotopic_equivalence : Equivalence (@RibbonTangle.Isotopic Lab) :=
  ⟨isotopic_refl, isotopic_symm, isotopic_trans⟩

end TangleStacking
