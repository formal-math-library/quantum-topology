import Canon.Models.TangleStacking.LevelCircle

open Set Topology RibbonTangle
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

variable {Lab : Type w}

/-- No continuous map of the circle into `ℝ` is injective. -/
theorem not_injective_circle_real {g : Circle → ℝ} (hg : Continuous g) :
    ¬ Function.Injective g := by
  intro hi
  set G : ℝ → ℝ := fun θ => g (Circle.exp θ) with hGdef
  have hG : Continuous G := hg.comp Circle.exp.continuous
  set D : ℝ → ℝ := fun θ => G θ - G (θ + Real.pi) with hDdef
  have hD : Continuous D := hG.sub (hG.comp (continuous_id.add continuous_const))
  have hDpi : D Real.pi = - D 0 := by
    simp only [hDdef, hGdef, zero_add, show Real.pi + Real.pi = 2 * Real.pi by ring,
      Circle.exp_two_pi, Circle.exp_zero]
    ring
  have hmem : (0 : ℝ) ∈ uIcc (D 0) (D Real.pi) := by
    rw [hDpi, mem_uIcc]
    rcases le_total 0 (D 0) with h | h
    · right
      constructor <;> linarith
    · left
      constructor <;> linarith
  obtain ⟨θ, -, hθ⟩ := intermediate_value_uIcc hD.continuousOn hmem
  have hθ' : g (Circle.exp θ) = g (Circle.exp (θ + Real.pi)) := by
    have : G θ - G (θ + Real.pi) = 0 := hθ
    simp only [hGdef] at this
    linarith
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hi hθ')
  have hpi := Real.pi_pos
  have h1 : (1 : ℝ) + 2 * m = 0 := by
    have : Real.pi * (1 + 2 * m) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact h
  have h2 : (1 : ℤ) + 2 * m = 0 := by exact_mod_cast h1
  omega

/-- An angle lift on an interval of length at most `1` is injective. -/
theorem exp_sub_injective {θ a a' : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (ha' : a' ∈ Icc (0 : ℝ) 1)
    (h : Circle.exp (θ - a) = Circle.exp (θ - a')) : a = a' := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have hpi := Real.two_le_pi
  have hlt : |(m : ℝ)| * (2 * Real.pi) < 1 * (2 * Real.pi) := by
    rw [← abs_of_pos (by linarith : (0 : ℝ) < 2 * Real.pi), ← abs_mul,
      abs_of_pos (by linarith : (0 : ℝ) < 2 * Real.pi)]
    rw [abs_lt]
    constructor <;> nlinarith [ha.1, ha.2, ha'.1, ha'.2]
  have h1 : |(m : ℝ)| < 1 := lt_of_mul_lt_mul_right hlt (by linarith)
  have h2 : |m| < 1 := by exact_mod_cast h1
  have h3 := abs_lt.mp h2
  have hm0 : m = 0 := by omega
  rw [hm0] at hm
  simp only [Int.cast_zero, zero_mul, add_zero] at hm
  linarith

/-- **No interior piece of an annulus on the level circle `s = 0`.** A point `(w, s)` of an
annulus of a factor `T₁` with `s > 0`, carried by `S`, is not a point of the level circle `s = 0`
of an annulus of `T`. -/
theorem not_level_zero_annulus {T T₁ : RibbonTangle Lab} {F : Set ((I → ℝ × ℝ × ℝ) × Lab)}
    (h : T.IsAssembledFrom F) {S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hSc : Continuous S)
    (hSi : Function.Injective S) (hF : flagMap S '' ⋃ c, T₁.flagsOf c ⊆ F)
    {j₁ : Fin T₁.annuli} {w : Circle} {s : I} (hs : 0 < (s : ℝ)) {j : Fin T.annuli}
    {z : Circle} (heq : S (T₁.toFun (.inr (j₁, w, s))) = T.toFun (.inr (j, z, 0))) : False := by
  obtain ⟨θ₀, hθ₀⟩ := Circle.exp_surjective w
  set pt : I × I → Circle × I := fun r => (Circle.exp (θ₀ - r.1), s * r.2) with hpt
  have key : ∀ r : I × I, ∃ w' : Circle,
      S (T₁.toFun (.inr (j₁, pt r))) = T.toFun (.inr (j, w', 0)) := by
    intro r
    have hr2 : ((s * r.2 : I) : ℝ) ≤ s := by
      rw [coe_mul_unit]
      nlinarith [r.2.2.1, r.2.2.2, s.2.1]
    set P := segPath ((s * r.2 : I) : ℝ) ((s * r.2 : I) : ℝ) s s
    let Θ : C(I, ℝ) := ⟨fun v => θ₀ - r.1 + (v : ℝ) * r.1, by fun_prop⟩
    have hΘ : Monotone Θ := fun v v' hvv' => by
      have : (v : ℝ) ≤ v' := hvv'
      show θ₀ - r.1 + (v : ℝ) * r.1 ≤ θ₀ - r.1 + (v' : ℝ) * r.1
      nlinarith [r.1.2.1]
    have hmem : (T₁.toFun ∘ fun u => Sum.inr (j₁, Circle.exp (Θ u), P.2 u),
        T₁.label (.inr j₁)) ∈ ⋃ c, T₁.flagsOf c :=
      mem_iUnion.2 ⟨.inr j₁, _, ⟨Θ, P.2, hΘ, segPath_monotone hr2, rfl⟩, rfl⟩
    obtain ⟨c, γ, hγ, hq⟩ := mem_iUnion.1 (h.1 (hF ⟨_, hmem, rfl⟩))
    have hfst := congrArg Prod.fst hq
    simp only [flagMap] at hfst
    have hP2 : ∀ x : I, P.2 x = projIcc 0 1 zero_le_one
        ((1 - (x : ℝ)) * ((s * r.2 : I) : ℝ) + (x : ℝ) * s) := fun x => rfl
    have hΘx : ∀ x : I, Θ x = θ₀ - r.1 + (x : ℝ) * r.1 := fun x => rfl
    have h1 := congrFun hfst 1
    have h0 := congrFun hfst 0
    simp only [Function.comp_apply, hP2, hΘx, Set.Icc.coe_one, Set.Icc.coe_zero, sub_self,
      zero_mul, one_mul, zero_add, sub_zero, add_zero, sub_add_cancel, projIcc_val] at h1 h0
    rw [hθ₀, heq] at h1
    have hγ1 := T.isEmbedding.injective h1
    have hc : c = .inr j := by
      rw [← compOf_of_mem_forwardPaths hγ 1, ← hγ1]
      rfl
    subst hc
    obtain ⟨θ, sv, -, hsv, rfl⟩ := hγ
    simp only [Sum.inr.injEq, Prod.mk.injEq] at hγ1
    have hsv0 : sv 0 = 0 := by
      have hle := hsv (show (0 : I) ≤ 1 from zero_le_one)
      rw [← hγ1.2.2] at hle
      exact le_antisymm hle (sv 0).2.1
    refine ⟨Circle.exp (θ 0), ?_⟩
    show S (T₁.toFun (Sum.inr (j₁, Circle.exp (θ₀ - r.1), s * r.2))) = _
    rw [h0]
    show T.toFun (Sum.inr (j, Circle.exp (θ 0), sv 0)) = _
    rw [hsv0]
  choose g hg using key
  have hcomp : Continuous fun r : I × I => T.toFun (.inr (j, g r, 0)) := by
    have : (fun r : I × I => T.toFun (.inr (j, g r, 0))) =
        fun r => S (T₁.toFun (.inr (j₁, pt r))) := funext fun r => (hg r).symm
    rw [this]
    refine hSc.comp (T₁.toFun.continuous.comp (continuous_inr.comp
      (continuous_const.prodMk ?_)))
    exact (Circle.exp.continuous.comp (continuous_const.sub
      (continuous_subtype_val.comp continuous_fst))).prodMk
      (continuous_const.mul continuous_snd)
  have hx : Continuous fun r : I × I =>
      (Sum.inr (j, g r, 0) : (Fin T.bands × I × I) ⊕ (Fin T.annuli × Circle × I)) :=
    T.isEmbedding.continuous_iff.2 hcomp
  have hgc : Continuous g := by
    have e : g = (Sum.elim (fun _ => (1 : Circle)) (fun y => y.2.1)) ∘ fun r : I × I =>
        (Sum.inr (j, g r, 0) : (Fin T.bands × I × I) ⊕ (Fin T.annuli × Circle × I)) := rfl
    rw [e]
    exact (continuous_const.sumElim (continuous_fst.comp continuous_snd)).comp hx
  have hgi : Function.Injective g := by
    intro r r' hrr
    have e : S (T₁.toFun (.inr (j₁, pt r))) = S (T₁.toFun (.inr (j₁, pt r'))) := by
      rw [hg r, hg r', hrr]
    have e' := T₁.isEmbedding.injective (hSi e)
    simp only [Sum.inr.injEq, Prod.mk.injEq, true_and, pt] at e'
    have e1 := exp_sub_injective r.1.2 r'.1.2 e'.1
    have e2 := congrArg Subtype.val e'.2
    simp only [coe_mul_unit] at e2
    exact Prod.ext (Subtype.ext e1) (Subtype.ext (mul_left_cancel₀ hs.ne' e2))
  exact not_injective_square_circle hgc hgi

/-- An angle lift on an interval of length at most `1`, read forward, is injective. -/
theorem exp_add_injective {θ a a' : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (ha' : a' ∈ Icc (0 : ℝ) 1)
    (h : Circle.exp (θ + a) = Circle.exp (θ + a')) : a = a' := by
  have hb : 1 - a ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have hb' : 1 - a' ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ha'.2], by linarith [ha'.1]⟩
  have e : Circle.exp ((θ + 1) - (1 - a)) = Circle.exp ((θ + 1) - (1 - a')) := by
    rw [show (θ + 1) - (1 - a) = θ + a by ring, show (θ + 1) - (1 - a') = θ + a' by ring]
    exact h
  have := exp_sub_injective hb hb' e
  linarith

/-- **No interior piece of an annulus on the level circle `s = 1`.** A point `(w, s)` of an
annulus of a factor `T₁` with `s < 1`, carried by `S`, is not a point of the level circle `s = 1`
of an annulus of `T`. -/
theorem not_level_one_annulus {T T₁ : RibbonTangle Lab} {F : Set ((I → ℝ × ℝ × ℝ) × Lab)}
    (h : T.IsAssembledFrom F) {S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hSc : Continuous S)
    (hSi : Function.Injective S) (hF : flagMap S '' ⋃ c, T₁.flagsOf c ⊆ F)
    {j₁ : Fin T₁.annuli} {w : Circle} {s : I} (hs : (s : ℝ) < 1) {j : Fin T.annuli}
    {z : Circle} (heq : S (T₁.toFun (.inr (j₁, w, s))) = T.toFun (.inr (j, z, 1))) : False := by
  obtain ⟨θ₀, hθ₀⟩ := Circle.exp_surjective w
  set pt : I × I → Circle × I := fun r => (Circle.exp (θ₀ + r.1), towardOne s r.2) with hpt
  have key : ∀ r : I × I, ∃ w' : Circle,
      S (T₁.toFun (.inr (j₁, pt r))) = T.toFun (.inr (j, w', 1)) := by
    intro r
    have hr2 : (s : ℝ) ≤ (towardOne s r.2 : ℝ) := by
      rw [coe_towardOne]
      nlinarith [r.2.2.1, r.2.2.2, s.2.2]
    set P := segPath s s ((towardOne s r.2 : I) : ℝ) ((towardOne s r.2 : I) : ℝ)
    let Θ : C(I, ℝ) := ⟨fun v => θ₀ + (v : ℝ) * r.1, by fun_prop⟩
    have hΘ : Monotone Θ := fun v v' hvv' => by
      have : (v : ℝ) ≤ v' := hvv'
      show θ₀ + (v : ℝ) * r.1 ≤ θ₀ + (v' : ℝ) * r.1
      nlinarith [r.1.2.1]
    have hmem : (T₁.toFun ∘ fun u => Sum.inr (j₁, Circle.exp (Θ u), P.2 u),
        T₁.label (.inr j₁)) ∈ ⋃ c, T₁.flagsOf c :=
      mem_iUnion.2 ⟨.inr j₁, _, ⟨Θ, P.2, hΘ, segPath_monotone hr2, rfl⟩, rfl⟩
    obtain ⟨c, γ, hγ, hq⟩ := mem_iUnion.1 (h.1 (hF ⟨_, hmem, rfl⟩))
    have hfst := congrArg Prod.fst hq
    simp only [flagMap] at hfst
    have hP2 : ∀ x : I, P.2 x = projIcc 0 1 zero_le_one
        ((1 - (x : ℝ)) * (s : ℝ) + (x : ℝ) * ((towardOne s r.2 : I) : ℝ)) := fun x => rfl
    have hΘx : ∀ x : I, Θ x = θ₀ + (x : ℝ) * r.1 := fun x => rfl
    have h1 := congrFun hfst 1
    have h0 := congrFun hfst 0
    simp only [Function.comp_apply, hP2, hΘx, Set.Icc.coe_one, Set.Icc.coe_zero, sub_self,
      zero_mul, one_mul, zero_add, sub_zero, add_zero, projIcc_val] at h1 h0
    rw [hθ₀, heq] at h0
    have hγ0 := T.isEmbedding.injective h0
    have hc : c = .inr j := by
      rw [← compOf_of_mem_forwardPaths hγ 0, ← hγ0]
      rfl
    subst hc
    obtain ⟨θ, sv, -, hsv, rfl⟩ := hγ
    simp only [Sum.inr.injEq, Prod.mk.injEq] at hγ0
    have hsv1 : sv 1 = 1 := by
      have hle := hsv (show (0 : I) ≤ 1 from zero_le_one)
      rw [← hγ0.2.2] at hle
      exact le_antisymm (sv 1).2.2 hle
    refine ⟨Circle.exp (θ 1), ?_⟩
    show S (T₁.toFun (Sum.inr (j₁, Circle.exp (θ₀ + r.1), towardOne s r.2))) = _
    rw [h1]
    show T.toFun (Sum.inr (j, Circle.exp (θ 1), sv 1)) = _
    rw [hsv1]
  choose g hg using key
  have hcomp : Continuous fun r : I × I => T.toFun (.inr (j, g r, 1)) := by
    have : (fun r : I × I => T.toFun (.inr (j, g r, 1))) =
        fun r => S (T₁.toFun (.inr (j₁, pt r))) := funext fun r => (hg r).symm
    rw [this]
    refine hSc.comp (T₁.toFun.continuous.comp (continuous_inr.comp
      (continuous_const.prodMk ?_)))
    exact (Circle.exp.continuous.comp (continuous_const.add
      (continuous_subtype_val.comp continuous_fst))).prodMk
      (continuous_projIcc.comp (continuous_const.add (continuous_const.mul
        (continuous_subtype_val.comp continuous_snd))))
  have hx : Continuous fun r : I × I =>
      (Sum.inr (j, g r, 1) : (Fin T.bands × I × I) ⊕ (Fin T.annuli × Circle × I)) :=
    T.isEmbedding.continuous_iff.2 hcomp
  have hgc : Continuous g := by
    have e : g = (Sum.elim (fun _ => (1 : Circle)) (fun y => y.2.1)) ∘ fun r : I × I =>
        (Sum.inr (j, g r, 1) : (Fin T.bands × I × I) ⊕ (Fin T.annuli × Circle × I)) := rfl
    rw [e]
    exact (continuous_const.sumElim (continuous_fst.comp continuous_snd)).comp hx
  have hgi : Function.Injective g := by
    intro r r' hrr
    have e : S (T₁.toFun (.inr (j₁, pt r))) = S (T₁.toFun (.inr (j₁, pt r'))) := by
      rw [hg r, hg r', hrr]
    have e' := T₁.isEmbedding.injective (hSi e)
    simp only [Sum.inr.injEq, Prod.mk.injEq, true_and, pt] at e'
    have e1 := exp_add_injective r.1.2 r'.1.2 e'.1
    have e2 := congrArg Subtype.val e'.2
    rw [coe_towardOne, coe_towardOne] at e2
    have hs' : (1 - (s : ℝ)) ≠ 0 := by linarith
    exact Prod.ext (Subtype.ext e1) (Subtype.ext (mul_left_cancel₀ hs' (by linarith)))
  exact not_injective_square_circle hgc hgi

end TangleStacking
