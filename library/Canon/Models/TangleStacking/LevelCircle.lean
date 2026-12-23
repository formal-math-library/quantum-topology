import Canon.Models.TangleStacking.NoSquareInCircle

open Set Topology RibbonTangle
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

variable {Lab : Type w}

/-- The forward path of a band from `(a₁, a₂)` to `(c₁, c₂)` (`a ≤ c`), along the segment. -/
def segPath (a₁ a₂ c₁ c₂ : ℝ) : C(I, I) × C(I, I) :=
  (⟨fun v => projIcc 0 1 zero_le_one ((1 - (v : ℝ)) * a₁ + (v : ℝ) * c₁), by fun_prop⟩,
    ⟨fun v => projIcc 0 1 zero_le_one ((1 - (v : ℝ)) * a₂ + (v : ℝ) * c₂), by fun_prop⟩)

/-- The segment path is monotone in each coordinate when it goes up. -/
theorem segPath_monotone {a c : ℝ} (h : a ≤ c) :
    Monotone fun v : I => projIcc (0 : ℝ) 1 zero_le_one ((1 - (v : ℝ)) * a + (v : ℝ) * c) := by
  intro v v' hvv'
  apply monotone_projIcc
  have : (v : ℝ) ≤ v' := hvv'
  nlinarith

/-- The product in `I` is the product of the real numbers. -/
theorem coe_mul_unit (x y : I) : ((x * y : I) : ℝ) = (x : ℝ) * y := rfl

/-- The value of `projIcc` at a point of `[0, 1]`. -/
theorem coe_projIcc_of_mem {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    ((projIcc 0 1 zero_le_one y : I) : ℝ) = y := by
  rw [projIcc_of_mem _ hy]

/-- **No interior piece of a band on the level circle `s = 0`.** A band point `(t, s)` of a
factor `T₁` with `t > 0` and `s > 0`, carried by `S`, is not a point of the level circle `s = 0`
of an annulus of `T`. -/
theorem not_level_zero {T T₁ : RibbonTangle Lab} {F : Set ((I → ℝ × ℝ × ℝ) × Lab)}
    (h : T.IsAssembledFrom F) {S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hSc : Continuous S)
    (hSi : Function.Injective S) (hF : flagMap S '' ⋃ c, T₁.flagsOf c ⊆ F)
    {b : Fin T₁.bands} {t s : I} (ht : 0 < (t : ℝ)) (hs : 0 < (s : ℝ)) {j : Fin T.annuli}
    {z : Circle} (heq : S (T₁.toFun (.inl (b, t, s))) = T.toFun (.inr (j, z, 0))) : False := by
  set pt : I × I → I × I := fun r => (t * r.1, s * r.2) with hpt
  have key : ∀ r : I × I, ∃ w : Circle,
      S (T₁.toFun (.inl (b, pt r))) = T.toFun (.inr (j, w, 0)) := by
    intro r
    have hr1 : ((t * r.1 : I) : ℝ) ≤ t := by
      rw [coe_mul_unit]
      nlinarith [r.1.2.1, r.1.2.2, t.2.1]
    have hr2 : ((s * r.2 : I) : ℝ) ≤ s := by
      rw [coe_mul_unit]
      nlinarith [r.2.2.1, r.2.2.2, s.2.1]
    set P := segPath ((t * r.1 : I) : ℝ) ((s * r.2 : I) : ℝ) t s
    have hmem : (T₁.toFun ∘ fun u => Sum.inl (b, P.1 u, P.2 u), T₁.label (.inl b)) ∈
        ⋃ c, T₁.flagsOf c :=
      mem_iUnion.2 ⟨.inl b, _, ⟨P.1, P.2, segPath_monotone hr1, segPath_monotone hr2, rfl⟩, rfl⟩
    obtain ⟨c, γ, hγ, hq⟩ := mem_iUnion.1 (h.1 (hF ⟨_, hmem, rfl⟩))
    have hfst := congrArg Prod.fst hq
    simp only [flagMap] at hfst
    have hP1 : ∀ x : I, P.1 x = projIcc 0 1 zero_le_one
        ((1 - (x : ℝ)) * ((t * r.1 : I) : ℝ) + (x : ℝ) * t) := fun x => rfl
    have hP2 : ∀ x : I, P.2 x = projIcc 0 1 zero_le_one
        ((1 - (x : ℝ)) * ((s * r.2 : I) : ℝ) + (x : ℝ) * s) := fun x => rfl
    have h1 := congrFun hfst 1
    have h0 := congrFun hfst 0
    simp only [Function.comp_apply, hP1, hP2, Set.Icc.coe_one, Set.Icc.coe_zero, sub_self,
      zero_mul, one_mul, zero_add, sub_zero, projIcc_val] at h1 h0
    rw [heq] at h1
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
    have hpr : pt r = (projIcc 0 1 zero_le_one (((t * r.1 : I) : ℝ) + 0),
        projIcc 0 1 zero_le_one (((s * r.2 : I) : ℝ) + 0)) := by
      simp only [add_zero, projIcc_val, pt]
    rw [hpr, h0]
    show T.toFun (Sum.inr (j, Circle.exp (θ 0), sv 0)) = _
    rw [hsv0]
  choose g hg using key
  have hcomp : Continuous fun r : I × I => T.toFun (.inr (j, g r, 0)) := by
    have : (fun r : I × I => T.toFun (.inr (j, g r, 0))) =
        fun r => S (T₁.toFun (.inl (b, pt r))) := funext fun r => (hg r).symm
    rw [this]
    refine hSc.comp (T₁.toFun.continuous.comp (continuous_inl.comp
      (continuous_const.prodMk ?_)))
    exact (continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd)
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
    have e : S (T₁.toFun (.inl (b, pt r))) = S (T₁.toFun (.inl (b, pt r'))) := by
      rw [hg r, hg r', hrr]
    have e' := T₁.isEmbedding.injective (hSi e)
    simp only [Sum.inl.injEq, Prod.mk.injEq, true_and, pt] at e'
    have e1 := congrArg Subtype.val e'.1
    have e2 := congrArg Subtype.val e'.2
    simp only [coe_mul_unit] at e1 e2
    exact Prod.ext (Subtype.ext (mul_left_cancel₀ ht.ne' e1))
      (Subtype.ext (mul_left_cancel₀ hs.ne' e2))
  exact not_injective_square_circle hgc hgi

/-- The point `a + (1 - a) r` of `[0, 1]`, for `a, r ∈ [0, 1]`. -/
def towardOne (a r : I) : I := projIcc 0 1 zero_le_one ((a : ℝ) + (1 - a) * r)

/-- `a + (1 - a) r` lies in `[0, 1]`. -/
theorem towardOne_mem (a r : I) : ((a : ℝ) + (1 - a) * r) ∈ Icc (0 : ℝ) 1 := by
  have ha := a.2
  have hr := r.2
  constructor <;> nlinarith [ha.1, ha.2, hr.1, hr.2]

/-- The value of `a + (1 - a) r`. -/
theorem coe_towardOne (a r : I) : (towardOne a r : ℝ) = (a : ℝ) + (1 - a) * r :=
  coe_projIcc_of_mem (towardOne_mem a r)

/-- **No interior piece of a band on the level circle `s = 1`.** A band point `(t, s)` of a
factor `T₁` with `t < 1` and `s < 1`, carried by `S`, is not a point of the level circle `s = 1`
of an annulus of `T`. -/
theorem not_level_one {T T₁ : RibbonTangle Lab} {F : Set ((I → ℝ × ℝ × ℝ) × Lab)}
    (h : T.IsAssembledFrom F) {S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hSc : Continuous S)
    (hSi : Function.Injective S) (hF : flagMap S '' ⋃ c, T₁.flagsOf c ⊆ F)
    {b : Fin T₁.bands} {t s : I} (ht : (t : ℝ) < 1) (hs : (s : ℝ) < 1) {j : Fin T.annuli}
    {z : Circle} (heq : S (T₁.toFun (.inl (b, t, s))) = T.toFun (.inr (j, z, 1))) : False := by
  set pt : I × I → I × I := fun r => (towardOne t r.1, towardOne s r.2) with hpt
  have key : ∀ r : I × I, ∃ w : Circle,
      S (T₁.toFun (.inl (b, pt r))) = T.toFun (.inr (j, w, 1)) := by
    intro r
    have hr1 : (t : ℝ) ≤ (pt r).1 := by
      show (t : ℝ) ≤ (towardOne t r.1 : ℝ)
      rw [coe_towardOne]
      nlinarith [r.1.2.1, r.1.2.2, t.2.2]
    have hr2 : (s : ℝ) ≤ (pt r).2 := by
      show (s : ℝ) ≤ (towardOne s r.2 : ℝ)
      rw [coe_towardOne]
      nlinarith [r.2.2.1, r.2.2.2, s.2.2]
    set P := segPath t s ((pt r).1 : ℝ) ((pt r).2 : ℝ)
    have hmem : (T₁.toFun ∘ fun u => Sum.inl (b, P.1 u, P.2 u), T₁.label (.inl b)) ∈
        ⋃ c, T₁.flagsOf c :=
      mem_iUnion.2 ⟨.inl b, _, ⟨P.1, P.2, segPath_monotone hr1, segPath_monotone hr2, rfl⟩, rfl⟩
    obtain ⟨c, γ, hγ, hq⟩ := mem_iUnion.1 (h.1 (hF ⟨_, hmem, rfl⟩))
    have hfst := congrArg Prod.fst hq
    simp only [flagMap] at hfst
    have hP1 : ∀ x : I, P.1 x = projIcc 0 1 zero_le_one
        ((1 - (x : ℝ)) * (t : ℝ) + (x : ℝ) * ((pt r).1 : ℝ)) := fun x => rfl
    have hP2 : ∀ x : I, P.2 x = projIcc 0 1 zero_le_one
        ((1 - (x : ℝ)) * (s : ℝ) + (x : ℝ) * ((pt r).2 : ℝ)) := fun x => rfl
    have h1 := congrFun hfst 1
    have h0 := congrFun hfst 0
    simp only [Function.comp_apply, hP1, hP2, Set.Icc.coe_one, Set.Icc.coe_zero, sub_self,
      zero_mul, one_mul, zero_add, sub_zero, add_zero, projIcc_val] at h1 h0
    rw [heq] at h0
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
    rw [h1]
    show T.toFun (Sum.inr (j, Circle.exp (θ 1), sv 1)) = _
    rw [hsv1]
  choose g hg using key
  have hcomp : Continuous fun r : I × I => T.toFun (.inr (j, g r, 1)) := by
    have : (fun r : I × I => T.toFun (.inr (j, g r, 1))) =
        fun r => S (T₁.toFun (.inl (b, pt r))) := funext fun r => (hg r).symm
    rw [this]
    refine hSc.comp (T₁.toFun.continuous.comp (continuous_inl.comp
      (continuous_const.prodMk ?_)))
    exact (continuous_projIcc.comp (continuous_const.add (continuous_const.mul
      (continuous_subtype_val.comp continuous_fst)))).prodMk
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
    have e : S (T₁.toFun (.inl (b, pt r))) = S (T₁.toFun (.inl (b, pt r'))) := by
      rw [hg r, hg r', hrr]
    have e' := T₁.isEmbedding.injective (hSi e)
    simp only [Sum.inl.injEq, Prod.mk.injEq, true_and, pt] at e'
    have e1 := congrArg Subtype.val e'.1
    have e2 := congrArg Subtype.val e'.2
    rw [coe_towardOne, coe_towardOne] at e1 e2
    have ht' : (1 - (t : ℝ)) ≠ 0 := by linarith
    have hs' : (1 - (s : ℝ)) ≠ 0 := by linarith
    exact Prod.ext (Subtype.ext (mul_left_cancel₀ ht' (by linarith)))
      (Subtype.ext (mul_left_cancel₀ hs' (by linarith)))
  exact not_injective_square_circle hgc hgi

end TangleStacking
