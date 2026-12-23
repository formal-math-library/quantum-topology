/-
Every closed orientable surface carries a class.
-/
import Canon.Lemmas.SingularHomology.GenusTwoClass
import Canon.Lemmas.Surface.StandardFan

/-!
# Classes carried by closed surfaces of every genus

The standard surface of genus `g` is made of four mirror images of the cell that is cut by
`Surface.StandardModel.fanTriangle` into `2 g + 1` triangles: two signs, that of `y` and that
of the sheet. The triangles with the product of their two signs form a cycle.

## Main results

* `AlgebraicTopology.exists_isSurfaceClass_standard`: the standard surface of genus `g` carries
  a class.
* `AlgebraicTopology.exists_isSurfaceClass_of_isOfType`: so does every subset of a space that is
  a closed surface of genus `g`.
-/

open Set Surface.StandardModel

noncomputable section

namespace AlgebraicTopology

namespace FanClass

variable {g : ℕ}

/-- The sign vector of a pair of signs, with no reflection of the first coordinate. -/
def signs (σ : ℤˣ × ℤˣ) : Fin 3 → ℤˣ := ![1, σ.1, σ.2]

/-- A triangle of the cell lifted to the upper sheet, moved by one along the axis so that all
its coordinates are non-negative. -/
def shiftedLift (g : ℕ) (j : Fin (2 * g + 1)) (t : stdSimplex ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(fanTriangle g j t).1 + 1, (fanTriangle g j t).2,
    Real.sqrt (profile g (fanTriangle g j t).1 (fanTriangle g j t).2)]

/-- The sides of the cell triangles in the coordinate planes. -/
def IsMirrorSide (g : ℕ) (j : Fin (2 * g + 1)) (c a : Fin 3) : Prop :=
  (c = 1 ∧ a = 2 ∧ Even (j : ℕ)) ∨
    (c = 2 ∧ ((a = 2 ∧ Odd (j : ℕ)) ∨ (a = 1 ∧ (j : ℕ) = 0) ∨ (a = 0 ∧ (j : ℕ) = 2 * g)))

theorem le_two_mul (j : Fin (2 * g + 1)) : (j : ℕ) ≤ 2 * g := Nat.lt_succ_iff.1 j.2

theorem shiftedLift_nonneg (j : Fin (2 * g + 1)) (t : stdSimplex ℝ (Fin 3)) (c : Fin 3) :
    0 ≤ shiftedLift g j t c := by
  obtain ⟨hy, hp⟩ := fanTriangle_mem (le_two_mul j) t
  fin_cases c
  · show 0 ≤ (fanTriangle g j t).1 + 1
    obtain ⟨hx, -, -⟩ := (profile_nonneg_iff_between hy).1 hp
    linarith [neg_abs_le (fanTriangle g j t).1, (sq_le_one_iff_abs_le_one _).1 hx]
  · exact hy
  · exact Real.sqrt_nonneg _

theorem fanTriangle_eq_of_shiftedLift_eq {j k : Fin (2 * g + 1)} {t t' : stdSimplex ℝ (Fin 3)}
    (h : shiftedLift g j t = shiftedLift g k t') :
    fanTriangle g j t = fanTriangle g k t' := by
  have h0 : (fanTriangle g j t).1 + 1 = (fanTriangle g k t').1 + 1 :=
    congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) h
  exact Prod.ext (add_right_cancel h0) (congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) h)

theorem injective_shiftedLift (j : Fin (2 * g + 1)) : Function.Injective (shiftedLift g j) :=
  fun _ _ h => fanTriangle_injective (le_two_mul j) (fanTriangle_eq_of_shiftedLift_eq h)

theorem stdFace_one_zero (y : stdSimplex ℝ (Fin 2)) :
    stdFace (n := 1) 0 y 1 = y 0 ∧ stdFace (n := 1) 0 y 2 = y 1 :=
  ⟨stdFace_apply_succAbove 0 y 0, stdFace_apply_succAbove 0 y 1⟩

theorem stdFace_one_one (y : stdSimplex ℝ (Fin 2)) :
    stdFace (n := 1) 1 y 0 = y 0 ∧ stdFace (n := 1) 1 y 2 = y 1 :=
  ⟨stdFace_apply_succAbove 1 y 0, stdFace_apply_succAbove 1 y 1⟩

theorem fanTriangle_stdFace (g j : ℕ) (y : stdSimplex ℝ (Fin 2)) :
    fanTriangle g j (stdFace 0 y) = fanTriangle g (j + 1) (stdFace 1 y) :=
  fanTriangle_side g j (stdFace_apply_self 0 y) (stdFace_apply_self 1 y)
    ((stdFace_one_zero y).1.trans (stdFace_one_one y).1.symm)
    ((stdFace_one_zero y).2.trans (stdFace_one_one y).2.symm)

theorem shiftedLift_meet (j k : Fin (2 * g + 1)) (hjk : j ≠ k) (t t' : stdSimplex ℝ (Fin 3))
    (h : shiftedLift g j t = shiftedLift g k t') :
    (∃ a b, a ≠ b ∧ t a = 0 ∧ t b = 0) ∨
      ∃ a b, (∀ y, shiftedLift g j (stdFace a y) = shiftedLift g k (stdFace b y)) ∧
        t a = 0 ∧ t' b = 0 := by
  have he := fanTriangle_eq_of_shiftedLift_eq h
  rcases lt_or_gt_of_ne (fun h' : (j : ℕ) = k => hjk (Fin.ext h')) with hlt | hlt
  · rcases fanTriangle_meet_of_lt hlt (le_two_mul k) he with ⟨h0, h1, -, -⟩ | ⟨hs, h0, h1⟩
    · exact Or.inl ⟨0, 1, by decide, h0, h1⟩
    · refine Or.inr ⟨0, 1, fun y => ?_, h0, h1⟩
      simp only [shiftedLift, fanTriangle_stdFace g j y, hs]
  · rcases fanTriangle_meet_of_lt hlt (le_two_mul j) he.symm with ⟨-, -, h0, h1⟩ | ⟨hs, h0, h1⟩
    · exact Or.inl ⟨0, 1, by decide, h0, h1⟩
    · refine Or.inr ⟨1, 0, fun y => ?_, h1, h0⟩
      simp only [shiftedLift, fanTriangle_stdFace g k y, hs]

theorem shiftedLift_of_mirrorSide (j : Fin (2 * g + 1)) (c a : Fin 3)
    (h : IsMirrorSide g j c a) (t : stdSimplex ℝ (Fin 3)) (ht : t a = 0) :
    shiftedLift g j t c = 0 := by
  rcases h with ⟨rfl, rfl, he⟩ | ⟨rfl, h⟩
  · exact snd_fanTriangle_of_even (le_two_mul j) he t ht
  · show Real.sqrt _ = 0
    rw [profile_fanTriangle_of_side (le_two_mul j) t ?_, Real.sqrt_zero]
    rcases h with ⟨rfl, ho⟩ | ⟨rfl, h0⟩ | ⟨rfl, h2⟩
    · exact Or.inl ⟨ho, ht⟩
    · exact Or.inr (Or.inl ⟨h0, ht⟩)
    · exact Or.inr (Or.inr ⟨h2, ht⟩)

theorem mirrorSide_of_shiftedLift (j : Fin (2 * g + 1)) (c : Fin 3)
    (t : stdSimplex ℝ (Fin 3)) (h : shiftedLift g j t c = 0) :
    (∃ a, IsMirrorSide g j c a ∧ t a = 0) ∨ ∃ a b, a ≠ b ∧ t a = 0 ∧ t b = 0 := by
  obtain ⟨hy, hp⟩ := fanTriangle_mem (le_two_mul j) t
  fin_cases c
  · right
    have hx : (fanPoint g j t).1 = -1 := eq_neg_of_add_eq_zero_left h
    obtain ⟨h0, h1⟩ := fanPoint_mem (le_two_mul j) t
    rw [hx, abs_neg, abs_one] at h1
    have h2 : t 2 = 0 := le_antisymm (show (fanPoint g j t).2 ≤ 0 by linarith) h0
    obtain ⟨c0, -, d0, -⟩ := fanPoint_bottom h2 (le_two_mul j)
    have hlo := (breakpoint_mem (g := g) ((le_two_mul j).trans (by omega))).1
    exact ⟨1, 2, by decide, d0 (le_antisymm (hx ▸ hlo) c0), h2⟩
  · rcases snd_fanTriangle_eq_zero (le_two_mul j) t h with ⟨he, h2⟩ | h2
    · exact Or.inl ⟨2, Or.inl ⟨rfl, rfl, he⟩, h2⟩
    · exact Or.inr h2
  · have h' := (Real.sqrt_eq_zero hp).1 h
    rcases profile_fanTriangle_eq_zero (le_two_mul j) t h' with
      ⟨ho, h2⟩ | ⟨h0, h1⟩ | ⟨h2, h0⟩ | h2
    · exact Or.inl ⟨2, Or.inr ⟨rfl, Or.inl ⟨rfl, ho⟩⟩, h2⟩
    · exact Or.inl ⟨1, Or.inr ⟨rfl, Or.inr (Or.inl ⟨rfl, h0⟩)⟩, h1⟩
    · exact Or.inl ⟨0, Or.inr ⟨rfl, Or.inr (Or.inr ⟨rfl, h2⟩)⟩, h0⟩
    · exact Or.inr h2

/-- The triangle of the standard surface over a cell triangle, with the given signs. -/
def triangle (σ : ℤˣ × ℤˣ) (j : Fin (2 * g + 1)) :
    C(stdSimplex ℝ (Fin 3), Surface.standard g) where
  toFun t := ⟨WithLp.toLp 2 ![(fanTriangle g j t).1, ((σ.1 : ℤ) : ℝ) * (fanTriangle g j t).2,
      ((σ.2 : ℤ) : ℝ) * Real.sqrt (profile g (fanTriangle g j t).1 (fanTriangle g j t).2)], by
    show (((σ.2 : ℤ) : ℝ) * _) ^ 2 =
      profile g (fanTriangle g j t).1 (((σ.1 : ℤ) : ℝ) * (fanTriangle g j t).2)
    have hs : ∀ e : ℤˣ, ((e : ℤ) : ℝ) ^ 2 = 1 := fun e => by
      rcases Int.units_eq_one_or e with rfl | rfl <;> norm_num
    rw [mul_pow, hs, one_mul, Real.sq_sqrt (fanTriangle_mem (le_two_mul j) t).2,
      profile_eq, profile_eq]
    simp only [hole, mul_pow, hs, one_mul]⟩
  continuous_toFun := by
    have hf := continuous_fanTriangle (g := g) (le_two_mul j)
    have hp : Continuous fun p : ℝ × ℝ => profile g p.1 p.2 := by
      unfold profile
      fun_prop
    refine ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun c => ?_)).subtype_mk _
    fin_cases c
    · exact continuous_fst.comp hf
    · exact continuous_const.mul (continuous_snd.comp hf)
    · exact continuous_const.mul (Real.continuous_sqrt.comp (hp.comp hf))

theorem triangle_eq_iff {σ σ' : ℤˣ × ℤˣ} {j k : Fin (2 * g + 1)}
    {t t' : stdSimplex ℝ (Fin 3)} :
    triangle σ j t = triangle σ' k t' ↔
      signFlip (signs σ) (shiftedLift g j t) = signFlip (signs σ') (shiftedLift g k t') := by
  rw [Subtype.ext_iff, PiLp.ext_iff, PiLp.ext_iff, Fin.forall_fin_succ, Fin.forall_fin_two,
    Fin.forall_fin_succ, Fin.forall_fin_two]
  simp [triangle, signs, shiftedLift, signFlip_apply]

theorem injective_triangle (σ : ℤˣ × ℤˣ) (j : Fin (2 * g + 1)) :
    Function.Injective (triangle σ j) := fun _ _ h =>
  injective_signFlip_comp shiftedLift_nonneg injective_shiftedLift (signs σ) j
    (triangle_eq_iff.1 h)

theorem signs_injective : Function.Injective signs := fun _ _ h =>
  Prod.ext (congrFun h 1) (congrFun h 2)

theorem disjoint_triangle (i k : (ℤˣ × ℤˣ) × Fin (2 * g + 1)) (hik : i ≠ k) :
    Disjoint (triangle i.1 i.2 '' {x | ∀ a, x.1 a ≠ 0}) (range (triangle k.1 k.2)) := by
  rw [disjoint_left]
  rintro _ ⟨t, ht, rfl⟩ ⟨t', h⟩
  refine signFlip_ne_of_ne shiftedLift_nonneg shiftedLift_meet mirrorSide_of_shiftedLift
    (s := signs i.1) (s' := signs k.1) (k := i.2) (k' := k.2) (fun he => hik ?_) ht t'
    (triangle_eq_iff.1 h.symm)
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
  exact Prod.ext (signs_injective h1) h2

theorem triangle_comp_stdFace_eq_or_disjoint (i k : (ℤˣ × ℤˣ) × Fin (2 * g + 1)) (a b : Fin 3) :
    (triangle i.1 i.2).comp (stdFace a) = (triangle k.1 k.2).comp (stdFace b) ∨
      Disjoint ((triangle i.1 i.2).comp (stdFace a) '' {y | ∀ c, y.1 c ≠ 0})
        (range ((triangle k.1 k.2).comp (stdFace b))) := by
  rcases signFlip_comp_stdFace_eq_or_ne shiftedLift_nonneg injective_shiftedLift shiftedLift_meet
    shiftedLift_of_mirrorSide mirrorSide_of_shiftedLift (signs i.1) (signs k.1) i.2 k.2 a b with
    h | h
  · exact Or.inl (ContinuousMap.ext fun y => triangle_eq_iff.2 (h y))
  · refine Or.inr (disjoint_left.2 ?_)
    rintro _ ⟨y, hy, rfl⟩ ⟨y', h'⟩
    exact h y hy y' (triangle_eq_iff.1 h'.symm)

theorem iUnion_range_triangle (g : ℕ) :
    (⋃ i : (ℤˣ × ℤˣ) × Fin (2 * g + 1), range (triangle i.1 i.2)) = univ := by
  refine eq_univ_of_forall fun v => ?_
  obtain ⟨q, hq⟩ := v
  have hv : q 2 ^ 2 = profile g (q 0) (q 1) := hq
  have hev : profile g (q 0) |q 1| = profile g (q 0) (q 1) := by
    simp only [profile_eq, hole, sq_abs]
  obtain ⟨j, hj, t, ht⟩ := exists_fanTriangle_eq (g := g) (x := q 0) (y := |q 1|) (abs_nonneg _)
    (by rw [hev, ← hv]; exact sq_nonneg _)
  refine mem_iUnion.2 ⟨((if 0 ≤ q 1 then 1 else -1, if 0 ≤ q 2 then 1 else -1),
    ⟨j, by omega⟩), t, Subtype.ext (PiLp.ext fun c => ?_)⟩
  fin_cases c
  · show (fanTriangle g j t).1 = q 0
    rw [ht]
  · show _ * (fanTriangle g j t).2 = q 1
    rw [ht]
    exact unitsInt_sign_mul_abs (q 1)
  · show _ * Real.sqrt (profile g (fanTriangle g j t).1 (fanTriangle g j t).2) = q 2
    rw [ht, hev, ← hv, Real.sqrt_sq_eq_abs]
    exact unitsInt_sign_mul_abs (q 2)

theorem triangle_comp_stdFace_succ (σ : ℤˣ × ℤˣ) (i : Fin (2 * g)) :
    (triangle σ i.castSucc).comp (stdFace 0) = (triangle σ i.succ).comp (stdFace 1) := by
  refine ContinuousMap.ext fun y => Subtype.ext ?_
  simp only [triangle, ContinuousMap.comp_apply, ContinuousMap.coe_mk, Fin.val_castSucc,
    Fin.val_succ, fanTriangle_stdFace g i y]

theorem triangle_eq_of_mirrorSide {σ σ' : ℤˣ × ℤˣ} {j : Fin (2 * g + 1)} {c a : Fin 3}
    (h : IsMirrorSide g j c a) (hs : signs σ' = Function.update (signs σ) c (signs σ' c)) :
    (triangle σ' j).comp (stdFace a) = (triangle σ j).comp (stdFace a) :=
  ContinuousMap.ext fun y => triangle_eq_iff.2 <| by
    rw [hs]
    exact signFlip_update_stdFace shiftedLift_of_mirrorSide h _ _ y

/-- A sum over the two signs, weighted by their product, of a function blind to the first. -/
theorem sum_signs_eq_zero_of_fst {M : Type*} [AddCommGroup M] (F : ℤˣ × ℤˣ → M)
    (hF : ∀ e e' f, F (e, f) = F (e', f)) :
    ∑ σ : ℤˣ × ℤˣ, ((σ.1 * σ.2 : ℤˣ) : ℤ) • F σ = 0 := by
  simp [Fintype.sum_prod_type, UnitsInt.univ, hF (-1) 1]
  abel

/-- A sum over the two signs, weighted by their product, of a function blind to the second. -/
theorem sum_signs_eq_zero_of_snd {M : Type*} [AddCommGroup M] (F : ℤˣ × ℤˣ → M)
    (hF : ∀ e f f', F (e, f) = F (e, f')) :
    ∑ σ : ℤˣ × ℤˣ, ((σ.1 * σ.2 : ℤˣ) : ℤ) • F σ = 0 := by
  simp [Fintype.sum_prod_type, UnitsInt.univ, hF _ (-1) 1]

/-- The boundary sum of the four fans: the inner sides cancel in pairs, and so do the mirror
images of the others. -/
theorem sum_signs_fan_eq_zero {M : Type*} [AddCommGroup M] {n : ℕ}
    (f₀ f₁ f₂ : ℤˣ × ℤˣ → Fin (n + 1) → M)
    (h : ∀ σ (i : Fin n), f₀ σ i.castSucc = f₁ σ i.succ)
    (h₀ : ∀ e s s', f₀ (e, s) (Fin.last n) = f₀ (e, s') (Fin.last n))
    (h₁ : ∀ e s s', f₁ (e, s) 0 = f₁ (e, s') 0)
    (h₂ : ∀ j, (∀ e e' s, f₂ (e, s) j = f₂ (e', s) j) ∨
      ∀ e s s', f₂ (e, s) j = f₂ (e, s') j) :
    ∑ σ : ℤˣ × ℤˣ, ∑ j, ((σ.1 * σ.2 : ℤˣ) : ℤ) • (f₀ σ j + (-1 : ℤ) • f₁ σ j + f₂ σ j) = 0 := by
  have key : ∀ σ, ∑ j, (f₀ σ j + (-1 : ℤ) • f₁ σ j + f₂ σ j) =
      f₀ σ (Fin.last n) - f₁ σ 0 + ∑ j, f₂ σ j := fun σ => by
    simp only [neg_one_zsmul, ← sub_eq_add_neg]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Fin.sum_univ_castSucc (f₀ σ),
      Fin.sum_univ_succ (f₁ σ), Finset.sum_congr rfl fun i _ => h σ i]
    abel
  rw [Finset.sum_congr rfl fun σ _ => Finset.smul_sum.symm.trans (congrArg _ (key σ))]
  simp only [smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.smul_sum]
  rw [sum_signs_eq_zero_of_snd _ h₀, sum_signs_eq_zero_of_snd _ h₁, Finset.sum_comm,
    Finset.sum_eq_zero fun j _ => (h₂ j).elim (sum_signs_eq_zero_of_fst fun σ => f₂ σ j)
      (sum_signs_eq_zero_of_snd fun σ => f₂ σ j), sub_zero, add_zero]

theorem d_sum_triangle (g : ℕ) :
    ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Surface.standard g))).d 2 1).hom
      (∑ i : (ℤˣ × ℤˣ) × Fin (2 * g + 1),
        ((i.1.1 * i.1.2 : ℤˣ) : ℤ) • simplexChain (triangle i.1 i.2)) = 0 := by
  have hflip : ∀ (e : ℤˣ) (σ : ℤˣ × ℤˣ),
      signs (e, σ.2) = Function.update (signs σ) 1 e ∧
        signs (σ.1, e) = Function.update (signs σ) 2 e := fun e σ => by
    constructor <;> funext c <;> fin_cases c <;> rfl
  have key : ∀ (σ : ℤˣ × ℤˣ) (j : Fin (2 * g + 1)),
      ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Surface.standard g))).d 2 1).hom
          (((σ.1 * σ.2 : ℤˣ) : ℤ) • simplexChain (triangle σ j)) =
      ((σ.1 * σ.2 : ℤˣ) : ℤ) • (simplexChain ((triangle σ j).comp (stdFace 0)) +
        (-1 : ℤ) • simplexChain ((triangle σ j).comp (stdFace 1)) +
        simplexChain ((triangle σ j).comp (stdFace 2))) := fun σ j => by
    simp only [map_zsmul, d_simplexChain]
    rw [Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul, neg_one_sq]
  rw [map_sum, Fintype.sum_prod_type]
  refine (Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun j _ => key σ j).trans
    (sum_signs_fan_eq_zero _ _ _
      (fun σ i => congrArg simplexChain (triangle_comp_stdFace_succ σ i))
      (fun e s s' => ?_) (fun e s s' => ?_) fun j => ?_)
  · exact congrArg simplexChain (triangle_eq_of_mirrorSide
      (Or.inr ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩) ((hflip s (e, s')).2))
  · exact congrArg simplexChain (triangle_eq_of_mirrorSide
      (Or.inr ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩) ((hflip s (e, s')).2))
  · exact (Nat.even_or_odd (j : ℕ)).imp
      (fun he e e' s => congrArg simplexChain (triangle_eq_of_mirrorSide
        (Or.inl ⟨rfl, rfl, he⟩) ((hflip e (e', s)).1)))
      (fun ho e s s' => congrArg simplexChain (triangle_eq_of_mirrorSide
        (Or.inr ⟨rfl, Or.inl ⟨rfl, ho⟩⟩) ((hflip s (e, s')).2)))

end FanClass

open FanClass

/-- **The standard closed surface of genus `g` carries a class.** -/
theorem exists_isSurfaceClass_standard (g : ℕ) :
    ∃ α, IsSurfaceClass (univ : Set (Surface.standard g)) α :=
  exists_isSurfaceClass_of_d_eq_zero inferInstance
    (exists_planeChart_of_homeomorph (Homeomorph.Set.univ (Surface.standard g)).symm
      (Surface.StandardModel.exists_chart g))
    (fun i : (ℤˣ × ℤˣ) × Fin (2 * g + 1) => triangle i.1 i.2) (fun i => i.1.1 * i.1.2)
    (fun i => ((triangle i.1 i.2).continuous.isClosedEmbedding
      (injective_triangle i.1 i.2)).isEmbedding)
    (iUnion_range_triangle g) disjoint_triangle triangle_comp_stdFace_eq_or_disjoint
    (d_sum_triangle g)

/-- **A closed orientable surface in a space carries a class.** -/
theorem exists_isSurfaceClass_of_isOfType {X : Type} [TopologicalSpace X] {S : Set X} {g : ℕ}
    (h : Surface.IsOfType S g 0 0) : ∃ α, IsSurfaceClass S α := by
  obtain ⟨D, P, -, -, -, hP, ⟨e⟩⟩ := h
  obtain rfl := Finset.card_eq_zero.1 hP
  let e' : S ≃ₜ Surface.standard g :=
    e.trans ((Homeomorph.setCongr (by simp)).trans (Homeomorph.Set.univ _))
  obtain ⟨α, hα⟩ := exists_isSurfaceClass_standard g
  let f : C(Surface.standard g, X) :=
    ⟨fun x => (e'.symm x : X), continuous_subtype_val.comp e'.symm.continuous⟩
  have h2 := hα.map f (Topology.IsEmbedding.subtypeVal.comp e'.symm.isEmbedding)
  have hr : f '' univ = S := by
    rw [image_univ, show ⇑f = Subtype.val ∘ e'.symm from rfl, range_comp, e'.symm.range_coe,
      image_univ, Subtype.range_val]
  rw [hr] at h2
  exact ⟨_, h2⟩

end AlgebraicTopology
