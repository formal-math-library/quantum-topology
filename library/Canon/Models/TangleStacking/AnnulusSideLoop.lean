import Canon.Models.TangleStacking.AnnulusClause

open Set Topology
open scoped unitInterval

noncomputable section

namespace TangleStacking

/-- An angle lift that is monotone along a level loop on which the side coordinate after `ρ` is
constant turns exactly once along it: `d = 0` or `d ≥ 2` turns would make `ρ` meet itself on the
loop. -/
theorem lift_turns_once_of_side (ρ : Circle × I ≃ₜ Circle × I) (Θ : C(ℝ × I, ℝ))
    (hΘ : ∀ θ s, (ρ (Circle.exp θ, s)).1 = Circle.exp (Θ (θ, s))) (s₀ : I)
    (hsd : ∀ x y : ℝ, (ρ (Circle.exp x, s₀)).2 = (ρ (Circle.exp y, s₀)).2)
    (hmono : Monotone fun w : I => Θ (2 * Real.pi * (w : ℝ), s₀)) :
    Θ (2 * Real.pi, s₀) = Θ (0, s₀) + 2 * Real.pi := by
  have hpi := Real.pi_pos
  have h01 := hmono (show (0 : I) ≤ 1 from zero_le_one)
  simp only [Set.Icc.coe_zero, Set.Icc.coe_one, mul_zero, mul_one] at h01
  obtain ⟨d, hd⟩ : ∃ d : ℤ, Θ (2 * Real.pi, s₀) = Θ (0, s₀) + d * (2 * Real.pi) := by
    have e := hΘ (2 * Real.pi) s₀
    rw [Circle.exp_two_pi, ← Circle.exp_zero, hΘ] at e
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e.symm
    exact ⟨m, hm⟩
  have hpt : ∀ x y : ℝ, Circle.exp (Θ (x, s₀)) = Circle.exp (Θ (y, s₀)) →
      Circle.exp x = Circle.exp y := by
    intro x y hxy
    have e : ρ (Circle.exp x, s₀) = ρ (Circle.exp y, s₀) :=
      Prod.ext (by rw [hΘ, hΘ, hxy]) (hsd x y)
    exact congrArg Prod.fst (ρ.injective e)
  have hd0 : 0 ≤ d := by
    have : (0 : ℝ) ≤ d * (2 * Real.pi) := by linarith
    have : (0 : ℝ) ≤ d := nonneg_of_mul_nonneg_left this (by linarith)
    exact_mod_cast this
  rcases lt_trichotomy d 1 with hlt | heq | hgt
  · have hd0' : d = 0 := by omega
    subst hd0'
    have hmid := hmono (show (0 : I) ≤ ⟨1 / 2, by norm_num, by norm_num⟩ from by
      show (0 : ℝ) ≤ 1 / 2; norm_num)
    have hmid' := hmono (show (⟨1 / 2, by norm_num, by norm_num⟩ : I) ≤ 1 from by
      show (1 / 2 : ℝ) ≤ 1; norm_num)
    simp only [Set.Icc.coe_zero, Set.Icc.coe_one, mul_zero, mul_one] at hmid hmid'
    have heqΘ : Θ (2 * Real.pi * (1 / 2), s₀) = Θ (0, s₀) := by
      simp only [Int.cast_zero, zero_mul, add_zero] at hd
      linarith
    have := hpt _ _ (congrArg Circle.exp heqΘ)
    rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring] at this
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 this
    have h1 : (1 : ℝ) = 2 * m := by nlinarith
    have h2 : (1 : ℤ) = 2 * m := by exact_mod_cast h1
    omega
  · rw [hd, heq]
    simp
  · have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
    have hc : ContinuousOn (fun x : ℝ => Θ (x, s₀)) (Icc 0 (2 * Real.pi)) :=
      (by fun_prop : Continuous fun x : ℝ => Θ (x, s₀)).continuousOn
    obtain ⟨x, hx, hxΘ⟩ := intermediate_value_Icc (by linarith) hc
      (show Θ (0, s₀) + 2 * Real.pi ∈ Icc (Θ (0, s₀)) (Θ (2 * Real.pi, s₀)) from
        ⟨by linarith, by rw [hd]; nlinarith⟩)
    have e : Circle.exp (Θ (x, s₀)) = Circle.exp (Θ (0, s₀)) := by
      simp only at hxΘ
      rw [hxΘ, Circle.exp_add_two_pi]
    have := hpt _ _ e
    rw [Circle.exp_zero, Circle.exp_eq_one] at this
    obtain ⟨m, hm⟩ := this
    have hm0 : (0 : ℝ) ≤ m := by
      have : (0 : ℝ) ≤ m * (2 * Real.pi) := hm ▸ hx.1
      exact nonneg_of_mul_nonneg_left this (by linarith)
    have hm1 : (m : ℝ) ≤ 1 := by
      have : m * (2 * Real.pi) ≤ 1 * (2 * Real.pi) := by rw [← hm]; linarith [hx.2]
      exact le_of_mul_le_mul_right this (by linarith)
    have hm0' : 0 ≤ m := by exact_mod_cast hm0
    have hm1' : m ≤ 1 := by exact_mod_cast hm1
    interval_cases m
    · simp only [Int.cast_zero, zero_mul] at hm
      simp only at hxΘ
      rw [hm] at hxΘ
      linarith
    · simp only [Int.cast_one, one_mul] at hm
      simp only at hxΘ
      rw [hm, hd] at hxΘ
      nlinarith

/-- The annulus clause from the side circle: if `ρ` keeps the side circle and every angle lift is
monotone along it, the lift turns once there, hence (its turning being a continuous multiple of
`2π` in the level) at every level. -/
theorem annulusClause_of_side_loop (ρ : Circle × I ≃ₜ Circle × I)
    (hside : ∀ z, (ρ (z, 0)).2 = 0)
    (hmono : ∀ Θ : C(ℝ × I, ℝ), (∀ θ s, (ρ (Circle.exp θ, s)).1 = Circle.exp (Θ (θ, s))) →
      Monotone fun w : I => Θ (2 * Real.pi * (w : ℝ), 0)) :
    AnnulusClause ρ := by
  obtain ⟨Θ, hΘ⟩ := exists_angle_lift ρ
  refine ⟨hside, Θ, hΘ, ?_⟩
  have h00 : Θ (2 * Real.pi, 0) = Θ (0, 0) + 2 * Real.pi :=
    lift_turns_once_of_side ρ Θ hΘ 0 (fun x y => by rw [hside, hside]) (hmono Θ hΘ)
  have hZ : ∀ s : I, ∃ n : ℤ, Θ (2 * Real.pi, s) - Θ (0, s) = n * (2 * Real.pi) := fun s => by
    have h := hΘ (2 * Real.pi) s
    rw [Circle.exp_two_pi, ← Circle.exp_zero, hΘ] at h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h.symm
    exact ⟨m, by rw [hm]; ring⟩
  intro s
  have := eq_two_pi_of_forall_mem (X := I) (D := fun s => Θ (2 * Real.pi, s) - Θ (0, s))
    (by fun_prop) hZ (x₀ := 0)
    (show Θ (2 * Real.pi, 0) - Θ (0, 0) = 2 * Real.pi by linarith) s
  linarith

/-- If the side coordinate after `ρ` is a constant `c` on the side circle and an angle lift is
monotone along it, every point of the level circle `c` is the image of a point of the side
circle. -/
theorem exists_side_preimage_of_const (ρ : Circle × I ≃ₜ Circle × I) (c : I)
    (hc : ∀ z, (ρ (z, 0)).2 = c) (Θ : C(ℝ × I, ℝ))
    (hΘ : ∀ θ s, (ρ (Circle.exp θ, s)).1 = Circle.exp (Θ (θ, s)))
    (h2 : Θ (2 * Real.pi, 0) = Θ (0, 0) + 2 * Real.pi) (z : Circle) :
    ∃ θ : ℝ, ρ (Circle.exp θ, 0) = (z, c) := by
  have hpi := Real.pi_pos
  obtain ⟨w, rfl⟩ := Circle.exp_surjective z
  set a := Θ (0, 0)
  set k := ⌊(w - a) / (2 * Real.pi)⌋
  have hk1 : (k : ℝ) ≤ (w - a) / (2 * Real.pi) := Int.floor_le _
  have hk2 : (w - a) / (2 * Real.pi) < k + 1 := Int.lt_floor_add_one _
  have h2pi : 0 < 2 * Real.pi := by linarith
  rw [le_div_iff₀ h2pi] at hk1
  rw [div_lt_iff₀ h2pi] at hk2
  have hcont : ContinuousOn (fun θ : ℝ => Θ (θ, 0)) (Icc 0 (2 * Real.pi)) :=
    (by fun_prop : Continuous fun θ : ℝ => Θ (θ, 0)).continuousOn
  obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc h2pi.le hcont
    (show w - k * (2 * Real.pi) ∈ Icc (Θ (0, 0)) (Θ (2 * Real.pi, 0)) from
      ⟨by linarith, by rw [h2]; linarith⟩)
  refine ⟨θ, Prod.ext ?_ (hc _)⟩
  rw [hΘ, show Θ (θ, 0) = w - k * (2 * Real.pi) from hθ]
  exact Circle.exp_eq_exp.2 ⟨-k, by push_cast; ring⟩

/-- The points of the annulus off the side circle form a preconnected set. -/
theorem isPreconnected_off_side : IsPreconnected {q : Circle × I | (0 : ℝ) < q.2} := by
  have hI : IsPreconnected (Ioi (0 : I)) := isPreconnected_Ioi
  have h := (isPreconnected_univ (α := Circle)).prod hI
  convert h using 1
  ext q
  simp only [mem_ofPred_eq, mem_prod, mem_univ, true_and, mem_Ioi]
  exact Iff.rfl

/-- The side coordinate after `ρ`, constant `c` on the side circle, is `0`: if `0 < c < 1` the
points off the side circle, a preconnected set, would be sent onto both sides of the level
circle `c` and not onto it; `c = 1` is refused by a point where the side coordinate does not fall
when one moves off the circle. -/
theorem side_zero_of_side_const (ρ : Circle × I ≃ₜ Circle × I) (c : I)
    (hc : ∀ z, (ρ (z, 0)).2 = c)
    (hmono : ∀ Θ : C(ℝ × I, ℝ), (∀ θ s, (ρ (Circle.exp θ, s)).1 = Circle.exp (Θ (θ, s))) →
      Monotone fun w : I => Θ (2 * Real.pi * (w : ℝ), 0))
    (hrise : ∃ (z₀ : Circle) (s₁ : I), (0 : ℝ) < s₁ ∧ (c : ℝ) ≤ (ρ (z₀, s₁)).2) :
    ∀ z, (ρ (z, 0)).2 = 0 := by
  obtain ⟨Θ, hΘ⟩ := exists_angle_lift ρ
  have h00 : Θ (2 * Real.pi, 0) = Θ (0, 0) + 2 * Real.pi :=
    lift_turns_once_of_side ρ Θ hΘ 0 (fun x y => by rw [hc, hc]) (hmono Θ hΘ)
  have hoff : ∀ q : Circle × I, (0 : ℝ) < q.2 → (ρ q).2 ≠ c := by
    intro q hq he
    obtain ⟨θ, hθ⟩ := exists_side_preimage_of_const ρ c hc Θ hΘ h00 (ρ q).1
    have e : ρ (Circle.exp θ, 0) = ρ q := by
      rw [hθ]
      exact Prod.ext rfl he.symm
    have := congrArg (fun p : Circle × I => (p.2 : ℝ)) (ρ.injective e)
    simp only [Set.Icc.coe_zero] at this
    linarith
  obtain ⟨z₀, s₁, hs₁, hle⟩ := hrise
  have hc1 : (c : ℝ) < 1 := by
    by_contra h
    push Not at h
    have h1 := (ρ (z₀, s₁)).2.2.2
    exact hoff (z₀, s₁) hs₁ (Subtype.ext (le_antisymm (by linarith) hle))
  intro z
  rw [hc]
  by_contra hne
  have hc0 : (0 : ℝ) < c := lt_of_le_of_ne c.2.1 (fun h => hne (Subtype.ext h.symm))
  set S := {q : Circle × I | (0 : ℝ) < q.2} with hSdef
  have hρS : IsPreconnected (ρ '' S) :=
    isPreconnected_off_side.image _ ρ.continuous.continuousOn
  set u := {q : Circle × I | (q.2 : ℝ) < c} with hudef
  set v := {q : Circle × I | (c : ℝ) < q.2} with hvdef
  have hu : IsOpen u := isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const
  have hv : IsOpen v := isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)
  have hsub : ρ '' S ⊆ u ∪ v := by
    rintro _ ⟨q, hq, rfl⟩
    have := hoff q hq
    rcases lt_or_gt_of_ne (fun h => this (Subtype.ext h)) with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hdisj : Disjoint u v := by
    rw [Set.disjoint_left]
    intro q hqu hqv
    have h1 : (q.2 : ℝ) < c := hqu
    have h2 : (c : ℝ) < q.2 := hqv
    linarith
  have hmemS : ∀ p : Circle × I, (p.2 : ℝ) ≠ c → p ∈ ρ '' S := by
    intro p hp
    refine ⟨ρ.symm p, ?_, ρ.apply_symm_apply p⟩
    show (0 : ℝ) < (ρ.symm p).2
    rcases eq_or_lt_of_le (ρ.symm p).2.2.1 with h | h
    · exfalso
      apply hp
      have e : ρ.symm p = ((ρ.symm p).1, 0) := Prod.ext rfl (Subtype.ext h.symm)
      have := hc (ρ.symm p).1
      rw [← e, ρ.apply_symm_apply] at this
      rw [this]
    · exact h
  have hlow : ((1 : Circle), (0 : I)) ∈ ρ '' S := hmemS _ (by
    simp only [Set.Icc.coe_zero]
    exact hc0.ne)
  have hhigh : ((1 : Circle), (1 : I)) ∈ ρ '' S := hmemS _ (by
    simp only [Set.Icc.coe_one]
    exact hc1.ne')
  have hall := hρS.subset_left_of_subset_union hu hv hdisj hsub ⟨_, hlow, by
    show ((0 : I) : ℝ) < c
    simpa using hc0⟩
  have h1 : (((1 : Circle), (1 : I)).2 : ℝ) < c := hall hhigh
  simp only [Set.Icc.coe_one] at h1
  linarith

/-- The annulus clause from the side circle alone: the side coordinate after `ρ` is constant on
it, every angle lift is monotone along it, and at one point the side coordinate does not fall
when one moves off it. -/
theorem annulusClause_of_side_const (ρ : Circle × I ≃ₜ Circle × I) (c : I)
    (hc : ∀ z, (ρ (z, 0)).2 = c)
    (hmono : ∀ Θ : C(ℝ × I, ℝ), (∀ θ s, (ρ (Circle.exp θ, s)).1 = Circle.exp (Θ (θ, s))) →
      Monotone fun w : I => Θ (2 * Real.pi * (w : ℝ), 0))
    (hrise : ∃ (z₀ : Circle) (s₁ : I), (0 : ℝ) < s₁ ∧ (c : ℝ) ≤ (ρ (z₀, s₁)).2) :
    AnnulusClause ρ :=
  annulusClause_of_side_loop ρ (side_zero_of_side_const ρ c hc hmono hrise) hmono

/-- The side loop `w ↦ (exp (2πw), 0)` is carried by `ρ` piecewise to forward paths: over a
subdivision of `[0, 1]`, on each piece the image is `(exp (θ' v), s' v)` with `θ'` and `s'`
monotone. -/
def SideLoopForward (ρ : Circle × I ≃ₜ Circle × I) : Prop :=
  ∃ (n : ℕ) (u : Fin (n + 2) → I), Monotone u ∧ u 0 = 0 ∧ u (Fin.last _) = 1 ∧
    ∀ i : Fin (n + 1), ∃ (θ' : C(I, ℝ)) (s' : C(I, I)), Monotone θ' ∧ Monotone s' ∧
      ∀ v : I, ρ (Circle.exp (2 * Real.pi * (pieceParam (u i.castSucc) (u i.succ) v : ℝ)), 0) =
        (Circle.exp (θ' v), s' v)

/-- Every point of the circle is `exp (2πw)` for some `w ∈ [0, 1]`. -/
theorem exists_unit_exp (z : Circle) : ∃ w : I, Circle.exp (2 * Real.pi * (w : ℝ)) = z := by
  have hpi := Real.pi_pos
  have h2pi : 0 < 2 * Real.pi := by linarith
  obtain ⟨x, rfl⟩ := Circle.exp_surjective z
  set k := ⌊x / (2 * Real.pi)⌋
  have hk1 : (k : ℝ) ≤ x / (2 * Real.pi) := Int.floor_le _
  have hk2 : x / (2 * Real.pi) < k + 1 := Int.lt_floor_add_one _
  refine ⟨⟨x / (2 * Real.pi) - k, by linarith, by linarith⟩, ?_⟩
  apply Circle.exp_eq_exp.2
  refine ⟨-k, ?_⟩
  show 2 * Real.pi * (x / (2 * Real.pi) - k) = x + ((-k : ℤ) : ℝ) * (2 * Real.pi)
  push_cast
  field_simp
  ring

/-- Along a side loop carried piecewise forward, the side coordinate after `ρ` is monotone, and
so (the loop being closed) constant: it is `(ρ (1, 0)).2` on the whole side circle. -/
theorem side_const_of_sideLoopForward {ρ : Circle × I ≃ₜ Circle × I} (h : SideLoopForward ρ) :
    ∀ z, (ρ (z, 0)).2 = (ρ (1, 0)).2 := by
  obtain ⟨n, u, hu, h0, h1, hp⟩ := h
  set F : I → ℝ := fun w => ((ρ (Circle.exp (2 * Real.pi * (w : ℝ)), 0)).2 : ℝ) with hF
  have hmono : Monotone F := by
    refine monotone_of_pieces u hu h0 h1 F fun i => ?_
    obtain ⟨θ', s', -, hs', heq⟩ := hp i
    intro v v' hvv'
    simp only [hF, heq]
    exact hs' hvv'
  have hF0 : F 0 = ((ρ (1, 0)).2 : ℝ) := by
    simp only [hF, Set.Icc.coe_zero, mul_zero, Circle.exp_zero]
  have hF1 : F 1 = ((ρ (1, 0)).2 : ℝ) := by
    simp only [hF, Set.Icc.coe_one, mul_one, Circle.exp_two_pi]
  intro z
  obtain ⟨w, rfl⟩ := exists_unit_exp z
  apply Subtype.ext
  have a1 := hmono (show (0 : I) ≤ w from w.2.1)
  have a2 := hmono (show w ≤ (1 : I) from w.2.2)
  show F w = _
  linarith

/-- Along a side loop carried piecewise forward, every angle lift is monotone: on each piece it
differs from the monotone angle of the image by a constant. -/
theorem lift_monotone_of_sideLoopForward {ρ : Circle × I ≃ₜ Circle × I} (h : SideLoopForward ρ)
    (Θ : C(ℝ × I, ℝ)) (hΘ : ∀ θ s, (ρ (Circle.exp θ, s)).1 = Circle.exp (Θ (θ, s))) :
    Monotone fun w : I => Θ (2 * Real.pi * (w : ℝ), 0) := by
  obtain ⟨n, u, hu, h0, h1, hp⟩ := h
  refine monotone_of_pieces u hu h0 h1 _ fun i => ?_
  obtain ⟨θ', s', hθ', -, heq⟩ := hp i
  set pw := pieceParam (u i.castSucc) (u i.succ)
  have hpw : Continuous pw := by
    show Continuous fun v : I => projIcc (0 : ℝ) 1 zero_le_one
      ((1 - (v : ℝ)) * (u i.castSucc : ℝ) + (v : ℝ) * (u i.succ : ℝ))
    exact continuous_projIcc.comp (by fun_prop)
  have hZ : ∀ v : I, ∃ k : ℤ, Θ (2 * Real.pi * (pw v : ℝ), 0) - θ' v = k * (2 * Real.pi) := by
    intro v
    have e1 := hΘ (2 * Real.pi * (pw v : ℝ)) 0
    have e2 := congrArg Prod.fst (heq v)
    rw [e2] at e1
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e1.symm
    exact ⟨m, by rw [hm]; ring⟩
  have hD : Continuous fun v : I => Θ (2 * Real.pi * (pw v : ℝ), 0) - θ' v := by
    have : Continuous fun v : I => ((2 * Real.pi * (pw v : ℝ)), (0 : I)) :=
      (continuous_const.mul (continuous_subtype_val.comp hpw)).prodMk continuous_const
    exact (Θ.continuous.comp this).sub θ'.continuous
  intro v v' hvv'
  have e1 := eq_of_forall_mem hD hZ v 0
  have e2 := eq_of_forall_mem hD hZ v' 0
  have := hθ' hvv'
  show Θ (2 * Real.pi * (pw v : ℝ), 0) ≤ Θ (2 * Real.pi * (pw v' : ℝ), 0)
  linarith

/-- The annulus clause from a side loop carried piecewise forward, and one point where the side
coordinate does not fall when one moves off the side circle. -/
theorem annulusClause_of_sideLoopForward {ρ : Circle × I ≃ₜ Circle × I} (h : SideLoopForward ρ)
    (hrise : ∃ (z₀ : Circle) (s₁ : I), (0 : ℝ) < s₁ ∧
      ((ρ (1, 0)).2 : ℝ) ≤ (ρ (z₀, s₁)).2) :
    AnnulusClause ρ :=
  annulusClause_of_side_const ρ _ (side_const_of_sideLoopForward h)
    (fun Θ hΘ => lift_monotone_of_sideLoopForward h Θ hΘ) hrise

end TangleStacking
