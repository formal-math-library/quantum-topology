import Canon.Other.Proofs.Lemmas.Manifold.TwoHoledDisc
import Canon.Other.Proofs.Manifold.HeegaardSplitting
import Canon.Other.Proofs.Manifold.SolidTorus

/-!
# A handlebody of genus at least two is no solid torus

Two loops round different holes are told apart by the angles about the centres of the holes, so
the first homology of the handlebody is not cyclic.
-/

noncomputable section

open Set Metric Topology

namespace Canon.HandlebodyGenus

variable {g : ℕ}

/-- The centre of a hole of the standard handlebody. -/
def centre (i : Fin g) : ℂ := 3 * ((i : ℂ) + 1)

theorem three_le_norm_centre_sub {i j : Fin g} (h : i ≠ j) : 3 ≤ ‖centre i - centre j‖ := by
  have h1 : (1 : ℤ) ≤ |((i : ℕ) : ℤ) - (j : ℕ)| :=
    Int.one_le_abs (sub_ne_zero.2 fun e ↦ h (Fin.ext (by exact_mod_cast e)))
  have h2 : (1 : ℝ) ≤ |((i : ℕ) : ℝ) - (j : ℕ)| := by exact_mod_cast h1
  have e : centre i - centre j = ((3 * (((i : ℕ) : ℝ) - (j : ℕ)) : ℝ) : ℂ) := by
    simp [centre]; ring
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  linarith

theorem ne_centre {z : ℂ} (hz : z ∈ discWithHoles g) (i : Fin g) : z ≠ centre i := by
  rintro rfl
  exact hz.2 (mem_iUnion.2 ⟨i, mem_ball_self one_pos⟩)

/-- The angle about the centre of a hole. -/
def angle (i : Fin g) : C(standardHandlebody g, Circle) :=
  (TwoHoledDisc.direction (centre i)).comp
    ⟨fun p ↦ ⟨p.1.1, ne_centre p.2.1 i⟩,
      (continuous_fst.comp continuous_subtype_val).subtype_mk _⟩

theorem loop_mem (i : Fin g) (u : Circle) :
    centre i + (5 / 4 : ℝ) • (u : ℂ) ∈ discWithHoles g := by
  have hu : ‖(5 / 4 : ℝ) • (u : ℂ)‖ = 5 / 4 := by
    rw [norm_smul, Circle.norm_coe]; norm_num
  refine ⟨mem_closedBall_zero_iff.2 ?_, fun h ↦ ?_⟩
  · have hi : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.2
    have hc : ‖centre i‖ = 3 * ((i : ℕ) + 1) := by
      rw [show centre i = ((3 * ((i : ℕ) + 1) : ℝ) : ℂ) by simp [centre], Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    linarith [norm_add_le (centre i) ((5 / 4 : ℝ) • (u : ℂ))]
  · obtain ⟨j, hj⟩ := mem_iUnion.1 h
    rw [mem_ball, dist_eq_norm, show (3 * ((j : ℂ) + 1) : ℂ) = centre j from rfl] at hj
    rcases eq_or_ne i j with rfl | hij
    · rw [add_sub_cancel_left, hu] at hj
      norm_num at hj
    · have h3 := three_le_norm_centre_sub hij
      have := norm_sub_le (centre i + (5 / 4 : ℝ) • (u : ℂ) - centre j) ((5 / 4 : ℝ) • (u : ℂ))
      rw [show centre i + (5 / 4 : ℝ) • (u : ℂ) - centre j - (5 / 4 : ℝ) • (u : ℂ) =
        centre i - centre j by abel] at this
      linarith

/-- A circle round a hole. -/
def loop (i : Fin g) : C(Circle, standardHandlebody g) :=
  ⟨fun u ↦ ⟨(centre i + (5 / 4 : ℝ) • (u : ℂ), 0), loop_mem i u, left_mem_Icc.2 zero_le_one⟩,
    by fun_prop⟩

theorem angle_loop_self (i : Fin g) : (angle i).comp (loop i) = ContinuousMap.id Circle := by
  refine ContinuousMap.ext fun u ↦ Subtype.ext ?_
  show ((centre i + (5 / 4 : ℝ) • (u : ℂ)) - centre i) /
    (‖(centre i + (5 / 4 : ℝ) • (u : ℂ)) - centre i‖ : ℝ) = (u : ℂ)
  simp [Circle.norm_coe]

theorem reducedMap_angle_loop_of_ne {i j : Fin g} (h : i ≠ j) (a : ReducedHomology Circle 1) :
    reducedMap ((angle i).comp (loop j)) 1 a = 0 := by
  let B : Set ℂ := closedBall (centre j) (5 / 4)
  have hne : ∀ z : B, (z : ℂ) ≠ centre i := fun z e ↦ by
    have h3 := three_le_norm_centre_sub h
    have h4 : ‖(z : ℂ) - centre j‖ ≤ 5 / 4 := dist_eq_norm (z : ℂ) _ ▸ z.2
    rw [e] at h4
    linarith
  have : ContractibleSpace B := (convex_closedBall (centre j) (5 / 4 : ℝ)).contractibleSpace
    (nonempty_closedBall.2 (by norm_num))
  have := subsingleton_reducedHomology_of_contractible (X := B) (n := 1)
  let f : C(Circle, B) := ⟨fun u ↦ ⟨centre j + (5 / 4 : ℝ) • (u : ℂ), by
    show dist (centre j + (5 / 4 : ℝ) • (u : ℂ)) (centre j) ≤ 5 / 4
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Circle.norm_coe]; norm_num⟩, by fun_prop⟩
  let k : C(B, Circle) := (TwoHoledDisc.direction (centre i)).comp
    ⟨fun z ↦ ⟨z, hne z⟩, continuous_subtype_val.subtype_mk _⟩
  rw [show (angle i).comp (loop j) = k.comp f from rfl, reducedMap_comp,
    Subsingleton.elim (reducedMap f 1 a) 0, map_zero]

/-- A handlebody of genus at least two is no solid torus. -/
theorem not_isHandlebody_solidTorus (hg : 2 ≤ g) : ¬ IsHandlebody g SolidTorus := by
  rintro ⟨e⟩
  have : ContractibleSpace ClosedDisc :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace (nonempty_closedBall.2 zero_le_one)
  obtain ⟨c⟩ := ContractibleSpace.hequiv_unit ClosedDisc
  let h : ContinuousMap.HomotopyEquiv (standardHandlebody g) Circle :=
    e.symm.toHomotopyEquiv.trans
      (((ContinuousMap.HomotopyEquiv.refl Circle).prodCongr c).trans
        (Homeomorph.prodPUnit Circle).toHomotopyEquiv)
  obtain ⟨(z : ReducedHomology Circle 1 ≃+ ℤ)⟩ :=
    (reducedHomology_sphere 1 ℂ (by rw [Complex.finrank_real_complex])).1
  let E : ReducedHomology (standardHandlebody g) 1 ≃+ ℤ :=
    (reducedEquivOfHomotopyEquiv h 1).trans z
  let A : Fin g → ℤ := fun i ↦ E (reducedMap (loop i) 1 (z.symm 1))
  let F : Fin g → ℤ →+ ℤ := fun i ↦
    (z.toAddMonoidHom.comp (reducedMap (angle i) 1)).comp E.symm.toAddMonoidHom
  have hF : ∀ i (n : ℤ), F i n = n * F i 1 := fun i n ↦ by
    rw [← smul_eq_mul, ← map_zsmul, smul_eq_mul, mul_one]
  have h1 : ∀ i, F i (A i) = 1 := fun i ↦ by
    show z (reducedMap (angle i) 1 (E.symm (E (reducedMap (loop i) 1 (z.symm 1))))) = 1
    rw [AddEquiv.symm_apply_apply, ← reducedMap_comp, angle_loop_self, reducedMap_id,
      AddEquiv.apply_symm_apply]
  let i₀ : Fin g := ⟨0, by omega⟩
  let i₁ : Fin g := ⟨1, by omega⟩
  have h0 : F i₀ (A i₁) = 0 := by
    show z (reducedMap (angle i₀) 1 (E.symm (E (reducedMap (loop i₁) 1 (z.symm 1))))) = 0
    rw [AddEquiv.symm_apply_apply, ← reducedMap_comp,
      reducedMap_angle_loop_of_ne (by simp [i₀, i₁, Fin.ext_iff]), map_zero]
  have hA : A i₁ = 0 := by
    rw [hF] at h0
    refine (mul_eq_zero.1 h0).resolve_right fun hz ↦ ?_
    have := h1 i₀
    rw [hF, hz, mul_zero] at this
    exact zero_ne_one this
  have := h1 i₁
  rw [hA, map_zero] at this
  exact zero_ne_one this

end Canon.HandlebodyGenus

end
