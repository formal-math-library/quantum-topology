/-
The boundary of the local class of the plane turns once.
-/
import Canon.Geometry.Manifold.Symplectic.HolomorphicDisc
import Canon.Lemmas.SingularHomology.PairBoundary
import Canon.Lemmas.SkeinCount.CircleTurn
import Canon.Lemmas.Symplectic.GromovCompactness.Homology.DiscSimplex
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The turn of the boundary of a disc

The direction `z ↦ z / |z|` turns by `2π` along the boundary of the class of the identical disc of
the plane relative to the punctured plane.
-/

open Set Metric AlgebraicTopology JHolomorphic

noncomputable section

namespace SkeinsOnBranes

/-- The direction of a point of the punctured plane. -/
def direction : C(({0}ᶜ : Set ℂ), Circle) where
  toFun z := ⟨(z : ℂ) / (‖(z : ℂ)‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
    have : (z : ℂ) ≠ 0 := z.2
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 this)])⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.div (by fun_prop) (by fun_prop) fun z => ?_) _
    exact_mod_cast norm_ne_zero_iff.2 (show (z : ℂ) ≠ 0 from z.2)

theorem coe_direction (z : ({0}ᶜ : Set ℂ)) :
    (direction z : ℂ) = (z : ℂ) / (‖(z : ℂ)‖ : ℂ) := rfl

/-- The direction of a positive multiple of a point of the circle. -/
theorem direction_eq {z : ({0}ᶜ : Set ℂ)} {r θ : ℝ} (hr : 0 < r)
    (h : (z : ℂ) = r * Complex.exp (θ * Complex.I)) : direction z = Circle.exp θ := by
  apply Subtype.ext
  rw [coe_direction, h, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
    Complex.norm_exp_ofReal_mul_I, mul_one, Circle.coe_exp,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hr.ne')]

/-- Along a chord of the circle over an angle less than `π` the direction turns by that angle. -/
theorem sweptAngle_chord (σ : C(stdSimplex ℝ (Fin 2), ({0}ᶜ : Set ℂ))) (m d : ℝ)
    (hd : |d| < Real.pi / 2)
    (h : ∀ x, ∃ r : ℝ, 0 < r ∧ (σ x : ℂ) =
      r * (Complex.exp (m * Complex.I) * ((x.1 0 : ℂ) * Complex.exp (-d * Complex.I) +
        (x.1 1 : ℂ) * Complex.exp (d * Complex.I)))) :
    TopCat.sweptAngle (direction.comp σ) = 2 * d := by
  have hcos : 0 < Real.cos d :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.1 hd).1], (abs_lt.1 hd).2⟩
  let q : stdSimplex ℝ (Fin 2) → ℂ := fun x =>
    (x.1 0 : ℂ) * Complex.exp (-d * Complex.I) + (x.1 1 : ℂ) * Complex.exp (d * Complex.I)
  have hre : ∀ x, 0 < (q x).re := fun x => by
    have hs : x.1 0 + x.1 1 = 1 := (Fin.sum_univ_two fun k => x.1 k).symm.trans x.2.2
    have : (q x).re = (x.1 0 + x.1 1) * Real.cos d := by
      simp [q, Complex.exp_re]
      ring
    rw [this, hs, one_mul]
    exact hcos
  have hc : Continuous q := by
    have := fun k : Fin 2 =>
      (continuous_apply k).comp (continuous_subtype_val (p := (· ∈ stdSimplex ℝ (Fin 2))))
    exact ((Complex.continuous_ofReal.comp (this 0)).mul continuous_const).add
      ((Complex.continuous_ofReal.comp (this 1)).mul continuous_const)
  let G : C(stdSimplex ℝ (Fin 2), ℝ) := ⟨fun x => m + (q x).arg, continuous_const.add
    (continuous_iff_continuousAt.2 fun x => ContinuousAt.comp
      (Complex.continuousAt_arg (Or.inl (hre x))) hc.continuousAt)⟩
  rw [TopCat.sweptAngle_eq _ G fun x => ?_]
  · have harg : ∀ a : ℝ, |a| < Real.pi / 2 → (Complex.exp (a * Complex.I)).arg = a := fun a ha => by
      rw [Complex.arg_exp_mul_I, toIocMod_eq_self]
      constructor <;> linarith [(abs_lt.1 ha).1, (abs_lt.1 ha).2, Real.pi_pos]
    have h0 : q (stdSimplex.vertex 0) = Complex.exp (((-d : ℝ) : ℂ) * Complex.I) := by
      simp [q, stdSimplex.vertex]
    have h1 : q (stdSimplex.vertex 1) = Complex.exp ((d : ℂ) * Complex.I) := by
      simp [q, stdSimplex.vertex]
    show (m + (q _).arg) - (m + (q _).arg) = 2 * d
    rw [h0, h1, harg _ hd, harg _ (by rwa [abs_neg])]
    ring
  · obtain ⟨r, hr, hσ⟩ := h x
    refine (direction_eq (θ := m + (q x).arg) (r := r * ‖q x‖)
      (mul_pos hr (norm_pos_iff.2 fun h0 => by simpa [h0] using hre x)) ?_).symm
    rw [hσ]
    push_cast
    rw [add_mul, Complex.exp_add]
    show _ * (_ * q x) = _
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (q x)]
    ring

/-- A face of the triangle goes to the chord between two cube roots of unity, stretched. -/
theorem exists_discSimplex_face (i : Fin 3) (a b : Fin 3) (α β : ℝ)
    (ha : i.succAbove 0 = a) (hb : i.succAbove 1 = b)
    (hα : Complex.exp (2 * Real.pi * ((a : ℕ) : ℂ) / 3 * Complex.I) = Complex.exp (α * Complex.I))
    (hβ : Complex.exp (2 * Real.pi * ((b : ℕ) : ℂ) / 3 * Complex.I) = Complex.exp (β * Complex.I))
    (hd : |(β - α) / 2| < Real.pi / 2) (x : stdSimplex ℝ (Fin 2)) :
    ∃ r : ℝ, 0 < r ∧ discSimplex (stdFace i x) =
      r * (Complex.exp (((α + β) / 2 : ℝ) * Complex.I) *
        ((x.1 0 : ℂ) * Complex.exp (-((β - α) / 2 : ℝ) * Complex.I) +
          (x.1 1 : ℂ) * Complex.exp (((β - α) / 2 : ℝ) * Complex.I))) := by
  have hp : trianglePoint (stdFace i x) = Complex.exp (((α + β) / 2 : ℝ) * Complex.I) *
      ((x.1 0 : ℂ) * Complex.exp (-((β - α) / 2 : ℝ) * Complex.I) +
        (x.1 1 : ℂ) * Complex.exp (((β - α) / 2 : ℝ) * Complex.I)) := by
    have h1 : (((α + β) / 2 : ℝ) : ℂ) * Complex.I + -((β - α) / 2 : ℝ) * Complex.I =
        α * Complex.I := by push_cast; ring
    have h2 : (((α + β) / 2 : ℝ) : ℂ) * Complex.I + ((β - α) / 2 : ℝ) * Complex.I =
        β * Complex.I := by push_cast; ring
    rw [mul_add, mul_left_comm, ← Complex.exp_add, h1, mul_left_comm, ← Complex.exp_add, h2,
      ← hα, ← hβ, trianglePoint, Fin.sum_univ_succAbove _ i, Fin.sum_univ_two, ha, hb]
    have e0 : (stdFace i x).1 i = 0 := stdFace_apply_self i x
    have ea : (stdFace i x).1 a = x.1 0 := ha ▸ stdFace_apply_succAbove i x 0
    have eb : (stdFace i x).1 b = x.1 1 := hb ▸ stdFace_apply_succAbove i x 1
    rw [e0, ea, eb]
    simp
  have hne : trianglePoint (stdFace i x) ≠ 0 := fun h0 => by
    rw [hp, mul_eq_zero] at h0
    have := congrArg Complex.re (h0.resolve_left (Complex.exp_ne_zero _))
    simp [Complex.exp_re] at this
    have hs : x.1 0 + x.1 1 = 1 := (Fin.sum_univ_two fun k => x.1 k).symm.trans x.2.2
    have hcos : 0 < Real.cos ((β - α) / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨(abs_lt.1 hd).1.trans_le' (by linarith), (abs_lt.1 hd).2⟩
    nlinarith
  refine ⟨‖trianglePoint (stdFace i x)‖⁻¹, inv_pos.2 (norm_pos_iff.2 hne), ?_⟩
  have hn := norm_discSimplex_face i x
  rw [show SingularSubdivision.face 1 i x = stdFace i x from rfl, norm_discSimplex] at hn
  rw [← hp]
  show ((1 - 3 * min ((stdFace i x).1 0) (min ((stdFace i x).1 1) ((stdFace i x).1 2))) /
    ‖trianglePoint (stdFace i x)‖) • trianglePoint (stdFace i x) = _
  rw [hn, Complex.real_smul, one_div]

/-- **The direction turns once along the boundary of the identical disc.** -/
theorem turn_boundary_discClass_id :
    turn direction ((relativeHomology.boundary ℤ (univ : Set ℂ) ({0}ᶜ : Set ℂ) (subset_univ _) 1).hom
      (discClass ({0}ᶜ : Set ℂ) fun z => z)) = 2 * Real.pi := by
  have hL : MapsTo (fun z : ℂ => z) (sphere 0 1) ({0}ᶜ : Set ℂ) := fun z hz h0 => by
    simp only [mem_singleton_iff] at h0
    simp [h0] at hz
  let s : C(stdSimplex ℝ (Fin 3), ℂ) := ⟨discSimplex, continuous_discSimplex⟩
  have hface : ∀ (i : Fin 3) (x : stdSimplex ℝ (Fin 2)), s (stdFace i x) ∈ ({0}ᶜ : Set ℂ) :=
    fun i x => hL (mem_sphere_zero_iff_norm.2 (norm_discSimplex_face i x))
  have hdisc : discClass ({0}ᶜ : Set ℂ) (fun z => z) =
      relativeHomology.ofSimplex ℤ univ ({0}ᶜ : Set ℂ) (subset_univ _) 2 s := by
    rw [discClass, dif_pos ⟨continuous_discSimplex, hL⟩]
  rw [hdisc, relativeHomology.boundary_ofSimplex ℤ _ _ _ 1 s (fun x => mem_univ _) hface,
    turn_cycleClass direction _ (isCycle_of_map_eq_d ℤ
      (pairShortComplex_shortExact ℤ univ ({0}ᶜ : Set ℂ) (subset_univ _)) 1 _ _
      (inclusionChainMap_sum_faces ℤ univ _ (subset_univ _) 1 s (fun x => mem_univ _) hface)),
    Fin.sum_univ_three]
  have hA : ∀ (i : Fin 3) (a b : Fin 3) (α β : ℝ), i.succAbove 0 = a → i.succAbove 1 = b →
      Complex.exp (2 * Real.pi * ((a : ℕ) : ℂ) / 3 * Complex.I) = Complex.exp (α * Complex.I) →
      Complex.exp (2 * Real.pi * ((b : ℕ) : ℂ) / 3 * Complex.I) = Complex.exp (β * Complex.I) →
      |(β - α) / 2| < Real.pi / 2 →
      turnChain direction (singularChainComplexB.ofSimplex ℤ 1
        (corestrict (s.comp (stdFace i)) ({0}ᶜ : Set ℂ) (hface i))) = β - α := by
    intro i a b α β ha hb hα hβ hd
    refine (turnChain_simplexChain direction
      (corestrict (s.comp (stdFace i)) ({0}ᶜ : Set ℂ) (hface i))).trans ?_
    rw [sweptAngle_chord _ ((α + β) / 2) ((β - α) / 2) hd
      (exists_discSimplex_face i a b α β ha hb hα hβ hd)]
    ring
  have hpi := Real.pi_pos
  simp only [map_add, map_zsmul]
  rw [hA 0 1 2 (2 * Real.pi / 3) (4 * Real.pi / 3) rfl rfl
      (by congr 1; simp only [Fin.val_one]; push_cast; ring) (by congr 1; simp only [Fin.val_two]; push_cast; ring) ?_,
    hA 1 0 2 0 (-(2 * Real.pi / 3)) rfl rfl (by congr 1; simp only [Fin.val_zero]; push_cast; ring) ?_ ?_,
    hA 2 0 1 0 (2 * Real.pi / 3) rfl rfl (by congr 1; simp only [Fin.val_zero]; push_cast; ring)
      (by congr 1; simp only [Fin.val_one]; push_cast; ring) ?_]
  · norm_num
    ring
  · rw [abs_lt]; constructor <;> linarith
  · rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨1, by simp only [Fin.val_two]; push_cast; ring⟩
  · rw [abs_lt]; constructor <;> linarith
  · rw [abs_lt]; constructor <;> linarith

end SkeinsOnBranes
