/-
The two solid tori of the unit sphere of four-space, parametrised by the solid torus.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.Circle

/-!
# The Clifford splitting of the three-sphere

Write a point of the unit sphere of `EuclideanSpace ℝ (Fin 4)` as a pair of complex numbers
`(a, b)` with `|a|² + |b|² = 1`. The parts `|a| ≤ |b|` and `|b| ≤ |a|` of the sphere are solid
tori, parametrised by `D² × S¹` through

* `Complex.cliffordInner (z, v) = (z / √2, √(1 - |z|² / 2) v)` and
* `Complex.cliffordOuter (z, v) = (√(1 - |z|² / 2) v, z / √2)`.

They cover the sphere and meet in the Clifford torus `|a| = |b|`, the image of the boundary torus
under either map; there the two parametrisations differ by the exchange of the two circle
factors: `cliffordInner (u, v) = cliffordOuter (v, u)` for `u`, `v` on the unit circle. So the
meridian of each solid torus is a longitude of the other.

## Main statements

* `Complex.spherePair`: the point of the sphere with complex coordinates `(a, b)`.
* `Complex.cliffordInner_eq_cliffordOuter_iff`: the two parametrisations agree exactly on the
  boundary tori, with the circle factors exchanged.
* `Complex.isClosedEmbedding_cliffordInner`, `Complex.isClosedEmbedding_cliffordOuter`.
* `Complex.range_cliffordInner_union`, `Complex.range_cliffordInner_inter`,
  `Complex.range_cliffordInner_inter'`.
-/

open Metric Set

namespace Complex

/-- The point of the unit sphere of four-space with complex coordinates `(a, b)`, where
`|a|² + |b|² = 1`. -/
noncomputable def spherePair (a b : ℂ) (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨!₂[a.re, a.im, b.re, b.im], by
    rw [mem_sphere_iff_norm, sub_zero, EuclideanSpace.norm_eq, Real.sqrt_eq_one,
      Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at h
    simp
    linarith⟩

/-- Two points of the sphere coincide exactly when they have the same complex coordinates. -/
theorem spherePair_eq_iff {a b a' b' : ℂ} {h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1}
    {h' : ‖a'‖ ^ 2 + ‖b'‖ ^ 2 = 1} : spherePair a b h = spherePair a' b' h' ↔ a = a' ∧ b = b' := by
  constructor
  · intro hh
    have key : ∀ i : Fin 4, (spherePair a b h : EuclideanSpace ℝ (Fin 4)) i =
        (spherePair a' b' h' : EuclideanSpace ℝ (Fin 4)) i := fun i => by rw [hh]
    exact ⟨Complex.ext (key 0) (key 1), Complex.ext (key 2) (key 3)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Every point of the unit sphere of four-space has complex coordinates. -/
theorem exists_spherePair_eq (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ∃ (a b : ℂ) (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1), spherePair a b h = p := by
  have hp : ‖(p : EuclideanSpace ℝ (Fin 4))‖ = 1 := by simp
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four] at hp
  simp only [Real.norm_eq_abs, sq_abs] at hp
  refine ⟨⟨(p : EuclideanSpace ℝ (Fin 4)) 0, (p : EuclideanSpace ℝ (Fin 4)) 1⟩,
    ⟨(p : EuclideanSpace ℝ (Fin 4)) 2, (p : EuclideanSpace ℝ (Fin 4)) 3⟩, ?_, ?_⟩
  · rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only
    linarith
  · apply Subtype.ext
    ext i
    fin_cases i <;> rfl

/-- A map into the sphere given in complex coordinates is continuous when its coordinates
are. -/
theorem continuous_spherePair {X : Type*} [TopologicalSpace X] {a b : X → ℂ}
    (h : ∀ x, ‖a x‖ ^ 2 + ‖b x‖ ^ 2 = 1) (ha : Continuous a) (hb : Continuous b) :
    Continuous fun x => spherePair (a x) (b x) (h x) := by
  refine Continuous.subtype_mk ?_ _
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact Complex.continuous_re.comp ha
  · exact Complex.continuous_im.comp ha
  · exact Complex.continuous_re.comp hb
  · exact Complex.continuous_im.comp hb

/-- The radius `√(1 - |z|² / 2)` of the circle factor over the point `z` of the disc. -/
noncomputable def cliffordRadius (z : closedBall (0 : ℂ) 1) : ℝ := √(1 - ‖(z : ℂ)‖ ^ 2 / 2)

/-- The square of the norm of a point of the closed unit disc is at most one. -/
theorem norm_sq_le_one_of_mem_closedBall (z : closedBall (0 : ℂ) 1) : ‖(z : ℂ)‖ ^ 2 ≤ 1 :=
  pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp z.2)

/-- The square of the radius is `1 - |z|² / 2`. -/
theorem cliffordRadius_sq (z : closedBall (0 : ℂ) 1) :
    cliffordRadius z ^ 2 = 1 - ‖(z : ℂ)‖ ^ 2 / 2 :=
  Real.sq_sqrt (by linarith [norm_sq_le_one_of_mem_closedBall z])

/-- The radius is positive. -/
theorem cliffordRadius_pos (z : closedBall (0 : ℂ) 1) : 0 < cliffordRadius z :=
  Real.sqrt_pos.mpr (by linarith [norm_sq_le_one_of_mem_closedBall z])

/-- The radius depends continuously on the point of the disc. -/
theorem continuous_cliffordRadius : Continuous cliffordRadius := by
  unfold cliffordRadius
  fun_prop

/-- The point `(z / √2, √(1 - |z|² / 2) v)` has norm one. -/
theorem clifford_norm_sq (x : closedBall (0 : ℂ) 1 × Circle) :
    ‖(x.1 : ℂ) / ((√2 : ℝ) : ℂ)‖ ^ 2 + ‖((cliffordRadius x.1 : ℝ) : ℂ) * (x.2 : ℂ)‖ ^ 2 = 1 := by
  rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Circle.norm_coe, mul_one,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.norm_of_nonneg (cliffordRadius_pos x.1).le,
    div_pow, Real.sq_sqrt two_pos.le, cliffordRadius_sq]
  ring

/-- The solid torus `|a| ≤ |b|` of the three-sphere: `(z, v) ↦ (z / √2, √(1 - |z|² / 2) v)`. -/
noncomputable def cliffordInner (x : closedBall (0 : ℂ) 1 × Circle) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  spherePair ((x.1 : ℂ) / ((√2 : ℝ) : ℂ)) (((cliffordRadius x.1 : ℝ) : ℂ) * (x.2 : ℂ))
    (clifford_norm_sq x)

/-- The solid torus `|b| ≤ |a|` of the three-sphere: `(z, v) ↦ (√(1 - |z|² / 2) v, z / √2)`. -/
noncomputable def cliffordOuter (x : closedBall (0 : ℂ) 1 × Circle) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  spherePair (((cliffordRadius x.1 : ℝ) : ℂ) * (x.2 : ℂ)) ((x.1 : ℂ) / ((√2 : ℝ) : ℂ))
    (by rw [add_comm]; exact clifford_norm_sq x)

/-- The first parametrisation is continuous. -/
theorem continuous_cliffordInner : Continuous cliffordInner := by
  unfold cliffordInner
  refine continuous_spherePair _ (by fun_prop) ?_
  exact (Complex.continuous_ofReal.comp (continuous_cliffordRadius.comp continuous_fst)).mul
    (by fun_prop)

/-- The second parametrisation is continuous. -/
theorem continuous_cliffordOuter : Continuous cliffordOuter := by
  unfold cliffordOuter
  refine continuous_spherePair _ ?_ (by fun_prop)
  exact (Complex.continuous_ofReal.comp (continuous_cliffordRadius.comp continuous_fst)).mul
    (by fun_prop)

/-- The pair `(z / √2, √(1 - |z|² / 2) v)` determines `(z, v)`. -/
theorem clifford_pair_injective {x y : closedBall (0 : ℂ) 1 × Circle}
    (h1 : (x.1 : ℂ) / ((√2 : ℝ) : ℂ) = (y.1 : ℂ) / ((√2 : ℝ) : ℂ))
    (h2 : ((cliffordRadius x.1 : ℝ) : ℂ) * (x.2 : ℂ) = ((cliffordRadius y.1 : ℝ) : ℂ) * (y.2 : ℂ)) :
    x = y := by
  have h2' : ((√2 : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]
    exact (Real.sqrt_pos.mpr two_pos).ne'
  have hz : x.1 = y.1 := Subtype.ext (by field_simp at h1; exact h1)
  rw [hz] at h2
  have hr : ((cliffordRadius y.1 : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]
    exact (cliffordRadius_pos y.1).ne'
  exact Prod.ext hz (Circle.ext (mul_left_cancel₀ hr h2))

/-- The first parametrisation is injective. -/
theorem cliffordInner_injective : Function.Injective cliffordInner := fun x y h => by
  obtain ⟨h1, h2⟩ := spherePair_eq_iff.mp h
  exact clifford_pair_injective h1 h2

/-- The second parametrisation is injective. -/
theorem cliffordOuter_injective : Function.Injective cliffordOuter := fun x y h => by
  obtain ⟨h1, h2⟩ := spherePair_eq_iff.mp h
  exact clifford_pair_injective h2 h1

/-- The parametrisation of the solid torus `|a| ≤ |b|` is a closed embedding. -/
theorem isClosedEmbedding_cliffordInner : Topology.IsClosedEmbedding cliffordInner :=
  haveI : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  continuous_cliffordInner.isClosedEmbedding cliffordInner_injective

/-- The parametrisation of the solid torus `|b| ≤ |a|` is a closed embedding. -/
theorem isClosedEmbedding_cliffordOuter : Topology.IsClosedEmbedding cliffordOuter :=
  haveI : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  continuous_cliffordOuter.isClosedEmbedding cliffordOuter_injective

/-- The two parametrisations agree exactly on the boundary tori, with the two circle factors
exchanged. -/
theorem cliffordInner_eq_cliffordOuter_iff {x y : closedBall (0 : ℂ) 1 × Circle} :
    cliffordInner x = cliffordOuter y ↔
      ‖(x.1 : ℂ)‖ = 1 ∧ (y.1 : ℂ) = (x.2 : ℂ) ∧ (y.2 : ℂ) = (x.1 : ℂ) := by
  have hs : (0 : ℝ) < √2 := Real.sqrt_pos.mpr two_pos
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  have hsc : ((√2 : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]; exact hs.ne'
  have hrad : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → cliffordRadius z = 1 / √2 := by
    intro z hz
    have h1 : cliffordRadius z ^ 2 = (1 / √2) ^ 2 := by
      rw [cliffordRadius_sq, hz, div_pow, hs2]; norm_num
    exact (sq_eq_sq₀ (cliffordRadius_pos z).le (by positivity)).mp h1
  unfold cliffordInner cliffordOuter
  rw [spherePair_eq_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have n1 := congrArg norm h1
    have n2 := congrArg norm h2
    rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg hs.le, Real.norm_of_nonneg (cliffordRadius_pos _).le] at n1 n2
    have e1 : ‖(x.1 : ℂ)‖ ^ 2 / 2 = 1 - ‖(y.1 : ℂ)‖ ^ 2 / 2 := by
      rw [← cliffordRadius_sq, ← n1, div_pow, hs2]
    have hx := norm_sq_le_one_of_mem_closedBall x.1
    have hy := norm_sq_le_one_of_mem_closedBall y.1
    have hx1 : ‖(x.1 : ℂ)‖ ^ 2 = 1 := by linarith
    have hy1 : ‖(y.1 : ℂ)‖ ^ 2 = 1 := by linarith
    have hx1' : ‖(x.1 : ℂ)‖ = 1 := by
      have := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [hx1]; norm_num)
      exact this
    have hy1' : ‖(y.1 : ℂ)‖ = 1 := by
      have := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [hy1]; norm_num)
      exact this
    rw [hrad y.1 hy1'] at h1
    rw [hrad x.1 hx1'] at h2
    refine ⟨hx1', ?_, ?_⟩
    · push_cast at h2
      field_simp at h2
      exact h2.symm
    · push_cast at h1
      field_simp at h1
      exact h1.symm
  · rintro ⟨hx, hy1, hy2⟩
    have hy : ‖(y.1 : ℂ)‖ = 1 := by rw [hy1]; exact Circle.norm_coe _
    rw [hrad x.1 hx, hrad y.1 hy, hy1, hy2]
    push_cast
    constructor <;> field_simp

/-- The two solid tori cover the three-sphere. -/
theorem range_cliffordInner_union : range cliffordInner ∪ range cliffordOuter = univ := by
  have hs : (0 : ℝ) < √2 := Real.sqrt_pos.mpr two_pos
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  have hsc : ((√2 : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]; exact hs.ne'
  -- a pair `(a, b)` on the sphere with `|a| ≤ |b|` is `(z / √2, √(1 - |z|² / 2) v)`
  have key : ∀ a b : ℂ, ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 → ‖a‖ ≤ ‖b‖ →
      ∃ x : closedBall (0 : ℂ) 1 × Circle, (x.1 : ℂ) / ((√2 : ℝ) : ℂ) = a ∧
        ((cliffordRadius x.1 : ℝ) : ℂ) * (x.2 : ℂ) = b := by
    intro a b h hab
    have ha : ‖a‖ ^ 2 ≤ 1 / 2 := by
      have := pow_le_pow_left₀ (norm_nonneg a) hab 2
      linarith
    have hb : 0 < ‖b‖ := by
      by_contra hb
      have hb0 : ‖b‖ = 0 := le_antisymm (not_lt.mp hb) (norm_nonneg _)
      have ha0 : ‖a‖ = 0 := le_antisymm (hb0 ▸ hab) (norm_nonneg _)
      rw [ha0, hb0] at h
      norm_num at h
    have hz : ((√2 : ℝ) : ℂ) * a ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le,
        ← sq_le_one_iff₀ (by positivity), mul_pow, hs2]
      linarith
    have hv : b / ((‖b‖ : ℝ) : ℂ) ∈ Submonoid.unitSphere ℂ := by
      rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
        norm_div, Complex.norm_real, norm_norm, div_self hb.ne']
    refine ⟨(⟨_, hz⟩, ⟨_, hv⟩), ?_, ?_⟩
    · change ((√2 : ℝ) : ℂ) * a / ((√2 : ℝ) : ℂ) = a
      field_simp
    · have hr : cliffordRadius ⟨_, hz⟩ = ‖b‖ := by
        have h1 : cliffordRadius ⟨_, hz⟩ ^ 2 = ‖b‖ ^ 2 := by
          rw [cliffordRadius_sq]
          change 1 - ‖((√2 : ℝ) : ℂ) * a‖ ^ 2 / 2 = ‖b‖ ^ 2
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le, mul_pow, hs2]
          linarith
        exact (sq_eq_sq₀ (cliffordRadius_pos _).le hb.le).mp h1
      change ((cliffordRadius ⟨_, hz⟩ : ℝ) : ℂ) * (b / ((‖b‖ : ℝ) : ℂ)) = b
      rw [hr]
      have : ((‖b‖ : ℝ) : ℂ) ≠ 0 := by
        rw [Ne, Complex.ofReal_eq_zero]; exact hb.ne'
      field_simp
  refine eq_univ_of_forall fun p => ?_
  obtain ⟨a, b, h, rfl⟩ := exists_spherePair_eq p
  rcases le_total ‖a‖ ‖b‖ with hab | hab
  · obtain ⟨x, h1, h2⟩ := key a b h hab
    exact Or.inl ⟨x, spherePair_eq_iff.mpr ⟨h1, h2⟩⟩
  · obtain ⟨x, h1, h2⟩ := key b a (by rw [add_comm]; exact h) hab
    exact Or.inr ⟨x, spherePair_eq_iff.mpr ⟨h2, h1⟩⟩

/-- The two solid tori of the three-sphere meet exactly in the image of the boundary torus
`∂D² × S¹` under the first parametrisation. -/
theorem range_cliffordInner_inter :
    range cliffordInner ∩ range cliffordOuter = cliffordInner '' {x | ‖(x.1 : ℂ)‖ = 1} := by
  ext p
  constructor
  · rintro ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
    exact ⟨x, (cliffordInner_eq_cliffordOuter_iff.mp hy.symm).1, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨x, rfl⟩, ⟨(⟨(x.2 : ℂ), mem_closedBall_zero_iff.mpr (Circle.norm_coe x.2).le⟩,
      ⟨(x.1 : ℂ), mem_sphere_zero_iff_norm.mpr hx⟩), ?_⟩⟩
    exact (cliffordInner_eq_cliffordOuter_iff.mpr ⟨hx, rfl, rfl⟩).symm

/-- The two solid tori of the three-sphere meet exactly in the image of the boundary torus
`∂D² × S¹` under the second parametrisation. -/
theorem range_cliffordInner_inter' :
    range cliffordInner ∩ range cliffordOuter = cliffordOuter '' {x | ‖(x.1 : ℂ)‖ = 1} := by
  ext p
  constructor
  · rintro ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
    obtain ⟨-, h1, -⟩ := cliffordInner_eq_cliffordOuter_iff.mp hy.symm
    exact ⟨y, by change ‖(y.1 : ℂ)‖ = 1; rw [h1]; exact Circle.norm_coe _, hy⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨⟨(⟨(y.2 : ℂ), mem_closedBall_zero_iff.mpr (Circle.norm_coe y.2).le⟩,
      ⟨(y.1 : ℂ), mem_sphere_zero_iff_norm.mpr hy⟩), ?_⟩, ⟨y, rfl⟩⟩
    exact cliffordInner_eq_cliffordOuter_iff.mpr ⟨Circle.norm_coe _, rfl, rfl⟩

end Complex
