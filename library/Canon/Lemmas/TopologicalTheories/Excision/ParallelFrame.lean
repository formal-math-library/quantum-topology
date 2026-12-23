/-
Parallel frames of flat connections of bifold bundles in charts that fill Euclidean space.
-/
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Canon.InstantonFloer.Webs.FloerComplex
import Canon.Lemmas.Gauge.TorsionExistence.RayTransport
import Canon.Lemmas.InstantonFloer.Webs.NoPerturbation
import Canon.Lemmas.InstantonFloer.Webs.FlatModel
import Canon.Lemmas.Quaternion.AdPair

/-!
# Parallel frames of flat connections

In a chart whose domain is the whole space a flat connection has a frame that it carries along,
and this frame is the rotation of a unit quaternion that depends continuously on the point.  Two
such frames differ by a locally constant rotation.

## Main results

* `FarTopology.Excision.ParallelFrame.exists_primitive_univ`: primitives on the whole space.
* `FarTopology.Excision.ParallelFrame.exists_frame`: the frame and the quaternions over it.
* `FarTopology.Excision.ParallelFrame.change_eq`: two frames differ by a constant on connected
  overlaps.
-/

noncomputable section

namespace FarTopology.Excision.ParallelFrame

open scoped Manifold ContDiff Matrix Quaternion Topology
open Set Filter Metric
open InstantonWeb InstantonWeb.FlatModel

/-! ### Quaternions over rotations -/

/-- The imaginary part of a quaternion as a vector. -/
def vecPart (q : ℍ[ℝ]) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![q.imI, q.imJ, q.imK]

/-- An imaginary quaternion is read back from its vector. -/
theorem imQuaternion_vecPart {q : ℍ[ℝ]} (h : q.re = 0) : imQuaternion (vecPart q) = q := by
  ext <;> simp [vecPart, h, im_re, im_imI, im_imJ, im_imK]

/-- A vector is determined by its imaginary quaternion. -/
theorem imQuaternion_injective : Function.Injective imQuaternion := fun v w h =>
  coord_ext fun k => by
  fin_cases k
  · simpa [im_imI, im_imJ, im_imK] using congrArg (fun q : ℍ[ℝ] => q.imI) h
  · simpa [im_imI, im_imJ, im_imK] using congrArg (fun q : ℍ[ℝ] => q.imJ) h
  · simpa [im_imI, im_imJ, im_imK] using congrArg (fun q : ℍ[ℝ] => q.imK) h

/-- Conjugation by a quaternion keeps the imaginary quaternions. -/
theorem re_conj (u : ℍ[ℝ]) (v : EuclideanSpace ℝ (Fin 3)) :
    (u * imQuaternion v * star u).re = 0 := by
  simp [im_re, im_imI, im_imJ, im_imK, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul]
  ring

/-- Conjugation by a quaternion on vectors. -/
def conjTurn (u : ℍ[ℝ]) : End3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => vecPart (u * imQuaternion v * star u)
      map_add' := fun v w => coord_ext fun k => by
        fin_cases k <;>
          simp [vecPart, im_re, im_imI, im_imJ, im_imK, Quaternion.re_mul, Quaternion.imI_mul,
              Quaternion.imJ_mul,
            Quaternion.imK_mul] <;> ring
      map_smul' := fun c v => coord_ext fun k => by
        fin_cases k <;>
          simp [vecPart, im_re, im_imI, im_imJ, im_imK, Quaternion.re_mul, Quaternion.imI_mul,
              Quaternion.imJ_mul,
            Quaternion.imK_mul] <;> ring }

/-- The value of the conjugation. -/
theorem conjTurn_apply (u : ℍ[ℝ]) (v : EuclideanSpace ℝ (Fin 3)) :
    conjTurn u v = vecPart (u * imQuaternion v * star u) := rfl

/-- A unit quaternion lies over its conjugation. -/
theorem liftsRotation_conjTurn {u : ℍ[ℝ]} (h : ‖u‖ = 1) : LiftsRotation u (conjTurn u) :=
  ⟨h, fun v => by rw [conjTurn_apply, imQuaternion_vecPart (re_conj u v)]⟩

/-- A unit quaternion times its conjugate is one. -/
theorem unit_mul_star {q : ℍ[ℝ]} (h : ‖q‖ = 1) : q * star q = 1 ∧ star q * q = 1 := by
  constructor <;>
    simp [Quaternion.self_mul_star, Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, h]

/-- The product of quaternions over two rotations lies over the product. -/
theorem lifts_mul {p q : ℍ[ℝ]} {S T : End3} (hp : LiftsRotation p S) (hq : LiftsRotation q T) :
    LiftsRotation (p * q) (S * T) :=
  ⟨by rw [norm_mul, hp.1, hq.1, one_mul], fun v => by
    rw [show (S * T) v = S (T v) from rfl, hp.2, hq.2, star_mul]
    simp only [mul_assoc]⟩

/-- The two quaternions over one map of vectors are the same up to sign, and the map is unique. -/
theorem eq_of_lifts {q : ℍ[ℝ]} {S T : End3} (hS : LiftsRotation q S) (hT : LiftsRotation q T) :
    S = T :=
  ContinuousLinearMap.ext fun v => imQuaternion_injective ((hS.2 v).trans (hT.2 v).symm)

/-- A map with a quaternion over it preserves lengths. -/
theorem star_mul_self_of_lifts {q : ℍ[ℝ]} {T : End3} (h : LiftsRotation q T) : star T * T = 1 := by
  refine (ContinuousLinearMap.norm_map_iff_adjoint_comp_self T).1 fun v => ?_
  have hn : ∀ z : EuclideanSpace ℝ (Fin 3), ‖imQuaternion z‖ = ‖z‖ := fun z => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, sq,
      ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', Fin.sum_univ_three]
    simp [im_re, im_imI, im_imJ, im_imK]
  rw [← hn, h.2, norm_mul, norm_mul, norm_star, h.1, one_mul, mul_one, hn]

/-- The conjugate quaternion lies over the adjoint map, which is the inverse. -/
theorem lifts_star {q : ℍ[ℝ]} {T : End3} (h : LiftsRotation q T) :
    LiftsRotation (star q) (star T) ∧ T * star T = 1 := by
  have hs : LiftsRotation (star q) (conjTurn (star q)) :=
    liftsRotation_conjTurn (by rw [norm_star, h.1])
  have h1 : LiftsRotation (1 : ℍ[ℝ]) (conjTurn (star q) * T) := by
    simpa [(unit_mul_star h.1).2] using lifts_mul hs h
  have h2 : LiftsRotation (1 : ℍ[ℝ]) (T * conjTurn (star q)) := by
    simpa [(unit_mul_star h.1).1] using lifts_mul h hs
  have e1 : conjTurn (star q) * T = 1 := eq_of_lifts h1 liftsRotation_one
  have e2 : T * conjTurn (star q) = 1 := eq_of_lifts h2 liftsRotation_one
  have e : star T = conjTurn (star q) :=
    calc star T = star T * (T * conjTurn (star q)) := by rw [e2, mul_one]
      _ = conjTurn (star q) := by rw [← mul_assoc, star_mul_self_of_lifts h, one_mul]
  exact ⟨e ▸ hs, e ▸ e2⟩

/-- Every rotation has a unit quaternion over it. -/
theorem exists_lifts {T : End3} (h : IsRotation T) : ∃ q, LiftsRotation q T := by
  set M : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun k l => T (EuclideanSpace.single l 1) k with hM
  have hd : M.det = 1 := by
    rw [← h.2, ContinuousLinearMap.det,
      ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
    congr 1
  have ho : Mᵀ * M = 1 := by
    ext k l
    have e := congrArg (fun S : End3 => inner ℝ (EuclideanSpace.single k (1 : ℝ))
      (S (EuclideanSpace.single l 1))) h.1
    rw [show (star T * T) (EuclideanSpace.single l 1) =
      ContinuousLinearMap.adjoint T (T (EuclideanSpace.single l 1)) from rfl,
      ContinuousLinearMap.adjoint_inner_right] at e
    simpa [hM, Matrix.mul_apply, Matrix.one_apply, PiLp.inner_apply, Fin.sum_univ_three,
      mul_comm, Pi.single_apply, eq_comm] using e
  have ha : Mᵀ = M.adjugate := by
    calc Mᵀ = Mᵀ * (M * M.adjugate) := by rw [Matrix.mul_adjugate, hd, one_smul, mul_one]
      _ = M.adjugate := by rw [← mul_assoc, ho, one_mul]
  set c : Fin 3 → ℍ[ℝ] := fun l => imQuaternion (T (EuclideanSpace.single l 1)) with hc
  have hcd : ∀ l k, c l * c k + c k * c l = ((-2 * (if l = k then 1 else 0) : ℝ) : ℍ[ℝ]) :=
    fun l k => by
      have e := congrFun (congrFun ho l) k
      simp [hM, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] at e
      rcases eq_or_ne l k with rfl | hlk
      · rw [if_pos rfl] at e ⊢
        ext <;> simp [hc, im_re, im_imI, im_imJ, im_imK, Quaternion.re_mul, Quaternion.imI_mul,
          Quaternion.imJ_mul, Quaternion.imK_mul] <;> linarith
      · rw [if_neg hlk] at e ⊢
        ext <;> simp [hc, im_re, im_imI, im_imJ, im_imK, Quaternion.re_mul, Quaternion.imI_mul,
          Quaternion.imJ_mul, Quaternion.imK_mul] <;> linarith
  have sq : ∀ l, c l * c l = -1 := fun l => by
    have e := hcd l l
    rw [if_pos rfl, mul_one, ← two_smul ℝ] at e
    refine (smul_right_injective (ℍ[ℝ]) (two_ne_zero : (2 : ℝ) ≠ 0)) (e.trans ?_)
    ext <;> simp
  have anti : c 0 * c 1 = -(c 1 * c 0) := eq_neg_of_add_eq_zero_left (by simpa using hcd 0 1)
  have third : c 0 * c 1 = c 2 := by
    have h0 := congrFun (congrFun ha 2) 0
    have h1 := congrFun (congrFun ha 2) 1
    have h2 := congrFun (congrFun ha 2) 2
    have h01 := congrFun (congrFun ho 0) 1
    simp [Matrix.adjugate_fin_three, hM] at h0 h1 h2
    simp [Matrix.mul_apply, Fin.sum_univ_three, hM] at h01
    ext <;> simp [hc, im_re, im_imI, im_imJ, im_imK, Quaternion.re_mul, Quaternion.imI_mul,
        Quaternion.imJ_mul,
      Quaternion.imK_mul] <;> linarith
  obtain ⟨p, hp⟩ := Quaternion.exists_adPair_eq (r := (c 0, c 1)) ⟨sq 0, sq 1, anti⟩
  have hn : ‖(p : ℍ[ℝ])‖ = 1 := by simp
  have hi : conjTurn (p : ℍ[ℝ]) (EuclideanSpace.single 0 1) = T (EuclideanSpace.single 0 1) := by
    refine imQuaternion_injective (((liftsRotation_conjTurn hn).2 _).trans ?_)
    refine Eq.trans ?_ (congrArg Prod.fst hp)
    simp only [Quaternion.adPair]
    congr 2
  have hj : conjTurn (p : ℍ[ℝ]) (EuclideanSpace.single 1 1) = T (EuclideanSpace.single 1 1) := by
    refine imQuaternion_injective (((liftsRotation_conjTurn hn).2 _).trans ?_)
    refine Eq.trans ?_ (congrArg Prod.snd hp)
    simp only [Quaternion.adPair]
    congr 2
  have hk : conjTurn (p : ℍ[ℝ]) (EuclideanSpace.single 2 1) = T (EuclideanSpace.single 2 1) := by
    refine imQuaternion_injective (Eq.trans ?_ third)
    have hij : imQuaternion (EuclideanSpace.single 2 (1 : ℝ)) =
        imQuaternion (EuclideanSpace.single 0 1) * imQuaternion (EuclideanSpace.single 1 1) := by
      ext <;> simp [im_re, im_imI, im_imJ, im_imK, Quaternion.re_mul, Quaternion.imI_mul,
          Quaternion.imJ_mul,
        Quaternion.imK_mul]
    have hmul : ∀ a b : ℍ[ℝ], (p : ℍ[ℝ]) * a * star (p : ℍ[ℝ]) *
        ((p : ℍ[ℝ]) * b * star (p : ℍ[ℝ])) = (p : ℍ[ℝ]) * (a * b) * star (p : ℍ[ℝ]) := fun a b =>
      calc (p : ℍ[ℝ]) * a * star (p : ℍ[ℝ]) * ((p : ℍ[ℝ]) * b * star (p : ℍ[ℝ]))
          = (p : ℍ[ℝ]) * a * (star (p : ℍ[ℝ]) * (p : ℍ[ℝ])) * b * star (p : ℍ[ℝ]) := by
            simp only [mul_assoc]
        _ = (p : ℍ[ℝ]) * (a * b) * star (p : ℍ[ℝ]) := by
            rw [(unit_mul_star hn).2, mul_one, mul_assoc (p : ℍ[ℝ]) a b]
    rw [(liftsRotation_conjTurn hn).2, hij, ← hmul,
      ← (liftsRotation_conjTurn hn).2, ← (liftsRotation_conjTurn hn).2, hi, hj]
  refine ⟨p, ?_⟩
  rw [show T = conjTurn (p : ℍ[ℝ]) from ?_]
  · exact liftsRotation_conjTurn hn
  · refine ContinuousLinearMap.coe_inj.1
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext fun l => ?_)
    fin_cases l
    · simpa using hi.symm
    · simpa using hj.symm
    · simpa using hk.symm

/-! ### The infinitesimal identities -/

/-- The value of `a` on a vector is the sum of its values on the unit vectors. -/
theorem apply_eq_sum (a : End3) (v : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    a v k = ∑ l, v l * a (EuclideanSpace.single l 1) k := by
  have e : v = ∑ l, v l • EuclideanSpace.single l (1 : ℝ) := coord_ext fun j => by
    simp [Pi.single_apply]
  conv_lhs => rw [e]
  simp [map_sum, map_smul]

/-- The coefficients of a skew map are alternating. -/
theorem skew_apply {a : End3} (h : star a = -a) (k l : Fin 3) :
    a (EuclideanSpace.single l 1) k = -(a (EuclideanSpace.single k 1) l) := by
  have e := congrArg (fun S : End3 => inner ℝ (EuclideanSpace.single k (1 : ℝ))
    (S (EuclideanSpace.single l 1))) h
  rw [show (star a) (EuclideanSpace.single l 1) =
    ContinuousLinearMap.adjoint a (EuclideanSpace.single l 1) from rfl,
    ContinuousLinearMap.adjoint_inner_right] at e
  simp [PiLp.inner_apply] at e
  fin_cases k <;> fin_cases l <;> simp at e ⊢ <;> linarith

/-- The spin value of a skew map acts on imaginary quaternions by the commutator. -/
theorem spin_commutator {a : End3} (h : star a = -a) (v : EuclideanSpace ℝ (Fin 3)) :
    imQuaternion (a v) = spinValue a * imQuaternion v - imQuaternion v * spinValue a := by
  have s := fun k l => skew_apply h k l
  have sd : ∀ k, a (EuclideanSpace.single k 1) k = 0 := fun k => by linarith [s k k]
  ext <;> simp [im_re, im_imI, im_imJ, im_imK, spin_re, spin_imI, spin_imJ, spin_imK,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    apply_eq_sum a v, Fin.sum_univ_three, sd, s 0 1, s 1 2, s 2 0] <;> ring

/-- The spin value as a linear map. -/
def spinCLM : End3 →L[ℝ] ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap
    { toFun := spinValue
      map_add' := fun a b => by ext <;> simp [spin_re, spin_imI, spin_imJ, spin_imK, add_div]
      map_smul' := fun c a => by
        ext <;> simp [spin_re, spin_imI, spin_imJ, spin_imK, mul_div_assoc] }

/-- Its values. -/
theorem spinCLM_apply (a : End3) : spinCLM a = spinValue a := rfl

/-- The spin value carries brackets of skew maps to brackets. -/
theorem spin_bracket {a b : End3} (ha : star a = -a) (hb : star b = -b) :
    spinValue (a * b - b * a) = spinValue a * spinValue b - spinValue b * spinValue a := by
  have hm : ∀ (S T : End3) (k l : Fin 3), S (T (EuclideanSpace.single l 1)) k =
      ∑ j, T (EuclideanSpace.single l 1) j * S (EuclideanSpace.single j 1) k :=
    fun S T k l => apply_eq_sum S _ k
  have s := fun k l => skew_apply ha k l
  have t := fun k l => skew_apply hb k l
  have sd : ∀ k, a (EuclideanSpace.single k 1) k = 0 := fun k => by linarith [s k k]
  have td : ∀ k, b (EuclideanSpace.single k 1) k = 0 := fun k => by linarith [t k k]
  ext <;>
    simp [spin_re, spin_imI, spin_imJ, spin_imK, Quaternion.re_mul, Quaternion.imI_mul,
        Quaternion.imJ_mul,
      Quaternion.imK_mul, hm, Fin.sum_univ_three, sd, td, s 0 1, s 1 2, s 2 0, t 0 1, t 1 2,
      t 2 0] <;> ring

/-! ### Primitives on the whole space -/

/-- The conjugate of a real multiple of a quaternion is that multiple of the conjugate. -/
local instance starModule_quaternion : StarModule ℝ ℍ[ℝ] :=
  ⟨fun r q => by simp [Quaternion.star_smul]⟩


/-- A flat skew one-form on the whole space has a unitary primitive there. -/
theorem exists_primitive_univ {a : Coord 3 → Coord 3 →L[ℝ] ℍ[ℝ]} (ha : ContDiff ℝ ∞ a)
    (hskew : ∀ x v, star (a x v) = -a x v)
    (hflat : ∀ x u v,
      fderiv ℝ a x u v - fderiv ℝ a x v u + (a x u * a x v - a x v * a x u) = 0) :
    ∃ g : Coord 3 → ℍ[ℝ], ∀ y, ‖g y‖ = 1 ∧
      HasFDerivAt g ((ContinuousLinearMap.mul ℝ ℍ[ℝ] (g y)).comp (a y)) y := by
  have hex : ∀ n : ℕ, ∃ g : Coord 3 → ℍ[ℝ], g 0 = 1 ∧ ∀ y ∈ ball (0 : Coord 3) (n + 1),
      ‖g y‖ = 1 ∧ HasFDerivAt g ((ContinuousLinearMap.mul ℝ ℍ[ℝ] (g y)).comp (a y)) y := fun n => by
    obtain ⟨g, -, hg⟩ := Gauge.exists_unitary_primitive (c := (0 : Coord 3))
      (r := (n : ℝ) + 1) (R := (n : ℝ) + 2) (by linarith) ha.contDiffOn (fun x _ => hskew x)
      (fun x _ => hflat x)
    have h0 := hg 0 (mem_ball_self (by positivity))
    have hone : ∀ {q : ℍ[ℝ]}, q * star q = 1 → ‖q‖ = 1 := fun {q} e => by
      have := congrArg norm e
      rw [norm_mul, norm_star, norm_one] at this
      nlinarith [norm_nonneg q]
    refine ⟨fun y => star (g 0) * g y, h0.2.1, fun y hy => ⟨?_, ?_⟩⟩
    · rw [norm_mul, norm_star, hone h0.1, hone (hg y hy).1, one_mul]
    · refine ((hg y hy).2.2.const_mul (star (g 0))).congr_fderiv ?_
      ext v : 1
      simp [mul_assoc]
  choose g hg0 hg using hex
  have agree : ∀ (n m : ℕ) (y : Coord 3), y ∈ ball (0 : Coord 3) (n + 1) →
      y ∈ ball (0 : Coord 3) (m + 1) → g n y = g m y := by
    intro n m y hn hm
    have hd : ∀ z ∈ ball (0 : Coord 3) (n + 1) ∩ ball (0 : Coord 3) (m + 1),
        HasFDerivWithinAt (fun z => g n z * star (g m z)) (0 : Coord 3 →L[ℝ] ℍ[ℝ])
          (ball (0 : Coord 3) (n + 1) ∩ ball (0 : Coord 3) (m + 1)) z := fun z hz => by
      refine (((hg n z hz.1).2.mul' (hg m z hz.2).2.star).congr_fderiv ?_).hasFDerivWithinAt
      ext v : 1
      simp [hskew z v, mul_assoc]
    have h0 : (0 : Coord 3) ∈ ball (0 : Coord 3) (n + 1) ∩ ball (0 : Coord 3) (m + 1) :=
      ⟨mem_ball_self (by positivity), mem_ball_self (by positivity)⟩
    have h := ((convex_ball (0 : Coord 3) ((n : ℝ) + 1)).inter
      (convex_ball (0 : Coord 3) ((m : ℝ) + 1))).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (C := 0) hd (fun z _ => by simp) h0 ⟨hn, hm⟩
    simp [hg0, sub_eq_zero] at h
    calc g n y = g n y * (star (g m y) * g m y) := by
          rw [(unit_mul_star (hg m y hm).1).2, mul_one]
      _ = g m y := by rw [← mul_assoc, h, one_mul]
  have hmem : ∀ y : Coord 3, y ∈ ball (0 : Coord 3) ((⌈‖y‖⌉₊ : ℝ) + 1) := fun y => by
    rw [mem_ball_zero_iff]
    linarith [Nat.le_ceil ‖y‖]
  refine ⟨fun y => g ⌈‖y‖⌉₊ y, fun y => ⟨(hg _ y (hmem y)).1, ?_⟩⟩
  refine (hg _ y (hmem y)).2.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds (hmem y)] with z hz
  exact agree _ _ z (hmem z) hz

/-! ### Flat connections in charts -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S U w : Set M}
  {A : BifoldAtlas 3 I M S}

/-- The terms of the derivative of a change of parallel frames cancel. -/
theorem cancel_terms {R : Type*} [Ring R] (s h b J T : R) :
    s * h * -(b * T) + (s * (h * b - J * h) + -(s * -J) * h) * T = 0 := by
  noncomm_ring

/-- The curvature is alternating. -/
theorem curvature_self (B : FrameOneForm A) (i : A.Index) (x : Coord 3) (μ : Fin 3) :
    curvature B i x μ μ = 0 := by
  simp [curvature]

/-- A critical connection for no perturbation is flat. -/
theorem curvature_eq_zero {P : BifoldBundle A} (g : BifoldMetric A) (L : SpinLift P (U \ (S ∪ w)))
    {B : FrameOneForm A} (hB : B ∈ criticalForms g ([] : Perturbation A U w) L) {i : A.Index}
    {x : Coord 3} (hx : x ∈ A.domain i) (μ ν : Fin 3) : curvature B i x μ ν = 0 := by
  have hv : ∀ a, starTwo g (curvature B) i x a = 0 := fun a => by
    have := congrFun (hB.2 i x hx) a
    simpa [vectorField, gradient_nil_eq] using this
  set G := g.gram i x
  have hG : G.PosDef := g.posDef_gram i x hx
  have hs : (Real.sqrt G.det)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hG.det_pos).ne'
  have hsum : ∀ a, ∑ d, G a d • curvature B i x (d + 1) (d + 2) = 0 := fun a =>
    ((smul_eq_zero (R := ℝ) (M := End3)).1 (hv a)).resolve_left hs
  have hd : ∀ e, curvature B i x (e + 1) (e + 2) = 0 := fun e => by
    have h1 : ∑ a, G⁻¹ e a • ∑ d, G a d • curvature B i x (d + 1) (d + 2) = 0 :=
      Finset.sum_eq_zero fun a _ => by rw [hsum a]; exact smul_zero_end _
    simp only [Finset.smul_sum, smul_smul] at h1
    rw [Finset.sum_comm] at h1
    simp only [← Finset.sum_smul, ← Matrix.mul_apply,
      Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.2 hG.det_pos.ne')] at h1
    simpa [Matrix.one_apply, ite_smul, zero_smul_end] using h1
  have anti : ∀ a b, curvature B i x b a = -curvature B i x a b := fun a b => by
    simp only [curvature]
    abel
  have d0 : curvature B i x 1 2 = 0 := hd 0
  have d1 : curvature B i x 2 0 = 0 := hd 1
  have d2 : curvature B i x 0 1 = 0 := hd 2
  fin_cases μ <;> fin_cases ν
  all_goals first
    | exact d0 | exact d1 | exact d2
    | exact (anti 1 2).trans (by rw [d0, neg_zero])
    | exact (anti 2 0).trans (by rw [d1, neg_zero])
    | exact (anti 0 1).trans (by rw [d2, neg_zero])
    | exact (curvature_self B _ _ _)

/-- In a chart filling space a flat connection has a parallel frame, with unit quaternions over
it that depend continuously on the point. -/
theorem exists_frame {P : BifoldBundle A} {B : FrameOneForm A} (hB : P.IsConnection B)
    {i : A.Index} (hi : A.domain i = univ) (hflat : ∀ x μ ν, curvature B i x μ ν = 0) :
    ∃ (u : Coord 3 → ℍ[ℝ]) (τ : Coord 3 → End3), Continuous u ∧ Differentiable ℝ τ ∧
      (∀ x, LiftsRotation (u x) (τ x)) ∧ ∀ x μ, pderiv μ τ x = -(B i x μ * τ x) := by
  have hc : ∀ μ, ContDiff ℝ ∞ fun x => B i x μ := fun μ =>
    contDiffOn_univ.1 (hi ▸ hB.1 i μ)
  have hsk : ∀ x μ, star (B i x μ) = -B i x μ := hB.2.2.1 i
  set a : Coord 3 → Coord 3 →L[ℝ] ℍ[ℝ] := fun x => ∑ μ,
    (EuclideanSpace.proj (𝕜 := ℝ) μ).smulRight (spinCLM (B i x μ)) with ha
  have hterm : ∀ μ, ContDiff ℝ ∞ fun x =>
      (EuclideanSpace.proj (𝕜 := ℝ) μ).smulRight (spinCLM (B i x μ)) := fun μ =>
    (ContinuousLinearMap.smulRightL ℝ (Coord 3) ℍ[ℝ] (EuclideanSpace.proj μ)).contDiff.comp
      (spinCLM.contDiff.comp (hc μ))
  have hac : ContDiff ℝ ∞ a := ContDiff.sum fun μ _ => hterm μ
  have hav : ∀ x v, a x v = ∑ μ, v μ • spinValue (B i x μ) := fun x v => by
    simp [ha, spinCLM_apply]
  have hask : ∀ x v, star (a x v) = -a x v := fun x v => by
    refine Quaternion.star_eq_neg.2 ?_
    simp [hav, Fin.sum_univ_three, spin_re]
  have hfl : ∀ x u v,
      fderiv ℝ a x u v - fderiv ℝ a x v u + (a x u * a x v - a x v * a x u) = 0 := by
    intro x u v
    have hd : ∀ p q : Coord 3,
        fderiv ℝ a x p q = ∑ μ, q μ • ∑ ν, p ν • spinValue (pderiv ν (fun y => B i y μ) x) := by
      intro p q
      have e : (fun y => a y q) = fun y => ∑ μ, q μ • spinCLM (B i y μ) := funext fun y => by
        simp [hav, spinCLM_apply]
      have h1 : fderiv ℝ (fun y => a y q) x p = fderiv ℝ a x p q := by
        rw [fderiv_clm_apply (hac.differentiable (by simp) x) (differentiableAt_const q)]
        simp
      rw [← h1, e]
      have h2 : HasFDerivAt (fun y => ∑ μ, q μ • spinCLM (B i y μ))
          (∑ μ, q μ • spinCLM.comp (fderiv ℝ (fun y => B i y μ) x)) x :=
        HasFDerivAt.fun_sum fun μ _ => (spinCLM.hasFDerivAt.comp x
          ((hc μ).differentiable (by simp) x).hasFDerivAt).const_smul (q μ)
      rw [h2.fderiv]
      simp only [_root_.sum_apply, _root_.smul_apply,
        ContinuousLinearMap.comp_apply]
      refine Finset.sum_congr rfl fun μ _ => congrArg (q μ • ·) ?_
      have ep : p = ∑ ν, p ν • EuclideanSpace.single ν (1 : ℝ) := coord_ext fun k => by
        simp [Pi.single_apply]
      conv_lhs => rw [ep]
      simp [map_sum, map_smul, pderiv, spinCLM_apply]
    have hbr : ∀ μ ν, spinValue (pderiv μ (fun y => B i y ν) x) -
        spinValue (pderiv ν (fun y => B i y μ) x) +
          (spinValue (B i x μ) * spinValue (B i x ν) -
            spinValue (B i x ν) * spinValue (B i x μ)) = 0 := fun μ ν => by
      rw [← spin_bracket (hsk x μ) (hsk x ν), ← spinCLM_apply, ← spinCLM_apply, ← spinCLM_apply,
        ← map_sub, ← map_add]
      exact (congrArg spinCLM (hflat x μ ν)).trans (map_zero _)
    have h01 := hbr 0 1
    have h02 := hbr 0 2
    have h12 := hbr 1 2
    simp only [hd, hav, Fin.sum_univ_three, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      smul_add, smul_smul]
    linear_combination (norm := module) (u 0 * v 1 - u 1 * v 0) • h01 +
      (u 0 * v 2 - u 2 * v 0) • h02 + (u 1 * v 2 - u 2 * v 1) • h12
  obtain ⟨g, hg⟩ := exists_primitive_univ hac hask hfl
  set u : Coord 3 → ℍ[ℝ] := fun x => star (g x)
  have hud : ∀ x, HasFDerivAt u
      (-((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (u x)).comp (a x)) x := fun x => by
    refine ((hg x).2.star).congr_fderiv ?_
    ext v : 1
    simp [u, hask x v]
  have huc : Differentiable ℝ u := fun x => (hud x).differentiableAt
  have hvec : ∀ w x, HasFDerivAt (fun y => conjTurn (u y) w)
      ((-1 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight
          (B i x 0 (conjTurn (u x) w)) +
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight (B i x 1 (conjTurn (u x) w)) +
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight (B i x 2 (conjTurn (u x) w)))) x := by
    intro w x
    let V : ℍ[ℝ] →L[ℝ] EuclideanSpace ℝ (Fin 3) := LinearMap.toContinuousLinearMap
      { toFun := vecPart
        map_add' := fun p q => coord_ext fun k => by fin_cases k <;> simp [vecPart]
        map_smul' := fun c q => coord_ext fun k => by fin_cases k <;> simp [vecPart] }
    have h := V.hasFDerivAt.comp x (((hud x).mul_const' (imQuaternion w)).mul' (hud x).star)
    refine h.congr_fderiv ?_
    ext v : 1
    have hn : ‖u x‖ = 1 := by simp [u, (hg x).1]
    have hX := (liftsRotation_conjTurn hn).2 w
    refine imQuaternion_injective ?_
    simp only [ContinuousLinearMap.comp_apply, _root_.add_apply,
      _root_.smul_apply, _root_.neg_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply',
      ContinuousLinearMap.smulRight_apply]
    have key : imQuaternion ((-1 : ℝ) • (v 0 • B i x 0 (conjTurn (u x) w) +
        v 1 • B i x 1 (conjTurn (u x) w) + v 2 • B i x 2 (conjTurn (u x) w))) =
        -(a x v * (u x * imQuaternion w * star (u x)) -
          (u x * imQuaternion w * star (u x)) * a x v) := by
      have hlin : ∀ (c : ℝ) (p q : EuclideanSpace ℝ (Fin 3)),
          imQuaternion (c • p) = c • imQuaternion p ∧
            imQuaternion (p + q) = imQuaternion p + imQuaternion q := fun c p q => by
        constructor <;> ext <;> simp [im_re, im_imI, im_imJ, im_imK]
      rw [(hlin _ _ 0).1, (hlin 0 _ _).2, (hlin 0 _ _).2, (hlin _ _ 0).1, (hlin _ _ 0).1,
        (hlin _ _ 0).1, spin_commutator (hsk x 0), spin_commutator (hsk x 1),
        spin_commutator (hsk x 2), hX, hav, Fin.sum_univ_three]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
      module
    rw [show EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) v = v 0 from rfl,
      show EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) v = v 1 from rfl,
      show EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) v = v 2 from rfl, key]
    refine (imQuaternion_vecPart ?_).trans ?_
    · simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
        Quaternion.imK_mul, im_re, im_imI, im_imJ, im_imK, hav, Fin.sum_univ_three, spin_re,
            spin_imI,
        spin_imJ, spin_imK]
      ring
    · simp [star_mul, hask x v, mul_assoc]
      abel
  have hτd : Differentiable ℝ fun x => conjTurn (u x) :=
    by
      have e : (fun x => conjTurn (u x)) = fun x => ∑ l, (EuclideanSpace.proj (𝕜 := ℝ) l).smulRight
          (conjTurn (u x) (EuclideanSpace.single l 1)) := funext fun x =>
        ContinuousLinearMap.ext fun v => coord_ext fun k => by
          rw [apply_eq_sum (conjTurn (u x)) v k]
          simp
      rw [e]
      exact Differentiable.fun_sum fun l _ => fun x => (ContinuousLinearMap.smulRightL ℝ
        (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
          (EuclideanSpace.proj l)).differentiableAt.comp x (hvec _ x).differentiableAt
  refine ⟨u, fun x => conjTurn (u x), huc.continuous, hτd,
    fun x => liftsRotation_conjTurn (by simp [u, (hg x).1]), fun x μ => ?_⟩
  refine ContinuousLinearMap.ext fun w => ?_
  have h1 : fderiv ℝ (fun y => conjTurn (u y) w) x (EuclideanSpace.single μ 1) =
      pderiv μ (fun y => conjTurn (u y)) x w := by
    rw [pderiv, fderiv_clm_apply (hτd x) (differentiableAt_const w)]
    simp
  rw [← h1, (hvec w x).fderiv]
  fin_cases μ <;> simp

/-- Where two charts filling space overlap in a connected set, two parallel frames of one flat
connection differ by a constant. -/
theorem change_eq {P : BifoldBundle A} {B : FrameOneForm A} (hB : P.IsConnection B)
    {i j : A.Index} (hfree : ∀ x, IsFree (A.axes i) x) {τ τ' : Coord 3 → End3}
    (hτ : Differentiable ℝ τ) (hτ' : Differentiable ℝ τ')
    (hd : ∀ x μ, pderiv μ τ x = -(B i x μ * τ x))
    (hd' : ∀ x μ, pderiv μ τ' x = -(B j x μ * τ' x)) {V : Set (Coord 3)}
    {ψ : Coord 3 → Coord 3} (hl : A.IsLift i j V ψ) (hV : IsPreconnected V) {r s : Coord 3}
    (hr : r ∈ V) (hs : s ∈ V) :
    star (τ' (ψ r)) * P.transition i j r (ψ r) * τ r =
      star (τ' (ψ s)) * P.transition i j s (ψ s) * τ s := by
  obtain ⟨h, hhd, hhe⟩ := P.exists_extension i j V ψ hl
  set G : Coord 3 → End3 := fun t => star (τ' (ψ t)) * h t * τ t
  have hψ : ∀ t ∈ V, DifferentiableAt ℝ ψ t := fun t ht =>
    (hl.2.2.2.1.contDiffAt (hl.1.mem_nhds ht)).differentiableAt (by simp)
  have hh : ∀ t ∈ V, DifferentiableAt ℝ h t := fun t ht =>
    (hhd.contDiffAt (hl.1.mem_nhds ht)).differentiableAt (by simp)
  have hG : ∀ t ∈ V, HasFDerivAt G (0 : Coord 3 →L[ℝ] End3) t := fun t ht => by
    have hc := (hτ' (ψ t)).hasFDerivAt.comp t (hψ t ht).hasFDerivAt
    have hG1 := ((hc.star).mul' (hh t ht).hasFDerivAt).mul' (hτ t).hasFDerivAt
    refine hG1.congr_fderiv ?_
    have key : ∀ μ, fderiv ℝ (τ' ∘ ψ) t (EuclideanSpace.single μ 1) =
        -((∑ ν, jacobian ψ t ν μ • B j (ψ t) ν) * τ' (ψ t)) := fun μ => by
      rw [hc.fderiv, ContinuousLinearMap.comp_apply]
      have e : fderiv ℝ ψ t (EuclideanSpace.single μ 1) =
          ∑ ν, jacobian ψ t ν μ • EuclideanSpace.single ν (1 : ℝ) := coord_ext fun k => by
        simp [jacobian, Pi.single_apply]
      simp only [e, map_sum, map_smul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [show fderiv ℝ τ' (ψ t) (EuclideanSpace.single ν 1) = pderiv ν τ' (ψ t) from rfl, hd']
      simp only [smul_neg, neg_inj]
      exact ContinuousLinearMap.ext fun _ => rfl
    refine ContinuousLinearMap.ext fun v => ?_
    have ev : v = ∑ μ, v μ • EuclideanSpace.single μ (1 : ℝ) := coord_ext fun k => by
      simp [Pi.single_apply]
    rw [ev, map_sum, _root_.zero_apply]
    refine Finset.sum_eq_zero fun μ _ => ?_
    rw [map_smul]
    refine (congrArg (v μ • ·) ?_).trans (smul_zero_end _)
    have hlaw := hB.2.2.2 i j V ψ hl t ht (hfree t) μ
    have he : (fun t => P.transition i j t (ψ t)) =ᶠ[𝓝 t] h := by
      filter_upwards [hl.1.mem_nhds ht] with q hq
      exact (hhe q hq (hfree q)).symm
    have k := key μ
    rw [hc.fderiv] at k
    rw [← hhe t ht (hfree t), show pderiv μ (fun t => P.transition i j t (ψ t)) t =
      pderiv μ h t by rw [pderiv, pderiv, he.fderiv_eq]] at hlaw
    simp only [_root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, starL'_apply, smul_eq_mul,
      Function.comp_apply] at k ⊢
    have hsk : star (∑ ν, jacobian ψ t ν μ • B j (ψ t) ν) =
        -∑ ν, jacobian ψ t ν μ • B j (ψ t) ν := by
      have h1 := map_sum (starL' ℝ : End3 ≃L[ℝ] End3)
        (fun ν => jacobian ψ t ν μ • B j (ψ t) ν) Finset.univ
      simp only [map_smul, starL'_apply, hB.2.2.1, smul_neg, Finset.sum_neg_distrib] at h1
      exact h1
    rw [k, show fderiv ℝ τ t (EuclideanSpace.single μ 1) = pderiv μ τ t from rfl, hd,
      show fderiv ℝ h t (EuclideanSpace.single μ 1) = pderiv μ h t from rfl, star_neg, star_mul,
      hsk]
    generalize (∑ ν, jacobian ψ t ν μ • B j (ψ t) ν) = J at hlaw ⊢
    have e : pderiv μ h t = h t * B i t μ - J * h t := by
      rw [hlaw]
      abel
    rw [e]
    simp only [Pi.mul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    exact cancel_terms (star (τ' (ψ t))) (h t) (B i t μ) J (τ t)
  have := hl.1.is_const_of_fderiv_eq_zero hV
    (fun t ht => (hG t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hG t ht).fderiv) hr hs
  rw [← hhe r hr (hfree r), ← hhe s hs (hfree s)]
  exact this

end FarTopology.Excision.ParallelFrame

end
