import Canon.InstantonFloer.Webs.FloerComplex
import Canon.Lemmas.InstantonFloer.Webs.NoPerturbation
import Canon.Lemmas.Quaternion.AdPair
import Mathlib.RingTheory.DedekindDomain.Dvr

/-!
# Curvature in the spin representation

* `FarTopology.Excision.ParallelFrame.apply_eq_sum`: the value of `a` on a vector is the sum of
  its values on the unit vectors.
* `FarTopology.Excision.ParallelFrame.skew_apply`: the coefficients of a skew map are alternating.
* `FarTopology.Excision.ParallelFrame.spin_commutator`: the spin value of a skew map acts on
  imaginary quaternions by the commutator.
* `FarTopology.Excision.ParallelFrame.spinCLM`: the spin value as a linear map.
* `FarTopology.Excision.ParallelFrame.spinCLM_apply`: its values.
* `FarTopology.Excision.ParallelFrame.spin_bracket`: the spin value carries brackets of skew maps
  to brackets.
* `FarTopology.Excision.ParallelFrame.curvature_self`: the curvature is alternating.
* `FarTopology.Excision.ParallelFrame.curvature_eq_zero`: a critical connection for no perturbation
  is flat.
-/

noncomputable section

namespace FarTopology.Excision.ParallelFrame

open scoped Manifold ContDiff Matrix Quaternion Topology
open Set Filter Metric
open InstantonWeb InstantonWeb.FlatModel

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
  have hpm : ∀ a b : ℍ[ℝ], (p : ℍ[ℝ]) * a * star (p : ℍ[ℝ]) * ((p : ℍ[ℝ]) * b * star (p : ℍ[ℝ])) =
      (p : ℍ[ℝ]) * (a * b) * star (p : ℍ[ℝ]) := fun a b => by
    calc (p : ℍ[ℝ]) * a * star (p : ℍ[ℝ]) * ((p : ℍ[ℝ]) * b * star (p : ℍ[ℝ]))
        = (p : ℍ[ℝ]) * a * (star (p : ℍ[ℝ]) * (p : ℍ[ℝ])) * b * star (p : ℍ[ℝ]) := by
          simp only [mul_assoc]
      _ = (p : ℍ[ℝ]) * (a * b) * star (p : ℍ[ℝ]) := by
          rw [(unit_mul_star hn).2, mul_one, mul_assoc (p : ℍ[ℝ]) a b]
  have hk : conjTurn (p : ℍ[ℝ]) (EuclideanSpace.single 2 1) = T (EuclideanSpace.single 2 1) := by
    refine imQuaternion_injective (Eq.trans ?_ third)
    have hij : imQuaternion (EuclideanSpace.single 2 (1 : ℝ)) =
        imQuaternion (EuclideanSpace.single 0 1) * imQuaternion (EuclideanSpace.single 1 1) := by
      ext <;> simp [im_re, im_imI, im_imJ, im_imK, Quaternion.re_mul, Quaternion.imI_mul,
          Quaternion.imJ_mul,
        Quaternion.imK_mul]
    rw [(liftsRotation_conjTurn hn).2, hij, ← hpm,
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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S U w : Set M}
  {A : BifoldAtlas 3 I M S}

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

end FarTopology.Excision.ParallelFrame

end
