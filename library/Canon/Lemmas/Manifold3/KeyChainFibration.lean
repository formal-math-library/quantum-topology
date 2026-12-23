/-
The Seifert fibration of a surgery on the key chain.
-/
import Canon.Lemmas.Knot.KeyChainTube
import Canon.Lemmas.Manifold3.SeifertFibred.ExceptionalFibres
import Canon.Lemmas.Manifold3.SeifertFibred.Projection
import Canon.Lemmas.Manifold3.SlamDunk.Basic
import Canon.Lemmas.Manifold3.TorusKnotSurgery.OrbitMap
import Canon.Lemmas.Manifold3.TorusKnotSurgery.ZeroFramedSphere
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.TorusType
import Mathlib.Algebra.Order.Star.Real

/-!
# Surgery on the key chain is Seifert fibred

The sphere is projected onto the 2-sphere by `(u, v) ↦ (2|v| u, |v|² - |u|²)`: off the great
circle `v = 0`, which goes to one point, the point inverses are the circles `u = const`.  A surgery
on the round key chain with coefficient `b/1` on the great circle and `pᵢ/qᵢ`, `pᵢ ≠ 0`, on the
keys carries the projection over to a Seifert fibration over the 2-sphere, in which the core of
the great circle is regular and the cores of the keys have multiplicities `|pᵢ|`.

## Main results

* `Manifold3.KeyChainSurgery.exists_seifertFibration_roundChain`: the round key chain.
* `Manifold3.KeyChainSurgery.exists_seifertFibration_keyChain`: the key chain.
-/

open Set Metric Topology
open scoped Manifold ContDiff
open Manifold3.KeyChain (sphereCoord coSphereCoord coordFun squash squash_zero squash_injective
  contDiff_squash coe_sphereCoord coe_coSphereCoord radicand_pos)
open Manifold3.WeightedAction Knot.KeyChainRound

noncomputable section

namespace Manifold3.KeyChainSurgery

/-! ### The projection -/

/-- The projection of the 3-sphere onto the 2-sphere. -/
def proj (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨!₂[2 * ‖sndCoord x‖ * (fstCoord x).re, 2 * ‖sndCoord x‖ * (fstCoord x).im,
      ‖sndCoord x‖ ^ 2 - ‖fstCoord x‖ ^ 2], by
    rw [mem_sphere_zero_iff_norm, ← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero,
      one_pow, Knot.norm_sq_eq_sum_three]
    simp only [Matrix.cons_val]
    have hu : ‖fstCoord x‖ ^ 2 = (fstCoord x).re ^ 2 + (fstCoord x).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    linear_combination (‖sndCoord x‖ ^ 2 + ‖fstCoord x‖ ^ 2 + 1) * norm_sq_add_norm_sq x -
      4 * ‖sndCoord x‖ ^ 2 * hu⟩

/-- The projection is continuous. -/
theorem continuous_proj : Continuous proj := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  have hu := continuous_fstCoord
  have hv := continuous_sndCoord
  fin_cases i
  · exact (continuous_const.mul hv.norm).mul (Complex.continuous_re.comp hu)
  · exact (continuous_const.mul hv.norm).mul (Complex.continuous_im.comp hu)
  · exact (hv.norm.pow 2).sub (hu.norm.pow 2)

/-- The point inverses of the projection: the great circle and the circles `u = const`. -/
theorem proj_eq_iff (x y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    proj x = proj y ↔ sndCoord x = 0 ∧ sndCoord y = 0 ∨
      sndCoord x ≠ 0 ∧ sndCoord y ≠ 0 ∧ fstCoord x = fstCoord y := by
  have hx := norm_sq_add_norm_sq x
  have hy := norm_sq_add_norm_sq y
  constructor
  · intro h
    have h' := congrArg Subtype.val h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h'
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h'
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h'
    simp only [proj, Matrix.cons_val] at h0 h1 h2
    have hv : ‖sndCoord x‖ = ‖sndCoord y‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)
    by_cases h00 : sndCoord x = 0
    · exact Or.inl ⟨h00, norm_eq_zero.1 (by rw [← hv, h00, norm_zero])⟩
    · have hpos : 0 < ‖sndCoord x‖ := norm_pos_iff.2 h00
      refine Or.inr ⟨h00, norm_pos_iff.1 (hv ▸ hpos), Complex.ext ?_ ?_⟩
      · rw [← hv] at h0
        exact mul_left_cancel₀ (by positivity) h0
      · rw [← hv] at h1
        exact mul_left_cancel₀ (by positivity) h1
  · rintro (⟨hv, hv'⟩ | ⟨-, -, hu⟩)
    · refine Subtype.ext ?_
      ext i
      rw [hv, norm_zero] at hx
      rw [hv', norm_zero] at hy
      have hxy : ‖fstCoord x‖ = ‖fstCoord y‖ :=
        (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)
      fin_cases i <;> simp [proj, hv, hv', hxy]
    · have hv : ‖sndCoord x‖ = ‖sndCoord y‖ :=
        (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by rw [hu] at hx; linarith)
      refine Subtype.ext ?_
      ext i
      fin_cases i <;> simp [proj, hu, hv]

/-- The projection is onto. -/
theorem proj_surjective : Function.Surjective proj := by
  intro P
  have hP : (P : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (P : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 +
      (P : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = 1 := by
    rw [← Knot.norm_sq_eq_sum_three, mem_sphere_zero_iff_norm.1 P.2, one_pow]
  set a := (P : EuclideanSpace ℝ (Fin 3)) 0 with ha
  set b := (P : EuclideanSpace ℝ (Fin 3)) 1 with hb
  set c := (P : EuclideanSpace ℝ (Fin 3)) 2 with hc
  have hc1 : -1 ≤ c := by nlinarith [sq_nonneg a, sq_nonneg b]
  rcases hc1.eq_or_lt with hc0 | hc0
  · refine ⟨ofCoord 1 0 (by simp), Subtype.ext ?_⟩
    have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb0 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    ext i
    have hv : ∀ h, sndCoord (ofCoord (1 : ℂ) 0 h) = 0 := fun h => Complex.ext rfl rfl
    fin_cases i <;> simp [proj, hv, ← ha, ← hb, ← hc, ha0, hb0, ← hc0]
  · set s := √((1 + c) / 2) with hs
    have hs0 : 0 < s := Real.sqrt_pos.2 (by linarith)
    have hs2 : s ^ 2 = (1 + c) / 2 := Real.sq_sqrt (by linarith)
    have hn : ‖(⟨a / (2 * s), b / (2 * s)⟩ : ℂ)‖ ^ 2 = (1 - c) / 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
      field_simp
      linear_combination hP - 2 * (1 - c) * hs2
    refine ⟨ofCoord ⟨a / (2 * s), b / (2 * s)⟩ s (by
      rw [hn, Complex.norm_real, Real.norm_of_nonneg hs0.le, hs2]; ring), Subtype.ext ?_⟩
    ext i
    have hv : ∀ h, sndCoord (ofCoord ⟨a / (2 * s), b / (2 * s)⟩ (s : ℂ) h) = s := fun h =>
      Complex.ext rfl rfl
    fin_cases i <;> simp only [proj, hv, fstCoord_ofCoord, Complex.norm_real,
      Real.norm_of_nonneg hs0.le, hn, hs2, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk]
    · rw [← ha]; field_simp
    · rw [← hb]; field_simp
    · rw [← hc]; ring

/-! ### The coordinates -/

/-- The first coordinate in the coordinates of the pants. -/
theorem fstCoord_sphereCoord {y : ℝ × ℂ} (hy : ‖y.2‖ < 4) :
    fstCoord (sphereCoord y) = y.2 / 4 := by
  apply Complex.ext <;> simp [fstCoord, coe_sphereCoord hy, coordFun]

/-- The second coordinate in the coordinates of the pants. -/
theorem sndCoord_sphereCoord {y : ℝ × ℂ} (hy : ‖y.2‖ < 4) :
    sndCoord (sphereCoord y) = ((√(1 - (y.2.re ^ 2 + y.2.im ^ 2) / 16) : ℝ) : ℂ) *
      Complex.exp ((y.1 : ℂ) * Complex.I) := by
  apply Complex.ext <;> simp [sndCoord, coe_sphereCoord hy, coordFun, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

/-- The second coordinate in the coordinates of the pants is not zero. -/
theorem sndCoord_sphereCoord_ne_zero {y : ℝ × ℂ} (hy : ‖y.2‖ < 4) :
    sndCoord (sphereCoord y) ≠ 0 := by
  rw [sndCoord_sphereCoord hy]
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (radicand_pos hy)).ne')
    (Complex.exp_ne_zero _)

/-- The first coordinate in the exchanged coordinates. -/
theorem fstCoord_coSphereCoord {y : ℝ × ℂ} (hy : ‖y.2‖ < 4) :
    fstCoord (coSphereCoord y) = ((√(1 - (y.2.re ^ 2 + y.2.im ^ 2) / 16) : ℝ) : ℂ) *
      Complex.exp ((y.1 : ℂ) * Complex.I) := by
  apply Complex.ext <;> simp [fstCoord, coe_coSphereCoord hy, coordFun, Manifold.swapPairs_apply,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The second coordinate in the exchanged coordinates. -/
theorem sndCoord_coSphereCoord {y : ℝ × ℂ} (hy : ‖y.2‖ < 4) :
    sndCoord (coSphereCoord y) = y.2 / 4 := by
  apply Complex.ext <;> simp [sndCoord, coe_coSphereCoord hy, coordFun, Manifold.swapPairs_apply]

/-- A squashed point is turned with the point. -/
theorem squash_mul (k m : ℝ) {u : ℂ} (hu : ‖u‖ = 1) (w : ℂ) :
    squash k m (u * w) = u * squash k m w := by
  have h : (u * w).re ^ 2 + (u * w).im ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    have hu2 : u.re ^ 2 + u.im ^ 2 = 1 := by
      have := congrArg (· ^ 2) hu
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, one_pow] at this
      linarith
    simp only [Complex.mul_re, Complex.mul_im]
    linear_combination (w.re ^ 2 + w.im ^ 2) * hu2
  rw [squash, squash, h, Complex.real_smul, Complex.real_smul]
  ring

/-! ### Values on the tubes -/

variable {n : ℕ} {δ : ℝ} (hδ : IsRadius n δ)

/-- The disc coordinate of a point of a tube. -/
def tubeParam (n : ℕ) : Fin (n + 1) → ℝ × ℂ → ℂ :=
  Fin.cases (fun x => (‖x.2‖ : ℂ) * Complex.exp ((x.1 : ℂ) * Complex.I)) fun _ x => x.2

/-- A point of a tube with a given disc coordinate. -/
def tubeRep (n : ℕ) : Fin (n + 1) → ℂ → ℝ × ℂ :=
  Fin.cases (fun ζ => (Complex.arg ζ, (‖ζ‖ : ℂ))) fun _ ζ => (0, ζ)

/-- The point of the 2-sphere with the given coordinate near the image of a component. -/
def value (n : ℕ) (δ : ℝ) (a : Fin (n + 1)) (ζ : ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  proj (tubeFun n δ a (tubeRep n a ζ))

/-- The representative has the given coordinate. -/
theorem tubeParam_tubeRep (a : Fin (n + 1)) (ζ : ℂ) : tubeParam n a (tubeRep n a ζ) = ζ := by
  refine Fin.cases ?_ (fun i => ?_) a
  · simp [tubeParam, tubeRep, Complex.norm_mul_exp_arg_mul_I]
  · rfl

/-- The disc coordinate is zero exactly on the core. -/
theorem tubeParam_eq_zero_iff (a : Fin (n + 1)) (x : ℝ × ℂ) : tubeParam n a x = 0 ↔ x.2 = 0 := by
  refine Fin.cases ?_ (fun i => ?_) a
  · simp [tubeParam]
  · rfl

include hδ

/-- The projection on a tube depends only on the disc coordinate. -/
theorem proj_tubeFun (a : Fin (n + 1)) (x : ℝ × ℂ) :
    proj (tubeFun n δ a x) = value n δ a (tubeParam n a x) := by
  obtain ⟨t, v⟩ := x
  refine (proj_eq_iff _ _).2 ?_
  refine Fin.cases ?_ (fun i => ?_) a
  · have h1 := norm_tubePoint_lt hδ 0 (t, v)
    have h2 := norm_tubePoint_lt hδ 0 (tubeRep n 0 (tubeParam n 0 (t, v)))
    simp only [tubePoint, tubeRep, tubeParam, discCentre, discRadius, shift, Fin.cases_zero,
      zero_add, add_zero] at h1 h2
    simp only [tubeFun, tubePoint, coord, tubeRep, tubeParam, discCentre, discRadius, shift,
      Fin.cases_zero, zero_add, add_zero]
    rw [sndCoord_coSphereCoord h1, sndCoord_coSphereCoord h2, fstCoord_coSphereCoord h1,
      fstCoord_coSphereCoord h2]
    rcases eq_or_ne v 0 with rfl | hv
    · exact Or.inl ⟨by simp [squash_zero], by simp [squash_zero]⟩
    · have hne : ∀ w : ℂ, w ≠ 0 → squash (1 / 2) 1 w / 4 ≠ 0 := fun w hw h => hw
        (squash_injective (by norm_num) zero_le_one
          ((show squash (1 / 2) 1 w = 0 by simpa using h).trans (squash_zero _ _).symm))
      have hζ : ‖(‖v‖ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ = ‖v‖ := by simp
      rw [hζ]
      refine Or.inr ⟨hne v hv, hne _ (by simpa using hv), ?_⟩
      have hsq : ∀ w : ℂ, w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := fun w => by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hrot : squash (1 / 2) 1 v = dir v * squash (1 / 2) 1 (‖v‖ : ℂ) := by
        rw [← squash_mul _ _ (norm_dir hv), dir, div_mul_cancel₀ _ (by simpa using hv)]
      have hexp : Complex.exp ((Complex.arg ((‖v‖ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) : ℂ) *
          Complex.I) = Complex.exp ((t : ℂ) * Complex.I) := by
        have h := Complex.norm_mul_exp_arg_mul_I ((‖v‖ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
        rw [hζ] at h
        exact mul_left_cancel₀ (by simpa using hv) h
      rw [hexp]
      congr 1
      rw [hsq, hsq, hrot, norm_mul, norm_dir hv, one_mul]
  · have h1 := norm_tubePoint_lt hδ i.succ (t, v)
    have h2 := norm_tubePoint_lt hδ i.succ (tubeRep n i.succ (tubeParam n i.succ (t, v)))
    refine Or.inr ⟨sndCoord_sphereCoord_ne_zero h1, sndCoord_sphereCoord_ne_zero h2, ?_⟩
    simp only [tubeFun, coord, Fin.cases_succ]
    rw [fstCoord_sphereCoord h1, fstCoord_sphereCoord h2]
    rfl

/-- The points over a value near the image of a component lie in its tube. -/
theorem exists_eq_tubeFun {a : Fin (n + 1)} {ζ : ℂ} {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : proj y = value n δ a ζ) : ∃ x, y = tubeFun n δ a x ∧ tubeParam n a x = ζ := by
  rw [value, proj_eq_iff] at hy
  have h2 := norm_tubePoint_lt hδ a (tubeRep n a ζ)
  revert hy h2
  refine Fin.cases ?_ (fun i => ?_) a <;> intro hy h2
  · simp only [tubeFun, tubePoint, coord, tubeRep, discCentre, discRadius, shift, Fin.cases_zero,
      zero_add, add_zero] at hy h2
    rw [sndCoord_coSphereCoord h2, fstCoord_coSphereCoord h2] at hy
    rcases hy with ⟨hy0, hσ⟩ | ⟨hy0, hσ, hu⟩
    · have hσ0 : squash (1 / 2) 1 (‖ζ‖ : ℂ) = 0 := by simpa using hσ
      have hζ0 : ζ = 0 := by
        simpa using squash_injective (by norm_num) zero_le_one (hσ0.trans (squash_zero _ _).symm)
      subst hζ0
      have hu1 : ‖fstCoord y‖ = 1 := by
        have := norm_sq_add_norm_sq y
        rw [hy0, norm_zero] at this
        nlinarith [norm_nonneg (fstCoord y)]
      refine ⟨(Complex.arg (fstCoord y), 0), ?_, by simp [tubeParam]⟩
      simp only [tubeFun, tubePoint, coord, discCentre, discRadius, shift, Fin.cases_zero,
        squash_zero, add_zero]
      refine ext_coord ?_ ?_
      · rw [fstCoord_coSphereCoord (by simp)]
        have h := Complex.norm_mul_exp_arg_mul_I (fstCoord y)
        rw [hu1] at h
        simpa using h.symm
      · rw [sndCoord_coSphereCoord (by simp), hy0]
        simp
    · have hζ : ζ ≠ 0 := fun h => hσ (by simp [h, squash_zero])
      set z₀ := squash (1 / 2) 1 (‖ζ‖ : ℂ) with hz₀
      have hsq : ∀ w : ℂ, w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := fun w => by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hvn : ‖sndCoord y‖ = ‖z₀‖ / 4 := by
        refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
        have := norm_sq_add_norm_sq y
        rw [hu, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (radicand_pos h2).le,
          hsq] at this
        rw [div_pow]
        linarith
      refine ⟨(Complex.arg ζ, (‖ζ‖ : ℂ) * dir (sndCoord y)), ?_, ?_⟩
      · simp only [tubeFun, tubePoint, coord, discCentre, discRadius, shift, Fin.cases_zero,
          zero_add, add_zero]
        have hrot : squash (1 / 2) 1 ((‖ζ‖ : ℂ) * dir (sndCoord y)) = dir (sndCoord y) * z₀ := by
          rw [mul_comm, squash_mul _ _ (norm_dir hy0)]
        have hlt : ‖squash (1 / 2) 1 ((‖ζ‖ : ℂ) * dir (sndCoord y))‖ < 4 := by
          rw [hrot, norm_mul, norm_dir hy0, one_mul]; exact h2
        refine ext_coord ?_ ?_
        · rw [fstCoord_coSphereCoord hlt, hu]
          congr 2
          simp only
          rw [hsq, hsq, hrot, norm_mul, norm_dir hy0, one_mul]
        · rw [sndCoord_coSphereCoord hlt]
          have hz : z₀ = (‖z₀‖ : ℂ) := by
            rw [hz₀, squash, Complex.real_smul, ← Complex.ofReal_mul, Complex.norm_real,
              Real.norm_of_nonneg (by positivity)]
          rw [hrot, hz, mul_div_assoc,
            show ((‖z₀‖ : ℂ) / 4) = (‖sndCoord y‖ : ℂ) by rw [hvn]; push_cast; ring, dir,
            div_mul_cancel₀ _ (by simpa using hy0)]
      · simp [tubeParam, norm_dir hy0, Complex.norm_mul_exp_arg_mul_I]
  · simp only [tubeFun, coord, Fin.cases_succ] at hy
    rw [fstCoord_sphereCoord h2] at hy
    rcases hy with ⟨-, h⟩ | ⟨hy0, -, hu⟩
    · exact absurd h (sndCoord_sphereCoord_ne_zero h2)
    refine ⟨(Complex.arg (sndCoord y) - Real.pi / 2, ζ), ?_, rfl⟩
    have h1 := norm_tubePoint_lt hδ i.succ (Complex.arg (sndCoord y) - Real.pi / 2, ζ)
    have hsum := norm_sq_add_norm_sq y
    simp only [tubeFun, coord, Fin.cases_succ]
    refine ext_coord ?_ ?_
    · rw [fstCoord_sphereCoord h1, hu]
      rfl
    · rw [sndCoord_sphereCoord h1]
      have hv : ‖sndCoord y‖ = √(1 -
          ((tubePoint n δ i.succ (Complex.arg (sndCoord y) - Real.pi / 2, ζ)).2.re ^ 2 +
          (tubePoint n δ i.succ (Complex.arg (sndCoord y) - Real.pi / 2, ζ)).2.im ^ 2) / 16) := by
        rw [← Real.sqrt_sq (norm_nonneg (sndCoord y))]
        congr 1
        rw [hu, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hsum
        simp [tubePoint, tubeRep, shift] at hsum ⊢
        linarith
      rw [← hv]
      simp [tubePoint, shift, Complex.norm_mul_exp_arg_mul_I]

/-- The values near the images of different components differ. -/
theorem value_inj {a b : Fin (n + 1)} {ζ ζ' : ℂ} (h : value n δ a ζ = value n δ b ζ') :
    a = b ∧ ζ = ζ' := by
  obtain ⟨x, hx, hx'⟩ := exists_eq_tubeFun hδ (show proj (tubeFun n δ a (tubeRep n a ζ)) = _ from h)
  obtain ⟨rfl, h2, k, hk⟩ := tubeFun_eq hδ _ _ _ _ _ _ hx
  refine ⟨rfl, ?_⟩
  rw [← hx', ← tubeParam_tubeRep a ζ]
  revert h2 hk
  refine Fin.cases ?_ (fun i => ?_) a <;> intro h2 hk
  · simp only [tubeParam, Fin.cases_zero]
    have h2' : (tubeRep n 0 ζ).2 = x.2 := h2
    have hk' : (tubeRep n 0 ζ).1 - x.1 = k * (2 * Real.pi) := hk
    rw [h2', show (tubeRep n 0 ζ).1 = x.1 + k * (2 * Real.pi) by linarith]
    push_cast
    rw [add_mul, Complex.exp_add, mul_assoc, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · exact h2

/-- A point off the link is off the great circle and off the circles of the keys. -/
theorem mem_complement_iff (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    y ∈ (roundChain n).toSphere.complement ↔
      ∀ a, proj y ≠ value n δ a 0 := by
  rw [Knot.Link.mem_complement]
  constructor
  · intro h a ha
    obtain ⟨⟨t, w⟩, rfl, hw⟩ := exists_eq_tubeFun hδ ha
    obtain rfl : w = 0 := (tubeParam_eq_zero_iff a (t, w)).1 hw
    exact h a t (((tube n hδ).core a t).symm)
  · rintro h a t rfl
    refine h a ?_
    rw [← (tube n hδ).core a t]
    exact (proj_tubeFun hδ a (t, 0)).trans
      (congrArg _ ((tubeParam_eq_zero_iff a (t, 0)).2 rfl))

omit hδ

/-! ### The surgered manifold -/

/-- The inverse of the radial map `z ↦ |z|ᵐ⁻¹ z`. -/
def root (m : ℕ) (ζ : ℂ) : ℂ := (‖ζ‖ ^ (1 / (m : ℝ)) : ℝ) * dir ζ

/-- The radial root is injective. -/
theorem root_injective {m : ℕ} (hm : m ≠ 0) : Function.Injective (root m) := by
  have hp : (1 : ℝ) / m ≠ 0 := by positivity
  have hn : ∀ ζ, ‖root m ζ‖ = ‖ζ‖ ^ (1 / (m : ℝ)) := fun ζ => by
    rcases eq_or_ne ζ 0 with rfl | hζ
    · simp [root, dir]
      rw [Real.zero_rpow (by simpa using hp)]
    · rw [root, norm_mul, norm_dir hζ, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  intro x y h
  have hxy : ‖x‖ = ‖y‖ := by
    have := congrArg norm h
    rw [hn, hn] at this
    exact (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) hp).1 this
  rcases eq_or_ne x 0 with rfl | hx
  · rw [norm_zero, eq_comm, norm_eq_zero] at hxy
    exact hxy.symm
  · rw [root, root, ← hxy, dir, dir, ← hxy] at h
    have hr : ((‖x‖ ^ (1 / (m : ℝ)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos (norm_pos_iff.2 hx) _).ne'
    exact div_left_inj' (by simpa using hx) |>.1 (mul_left_cancel₀ hr h)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- **Surgery on the round key chain is Seifert fibred.** -/
theorem exists_seifertFibration_roundChain (hδ : IsRadius n δ)
    {oM : Manifold.Orientation (𝓡 3) M} {b : ℤ} {p : Fin n → ℕ} (hp : ∀ i, 2 ≤ p i)
    {q : Fin n → ℤ}
    (hM : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) (tube n hδ)
      (Fin.cons b fun i => (p i : ℤ)) (Fin.cons 1 q) oM) :
    ∃ (S : SeifertFibration M) (V : Fin (n + 1) → S.FibredTube),
      S.IsTubeSystem V ∧ Surface.IsOfType (Quotient S.fibres) 0 0 0 ∧
        ∀ i : Fin n, (V i.succ).α = p i := by
  classical
  obtain ⟨-, -, e, h, r, s, he, -, -, hhs, hho, hcov, hdet, hglue⟩ := hM
  set P : Fin (n + 1) → ℤ := Fin.cons b fun i => (p i : ℤ) with hPdef
  set Q : Fin (n + 1) → ℤ := Fin.cons 1 q with hQdef
  have hbh := fun a x => SurgeryData.bijective_mfderiv_of_preservesAt (hho a x)
  obtain ⟨K, T', hT'⟩ := SurgeryData.exists_tube he.isEmbedding hhs hbh hdet hglue
  -- the new solid tori
  let g : Fin (n + 1) → ℂ × Circle → M := fun a x => T' a (Complex.arg (x.2 : ℂ), x.1)
  have hgh : ∀ a (t : ℝ) (w : ℂ), g a (w, Circle.exp t) = h a (t, w) := fun a t w => by
    simp only [g]
    rw [T'.apply_arg_exp a t w, hT']
  have hge : ∀ a, IsOpenEmbedding (g a) := fun a => by
    refine isOpenEmbedding_of_injective ?_ ?_
    · have h := (T'.continuous_apply_int_mul_arg a 1).comp continuous_swap
      simpa [g, Function.comp_def] using h
    · rintro ⟨w, z⟩ ⟨w', z'⟩ hz
      obtain ⟨-, hw, m, hm⟩ := T'.injective hz
      exact Prod.ext hw (by
        rw [← Circle.exp_arg z, ← Circle.exp_arg z']
        exact Circle.exp_eq_exp.2 ⟨m, by linarith⟩)
  have hcase : ∀ x : M, x ∈ range e ∨ ∃ a t, x = h a (t, 0) := fun x => by
    rcases eq_univ_iff_forall.1 hcov x with hx | hx
    · exact Or.inl hx
    obtain ⟨a, ⟨t, w⟩, rfl⟩ := mem_iUnion.1 hx
    rcases eq_or_ne w 0 with rfl | hw
    · exact Or.inr ⟨a, t, rfl⟩
    · obtain ⟨y, -, -, hy, -⟩ := SurgeryData.exists_tube_eq hglue a (x := (t, w)) hw
      exact Or.inl ⟨y, hy.symm⟩
  -- the projection of the surgered manifold
  let Ψ : M → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun x =>
    if hx : x ∈ range e then proj (hx.choose : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    else value n δ ((hcase x).resolve_left hx).choose 0
  have hΨe : ∀ y, Ψ (e y) = proj (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := fun y => by
    have hy : e y ∈ range e := mem_range_self y
    simp only [Ψ, dif_pos hy]
    rw [he.injective hy.choose_spec]
  have hΨc : ∀ a t, Ψ (h a (t, 0)) = value n δ a 0 := fun a t => by
    have hne : h a (t, 0) ∉ range e :=
      SurgeryData.core_notMem_range he.isInducing (fun i => (hhs i).continuous) hglue a t
    simp only [Ψ, dif_neg hne]
    suffices hu : ∀ c : ∃ a' t', h a (t, 0) = h a' (t', 0), c.choose = a by rw [hu]
    intro c
    obtain ⟨t', ht'⟩ := c.choose_spec
    exact (T'.injective ((hT' a _).trans (ht'.trans (hT' _ _).symm))).1.symm
  -- the invariants of the tubes
  let m : Fin (n + 1) → ℕ := Fin.cons 1 p
  let k : Fin (n + 1) → ℤ := Fin.cons (-s 0) fun i => -r i.succ
  have hm : ∀ a, m a ≠ 0 := fun a => by
    refine Fin.cases ?_ (fun i => ?_) a
    · simp [m]
    · have := hp i
      simp [m]
      omega
  have hkm : ∀ a, IsCoprime (k a) (m a : ℤ) := fun a => by
    refine Fin.cases ?_ (fun i => ?_) a
    · simpa [k, m] using isCoprime_one_right
    · refine ⟨q i, s i.succ, ?_⟩
      have := hdet i.succ
      simp [P, Q] at this
      simp [k, m]
      linarith
  have hval : ∀ a x, Ψ (g a x) = value n δ a (root (m a) (tubeProj (k a) (m a) x)) := by
    rintro a ⟨w, z⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    rw [hgh]
    rcases eq_or_ne w 0 with rfl | hw
    · rw [hΨc, (tubeProj_eq_zero_iff (p := k a) (hm a)).2 rfl]
      simp [root, dir]
    obtain ⟨u, θ, rfl⟩ := SurgeryData.exists_exp_eq hw
    rw [SurgeryData.apply_exp hglue a t u θ, hΨe, SurgeryData.coe_gluePoint]
    refine (proj_tubeFun hδ a _).trans (congrArg _ ?_)
    have hexp : ∀ φ : ℝ, ((Circle.exp φ : Circle) : ℂ) = Complex.exp ((φ : ℂ) * Complex.I) :=
      Circle.coe_exp
    have hroot : ∀ (j : ℕ) (φ : ℝ), j ≠ 0 →
        root j (Complex.exp (((j : ℝ) * u : ℝ) + (φ : ℂ) * Complex.I)) =
          Complex.exp ((u : ℂ) + (φ : ℂ) * Complex.I) := by
      intro j φ hj
      have hn : ‖Complex.exp ((((j : ℝ) * u : ℝ) : ℂ) + (φ : ℂ) * Complex.I)‖ =
          Real.exp ((j : ℝ) * u) := by simp [Complex.norm_exp]
      rw [root, dir, hn, ← Real.exp_mul, show (j : ℝ) * u * (1 / (j : ℝ)) = u by field_simp,
        Complex.exp_add, Complex.exp_add, ← Complex.ofReal_exp, ← Complex.ofReal_exp,
        mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')]
    have hproj : ∀ (j : ℕ) (l : ℤ), tubeProj l j (Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I),
        Circle.exp t) = Complex.exp ((((j : ℝ) * u : ℝ) : ℂ) +
          (((j : ℝ) * θ - (l : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
      intro j l
      rw [tubeProj, ← Complex.exp_nat_mul, ← Circle.exp_zsmul, hexp, ← Complex.exp_add]
      congr 1
      push_cast [zsmul_eq_mul]
      ring
    rw [hproj, hroot _ _ (hm a)]
    refine Fin.cases ?_ (fun i => ?_) a
    · simp [tubeParam, P, Q, k, m, Complex.norm_exp]
      rw [← Complex.exp_add]
    · simp [tubeParam, P, Q, k, m]
  have hΨcont : Continuous Ψ := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    rcases hcase x with ⟨y, rfl⟩ | ⟨a, t, rfl⟩
    · rw [← he.continuousAt_iff]
      rw [show Ψ ∘ e = fun y : (roundChain n).toSphere.complement =>
        proj (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) from funext hΨe]
      exact (continuous_proj.comp continuous_subtype_val).continuousAt
    · rw [← hgh, ← (hge a).continuousAt_iff, ContinuousAt]
      simp only [Function.comp_apply, hgh, hΨc]
      intro U hU
      have hG : Continuous fun y : ℝ × ℂ => proj (tubeFun n δ a y) :=
        continuous_proj.comp (contMDiff_tubeFun hδ a).continuous
      have hsmall : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ τ ∈ Icc (-Real.pi) Real.pi,
          proj (tubeFun n δ a (τ, w)) ∈ U := by
        refine isCompact_Icc.eventually_forall_of_forall_eventually fun τ _ => ?_
        have h0 : proj (tubeFun n δ a (τ, (0 : ℂ))) = value n δ a 0 :=
          (proj_tubeFun hδ a (τ, 0)).trans
            (congrArg _ ((tubeParam_eq_zero_iff a (τ, 0)).2 rfl))
        have hev := (hG.continuousAt (x := (τ, (0 : ℂ)))).eventually (h0.symm ▸ hU :)
        exact (continuous_swap.tendsto ((0 : ℂ), τ)).eventually hev
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hsmall
      have hN : ∀ᶠ x : ℂ × Circle in 𝓝 ((0 : ℂ), Circle.exp t),
          ‖tubeProj (k a) (m a) x‖ < min ε 1 ^ (m a) := by
        refine (continuous_tubeProj.norm.continuousAt).eventually_lt continuousAt_const ?_
        rw [(tubeProj_eq_zero_iff (p := k a) (hm a)).2 (rfl : ((0 : ℂ), Circle.exp t).1 = 0),
          norm_zero]
        exact pow_pos (lt_min hε one_pos) _
      rw [Filter.mem_map]
      filter_upwards [hN] with x hx
      change Ψ (g a x) ∈ U
      rw [hval]
      set ζ := tubeProj (k a) (m a) x
      have hr : ‖root (m a) ζ‖ < ε := by
        have hε1 : 0 < min ε 1 := lt_min hε one_pos
        rcases eq_or_ne ζ 0 with h0 | h0
        · simpa [root, h0, dir] using hε
        rw [root, norm_mul, norm_dir h0, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        refine lt_of_lt_of_le (Real.rpow_lt_rpow (norm_nonneg _) hx
          (by have := hm a; positivity)) ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul hε1.le, mul_one_div,
          div_self (Nat.cast_ne_zero.2 (hm a)), Real.rpow_one]
        exact min_le_left _ _
      set w := root (m a) ζ
      have hrep : tubeRep n a w = (if a = 0 then Complex.arg w else 0,
          if a = 0 then (‖w‖ : ℂ) else w) := by
        refine Fin.cases ?_ (fun i => ?_) a <;> simp [tubeRep, Fin.succ_ne_zero]
      have hw' : dist (if a = 0 then (‖w‖ : ℂ) else w) 0 < ε := by
        split_ifs <;> simpa using hr
      have hτ : (if a = 0 then Complex.arg w else 0) ∈ Icc (-Real.pi) Real.pi := by
        split_ifs
        · exact ⟨(Complex.neg_pi_lt_arg w).le, Complex.arg_le_pi w⟩
        · exact ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
      have := hball hw' _ hτ
      rw [value, hrep]
      exact this
  have hΨs : Function.Surjective Ψ := fun P' => by
    obtain ⟨y, rfl⟩ := proj_surjective P'
    by_cases hy : y ∈ (roundChain n).toSphere.complement
    · exact ⟨e ⟨y, hy⟩, hΨe _⟩
    · rw [mem_complement_iff hδ] at hy
      push Not at hy
      obtain ⟨a, ha⟩ := hy
      exact ⟨h a (0, 0), (hΨc a 0).trans ha.symm⟩
  -- the tubes at the cores
  have hcore : ∀ a, IsTubeOver Ψ (k a) (m a) (g a) (fun ζ => value n δ a (root (m a) ζ)) :=
    fun a => ⟨hge a, hkm a, hm a, fun ζ ζ' h => root_injective (hm a) (value_inj hδ h).2,
      hval a, fun x ζ hx => by
        rcases hcase x with ⟨y, rfl⟩ | ⟨a', t, rfl⟩
        · rw [hΨe] at hx
          obtain ⟨⟨t₁, w₁⟩, hy, -⟩ := exists_eq_tubeFun hδ hx
          obtain ⟨⟨t', w'⟩, hx', -⟩ := SurgeryData.exists_apply_eq hdet hglue a y hy
          exact ⟨(w', Circle.exp t'), by rw [hgh, hx']⟩
        · rw [hΨc] at hx
          obtain ⟨rfl, -⟩ := value_inj hδ hx
          exact ⟨(0, Circle.exp t), hgh _ _ _⟩⟩
  have hroot0 : ∀ a, root (m a) 0 = 0 := fun a => by simp [root, dir]
  -- the tubes at the other points
  have hreg : ∀ y : (roundChain n).toSphere.complement,
      ∃ (φ : ℂ × Circle → M) (j : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
        IsTubeOver Ψ 0 1 φ j ∧ Ψ (e y) = j 0 := by
    rintro ⟨y, hy⟩
    have hy' := (mem_complement_iff hδ y).1 hy
    have hv : sndCoord y ≠ 0 := fun hv => hy' 0 ((proj_eq_iff _ _).2 (Or.inl ⟨hv, by
      have h2 := norm_tubePoint_lt hδ 0 (tubeRep n 0 0)
      simp only [tubeFun, coord, Fin.cases_zero] at h2 ⊢
      rw [sndCoord_coSphereCoord h2]
      simp [tubePoint, tubeRep, discCentre, squash_zero]⟩))
    have hu : ‖fstCoord y‖ < 1 := by
      have := norm_sq_add_norm_sq y
      nlinarith [norm_nonneg (fstCoord y), norm_pos_iff.2 hv, norm_nonneg (sndCoord y)]
    have hc : ∀ i, fstCoord y ≠ centre n i / 4 := fun i hi => hy' i.succ ((proj_eq_iff _ _).2
      (Or.inr ⟨hv, sndCoord_sphereCoord_ne_zero (norm_tubePoint_lt hδ i.succ _), by
        rw [hi]
        simp only [tubeFun, coord, Fin.cases_succ]
        rw [fstCoord_sphereCoord (norm_tubePoint_lt hδ i.succ _)]
        simp [tubePoint, tubeRep, discCentre, squash_zero]⟩))
    have hopen : IsOpen (ball (0 : ℂ) 1 \ range fun i => centre n i / 4) :=
      isOpen_ball.sdiff (finite_range _).isClosed
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hopen (fstCoord y)
      ⟨mem_ball_zero_iff.2 hu, fun ⟨i, hi⟩ => hc i hi.symm⟩
    set D : ℂ → ℂ := fun ζ => fstCoord y + squash ρ 1 ζ with hD
    have hDmem : ∀ ζ, D ζ ∈ ball (0 : ℂ) 1 \ range fun i => centre n i / 4 := fun ζ =>
      hball (mem_ball_iff_norm.2 (by simpa [hD] using norm_squash_one_lt hρ ζ))
    have hD1 : ∀ ζ, 0 < 1 - ‖D ζ‖ ^ 2 := fun ζ => by
      have := mem_ball_zero_iff.1 (hDmem ζ).1
      nlinarith [norm_nonneg (D ζ)]
    let pt : ℂ × Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun x =>
      ofCoord (D x.1) ((√(1 - ‖D x.1‖ ^ 2) : ℝ) * (x.2 : ℂ)) (by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hD1 _).le]
        ring)
    have hfst : ∀ x, fstCoord (pt x) = D x.1 := fun x => fstCoord_ofCoord ..
    have hsnd : ∀ x, sndCoord (pt x) = (√(1 - ‖D x.1‖ ^ 2) : ℝ) * (x.2 : ℂ) := fun x =>
      sndCoord_ofCoord ..
    have hsnd0 : ∀ x, sndCoord (pt x) ≠ 0 := fun x => by
      rw [hsnd]
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hD1 _)).ne')
        (Circle.coe_ne_zero _)
    have hmem : ∀ x, pt x ∈ (roundChain n).toSphere.complement := fun x => by
      rw [mem_complement_iff hδ]
      intro a ha
      rw [value, proj_eq_iff] at ha
      rcases ha with ⟨h0, -⟩ | ⟨-, h0, hfst⟩
      · exact hsnd0 x h0
      revert h0 hfst
      refine Fin.cases ?_ (fun i => ?_) a <;> intro h0 hfst
      · have h2 := norm_tubePoint_lt hδ 0 (tubeRep n 0 0)
        simp only [tubeFun, coord, Fin.cases_zero] at h2 h0
        rw [sndCoord_coSphereCoord h2] at h0
        exact h0 (by simp [tubePoint, tubeRep, discCentre, squash_zero])
      · refine (hDmem x.1).2 ⟨i, ?_⟩
        have h2 := norm_tubePoint_lt hδ i.succ (tubeRep n i.succ 0)
        simp only [tubeFun, coord, Fin.cases_succ] at hfst
        rw [fstCoord_sphereCoord h2] at hfst
        simpa [pt, tubePoint, tubeRep, discCentre, squash_zero] using hfst.symm
    have hDc : Continuous D := continuous_const.add (contDiff_squash zero_le_one).continuous
    have hptc : Continuous pt := by
      have hv' : Continuous fun x : ℂ × Circle => ((√(1 - ‖D x.1‖ ^ 2) : ℝ) : ℂ) * (x.2 : ℂ) := by
        fun_prop
      refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
      fin_cases i
      exacts [Complex.continuous_re.comp (hDc.comp continuous_fst),
        Complex.continuous_im.comp (hDc.comp continuous_fst), Complex.continuous_re.comp hv',
        Complex.continuous_im.comp hv']
    have hDinj : Function.Injective D := fun ζ ζ' h =>
      squash_injective hρ.ne' zero_le_one (add_left_cancel h)
    have hpt_inj : Function.Injective pt := fun x x' hxx => by
      have h1 : x.1 = x'.1 := hDinj (congrArg fstCoord hxx :)
      have h2 := congrArg sndCoord hxx
      rw [hsnd, hsnd, h1] at h2
      exact Prod.ext h1 (Circle.ext
        (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hD1 _)).ne') h2))
    have hpt : ∀ x, proj (pt x) = proj (pt (x.1, 1)) := fun x =>
      (proj_eq_iff _ _).2 (Or.inr ⟨hsnd0 _, hsnd0 _, (hfst x).trans (hfst (x.1, 1)).symm⟩)
    refine ⟨fun x => e ⟨pt x, hmem x⟩, fun ζ => proj (pt (ζ, 1)),
      ⟨isOpenEmbedding_of_injective (he.continuous.comp (hptc.subtype_mk _))
        (fun x x' h => hpt_inj (congrArg Subtype.val (he.injective h))),
        isCoprime_one_right, one_ne_zero, fun ζ ζ' h => ?_, fun x => ?_, fun x ζ hx => ?_⟩, ?_⟩
    · rcases (proj_eq_iff _ _).1 h with ⟨h0, -⟩ | ⟨-, -, hf⟩
      · exact absurd h0 (hsnd0 _)
      · exact hDinj hf
    · rw [hΨe]
      simpa [tubeProj] using hpt x
    · rcases hcase x with ⟨z, rfl⟩ | ⟨a, t, rfl⟩
      · rw [hΨe] at hx
        rcases (proj_eq_iff _ _).1 hx with ⟨-, h0⟩ | ⟨hz0, -, hz⟩
        · exact absurd h0 (hsnd0 _)
        refine ⟨(ζ, ⟨dir (sndCoord (z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
          mem_sphere_zero_iff_norm.2 (norm_dir hz0)⟩), congrArg e (Subtype.ext ?_)⟩
        have hzD : fstCoord (z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = D ζ :=
          hz.trans (hfst (ζ, 1))
        refine ext_coord ((hfst _).trans hzD.symm) ?_
        rw [hsnd]
        change ((√(1 - ‖D ζ‖ ^ 2) : ℝ) : ℂ) * dir _ = _
        have hn := norm_sq_add_norm_sq (z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        rw [← hzD, show (1 : ℝ) - ‖fstCoord (z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)‖ ^ 2 =
          ‖sndCoord (z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)‖ ^ 2 by linarith,
          Real.sqrt_sq (norm_nonneg _), dir, mul_div_cancel₀ _ (by simpa using hz0)]
      · rw [hΨc] at hx
        exact absurd hx.symm ((mem_complement_iff hδ _).1 (hmem (ζ, 1)) a)
    · rw [hΨe]
      refine (proj_eq_iff _ _).2 (Or.inr ⟨hv, hsnd0 _, ?_⟩)
      simp [pt, hD, squash_zero]
  have hM' : IsOrientableManifold M := by
    have hsc : SecondCountableTopology M :=
      ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
    let d := Manifold.OverHalfSpace.diffeomorph 3 M 1
    have : T2Space (Manifold.OverHalfSpace 3 M) := d.toHomeomorph.symm.isEmbedding.t2Space
    have : SecondCountableTopology (Manifold.OverHalfSpace 3 M) :=
      d.toHomeomorph.symm.isEmbedding.secondCountableTopology
    exact (IsOrientableManifold.of_isOrientable
      ⟨Manifold.OverHalfSpace.orientation 3 oM⟩).of_homeomorph d.toHomeomorph.symm
  have hloc : ∀ x, ∃ (k : ℤ) (j : ℕ) (φ : ℂ × Circle → M)
      (J : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      IsTubeOver Ψ k j φ J ∧ Ψ x = J 0 := fun x => by
    rcases hcase x with ⟨y, rfl⟩ | ⟨a, t, rfl⟩
    · obtain ⟨φ, J, hφ, hy⟩ := hreg y
      exact ⟨0, 1, φ, J, hφ, hy⟩
    · exact ⟨_, _, _, _, hcore a, by rw [hΨc, hroot0]⟩
  obtain ⟨S, hS, ⟨β⟩⟩ := exists_seifertFibration_of_isTubeOver hM' hΨcont hΨs hloc
  refine ⟨S, fun a => ((hcore a).isTube hS).toFibredTube one_pos,
    FurtherNotions.isTubeSystem_of_forall_regular (fun a a' haa => ?_) rfl hp fun x hx => ?_,
    (Surface.isOfType_of_homeomorph_standard
      (Homeomorph.setCongr Surface.standard_zero_eq_sphere.symm)).of_homeomorph β.symm,
    fun i => rfl⟩
  · exact (hcore a).disjoint_range hS one_pos (hcore a') fun ζ ζ' h => haa (value_inj hδ h).1
  · rcases hcase x with ⟨y, rfl⟩ | ⟨a, t, rfl⟩
    · obtain ⟨φ, J, hφ, hy⟩ := hreg y
      exact ⟨(hφ.isTube hS).toFibredTube one_pos, (hφ.mem_core_iff hS one_pos _).2 hy, rfl⟩
    · revert hx
      refine Fin.cases ?_ (fun i => ?_) a <;> intro hx
      · exact ⟨((hcore 0).isTube hS).toFibredTube one_pos,
          ((hcore 0).mem_core_iff hS one_pos _).2 (by rw [hΨc, hroot0]), rfl⟩
      · exact absurd (((hcore i.succ).mem_core_iff hS one_pos _).2 (by rw [hΨc, hroot0])) (hx i)

/-- **Surgery on the key chain is Seifert fibred.**  The result of the surgery with coefficient
`b/1` on the unknot and `pᵢ/qᵢ`, `pᵢ ≥ 2`, on the keys is Seifert fibred over the 2-sphere, with
exceptional fibres of multiplicities `pᵢ`. -/
theorem exists_seifertFibration_keyChain {oM : Manifold.Orientation (𝓡 3) M} {b : ℤ}
    {p : Fin n → ℕ} (hp : ∀ i, 2 ≤ p i) {q : Fin n → ℤ}
    {T : Knot.Tube (Knot.keyChain n).toSphere} (hT : T.IsZeroFramed)
    (hM : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T
      (Fin.cons b fun i => (p i : ℤ)) (Fin.cons 1 q) oM) :
    ∃ (S : SeifertFibration M) (V : Fin (n + 1) → S.FibredTube),
      S.IsTubeSystem V ∧ Surface.IsOfType (Quotient S.fibres) 0 0 0 ∧
        ∀ i : Fin n, (V i.succ).α = p i := by
  obtain ⟨δ, hδ⟩ := exists_isRadius n
  obtain ⟨T', hT', hM'⟩ := hM.exists_of_isotopicB hT (isotopicB_roundChain n).toSphere
  exact exists_seifertFibration_roundChain hδ hp
    (hM'.of_isZeroFramed_sphere hT' (isZeroFramed_tube hδ) (preservesOrientation_tube hδ))

end Manifold3.KeyChainSurgery

end
