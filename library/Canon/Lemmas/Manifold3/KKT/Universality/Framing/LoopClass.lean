/-
Loops of positive frames of three-space and their turns: the class modulo two.
-/
import Canon.Lemmas.EilenbergMacLane.Filling
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Manifold.PositiveFramesSecondHomotopy
import Canon.Lemmas.Surface.CurveSystem
import Canon.Lemmas.Topology.AnnulusCore
import Canon.Lemmas.Topology.LoopHomotopyLift

/-!
# Loops of positive frames of three-space

A loop of positive frames of `ℝ³` is, up to homotopy, a loop of pairs of anticommuting square roots
of `-1`, which is null-homotopic exactly when its lift to the unit quaternions closes up.  Turning
the frames in the plane of their second and third vectors by a map `u` of the circle multiplies the
lift by the half turns, so it changes nullity exactly when the degree of `u` is odd.

## Main results

* `Quaternion.nullhomotopic_imPairs_iff`: nullity of a loop read on a lift.
* `Manifold.ClosedBall.PositiveFrames.nullhomotopic_turnLoop_iff`: the effect of turning.
* `Manifold.ClosedBall.PositiveFrames.exists_disc_of_nullhomotopic`: a null loop bounds a disc.
-/

open Metric Set InnerProductSpace Module Surface.CurveSystem
open scoped Quaternion unitInterval Real

noncomputable section

namespace Quaternion

/-- The unit quaternions are simply connected. -/
theorem simplyConnectedSpace_unitSphere : SimplyConnectedSpace (sphere (0 : ℍ[ℝ]) 1) :=
  Metric.simplyConnectedSpace_sphere (by
    rw [← Module.finrank_eq_rank, Quaternion.finrank_eq_four]
    exact_mod_cast (by norm_num : 2 < 4))

/-- A loop of pairs of anticommuting square roots of `-1` is null-homotopic exactly when a lift
to the unit quaternions closes up. -/
theorem nullhomotopic_imPairs_iff (η : C(Circle, ImPairs)) (s : C(I, sphere (0 : ℍ[ℝ]) 1))
    (hs : ∀ t : I, adPairCover (s t) = η (Circle.exp (2 * π * t))) :
    η.Nullhomotopic ↔ s 1 = s 0 := by
  constructor
  · rintro ⟨c, ⟨H⟩⟩
    obtain ⟨p, hp⟩ := exists_adPair_eq c.2
    have hp' : adPairCover p = c := Subtype.ext hp
    let K : C(I × I, ImPairs) :=
      ⟨fun a => H (σ a.1, Circle.exp (2 * π * a.2)), by fun_prop⟩
    obtain ⟨b, hb, hb1⟩ := isCoveringMap_adPairCover.exists_lift_of_loop_homotopy K
      (fun t => by simp [K]) (ContinuousMap.const I p) (fun t => by simp [K, hp'])
      continuous_id (fun _ => rfl) rfl
    have hsb : ∀ t : I, adPair (s t) = adPair (b t) := fun t =>
      congrArg Subtype.val ((hs t).trans (by rw [hb t]; simp [K]) :
        adPairCover (s t) = adPairCover (b t))
    rcases adPair_eq_iff.1 (hsb 0).symm with h | h
    · have h' : (s : I → sphere (0 : ℍ[ℝ]) 1) = b :=
        isCoveringMap_adPairCover.eq_of_comp_eq s.continuous b.continuous
          (funext fun t => Subtype.ext (hsb t)) 0 h
      rw [h']
      exact hb1
    · have h' : (s : I → sphere (0 : ℍ[ℝ]) 1) = fun t => -b t :=
        isCoveringMap_adPairCover.eq_of_comp_eq s.continuous (continuous_neg.comp b.continuous)
          (funext fun t => Subtype.ext ((hsb t).trans (adPair_neg _).symm)) 0 h
      rw [h']
      exact congrArg (- ·) hb1
  · intro h
    have hfac : Function.FactorsThrough (fun q : I × I => s q.2) squareToCylinder := by
      intro a b hab
      rcases squareToCylinder_eq_iff hab with rfl | ⟨-, h2, h3⟩
      · rfl
      · rcases h2 with e2 | e2 <;> rcases h3 with e3 | e3 <;> simp [e2, e3, h]
    let lift : C(Circle, sphere (0 : ℍ[ℝ]) 1) :=
      (isQuotientMap_squareToCylinder.lift ⟨fun q : I × I => s q.2, by fun_prop⟩ hfac).comp
        ((ContinuousMap.const Circle (0 : I)).prodMk (ContinuousMap.id Circle))
    have hη : η = (⟨adPairCover, isCoveringMap_adPairCover.continuous⟩ :
        C(sphere (0 : ℍ[ℝ]) 1, ImPairs)).comp lift := by
      refine ContinuousMap.ext fun z => ?_
      obtain ⟨⟨a, t⟩, hat⟩ := isQuotientMap_squareToCylinder.surjective ((0 : I), z)
      have hz : Circle.exp (2 * π * t) = z := congrArg Prod.snd hat
      have hlift : lift z = s t := by
        change isQuotientMap_squareToCylinder.lift
          (⟨fun q : I × I => s q.2, s.continuous.comp continuous_snd⟩ : C(I × I, _)) hfac
            ((0 : I), z) = s t
        rw [← hat]
        exact DFunLike.congr_fun (isQuotientMap_squareToCylinder.lift_comp
          (⟨fun q : I × I => s q.2, s.continuous.comp continuous_snd⟩ : C(I × I, _)) hfac) (a, t)
      change η z = adPairCover (lift z)
      rw [hlift, hs, hz]
    rw [hη]
    have := simplyConnectedSpace_unitSphere
    exact (nullhomotopic_of_simplyConnectedSpace lift).comp_right _

/-- The unit quaternion `cos φ + sin φ i`. -/
def halfTurn (φ : ℝ) : sphere (0 : ℍ[ℝ]) 1 :=
  ⟨⟨Real.cos φ, Real.sin φ, 0, 0⟩,
    mem_sphere_zero_iff_norm.2 (norm_eq_one_of_normSq_eq_one (cos_sin_conj φ).1)⟩

theorem continuous_halfTurn : Continuous halfTurn := by
  refine Continuous.subtype_mk ?_ _
  have h : Continuous fun φ : ℝ =>
      (WithLp.toLp 2 ![Real.cos φ, Real.sin φ, 0, 0] : EuclideanSpace ℝ (Fin 4)) := by
    refine (PiLp.continuous_toLp 2 fun _ : Fin 4 => ℝ).comp' (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  exact (linearIsometryEquivTuple.symm.continuous.comp h).congr fun t => rfl

theorem coe_halfTurn_zero : (halfTurn 0 : ℍ[ℝ]) = 1 := by
  ext <;> simp [halfTurn]

/-- After `n` half turns the quaternion is `1` for even and `-1` for odd `n`. -/
theorem coe_halfTurn_int_mul_pi (n : ℤ) :
    (halfTurn (n * π) : ℍ[ℝ]) = if Even n then 1 else -1 := by
  rcases Int.even_or_odd n with he | ho
  · rw [if_pos he]
    obtain ⟨k, hk⟩ := he
    have hc : Real.cos (n * π) = 1 := by
      rw [hk, show ((k + k : ℤ) : ℝ) * π = (k : ℤ) * (2 * π) by push_cast; ring]
      exact Real.cos_int_mul_two_pi k
    ext <;> simp [halfTurn, hc, Real.sin_int_mul_pi]
  · rw [if_neg (Int.not_even_iff_odd.2 ho)]
    obtain ⟨k, hk⟩ := ho
    have hc : Real.cos (n * π) = -1 := by
      rw [hk, show ((2 * k + 1 : ℤ) : ℝ) * π = (k : ℤ) * (2 * π) + π by push_cast; ring]
      rw [Real.cos_add_pi, Real.cos_int_mul_two_pi]
    ext <;> simp [halfTurn, hc, Real.sin_int_mul_pi]

/-- Every loop of pairs lifts to a path of unit quaternions. -/
theorem exists_lift_imPairs (η : C(Circle, ImPairs)) :
    ∃ s : C(I, sphere (0 : ℍ[ℝ]) 1),
      ∀ t : I, adPairCover (s t) = η (Circle.exp (2 * π * t)) := by
  let ℓ : C(I, ImPairs) := ⟨fun t => η (Circle.exp (2 * π * t)), by fun_prop⟩
  obtain ⟨p₀, hp₀⟩ := exists_adPair_eq (ℓ 0).2
  have hp₀' : ℓ 0 = adPairCover p₀ := (Subtype.ext hp₀).symm
  exact ⟨isCoveringMap_adPairCover.liftPath ℓ p₀ hp₀',
    fun t => congrFun (isCoveringMap_adPairCover.liftPath_lifts ℓ p₀ hp₀') t⟩

/-- If the lift of a second loop starts as the lift of the first and ends as it up to `(-1)^n`,
the two nullities differ by the parity of `n`. -/
theorem nullhomotopic_iff_even_of_lift {η η' : C(Circle, ImPairs)} (n : ℤ)
    (s s' : C(I, sphere (0 : ℍ[ℝ]) 1))
    (hs : ∀ t : I, adPairCover (s t) = η (Circle.exp (2 * π * t)))
    (hs' : ∀ t : I, adPairCover (s' t) = η' (Circle.exp (2 * π * t)))
    (h0 : (s' 0 : ℍ[ℝ]) = s 0)
    (h1 : (s' 1 : ℍ[ℝ]) = if Even n then (s 1 : ℍ[ℝ]) else -(s 1 : ℍ[ℝ])) :
    η'.Nullhomotopic ↔ (η.Nullhomotopic ↔ Even n) := by
  rw [nullhomotopic_imPairs_iff η s hs, nullhomotopic_imPairs_iff η' s' hs', Subtype.ext_iff,
    Subtype.ext_iff, h0, h1]
  have hne : ∀ x : sphere (0 : ℍ[ℝ]) 1, -(x : ℍ[ℝ]) ≠ x := fun x h' => by
    have hre := congrArg (fun a : ℍ[ℝ] => a.re) h'
    have hI := congrArg (fun a : ℍ[ℝ] => a.imI) h'
    have hJ := congrArg (fun a : ℍ[ℝ] => a.imJ) h'
    have hK := congrArg (fun a : ℍ[ℝ] => a.imK) h'
    simp at hre hI hJ hK
    have h0 : (x : ℍ[ℝ]) = 0 := by ext <;> simp <;> linarith
    exact one_ne_zero ((mem_sphere_zero_iff_norm.1 x.2).symm.trans (norm_eq_zero.2 h0))
  by_cases he : Even n
  · simp [he]
  · rcases (adPair_eq_iff (p := s 0) (q := s 1)).1 (congrArg Subtype.val
      ((hs 0).trans ((by simp : η (Circle.exp (2 * π * ((0 : I) : ℝ))) =
        η (Circle.exp (2 * π * ((1 : I) : ℝ)))).trans (hs 1).symm))) with h | h <;>
      simp [he, h, hne]

end Quaternion

namespace Manifold

namespace ClosedBall

namespace PositiveFrames

/-- The loop of positive frames `γ` turned in the plane of the second and third vectors by the
map `u` of the circle. -/
def turnLoop (γ : C(Circle, PositiveFrames 3)) (u : C(Circle, Circle)) :
    C(Circle, PositiveFrames 3) :=
  ⟨fun z => ⟨rotate (γ z : Fin 3 → EuclideanSpace ℝ (Fin 3)) 1 2 (u z),
      rotate_mem (γ z).2 1 2 (by decide) (u z)⟩,
    ((continuous_rotate_uncurry 1 2).comp
      ((continuous_subtype_val.comp γ.continuous).prodMk u.continuous)).subtype_mk _⟩

/-- A loop of positive frames is homotopic to the orthonormal loop of its pairs of quaternions. -/
theorem homotopic_ofImPairs_toImPairs (γ : C(Circle, PositiveFrames 3)) :
    γ.Homotopic (ofImPairs.comp (toImPairs.comp γ)) := by
  refine ⟨{
    toFun := fun p => ⟨_, lineMap_gramSchmidtNormed_mem (γ p.2).2 p.1.2.1 p.1.2.2⟩
    continuous_toFun := ?_
    map_zero_left := fun z => Subtype.ext (by simp)
    map_one_left := fun z => Subtype.ext (by simp [ofImPairs_toImPairs, coe_orthonormalize]) }⟩
  refine Continuous.subtype_mk ?_ _
  exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
    (continuous_subtype_val.comp (γ.continuous.comp continuous_snd))).add
    ((continuous_subtype_val.comp continuous_fst).smul
      (continuous_subtype_val.comp
        ((orthonormalize 3).continuous.comp (γ.continuous.comp continuous_snd))))

/-- Turning respects homotopies of the frames and of the turning map. -/
theorem turnLoop_homotopic {γ γ' : C(Circle, PositiveFrames 3)} (hγ : γ.Homotopic γ')
    {u u' : C(Circle, Circle)} (hu : u.Homotopic u') :
    (turnLoop γ u).Homotopic (turnLoop γ' u') := by
  obtain ⟨G⟩ := hγ
  obtain ⟨U⟩ := hu
  exact ⟨{
    toFun := fun p => ⟨rotate (G p : Fin 3 → EuclideanSpace ℝ (Fin 3)) 1 2 (U p),
      rotate_mem (G p).2 1 2 (by decide) _⟩
    continuous_toFun := ((continuous_rotate_uncurry 1 2).comp
      ((continuous_subtype_val.comp G.continuous).prodMk U.continuous)).subtype_mk _
    map_zero_left := fun z => Subtype.ext (by simp [turnLoop])
    map_one_left := fun z => Subtype.ext (by simp [turnLoop]) }⟩

/-- A quaternion with no real part is the quaternion of its vector. -/
theorem vectorQuat_imVector {q : ℍ[ℝ]} (h : q.re = 0) : vectorQuat (imVector q) = q := by
  ext <;> simp [vectorQuat, imVector, h]

/-- The pair of an orthonormal positive frame is that of its first two vectors. -/
theorem toImPairs_eq_of_orthonormal {v : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (hv : v ∈ PositiveFrames 3) (ho : Orthonormal ℝ v) (r : Quaternion.ImPairs)
    (h0 : vectorQuat (v 0) = (r : ℍ[ℝ] × ℍ[ℝ]).1) (h1 : vectorQuat (v 1) = (r : ℍ[ℝ] × ℍ[ℝ]).2) :
    toImPairs ⟨v, hv⟩ = r := by
  have e : (vectorQuat (v 0), vectorQuat (v 1)) = (r : ℍ[ℝ] × ℍ[ℝ]) := Prod.ext h0 h1
  refine Subtype.ext (Eq.trans ?_ e)
  exact congrArg (fun w : PositiveFrames 3 =>
    (vectorQuat ((w : Fin 3 → EuclideanSpace ℝ (Fin 3)) 0),
      vectorQuat ((w : Fin 3 → EuclideanSpace ℝ (Fin 3)) 1)))
    (orthonormalize_eq_self (w := ⟨v, hv⟩) ho)

/-- The first vector of a frame of a pair turned by `θ`. -/
theorem rotate_imPairFrame_zero (r : ℍ[ℝ] × ℍ[ℝ]) (z : Circle) :
    rotate (imPairFrame r) 1 2 z 0 = imVector r.1 := by
  simp [rotate, imPairFrame]

/-- The second vector of a frame of a pair turned by `θ`. -/
theorem rotate_imPairFrame_one (r : ℍ[ℝ] × ℍ[ℝ]) (θ : ℝ) :
    rotate (imPairFrame r) 1 2 (Circle.exp θ) 1 =
      imVector (Real.cos θ • r.2 + Real.sin θ • (r.1 * r.2)) := by
  ext k
  fin_cases k <;>
    simp [rotate, imPairFrame, imVector, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]

/-- Conjugation of `j` and `k` by the product with `cos (θ/2) + sin (θ/2) i`. -/
theorem conj_mul_half_turn (p q : ℍ[ℝ]) (θ : ℝ)
    (hq : q = ⟨Real.cos (θ / 2), Real.sin (θ / 2), 0, 0⟩) :
    p * q * ⟨0, 1, 0, 0⟩ * star (p * q) = p * ⟨0, 1, 0, 0⟩ * star p ∧
      p * q * ⟨0, 0, 1, 0⟩ * star (p * q) = Real.cos θ • (p * ⟨0, 0, 1, 0⟩ * star p) +
        Real.sin θ • (p * (⟨0, 1, 0, 0⟩ * ⟨0, 0, 1, 0⟩) * star p) := by
  obtain ⟨-, hI, hJ⟩ := Quaternion.cos_sin_conj (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at hJ
  have hm : ∀ a x : ℍ[ℝ], p * a * x * star (p * a) = p * (a * x * star a) * star p :=
    fun a x => by
      rw [star_mul]
      simp only [mul_assoc]
  subst hq
  refine ⟨(hm _ _).trans
    (congrArg (fun x : ℍ[ℝ] => p * x * star p) hI), (hm _ _).trans ?_⟩
  have h2 : (⟨0, 0, Real.cos θ, Real.sin θ⟩ : ℍ[ℝ]) = Real.cos θ • (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) +
      Real.sin θ • ((⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * ⟨0, 0, 1, 0⟩) := by
    ext <;> simp
  refine (congrArg (fun x : ℍ[ℝ] => p * x * star p) (hJ.trans h2)).trans ?_
  have key : ∀ a b : ℍ[ℝ], p * (Real.cos θ • a + Real.sin θ • b) * star p =
      Real.cos θ • (p * a * star p) + Real.sin θ • (p * b * star p) := fun a b => by
    rw [mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc]
  exact key _ _

/-- Turning the frame of the pair of `p` by the angle `θ` gives the pair of
`p (cos (θ/2) + sin (θ/2) i)`. -/
theorem toImPairs_rotate (p : sphere (0 : ℍ[ℝ]) 1) (θ : ℝ) (pq : sphere (0 : ℍ[ℝ]) 1)
    (hpq : (pq : ℍ[ℝ]) = (p : ℍ[ℝ]) * ⟨Real.cos (θ / 2), Real.sin (θ / 2), 0, 0⟩) :
    toImPairs ⟨rotate (imPairFrame (Quaternion.adPair p)) 1 2 (Circle.exp θ),
      rotate_mem (imPairFrame_mem (Quaternion.adPair_mem p)) 1 2 (by decide) _⟩ =
      Quaternion.adPairCover pq := by
  have hr := Quaternion.adPair_mem p
  obtain ⟨hre1, -⟩ := Quaternion.re_eq_zero_and_normSq_of_mul_self_eq_neg_one hr.1
  obtain ⟨hre2, -⟩ := Quaternion.re_eq_zero_and_normSq_of_mul_self_eq_neg_one hr.2.1
  have hre3 : ((Quaternion.adPair p).1 * (Quaternion.adPair p).2).re = 0 := by
    have h := congrArg (fun x : ℍ[ℝ] => x.re) hr.2.2
    simp [hre1, hre2] at h ⊢
    linarith
  obtain ⟨h1, h2⟩ := conj_mul_half_turn (p : ℍ[ℝ]) _ θ rfl
  rw [← hpq] at h1 h2
  have hA : vectorQuat (rotate (imPairFrame (Quaternion.adPair p)) 1 2 (Circle.exp θ) 0) =
      (Quaternion.adPair pq).1 :=
    ((congrArg vectorQuat (rotate_imPairFrame_zero _ _)).trans (vectorQuat_imVector hre1)).trans
      h1.symm
  have hB : vectorQuat (rotate (imPairFrame (Quaternion.adPair p)) 1 2 (Circle.exp θ) 1) =
      (Quaternion.adPair pq).2 := by
    refine ((congrArg vectorQuat (rotate_imPairFrame_one _ _)).trans
      (vectorQuat_imVector (by simp [hre2, hre3]))).trans ?_
    exact (congrArg (fun w : ℍ[ℝ] => Real.cos θ • (Quaternion.adPair p).2 + Real.sin θ • w)
      (Quaternion.conj_mul_conj p _ _)).trans h2.symm
  exact toImPairs_eq_of_orthonormal _
    (orthonormal_rotate (orthonormal_imPairFrame hr) 1 2 (by decide) _) (Quaternion.adPairCover pq)
    hA hB

/-- Nullity of a loop of positive frames is that of its loop of pairs. -/
theorem nullhomotopic_iff_toImPairs (δ : C(Circle, PositiveFrames 3)) :
    δ.Nullhomotopic ↔ (toImPairs.comp δ).Nullhomotopic := by
  refine ⟨fun h => h.comp_right _, fun h => ?_⟩
  obtain ⟨c, hc⟩ := h.comp_right ofImPairs
  exact ⟨c, (homotopic_ofImPairs_toImPairs δ).trans hc⟩

/-- **Turning a loop of positive frames by a map of odd degree changes its nullity, by a map of
even degree does not.** -/
theorem nullhomotopic_turnLoop_iff (γ : C(Circle, PositiveFrames 3)) (u : C(Circle, Circle)) :
    (turnLoop γ u).Nullhomotopic ↔ (γ.Nullhomotopic ↔ Even (Circle.degree u)) := by
  set n := Circle.degree u
  set η := toImPairs.comp γ
  let z : C(Circle, Circle) := ⟨fun w => w ^ n, continuous_zpow n⟩
  have hturn : (turnLoop γ u).Homotopic (turnLoop (ofImPairs.comp η) z) :=
    turnLoop_homotopic (homotopic_ofImPairs_toImPairs γ)
      (Circle.homotopic_of_degree_eq (Circle.degree_zpow n).symm)
  have hcongr : (turnLoop γ u).Nullhomotopic ↔ (turnLoop (ofImPairs.comp η) z).Nullhomotopic :=
    ⟨fun ⟨c, h⟩ => ⟨c, hturn.symm.trans h⟩, fun ⟨c, h⟩ => ⟨c, hturn.trans h⟩⟩
  rw [hcongr, nullhomotopic_iff_toImPairs, nullhomotopic_iff_toImPairs γ]
  obtain ⟨s, hs⟩ := Quaternion.exists_lift_imPairs η
  let s' : C(I, sphere (0 : ℍ[ℝ]) 1) :=
    ⟨fun t => ⟨(s t : ℍ[ℝ]) * Quaternion.halfTurn (n * π * t), mem_sphere_zero_iff_norm.2 (by
      rw [norm_mul, mem_sphere_zero_iff_norm.1 (s t).2,
        mem_sphere_zero_iff_norm.1 (Quaternion.halfTurn _).2, mul_one])⟩,
      ((continuous_subtype_val.comp s.continuous).mul (continuous_subtype_val.comp
        (Quaternion.continuous_halfTurn.comp (by fun_prop)))).subtype_mk _⟩
  refine Quaternion.nullhomotopic_iff_even_of_lift n s s' hs (fun t => ?_) ?_ ?_
  · have hz : z (Circle.exp (2 * π * t)) = Circle.exp (n * (2 * π * t)) := by
      change Circle.exp (2 * π * t) ^ n = _
      rw [← Circle.exp_zsmul, zsmul_eq_mul]
    have hfr : (ofImPairs.comp η) (Circle.exp (2 * π * t)) =
        ⟨imPairFrame (Quaternion.adPair (s t)), imPairFrame_mem (Quaternion.adPair_mem _)⟩ := by
      rw [ContinuousMap.comp_apply, ← hs t]
      rfl
    refine (toImPairs_rotate (s t) (n * (2 * π * t)) _ ?_).symm.trans ?_
    · refine congrArg ((s t : ℍ[ℝ]) * ·) ?_
      rw [show n * (2 * π * (t : ℝ)) / 2 = n * π * t by ring]
      rfl
    · refine congrArg toImPairs (Subtype.ext ?_)
      change rotate _ 1 2 _ = rotate _ 1 2 _
      rw [hz, hfr]
  · simp [s', Quaternion.coe_halfTurn_zero]
  · simp only [s', ContinuousMap.coe_mk, Set.Icc.coe_one, mul_one,
      Quaternion.coe_halfTurn_int_mul_pi]
    split_ifs <;> simp

/-- The vector turned about the first axis by the point `z` of the circle. -/
def axisRotateVector (z : Circle) (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![v 0, (z : ℂ).re * v 1 - (z : ℂ).im * v 2, (z : ℂ).im * v 1 + (z : ℂ).re * v 2]

/-- A null-homotopic loop of positive frames bounds a disc of positive frames. -/
theorem exists_disc_of_nullhomotopic {γ : C(Circle, PositiveFrames 3)} (h : γ.Nullhomotopic)
    {r : ℝ} (hr : 0 < r) :
    ∃ g : closedBall (0 : ℂ) r → (Fin 3 → EuclideanSpace ℝ (Fin 3)), Continuous g ∧
      (∀ w, g w ∈ PositiveFrames 3) ∧
      ∀ (z : Circle) (w : closedBall (0 : ℂ) r), (w : ℂ) = r • (z : ℂ) → g w = γ z := by
  let e : C(sphere (0 : ℂ) 1, Circle) :=
    ⟨fun x => ⟨x, x.2⟩, continuous_subtype_val.subtype_mk _⟩
  obtain ⟨G, hG⟩ := ContinuousMap.exists_extend_closedBall_of_nullhomotopic (f := γ.comp e)
    (h.comp_left e)
  have hmem : ∀ w : closedBall (0 : ℂ) r, r⁻¹ • (w : ℂ) ∈ closedBall (0 : ℂ) 1 := fun w => by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le,
      inv_mul_le_iff₀ hr, mul_one]
    exact mem_closedBall_zero_iff.1 w.2
  refine ⟨fun w => G ⟨_, hmem w⟩, continuous_subtype_val.comp (G.continuous.comp
    ((continuous_subtype_val.const_smul r⁻¹).subtype_mk hmem)), fun w => (G _).2, fun z w hw => ?_⟩
  have hzw : r⁻¹ • (w : ℂ) = (z : ℂ) := by
    rw [hw, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have hsph : r⁻¹ • (w : ℂ) ∈ sphere (0 : ℂ) 1 := by
    rw [hzw]
    exact z.2
  change ((G ⟨_, hmem w⟩ : PositiveFrames 3) : Fin 3 → EuclideanSpace ℝ (Fin 3)) = _
  rw [hG ⟨_, hsph⟩]
  exact congrArg (fun x => ((γ x : PositiveFrames 3) : Fin 3 → EuclideanSpace ℝ (Fin 3)))
    (Subtype.ext hzw)

end PositiveFrames

end ClosedBall

end Manifold
