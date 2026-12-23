/-
Right multiplication of spinors by a map to the unit quaternions carries the Seiberg-Witten
equations of a vector field to those of the conjugated field, on every three-manifold.
-/
import Canon.SeibergWitten.Monopole
import Canon.Lemmas.Manifold.FrameCommutator
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Canon.Lemmas.SeibergWitten.DirectionDerivative
import Canon.Lemmas.SeibergWitten.FrameRotation.Jets
import Canon.Lemmas.SeibergWitten.SpinorConjugation.Basic
import Canon.Lemmas.SeibergWitten.SpinorConjugation.Core
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Change of the nowhere vanishing field inside one spin-c structure

In the frame model the spinor bundle of every nowhere vanishing field `u` is trivial with fibre
the quaternions, and the complex structure is right multiplication by minus the direction `n` of
`u`.  Two fields `u`, `u'` give isomorphic structures exactly when a map `g` to the unit
quaternions conjugates one direction into the other, `n' = star g * n * g`: the isomorphism is
then `ψ ↦ ψ * g`, which commutes with Clifford multiplication.  With `r i` the vector of
`(e i g) * star g` and `θ i = 2 (n · r i)`, it carries the connection of `A₀ + i a` to that of
`A₀' + i (a + θ)`; the change of the base curvature is the exterior derivative of `θ`.

## Main definitions and results

* `SeibergWitten.conjugationJet`: the jet of the transported configuration.
* `SeibergWitten.seibergWittenAt_conjugationJet`: equivariance of the Seiberg-Witten map.
* `SeibergWitten.exists_configuration_conjugationJet`: on a compact manifold every configuration
  has a transported one.
-/

open Set Quaternion Manifold MeasureTheory Matrix
open scoped Manifold ContDiff ENNReal

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod

noncomputable section

namespace SeibergWitten

section Algebra

/-- The triple product of conjugated vectors. -/
theorem conjVec_dotProduct_cross (G : ℍ[ℝ]) (a b c : Fin 3 → ℝ) :
    conjVec G a ⬝ᵥ (conjVec G b ⨯₃ conjVec G c) = normSq G ^ 3 * (a ⬝ᵥ (b ⨯₃ c)) := by
  simp only [Quaternion.normSq_def']
  simp [conjVec, imVec, crossProduct, dotProduct, Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ,
    imQ_imK]
  ring

/-- The quadratic map of the spinor multiplied by `G`, for the conjugated vector. -/
theorem quadratic_conjVec (G ψ : ℍ[ℝ]) (n v : Fin 3 → ℝ) :
    (quadratic (conjVec G n) (ψ * G) v).im = normSq G ^ 2 * (quadratic n ψ v).im := by
  simp only [Quaternion.normSq_def']
  simp [quadratic, spinorInner, spinorSMul, clifford, conjVec, imVec, imQ_re, imQ_imI, imQ_imJ,
    imQ_imK]
  ring

/-- A spinor multiplied by `G`, times a conjugated vector. -/
theorem mul_imQ_conjVec {G : ℍ[ℝ]} (hG : normSq G = 1) (ψ : ℍ[ℝ]) (v : Fin 3 → ℝ) :
    ψ * G * imQ (conjVec G v) = ψ * imQ v * G := by
  have h : G * star G = 1 := by rw [Quaternion.self_mul_star, hG]; exact Quaternion.coe_one
  rw [imQ_conjVec, ← mul_assoc, ← mul_assoc, mul_assoc ψ G, h, mul_one]

/-- For a unit vector `n`: `(n × r) n = r - (r · n) n` as quaternions. -/
theorem imQ_cross_mul_imQ {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (r : Fin 3 → ℝ) :
    imQ (n ⨯₃ r) * imQ n = imQ r - (r ⬝ᵥ n) • imQ n := by
  simp only [dotProduct, Fin.sum_univ_three] at hn
  ext <;> simp [crossProduct, dotProduct, Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  · ring
  · linear_combination r 0 * hn
  · linear_combination r 1 * hn
  · linear_combination r 2 * hn

/-- The terms which multiplication by a moving `G` adds to the connection on spinors. -/
theorem mul_conjVec_connection {G : ℍ[ℝ]} (hG : normSq G = 1) {n : Fin 3 → ℝ}
    (hn : n ⬝ᵥ n = 1) (ψ : ℍ[ℝ]) (m r : Fin 3 → ℝ) :
    ψ * imQ r * G
        - (1 / 2 : ℝ) • (ψ * G * imQ (conjVec G (m + (2 : ℝ) • (n ⨯₃ r))) * imQ (conjVec G n))
        - (r ⬝ᵥ n) • (ψ * G * imQ (conjVec G n)) =
      -((1 / 2 : ℝ) • (ψ * imQ m * imQ n * G)) := by
  have h1 : ψ * G * imQ (conjVec G (m + (2 : ℝ) • (n ⨯₃ r))) * imQ (conjVec G n) =
      ψ * imQ m * imQ n * G + (2 : ℝ) • (ψ * imQ r * G - (r ⬝ᵥ n) • (ψ * imQ n * G)) := by
    rw [mul_imQ_conjVec hG, mul_assoc, imQ_conjVec, ← mul_assoc G, ← mul_assoc G,
      Quaternion.self_mul_star, hG, Quaternion.coe_one, one_mul, imQ_add, imQ_smul]
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc, ← mul_assoc,
      mul_assoc ψ (imQ (n ⨯₃ r)), imQ_cross_mul_imQ hn]
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
  rw [h1, mul_imQ_conjVec hG]
  module

/-- The triple product of the moving conjugated unit vector: `m`, `m'` are the derivatives of
the unit vector and `r`, `r'` those of the quaternion. -/
theorem triple_conjVec_add {G : ℍ[ℝ]} (hG : normSq G = 1) {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1)
    {m m' : Fin 3 → ℝ} (hm : n ⬝ᵥ m = 0) (hm' : n ⬝ᵥ m' = 0) (r r' : Fin 3 → ℝ) :
    conjVec G n ⬝ᵥ (conjVec G (m + (2 : ℝ) • (n ⨯₃ r))
        ⨯₃ conjVec G (m' + (2 : ℝ) • (n ⨯₃ r'))) =
      n ⬝ᵥ (m ⨯₃ m') + 2 * (m ⬝ᵥ r' - m' ⬝ᵥ r) + 4 * (n ⬝ᵥ (r ⨯₃ r')) := by
  rw [conjVec_dotProduct_cross, hG, one_pow, one_mul]
  simp only [dotProduct, Fin.sum_univ_three] at hn hm hm'
  simp [crossProduct, dotProduct, Fin.sum_univ_three, Matrix.vecHead, Matrix.vecTail]
  linear_combination (2 * (m 0 * r' 0 + m 1 * r' 1 + m 2 * r' 2 - m' 0 * r 0 - m' 1 * r 1
      - m' 2 * r 2) + 4 * (n 0 * (r 1 * r' 2 - r 2 * r' 1) + n 1 * (r 2 * r' 0 - r 0 * r' 2)
      + n 2 * (r 0 * r' 1 - r 1 * r' 0))) * hn
    - 2 * (n 0 * r' 0 + n 1 * r' 1 + n 2 * r' 2) * hm
    + 2 * (n 0 * r 0 + n 1 * r 1 + n 2 * r 2) * hm'

end Algebra

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The jet of `(ψ * g, a + θ)` at `x`, from the jet `J` of `(ψ, a)`. -/
def conjugationJet (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (g : M → ℍ[ℝ]) (x : M) (J : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) :
    (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ)) :=
  ((J.1.1 * g x, J.1.2 + conjugationForm he u g x),
    fun j => ((J.2 j).1 * g x + J.1.1 * frameDeriv e j g x,
      (J.2 j).2 + frameDeriv e j (conjugationForm he u g) x))

variable {u u' : (x : M) → TangentSpace I x} {g : M → ℍ[ℝ]}

omit [IsManifold I ∞ M] in
/-- The conjugate of a smooth map to the quaternions is smooth. -/
theorem contMDiff_star_quaternion {n : WithTop ℕ∞} (hg : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) n g) :
    ContMDiff I 𝓘(ℝ, ℍ[ℝ]) n fun y => star (g y) :=
  starQuaternionCLM.contMDiff.comp hg

omit [IsManifold I ∞ M] in
/-- The derivative of a map to the unit quaternions is `r i * g`, with `r i` imaginary. -/
theorem frameDeriv_eq_imQ_mulFrameVec_mul (hg : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g)
    (hg1 : ∀ x, normSq (g x) = 1) (i : Fin 3) (x : M) :
    frameDeriv e i g x = imQ (mulFrameVec e g i x) * g x := by
  have hd : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) g x := hg.mdifferentiableAt (by simp)
  have hs : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => star (g y)) x :=
    (contMDiff_star_quaternion hg).mdifferentiableAt (by simp)
  have h1 := frameDeriv_fun_mul e i hd hs
  have h2 : (fun y => g y * star (g y)) = fun _ => (1 : ℍ[ℝ]) := by
    funext y
    rw [Quaternion.self_mul_star, hg1, Quaternion.coe_one]
  rw [h2, frameDeriv_fun_const, frameDeriv_star_quaternion i hd] at h1
  have h3 : (frameDeriv e i g x * star (g x)).re = 0 := by
    have h4 := congrArg QuaternionAlgebra.re h1
    simp at h4 ⊢
    linarith
  have h5 : imQ (mulFrameVec e g i x) = frameDeriv e i g x * star (g x) :=
    ext_re_imVec (by rw [imQ_re, h3]) (imVec_imQ _)
  rw [h5, mul_assoc, Quaternion.star_mul_self, hg1, Quaternion.coe_one, mul_one]

variable {he : IsLocalFrameOn I E ∞ e univ}

/-- The derivative of the conjugated direction. -/
theorem frameDeriv_imQ_direction_conj (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hg : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g) (hg1 : ∀ x, normSq (g x) = 1)
    (h : ∀ x, imQ (direction he u' x) = star (g x) * imQ (direction he u x) * g x)
    (i : Fin 3) (x : M) :
    frameDeriv e i (fun y => imQ (direction he u' y)) x =
      imQ (conjVec (g x) (frameDeriv e i (direction he u) x
        + (2 : ℝ) • (direction he u x ⨯₃ mulFrameVec e g i x))) := by
  have hd : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) g x := hg.mdifferentiableAt (by simp)
  have hs : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => star (g y)) x :=
    (contMDiff_star_quaternion hg).mdifferentiableAt (by simp)
  have hn : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => imQ (direction he u y)) x :=
    (imQCLM.contMDiff.comp hdir).mdifferentiableAt (by simp)
  have hN : frameDeriv e i (fun y => imQ (direction he u y)) x =
      imQ (frameDeriv e i (direction he u) x) :=
    frameDeriv_clm_apply e i imQCLM (hdir.mdifferentiableAt (by simp))
  rw [(funext h : (fun y => imQ (direction he u' y)) =
      fun y => star (g y) * imQ (direction he u y) * g y),
    frameDeriv_fun_mul e i (p := fun y => star (g y) * imQ (direction he u y)) (hs.mul hn) hd,
    frameDeriv_fun_mul e i hs hn, hN,
    frameDeriv_star_quaternion i hd, frameDeriv_eq_imQ_mulFrameVec_mul hg hg1 i x,
    imQ_conjVec, imQ_add, imQ_smul, imQ_cross, star_mul]
  have hr : ∀ v : Fin 3 → ℝ, star (imQ v) = -imQ v := fun v => by
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  rw [hr]
  simp only [smul_smul]
  norm_num
  noncomm_ring

/-- The derivative of the conjugated direction, as a vector. -/
theorem frameDeriv_direction_conj (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hg : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g) (hg1 : ∀ x, normSq (g x) = 1)
    (h : ∀ x, imQ (direction he u' x) = star (g x) * imQ (direction he u x) * g x)
    (i : Fin 3) (x : M) :
    frameDeriv e i (direction he u') x =
      conjVec (g x) (frameDeriv e i (direction he u) x
        + (2 : ℝ) • (direction he u x ⨯₃ mulFrameVec e g i x)) := by
  have h1 : direction he u' = fun y => imVecCLM (imQ (direction he u' y)) :=
    funext fun y => (imVec_imQ _).symm
  have hd : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => imQ (direction he u' y)) x := by
    rw [(funext h : (fun y => imQ (direction he u' y)) =
      fun y => star (g y) * imQ (direction he u y) * g y)]
    exact (((contMDiff_star_quaternion hg).mdifferentiableAt (by simp)).mul
      ((imQCLM.contMDiff.comp hdir).mdifferentiableAt (by simp))).mul
        (hg.mdifferentiableAt (by simp))
  conv_lhs => rw [h1]
  rw [frameDeriv_clm_apply e i imVecCLM hd, frameDeriv_imQ_direction_conj hdir hg hg1 h i x]
  exact imVec_imQ _

/-- The direction of the conjugated field is a smooth unit vector. -/
theorem contMDiff_direction_conj (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hg : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g)
    (h : ∀ x, imQ (direction he u' x) = star (g x) * imQ (direction he u x) * g x) :
    ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u') := by
  have h1 : direction he u' =
      fun x => imVecCLM (star (g x) * imQ (direction he u x) * g x) :=
    funext fun x => by rw [← h]; exact (imVec_imQ _).symm
  rw [h1]
  exact imVecCLM.contMDiff.comp (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
    (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (contMDiff_star_quaternion hg)
      (imQCLM.contMDiff.comp hdir)) hg)

/-- The conjugation back has the opposite one-form. -/
theorem conjugationForm_star (hg : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g)
    (hg1 : ∀ x, normSq (g x) = 1)
    (h : ∀ x, imQ (direction he u' x) = star (g x) * imQ (direction he u x) * g x) (x : M) :
    conjugationForm he u' (fun y => star (g y)) x = -conjugationForm he u g x := by
  funext i
  have h1 : mulFrameVec e (fun y => star (g y)) i x =
      conjVec (g x) (-mulFrameVec e g i x) := by
    have hr : ∀ v : Fin 3 → ℝ, star (imQ v) = imQ (-v) := fun v => by
      ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    conv_lhs => rw [mulFrameVec, star_star,
      frameDeriv_star_quaternion i (hg.mdifferentiableAt (by simp)),
      frameDeriv_eq_imQ_mulFrameVec_mul hg hg1 i x, star_mul, hr]
    rfl
  simp only [conjugationForm, Pi.neg_apply, h1, direction_eq_conjVec h,
    conjVec_dotProduct_conjVec, hg1, neg_dotProduct]
  ring

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M]

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
/-- The right invariant derivative of a smooth map to the quaternions is smooth. -/
theorem contMDiff_mulFrameVec (hg : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g)
    (he : IsLocalFrameOn I E ∞ e univ) (i : Fin 3) :
    ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (mulFrameVec e g i) :=
  imVecCLM.contMDiff.comp (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
    (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hg)
    (contMDiff_star_quaternion hg))

/-- **The Maurer-Cartan equation** for a map to the unit quaternions on a manifold with a
frame. -/
theorem frameDeriv_mulFrameVec_sub (hg : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g)
    (hg1 : ∀ x, normSq (g x) = 1) (he : IsLocalFrameOn I E ∞ e univ) (i j : Fin 3) (x : M) :
    frameDeriv e i (mulFrameVec e g j) x - frameDeriv e j (mulFrameVec e g i) x =
      ∑ k, structureFunction he i j k x • mulFrameVec e g k x
        + (2 : ℝ) • (mulFrameVec e g i x ⨯₃ mulFrameVec e g j x) := by
  have hd : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) g x := hg.mdifferentiableAt (by simp)
  have hs : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => star (g y)) x :=
    (contMDiff_star_quaternion hg).mdifferentiableAt (by simp)
  have hdd : ∀ b, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (frameDeriv e b g) x := fun b =>
    (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he b) hg).mdifferentiableAt
      (by simp)
  have key : ∀ a b, frameDeriv e a (mulFrameVec e g b) x =
      imVec (frameDeriv e b g x * star (frameDeriv e a g x))
        + imVec (frameDeriv e a (frameDeriv e b g) x * star (g x)) := by
    intro a b
    have h1 : frameDeriv e a (mulFrameVec e g b) x =
        imVec (frameDeriv e a (fun y => frameDeriv e b g y * star (g y)) x) :=
      frameDeriv_clm_apply e a imVecCLM ((hdd b).mul hs)
    rw [h1, frameDeriv_fun_mul e a (hdd b) hs, frameDeriv_star_quaternion a hd, imVec_add]
  have hc := frameDeriv_frameDeriv_sub he i j hg x
  have h2 : imVec (frameDeriv e i (frameDeriv e j g) x * star (g x))
      - imVec (frameDeriv e j (frameDeriv e i g) x * star (g x)) =
      ∑ k, structureFunction he i j k x • mulFrameVec e g k x := by
    show imVecCLM _ - imVecCLM _ = _
    rw [← map_sub, ← sub_mul, hc, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_mul_assoc, map_smul]
    rfl
  have h3 : imVec (frameDeriv e j g x * star (frameDeriv e i g x))
      - imVec (frameDeriv e i g x * star (frameDeriv e j g x)) =
      (2 : ℝ) • (mulFrameVec e g i x ⨯₃ mulFrameVec e g j x) := by
    have hcancel : ∀ p q : ℍ[ℝ], p * g x * star (q * g x) = p * star q := by
      intro p q
      rw [star_mul, mul_assoc, ← mul_assoc (g x), Quaternion.self_mul_star, hg1,
        Quaternion.coe_one, one_mul]
    rw [frameDeriv_eq_imQ_mulFrameVec_mul hg hg1 i x,
      frameDeriv_eq_imQ_mulFrameVec_mul hg hg1 j x, hcancel, hcancel]
    ext k
    fin_cases k <;> simp [imVec, crossProduct, imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring
  rw [key i j, key j i, ← h2, ← h3]
  abel

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
/-- The one-form of a conjugation is smooth. -/
theorem contMDiff_conjugationForm (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hg : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g) :
    ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (conjugationForm he u g) := by
  refine contMDiff_pi_space.2 fun i => ?_
  have h : (fun x => conjugationForm he u g x i) = fun x =>
      ∑ j : Fin 3, (2 : ℝ) * (mulFrameVec e g i x j * direction he u x j) := by
    funext x
    simp [conjugationForm, dotProduct, Finset.mul_sum]
  rw [h]
  exact contMDiff_finsetSum fun j _ => contMDiff_const.mul
    (((contMDiff_pi_space.1 (contMDiff_mulFrameVec hg he i)) j).mul
      ((contMDiff_pi_space.1 hdir) j))

/-- The exterior derivative of the one-form of a conjugation. -/
theorem frameDeriv_conjugationForm_sub (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hg : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g) (hg1 : ∀ x, normSq (g x) = 1) (i j : Fin 3) (x : M) :
    frameDeriv e i (conjugationForm he u g) x j - frameDeriv e j (conjugationForm he u g) x i
        - ∑ k, structureFunction he i j k x * conjugationForm he u g x k =
      2 * (frameDeriv e i (direction he u) x ⬝ᵥ mulFrameVec e g j x
          - frameDeriv e j (direction he u) x ⬝ᵥ mulFrameVec e g i x)
        + 4 * (direction he u x ⬝ᵥ (mulFrameVec e g i x ⨯₃ mulFrameVec e g j x)) := by
  have hnd : ∀ l, MDifferentiableAt I 𝓘(ℝ) (fun y => direction he u y l) x := fun l =>
    ((contMDiff_pi_space.1 hdir) l).mdifferentiableAt (by simp)
  have hrd : ∀ b l, MDifferentiableAt I 𝓘(ℝ) (fun y => mulFrameVec e g b y l) x := fun b l =>
    ((contMDiff_pi_space.1 (contMDiff_mulFrameVec hg he b)) l).mdifferentiableAt (by simp)
  have key : ∀ a b, frameDeriv e a (conjugationForm he u g) x b =
      2 * (frameDeriv e a (mulFrameVec e g b) x ⬝ᵥ direction he u x
        + mulFrameVec e g b x ⬝ᵥ frameDeriv e a (direction he u) x) := by
    intro a b
    set D : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] ℝ :=
      (LinearMap.mk₂ ℝ (fun v w : Fin 3 → ℝ => v ⬝ᵥ w) (fun v v' w => add_dotProduct v v' w)
        (fun c v w => smul_dotProduct c v w) (fun v w w' => dotProduct_add v w w')
        (fun c v w => dotProduct_smul c v w)).toContinuousBilinearMap
    have h1 : frameDeriv e a (fun y => conjugationForm he u g y b) x =
        frameDeriv e a (conjugationForm he u g) x b :=
      frameDeriv_clm_apply e a (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) b)
        ((contMDiff_conjugationForm hdir hg).mdifferentiableAt (by simp))
    have hm : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) (mulFrameVec e g b) x :=
      (contMDiff_mulFrameVec hg he b).mdifferentiableAt (by simp)
    have hn : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) (direction he u) x :=
      hdir.mdifferentiableAt (by simp)
    have h2 := frameDeriv_fun_bilin e a D hm hn
    have h3 : MDifferentiableAt I 𝓘(ℝ) (fun y => D (mulFrameVec e g b y) (direction he u y)) x :=
      (contMDiff_bilin D (contMDiff_mulFrameVec hg he b) hdir).mdifferentiableAt (by simp)
    have h4 := frameDeriv_clm_apply e a ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) h3
    rw [h2] at h4
    rw [← h1]
    exact h4
  have hMC := frameDeriv_mulFrameVec_sub hg hg1 he i j x
  have hMC' : ∀ l, frameDeriv e i (mulFrameVec e g j) x l =
      frameDeriv e j (mulFrameVec e g i) x l
        + (∑ k, structureFunction he i j k x * mulFrameVec e g k x l)
        + 2 * (mulFrameVec e g i x ⨯₃ mulFrameVec e g j x) l := by
    intro l
    have h := congrFun hMC l
    simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    linarith
  rw [key, key]
  simp only [conjugationForm, dotProduct, Fin.sum_univ_three, hMC']
  ring

/-- **The Seiberg-Witten map does not see the choice of the field inside its spin-c
structure.**  If the map `g` to the unit quaternions conjugates the direction of `u` into that
of `u'`, the map of `u'` at the jet of `(ψ * g, a + θ)` is that of `u` at the jet of `(ψ, a)`,
with its spinor component multiplied on the right by `g`. -/
theorem seibergWittenAt_conjugationJet
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ x, direction he u x ⬝ᵥ direction he u x = 1)
    (hg : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g) (hg1 : ∀ x, normSq (g x) = 1)
    (h : ∀ x, imQ (direction he u' x) = star (g x) * imQ (direction he u x) * g x)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M)
    (J : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) :
    seibergWittenAt he u' η x (conjugationJet he u g x J) =
      ((seibergWittenAt he u η x J).1 * g x, (seibergWittenAt he u η x J).2) := by
  have hd := direction_eq_conjVec h x
  have hN : ∀ i, frameDeriv e i (fun y => imQ (direction he u y)) x =
      imQ (frameDeriv e i (direction he u) x) := fun i =>
    frameDeriv_clm_apply e i imQCLM (hdir.mdifferentiableAt (by simp))
  refine Prod.ext ?_ (funext fun k => ?_)
  · show dirac he u' x (J.1.2 + conjugationForm he u g x) (J.1.1 * g x)
        (fun j => (J.2 j).1 * g x + J.1.1 * frameDeriv e j g x) =
      dirac he u x J.1.2 J.1.1 (fun j => (J.2 j).1) * g x
    unfold dirac
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc := mul_conjVec_connection (hg1 x) (hn x) J.1.1
      (frameDeriv e i (direction he u) x) (mulFrameVec e g i x)
    have hv := mul_imQ_conjVec (hg1 x) J.1.1 (direction he u x)
    have hs : spinorDeriv he u' x (J.1.2 + conjugationForm he u g x) (J.1.1 * g x)
          (fun j => (J.2 j).1 * g x + J.1.1 * frameDeriv e j g x) i =
        spinorDeriv he u x J.1.2 J.1.1 (fun j => (J.2 j).1) i * g x := by
      simp only [spinorDeriv, hd, frameDeriv_imQ_direction_conj hdir hg hg1 h i x, hN,
        frameDeriv_eq_imQ_mulFrameVec_mul hg hg1 i x, Pi.add_apply, conjugationForm]
      rw [hv] at hc ⊢
      rw [sub_sub, sub_eq_iff_eq_add] at hc
      simp only [← mul_assoc] at hc ⊢
      rw [hc]
      simp only [add_mul, sub_mul, smul_mul_assoc, mul_assoc]
      module
    rw [hs]
    simp only [clifford, mul_assoc]
  · show (1 / 2) * (quadratic (direction he u' x) (J.1.1 * g x) (Pi.single k 1)).im
        - (curvature he u' x (J.1.2 + conjugationForm he u g x)
            (fun i => (J.2 i).2 + frameDeriv e i (conjugationForm he u g) x) (k + 1) (k + 2)
          + η x ![e (k + 1) x, e (k + 2) x]) =
      (1 / 2) * (quadratic (direction he u x) J.1.1 (Pi.single k 1)).im
        - (curvature he u x J.1.2 (fun i => (J.2 i).2) (k + 1) (k + 2)
          + η x ![e (k + 1) x, e (k + 2) x])
    have hq := quadratic_conjVec (g x) J.1.1 (direction he u x) (Pi.single k 1)
    rw [hg1, one_pow, one_mul] at hq
    have ht := triple_conjVec_add (hg1 x) (hn x)
      (direction_dotProduct_frameDeriv_of_unit hdir hn (k + 1) x)
      (direction_dotProduct_frameDeriv_of_unit hdir hn (k + 2) x)
      (mulFrameVec e g (k + 1) x) (mulFrameVec e g (k + 2) x)
    have hf := frameDeriv_conjugationForm_sub hdir hg hg1 (k + 1) (k + 2) x
    unfold curvature
    rw [hd, hq, frameDeriv_direction_conj hdir hg hg1 h, frameDeriv_direction_conj hdir hg hg1 h,
      ht]
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    linear_combination -hf

end Pointwise

section Configurations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {g : M → ℍ[ℝ]}

/-- On a compact manifold every configuration of class `L²_1` has a transported configuration,
with the jet `SeibergWitten.conjugationJet` almost everywhere. -/
theorem exists_configuration_conjugationJet
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hg : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g) (c : Configuration he) :
    ∃ c' : Configuration he,
      ∀ᵐ x ∂frameVolume e, c'.1 x = conjugationJet he u g x (c.1 x) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hE : ∀ k, ContMDiff I I.tangent ∞ fun x => (⟨x, e k x⟩ : TangentBundle I M) :=
    fun k => contMDiff_totalSpace_of_isLocalFrameOn he k
  have hθ := contMDiff_conjugationForm hdir hg
  have hR : ∀ {p : M → ℍ[ℝ]}, Continuous p → ∀ {f : M → ℍ[ℝ]},
      MemLp f 2 (frameVolume e) → MemLp (fun x => f x * p x) 2 (frameVolume e) := fun hp f hf =>
    memLp_clm_apply_of_continuous ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip.continuous.comp hp) hf
  have hmem : MemLp (fun x => c.1 x) 2 (frameVolume e) := Lp.memLp c.1
  have hF : MemLp (fun x => conjugationJet he u g x (c.1 x)) 2 (frameVolume e) :=
    memLp_prod_iff.mpr ⟨memLp_prod_iff.mpr ⟨hR hg.continuous hmem.fst.fst,
      hmem.fst.snd.add (hθ.continuous.memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))⟩,
      memLp_pi_iff.mpr fun j => memLp_prod_iff.mpr
        ⟨(hR hg.continuous ((memLp_pi_iff.mp hmem.snd) j).fst).add
          (hR (contMDiff_frameDeriv (hE j) hg).continuous hmem.fst.fst),
        ((memLp_pi_iff.mp hmem.snd) j).snd.add
          ((contMDiff_frameDeriv (hE j) hθ).continuous.memLp_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))⟩⟩
  have hae := hF.coeFn_toLp
  refine ⟨⟨hF.toLp _, fun j => ?_⟩, hae⟩
  have e1 : (fun x => (hF.toLp _ x).1) =ᵐ[frameVolume e]
      fun x => (conjugationJet he u g x (c.1 x)).1 := hae.mono fun x hx => by simp only; rw [hx]
  have e2 : (fun x => (hF.toLp _ x).2 j) =ᵐ[frameVolume e]
      fun x => (conjugationJet he u g x (c.1 x)).2 j :=
    hae.mono fun x hx => by simp only; rw [hx]
  refine IsWeakFrameDeriv.congr ?_ e1.symm e2.symm
  have hψ := ((c.2 j).clm_comp (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ))).bilin_left
    (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip hg (hmem.fst.fst.locallyIntegrable one_le_two)
  have ha := ((c.2 j).clm_comp (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))).add
    (isWeakFrameDeriv_frameDeriv he j (hθ.of_le (by simp)))
  exact (hψ.congr (ae_of_all _ fun x => rfl) (ae_of_all _ fun x => rfl)).prodMk
    (ha.congr (ae_of_all _ fun x => rfl) (ae_of_all _ fun x => rfl))

end Configurations

end SeibergWitten
