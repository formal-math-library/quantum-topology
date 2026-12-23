/-
The Euler characteristic of a punctured ball.
-/
import Canon.Lemmas.HandleCalculus.Euler.Gluing
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# The Euler characteristic of a punctured ball

A punctured ball and the punctured space of a normed space `E` of dimension `k` both deform onto
a sphere, so the homology of the punctured ball is of finite type and its Euler characteristic
is `1 - (-1)^k`.

## Main results

* `AlgebraicTopology.hasFiniteEuler_of_contractibleSpace`: a contractible space.
* `AlgebraicTopology.hasFiniteEuler_sphere`: the sphere of dimension `d`.
* `AlgebraicTopology.hasFiniteEuler_puncturedBall`: the punctured ball.
-/

open Set Metric Module HandleCalculus
open scoped unitInterval

noncomputable section

namespace AlgebraicTopology

/-- A contractible space has number one. -/
theorem hasFiniteEuler_of_contractibleSpace (X : Type) [TopologicalSpace X] [ContractibleSpace X] :
    HasFiniteEuler X 1 := by
  refine ⟨1, isHomologyFinite_of_contractibleSpace, ?_⟩
  rw [eulerCharacteristic_eq_sum_range 1 fun n hn =>
    bettiNumber_of_contractibleSpace (by omega) X, Finset.sum_range_one,
    bettiNumber_zero_of_pathConnectedSpace]
  simp

/-- The homology of the sphere of dimension `d` is of finite type, with number `1 + (-1)^d`. -/
theorem hasFiniteEuler_sphere (d : ℕ) :
    HasFiniteEuler (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) (1 + (-1) ^ d) := by
  have hP : IsHomologyFinite PUnit.{1} 1 := isHomologyFinite_of_contractibleSpace
  have h1 := (hasFiniteEuler_of_contractibleSpace PUnit.{1}).eq
  refine (HasFiniteEuler.of_homeomorph ⟨_, (hP.prod_sphere d).1, ?_⟩
    (Homeomorph.punitProd _).symm)
  rw [(hP.prod_sphere d).2, h1, one_mul]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The punctured ball, or the punctured space for a set containing every ball, deforms onto the
sphere of half the radius. -/
theorem deformsTo_sphere_of_puncture {r : ℝ} (hr : 0 < r) {S : Set E}
    (hS : ∀ x ∈ S, x ≠ 0)
    (hconv : ∀ x ∈ S, ∀ s ∈ Icc (0 : ℝ) 1, ((1 - s) + s * (r / ‖x‖)) • x ∈ S)
    (hsph : sphere (0 : E) r ⊆ S) : DeformsTo S (sphere (0 : E) r) := by
  refine ⟨hsph, ⟨fun p => ⟨((1 - (p.2 : ℝ)) + (p.2 : ℝ) * (r / ‖(p.1 : E)‖)) • (p.1 : E),
    hconv _ p.1.2 _ p.2.2⟩, ?_⟩, fun x => ?_, fun x => ?_, fun x hx t => ?_⟩
  · refine Continuous.subtype_mk ?_ _
    have : Continuous fun p : S × I => r / ‖(p.1 : E)‖ :=
      continuous_const.div (by fun_prop) fun p => norm_ne_zero_iff.2 (hS _ p.1.2)
    fun_prop
  · exact Subtype.ext (by simp)
  · have h := norm_ne_zero_iff.2 (hS _ x.2)
    simp [norm_smul, h, hr.le]
  · refine Subtype.ext ?_
    have hx' : ‖(x : E)‖ = r := mem_sphere_zero_iff_norm.1 hx
    simp [hx', hr.ne']

variable [FiniteDimensional ℝ E]

/-- The punctured ball of a space of dimension `k` has number `1 - (-1)^k`. -/
theorem hasFiniteEuler_puncturedBall {r : ℝ} (hr : 0 < r) :
    HasFiniteEuler ↥(ball (0 : E) r \ {0}) (1 - (-1) ^ finrank ℝ E) := by
  rcases eq_or_ne (finrank ℝ E) 0 with h0 | h0
  · have : Subsingleton E := finrank_zero_iff.1 h0
    have : IsEmpty ↥(ball (0 : E) r \ {0}) := ⟨fun x => x.2.2 (Subsingleton.elim (x : E) 0)⟩
    refine ⟨0, isHomologyFinite_of_isEmpty, ?_⟩
    rw [eulerCharacteristic_of_isEmpty, h0]
    simp
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have hr2 : 0 < r / 2 := half_pos hr
  have hball := deformsTo_sphere_of_puncture hr2 (S := ball (0 : E) r \ {0}) (fun x hx => hx.2)
    (fun x hx s hs => by
      have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx.2
      have hxr : ‖x‖ < r := mem_ball_zero_iff.1 hx.1
      have hpos : 0 < (1 - s) + s * (r / 2 / ‖x‖) := by
        rcases eq_or_lt_of_le hs.1 with rfl | hs'
        · simp
        · have := mul_pos hs' (div_pos hr2 hx0); linarith [hs.2]
      refine ⟨mem_ball_zero_iff.2 ?_, smul_ne_zero hpos.ne' hx.2⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, add_mul, mul_assoc,
        div_mul_cancel₀ _ hx0.ne']
      rcases eq_or_lt_of_le hs.1 with rfl | hs'
      · simpa using hxr
      · nlinarith [hs.2])
    (fun x hx => by
      have hx' := mem_sphere_zero_iff_norm.1 hx
      exact ⟨mem_ball_zero_iff.2 (by linarith), fun h => by simp [show x = 0 from h] at hx'; linarith⟩)
  have hall := deformsTo_sphere_of_puncture hr2 (S := ({0}ᶜ : Set E)) (fun x hx => hx)
    (fun x hx s hs => by
      have hpos : 0 < (1 - s) + s * (r / 2 / ‖x‖) := by
        rcases eq_or_lt_of_le hs.1 with rfl | hs'
        · simp
        · have := mul_pos hs' (div_pos hr2 (norm_pos_iff.2 hx)); linarith [hs.2]
      exact smul_ne_zero hpos.ne' hx)
    (fun x hx h => by
      have hx' := mem_sphere_zero_iff_norm.1 hx
      simp [show x = 0 from h] at hx'
      linarith)
  refine hball.hasFiniteEuler ?_
  have hs : HasFiniteEuler ↥({0}ᶜ : Set E) (1 - (-1) ^ finrank ℝ E) := by
    let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
      ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin, hd])
    let e : ↥({0}ᶜ : Set E) ≃ₜ ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
      L.toHomeomorph.subtype fun x => by simp
    have : ContractibleSpace ↥(Ioi (0 : ℝ)) := (convex_Ioi 0).contractibleSpace nonempty_Ioi
    have h := ((hasFiniteEuler_sphere d).prod_contractible (Y := ↥(Ioi (0 : ℝ)))).of_homeomorph
      (e.trans (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin (d + 1)))))
    rwa [hd, pow_succ, mul_neg_one, sub_neg_eq_add]
  obtain ⟨hsub, H, h0', h1', hfix⟩ := hall
  exact hs.of_homotopyEquiv (homotopyEquivOfDeformation hsub H h0' h1' hfix)

end AlgebraicTopology

end
