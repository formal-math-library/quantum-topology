/-
The product diagram of one parallel of a tube in the shell of the 4-ball.
-/
import Canon.Lasagna.Filling
import Canon.Lemmas.Lasagna.EmptyFilling
import Canon.Models.RingSpread

/-!
# The ring between the spheres of radii `1/2` and `1`

A parallel `t ↦ T i (t, p)` of a tube in the 3-sphere gives the annulus of the points
`ρ • T i (t, p)`, `1/2 ≤ ρ ≤ 1`, oriented by (outwards, along the parallel) and framed by the
scaled images of a vector `w` of the disc.  With the ball of radius `1/2` it is a lasagna diagram
from the parallel to itself.

## Main results

* `Lasagna.Ring.exists_diagram`: this diagram exists, for every link whose vectors are those of
  the parallel.
-/

open scoped Manifold ContDiff Canon.Models.Annulus RealInnerProductSpace
open Metric Module Canon.Models.Annulus Filter Topology

noncomputable section

namespace Lasagna.Ring

open SeifertSurface.Hemisphere (E2 E4)

section parallel

variable {m : ℕ} {L' : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} (T : Knot.Tube L') (i : Fin m)
  (p w : ℂ)

local instance : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- The ring as a surface with its field. -/
theorem exists_surface (hw : w ≠ 0) :
    ∃ S : Surface (𝓡 4) E4, S.carrier = shell T i p ∧ S.normal = shellField T i p w ∧
      S.boundary = {x | ∃ t : ℝ, x = (T i (t, p) : E4) ∨ x = (1 / 2 : ℝ) • (T i (t, p) : E4)} ∧
      ∀ (t l : ℝ), 0 < l →
        (⟨(T i (t, p) : E4), (T i (t, p) : E4)⟩, ⟨(T i (t, p) : E4),
            l • deriv (curve T i p) t⟩) ∈ S.frames ∧
        (⟨(1 / 2 : ℝ) • (T i (t, p) : E4), (1 / 2 : ℝ) • (T i (t, p) : E4)⟩,
          ⟨(1 / 2 : ℝ) • (T i (t, p) : E4),
            (1 / 2 : ℝ) • l • deriv (curve T i p) t⟩) ∈ S.frames := by
  have hP := periodic_curve T i p
  have hC := contDiff_curve T i p
  have hd : ∀ x v, mfderiv (𝓡∂ 2) (𝓡 4) (spread (curve T i p)) x v =
      dSpread (curve T i p) x v := fun x v =>
    DFunLike.congr_fun (mfderiv_spread hP hC x) v
  let S : Surface (𝓡 4) E4 :=
    { carrier := Set.range (spread (curve T i p))
      boundary := spread (curve T i p) '' (𝓡∂ 2).boundary Ann
      frames := {q | ∃ (s : Ann) (b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s)),
        b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (orientation.toFun s) ∧
        q = (⟨spread (curve T i p) s, mfderiv (𝓡∂ 2) (𝓡 4) (spread (curve T i p)) s (b 0)⟩,
          ⟨spread (curve T i p) s, mfderiv (𝓡∂ 2) (𝓡 4) (spread (curve T i p)) s (b 1)⟩)}
      normal := Set.range (spreadField T i p w)
      exists_parametrization' := by
        obtain ⟨h1, h2, h3, h4⟩ := spread_parametrization T i p hw
        exact ⟨Ann, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
          orientation, _, _, h1, h2, h3, contMDiff_spreadField T i p w, fun _ => rfl, h4,
          rfl, rfl, rfl, rfl⟩ }
  refine ⟨S, ?_, ?_, ?_, fun t l hl => ⟨?_, ?_⟩⟩
  · ext z
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨_, _, height_mem x, rfl⟩
    · rintro ⟨t, ρ, hρ, rfl⟩
      obtain ⟨x, -, hx⟩ := exists_height hρ t
      exact ⟨x, (hx _ hP).1⟩
  · ext z
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨_, _, height_mem x, rfl⟩
    · rintro ⟨t, ρ, hρ, rfl⟩
      obtain ⟨x, -, hx⟩ := exists_height hρ t
      refine ⟨x, ?_⟩
      show (⟨spread (curve T i p) x, spread (field T i p w) x⟩ : TangentBundle (𝓡 4) E4) = _
      rw [(hx _ hP).1, (hx _ (periodic_field T i p w)).1]
      rfl
  · show spread (curve T i p) '' _ = _
    rw [boundary_ann]
    ext z
    constructor
    · rintro ⟨x, hx | hx, rfl⟩
      · exact ⟨2 * Real.pi * Canon.Models.Annulus.L 0 x.1,
          Or.inr (by rw [spread, hx]; norm_num [curve])⟩
      · exact ⟨2 * Real.pi * Canon.Models.Annulus.L 0 x.1,
          Or.inl (by rw [spread, hx]; norm_num [curve])⟩
    · rintro ⟨t, rfl | rfl⟩
      · obtain ⟨x, hρ, hx⟩ := exists_height (ρ := 1) ⟨by norm_num, le_rfl⟩ t
        exact ⟨x, Or.inr (by linarith),
          (hx _ hP).1.trans (one_smul ℝ _)⟩
      · obtain ⟨x, hρ, hx⟩ := exists_height (ρ := 1 / 2) ⟨le_rfl, by norm_num⟩ t
        exact ⟨x, Or.inl (by linarith), (hx _ hP).1⟩
  · obtain ⟨x, hρ, hx⟩ := exists_height (ρ := 1) ⟨by norm_num, le_rfl⟩ t
    have hs : side x = true := decide_eq_true (by linarith)
    obtain ⟨B, hB, h0, h1⟩ := exists_basis x (a := -2) (b := -(l / (2 * Real.pi)))
      (by rw [neg_mul_neg]; positivity)
    refine ⟨x, B, hB, ?_⟩
    simp only [one_smul] at hx
    rw [hd, hd, h0, h1, (hx _ hP).1, dSpread_apply hP hC, dSpread_apply hP hC, hρ,
      (hx _ hP).2, (hx _ (deriv_periodic hP)).2]
    simp [sign, hs, curve, Real.pi_ne_zero]
  · obtain ⟨x, hρ, hx⟩ := exists_height (ρ := 1 / 2) ⟨le_rfl, by norm_num⟩ t
    have hs : side x = false := decide_eq_false (by linarith)
    obtain ⟨B, hB, h0, h1⟩ := exists_basis x (a := 1) (b := l / (2 * Real.pi))
      (by positivity)
    refine ⟨x, B, hB, ?_⟩
    rw [hd, hd, h0, h1, (hx _ hP).1, dSpread_apply hP hC, dSpread_apply hP hC, hρ,
      (hx _ hP).2, (hx _ (deriv_periodic hP)).2]
    simp [sign, hs, curve, smul_smul, mul_comm]
    rw [show Real.pi * 2 * (l / (Real.pi * 2)) = l by field_simp]

theorem tangentMap_smul_coe (ρ : ℝ) (v : TangentBundle (𝓡 3) (sphere (0 : E4) 1)) :
    tangentMap (𝓡 3) (𝓡 4) (fun q : sphere (0 : E4) 1 => ρ • (q : E4)) v =
      ⟨ρ • (v.proj : E4), ρ • (show E4 from
        mfderiv (𝓡 3) (𝓡 4) ((↑) : sphere (0 : E4) 1 → E4) v.proj v.2)⟩ := by
  have h := (((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp)) v.proj).hasMFDerivAt
    (I := 𝓡 3) (I' := 𝓡 4) (f := ((↑) : sphere (0 : E4) 1 → E4))
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  exact DFunLike.congr_fun (h.const_smul ρ).mfderiv v.2

/-- **The ring is a diagram** from a link with the vectors of the parallel to itself, over the
ball of radius `1/2`. -/
theorem exists_diagram (K : SphereLink) (hw : w ≠ 0)
    (hK : K.tangents = {v | ∃ (t l : ℝ), 0 < l ∧ v = ⟨T i (t, p),
      l • mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (t, p) ((1 : ℝ), (0 : ℂ))⟩})
    (hF : K.framing = Set.range (T.parallelField p w i)) :
    ∃ E : Diagram (fun _ : Unit => K) K,
      (∀ q, (E.ball ()).toFun q = (1 / 2 : ℝ) • q) ∧ E.surface.carrier = shell T i p ∧
      E.surface.normal = shellField T i p w := by
  obtain ⟨S, hcar, hnor, hbd, hfr⟩ := exists_surface T i p w hw
  let b : Ball (Manifold.Orientation.euclidean 4) := Ball.affine 0 (1 / 2) (by norm_num)
  have hb : ∀ q, b.toFun q = (1 / 2 : ℝ) • q := fun q => by simp [b, Ball.affine]
  have hKc : K.carrier = Set.range fun t => T i (t, p) := by
    ext z
    simp only [OrientedFramedLink.carrier, hK]
    constructor
    · rintro ⟨v, ⟨t, l, -, rfl⟩, rfl⟩; exact ⟨t, rfl⟩
    · rintro ⟨t, rfl⟩; exact ⟨_, ⟨t, 1, one_pos, rfl⟩, rfl⟩
  have hbd' : b.sphereMap = fun q : sphere (0 : E4) 1 => (1 / 2 : ℝ) • (q : E4) :=
    funext fun q => hb q
  have hmem : ∀ z ∈ S.carrier, 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1 := by
    rw [hcar]
    rintro z ⟨t, ρ, hρ, rfl⟩
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (le_trans (by norm_num) hρ.1)]
    exact hρ
  have hin : S.carrier ∩ b.image = b.sphereMap '' K.carrier := by
    rw [hKc, hbd']
    ext z
    constructor
    · rintro ⟨hz, q, hq, rfl⟩
      have hle := mem_closedBall_zero_iff.1 hq
      have hq1 := (hmem _ hz).1
      rw [hb, norm_smul] at hq1
      norm_num at hq1
      rw [hcar] at hz
      obtain ⟨t, ρ, hρ, e⟩ := hz
      have e' := congrArg norm e
      rw [hb, norm_smul, norm_smul, norm_eq_of_mem_sphere, show ‖q‖ = 1 by linarith,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_trans (by norm_num) hρ.1)] at e'
      norm_num at e'
      refine ⟨T i (t, p), ⟨t, rfl⟩, ?_⟩
      rw [e, ← e']
    · rintro ⟨q, ⟨t, rfl⟩, rfl⟩
      exact ⟨hcar ▸ ⟨t, _, ⟨le_rfl, by norm_num⟩, rfl⟩,
        ⟨_, sphere_subset_closedBall (T i (t, p)).2, hb _⟩⟩
  have hsub : Set.range b.sphereMap ⊆ b.image := by
    rintro _ ⟨q, rfl⟩
    exact ⟨q, sphere_subset_closedBall q.2, rfl⟩
  have hrange : S.carrier ∩ Set.range b.sphereMap = b.sphereMap '' K.carrier :=
    subset_antisymm
      ((Set.inter_subset_inter_right _ hsub).trans_eq hin)
      (Set.subset_inter (hin ▸ Set.inter_subset_left) (Set.image_subset_range _ _))
  have hd : ∀ t (l : ℝ), (show E4 from
      mfderiv (𝓡 3) (𝓡 4) ((↑) : sphere (0 : E4) 1 → E4) (T i (t, p))
      (l • mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (t, p) ((1 : ℝ), (0 : ℂ)))) =
      l • deriv (curve T i p) t := fun t l => by
    rw [deriv_curve]; exact map_smul _ _ _
  refine ⟨⟨fun _ => b, S, fun _ _ h => absurd rfl h, fun _ => hin, fun _ => ⟨hrange, ?_, ?_⟩,
    fun _ => ?_, fun z hz => mem_closedBall_zero_iff.2 (hmem z hz).2, ⟨?_, ?_, ?_⟩, ?_⟩,
    hb, hcar, hnor⟩
  · intro v hv
    rw [hK] at hv
    obtain ⟨t, l, hl, rfl⟩ := hv
    refine ⟨T i (t, p), by simp [norm_eq_of_mem_sphere], ?_⟩
    have hbf : HasFDerivAt b.toFun ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E4)
        (T i (t, p) : E4) := by
      rw [show b.toFun = fun q => (1 / 2 : ℝ) • q from funext hb]
      exact (hasFDerivAt_id (𝕜 := ℝ) ((T i (t, p) : sphere (0 : E4) 1) : E4)).const_smul (1 / 2 : ℝ)
    rw [hbd', tangentMap_smul_coe, hd, hb, mfderiv_eq_fderiv, hbf.fderiv]
    exact (hfr t l hl).2
  · rw [hF, hnor, hbd']
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨t, _, ⟨le_rfl, by norm_num⟩, by rw [tangentMap_smul_coe]; rfl⟩
  · rintro _ ⟨q, hq, rfl⟩
    rw [mem_ball_zero_iff, hb, norm_smul]
    have := mem_closedBall_zero_iff.1 hq
    norm_num
    linarith
  · rw [hKc]
    ext z
    constructor
    · rintro ⟨hz, q, rfl⟩
      rw [hcar] at hz
      obtain ⟨t, ρ, hρ, e⟩ := hz
      have e' := congrArg norm e
      rw [norm_smul, norm_eq_of_mem_sphere (T i (t, p)), Real.norm_eq_abs,
        abs_of_nonneg (le_trans (by norm_num) hρ.1), mul_one] at e'
      have hρ1 : ρ = 1 := e'.symm.trans (norm_eq_of_mem_sphere q)
      refine ⟨T i (t, p), ⟨t, rfl⟩, ?_⟩
      rw [e, hρ1, one_smul]
      rfl
    · rintro ⟨q, ⟨t, rfl⟩, rfl⟩
      exact ⟨hcar ▸ ⟨t, 1, ⟨by norm_num, le_rfl⟩, (one_smul ℝ _).symm⟩, _, rfl⟩
  · intro v hv
    rw [hK] at hv
    obtain ⟨t, l, hl, rfl⟩ := hv
    refine ⟨T i (t, p), by simp [norm_eq_of_mem_sphere], ?_⟩
    rw [show Ball.standard.toFun = id from rfl, mfderiv_id,
      show Ball.standard.sphereMap = fun q : sphere (0 : E4) 1 => (1 : ℝ) • (q : E4) from
        funext fun q => (one_smul ℝ _).symm, tangentMap_smul_coe, hd, one_smul, one_smul]
    exact (hfr t l hl).1
  · rw [hF, hnor]
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    refine ⟨t, 1, ⟨by norm_num, le_rfl⟩, ?_⟩
    rw [show Ball.standard.sphereMap = fun q : sphere (0 : E4) 1 => (1 : ℝ) • (q : E4) from
        funext fun q => (one_smul ℝ _).symm, tangentMap_smul_coe]
    rfl
  · rw [hbd, hKc, hbd', Set.iUnion_const]
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, Set.mem_range,
      exists_exists_eq_and]
    constructor
    · rintro ⟨t, rfl | rfl⟩
      · exact Or.inl ⟨t, rfl⟩
      · exact Or.inr ⟨t, rfl⟩
    · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
      · exact ⟨t, Or.inl rfl⟩
      · exact ⟨t, Or.inr rfl⟩

end parallel

end Lasagna.Ring

end
