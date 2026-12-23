/-
The twist round the neighbours of a point as products of half twists.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.HalfTurnBraid

/-!
# Full twists through half twists

On the sphere with three points the square of a half twist is the twist at the third point with
the twists at the two others taken back: the full twist of the cap of the pair is the twist of
the opposite cap.  On the sphere with four points the square of the product of one half twist with
the square of its neighbour is the twist at the fourth point with the twists at the three others
taken back: in the chart opposite the fourth point the product of the half twists is a motion of
three marks whose track is homotopic to one rigid turn.

## Main results

* `Surface.equatorTurn_add_pi`: turns about opposite points.
* `BordismB.MarkedSurface.isotopic_of_turns`: turns about one point with angles equal at the
  marked points are isotopic.
* `BordismB.MarkedSurface.isotopic_halfTurn_three`: the relation in three points.
* `BordismB.MarkedSurface.isotopic_halfTurn_four`: the relation in four points.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Filter Set

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

noncomputable section

namespace Surface

/-- A turn about the opposite point is the turn by the opposite angles at the opposite heights. -/
theorem equatorTurn_add_pi (α : ℝ) (θ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    equatorTurn (α + Real.pi) θ p = equatorTurn α (fun t => -θ (-t)) p := by
  have hf : ∀ q, equatorFrame (α + Real.pi) q =
      !₂[-equatorFrame α q 0, -equatorFrame α q 1, equatorFrame α q 2] := fun q => by
    ext i
    fin_cases i <;> simp [equatorFrame_apply] <;> ring
  refine (LinearIsometryEquiv.symm_apply_eq _).2 ?_
  rw [hf (equatorTurn α _ p), hf p, equatorTurn, LinearIsometryEquiv.apply_symm_apply]
  ext i
  fin_cases i <;> simp [axisTwist_apply]
  all_goals ring

end Surface

namespace BordismB

namespace MarkedSurface

/-! ### Turns about one point -/

/-- **Turns about one point whose angles are one multiple of a full turn near the heights of the
marked points**, and near the lowest height, **are isotopic.** -/
theorem isotopic_of_turns {n : ℕ} (α : ℝ) {θ₀ θ₁ : ℝ → ℝ} (h₀ : ContDiff ℝ ∞ θ₀)
    (h₁ : ContDiff ℝ ∞ θ₁) (hlow : ∀ᶠ t in 𝓝 (-1 : ℝ), θ₁ t = θ₀ t ∧ Real.cos (θ₀ t) = 1)
    (hmark : ∀ l, ∀ᶠ t in 𝓝 (Real.cos (α - standardAngle n l)),
      θ₁ t = θ₀ t ∧ Real.cos (θ₀ t) = 1)
    {φ ψ : Morphism.MarkedDiffeo (standardSphere n) (standardSphere n)}
    (hφ : ∀ x : (ClosedOrientedManifold.sphere 2).carrier,
      (φ.1 x).1 = Surface.equatorTurn α θ₀ x.1)
    (hψ : ∀ x : (ClosedOrientedManifold.sphere 2).carrier,
      (ψ.1 x).1 = Surface.equatorTurn α θ₁ x.1) :
    Morphism.Isotopic φ ψ := by
  set f : ℝ → ℝ → ℝ := fun τ t => (1 - τ) * θ₀ t + τ * θ₁ t with hfdef
  have hf : ∀ τ, ContDiff ℝ ∞ (f τ) := fun τ =>
    (contDiff_const.mul h₀).add (contDiff_const.mul h₁)
  have hf' : ∀ τ t, θ₁ t = θ₀ t → f τ t = θ₀ t := fun τ t h => by
    simp only [hfdef, h]
    ring
  refine isotopic_of_meridians (fun τ => Manifold.sphereEquatorTurn α (f τ) (hf τ))
    (Manifold.contMDiff_sphereEquatorTurn_family _ (fun q => f q.1 q.2)
      (((contDiff_const.sub contDiff_fst).mul (h₀.comp contDiff_snd)).add
        (contDiff_fst.mul (h₁.comp contDiff_snd))) hf)
    (fun τ => Manifold.preserves_sphereEquatorTurn (hf τ) ?_) (_root_.Equiv.refl (Fin n))
    (fun τ l => ?_) ?_ ?_
  · filter_upwards [hlow] with t ht
    rw [hf' τ t ht.1, ht.2]
  · have hc : Tendsto (fun t => ⟪Surface.equatorPoint α, meridian (standardAngle n l) t⟫)
        (𝓝 (0 : ℝ)) (𝓝 (Real.cos (α - standardAngle n l))) := by
      simp only [inner_meridian]
      exact (Real.continuous_cos.mul continuous_const).tendsto' 0 _ (by simp)
    filter_upwards [hc.eventually (hmark l)] with t ht
    refine Subtype.ext ((Manifold.sphereEquatorTurn_val _ _ _ _).trans ?_)
    rw [standardMeridian_val, Surface.equatorTurn_of_cos_eq_one (by rw [hf' τ _ ht.1, ht.2])]
    rfl
  · refine Diffeomorph.ext fun (x : (ClosedOrientedManifold.sphere 2).carrier) => Subtype.ext ?_
    refine (hφ x).trans (Eq.trans ?_ (Manifold.sphereEquatorTurn_val _ _ _ x).symm)
    exact congrFun (congrArg (Surface.equatorTurn α) (funext fun t => by simp [hfdef])) _
  · refine Diffeomorph.ext fun (x : (ClosedOrientedManifold.sphere 2).carrier) => Subtype.ext ?_
    refine (hψ x).trans (Eq.trans ?_ (Manifold.sphereEquatorTurn_val _ _ _ x).symm)
    exact congrFun (congrArg (Surface.equatorTurn α) (funext fun t => by simp [hfdef])) _

/-- The twist at a point as a turn about the opposite point with angle `0` near it and a full
turn away from it. -/
theorem pointTurn_one_val (n : ℕ) [NeZero n] (j : Fin n) {α : ℝ}
    (h : (standardAngle n j : Real.Angle) = ↑(α + Real.pi))
    (x : (ClosedOrientedManifold.sphere 2).carrier) :
    (pointCap n j (2 * Real.pi * ((1 : ℤ) : ℝ)) x).1 = Surface.equatorTurn α
      (fun t => 2 * Real.pi - capAngle (Real.pi / (4 * n)) (Real.pi / (2 * n)) (2 * Real.pi) (-t))
      x.1 := by
  rw [pointCap_val, Surface.equatorTurn_congr_angle h, Surface.equatorTurn_add_pi, Int.cast_one,
    mul_one]
  refine Surface.equatorTurn_congr ?_ ?_
  · rw [Real.cos_two_pi_sub, Real.cos_neg]
  · rw [Real.sin_two_pi_sub, Real.sin_neg]

/-- The full twist of the first two of three points is the twist at the third. -/
private theorem isotopic_pairTurn_three :
    Morphism.Isotopic (pairTurn 3 (by omega) 0) (pointTurn 3 2 1) := by
  have hπ := Real.pi_pos
  have hA : Real.cos (7 * Real.pi / (4 * (3 : ℕ))) < Real.cos (3 * Real.pi / (2 * (3 : ℕ))) :=
    cos_pairRadius (by norm_num)
  have hA0 : Real.cos (3 * Real.pi / (2 * (3 : ℕ))) = 0 := by
    rw [show 3 * Real.pi / (2 * (3 : ℕ)) = Real.pi / 2 by push_cast; ring, Real.cos_pi_div_two]
  have hP : Real.cos (Real.pi / (2 * (3 : ℕ))) < Real.cos (Real.pi / (4 * (3 : ℕ))) :=
    cos_pointRadius 3
  have hP0 : 0 < Real.cos (Real.pi / (2 * (3 : ℕ))) :=
    Real.cos_pos_of_mem_Ioo ⟨by push_cast; linarith, by push_cast; linarith⟩
  have hlt : ∀ {r : ℝ}, 0 ≤ r → r < Real.pi → -1 < Real.cos r := fun h0 h => by
    rw [← Real.cos_pi]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi h0 le_rfl h
  set μ := standardAngle 3 0 + Real.pi / (3 : ℕ) with hμ
  set θ₀ := capAngle (3 * Real.pi / (2 * (3 : ℕ))) (7 * Real.pi / (4 * (3 : ℕ))) (2 * Real.pi)
  set θ₁ : ℝ → ℝ := fun t => 2 * Real.pi -
    capAngle (Real.pi / (4 * (3 : ℕ))) (Real.pi / (2 * (3 : ℕ))) (2 * Real.pi) (-t)
  have hlow : ∀ᶠ t in 𝓝 (-1 : ℝ), θ₁ t = θ₀ t ∧ Real.cos (θ₀ t) = 1 := by
    filter_upwards [ge_mem_nhds (hlt (r := 7 * Real.pi / (4 * (3 : ℕ))) (by positivity)
        (by push_cast; linarith)),
      ge_mem_nhds (show (-1 : ℝ) < -Real.cos (Real.pi / (4 * (3 : ℕ))) by
        have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := Real.pi / (4 * (3 : ℕ))) le_rfl
          (by push_cast; linarith) (by positivity)
        rw [Real.cos_zero] at this
        linarith)] with t ha hb
    simp only [θ₀, θ₁, capAngle_of_ge hA ha, capAngle_of_le hP (le_neg_of_le_neg hb), sub_self,
      Real.cos_zero, and_self]
  refine isotopic_of_turns (θ₀ := θ₀) (θ₁ := θ₁) μ (contDiff_capAngle _ _ _)
    (contDiff_const.sub ((contDiff_capAngle _ _ _).comp contDiff_neg)) hlow (fun l => ?_)
    (fun x => pairCap_val 3 0 (2 * Real.pi) x) (fun x => pointTurn_one_val 3 2 ?_ x)
  · by_cases hl : l = 2
    · subst hl
      rwa [show Real.cos (μ - standardAngle 3 2) = -1 by
        rw [← Real.cos_pi, ← Real.cos_neg, neg_sub]
        congr 1
        simp [μ, standardAngle]
        ring]
    · have he : Real.cos (μ - standardAngle 3 l) = Real.cos (Real.pi / (3 : ℕ)) := by
        have hl' : l = 0 ∨ l = 0 + 1 := by fin_cases l <;> simp_all
        rcases hl' with rfl | rfl
        exacts [(cos_middle_sub 0).1, (cos_middle_sub 0).2]
      have hpos : (0 : ℝ) < Real.cos (Real.pi / (3 : ℕ)) := by
        rw [show Real.pi / (3 : ℕ) = Real.pi / 3 by norm_num, Real.cos_pi_div_three]
        norm_num
      rw [he]
      filter_upwards [lt_mem_nhds hpos] with t ht
      simp only [θ₀, θ₁, capAngle_of_le hA (hA0.le.trans ht.le),
        capAngle_of_ge hP (show -t ≤ _ by linarith), sub_zero, Real.cos_two_pi, and_self]
  · congr 1
    simp [μ, standardAngle]
    ring

/-- Composites are associative. -/
private theorem trans_assoc {S₁ S₂ S₃ S₄ : MarkedSurface} (f : Morphism.MarkedDiffeo S₁ S₂)
    (g : Morphism.MarkedDiffeo S₂ S₃) (h : Morphism.MarkedDiffeo S₃ S₄) :
    (f.trans g).trans h = f.trans (g.trans h) :=
  Morphism.MarkedDiffeo.ext_apply fun _ => rfl

/-- A common first factor of isotopic composites can be dropped. -/
private theorem isotopic_of_trans_left {S₁ S₂ S₃ : MarkedSurface}
    (f : Morphism.MarkedDiffeo S₁ S₂) {g g' : Morphism.MarkedDiffeo S₂ S₃}
    (h : Morphism.Isotopic (f.trans g) (f.trans g')) : Morphism.Isotopic g g' := by
  have e : ∀ k : Morphism.MarkedDiffeo S₂ S₃,
      Morphism.MarkedDiffeo.trans ⟨f.1.symm, f.2.symm⟩ (f.trans k) = k := fun k =>
    Morphism.MarkedDiffeo.ext_apply fun x => congrArg k.1 (f.1.apply_symm_apply x)
  have h' := h.trans_left (⟨f.1.symm, f.2.symm⟩ : Morphism.MarkedDiffeo S₂ S₁)
  rwa [e, e] at h'

/-- A common last factor of isotopic composites can be dropped. -/
private theorem isotopic_of_trans_right {S₁ S₂ S₃ : MarkedSurface}
    {f f' : Morphism.MarkedDiffeo S₁ S₂} (g : Morphism.MarkedDiffeo S₂ S₃)
    (h : Morphism.Isotopic (f.trans g) (f'.trans g)) : Morphism.Isotopic f f' := by
  have e : ∀ k : Morphism.MarkedDiffeo S₁ S₂,
      Morphism.MarkedDiffeo.trans (k.trans g) ⟨g.1.symm, g.2.symm⟩ = k := fun k =>
    Morphism.MarkedDiffeo.ext_apply fun x => g.1.symm_apply_apply _
  have h' := h.trans_right (⟨g.1.symm, g.2.symm⟩ : Morphism.MarkedDiffeo S₃ S₂)
  rwa [e, e] at h'

/-- Twists at points move past one another in a composite. -/
private theorem pointTurn_left_comm {n : ℕ} [NeZero n] (i j : Fin n) (a b : ℤ)
    (f : Morphism.MarkedDiffeo (standardSphere n) (standardSphere n)) :
    (pointTurn n i a).trans ((pointTurn n j b).trans f) =
      (pointTurn n j b).trans ((pointTurn n i a).trans f) := by
  rw [← trans_assoc, pointTurn_comm, trans_assoc]

/-- **The square of the half twist of two of three points** is the twist at the third with the
twists at the two taken back. -/
theorem isotopic_halfTurn_three :
    Morphism.Isotopic ((halfTurn 3 (by omega) 0).trans (halfTurn 3 (by omega) 0))
      (((pointTurn 3 2 1).trans (pointTurn 3 0 (-1))).trans (pointTurn 3 1 (-1))) := by
  rw [halfTurn_trans_halfTurn, zero_add]
  have h := isotopic_pairTurn_three.trans_left ((pointTurn 3 1 (-1)).trans (pointTurn 3 0 (-1)))
  have e : ((pointTurn 3 1 (-1)).trans (pointTurn 3 0 (-1))).trans (pointTurn 3 2 1) =
      ((pointTurn 3 2 1).trans (pointTurn 3 0 (-1))).trans (pointTurn 3 1 (-1)) := by
    rw [pointTurn_comm (1 : Fin 3) 0, trans_assoc, pointTurn_comm (1 : Fin 3) 2,
      pointTurn_left_comm (0 : Fin 3) 2, ← trans_assoc]
  rwa [e] at h

/-! ### Twists at marks before a motion -/

open FarTopology.ConformalBlocks.PlanarMotion Braid

variable {m : ℕ}

/-- The derivatives of the maps at the marks are similarities by the angles. -/
private def IsSimilar (F : ℝ → ℂ → ℂ) (a : Fin m → ℝ → ℝ) : Prop :=
  ∀ τ k, ∃ c : ℝ, 0 < c ∧ HasFDerivAt (F τ) (c • ContinuousLinearMap.mul ℝ ℂ
    (Complex.exp ((a k τ : ℂ) * Complex.I))) (markPoint m k)

/-- Similarities carry upward to upward turned by their angles. -/
private theorem IsSimilar.carries {F : ℝ → ℂ → ℂ} {a : Fin m → ℝ → ℝ} (h : IsSimilar F a)
    (τ : ℝ) : Carries (markPoint m) (fun k => F τ (markPoint m k)) (fun k => a k τ) (F τ) :=
  fun k => by
    obtain ⟨c, hc, hd⟩ := h τ k
    exact ⟨rfl, c, hc, by rw [hd.fderiv]; simp⟩

/-- **A twist at a mark before a motion**: the angles add and the tracks stay. -/
private theorem exists_pointTurn_before
    {ψ : Morphism.MarkedDiffeo (standardSphere (m + 1)) (standardSphere (m + 1))}
    {N : ℝ → ℂ → ℂ} {b : Fin m → ℝ → ℝ} (hN : IsMotion (markPoint m) N b) (hs : IsSimilar N b)
    (hψ : Extends ψ (N 1)) (j : Fin m) (z : ℤ) :
    ∃ L, IsMotion (markPoint m) L
        (fun k τ => (if k = j then 2 * Real.pi * z * τ else 0) + b k τ) ∧
      IsSimilar L (fun k τ => (if k = j then 2 * Real.pi * z * τ else 0) + b k τ) ∧
      Extends ((pointTurn (m + 1) j.succ z).trans ψ) (L 1) ∧
      ∀ τ k, L τ (markPoint m k) = N τ (markPoint m k) := by
  obtain ⟨G, hG, hGx, hGd, hGe⟩ := exists_pointTurn_motion j z
  have hd : IsSimilar (fun τ w => N τ (G τ w))
      (fun k τ => (if k = j then 2 * Real.pi * z * τ else 0) + b k τ) := fun τ k => by
    obtain ⟨e, he, h⟩ := hs τ k
    rw [← hGx τ k] at h
    refine ⟨e * 1, by positivity, ((h.comp (markPoint m k) (hGd τ k)).congr_fderiv ?_)⟩
    ext w
    simp [Complex.exp_add, add_mul]
    exact .inl (by ring)
  refine ⟨fun τ w => N τ (G τ w), ⟨hG.toIsPlaneFamily.comp hN.toIsPlaneFamily,
      fun w => by rw [hG.apply_zero, hN.apply_zero],
      fun k => (hG.contDiff_angle k).add (hN.contDiff_angle k),
      fun k => by simp [hN.angle_zero], hd.carries⟩, hd,
    ⟨(congrArg ψ.1 hGe.1).trans hψ.1, fun w => (congrArg ψ.1 (hGe.2 w)).trans (hψ.2 _)⟩,
    fun τ k => congrArg (N τ) (hGx τ k)⟩

/-! ### The rigid turn of three marks -/

/-- The three marks are `-1`, `0` and `1`. -/
private theorem markPoint_three (k : Fin 3) : markPoint 3 k = (((k : ℕ) : ℝ) - 1 : ℝ) := by
  rw [markPoint]
  congr 1
  fin_cases k <;> simp [standardAngle]
  · rw [show (2 * Real.pi / 4 - Real.pi) / 2 = -(Real.pi / 4) by ring, Real.tan_neg,
      Real.tan_pi_div_four]
  · rw [show (2 * Real.pi * 2 / 4 - Real.pi) / 2 = 0 by ring, Real.tan_zero]
  · rw [show (2 * Real.pi * 3 / 4 - Real.pi) / 2 = Real.pi / 4 by ring, Real.tan_pi_div_four]
    norm_num

/-- The twist at the point off the chart turns the three marks rigidly. -/
private theorem exists_rigid_motion :
    ∃ R, IsMotion (markPoint 3) R (fun _ τ => 2 * Real.pi * τ) ∧
      IsSimilar R (fun (_ : Fin 3) τ => 2 * Real.pi * τ) ∧ Extends (pointTurn 4 0 1) (R 1) ∧
      ∀ τ k, R τ (markPoint 3 k) = markPoint 3 k *
        Complex.exp (((2 * Real.pi * τ : ℝ) : ℂ) * Complex.I) := by
  have hπ := Real.pi_pos
  set A := Real.pi / (4 * (4 : ℕ)) with hA
  set B := Real.pi / (2 * (4 : ℕ)) with hB
  have hAB : Real.cos B < Real.cos A := cos_pointRadius 4
  set θ : ℝ × ℝ → ℝ := fun q => 2 * Real.pi * q.1 - capAngle A B (2 * Real.pi * q.1) (-q.2)
    with hθdef
  have hθ : ContDiff ℝ ∞ θ := (contDiff_const.mul contDiff_fst).sub
    ((contDiff_capAngle_family A B (2 * Real.pi)).comp (contDiff_fst.prodMk contDiff_snd.neg))
  have hθ' : ∀ τ, ContDiff ℝ ∞ fun t => θ (τ, t) := fun τ =>
    hθ.comp (contDiff_const.prodMk contDiff_id)
  set Ψ : ℝ → (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (ClosedOrientedManifold.sphere 2).carrier :=
    fun τ => Manifold.sphereEquatorTurn Real.pi (fun t => θ (τ, t)) (hθ' τ)
  have hV : {p : (ClosedOrientedManifold.sphere 2).carrier |
      ⟪Surface.equatorPoint Real.pi, p.1⟫ < -Real.cos A} ∈ 𝓝 (standardPoint (3 + 1) 0) := by
    refine (isOpen_lt (continuous_const.inner continuous_subtype_val) continuous_const).mem_nhds ?_
    show ⟪_, (standardPoint (3 + 1) 0).1⟫ < _
    rw [standardPoint_val, Surface.inner_equatorPoint]
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := A) le_rfl
      (by rw [hA]; push_cast; linarith) (by rw [hA]; positivity)
    rw [Real.cos_zero] at h
    simp [standardAngle]
    linarith
  obtain ⟨F, hF, hFe⟩ := exists_planeFamily (m := 3) Ψ
    (Manifold.contMDiff_sphereEquatorTurn_family _ θ hθ hθ') hV fun τ p hp =>
      Subtype.ext (Surface.equatorTurn_of_cos_eq_one (by
        simp only [hθdef]
        rw [capAngle_of_le hAB (le_neg_of_le_neg (le_of_lt hp)), sub_self, Real.cos_zero]))
  have hform : ∀ τ z, F τ z = z * Complex.exp
      ((θ (τ, ⟪Surface.equatorPoint Real.pi, chartVec Real.pi z⟫) : ℂ) * Complex.I) := fun τ z =>
    injective_equatorChart Real.pi ((hFe τ z).symm.trans (Subtype.ext
      (equatorTurn_equatorChart Real.pi (fun t => θ (τ, t)) z)))
  have hloc : ∀ τ k, ∀ᶠ z in 𝓝 (markPoint 3 k),
      F τ z = z * Complex.exp (((2 * Real.pi * τ : ℝ) : ℂ) * Complex.I) := fun τ k => by
    have hcont : Continuous fun z : ℂ => ⟪Surface.equatorPoint Real.pi, chartVec Real.pi z⟫ :=
      continuous_const.inner (contDiff_chartVec Real.pi).continuous
    have hlt : -Real.cos B < ⟪Surface.equatorPoint Real.pi, chartVec Real.pi (markPoint 3 k)⟫ := by
      have hB0 : 0 < Real.cos B :=
        Real.cos_pos_of_mem_Ioo ⟨by rw [hB]; push_cast; linarith, by rw [hB]; push_cast; linarith⟩
      rw [inner_chartVec, markPoint_three]
      fin_cases k <;> simp <;> linarith
    filter_upwards [(hcont.tendsto _).eventually (lt_mem_nhds hlt)] with z hz
    rw [hform]
    simp only [hθdef]
    rw [capAngle_of_ge hAB (show -⟪Surface.equatorPoint Real.pi, chartVec Real.pi z⟫ ≤ _ by
      linarith), sub_zero]
  have hd : ∀ τ (k : Fin 3), ∃ c : ℝ, 0 < c ∧ HasFDerivAt (F τ) (c • ContinuousLinearMap.mul ℝ ℂ
      (Complex.exp (((2 * Real.pi * τ : ℝ) : ℂ) * Complex.I))) (markPoint 3 k) := fun τ k =>
    ⟨1, one_pos, (((hasFDerivAt_id (markPoint 3 k)).mul_const _).congr_fderiv (by
      ext w
      simp [mul_comm])).congr_of_eventuallyEq (hloc τ k)⟩
  have hval : ∀ τ k, F τ (markPoint 3 k) =
      markPoint 3 k * Complex.exp (((2 * Real.pi * τ : ℝ) : ℂ) * Complex.I) := fun τ k =>
    (hloc τ k).self_of_nhds
  refine ⟨F, ⟨hF, planeFamily_zero hFe fun p => Subtype.ext
      (Surface.equatorTurn_of_cos_eq_one (by simp [hθdef, capAngle])),
    fun _ => contDiff_const.mul contDiff_id, fun _ => by simp, IsSimilar.carries hd⟩, hd,
    ⟨?_, fun w => ?_⟩, hval⟩
  · exact pointTurn_apply (3 + 1) 0 0 1
  · rw [← hFe 1 w]
    refine Subtype.ext ((pointTurn_one_val 4 0 (α := Real.pi) ?_ (equatorChart Real.pi w)).trans ?_)
    · simp [standardAngle, Real.Angle.coe_pi_add_coe_pi]
    · show _ = Surface.equatorTurn Real.pi (fun t => θ (1, t)) _
      simp [hθdef, hA, hB]

/-- A segment between the directions of two angles less than a right angle apart misses zero,
also after one of them is carried into the disc. -/
private theorem segment_ne_zero {r a b : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (hab : 0 < Real.cos (b - a)) :
    (1 - r) • ((1 / 2 : ℂ) * Complex.exp ((b : ℂ) * Complex.I)) +
      r • toDisc (Complex.exp ((a : ℂ) * Complex.I)) ≠ 0 := by
  set e := Complex.exp ((a : ℂ) * Complex.I) with he
  have hre : e.re = Real.cos a := Complex.exp_ofReal_mul_I_re a
  have him : e.im = Real.sin a := Complex.exp_ofReal_mul_I_im a
  have hmul : ∀ u : ℝ, 0 ≤ squeeze u * u ∧ (u ≠ 0 → 0 < squeeze u * u) := fun u => by
    have h0 : squeeze 0 = 0 := by simp [squeeze]
    rcases lt_trichotomy u 0 with h | rfl | h
    · have := mul_pos_of_neg_of_neg ((strictMono_squeeze h).trans_eq h0) h
      exact ⟨this.le, fun _ => this⟩
    · simp
    · have := mul_pos (h0.symm.trans_lt (strictMono_squeeze h)) h
      exact ⟨this.le, fun _ => this⟩
  have hin : 0 < (toDisc e).re * Real.cos a + (toDisc e).im * Real.sin a := by
    rw [toDisc_re, toDisc_im, hre, him, mul_assoc]
    have hs := sqrt_pos_of_mem (squeeze_mem (Real.cos a))
    by_cases h : Real.cos a = 0
    · have hsin : Real.sin a ≠ 0 := fun h' => by
        have := Real.sin_sq_add_cos_sq a
        simp [h, h'] at this
      have := mul_pos hs ((hmul _).2 hsin)
      linarith [(hmul (Real.cos a)).1]
    · have := mul_nonneg hs.le (hmul (Real.sin a)).1
      linarith [(hmul _).2 h]
  intro h
  have h' := congrArg (fun z : ℂ => z.re * Real.cos a + z.im * Real.sin a) h
  simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at h'
  rw [Real.cos_sub] at hab
  rcases hr.1.eq_or_lt with rfl | hr0
  · nlinarith
  · nlinarith [mul_pos hr0 hin, mul_nonneg (sub_nonneg.2 hr.2) hab.le]

/-- The accompanying turn keeps within an eighth of a turn of the uniform one. -/
private theorem abs_halfTurnAngle_sub_le {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    |halfTurnAngle true u - Real.pi * u| ≤ Real.pi / 4 := by
  have hπ := Real.pi_pos
  rcases le_or_gt u (1 / 2) with h | h
  · rw [halfTurnAngle_of_le true h, cond_true, sub_self, abs_zero]
    positivity
  rcases le_or_gt u (3 / 4) with h' | h'
  · rw [halfTurnAngle_of_le_of_le true h.le h', cond_true, abs_le]
    constructor <;> nlinarith
  · rw [halfTurnAngle_of_ge true h'.le, cond_true, abs_le]
    constructor <;> nlinarith [hu.2]

/-- The places of three turned marks in the disc. -/
private theorem triPos_three (k : Fin 3) (z : ℂ) :
    triPos 3 0 (-2 * z) 0 (2 * z) k = (((k : ℕ) : ℝ) - 1 : ℝ) * ((1 / 2 : ℂ) * z) := by
  fin_cases k <;> norm_num [triPos, standardCoord] <;> ring

/-- The marks in the disc on a turned line. -/
private theorem toDisc_markPoint_mul (k : Fin 3) (z : ℂ) :
    toDisc (markPoint 3 k * z) = (((k : ℕ) : ℝ) - 1 : ℝ) * toDisc z := by
  rw [markPoint_three]
  fin_cases k <;> norm_num [toDisc, squeeze, Real.arctan_neg]
  ring

/-- Two half turns of the three marks are one turn. -/
private theorem homotopic_turn_track {β δ : _root_.Equiv.Perm (Fin 3)}
    (hβ : ∀ k, (((β k : Fin 3) : ℕ) : ℝ) - 1 = -((((k : Fin 3) : ℕ) : ℝ) - 1))
    {h0 : turnConf 3 0 (by omega) 1 (halfTurnAngle true 0) = stdConf 3 1}
    {h1 : turnConf 3 0 (by omega) 1 (halfTurnAngle true 1) = stdConf 3 β}
    {h0' : turnConf 3 0 (by omega) β (halfTurnAngle true 0) = stdConf 3 β}
    {h1' : turnConf 3 0 (by omega) β (halfTurnAngle true 1) = stdConf 3 δ}
    {R : ℝ → ℂ → ℂ} (hR : ∀ τ k, R τ (markPoint 3 k) = markPoint 3 k *
      Complex.exp (((2 * Real.pi * τ : ℝ) : ℂ) * Complex.I))
    {γ : Path (stdConf 3 1) (stdConf 3 δ)} (hγ : IsTrack R 1 δ γ) :
    ((turnPath 3 0 (by omega) 1 (halfTurnAngle true) h0 h1).trans
      (turnPath 3 0 (by omega) β (halfTurnAngle true) h0' h1')).Homotopic γ := by
  refine homotopic_of_segInj _ _ fun s r hr hr' => ?_
  obtain ⟨b, hcos, hb⟩ : ∃ b : ℝ, 0 < Real.cos (b - 2 * Real.pi * s) ∧ ∀ k : Fin 3,
      (((turnPath 3 0 (by omega) 1 (halfTurnAngle true) h0 h1).trans
        (turnPath 3 0 (by omega) β (halfTurnAngle true) h0' h1')) s).1 k =
        (((k : ℕ) : ℝ) - 1 : ℝ) * ((1 / 2 : ℂ) * Complex.exp ((b : ℂ) * Complex.I)) := by
    have hπ := Real.pi_pos
    rw [Path.trans_apply]
    split_ifs with hs
    · refine ⟨halfTurnAngle true (2 * s), ?_, fun k => ?_⟩
      · have h := abs_le.1 (abs_halfTurnAngle_sub_le (u := 2 * s)
          ⟨by linarith [s.2.1], by linarith⟩)
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith [h.1], by linarith [h.2]⟩
      · rw [turnPath_apply, turnConf_apply, _root_.Equiv.Perm.one_apply, triPos_three]
    · refine ⟨Real.pi + halfTurnAngle true (2 * s - 1), ?_, fun k => ?_⟩
      · have h := abs_le.1 (abs_halfTurnAngle_sub_le (u := 2 * s - 1)
          ⟨by linarith [not_le.1 hs], by linarith [s.2.2]⟩)
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith [h.1], by linarith [h.2]⟩
      · rw [turnPath_apply, turnConf_apply, triPos_three, hβ]
        push_cast
        rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
        ring
  have hne := segment_ne_zero ⟨hr, hr'⟩ hcos
  have e : ∀ c X Y : ℂ, (1 - r) • (c * X) + r • (c * Y) = c * ((1 - r) • X + r • Y) :=
    fun c X Y => by rw [mul_add, mul_smul_comm, mul_smul_comm]
  intro k l hkl
  simp only [Pi.add_apply, Pi.smul_apply, hb, hγ s, _root_.Equiv.Perm.one_apply, hR,
    toDisc_markPoint_mul, e] at hkl
  have h := mul_right_cancel₀ hne hkl
  have h' : ((k : ℕ) : ℝ) = ((l : ℕ) : ℝ) := by
    have := Complex.ofReal_injective h
    linarith
  exact Fin.ext (Nat.cast_injective h')

/-- The square of the product of three half twists of three marks is their rigid turn. -/
private theorem isotopic_tripleTurn :
    Morphism.Isotopic
      (((halfTurn 4 (by omega) 1).trans
          ((halfTurn 4 (by omega) 2).trans (halfTurn 4 (by omega) 1))).trans
        ((halfTurn 4 (by omega) 1).trans
          ((halfTurn 4 (by omega) 2).trans (halfTurn 4 (by omega) 1))))
      ((pointTurn 4 1 (-1)).trans ((pointTurn 4 2 (-1)).trans ((pointTurn 4 3 (-1)).trans
        (pointTurn 4 0 1)))) := by
  have hn : 2 ≤ 3 + 1 := by norm_num
  obtain ⟨D, d, π, hD, hDe, tD⟩ :=
    exists_isTurnless_halfTurn_three (m := 3) (0 : Fin 2) (1 : Fin 2) hn
  obtain ⟨e, hE⟩ := hD.exists_inTurn hD
  set β : _root_.Equiv.Perm (Fin 3) := BraidGroup.adjSwap 3 0 * (BraidGroup.adjSwap 3 1 *
    (BraidGroup.adjSwap 3 0 * 1)) with hβ
  set δ : _root_.Equiv.Perm (Fin 3) := BraidGroup.adjSwap 3 0 * (BraidGroup.adjSwap 3 1 *
    (BraidGroup.adjSwap 3 0 * β)) with hδ
  have h02 : (0 : ℕ) + 2 < 3 := by norm_num
  have hturn : ∀ α : _root_.Equiv.Perm (Fin 3), turnConf 3 0 h02 α (halfTurnAngle true 1) =
      stdConf 3 (BraidGroup.adjSwap 3 0 *
        (BraidGroup.adjSwap 3 1 * (BraidGroup.adjSwap 3 0 * α))) := fun α => by
    rw [halfTurnAngle_one]
    exact turnConf_turn_eq_left 3 0 1 rfl h02 true α
  have hstart : ∀ α : _root_.Equiv.Perm (Fin 3),
      turnConf 3 0 h02 α (halfTurnAngle true 0) = stdConf 3 α := fun α => by
    rw [halfTurnAngle_zero, turnConf_zero]
  obtain ⟨γ, hγ, k⟩ := tD 1
  obtain ⟨γ', hγ', k'⟩ := tD β
  replace k := k.trans
    (rotPath_trans_homotopic_turnPath_left 3 0 1 rfl h02 true 1 (hstart 1) (hturn 1))
  replace k' := k'.trans
    (rotPath_trans_homotopic_turnPath_left 3 0 1 rfl h02 true β (hstart β) (hturn β))
  obtain ⟨γE, hγE, kE⟩ := exists_isTrack_inTurn hD.apply_zero hγ hγ'
  obtain ⟨R, hR, hRs, hRe, hRx⟩ := exists_rigid_motion
  obtain ⟨G₃, hG₃, hG₃s, hG₃e, hG₃x⟩ := exists_pointTurn_before hR hRs hRe 2 (-1)
  obtain ⟨G₂, hG₂, hG₂s, hG₂e, hG₂x⟩ := exists_pointTurn_before hG₃ hG₃s hG₃e 1 (-1)
  obtain ⟨G₁, hG₁, -, hG₁e, hG₁x⟩ := exists_pointTurn_before hG₂ hG₂s hG₂e 0 (-1)
  have hx : ∀ τ k, G₁ τ (markPoint 3 k) = markPoint 3 k *
      Complex.exp (((2 * Real.pi * τ : ℝ) : ℂ) * Complex.I) := fun τ k => by
    rw [hG₁x, hG₂x, hG₃x, hRx]
  have hδ1 : δ = 1 := by
    rw [hδ, hβ]
    decide
  obtain ⟨γR, hγR⟩ := exists_isTrack hG₁.toIsPlaneFamily hG₁.apply_zero (α := 1)
    (β := δ) fun k => by
      rw [hx, hδ1]
      simp
  have h := isotopic_of_track hE.toIsMotion hG₁ hγE hγR
    ((kE.trans (k.hcomp k')).trans (homotopic_turn_track (fun k => ?_) hx hγR))
    (fun k => by simp [hE.angle_one]) (fun k => ?_) (Extends.inTurn hDe hDe) hG₁e
  · simp only [trans_assoc] at h ⊢
    exact h
  · fin_cases k <;> norm_num [hβ, BraidGroup.adjSwap, _root_.Equiv.swap_apply_def]
  · rw [hE.angle_one]
    fin_cases k <;> simp

/-- **The full twist of three points among four** through half twists: the twist at the fourth
with the twists at the three taken back. -/
theorem isotopic_halfTurn_four :
    Morphism.Isotopic
      (((halfTurn 4 (by omega) 1).trans
          ((halfTurn 4 (by omega) 0).trans (halfTurn 4 (by omega) 0))).trans
        ((halfTurn 4 (by omega) 1).trans
          ((halfTurn 4 (by omega) 0).trans (halfTurn 4 (by omega) 0))))
      ((((pointTurn 4 3 1).trans (pointTurn 4 0 (-1))).trans (pointTurn 4 1 (-1))).trans
        (pointTurn 4 2 (-1))) := by
  have hn : 2 ≤ 4 := by norm_num
  set A := halfTurn 4 hn 1
  set B := halfTurn 4 hn 2
  set C := (pointTurn 4 1 (-1)).trans ((pointTurn 4 2 (-1)).trans ((pointTurn 4 3 (-1)).trans
    (pointTurn 4 0 1))) with hC
  -- the twist commutes with the half twist
  have hcomm : C.trans A = A.trans C := by
    have e0 : (pointTurn 4 0 1).trans A = A.trans (pointTurn 4 0 1) :=
      pointTurn_comm_halfTurn hn (by decide) (by decide) 1
    have e1 : (pointTurn 4 1 (-1)).trans A = A.trans (pointTurn 4 2 (-1)) := by
      rw [pointTurn_trans_halfTurn hn (Or.inl rfl), _root_.Equiv.swap_apply_left]
      rfl
    have e2 : (pointTurn 4 2 (-1)).trans A = A.trans (pointTurn 4 1 (-1)) := by
      rw [pointTurn_trans_halfTurn hn (Or.inr (by decide)),
        show _root_.Equiv.swap (1 : Fin 4) (1 + 1) 2 = 1 by decide]
    have e3 : (pointTurn 4 3 (-1)).trans A = A.trans (pointTurn 4 3 (-1)) :=
      pointTurn_comm_halfTurn hn (by decide) (by decide) (-1)
    have push : ∀ {p q f : Morphism.MarkedDiffeo (standardSphere 4) (standardSphere 4)},
        p.trans A = A.trans q → p.trans (A.trans f) = A.trans (q.trans f) := fun h => by
      rw [← trans_assoc, h, trans_assoc]
    rw [hC, trans_assoc, trans_assoc, trans_assoc, e0, push e3, push e2, push e1,
      pointTurn_left_comm (2 : Fin 4) 1]
  -- the relation one step on
  have hstep : Morphism.Isotopic ((B.trans (A.trans A)).trans (B.trans (A.trans A))) C := by
    have h := isotopic_tripleTurn.trans_right A
    rw [hcomm] at h
    refine isotopic_of_trans_left A ?_
    simp only [trans_assoc] at h ⊢
    exact h
  -- carried back by the rotation
  set R := rigidStep 4
  set X := (halfTurn 4 hn 1).trans ((halfTurn 4 hn 0).trans (halfTurn 4 hn 0))
  have past : ∀ {p q p' q' : Morphism.MarkedDiffeo (standardSphere 4) (standardSphere 4)},
      p.trans R = R.trans p' → q.trans R = R.trans q' →
        (p.trans q).trans R = R.trans (p'.trans q') := fun hp hq => by
    rw [trans_assoc, hq, ← trans_assoc, hp, trans_assoc]
  have hX : X.trans R = R.trans (B.trans (A.trans A)) :=
    past (halfTurn_trans_rigidStep hn 1)
      (past (halfTurn_trans_rigidStep hn 0) (halfTurn_trans_rigidStep hn 0))
  have hY : ((((pointTurn 4 3 1).trans (pointTurn 4 0 (-1))).trans (pointTurn 4 1 (-1))).trans
      (pointTurn 4 2 (-1))).trans R = R.trans C := by
    rw [past (past (past (pointTurn_trans_rigidStep 3 1) (pointTurn_trans_rigidStep 0 (-1)))
      (pointTurn_trans_rigidStep 1 (-1))) (pointTurn_trans_rigidStep 2 (-1))]
    refine congrArg R.trans ?_
    rw [hC, show (3 : Fin 4) + 1 = 0 by decide, show (0 : Fin 4) + 1 = 1 by decide,
      show (1 : Fin 4) + 1 = 2 by decide, show (2 : Fin 4) + 1 = 3 by decide,
      trans_assoc, trans_assoc, pointTurn_left_comm (0 : Fin 4) 1,
      pointTurn_left_comm (0 : Fin 4) 2, pointTurn_comm (0 : Fin 4) 3]
  have h := hstep.trans_left R
  rw [← past hX hX, ← hY] at h
  exact isotopic_of_trans_right R h

end MarkedSurface

end BordismB
