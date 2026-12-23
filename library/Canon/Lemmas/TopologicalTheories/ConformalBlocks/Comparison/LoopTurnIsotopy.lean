/-
The double half turn of the four-pointed sphere as the end of an isotopy off two of its points.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.TorusFrames
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.SphereMotions
import Canon.Lemmas.Port.Manifold.Surface.Twists.CompactIsotopy

/-!
# The push of a point round another is isotopic to the identity

The double half turn of the first two of four standard points is the full turn of a cap round
both, with the small caps at the two points turned back.  The small cap at the second point may be
turned away, and when the centre of the large cap slides to the first point the turns left there
add to one which vanishes near that point.  All of this happens off a neighbourhood of the first
and the fourth point, so the push is isotopic to the identity with support in their complement.

## Main results

* `FarTopology.ConformalBlocks.isIsotopicToIdIn_loopTurn`: the isotopy.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Metric BordismB BordismB.MarkedSurface

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

noncomputable section

namespace Surface

/-- Turns by a fixed angle function are smooth in the centre and the point. -/
theorem contDiff_equatorTurn_centre {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) :
    ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => equatorTurn q.1 θ q.2 := by
  have hR : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => rotAxis q.1 q.2 := by
    have hp : ∀ i, ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => q.2 i :=
      fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
    have hc : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => Real.cos q.1 :=
      Real.contDiff_cos.comp contDiff_fst
    have hs : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => Real.sin q.1 :=
      Real.contDiff_sin.comp contDiff_fst
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · simpa [rotAxis_apply] using hp 0
    · simpa [rotAxis_apply] using (hc.mul (hp 1)).sub (hs.mul (hp 2))
    · simpa [rotAxis_apply] using (hs.mul (hp 1)).add (hc.mul (hp 2))
  have e : ∀ (β : ℝ) (p : EuclideanSpace ℝ (Fin 3)),
      equatorTurn β θ p = rotAxis β (equatorTurn 0 θ (rotAxis (-β) p)) := fun β p => by
    rw [← equatorTurn_rotAxis, zero_add]
    congr 1
    ext i
    fin_cases i <;> simp [rotAxis_apply]
    · linear_combination -(p 1) * Real.sin_sq_add_cos_sq β
    · linear_combination -(p 2) * Real.sin_sq_add_cos_sq β
  rw [funext fun q : ℝ × EuclideanSpace ℝ (Fin 3) => e q.1 q.2]
  exact hR.comp (contDiff_fst.prodMk ((contDiff_equatorTurn 0 hθ).comp
    (hR.comp (contDiff_fst.neg.prodMk contDiff_snd))))

end Surface

namespace Manifold

/-- Turns of the sphere by a fixed angle function are smooth in the centre and the point. -/
theorem contMDiff_sphereEquatorTurn_centre {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 =>
        sphereEquatorTurn q.1 θ hθ q.2 := by
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (2 + 1))) ∞
      fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 => (q.1, q.2.1) :=
    contMDiff_fst.prodMk_space ((contMDiff_coe_sphere (n := 2) (m := ∞)).comp contMDiff_snd)
  have h := (Surface.contDiff_equatorTurn_centre hθ).comp_contMDiff h2
  exact h.codRestrict_sphere fun q => (sphereEquatorTurn q.1 θ hθ q.2).2

end Manifold

namespace FarTopology.ConformalBlocks

/-- A turn whose angle vanishes outside a compact set is isotopic to the identity inside every set
containing it. -/
theorem isIsotopicToIdIn_sphereEquatorTurn (α : ℝ) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    {U K : Set (sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1)} (hK : IsCompact K) (hKU : K ⊆ U)
    (h : ∀ x ∉ K, θ ⟪Surface.equatorPoint α, x.1⟫ = 0) :
    Port.IsIsotopicToIdIn (𝓡 2) U (Manifold.sphereEquatorTurn α θ hθ) := by
  have hs : ∀ s : ℝ, ContDiff ℝ ∞ fun t => s * θ t := fun s => contDiff_const.mul hθ
  refine ⟨fun s => Manifold.sphereEquatorTurn α (fun t => s * θ t) (hs s),
    Manifold.contMDiff_sphereEquatorTurn_family α (fun q => q.1 * θ q.2)
      (contDiff_fst.mul (hθ.comp contDiff_snd)) hs,
    Manifold.contMDiff_sphereEquatorTurn_family α (fun q => -(q.1 * θ q.2))
      (contDiff_fst.mul (hθ.comp contDiff_snd)).neg fun s => (hs s).neg,
    fun x => Subtype.ext (Surface.equatorTurn_of_cos_eq_one (by simp)), ?_, K, hK, hKU,
    fun s x hx => Subtype.ext (Surface.equatorTurn_of_cos_eq_one (by simp [h x hx]))⟩
  funext x
  exact Subtype.ext (Surface.equatorTurn_congr (by rw [one_mul]) (by rw [one_mul]))

/-- Two turns by one angle function about centres joined by an arc differ by a map isotopic to the
identity inside a set, when outside a compact part of it every turn on the arc is trivial. -/
theorem isIsotopicToIdIn_slide {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) {a : ℝ} (ha : 0 ≤ a)
    {U K : Set (sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1)} (hK : IsCompact K) (hKU : K ⊆ U)
    (h : ∀ x ∉ K, ∀ β ∈ Icc 0 a, Real.cos (θ ⟪Surface.equatorPoint β, x.1⟫) = 1) :
    Port.IsIsotopicToIdIn (𝓡 2) U (Manifold.sphereEquatorTurn a θ hθ ∘
      (Manifold.sphereEquatorTurn 0 θ hθ).symm) := by
  set β : ℝ → ℝ := fun s => a * Real.smoothTransition s
  have hβ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ β :=
    (contDiff_const.mul Real.smoothTransition.contDiff).contMDiff
  have hmem : ∀ s, β s ∈ Icc 0 a := fun s => ⟨mul_nonneg ha (Real.smoothTransition.nonneg s),
    mul_le_of_le_one_right ha (Real.smoothTransition.le_one s)⟩
  have hfix : ∀ s, ∀ x ∉ K, Manifold.sphereEquatorTurn (β s) θ hθ x = x := fun s x hx =>
    Subtype.ext (Surface.equatorTurn_of_cos_eq_one (h x hx _ (hmem s)))
  have hfix₀ : ∀ x ∉ K, (Manifold.sphereEquatorTurn 0 θ hθ).symm x = x := fun x hx =>
    (Manifold.sphereEquatorTurn 0 θ hθ).toEquiv.symm_apply_eq.2
      (Subtype.ext (Surface.equatorTurn_of_cos_eq_one (h x hx 0 ⟨le_rfl, ha⟩))).symm
  have hfst : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
      fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 => β q.1 := hβ.comp contMDiff_fst
  have hΦ := (Manifold.contMDiff_sphereEquatorTurn_centre hθ).comp
    (hfst.prodMk ((Manifold.sphereEquatorTurn 0 θ hθ).symm.contMDiff.comp contMDiff_snd))
  have hΨ := (Manifold.sphereEquatorTurn 0 θ hθ).contMDiff.comp
    ((Manifold.contMDiff_sphereEquatorTurn_centre hθ.neg).comp (hfst.prodMk contMDiff_snd))
  refine ⟨fun s => (Manifold.sphereEquatorTurn 0 θ hθ).symm.trans
      (Manifold.sphereEquatorTurn (β s) θ hθ), hΦ.congr fun q => ?_, hΨ.congr fun q => ?_,
    fun x => ?_, ?_, K, hK, hKU, fun s x hx => ?_⟩
  · rfl
  · rfl
  · show Manifold.sphereEquatorTurn (β 0) θ hθ _ = x
    rw [show β 0 = 0 by simp [β]]
    exact (Manifold.sphereEquatorTurn 0 θ hθ).apply_symm_apply x
  · funext x
    show Manifold.sphereEquatorTurn (β 1) θ hθ _ = _
    rw [show β 1 = a by simp [β]]
    rfl
  · show Manifold.sphereEquatorTurn (β s) θ hθ _ = x
    exact (congrArg _ (hfix₀ x hx)).trans (hfix s x hx)

/-- **The push of the second point round the first is isotopic to the identity off the first and
the fourth point.** -/
theorem isIsotopicToIdIn_loopTurn :
    Port.IsIsotopicToIdIn (𝓡 2)
      ({standardPoint 4 0, standardPoint 4 3}ᶜ : Set (ClosedOrientedManifold.sphere 2).carrier)
      loopTurn.1 := by
  have hπ := Real.pi_pos
  set q := Surface.equatorPoint
  set K : Set (sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1) :=
    {x | ⟪q 0, x.1⟫ ≤ Real.cos (Real.pi / 16) ∧ ⟪q (3 * Real.pi / 2), x.1⟫ ≤ Real.cos (Real.pi / 16)}
  have hq : ∀ β, Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 =>
      ⟪q β, x.1⟫ := fun β => continuous_const.inner continuous_subtype_val
  have hK : IsCompact K :=
    ((isClosed_le (hq _) continuous_const).inter (isClosed_le (hq _) continuous_const)).isCompact
  have hlt : Real.cos (Real.pi / 16) < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) (by linarith)
  have hKU : K ⊆ ({standardPoint 4 0, standardPoint 4 3}ᶜ :
      Set (ClosedOrientedManifold.sphere 2).carrier) := by
    rintro x ⟨h0, h3⟩ (rfl | rfl)
    · rw [standardPoint_val, Surface.inner_equatorPoint,
        show 0 - standardAngle 4 0 = 0 by simp [standardAngle], Real.cos_zero] at h0
      linarith
    · rw [standardPoint_val, Surface.inner_equatorPoint,
        show 3 * Real.pi / 2 - standardAngle 4 3 = 0 by simp [standardAngle]; ring,
        Real.cos_zero] at h3
      linarith
  have hd : ∀ x ∉ K, Real.cos (Real.pi / 16) < ⟪q 0, x.1⟫ ∨
      Real.cos (Real.pi / 16) < ⟪q (3 * Real.pi / 2), x.1⟫ := fun x hx => by
    simpa only [K, mem_ofPred_eq, not_and_or, not_le] using hx
  set θ := capAngle (3 * Real.pi / (2 * (4 : ℕ))) (7 * Real.pi / (4 * (4 : ℕ))) (2 * Real.pi)
  set η := capAngle (Real.pi / (4 * (4 : ℕ))) (Real.pi / (2 * (4 : ℕ))) (-(2 * Real.pi))
  have hB := cos_pairRadius (n := 4) (by norm_num)
  have hb := cos_pointRadius 4
  have hθ : ContDiff ℝ ∞ θ := contDiff_capAngle _ _ _
  have hη : ContDiff ℝ ∞ η := contDiff_capAngle _ _ _
  -- the large cap where it is not moved
  have hθ₀ : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1, ∀ β ∈ Icc 0 (Real.pi / 4),
      Real.cos (Real.pi / 16) < ⟪q 0, x.1⟫ → θ ⟪q β, x.1⟫ = 2 * Real.pi := fun x β hβ h => by
    refine capAngle_of_le hB (Surface.le_inner_of_le (A := Real.pi / 16) (by positivity)
      (by norm_num; linarith) (by norm_num; linarith) ?_ (norm_sphere_val x) h)
    rw [sub_zero]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hβ.1 (by norm_num; linarith)
      (by norm_num; linarith [hβ.2])
  have hθ₃ : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1, ∀ β ∈ Icc 0 (Real.pi / 4),
      Real.cos (Real.pi / 16) < ⟪q (3 * Real.pi / 2), x.1⟫ → θ ⟪q β, x.1⟫ = 0 := fun x β hβ h => by
    refine capAngle_of_ge hB (Surface.inner_le_of_add_le (A := Real.pi / 16) (by positivity)
      (by positivity) (by norm_num; linarith) ?_ (norm_sphere_val x) h)
    exact cos_le_cos_of_mem (by positivity) (by norm_num; linarith [hβ.2])
      (by norm_num; linarith [hβ.1])
  have hη₀ : ∀ x ∉ K, θ ⟪q 0, x.1⟫ + η ⟪q 0, x.1⟫ = 0 := fun x hx => by
    rcases hd x hx with h | h
    · rw [hθ₀ x 0 ⟨le_rfl, by linarith⟩ h, show η _ = -(2 * Real.pi) from
        capAngle_of_le hb (by norm_num at h ⊢; exact h.le), add_neg_cancel]
    · rw [hθ₃ x 0 ⟨le_rfl, by linarith⟩ h, show η _ = 0 from
        capAngle_of_ge hb (Surface.inner_le_of_add_le (A := Real.pi / 16) (by positivity)
          (by positivity) (by norm_num; linarith)
          (cos_le_cos_of_mem (by positivity) (by norm_num; linarith) (by norm_num; linarith))
          (norm_sphere_val x) h), add_zero]
  have hη₁ : ∀ x ∉ K, η ⟪q (Real.pi / 2), x.1⟫ = 0 := fun x hx => by
    rcases hd x hx with h | h <;>
    refine capAngle_of_ge hb (Surface.inner_le_of_add_le (A := Real.pi / 16) (by positivity)
      (by positivity) (by norm_num; linarith) ?_ (norm_sphere_val x) h)
    · rw [← Real.cos_neg]
      exact cos_le_cos_of_mem (by positivity) (by norm_num; linarith) (by norm_num; linarith)
    · exact cos_le_cos_of_mem (by positivity) (by norm_num; linarith) (by norm_num; linarith)
  have e : ⇑loopTurn.1 = (Manifold.sphereEquatorTurn (Real.pi / 4) θ hθ ∘
      (Manifold.sphereEquatorTurn 0 θ hθ).symm) ∘
      (Manifold.sphereEquatorTurn 0 (fun t => θ t + η t) (hθ.add hη) ∘
        Manifold.sphereEquatorTurn (Real.pi / 2) η hη) := by
    funext (x : (ClosedOrientedManifold.sphere 2).carrier)
    rw [loopTurn, halfTurn_trans_halfTurn]
    show pairCap 4 0 (2 * Real.pi) (pointCap 4 0 (2 * Real.pi * ((-1 : ℤ) : ℝ))
      (pointCap 4 (0 + 1) (2 * Real.pi * ((-1 : ℤ) : ℝ)) x)) = _
    have hc : 2 * Real.pi * ((-1 : ℤ) : ℝ) = -(2 * Real.pi) := by push_cast; ring
    have hP : ∀ y, Manifold.sphereEquatorTurn 0 (fun t => θ t + η t) (hθ.add hη) y =
        Manifold.sphereEquatorTurn 0 θ hθ (Manifold.sphereEquatorTurn 0 η hη y) := fun y =>
      Subtype.ext (Surface.equatorTurn_equatorTurn 0 θ η y.1).symm
    refine Eq.trans ?_ (congrArg (Manifold.sphereEquatorTurn (Real.pi / 4) θ hθ)
      ((congrArg _ (hP _)).trans (Diffeomorph.symm_apply_apply _ _))).symm
    refine Subtype.ext ?_
    rw [hc, pairCap_val, pointCap_val, pointCap_val,
      show standardAngle 4 0 + Real.pi / (4 : ℕ) = Real.pi / 4 by simp [standardAngle],
      show standardAngle 4 0 = 0 by simp [standardAngle],
      show standardAngle 4 (0 + 1) = Real.pi / 2 by simp [standardAngle]; ring]
    exact ((Manifold.sphereEquatorTurn_val _ θ hθ _).trans (congrArg _
      ((Manifold.sphereEquatorTurn_val _ η hη _).trans
        (congrArg _ (Manifold.sphereEquatorTurn_val _ η hη x))))).symm
  rw [e]
  refine (isIsotopicToIdIn_slide hθ (by positivity) hK hKU fun x hx β hβ => ?_).comp
    ((isIsotopicToIdIn_sphereEquatorTurn 0 (hθ.add hη) hK hKU hη₀).comp
      (isIsotopicToIdIn_sphereEquatorTurn (Real.pi / 2) hη hK hKU hη₁))
  rcases hd x hx with h | h
  · rw [hθ₀ x β hβ h, Real.cos_two_pi]
  · rw [hθ₃ x β hβ h, Real.cos_zero]

end FarTopology.ConformalBlocks
