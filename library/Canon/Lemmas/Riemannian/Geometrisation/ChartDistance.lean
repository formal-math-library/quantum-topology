/-
Riemannian distances read in parametrisations with bounded speed.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# Distances in parametrisations

A smooth map from a convex set of coordinates that moves a vector at most `a` brings the ends of
the segment within distance `a`.  A parametrisation that stretches tangent vectors at least by the
factor `c` on a closed ball of radius `s` has every point at distance less than `c s` from the
image of the centre in the image of that ball.  These give uniform charts their metric properties.

## Main results

* `Manifold.riemannianEDist_le_of_segment`: segments bound distances.
* `Manifold.exists_eq_of_riemannianEDist_lt`: short paths stay in a parametrised ball.
-/

open Bundle Set Metric MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [∀ x : M, ENorm (TangentSpace 𝓘(ℝ, E) x)]

/-- If a map moves the vector `z - y` at most `a` along the segment, the images of the ends have
distance at most `a`. -/
theorem riemannianEDist_le_of_segment [∀ x : M, ENormSMulClass ℝ (TangentSpace 𝓘(ℝ, E) x)] {f : E → M} {y z : E} {a : ℝ≥0∞}
    (hf : ∀ w ∈ segment ℝ y z, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 f w)
    (h : ∀ w ∈ segment ℝ y z, ‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f w (z - y)‖ₑ ≤ a) :
    riemannianEDist 𝓘(ℝ, E) (f y) (f z) ≤ a := by
  let η : ℝ → E := fun t => y + t • (z - y)
  have hηs : MapsTo η (Icc 0 1) (segment ℝ y z) := fun t ht => by
    rw [segment_eq_image']
    exact ⟨t, ht, rfl⟩
  have hηd : ∀ t, HasDerivAt η (z - y) t := fun t => by
    simpa [η] using ((hasDerivAt_id t).smul_const (z - y)).const_add y
  have hηm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 η :=
    contMDiff_iff_contDiff.2 (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (f ∘ η) (Icc 0 1) := fun t ht =>
    ((hf _ (hηs ht)).comp t (hηm t)).contMDiffWithinAt
  refine (riemannianEDist_le_pathELength hγ (by simp [η]) (by simp [η]) zero_le_one).trans ?_
  rw [pathELength_eq_lintegral_mfderivWithin_Icc]
  calc ∫⁻ t in Icc (0 : ℝ) 1, ‖mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (f ∘ η) (Icc 0 1) t 1‖ₑ
      ≤ ∫⁻ _ in Icc (0 : ℝ) 1, a := by
        refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
        have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) t :=
          (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt
        have h1 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) η (Icc 0 1) t (1 : ℝ) = z - y := by
          rw [mfderivWithin_eq_fderivWithin]
          show fderivWithin ℝ η (Icc 0 1) t 1 = z - y
          rw [fderivWithin_derivWithin]
          exact (hηd t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
        have hc : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (f ∘ η) (Icc 0 1) t =
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f (η t)).comp
              (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) η (Icc 0 1) t) :=
          mfderiv_comp_mfderivWithin t ((hf _ (hηs ht)).mdifferentiableAt one_ne_zero)
            ((hηm t).mdifferentiableAt one_ne_zero).mdifferentiableWithinAt hu
        refine le_of_eq_of_le (congrArg (fun v : TangentSpace 𝓘(ℝ, E) (f (η t)) => ‖v‖ₑ)
          ((congrArg (fun L : ℝ →L[ℝ] E => L 1) hc).trans
            (congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f (η t)) h1))) (h _ (hηs ht))
    _ = a := by simp

variable [FiniteDimensional ℝ E] [T2Space M]

/-- **Short paths stay in a parametrised ball.** If on `closedBall y s` the parametrisation `f`
multiplies lengths at least by `c`, every point at distance less than `c s` from `f y` is the
image of a point of the ball. -/
theorem exists_eq_of_riemannianEDist_lt {f : OpenPartialHomeomorph E M} {y : E} {s c : ℝ}
    (hs : 0 < s) (hc : 0 < c) (hsub : closedBall y s ⊆ f.source)
    (hf : ∀ w ∈ closedBall y s, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) f w)
    (hfs : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) 1 f.symm f.target)
    (hlow : ∀ w ∈ closedBall y s, ∀ v : E,
      ENNReal.ofReal c * ‖v‖ₑ ≤ ‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f w v‖ₑ)
    {q : M} (hq : riemannianEDist 𝓘(ℝ, E) (f y) q < ENNReal.ofReal (c * s)) :
    ∃ w ∈ closedBall y s, f w = q := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  by_contra hne
  obtain ⟨γ, hγ0, hγ1, hγ, hγL⟩ := exists_lt_of_riemannianEDist_lt hq
  have hball : ball y s ⊆ f.source := ball_subset_closedBall.trans hsub
  have hopen : IsOpen (f '' ball y s) := f.isOpen_image_of_subset_source isOpen_ball hball
  set bad : Set ℝ := Icc 0 1 ∩ γ ⁻¹' (f '' ball y s)ᶜ with hbad
  have hbadc : IsClosed bad :=
    hγ.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc hopen.isClosed_compl
  have hbad1 : (1 : ℝ) ∈ bad := ⟨right_mem_Icc.2 zero_le_one, fun ⟨w, hw, hwe⟩ =>
    hne ⟨w, ball_subset_closedBall hw, hwe.trans hγ1⟩⟩
  set T := sInf bad with hT
  have hTbad : T ∈ bad := hbadc.csInf_mem ⟨1, hbad1⟩ ⟨0, fun t ht => ht.1.1⟩
  have hgood : ∀ t ∈ Ico 0 T, γ t ∈ f '' ball y s := fun t ht => by
    by_contra h
    exact absurd (csInf_le ⟨0, fun t ht => ht.1.1⟩
      (show t ∈ bad from ⟨⟨ht.1, ht.2.le.trans hTbad.1.2⟩, h⟩)) (not_le.2 ht.2)
  have hT0 : 0 < T := by
    refine lt_of_le_of_ne hTbad.1.1 fun h => hTbad.2 ⟨y, mem_ball_self hs, ?_⟩
    rw [← hγ0, h]
  have hTim : γ T ∈ f '' closedBall y s := by
    have hK : IsClosed (f '' closedBall y s) :=
      ((isCompact_closedBall y s).image_of_continuousOn (f.continuousOn.mono hsub)).isClosed
    have : (𝓝[Ico 0 T] T).NeBot := mem_closure_iff_nhdsWithin_neBot.1
      (by rw [closure_Ico hT0.ne]; exact right_mem_Icc.2 hT0.le)
    refine hK.mem_of_tendsto (f := γ) (b := 𝓝[Ico 0 T] T) ((hγ.continuousOn T hTbad.1).mono
      fun t ht => ⟨ht.1, ht.2.le.trans hTbad.1.2⟩).tendsto ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact image_mono ball_subset_closedBall (hgood t ht)
  have himg : ∀ t ∈ Icc 0 T, γ t ∈ f '' closedBall y s := fun t ht =>
    ht.2.eq_or_lt.elim (fun h => h ▸ hTim) fun h =>
      image_mono ball_subset_closedBall (hgood t ⟨ht.1, h⟩)
  set u : ℝ → E := fun t => f.symm (γ t) with hu
  have hu_mem : ∀ t ∈ Icc 0 T, u t ∈ closedBall y s ∧ γ t ∈ f.target ∧ f (u t) = γ t :=
    fun t ht => by
      obtain ⟨w, hw, hwe⟩ := himg t ht
      have : u t = w := by simp only [u]; rw [← hwe, f.left_inv (hsub hw)]
      exact ⟨this ▸ hw, hwe ▸ f.map_source (hsub hw), this ▸ hwe⟩
  have hus : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 u (Icc 0 T) :=
    hfs.comp (hγ.mono (Icc_subset_Icc le_rfl hTbad.1.2)) fun t ht => (hu_mem t ht).2.1
  have hu0 : u 0 = y := by simp only [u]; rw [hγ0, f.left_inv (hball (mem_ball_self hs))]
  have hsT : s ≤ ‖u T - u 0‖ := by
    rw [hu0]
    by_contra h
    exact hTbad.2 ⟨u T, mem_ball_iff_norm.2 (not_le.1 h), (hu_mem T (right_mem_Icc.2 hT0.le)).2.2⟩
  have hkey : ENNReal.ofReal (c * s) ≤ pathELength 𝓘(ℝ, E) γ 0 1 := by
    calc ENNReal.ofReal (c * s) ≤ ENNReal.ofReal c * ‖u T - u 0‖ₑ := by
          rw [← ofReal_norm, ← ENNReal.ofReal_mul hc.le]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsT hc.le)
      _ ≤ ENNReal.ofReal c * ∫⁻ t in Icc 0 T, ‖derivWithin u (Icc 0 T) t‖ₑ :=
          mul_le_mul_right (enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc
            (contMDiffOn_iff_contDiffOn.1 hus) hT0.le) _
      _ ≤ pathELength 𝓘(ℝ, E) γ 0 T := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            pathELength_eq_lintegral_mfderivWithin_Icc]
          refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
          have hu' : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc 0 T) t :=
            (uniqueDiffOn_Icc hT0 t ht).uniqueMDiffWithinAt
          have hud : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) u (Icc 0 T) t :=
            (hus t ht).mdifferentiableWithinAt one_ne_zero
          have h1 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc 0 T) t =
              (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f (u t)).comp
                (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) u (Icc 0 T) t) := by
            rw [← mfderiv_comp_mfderivWithin t (hf _ (hu_mem t ht).1) hud hu']
            exact mfderivWithin_congr (fun w hw => (hu_mem w hw).2.2.symm)
              (hu_mem t ht).2.2.symm
          rw [h1]
          have hpt : ∀ p q : M, p = q → ∀ v : E,
              @enorm (TangentSpace 𝓘(ℝ, E) p) _ v = @enorm (TangentSpace 𝓘(ℝ, E) q) _ v := by
            rintro p _ rfl v
            rfl
          refine le_trans (le_of_eq ?_)
            ((hlow _ (hu_mem t ht).1 (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) u (Icc 0 T) t (1 : ℝ))).trans_eq
              (hpt _ _ (hu_mem t ht).2.2 _))
          rw [mfderivWithin_eq_fderivWithin, ← fderivWithin_derivWithin]
          rfl
      _ ≤ pathELength 𝓘(ℝ, E) γ 0 1 := pathELength_mono le_rfl hTbad.1.2
  exact absurd (hkey.trans_lt hγL) (lt_irrefl _)

end Manifold
