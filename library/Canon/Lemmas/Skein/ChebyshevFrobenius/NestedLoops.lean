/-
Two nested loops around a puncture have the same class in the skein algebra.
-/
import Canon.Lemmas.Skein.AnnulusClass
import Canon.Lemmas.Skein.ChebyshevFrobenius.CollarCircle
import Canon.Lemmas.Skein.ChebyshevFrobenius.NestedBordism
import Canon.Lemmas.Skein.ChebyshevFrobenius.NestedTransfer
import Canon.Lemmas.Skein.ChebyshevFrobenius.PlanarAnnulus
import Canon.Lemmas.Skein.FiniteGeneration.EndPush

/-!
# Nested loops around a puncture have the same class

Two smooth simple closed curves of a punctured surface which bound, in the closed surface, nested
discs around the same puncture have the same class in the skein algebra, for every ring and every
parameter.

The region between the two curves is a bordism from the circle to the circle
(`Skein.KCF.exists_bordism_of_nested`), homeomorphic to an annulus, so it has a planar model
(`BordismB.exists_annulusModel`): the closed unit disc minus the image of the open unit disc under
an embedding `h` of a larger disc, the incoming circle being the unit circle.  In the model, a
level of the outgoing collar is the image under `h` of a circle slightly larger than the unit
circle, and a level of the incoming collar is a closed curve close to the unit circle
(`Skein.KCF.exists_forall_transverse_inCollar`); these two curves are the ends of a smooth planar
annulus inside the model (`Skein.KCF.exists_planar_annulus`).  Carried back to the surface, this
annulus shows that the two levels have the same class (`Skein.curveClass_range_eq_of_annulus`),
and each level has the class of the loop at its end of the region.

## Main results

* `Skein.KCF.curveClass_eq_of_nested_halfSpace`: the statement for surfaces over the half-plane.
* `Skein.KCF.curveClass_eq_of_nested`: the statement for surfaces over any model.
-/

open scoped Manifold ContDiff
open Set Metric

noncomputable section

namespace Skein.KCF

section HalfSpace

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F]

open BordismB PlanarDomain Manifold in
/-- Two smooth simple closed curves of a punctured surface over the half-plane which bound nested
discs around the same puncture have the same class in the skein algebra. -/
theorem curveClass_eq_of_nested_halfSpace {R : Type*} [CommRing R]
    (o : Manifold.Orientation (𝓡∂ 2) F) (A : Rˣ) {Sbar : Type*} [TopologicalSpace Sbar]
    {g s : ℕ} (ι : F → Sbar) (hS : Surface.IsPuncturedSurface ι g s) {v : Sbar}
    (hv : v ∉ range ι) (γ γ' : C(Circle, F)) (hinj : Function.Injective γ)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ fun t : ℝ => γ (Circle.exp t))
    (himm : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    (hinj' : Function.Injective γ')
    (hsm' : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ fun t : ℝ => γ' (Circle.exp t))
    (himm' : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t : ℝ => γ' (Circle.exp t)) t ≠ 0)
    {f f' : ↥(closedBall (0 : ℂ) 1) → Sbar} (hf : Topology.IsEmbedding f)
    (hfC : f '' {z | ‖(z : ℂ)‖ = 1} = ι '' range γ) (hfV : range f ∩ (range ι)ᶜ = {v})
    (hf' : Topology.IsEmbedding f') (hfC' : f' '' {z | ‖(z : ℂ)‖ = 1} = ι '' range γ')
    (hfV' : range f' ∩ (range ι)ᶜ = {v}) (hnest : range f' ⊆ f '' {z | ‖(z : ℂ)‖ < 1}) :
    curveClass o R A (range γ) = curveClass o R A (range γ') := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨X, j, hj, hjinj, hjloc, ⟨e⟩, ε₁, hε₁, hin, hout⟩ :=
    exists_bordism_of_nested o ι hS hv γ γ' hinj hsm himm hinj' hsm' himm' hf hfC hfV hf' hfC'
      hfV' hnest
  have hconn : ConnectedSpace X.carrier := X.connectedSpace_of_homeomorph_annulus e
  obtain ⟨Θ, Ξ, h, -, hΞ, hhloc, hhinj, hhsub, hrange, hΘin, hΘout, hΞloc, hΘsm, hlev⟩ :=
    exists_annulusModel X (X.genus_eq_zero_of_homeomorph_annulus e)
  have hΘinj : Function.Injective Θ := Function.LeftInverse.injective hΞ
  have hΘmem : ∀ x, Θ x ∈ closedBall (0 : ℂ) 1 \ h '' ball 0 1 := fun x =>
    hrange ▸ mem_range_self x
  have hnorm : ∀ x, ‖Θ x‖ ≤ 1 := fun x => by simpa using (hΘmem x).1
  have hhc : ∀ ρ : ℝ, ρ < 3 / 2 → ContinuousOn h (closedBall 0 ρ) := fun ρ hρ z hz =>
    (hhloc z (closedBall_subset_ball hρ hz)).contMDiffAt.continuousAt.continuousWithinAt
  -- the open annulus of the plane and its parametrisation of the interior of the bordism
  set W : Set ℂ := ball 0 1 \ h '' closedBall 0 1 with hWdef
  have hΘΞ : ∀ z ∈ W, Θ (Ξ z) = z := by
    intro z hz
    have hzr : z ∈ range Θ := by
      rw [hrange]
      exact ⟨ball_subset_closedBall hz.1, fun hz' => hz.2 (image_mono ball_subset_closedBall hz')⟩
    obtain ⟨x, rfl⟩ := hzr
    rw [hΞ]
  have hint : ∀ z ∈ W, Ξ z ∈ (𝓡∂ 2).interior X.carrier := by
    intro z hz
    refine ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint (Ξ z)).resolve_right fun hb => ?_
    have hb' : Ξ z ∈ (𝓡∂ 2).boundary X.carrier := hb
    rw [X.boundary_eq] at hb'
    rcases hb' with hb' | hb'
    · obtain ⟨w, hw⟩ : ∃ w : Circle, Ξ z = X.inCollar (halfLineMk 0, w) :=
        (mem_image_halfLine_zero_iff X.inCollar (Ξ z)).1 hb'
      have h1 : z = w := by rw [← hΘΞ z hz, hw, hΘin]
      have h2 : ‖z‖ < 1 := by simpa using hz.1
      rw [h1, Circle.norm_coe] at h2
      exact lt_irrefl _ h2
    · obtain ⟨w, hw⟩ : ∃ w : Circle, Ξ z = X.outCollar (halfLineMk 0, w) :=
        (mem_image_halfLine_zero_iff X.outCollar (Ξ z)).1 hb'
      have h1 : z = h w := by rw [← hΘΞ z hz, hw, hΘout]
      exact hz.2 ⟨w, by rw [mem_closedBall_zero_iff, Circle.norm_coe], h1.symm⟩
  have hq : ∀ z ∈ W, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (fun z => j (Ξ z)) z := fun z hz =>
    IsLocalDiffeomorphAt.comp (𝓡∂ 2) F (hΞloc z hz) (hjloc _ (hint z hz))
  have hqinj : InjOn (fun z => j (Ξ z)) W := by
    intro z hz z' hz' hzz'
    have h1 : Ξ z = Ξ z' := hjinj hzz'
    rw [← hΘΞ z hz, h1, hΘΞ z' hz']
  -- the level of the outgoing collar and the radii
  have ht₁ : 0 < ε₁ / 2 := by positivity
  have ht₁' : ε₁ / 2 < ε₁ := by linarith
  have hr₁ : 1 < kappa (ε₁ / 2) := one_lt_kappa_iff.2 ht₁
  have hr₁' : kappa (ε₁ / 2) < 3 / 2 := kappa_lt _
  set r₃ : ℝ := (kappa (ε₁ / 2) + 3 / 2) / 2 with hr₃def
  have h13 : kappa (ε₁ / 2) < r₃ := by linarith
  have hr₃ : r₃ < 3 / 2 := by linarith
  -- the image of the disc of radius `r₃` stays away from the unit circle
  obtain ⟨m, hm1, hm⟩ : ∃ m : ℝ, m < 1 ∧ ∀ x : ℂ, ‖x‖ ≤ r₃ → ‖h x‖ ≤ m := by
    obtain ⟨x₀, hx₀, hmax⟩ := (isCompact_closedBall (0 : ℂ) r₃).exists_isMaxOn
      (nonempty_closedBall.2 (by linarith)) (hhc _ hr₃).norm
    refine ⟨‖h x₀‖, ?_, fun x hx => hmax (mem_closedBall_zero_iff.2 hx)⟩
    have h1 : h x₀ ∈ ball (0 : ℂ) 1 := hhsub ⟨x₀, closedBall_subset_ball hr₃ hx₀, rfl⟩
    simpa using h1
  have ha : ‖h 0‖ < 1 := by
    have h1 : h 0 ∈ ball (0 : ℂ) 1 := hhsub ⟨0, mem_ball_self (by norm_num), rfl⟩
    simpa using h1
  -- the level of the incoming collar
  obtain ⟨t₀, ht₀, hC⟩ := exists_forall_transverse_inCollar X hΘsm hΘinj hnorm hΘin ha hm1
  have hmin : 0 < min t₀ ε₁ := lt_min ht₀ hε₁
  have htpos : 0 < min t₀ ε₁ / 2 := by positivity
  have ht0 : min t₀ ε₁ / 2 < t₀ := by
    have := min_le_left t₀ ε₁
    linarith
  have htε : min t₀ ε₁ / 2 < ε₁ := by
    have := min_le_right t₀ ε₁
    linarith
  obtain ⟨hCsm, hC1, hCm, hCre, hCtr⟩ := hC _ htpos ht0
  -- the planar annulus
  obtain ⟨G, hG, hGper, hGmem, hGimm, hGinj, hG0, hG1⟩ := exists_planar_annulus hhloc hhinj
    hr₁ h13 hr₃ hCsm (fun θ => by simp only [Circle.periodic_exp θ]) hC1
    (fun θ x hx => (hm x hx).trans_lt (hCm θ)) hCre hCtr
  -- the annulus of the surface
  have hGm : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ G := hG.contMDiff
  have hfsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ fun p : ℝ × ℝ => j (Ξ (G p)) := fun p =>
    ContMDiffAt.comp (g := fun z => j (Ξ z)) p (hq (G p) (hGmem p)).contMDiffAt (hGm p)
  have key := curveClass_range_eq_of_annulus o R A hfsm (fun s t => by rw [hGper])
    (fun s t ht => by
      have hd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡∂ 2) (fun z => j (Ξ z)) (G (s, t)) :=
        (hq _ (hGmem _)).contMDiffAt.mdifferentiableAt hn
      have hdG : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G (s, t) :=
        (hGm (s, t)).mdifferentiableAt hn
      have hcomp : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun p : ℝ × ℝ => j (Ξ (G p))) (s, t) =
          (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) (fun z => j (Ξ z)) (G (s, t))).comp
            (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G (s, t)) :=
        mfderiv_comp (s, t) hd hdG
      rw [hcomp]
      have h1 : Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) (fun z => j (Ξ z)) (G (s, t))) := by
        have h2 := (hq _ (hGmem (s, t))).mfderivToContinuousLinearEquiv_coe hn
        rw [← h2]
        exact ((hq _ (hGmem (s, t))).mfderivToContinuousLinearEquiv hn).injective
      have h3 : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G (s, t)) := by
        rw [mfderiv_eq_fderiv]
        exact hGimm s t ht
      exact h1.comp h3)
    (fun s t s' t' ht ht' heq => hGinj s t s' t' ht ht' (hqinj (hGmem _) (hGmem _) heq))
  -- the two ends of the annulus are levels of the collars
  have e0 : (range fun s : ℝ => j (Ξ (G (s, 0)))) =
      range fun w : Circle => j (X.outCollar (halfLineMk (ε₁ / 2), w)) := by
    have h1 : (range fun s : ℝ => j (Ξ (G (s, 0)))) =
        (fun z => j (Ξ z)) '' (range fun s => G (s, 0)) := by
      rw [← range_comp]
      rfl
    rw [h1, hG0]
    ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      have hx0 : x ≠ 0 := by
        rintro rfl
        rw [mem_sphere_zero_iff_norm, norm_zero] at hx
        linarith [kappa_pos (ε₁ / 2)]
      refine ⟨dir x, ?_⟩
      have h2 : polar 0 1 (ε₁ / 2, dir x) = x := by
        rw [polar, zero_add, one_mul, ← mem_sphere_zero_iff_norm.1 hx]
        exact norm_mul_dir hx0
      have h3 : h x = Θ (X.outCollar (halfLineMk (ε₁ / 2), dir x)) := by
        rw [hlev (ε₁ / 2) ht₁.le (dir x), h2]
      show j (X.outCollar (halfLineMk (ε₁ / 2), dir x)) = j (Ξ (h x))
      rw [h3, hΞ]
    · rintro ⟨w, rfl⟩
      refine ⟨h (polar 0 1 (ε₁ / 2, w)), ⟨polar 0 1 (ε₁ / 2, w), ?_, rfl⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_polar_zero_one]
      · show j (Ξ (h (polar 0 1 (ε₁ / 2, w)))) = _
        rw [← hlev (ε₁ / 2) ht₁.le w, hΞ]
  have e1 : (range fun s : ℝ => j (Ξ (G (s, 1)))) =
      range fun w : Circle => j (X.inCollar (halfLineMk (min t₀ ε₁ / 2), w)) := by
    have h1 : (range fun s : ℝ => j (Ξ (G (s, 1)))) =
        (fun z => j (Ξ z)) '' (range fun s => G (s, 1)) := by
      rw [← range_comp]
      rfl
    rw [h1, hG1]
    ext y
    constructor
    · rintro ⟨_, ⟨θ, rfl⟩, rfl⟩
      exact ⟨Circle.exp θ, by simp only [hΞ]⟩
    · rintro ⟨w, rfl⟩
      refine ⟨_, ⟨Complex.arg w, rfl⟩, ?_⟩
      simp only [hΞ, Circle.exp_arg]
  rw [curveClass_eq_of_coboundSmoothAnnulus o R A (hin _ htpos htε), ← e1, ← key, e0,
    ← curveClass_eq_of_coboundSmoothAnnulus o R A (hout _ ht₁ ht₁')]

end HalfSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- Two smooth simple closed curves of a punctured surface which bound, in the closed surface,
nested discs around the same puncture have the same class in the skein algebra. -/
theorem curveClass_eq_of_nested {R : Type*} [CommRing R] (o : Manifold.Orientation I S) (A : Rˣ)
    {Sbar : Type*} [TopologicalSpace Sbar] {g s : ℕ} (ι : S → Sbar)
    (hS : Surface.IsPuncturedSurface ι g s) {v : Sbar} (hv : v ∉ range ι)
    (γ γ' : C(Circle, S)) (hinj : Function.Injective γ)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => γ (Circle.exp t))
    (himm : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    (hint : ∀ z, I.IsInteriorPoint (γ z)) (hinj' : Function.Injective γ')
    (hsm' : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => γ' (Circle.exp t))
    (himm' : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ' (Circle.exp t)) t ≠ 0)
    (hint' : ∀ z, I.IsInteriorPoint (γ' z))
    {f f' : ↥(closedBall (0 : ℂ) 1) → Sbar} (hf : Topology.IsEmbedding f)
    (hfC : f '' {z | ‖(z : ℂ)‖ = 1} = ι '' range γ) (hfV : range f ∩ (range ι)ᶜ = {v})
    (hf' : Topology.IsEmbedding f') (hfC' : f' '' {z | ‖(z : ℂ)‖ = 1} = ι '' range γ')
    (hfV' : range f' ∩ (range ι)ᶜ = {v}) (hnest : range f' ⊆ f '' {z | ‖(z : ℂ)‖ < 1}) :
    curveClass o R A (range γ) = curveClass o R A (range γ') :=
  curveClass_eq_of_nested_of_forall_halfSpace A
    (fun _ _ _ _ _ o₀ ι₀ hS₀ hv₀ γ₀ γ₀' h1 h2 h3 h4 h5 h6 _ _ h7 h8 h9 h10 h11 h12 h13 =>
      curveClass_eq_of_nested_halfSpace o₀ A ι₀ hS₀ hv₀ γ₀ γ₀' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
        h12 h13)
    o ι hS hv γ γ' hinj hsm himm hint hinj' hsm' himm' hint' hf hfC hfV hf' hfC' hfV' hnest

end Skein.KCF
