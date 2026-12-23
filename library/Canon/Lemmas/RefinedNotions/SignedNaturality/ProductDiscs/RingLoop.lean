/-
The circle round a disc of a surface, carried to another surface.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.BorderDomains
import Canon.Lemmas.FloerTheory.SuturedShellSigns.PulledBackPath
import Canon.Lemmas.FloerAnalysis.CLS.CompactSupport
import Canon.Lemmas.FloerAnalysis.CLS.SmallCircle
import Canon.Lemmas.FloerAnalysis.CLS.SphereClass
import Canon.Lemmas.FloerAnalysis.Stab.SplitTorus

/-!
# Circles round a disc in a second surface

Let a partial biholomorphism between closed surfaces be defined off a coordinate disc of the first.
A circle round the disc bounds the rest of the first surface, so its image in the second surface
is invisible to the additive invariants of paths.  With a fixed point added it is therefore null
homotopic among the pairs of points of the second surface.

## Main results

* `RefinedNotions.SignedNaturality.ringLoop_eq_zero`: the circle is invisible to additive invariants.
* `RefinedNotions.SignedNaturality.exists_ringHomotopy`: with a point added it is null homotopic.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric Filter Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Stab FloerTheory.SuturedShellSigns.PointPath
open Supplements.ContactIndependence

noncomputable section

namespace RefinedNotions.SignedNaturality

universe u v

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {S' : Type v} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']
  {κ : OpenPartialHomeomorph S ℂ} {e : OpenPartialHomeomorph S S'} {r₀ ρ : ℝ}

variable (hκ : κ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hball : closedBall 0 1 ⊆ κ.target)
  (he : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source) (hes : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target)
  (h0 : r₀ < ρ) (hρ : 0 < ρ) (h1 : ρ < 1) (hsrc : (κ.symm '' closedBall 0 r₀)ᶜ ⊆ e.source)

omit [RiemannSurface S] [RiemannSurface S'] in
include hκ he hes in
/-- The coordinate of the first surface, read on the second one, is holomorphic with its inverse. -/
theorem mdifferentiable_carriedChart : (e.symm.trans κ).MDifferentiable 𝓘(ℂ) 𝓘(ℂ) :=
  OpenPartialHomeomorph.MDifferentiable.trans (e := e.symm)
    ⟨hes.mdifferentiableOn (by simp), he.mdifferentiableOn (by simp)⟩
    ⟨(contMDiffOn_of_mem_maximalAtlas hκ).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas hκ).mdifferentiableOn (by simp)⟩

omit [ChartedSpace ℂ S] [RiemannSurface S] in
include hball in
/-- The points off a disc that are read in the coordinate. -/
theorem mem_image_closedBall_iff {w : ℂ} {r : ℝ} (hr : r < 1) (hw : w ∈ κ.target) :
    κ.symm w ∈ κ.symm '' closedBall 0 r ↔ ‖w‖ ≤ r := by
  constructor
  · rintro ⟨w', hw', h⟩
    rw [κ.symm.injOn (hball (closedBall_subset_closedBall hr.le hw')) hw h] at hw'
    exact mem_closedBall_zero_iff.1 hw'
  · exact fun h => ⟨w, mem_closedBall_zero_iff.2 h, rfl⟩

/-- The circle of radius `ρ` in the coordinate `κ`, carried by `e`. -/
def ringCircle (κ : OpenPartialHomeomorph S ℂ) (e : OpenPartialHomeomorph S S') (ρ : ℝ)
    (ζ : Circle) : S' :=
  e (κ.symm (ρ * ζ))

omit [ChartedSpace ℂ S] [RiemannSurface S] [ChartedSpace ℂ S'] [RiemannSurface S'] in
include hball h0 hρ h1 hsrc in
/-- The circle lies in the carried part. -/
theorem ring_mem_target (ζ : Circle) : (ρ * ζ : ℂ) ∈ (e.symm.trans κ).target := by
  have hn : ‖(ρ * ζ : ℂ)‖ = ρ := by simp [abs_of_pos hρ, Circle.norm_coe]
  have ht : (ρ * ζ : ℂ) ∈ κ.target := hball (mem_closedBall_zero_iff.2 (hn.le.trans h1.le))
  exact ⟨ht, hsrc fun h => by
    have := (mem_image_closedBall_iff hball (h0.trans h1) ht).1 h
    linarith⟩

omit [RiemannSurface S] [RiemannSurface S'] in
include hκ hball he hes h0 hρ h1 hsrc in
/-- The circle is simple, smooth and regular. -/
theorem isArrangement_ringCircle : IsArrangement fun _ : Unit => ringCircle κ e ρ := by
  have : RiemannSurface ℂ := ⟨⟩
  set ψ := e.symm.trans κ
  have hb : closedBall (chartAt ℂ (0 : ℂ) 0) ρ ⊆ (chartAt ℂ (0 : ℂ)).target := subset_univ _
  have hc : ∀ ζ, coordCircle (0 : ℂ) ρ ζ = ρ * ζ := fun ζ => zero_add _
  have hq : ringCircle κ e ρ = ψ.symm ∘ coordCircle (0 : ℂ) ρ := funext fun ζ =>
    congrArg ψ.symm (hc ζ).symm
  have ht : ∀ ζ, coordCircle (0 : ℂ) ρ ζ ∈ ψ.target := fun ζ =>
    hc ζ ▸ ring_mem_target hball h0 hρ h1 hsrc ζ
  have hm := (mdifferentiable_carriedChart hκ he hes).symm
  have hs : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω ψ.symm ψ.target :=
    he.comp ((contMDiffOn_symm_of_mem_maximalAtlas hκ).mono inter_subset_left) fun z hz => hz.2
  rw [hq]
  refine ⟨fun _ => fun z w h => injective_coordCircle hρ hb (ψ.symm.injOn (ht z) (ht w) h),
    fun _ => ((contMDiffOn_real hs).of_le (by exact_mod_cast le_top)).comp_contMDiff
      (contMDiff_coordCircle hρ.le hb) fun θ => ht _, fun _ s => ?_,
    fun i j h => absurd (Subsingleton.elim i j) h⟩
  have hcc : Continuous (coordCircle (0 : ℂ) ρ) := by
    rw [funext hc]
    fun_prop
  show velocity (ψ.symm ∘ coordCircle (0 : ℂ) ρ) s ≠ 0
  rw [velocity_comp hcc (hm.mdifferentiableAt (ht s)) (velocity_coordCircle_ne_zero hρ hb s)]
  refine mul_ne_zero (fun h => ?_) (velocity_coordCircle_ne_zero hρ hb s)
  exact (one_ne_zero : (1 : ℂ) ≠ 0) (hm.mfderiv_injective (ht s) (h.trans (map_zero _).symm))

variable [CompactSpace S] [CompactSpace S']

include hκ hball he hes h0 hρ h1 hsrc in
/-- **A circle round the disc is invisible** to the additive invariants of paths of the second
surface, since it bounds the rest of the first one there. -/
theorem ringLoop_eq_zero {G : Type*} [AddCommGroup G] {Θ : ∀ ⦃x y : S'⦄, Path x y → G}
    (hΘ : IsPathInvariant Θ) (hc : Continuous (ringCircle κ e ρ)) :
    Θ (curvePath (ringCircle κ e ρ) hc 0 (2 * π)) = 0 := by
  classical
  have : RiemannSurface ℂ := ⟨⟩
  set ψ := e.symm.trans κ
  set q := ringCircle κ e ρ
  set b := coordCircle (0 : ℂ) ρ
  have hbC : closedBall (chartAt ℂ (0 : ℂ) 0) ρ ⊆ (chartAt ℂ (0 : ℂ)).target := subset_univ _
  have hbe : ∀ ζ, b ζ = ρ * ζ := fun ζ => zero_add _
  have ht : ∀ ζ : Circle, (ρ * ζ : ℂ) ∈ ψ.target := ring_mem_target hball h0 hρ h1 hsrc
  have hψq : ψ ∘ q = b := funext fun ζ => (ψ.right_inv (ht ζ)).trans (hbe ζ).symm
  have hqs : ∀ ζ, q ζ ∈ ψ.source := fun ζ => ψ.map_target (ht ζ)
  have hA := isArrangement_ringCircle hκ hball he hes h0 hρ h1 hsrc
  set U : Set S := (κ.symm '' closedBall 0 ρ)ᶜ
  set K : Set S := (κ.symm '' ball 0 ρ)ᶜ
  have hUs : U ⊆ e.source :=
    (compl_subset_compl.2 (image_mono (closedBall_subset_closedBall h0.le))).trans hsrc
  have hKs : K ⊆ e.source := (compl_subset_compl.2 (image_mono fun z hz =>
    mem_ball.2 ((mem_closedBall.1 hz).trans_lt h0))).trans hsrc
  have hbt : ball 0 ρ ⊆ κ.target :=
    (ball_subset_ball h1.le).trans (ball_subset_closedBall.trans hball)
  have hUo : IsOpen (e '' U) := e.isOpen_image_of_subset_source
    (((isCompact_closedBall (0 : ℂ) ρ).image_of_continuousOn (κ.continuousOn_symm.mono
      ((closedBall_subset_closedBall h1.le).trans hball))).isClosed.isOpen_compl) hUs
  have hKc : IsClosed (e '' K) := ((κ.isOpen_image_symm_of_subset_target isOpen_ball
    hbt).isClosed_compl.isCompact.image_of_continuousOn (e.continuousOn.mono hKs)).isClosed
  let f : S' → ℤ := fun p => if p ∈ e '' U then 0 else 1
  have h := hA.sum_curvePath_eq_zero hΘ (f := f) (fun p hp => ?_) isClosed_closure.isCompact
    (s := fun _ => 0) (t := fun _ => 2 * π) fun _ θ _ _ _ => ?_
  · rwa [Fintype.sum_unique] at h
  · by_cases hpU : p ∈ e '' U
    · filter_upwards [hUo.mem_nhds hpU] with z hz
      simp only [f, if_pos hz, if_pos hpU]
    · have hpK : p ∉ e '' K := by
        rintro ⟨k, hk, rfl⟩
        by_cases hkU : k ∈ U
        · exact hpU ⟨k, hkU, rfl⟩
        obtain ⟨w, hw, rfl⟩ := not_not.1 hkU
        rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with h | h
        · exact hk ⟨w, mem_ball_zero_iff.2 h, rfl⟩
        · refine hp (mem_iUnion.2 ⟨(), ⟨w / ρ, mem_sphere_zero_iff_norm.2 ?_⟩, ?_⟩)
          · simp [h, abs_of_pos hρ, hρ.ne']
          · show e (κ.symm (ρ * (w / ρ))) = _
            rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hρ.ne')]
      filter_upwards [hKc.isOpen_compl.mem_nhds hpK] with z hz
      have hzU : z ∉ e '' U := fun h => hz (image_mono (compl_subset_compl.2
        (image_mono ball_subset_closedBall)) h)
      simp only [f, if_neg hzU, if_neg hpU]
  · rw [show (2 * π) = 0 + 2 * π by ring, crossCount_add_two_pi]
    have hj : HasJump (outside (0 : ℂ) ρ ∘ ψ) q θ (-1) := by
      refine hasJump_comp hc ((mdifferentiable_carriedChart hκ he hes).mdifferentiableAt (hqs _))
        (hA.velocity_ne_zero () _) (hψq ▸ injective_coordCircle hρ hbC) ?_ ?_ ?_
        (hψq ▸ hasJump_outside hρ hbC θ)
      · exact hψq ▸ contMDiff_coordCircle hρ.le hbC
      · exact hψq ▸ velocity_coordCircle_ne_zero hρ hbC
      · refine Eventually.of_forall fun y hy => ?_
        rw [hψq] at hy
        filter_upwards [eventually_mem_coordDisc hρ hbC hy] with z hz
        simp only [outside, hz]
    have hf : ∀ p ∈ ψ.source, f p = 1 - outside (0 : ℂ) ρ (ψ p) := by
      intro p hp
      have hp1 : p ∈ e.target := hp.1
      have hp2 : e.symm p ∈ κ.source := hp.2
      have h2 : p ∈ e '' U ↔ e.symm p ∈ U :=
        ⟨fun ⟨k, hk, hkp⟩ => by rwa [← hkp, e.left_inv (hUs hk)],
          fun h => ⟨_, h, e.right_inv hp1⟩⟩
      have h3 : e.symm p ∈ U ↔ ¬‖ψ p‖ ≤ ρ := not_congr (by
        have := mem_image_closedBall_iff hball h1 (κ.map_source hp2)
        rwa [κ.left_inv hp2] at this)
      have h4 : ψ p ∈ (chartAt ℂ (0 : ℂ)).symm '' closedBall (chartAt ℂ (0 : ℂ) 0) ρ ↔
          ‖ψ p‖ ≤ ρ := by
        rw [← mem_closedBall_zero_iff]
        exact ⟨fun ⟨w, hw, h⟩ => h ▸ hw, fun h => ⟨_, h, rfl⟩⟩
      simp only [f, outside, h2, h3, h4]
      split_ifs <;> simp_all
    have hn : Tendsto (fun ε : ℝ => sidePoint q θ (-ε)) (𝓝[>] 0) (𝓝 (q (Circle.exp θ))) :=
      (tendsto_sidePoint q θ).comp ((continuous_neg.tendsto' 0 0 neg_zero).mono_left
        nhdsWithin_le_nhds)
    filter_upwards [hj, ((tendsto_sidePoint q θ).mono_left nhdsWithin_le_nhds).eventually
      (ψ.open_source.mem_nhds (hqs _)), hn.eventually (ψ.open_source.mem_nhds (hqs _))]
      with ε hε h2 h3
    rw [comp_apply, comp_apply] at hε
    rw [hf _ h2, hf _ h3]
    linarith

variable [ConnectedSpace S']

include hκ hball he hes h0 hρ h1 hsrc in
/-- **A circle round the disc with a fixed point added is null homotopic** among the pairs of points
of the second surface, and can be moved to any pair. -/
theorem exists_ringHomotopy (c : S') (x₀ : SymmetricProductSpace S' 2) :
    ∃ F : C(unitInterval × Circle, SymmetricProductSpace S' 2),
      (∀ ζ : Circle, F (0, ζ) = gluePoint e (single (κ.symm (ρ * ζ)), c)) ∧
        ∀ ζ, F (1, ζ) = x₀ := by
  have : LocallyPathConnectedSpace S' := ChartedSpace.locallyPathConnectedSpace ℂ S'
  have : PathConnectedSpace S' := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : PathConnectedSpace (SymmetricProductSpace S' 2) :=
    SymmetricProductSpace.mk_surjective.pathConnectedSpace SymmetricProductSpace.mk.continuous
  have hA := isArrangement_ringCircle hκ hball he hes h0 hρ h1 hsrc
  have hc : Continuous (ringCircle κ e ρ) := hA.continuous ()
  let γ : Path (ringCircle κ e ρ 1) (ringCircle κ e ρ 1) :=
    (curvePath _ hc 0 (2 * π)).cast (by simp) (by simp)
  have hγ : ∀ t, γ t = ringCircle κ e ρ (Circle.exp (2 * π * t)) := fun t =>
    congrArg (fun r : ℝ => ringCircle κ e ρ (Circle.exp r)) (by ring)
  let p : Fin 2 → S' := Fin.cons c fun _ => ringCircle κ e ρ 1
  let P : ∀ k, Path (p k) (p k) := Fin.cons (Path.refl c) fun _ => γ
  have hhom := PathHomotopy.homotopic_of_forall_additive le_rfl P (fun k => Path.refl (p k)) rfl rfl
    fun G _ Θ hadd hinv => by
      have hΘ : IsPathInvariant (fun ⦃x y : S'⦄ (γ : Path x y) => Θ x y γ) :=
        ⟨fun γ δ => hadd _ _ _ γ δ, fun h => hinv _ _ _ _ h⟩
      have h2 : Θ _ _ γ = Θ _ _ (Path.refl (ringCircle κ e ρ 1)) :=
        ((IsPathInvariant.congr (fun ⦃x y : S'⦄ (γ : Path x y) => Θ x y γ) γ
          (curvePath _ hc 0 (2 * π)) fun _ => rfl).trans
            (ringLoop_eq_zero hκ hball he hes h0 hρ h1 hsrc hΘ hc)).trans (hΘ.refl _).symm
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      exact congrArg₂ (· + ·) rfl h2
  let C : C(Circle, SymmetricProductSpace S' 2) :=
    ⟨fun ζ => SymmetricProductSpace.mk (Fin.cons c fun _ => ringCircle κ e ρ ζ),
      SymmetricProductSpace.mk.continuous.comp (continuous_pi (Fin.cases continuous_const
        fun _ => hc))⟩
  obtain ⟨F, hF0, hF1⟩ := exists_free_homotopy C (γ := PathHomotopy.tuplePath P)
    (fun t => congrArg SymmetricProductSpace.mk (funext (Fin.cases rfl fun _ => hγ t)))
    hhom (PathConnectedSpace.somePath _ x₀)
  exact ⟨F, fun ζ => (hF0 ζ).trans (gluePoint_mk _ c).symm, hF1⟩

end RefinedNotions.SignedNaturality
