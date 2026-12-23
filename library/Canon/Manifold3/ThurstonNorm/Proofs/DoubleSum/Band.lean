/-
A band of short orbits about a part of a level in a side.
-/
import Canon.Other.Proofs.Lemmas.Manifold.KeepingFlow
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CyclicStack.GeneralPosition

/-!
# A band about a part of a level in a compact side

Short orbits of a flow that raises `F` at unit speed make a band about a part of the level `F = 0`
in a compact side. The flow keeps the sign of the height, is tangent to the edge, and keeps a
second function on a closed set on which it is transversal to the first. The projection of the
band along the orbits is smooth, so functions on the part pull back to smooth functions.

## Main definitions

* `Manifold3.DoubleSum.SideBand`

## Main results

* `Manifold3.DoubleSum.nonempty_sideBand`
* `Manifold3.DoubleSum.SideBand.exists_lift_vector`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Manifold3.DoubleSum

open Canon Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- A band of short orbits about the part `L` of the level `F = 0` in the side `0 ≤ h`, on which
`Θ` is constant along the orbits that start in `A₀`. -/
structure SideBand (L : Set N) (h F Θ : N → ℝ) (A₀ : Set N) where
  /-- The flow. -/
  flow : ℝ → N → N
  /-- Its field. -/
  field : N → EuclideanSpace ℝ (Fin 3)
  /-- The band. -/
  band : Set N
  /-- The radius of the band. -/
  radius : ℝ
  isFlowOf : IsFlowOf flow field
  radius_pos : 0 < radius
  isOpen_band : IsOpen band
  mem_band : ∀ p ∈ L, ∀ t, |t| < radius → flow t p ∈ band ∧ F (flow t p) = t
  abs_lt : ∀ z ∈ band, |F z| < radius
  foot_level : ∀ z ∈ band, F (levelFoot flow F z) = 0
  foot_mem : ∀ z ∈ band, 0 ≤ h z → levelFoot flow F z ∈ L
  sign_iff : ∀ z ∈ band, (h z = 0 ↔ h (levelFoot flow F z) = 0) ∧
    (0 ≤ h z ↔ 0 ≤ h (levelFoot flow F z))
  field_fst : ∀ z ∈ band, mvfderiv (𝓡 3) F z (field z) = 1
  height_eventually : ∀ z ∈ band, h z = 0 → h =ᶠ[𝓝 z] fun y => h (levelFoot flow F y)
  eq_on : ∀ z ∈ band, levelFoot flow F z ∈ A₀ → Θ z = Θ (levelFoot flow F z)

namespace SideBand

variable {L A₀ : Set N} {h F Θ : N → ℝ} (b : SideBand L h F Θ A₀)

/-- The foot of a point of the band. -/
def foot (z : N) : N := levelFoot b.flow F z

/-- The foot is smooth. -/
theorem contMDiff_foot (hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F) : ContMDiff (𝓡 3) (𝓡 3) ∞ b.foot :=
  b.isFlowOf.contMDiff.comp (hF.neg.prodMk contMDiff_id)

/-- Flowing the foot for the height gives the point back. -/
theorem flow_foot (z : N) : b.flow (F z) (b.foot z) = z := by
  show b.flow (F z) (b.flow (-F z) z) = z
  rw [← b.isFlowOf.map_add, add_neg_cancel, b.isFlowOf.map_zero]

/-- Along an orbit from the level part the foot is the starting point. -/
theorem foot_flow {p : N} (hp : p ∈ L) {t : ℝ} (ht : |t| < b.radius) :
    b.foot (b.flow t p) = p := by
  show b.flow (-F (b.flow t p)) (b.flow t p) = p
  rw [(b.mem_band p hp t ht).2, ← b.isFlowOf.map_add, neg_add_cancel, b.isFlowOf.map_zero]

/-- A point of the level part is in the band and is its own foot. -/
theorem mem_band_self {p : N} (hp : p ∈ L) : p ∈ b.band ∧ F p = 0 ∧ b.foot p = p := by
  have hr : |(0 : ℝ)| < b.radius := by simpa using b.radius_pos
  obtain ⟨h1, h2⟩ := b.mem_band p hp 0 hr
  rw [b.isFlowOf.map_zero] at h1 h2
  exact ⟨h1, h2, by simpa [b.isFlowOf.map_zero] using b.foot_flow hp hr⟩

/-- The level part lies in the band. -/
theorem subset_band : L ⊆ b.band := fun _ hp => (b.mem_band_self hp).1

/-- In the side the band is swept out from the part of the level. -/
theorem foot_flow_eq {z : N} (hz : z ∈ b.band) (hh : 0 ≤ h z) :
    b.foot z ∈ L ∧ |F z| < b.radius ∧ b.flow (F z) (b.foot z) = z :=
  ⟨b.foot_mem z hz hh, b.abs_lt z hz, b.flow_foot z⟩

/-- Short orbits from the side stay in the side. -/
theorem height_nonneg_flow {p : N} (hp : p ∈ L) {t : ℝ} (ht : |t| < b.radius) (hh : 0 ≤ h p) :
    0 ≤ h (b.flow t p) := by
  rw [(b.sign_iff _ (b.mem_band p hp t ht).1).2, show levelFoot b.flow F (b.flow t p) = p from
    b.foot_flow hp ht]
  exact hh

/-- Near a point of the band a short move along the orbit does not change the foot. -/
theorem foot_flow_eventually (hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F) {z : N} (hz : z ∈ b.band) :
    ∀ᶠ t in 𝓝 (0 : ℝ), b.foot (b.flow t z) = b.foot z := by
  have hc : Continuous fun t => b.flow t z :=
    b.isFlowOf.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    ((hc.tendsto' 0 z (b.isFlowOf.map_zero z)).eventually (b.isOpen_band.mem_nhds hz))
  refine Metric.eventually_nhds_iff.2 ⟨δ, hδ, fun t ht => ?_⟩
  have hlin : F (b.flow t z) = F z + t := by
    simpa using b.isFlowOf.apply_eq_add_mul hF (c := 1) (τ := t) (x := z) fun s hs =>
      b.field_fst _ (hball (by
        rw [Real.dist_eq, sub_zero] at ht ⊢
        exact (abs_le_abs_of_mem_uIcc_zero hs).trans_lt ht))
  show b.flow (-F (b.flow t z)) (b.flow t z) = b.flow (-F z) z
  rw [hlin, ← b.isFlowOf.map_add]
  ring_nf

/-- A function of the foot is constant along the field. -/
theorem mvfderiv_comp_foot_field (hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F) {g : N → ℝ} {z : N}
    (hz : z ∈ b.band) (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g (b.foot z)) :
    mvfderiv (𝓡 3) (fun y => g (b.foot y)) z (b.field z) = 0 :=
  mfderiv_field_eq_zero b.isFlowOf
    (hg.comp z ((b.contMDiff_foot hF z).mdifferentiableAt (by simp)))
    ((b.foot_flow_eventually hF hz).mono fun t ht => congrArg g ht)

/-- The field is tangent to the edge. -/
theorem mvfderiv_height_field (hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {z : N} (hz : z ∈ b.band) (h0 : h z = 0) :
    mvfderiv (𝓡 3) h z (b.field z) = 0 := by
  have e : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h z = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => h (b.foot y)) z :=
    (b.height_eventually z hz h0).mfderiv_eq
  exact (DFunLike.congr_fun e (b.field z) :).trans
    (b.mvfderiv_comp_foot_field hF hz ((hh (b.foot z)).mdifferentiableAt (by simp)))

/-- A tangent vector of the level at a foot is carried along the orbit: to one that is tangent to
the levels of `F`, tangent to the edge if the first is, and on which a function of the foot
changes as on the first. -/
theorem exists_lift_vector (hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {z : N} (hz : z ∈ b.band) (hzh : 0 ≤ h z)
    {v : TangentSpace (𝓡 3) (b.foot z)} (hv : mvfderiv (𝓡 3) F (b.foot z) v = 0) :
    ∃ w : TangentSpace (𝓡 3) z, mvfderiv (𝓡 3) F z w = 0 ∧
      (h z = 0 → mvfderiv (𝓡 3) h z w = mvfderiv (𝓡 3) h (b.foot z) v) ∧
      ∀ g : N → ℝ, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g (b.foot z) →
        mvfderiv (𝓡 3) (fun y => g (b.foot y)) z w = mvfderiv (𝓡 3) g (b.foot z) v := by
  have hd0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  revert v
  set p := b.foot z
  intro v hv
  set t := F z
  obtain ⟨hp, ht, hpz⟩ := b.foot_flow_eq hz hzh
  obtain ⟨hpB, hp0, -⟩ := b.mem_band_self hp
  set J : N → N := fun y => b.flow t y
  have hJ : ContMDiff (𝓡 3) (𝓡 3) ∞ J :=
    b.isFlowOf.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have hFf : ∀ᶠ y in 𝓝 p, F (J y) = F y + t := by
    have hc := b.isFlowOf.contMDiff.continuous
    have hmem : ∀ s ∈ uIcc 0 t, b.flow s p ∈ b.band := fun s hs =>
      (b.mem_band p hp s ((abs_le_abs_of_mem_uIcc_zero hs).trans_lt ht)).1
    have := isCompact_uIcc.eventually_forall_of_forall_eventually
      (P := fun y s => b.flow s y ∈ b.band) (x₀ := p) fun s hs =>
        ((hc.comp continuous_swap).tendsto (p, s)).eventually_mem
          (b.isOpen_band.mem_nhds (hmem s hs))
    refine this.mono fun y hy => ?_
    simpa using b.isFlowOf.apply_eq_add_mul hF (c := 1) (τ := t) (x := y) fun s hs =>
      b.field_fst _ (hy s hs)
  have hfoot : ∀ᶠ y in 𝓝 p, b.foot (J y) = b.foot y := hFf.mono fun y hy => by
    show b.flow (-F (J y)) (b.flow t y) = b.flow (-F y) y
    rw [hy, ← b.isFlowOf.map_add]
    ring_nf
  let w : TangentSpace (𝓡 3) (J p) := mfderiv (𝓡 3) (𝓡 3) J p v
  -- a function read after the move
  have key : ∀ q : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q →
      mvfderiv (𝓡 3) q (J p) w = mvfderiv (𝓡 3) (fun y => q (J y)) p v := fun q hq => by
    have := (((hq (J p)).mdifferentiableAt hd0).hasMFDerivAt.comp p
      ((hJ p).mdifferentiableAt hd0).hasMFDerivAt).mfderiv
    exact (DFunLike.congr_fun this v :).symm
  have key' : ∀ g : N → ℝ, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g (b.foot (J p)) →
      mvfderiv (𝓡 3) (fun y => g (b.foot y)) (J p) w =
        mvfderiv (𝓡 3) (fun y => g (b.foot y)) p v := fun g hg => by
    have hgd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => g (b.foot y)) (J p) :=
      hg.comp (J p) ((b.contMDiff_foot hF _).mdifferentiableAt hd0)
    have h1 := (hgd.hasMFDerivAt.comp p ((hJ p).mdifferentiableAt hd0).hasMFDerivAt).mfderiv
    have h2 : (fun y => g (b.foot (J y))) =ᶠ[𝓝 p] fun y => g (b.foot y) :=
      hfoot.mono fun y hy => congrArg g hy
    exact ((DFunLike.congr_fun h1 v).symm.trans (DFunLike.congr_fun h2.mfderiv_eq v) :)
  -- at the level a function of the foot changes as the function
  have level : ∀ g : N → ℝ, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g p →
      mvfderiv (𝓡 3) (fun y => g (b.foot y)) p v = mvfderiv (𝓡 3) g p v := fun g hg => by
    have hF0 := (hF p).mdifferentiableAt hd0
    have hflow : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) (uncurry b.flow)
        ((-F p, p) : ℝ × N) := b.isFlowOf.contMDiff.mdifferentiableAt hd0
    have hf1 := HasMFDerivAt.comp (f := fun y => (-F y, y)) p hflow.hasMFDerivAt
      (hF0.hasMFDerivAt.neg.prodMk (hasMFDerivAt_id p))
    have hf2 := HasMFDerivAt.comp (f := fun y => (-F p, y)) p hflow.hasMFDerivAt
      ((hasMFDerivAt_const (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ)) (-F p : ℝ) p).prodMk
        (hasMFDerivAt_id (I := 𝓡 3) p))
    have hf3 : HasMFDerivAt (𝓡 3) (𝓡 3) (fun y => b.flow (-F p) y) p _ := hf2
    rw [show (fun y => b.flow (-F p) y) = id from funext fun y => by
      rw [hp0, neg_zero, b.isFlowOf.map_zero]; rfl] at hf3
    have h4 := hf3.mfderiv.symm.trans mfderiv_id
    have hfd : HasMFDerivAt (𝓡 3) (𝓡 3) b.foot p _ := hf1
    have hfp : b.foot p = p := (b.mem_band_self hp).2.2
    have h5 := HasMFDerivAt.comp p (show MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g (b.foot p) by
      rw [hfp]; exact hg).hasMFDerivAt hfd
    have h6 : mvfderiv (𝓡 3) (fun y => g (b.foot y)) p v =
        mvfderiv (𝓡 3) g (b.foot p)
          (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) (uncurry b.flow) (-F p, p)
            (-(mvfderiv (𝓡 3) F p v), v)) :=
      DFunLike.congr_fun h5.mfderiv v
    rw [hv, neg_zero] at h6
    have h7 : mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) (uncurry b.flow) (-F p, p) ((0 : ℝ), v) = v :=
      DFunLike.congr_fun h4 v
    rw [h6, h7]
    exact congrArg (fun q => mvfderiv (𝓡 3) g q v) hfp
  have hJp : J p = z := hpz
  have hall : mvfderiv (𝓡 3) F (J p) w = 0 ∧
      (h (J p) = 0 → mvfderiv (𝓡 3) h (J p) w = mvfderiv (𝓡 3) h p v) ∧
      ∀ g : N → ℝ, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g p →
        mvfderiv (𝓡 3) (fun y => g (b.foot y)) (J p) w = mvfderiv (𝓡 3) g p v := by
    have hfJ : b.foot (J p) = p := by rw [hJp]
    refine ⟨?_, fun h0 => ?_, fun g hg => ?_⟩
    · have h1 : (fun y => F (J y)) =ᶠ[𝓝 p] fun y => F y + t := hFf
      have h2 := ((hF p).mdifferentiableAt hd0).hasMFDerivAt.add (hasMFDerivAt_const t p)
      rw [key F hF, show mvfderiv (𝓡 3) (fun y => F (J y)) p v =
        mvfderiv (𝓡 3) (fun y => F y + t) p v from
          DFunLike.congr_fun h1.mfderiv_eq v]
      refine (DFunLike.congr_fun h2.mfderiv v :).trans ?_
      show mvfderiv (𝓡 3) F p v + 0 = 0
      rw [hv, add_zero]
    · have e := DFunLike.congr_fun
        ((b.height_eventually (J p) (by rw [hJp]; exact hz) h0).mfderiv_eq (I := 𝓡 3)
          (I' := 𝓘(ℝ, ℝ))) w
      have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) h (b.foot (J p)) :=
        (hh _).mdifferentiableAt hd0
      exact e.trans ((key' h hd).trans (level h ((hh p).mdifferentiableAt hd0)))
    · exact (key' g (by rw [hfJ]; exact hg)).trans (level g hg)
  rw [hJp] at hall
  exact ⟨_, hall⟩

/-- A graph over a compact subset of the part is a copy of it. -/
theorem nonempty_homeomorph_graph [T2Space N] {P : Set N} (hPc : IsCompact P) (hP : P ⊆ L)
    {τ : N → ℝ} (hτc : ContinuousOn τ P) (hτ : ∀ p ∈ P, |τ p| < b.radius) :
    Nonempty (↥{z | z ∈ b.band ∧ b.foot z ∈ P ∧ F z = τ (b.foot z)} ≃ₜ P) := by
  have := isCompact_iff_compactSpace.1 hPc
  set f : N → N := fun p => b.flow (τ p) p
  have himg : {z | z ∈ b.band ∧ b.foot z ∈ P ∧ F z = τ (b.foot z)} = f '' P := by
    ext z
    constructor
    · rintro ⟨-, hp, hz⟩
      exact ⟨_, hp, show b.flow (τ (b.foot z)) (b.foot z) = z by rw [← hz, b.flow_foot]⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨h1, h2⟩ := b.mem_band p (hP hp) _ (hτ p hp)
      exact ⟨h1, (b.foot_flow (hP hp) (hτ p hp)).symm ▸ hp, by
        rw [b.foot_flow (hP hp) (hτ p hp)]; exact h2⟩
  have hinj : InjOn f P := fun p hp q hq hpq => by
    rw [← b.foot_flow (hP hp) (hτ p hp), ← b.foot_flow (hP hq) (hτ q hq)]
    exact congrArg b.foot hpq
  rw [himg]
  let e := Equiv.Set.imageOfInjOn _ P hinj
  have he : Continuous e := (continuousOn_iff_continuous_domRestrict.1
    (b.isFlowOf.contMDiff.continuous.comp_continuousOn (hτc.prodMk continuousOn_id))).subtype_mk _
  exact ⟨(he.homeoOfEquivCompactToT2 (f := e)).symm⟩

end SideBand

variable [T2Space N] [SigmaCompactSpace N]

/-- The band exists. -/
theorem nonempty_sideBand {L O : Set N} {h F : N → ℝ} (hL : IsLevelPart L O h F) {Θ : N → ℝ}
    (hΘ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ Θ) {A A₀ : Set N} (hA : IsClosed A) (hA₀ : IsClosed A₀)
    (hA₀A : A₀ ⊆ interior A)
    (hpair : ∀ x ∈ L, x ∈ A →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (F y, Θ y)) x))
    (htriple : ∀ x ∈ L, x ∈ A → h x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun y => ((F y, Θ y), h y)) x)) :
    Nonempty (SideBand L h F Θ A₀) := by
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  have hF := hL.contMDiff
  have hh := hL.isCompactSide.contMDiff
  have hLO : L ⊆ O := fun x hx => (hL.eq.subset hx).1
  have habs : Continuous fun x => |h x| := hh.continuous.abs
  have h2 := exists_pos_surjective_mfderiv (hF.prodMk_space hh) hL.isCompact habs
    fun y hy hle => hL.transverse y hy (abs_nonpos_iff.1 hle)
  have h3 := exists_pos_surjective_mfderiv ((hF.prodMk_space hΘ).prodMk_space hh)
    (hL.isCompact.inter_right hA) habs
    fun y hy hle => htriple y hy.1 hy.2 (abs_nonpos_iff.1 hle)
  obtain ⟨τ, hτ, hτpair, hτtriple⟩ : ∃ τ > (0 : ℝ),
      (∀ y ∈ L, |h y| ≤ τ → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => (F z, h z)) y)) ∧
      ∀ y ∈ L ∩ A, |h y| ≤ τ →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun z => ((F z, Θ z), h z)) y) := by
    obtain ⟨δ, hδ, hδP⟩ := Metric.eventually_nhds_iff.1 (h2.and h3)
    obtain ⟨ha, hb⟩ := hδP (y := δ / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos] <;> linarith)
    exact ⟨δ / 2, half_pos hδ, ha, hb⟩
  set A₂ : Set N := {x | |h x| ≤ τ}
  have hA₂ : IsClosed A₂ := isClosed_le habs continuous_const
  obtain ⟨Φ, X, V, hΦ, hV, hLV, hX⟩ := exists_flow_keeping hF hΘ hh hL.isCompact hA hA₂
    hL.regular (fun y hy hyA => hpair y hy hyA) (fun y hy hyA => hτpair y hy hyA)
    fun y hy h1 h2 => hτtriple y ⟨hy, h1⟩ h2
  obtain ⟨V₁, ε₀, hV₁, hLV₁, hε₀, hlin⟩ := exists_radius_flow hΦ hF hL.isCompact
    (hV.inter hL.isOpen) (subset_inter hLV hLO) fun y hy => (hX y hy.1).1
  obtain ⟨K, hK, hLK, hKV⟩ := exists_compact_between hL.isCompact (hV₁.inter hL.isOpen)
    (subset_inter hLV₁ hLO)
  obtain ⟨ε₁, hε₁, hshort⟩ := exists_pos_forall_abs_le
    (((eventually_forall_abs_sub_lt hΦ hK hh.continuous (half_pos hτ)).and
      (eventually_forall_mem_flow hΦ (hK.inter_right hA₀) isOpen_interior
        (fun x hx => hA₀A hx.2))).and
      (eventually_forall_mem_flow hΦ hL.isCompact hV₁ hLV₁))
  set r := min ε₀ ε₁
  have hr : 0 < r := lt_min hε₀ hε₁
  set f := levelFoot Φ F
  have hf : Continuous f :=
    hΦ.contMDiff.continuous.comp (hF.continuous.neg.prodMk continuous_id)
  set B : Set N := V₁ ∩ {z | |F z| < r} ∩ f ⁻¹' interior K
  have hB : IsOpen B := (hV₁.inter (isOpen_lt hF.continuous.abs continuous_const)).inter
    (isOpen_interior.preimage hf)
  have hback : ∀ z ∈ B, F (f z) = 0 ∧ Φ (F z) (f z) = z ∧ f z ∈ K ∧ |F z| ≤ r := fun z hz =>
    ⟨by rw [show f z = Φ (-F z) z from rfl, (hlin z hz.1.1 (-F z) (by
        rw [abs_neg]; exact hz.1.2.le.trans (min_le_left _ _))).2, add_neg_cancel], by
      show Φ (F z) (Φ (-F z) z) = z
      rw [← hΦ.map_add, add_neg_cancel, hΦ.map_zero], interior_subset hz.2, hz.1.2.le⟩
  have hkeep : ∀ q ∈ K, ∀ t, |t| ≤ r → |h q| ≤ τ / 2 → h (Φ t q) = h q := fun q hq t ht hhq => by
    simpa using hΦ.apply_eq_add_mul hh (c := 0) fun s hs => by
      have hst := (abs_le_abs_of_mem_uIcc_zero hs).trans ht
      refine (hX _ (hlin q (hKV hq).1 s (hst.trans (min_le_left _ _))).1.1).2.2
        (show |h (Φ s q)| ≤ τ from ?_)
      have := (hshort s (hst.trans (min_le_right _ _))).1.1 q hq
      linarith [abs_sub_abs_le_abs_sub (h (Φ s q)) (h q)]
  have hsign : ∀ z ∈ B, (h z = 0 ↔ h (f z) = 0) ∧ (0 ≤ h z ↔ 0 ≤ h (f z)) := fun z hz => by
    obtain ⟨-, he, hq, ht⟩ := hback z hz
    by_cases hsmall : |h (f z)| ≤ τ / 2
    · have := hkeep _ hq _ ht hsmall
      rw [he] at this
      rw [this]; exact ⟨Iff.rfl, Iff.rfl⟩
    · have hd := (hshort _ (ht.trans (min_le_right _ _))).1.1 _ hq
      rw [he] at hd
      obtain ⟨hd1, hd2⟩ := abs_lt.1 hd
      rcases lt_abs.1 (not_le.1 hsmall) with hc | hc
      · refine ⟨⟨fun e => ?_, fun e => ?_⟩, ⟨fun _ => by linarith, fun _ => by linarith⟩⟩ <;>
          linarith
      · refine ⟨⟨fun e => ?_, fun e => ?_⟩, ⟨fun e => ?_, fun e => ?_⟩⟩ <;> linarith
  refine ⟨⟨Φ, X, B, r, hΦ, hr, hB, fun p hp t ht => ?_, fun z hz => hz.1.2,
    fun z hz => (hback z hz).1, fun z hz hzh => ?_, hsign, fun z hz => ?_, fun z hz h0 => ?_,
    fun z hz hfz => ?_⟩⟩
  · have hFt : F (Φ t p) = t := by
      rw [(hlin p (hLV₁ hp) t (ht.le.trans (min_le_left _ _))).2, (hL.eq.subset hp).2.2, zero_add]
    refine ⟨⟨⟨(hshort t (ht.le.trans (min_le_right _ _))).2 p hp,
      show |F (Φ t p)| < r by rwa [hFt]⟩, ?_⟩, hFt⟩
    show Φ (-F (Φ t p)) (Φ t p) ∈ interior K
    rw [hFt, ← hΦ.map_add, neg_add_cancel, hΦ.map_zero]
    exact hLK hp
  · obtain ⟨h0, -, hq, -⟩ := hback z hz
    exact hL.eq.superset ⟨(hKV hq).2, (hsign z hz).2.1 hzh, h0⟩
  · have hm := (hlin z hz.1.1 0 (by simp [hε₀.le])).1
    rw [hΦ.map_zero] at hm
    exact (hX z hm.1).1
  · have hev : ∀ᶠ y in 𝓝 z, y ∈ B ∧ |h (f y)| < τ / 2 := (hB.eventually_mem hz).and
      ((habs.comp hf).continuousAt.eventually_lt_const (by
        show |h (f z)| < τ / 2
        rw [(hsign z hz).1.1 h0, abs_zero]; exact half_pos hτ))
    refine hev.mono fun y ⟨hy, hys⟩ => ?_
    obtain ⟨-, he, hq, ht⟩ := hback y hy
    have := hkeep _ hq _ ht hys.le
    rwa [he] at this
  · obtain ⟨-, he, hq, ht⟩ := hback z hz
    conv_lhs => rw [← he]
    simpa using hΦ.apply_eq_add_mul hΘ (c := 0) fun s hs => by
      have hst := (abs_le_abs_of_mem_uIcc_zero hs).trans ht
      exact (hX _ (hlin _ (hKV hq).1 s (hst.trans (min_le_left _ _))).1.1).2.1
        (interior_subset ((hshort s (hst.trans (min_le_right _ _))).1.2 _ ⟨hq, hfz⟩))

end Manifold3.DoubleSum

end
