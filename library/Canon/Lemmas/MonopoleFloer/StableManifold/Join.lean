/-
Half-line trajectories through the same point of the blow-up form a trajectory.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.Transverse
import Canon.Lemmas.MonopoleFloer.PathSections.Unique
import Canon.Lemmas.MonopoleFloer.StableManifold.Basic

/-!
# The points in which the stable and the unstable manifolds meet

A half-line trajectory that comes from `a` and one that leads from its end to `b` form a
trajectory from `a` to `b`.  They fit together smoothly, as the equation determines all derivatives
at their common point.  So the moduli space of the trajectories from `a` to `b` is the intersection
of the unstable manifold of `a` and the stable manifold of `b`.

## Main results

* `MonopoleFloer.IsHalfTrajectory.exists_isTrajectory`: half-line trajectories through one point.
* `MonopoleFloer.bijOn_isTrajectory`: **the moduli space is the intersection**.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

section Calculus

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- **Hadamard's lemma** for functions of the time. -/
private theorem exists_smul_eq {f : ℝ → V} (hf : ContDiff ℝ ∞ f) (h0 : f 0 = 0) :
    ∃ g : ℝ → V, ContDiff ℝ ∞ g ∧ ∀ t, f t = t • g t := by
  obtain ⟨g, hg, h⟩ := exists_quotient (I := 𝓘(ℝ)) (M := ℝ) (f := fun p : ℝ × ℝ => f p.1)
    (hf.contMDiff.comp contMDiff_fst)
  exact ⟨fun t => g (t, 0), (hg.comp (contMDiff_id.prodMk contMDiff_const)).contDiff, fun t => by
    simpa [h0] using h t 0⟩

/-- A smooth function which vanishes on a half-line from zero is divisible by all powers. -/
private theorem exists_pow_smul_eq {f : ℝ → V} (hf : ContDiff ℝ ∞ f) {I : Set ℝ}
    (hI : I = Iic 0 ∨ I = Ici 0) (h0 : ∀ t ∈ I, f t = 0) (n : ℕ) :
    ∃ g : ℝ → V, ContDiff ℝ ∞ g ∧ (∀ t ∈ I, g t = 0) ∧ ∀ t, f t = t ^ n • g t := by
  have h0I : (0 : ℝ) ∈ I := by
    rcases hI with rfl | rfl
    exacts [mem_Iic.2 le_rfl, mem_Ici.2 le_rfl]
  have hc : I ⊆ closure (I \ {0}) := by
    rcases hI with rfl | rfl
    · rw [Iic_sdiff_right, closure_Iio]
    · rw [Ici_sdiff_left, closure_Ioi]
  induction n with
  | zero => exact ⟨f, hf, h0, fun t => by simp⟩
  | succ n ih =>
    obtain ⟨g, hg, hg0, h⟩ := ih
    obtain ⟨k, hk, h1⟩ := exists_smul_eq hg (hg0 0 h0I)
    refine ⟨k, hk, fun t ht => ?_, fun t => by rw [h, h1, smul_smul, pow_succ]⟩
    refine closure_minimal (s := I \ {0}) (t := {t | k t = 0}) (fun s hs => ?_)
      (isClosed_eq hk.continuous continuous_const) (hc ht)
    exact (smul_eq_zero.1 ((h1 s).symm.trans (hg0 s hs.1))).resolve_left hs.2

/-- Two solutions of an equation, one at the times before zero and one at the times after, which
agree at zero to some order, also agree to the next order. -/
private theorem apply_zero_eq_zero {a a' s : ℝ → V} {F : ℝ × ℝ → V} {m : ℕ} (ha : ContDiff ℝ ∞ a)
    (ha' : ContDiff ℝ ∞ a') (hs : ContDiff ℝ ∞ s) (hF : ContDiff ℝ ∞ F)
    (h : ∀ t, a' t = a t + t ^ (m + 1) • s t) (h1 : ∀ t ∈ Iic (0 : ℝ), deriv a t = -F (0, t))
    (h2 : ∀ t ∈ Ici (0 : ℝ), deriv a' t = -F (t ^ (m + 1), t)) : s 0 = 0 := by
  have hpow : ContDiff ℝ ∞ fun t : ℝ => t ^ (m + 1) := contDiff_id.pow _
  obtain ⟨K, hK, hFK⟩ := exists_quotient (I := 𝓘(ℝ)) (M := ℝ) (f := F)
    (hF.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd))
  have hF0 : ContDiff ℝ ∞ fun t => F (0, t) := hF.comp (contDiff_const.prodMk contDiff_id)
  have hF1 : ContDiff ℝ ∞ fun t => F (t ^ (m + 1), t) := hF.comp (hpow.prodMk contDiff_id)
  obtain ⟨R, hR, -, h3⟩ := exists_pow_smul_eq ((contDiff_infty_iff_deriv.1 ha).2.add hF0)
    (.inl rfl) (fun t ht => by simp [h1 t ht]) (m + 1)
  obtain ⟨R', hR', -, h4⟩ := exists_pow_smul_eq ((contDiff_infty_iff_deriv.1 ha').2.add hF1)
    (.inr rfl) (fun t ht => by simp [h2 t ht]) (m + 1)
  have hs' := (contDiff_infty_iff_deriv.1 hs).2
  have key (t : ℝ) (ht : t ≠ 0) :
      ((m : ℝ) + 1) • s t = t • (R' t - R t - K (t ^ (m + 1), t) - deriv s t) := by
    have h5 : deriv a' t =
        deriv a t + (t ^ (m + 1) • deriv s t + (((m : ℝ) + 1) * t ^ m) • s t) := by
      rw [funext h]
      have h6 := (hasDerivAt_pow (m + 1) t).fun_smul (hs.differentiable (by simp) t).hasDerivAt
      simpa using ((ha.differentiable (by simp) t).hasDerivAt.fun_add h6).deriv
    have h6 := h3 t
    have h7 := h4 t
    rw [h5, hFK] at h7
    refine smul_right_injective V (pow_ne_zero m ht) ?_
    linear_combination (norm := module) h7 - h6
  have h5 := congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℝ))
    (hs.continuous.const_smul ((m : ℝ) + 1)) (continuous_id.smul (((hR'.continuous.sub
      hR.continuous).sub (hK.continuous.comp (hpow.continuous.prodMk continuous_id))).sub
        hs'.continuous)) key) 0
  simpa [Nat.cast_add_one_ne_zero m] using h5

end Calculus

section Paths

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- Smooth paths which agree on a half-line have the same velocities there. -/
theorem tangentTimeDeriv_eq_of_eqOn {v w : ℝ → Tangent Y} (hv : IsSmoothTangentPath v)
    (hw : IsSmoothTangentPath w) {I : Set ℝ} (hI : UniqueDiffOn ℝ I) (h : EqOn v w I) {t : ℝ}
    (ht : t ∈ I) : tangentTimeDeriv v t = tangentTimeDeriv w t := by
  have key {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f g : ℝ → V}
      (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (h : EqOn f g I) : deriv f t = deriv g t := by
    rw [← (hf.differentiable (by simp) t).derivWithin (hI t ht), derivWithin_congr h (h ht),
      (hg.differentiable (by simp) t).derivWithin (hI t ht)]
  have h1 (y : Y) := contDiff_of_isSmoothFamily hv.1 y
  have h2 (y : Y) := contDiff_of_isSmoothFamily hw.1 y
  exact Prod.ext (funext fun y => funext fun k => key (contDiff_pi.1 (h1 y).1 k)
    (contDiff_pi.1 (h2 y).1 k) fun s hs => congrArg (fun v : Tangent Y => v.1 y k) (h hs))
      (Prod.ext (key hv.2 hw.2 fun s hs => congrArg (fun v : Tangent Y => v.2.1) (h hs))
        (funext fun y => key (h1 y).2 (h2 y).2 fun s hs =>
          congrArg (fun v : Tangent Y => v.2.2 y) (h hs)))

/-- A smooth path of variations which vanishes at time zero is divisible by the time. -/
private theorem exists_smul_eq_of_isSmoothTangentPath [IsManifold (𝓡 3) ∞ Y] {v : ℝ → Tangent Y}
    (hv : IsSmoothTangentPath v) (h0 : v 0 = 0) :
    ∃ S, IsSmoothTangentPath S ∧ ∀ t, v t = t • S t := by
  obtain ⟨w, hw, h1, -⟩ := exists_isSmoothFamily_eq_add_smul hv.1
  obtain ⟨r, hr, h2⟩ := exists_smul_eq hv.2 (congrArg (fun v : Tangent Y => v.2.1) h0)
  refine ⟨fun t => ((w t).1, r t, (w t).2), ⟨hw, hr⟩, fun t => ?_⟩
  have h3 := h1 t
  simp only [h0] at h3
  exact Prod.ext ((congrArg Prod.fst h3).trans (zero_add _)) (Prod.ext (h2 t)
    ((congrArg Prod.snd h3).trans (zero_add _)))

end Paths

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  {a b : CriticalClass he u q} {γ γ' : ℝ → BlownUp Y}

omit [CompactSpace Y] [T2Space Y] in
/-- The two halves of a trajectory. -/
theorem IsTrajectory.isHalfTrajectory (hγ : IsTrajectory he u q a b γ) :
    IsHalfTrajectory he u q (Iic 0) atBot a γ ∧ IsHalfTrajectory he u q (Ici 0) atTop b γ :=
  ⟨⟨⟨hγ.1, hγ.2.1, fun t _ => hγ.2.2.1 t⟩, hγ.2.2.2.1⟩,
    ⟨⟨hγ.1, hγ.2.1, fun t _ => hγ.2.2.1 t⟩, hγ.2.2.2.2⟩⟩

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
include hu hu0 hq

/-- Two half-line trajectories through the same point, one before and one after it, agree there to
all orders. -/
private theorem exists_sub_eq_pow_smul (hγ : IsHalfTrajectory he u q (Iic 0) atBot a γ)
    (hγ' : IsHalfTrajectory he u q (Ici 0) atTop b γ') (h0 : γ 0 = γ' 0) (n : ℕ) :
    ∃ S, IsSmoothTangentPath S ∧ ∀ t, coordinates γ' t - coordinates γ t = t ^ n • S t := by
  have hs := hγ.isSmoothTangentPath
  have hs' := hγ'.isSmoothTangentPath
  induction n with
  | zero => exact ⟨fun t => coordinates γ' t - coordinates γ t,
      ⟨⟨hs'.1.1.sub hs.1.1, hs'.1.2.sub hs.1.2⟩, hs'.2.sub hs.2⟩, fun t => by simp⟩
  | succ n ih =>
    obtain ⟨S, hS, h⟩ := ih
    suffices h1 : S 0 = 0 by
      obtain ⟨S', hS', h2⟩ := exists_smul_eq_of_isSmoothTangentPath hS h1
      exact ⟨S', hS', fun t => by rw [h, h2, smul_smul, pow_succ]⟩
    cases n with
    | zero =>
      have h1 := h 0
      simp only [coordinates, h0, sub_self, pow_zero, one_smul] at h1
      exact h1.symm
    | succ m =>
      -- the points between the two paths
      let C (p : ℝ × ℝ) : BlownUp Y := ⟨(γ p.2).form + p.1 • (S p.2).1,
        (γ p.2).radius + p.1 * (S p.2).2.1, (γ p.2).spinor + p.1 • (S p.2).2.2⟩
      have hC0 (t : ℝ) : C (0, t) = γ t := BlownUp.ext (by simp [C]) (by simp [C]) (by simp [C])
      have hC1 (t : ℝ) : C (t ^ (m + 1), t) = γ' t := by
        have h1 := (sub_eq_iff_eq_add'.1 (h t)).symm
        exact BlownUp.ext (congrArg Prod.fst h1) (congrArg (fun v : Tangent Y => v.2.1) h1)
          (congrArg (fun v : Tangent Y => v.2.2) h1)
      have hz : IsSmoothFamily fun p => ((C p).form, (C p).spinor) :=
        isSmoothFamily_add (isSmoothFamily_comp hs.1 contDiff_snd)
          (isSmoothFamily_smul (isSmoothFamily_comp hS.1 contDiff_snd) contDiff_fst)
      obtain ⟨hG, hG'⟩ := isSmoothFamily_blownGradient hu hu0 hq hz (r := fun p => (C p).radius)
        ((hs.2.comp contDiff_snd).add (contDiff_fst.mul (hS.2.comp contDiff_snd)))
      have hc {v : ℝ → Tangent Y} (hv : IsSmoothTangentPath v) (y : Y) :=
        contDiff_of_isSmoothFamily hv.1 y
      have key {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
          (f : Tangent Y →ₗ[ℝ] V)
          (hf : ∀ {v}, IsSmoothTangentPath v → ContDiff ℝ ∞ fun t => f (v t))
          (hd : ∀ v t, deriv (fun s => f (v s)) t = f (tangentTimeDeriv v t))
          (hF : ContDiff ℝ ∞ fun p => f (blownGradient he u q (C p))) : f (S 0) = 0 :=
        apply_zero_eq_zero (hf hs) (hf hs') (hf hS) hF
          (fun t => by rw [← map_smul, ← map_add, ← h t, add_sub_cancel])
          (fun t ht => by rw [hd, hγ.tangentTimeDeriv_eq t ht, map_neg, hC0])
          (fun t ht => by rw [hd, hγ'.tangentTimeDeriv_eq t ht, map_neg, hC1])
      refine Prod.ext (funext fun y => funext fun k => ?_) (Prod.ext ?_ (funext fun y => ?_))
      · exact key (.proj k ∘ₗ .proj y ∘ₗ .fst ℝ _ _) (fun hv => contDiff_pi.1 (hc hv y).1 k)
          (fun _ _ => rfl) (contDiff_pi.1 (contDiff_of_isSmoothFamily hG y).1 k)
      · exact key (.fst ℝ _ _ ∘ₗ .snd ℝ _ _) (fun hv => hv.2) (fun _ _ => rfl) hG'
      · exact key (.proj y ∘ₗ .snd ℝ _ _ ∘ₗ .snd ℝ _ _) (fun hv => (hc hv y).2) (fun _ _ => rfl)
          (contDiff_of_isSmoothFamily hG y).2

/-- **Half-line trajectories through one point** form a trajectory. -/
theorem IsHalfTrajectory.exists_isTrajectory (hγ : IsHalfTrajectory he u q (Iic 0) atBot a γ)
    (hγ' : IsHalfTrajectory he u q (Ici 0) atTop b γ') (h0 : γ 0 = γ' 0) :
    ∃ β, IsTrajectory he u q a b β ∧ EqOn β γ (Iic 0) ∧ EqOn β γ' (Ici 0) := by
  have hs := hγ.isSmoothTangentPath
  have hs' := hγ'.isSmoothTangentPath
  set β : ℝ → BlownUp Y := fun t => if 0 < t then γ' t else γ t
  have h1 : EqOn β γ (Iic 0) := fun t ht => if_neg (not_lt.2 ht)
  have h2 : EqOn β γ' (Ici 0) := fun t ht => by
    rcases (mem_Ici.1 ht).eq_or_lt with rfl | ht
    · exact (h1 (mem_Iic.2 le_rfl)).trans h0
    · exact if_pos ht
  have hβ : IsSmoothTangentPath (coordinates β) := by
    have h3 := isSmoothTangentPath_positive (exists_sub_eq_pow_smul hu hu0 hq hγ hγ' h0)
    have h4 : coordinates β = fun t => coordinates γ t +
        if 0 < t then coordinates γ' t - coordinates γ t else 0 := funext fun t => by
      by_cases ht : 0 < t <;> simp [coordinates, β, ht]
    rw [h4]
    exact ⟨isSmoothFamily_add hs.1 h3.1, hs.2.add h3.2⟩
  refine ⟨β, ⟨hβ, fun t => ?_, fun t => ?_, ?_, ?_⟩, h1, h2⟩
  · rcases le_total t 0 with ht | ht
    · exact h1 ht ▸ hγ.isConfiguration t
    · exact h2 ht ▸ hγ'.isConfiguration t
  · rcases le_total t 0 with ht | ht
    · rw [tangentTimeDeriv_eq_of_eqOn hβ hs (uniqueDiffOn_Iic 0) (fun s hs => ?_) ht,
        hγ.tangentTimeDeriv_eq t ht, h1 ht]
      simp only [coordinates, h1 hs]
    · rw [tangentTimeDeriv_eq_of_eqOn hβ hs' (uniqueDiffOn_Ici 0) (fun s hs => ?_) ht,
        hγ'.tangentTimeDeriv_eq t ht, h2 ht]
      simp only [coordinates, h2 hs]
  · obtain ⟨c, hc, h⟩ := hγ.exists_tendsToPoint
    exact ⟨c, hc, h.congr (h1.eventuallyEq_of_mem (Iic_mem_atBot 0))⟩
  · obtain ⟨c, hc, h⟩ := hγ'.exists_tendsToPoint
    exact ⟨c, hc, h.congr (h2.eventuallyEq_of_mem (Ici_mem_atTop 0))⟩

/-- Trajectories are determined by one point. -/
theorem IsTrajectory.eq_of_apply_zero_eq {a' b' : CriticalClass he u q}
    (hγ : IsTrajectory he u q a b γ) (hγ' : IsTrajectory he u q a' b' γ') (h0 : γ 0 = γ' 0) :
    γ = γ' :=
  IsTrajectoryOn.eq_of_apply_eq hu hu0 hq ⟨hγ.1, hγ.2.1, fun t _ => hγ.2.2.1 t⟩
    ⟨hγ'.1, hγ'.2.1, fun t _ => hγ'.2.2.1 t⟩ h0

/-- A half-line trajectory that comes to a point of a trajectory from the same end is a part of the
trajectory. -/
theorem IsHalfTrajectory.eqOn_Iic (hγ' : IsHalfTrajectory he u q (Iic 0) atBot a γ')
    (hγ : IsTrajectory he u q a b γ) (h0 : γ' 0 = γ 0) : EqOn γ' γ (Iic 0) := by
  obtain ⟨β, hβ, h1, h2⟩ := hγ'.exists_isTrajectory hu hu0 hq hγ.isHalfTrajectory.2 h0
  exact hβ.eq_of_apply_zero_eq hu hu0 hq hγ (h2 (mem_Ici.2 le_rfl)) ▸ h1.symm

/-- A half-line trajectory that leads from a point of a trajectory to the same end is a part of the
trajectory. -/
theorem IsHalfTrajectory.eqOn_Ici (hγ' : IsHalfTrajectory he u q (Ici 0) atTop b γ')
    (hγ : IsTrajectory he u q a b γ) (h0 : γ' 0 = γ 0) : EqOn γ' γ (Ici 0) := by
  obtain ⟨β, hβ, h1, h2⟩ := hγ.isHalfTrajectory.1.exists_isTrajectory hu hu0 hq hγ' h0.symm
  exact hβ.eq_of_apply_zero_eq hu hu0 hq hγ (h1 (mem_Iic.2 le_rfl)) ▸ h2.symm

variable (a b) in
/-- **The moduli space is the intersection** of the unstable manifold of `a` and the stable manifold
of `b`. -/
theorem bijOn_isTrajectory : BijOn (fun γ : ℝ → BlownUp Y => γ 0)
    {γ | IsTrajectory he u q a b γ} (unstableManifold he u q a ∩ stableManifold he u q b) := by
  refine ⟨fun γ hγ => ⟨⟨γ, (IsTrajectory.isHalfTrajectory hγ).1, rfl⟩,
    ⟨γ, (IsTrajectory.isHalfTrajectory hγ).2, rfl⟩⟩,
    fun γ hγ γ' hγ' h => IsTrajectory.eq_of_apply_zero_eq hu hu0 hq hγ hγ' h, ?_⟩
  rintro _ ⟨⟨γ, hγ, rfl⟩, γ', hγ', h0⟩
  obtain ⟨β, hβ, h1, -⟩ := hγ.exists_isTrajectory hu hu0 hq hγ' h0.symm
  exact ⟨β, hβ, h1 (mem_Iic.2 le_rfl)⟩

end MonopoleFloer
