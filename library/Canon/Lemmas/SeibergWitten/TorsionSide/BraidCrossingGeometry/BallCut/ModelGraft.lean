/-
The sum model grafted into a manifold at a box.
-/
import Canon.Knot.Complement
import Canon.Knot.Tube
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.ModelEnd
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.ModelSum
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.BallCut.Squeeze

/-!
# The graft of the sum model

A map `G` that fills the crossing circle of an embedded window along its parallel is changed in
the window to the sum model, read through a squeeze of the space onto the window.  The result is
a local diffeomorphism off two small sets in the window, onto, one to one in one period, and
equal to `G` near the outside of the window.

## Main definitions

* `SeibergWitten.TorsionSide.BallCut.SqueezedBox`: an embedded window with a squeeze onto it.
* `SeibergWitten.TorsionSide.BallCut.modelGraft`: the changed map.

## Main results

* `SeibergWitten.TorsionSide.BallCut.SqueezedBox.isLocalDiffeomorphAt_modelGraft`,
  `SeibergWitten.TorsionSide.BallCut.SqueezedBox.injOn_modelGraft`,
  `SeibergWitten.TorsionSide.BallCut.SqueezedBox.surjOn_modelGraft`,
  `SeibergWitten.TorsionSide.BallCut.SqueezedBox.preservesAt_modelGraft`: it is such a map.
-/

open Set Filter Kirby.CrossingCircle
open scoped ContDiff Topology Manifold

noncomputable section

namespace SeibergWitten.TorsionSide.BallCut

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- An embedded window and a squeeze onto it that fixes the part about the circle. -/
structure SqueezedBox (Φ : ℝ × ℂ → M) (k k' : ℝ × ℂ → ℝ × ℂ) : Prop where
  box : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Φ window
  injOn : InjOn Φ window
  bijective : ∀ p ∈ window, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Φ p)
  squeeze : ContDiff ℝ ∞ k
  det_pos : ∀ p, 0 < (fderiv ℝ k p).det
  mem_window : ∀ p, k p ∈ window
  left_inv : ∀ p, k' (k p) = p
  right_inv : ∀ q ∈ window, k (k' q) = q
  fixed : ∀ p : ℝ × ℂ, |p.1| ≤ 19 / 10 → ‖p.2‖ ≤ 4 → k p = p

open Classical in
/-- The map changed in the window. -/
def modelGraft (Φ : ℝ × ℂ → M) (k k' : ℝ × ℂ → ℝ × ℂ) (G : M → Y) (c : ℝ × ℂ → Y)
    (e R s₁ : ℝ) (x : M) : Y :=
  if x ∈ Φ '' window then
    sumMap (fun p => G (Φ (k p))) c e R s₁ (k' (Function.invFunOn Φ window x))
  else G x

/-- Preservation of orientation spreads over a connected set of local diffeomorphisms. -/
theorem preservesAt_of_isPreconnected [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) M}
    {oY : Manifold.Orientation (𝓡 3) Y} {f : M → Y} {W : Set M} (hW : IsPreconnected W)
    (hf : ∀ x ∈ W, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x) (hp : ∃ x ∈ W, o.PreservesAt oY f x) :
    ∀ x ∈ W, o.PreservesAt oY f x := by
  have hle : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  set A := {x | o.PreservesAt oY f x ∧ IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x} with hA
  have hAo : IsOpen A := by
    refine isOpen_iff_mem_nhds.2 fun x ⟨hx, hx'⟩ => ?_
    obtain ⟨Ψ, hxs, hΨ⟩ := hx'
    filter_upwards [hx.eventually ((IsLocalDiffeomorphAt.contMDiffAt
      (show IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x from ⟨Ψ, hxs, hΨ⟩)).of_le hle),
      Ψ.open_source.mem_nhds hxs] with y hy hys
    exact ⟨hy, ⟨Ψ, hys, hΨ⟩⟩
  obtain ⟨x₀, hx₀, hp₀⟩ := hp
  have hsub : W ⊆ A := hW.subset_of_closure_inter_subset hAo ⟨x₀, hx₀, hp₀, hf x₀ hx₀⟩
    fun x ⟨hx, hxW⟩ => ⟨Manifold.Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt hle
      (hf x hxW) (closure_mono (fun y hy => hy.1) hx), hf x hxW⟩
  exact fun x hx => (hsub hx).1

namespace SqueezedBox

variable {Φ : ℝ × ℂ → M} {k k' : ℝ × ℂ → ℝ × ℂ} (S : SqueezedBox Φ k k')
include S

theorem bijective_fderiv (p : ℝ × ℂ) : Function.Bijective (fderiv ℝ k p) := by
  have h := (LinearMap.equivOfDetNeZero _ (show LinearMap.det (fderiv ℝ k p).toLinearMap ≠ 0 from
    (S.det_pos p).ne')).bijective
  exact h

theorem isLocalDiffeomorphAt_squeeze (p : ℝ × ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ k p :=
  Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
    (Eventually.of_forall fun _ => S.squeeze.contDiffAt)
    ((S.squeeze.differentiable (by simp)) p).hasFDerivAt (S.bijective_fderiv p)

theorem isLocalDiffeomorphAt_box [IsManifold (𝓡 3) ∞ M] {q : ℝ × ℂ} (hq : q ∈ window) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Φ q :=
  Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (eventually_of_mem (isOpen_window.mem_nhds hq) fun _ h =>
      S.box.contMDiffAt (isOpen_window.mem_nhds h)) (S.bijective q hq)

theorem injective : Function.Injective fun p => Φ (k p) := fun p q h => by
  have := S.injOn (S.mem_window p) (S.mem_window q) h
  rw [← S.left_inv p, this, S.left_inv]

theorem image_mem (p : ℝ × ℂ) : Φ (k p) ∈ Φ '' window :=
  mem_image_of_mem Φ (S.mem_window p)

theorem exists_eq {x : M} (hx : x ∈ Φ '' window) : ∃ p, Φ (k p) = x := by
  obtain ⟨q, hq, rfl⟩ := hx
  exact ⟨k' q, by rw [S.right_inv q hq]⟩

theorem apply_crossingCircle {q : ℝ × ℂ} (hq : q ∈ crossingCircle) : k q = q :=
  S.fixed q (by rw [hq.1]; norm_num) (by rw [hq.2]; norm_num)

theorem mem_circle_iff (p : ℝ × ℂ) :
    Φ (k p) ∈ Φ '' crossingCircle ↔ p ∈ crossingCircle := by
  refine ⟨fun ⟨q, hq, h⟩ => ?_, fun hp => ⟨p, hp, by rw [S.apply_crossingCircle hp]⟩⟩
  have hq' := S.injOn (core_subset_window (crossingCircle_subset_core hq)) (S.mem_window p) h
  rw [← S.left_inv p, ← hq', show k' q = q by
    conv_lhs => rw [← S.apply_crossingCircle hq, S.left_inv]]
  exact hq

variable {G : M → Y} {c : ℝ × ℂ → Y} {e R : ℝ} {s₁ s₂ : ℤˣ}

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] in
theorem modelGraft_apply (p : ℝ × ℂ) (s : ℝ) :
    modelGraft Φ k k' G c e R s (Φ (k p)) = sumMap (fun p => G (Φ (k p))) c e R s p := by
  rw [modelGraft, if_pos (S.image_mem p), S.injOn.leftInvOn_invFunOn (S.mem_window p), S.left_inv]

/-- A map that fills the circle of the box gives a filling of the model's circle. -/
theorem isFilling [IsManifold (𝓡 3) ∞ M] (hinj : InjOn G (Φ '' crossingCircle)ᶜ)
    (hloc : ∀ x ∉ Φ '' crossingCircle, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ G x)
    (hcloc : ∀ q, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ c q)
    (hper : ∀ t w, c (t + 2 * Real.pi, w) = c (t, w))
    (hformula : ∀ (t : ℝ) (w : ℂ), w ≠ 0 → G (Φ (tubeCoord (t, w))) =
      c (((s₁ : ℤ) : ℝ) * Complex.arg w,
        ‖w‖ • Complex.exp ((((s₂ : ℤ) : ℝ) * t : ℝ) * Complex.I)))
    (hcore : ∀ x ∉ Φ '' crossingCircle, ∀ t, G x ≠ c (t, 0))
    (hcinj : ∀ t t', c (t, 0) = c (t', 0) → ∃ m : ℤ, t - t' = m * (2 * Real.pi)) :
    IsFilling (fun p => G (Φ (k p))) c s₁ s₂ where
  isLocalDiffeomorphAt q hq :=
    ((S.isLocalDiffeomorphAt_squeeze q).comp (𝓡 3) M
      (S.isLocalDiffeomorphAt_box (S.mem_window q))).comp (𝓡 3) Y
      (hloc _ fun h => hq ((S.mem_circle_iff q).1 h))
  isLocalDiffeomorphAt_core := hcloc
  periodic := hper
  formula t w hw := by
    obtain ⟨h1, -, h3⟩ := tubeCoord_bounds (t, w)
    rw [S.fixed _ (h1.trans (by norm_num)) h3.le]
    exact hformula t w hw
  injOn p hp q hq h := S.injective
    (hinj (fun h' => hp ((S.mem_circle_iff p).1 h')) (fun h' => hq ((S.mem_circle_iff q).1 h')) h)
  apply_ne_core q hq t := hcore _ (fun h => hq ((S.mem_circle_iff q).1 h)) t
  core_injective := hcinj

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] in
/-- The set on which the graft is not a local diffeomorphism, with the rest outside. -/
theorem exists_compact_eq [T2Space M] : ∃ K : Set M, IsCompact K ∧ K ⊆ Φ '' window ∧
    ∀ e R : ℝ, 1 ≤ R → ∀ (G : M → Y) (c : ℝ × ℂ → Y) (s : ℝ),
      (∀ x ∉ K, modelGraft Φ k k' G c e R s x = G x) ∧
        (∀ p, p ∉ sumDomain R → Φ (k p) ∈ K) ∧ (∀ p, p ∉ onePeriod R → Φ (k p) ∈ K) := by
  obtain ⟨K₀, hK₀, hend⟩ := exists_modelMap_eq_self
  refine ⟨(fun p => Φ (k p)) '' K₀, hK₀.image (continuousOn_univ.1 ((S.box.continuousOn.comp
    S.squeeze.continuous.continuousOn fun p _ => S.mem_window p))), ?_,
    fun e R hR G c s => ⟨fun x hx => ?_, fun p hp => ?_, fun p hp => ?_⟩⟩
  · rintro _ ⟨p, -, rfl⟩
    exact S.image_mem p
  · by_cases hw : x ∈ Φ '' window
    · obtain ⟨p, rfl⟩ := S.exists_eq hw
      obtain ⟨hn, -, hid⟩ := hend p fun h => hx ⟨p, h, rfl⟩
      rw [S.modelGraft_apply, sumMap, if_pos hn, hid e R hR]
    · exact if_neg hw
  all_goals
    by_contra h
    obtain ⟨hn, hf, -⟩ := hend p fun h' => h ⟨p, h', rfl⟩
    refine hp ⟨modelNorth_subset_poleDist hn, ?_⟩
  · rw [turnAngle_of_le (by linarith) (by linarith)]
    exact abs_lt.2 ⟨by linarith [Real.neg_pi_div_two_lt_arctan (modelLatitude p), Real.pi_pos],
      by linarith [Real.arctan_lt_pi_div_two (modelLatitude p), Real.pi_pos]⟩
  · rw [turnAngle_of_le (by linarith) (by linarith)]
    exact ⟨by linarith [Real.neg_pi_div_two_lt_arctan (modelLatitude p), Real.pi_pos],
      by linarith [Real.arctan_lt_pi_div_two (modelLatitude p), Real.pi_pos]⟩

variable (hR : 1 ≤ R) (hE : IsFilling (fun p => G (Φ (k p))) c s₁ s₂)
  (hM : ∀ f, |turnAngle R f| < 2 * Real.pi →
    0 < modelRatio e R f ∧ ContDiffAt ℝ ∞ (modelRatio e R) f)
include hR hE hM

/-- **The graft is a local diffeomorphism off the two small sets.** -/
theorem isLocalDiffeomorphAt_modelGraft [T2Space M] [IsManifold (𝓡 3) ∞ M]
    (hloc : ∀ x ∉ Φ '' crossingCircle, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ G x) {x : M}
    (hx : ∀ p, p ∉ sumDomain R → x ≠ Φ (k p)) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (modelGraft Φ k k' G c e R ((s₁ : ℤ) : ℝ)) x := by
  by_cases hw : x ∈ Φ '' window
  · obtain ⟨p, rfl⟩ := S.exists_eq hw
    have hp : p ∈ sumDomain R := by_contra fun h => hx p h rfl
    exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (j := fun p => Φ (k p)) (w := p)
      ((S.isLocalDiffeomorphAt_squeeze p).comp (𝓡 3) M
        (S.isLocalDiffeomorphAt_box (S.mem_window p)))
      (isLocalDiffeomorphAt_sumMap hE (by linarith) hM hp)
      (Eventually.of_forall fun q => S.modelGraft_apply q _)
  · obtain ⟨K, hK, hKw, hout⟩ := S.exists_compact_eq (Y := Y)
    obtain ⟨heq, -, -⟩ := hout e R hR G c ((s₁ : ℤ) : ℝ)
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hloc x fun h =>
      hw (image_mono (crossingCircle_subset_core.trans core_subset_window) h)) ?_
    exact (eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds fun h => hw (hKw h))
      fun y hy => (heq y hy).symm)

/-- **The graft is one to one in one period.** -/
theorem injOn_modelGraft (hinj : InjOn G (Φ '' crossingCircle)ᶜ)
    (hcore : ∀ x ∉ Φ '' crossingCircle, ∀ t, G x ≠ c (t, 0)) :
    InjOn (modelGraft Φ k k' G c e R ((s₁ : ℤ) : ℝ))
      ((fun p => Φ (k p)) '' (onePeriod R)ᶜ)ᶜ := by
  have hR0 : 0 < R := by linarith
  have hin : ∀ p, p ∈ onePeriod R → ∀ y, y ∉ Φ '' window →
      modelGraft Φ k k' G c e R ((s₁ : ℤ) : ℝ) (Φ (k p)) ≠ G y := by
    intro p hp y hy h
    have hy' : y ∉ Φ '' crossingCircle := fun h' =>
      hy (image_mono (crossingCircle_subset_core.trans core_subset_window) h')
    rw [S.modelGraft_apply, sumMap] at h
    split_ifs at h with hn
    · refine hy ?_
      rw [← hinj (fun h' => modelMap_notMem_crossingCircle hR0 hn (abs_lt_of_mem_period hp.2)
        (hM _ (abs_lt_of_mem_period hp.2)).1.ne' ((S.mem_circle_iff _).1 h')) hy' h]
      exact S.image_mem _
    · exact hcore y hy' _ h.symm
  intro x hx y hy h
  by_cases hxw : x ∈ Φ '' window <;> by_cases hyw : y ∈ Φ '' window
  · obtain ⟨p, rfl⟩ := S.exists_eq hxw
    obtain ⟨q, rfl⟩ := S.exists_eq hyw
    rw [S.modelGraft_apply, S.modelGraft_apply] at h
    rw [injOn_sumMap hE hR0 hM (by_contra fun h' => hx ⟨p, h', rfl⟩)
      (by_contra fun h' => hy ⟨q, h', rfl⟩) h]
  · obtain ⟨p, rfl⟩ := S.exists_eq hxw
    exact absurd (h.trans (if_neg hyw)) (hin p (by_contra fun h' => hx ⟨p, h', rfl⟩) y hyw)
  · obtain ⟨q, rfl⟩ := S.exists_eq hyw
    exact absurd (h.symm.trans (if_neg hxw)) (hin q (by_contra fun h' => hy ⟨q, h', rfl⟩) x hxw)
  · rw [modelGraft, modelGraft, if_neg hxw, if_neg hyw] at h
    have hoff : ∀ z, z ∉ Φ '' window → z ∉ Φ '' crossingCircle := fun z hz h' =>
      hz (image_mono (crossingCircle_subset_core.trans core_subset_window) h')
    exact hinj (hoff x hxw) (hoff y hyw) h

/-- **The graft covers in one period.** -/
theorem surjOn_modelGraft (hsurj : ∀ y, y ∈ G '' (Φ '' crossingCircle)ᶜ ∨ ∃ t, c (t, 0) = y) :
    SurjOn (modelGraft Φ k k' G c e R ((s₁ : ℤ) : ℝ))
      ((fun p => Φ (k p)) '' (onePeriod R)ᶜ)ᶜ univ := by
  intro y _
  have hwin : y ∈ (fun p => G (Φ (k p))) '' crossingCircleᶜ ∪ range (fun t => c (t, 0)) →
      y ∈ modelGraft Φ k k' G c e R ((s₁ : ℤ) : ℝ) ''
        ((fun p => Φ (k p)) '' (onePeriod R)ᶜ)ᶜ := by
    intro hy
    obtain ⟨p, hp, rfl⟩ := surjOn_sumMap hE (by linarith) hM hy
    refine ⟨Φ (k p), fun ⟨q, hq, he⟩ => hq ?_, S.modelGraft_apply p _⟩
    rwa [S.injective he]
  rcases hsurj y with ⟨x, hx, rfl⟩ | ht
  · by_cases hw : x ∈ Φ '' window
    · obtain ⟨p, rfl⟩ := S.exists_eq hw
      exact hwin (Or.inl ⟨p, fun h => hx ((S.mem_circle_iff p).2 h), rfl⟩)
    · exact ⟨x, fun ⟨q, _, he⟩ => hw (he ▸ S.image_mem q), if_neg hw⟩
  · exact hwin (Or.inr ht)

/-- **The graft preserves orientation.** -/
theorem preservesAt_modelGraft [T2Space M] [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ Y]
    (hconn : IsPreconnected (sumDomain R))
    (hloc : ∀ x ∉ Φ '' crossingCircle, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ G x)
    {o : Manifold.Orientation (𝓡 3) M} {oY : Manifold.Orientation (𝓡 3) Y}
    (hor : ∀ x ∉ Φ '' crossingCircle, o.PreservesAt oY G x)
    {x : M} (hx : ∀ p, p ∉ sumDomain R → x ≠ Φ (k p)) :
    o.PreservesAt oY (modelGraft Φ k k' G c e R ((s₁ : ℤ) : ℝ)) x := by
  obtain ⟨K, hK, hKw, hout⟩ := S.exists_compact_eq (Y := Y)
  obtain ⟨heq, hdom, -⟩ := hout e R hR G c ((s₁ : ℤ) : ℝ)
  have hfar : ∀ y, y ∉ K → y ∉ Φ '' crossingCircle →
      o.PreservesAt oY (modelGraft Φ k k' G c e R ((s₁ : ℤ) : ℝ)) y := fun y hy hy' =>
    (hor y hy').congr_of_eventuallyEq
      (eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hy) fun z hz => (heq z hz).symm)
  by_cases hw : x ∈ Φ '' window
  · refine preservesAt_of_isPreconnected (W := (fun p => Φ (k p)) '' sumDomain R)
      (hconn.image _ ((continuousOn_univ.1 (S.box.continuousOn.comp S.squeeze.continuous.continuousOn
        fun p _ => S.mem_window p)).continuousOn)) ?_ ?_ x ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact S.isLocalDiffeomorphAt_modelGraft hR hE hM hloc fun q hq he => hq (S.injective he ▸ hp)
    · have hcont : Continuous fun p => Φ (k p) :=
        continuousOn_univ.1 (S.box.continuousOn.comp S.squeeze.continuous.continuousOn
          fun p _ => S.mem_window p)
      obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ p, Φ (k p) ∈ K → ‖p‖ ≤ B := by
        have hc : IsCompact (k' '' (Function.invFunOn Φ window '' K)) := by
          refine (hK.image_of_continuousOn ?_).image_of_continuousOn ?_
          · intro z hz
            obtain ⟨p, rfl⟩ := S.exists_eq (hKw hz)
            obtain ⟨g, hg, hgs, hgr⟩ := Manifold.exists_contMDiffAt_rightInverse (by simp)
              (S.box.contMDiffAt (isOpen_window.mem_nhds (S.mem_window p)))
              (S.bijective _ (S.mem_window p))
            have hgw : ∀ᶠ y in 𝓝 (Φ (k p)), g y ∈ window :=
              hgs.continuousAt.preimage_mem_nhds (by rw [hg]; exact isOpen_window.mem_nhds (S.mem_window p))
            refine (hgs.continuousAt.congr ?_).continuousWithinAt
            filter_upwards [hgr, hgw] with y hy hy'
            conv_rhs => rw [← hy]
            exact (S.injOn.leftInvOn_invFunOn hy').symm
          · rintro _ ⟨z, hz, rfl⟩
            obtain ⟨p, rfl⟩ := S.exists_eq (hKw hz)
            rw [S.injOn.leftInvOn_invFunOn (S.mem_window p)]
            have hl := S.isLocalDiffeomorphAt_squeeze p
            refine ContinuousAt.continuousWithinAt ((hl.localInverse_contMDiffAt.continuousAt).congr ?_)
            filter_upwards [hl.localInverse_eventuallyEq_right] with y hy
            conv_rhs => rw [← show k (hl.localInverse y) = y from hy, S.left_inv]
        obtain ⟨B, hB⟩ := hc.isBounded.exists_norm_le
        refine ⟨B, fun p hp => hB p ⟨_, ⟨_, hp, rfl⟩, ?_⟩⟩
        rw [S.injOn.leftInvOn_invFunOn (S.mem_window p), S.left_inv]
      set p₀ : ℝ × ℂ := (max B 4 + 1, 0)
      have h0 : Φ (k p₀) ∉ K := fun h => by
        have := (norm_fst_le p₀).trans (hB p₀ h)
        rw [Real.norm_eq_abs, abs_of_pos (by positivity)] at this
        linarith [le_max_left B 4]
      refine ⟨Φ (k p₀), ⟨p₀, by_contra fun h => h0 (hdom p₀ h), rfl⟩, hfar _ h0 fun h => ?_⟩
      have h1 : p₀.1 = 0 := ((S.mem_circle_iff _).1 h).1
      linarith [le_max_right B 4, show p₀.1 = max B 4 + 1 from rfl]
    · obtain ⟨p, rfl⟩ := S.exists_eq hw
      exact ⟨p, by_contra fun h => hx p h rfl, rfl⟩
  · exact hfar x (fun h => hw (hKw h)) fun h =>
      hw (image_mono (crossingCircle_subset_core.trans core_subset_window) h)

end SqueezedBox

end SeibergWitten.TorsionSide.BallCut

end
