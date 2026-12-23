/-
The diffeomorphism of a cut manifold which pushes all pieces at once.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.CutDatum.Pieces
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Sliding the seams apart

The push of the line below zero, continued from height `-1` on to an odd increasing diffeomorphism
of the line, slides the collar of every seam along its coordinate across.  This gives an
orientation preserving diffeomorphism of a cut manifold which below height `-1` of the ends of a
piece is the push of that piece.

## Main definitions

* `SeibergWitten.TorsionSide.seamSlide`: the function.
* `SeibergWitten.TorsionSide.slideLift`: the slide in coordinates.

## Main results

* `SeibergWitten.TorsionSide.TorusCut.IsMatched.exists_seamSlide`: the diffeomorphism.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Module Manifold

noncomputable section

namespace SeibergWitten.TorsionSide

open Cylinder

/-- The weight of the linear middle part: one from `-1 / 2` on, zero up to `-1`. -/
private def slideWeight (t : ℝ) : ℝ :=
  Real.smoothTransition (2 * (t + 1))

private theorem slideWeight_eq_zero {t : ℝ} (h : t ≤ -1) : slideWeight t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem slideWeight_eq_one {t : ℝ} (h : -(1 / 2) ≤ t) : slideWeight t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem contDiff_slideWeight : ContDiff ℝ ∞ slideWeight :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.add contDiff_const))

/-- **The slide of the line**: odd, equal to the push up to `-1`, linear near zero. -/
def seamSlide (t : ℝ) : ℝ :=
  4 * t + (1 - slideWeight t) * (seamPush t - 4 * t) -
    (1 - slideWeight (-t)) * (seamPush (-t) + 4 * t)

/-- It is odd. -/
theorem seamSlide_neg (t : ℝ) : seamSlide (-t) = -seamSlide t := by
  simp only [seamSlide, neg_neg]
  ring

/-- Up to `-1` it is the push. -/
theorem seamSlide_eq_seamPush {t : ℝ} (h : t ≤ -1) : seamSlide t = seamPush t := by
  simp [seamSlide, slideWeight_eq_zero h, slideWeight_eq_one (t := -t) (by linarith)]

@[simp] theorem seamSlide_zero : seamSlide 0 = 0 := by
  simp [seamSlide, slideWeight_eq_one]

theorem seamSlide_neg_one : seamSlide (-1) = -4 := by
  rw [seamSlide_eq_seamPush le_rfl, seamPush_eq_sub_three (by norm_num) (by norm_num)]
  norm_num

theorem contDiff_seamSlide : ContDiff ℝ ∞ seamSlide := by
  have hw := contDiff_slideWeight
  have hg := contDiff_seamPush
  unfold seamSlide
  exact ((contDiff_const.mul contDiff_id).add ((contDiff_const.sub hw).mul
    (hg.sub (contDiff_const.mul contDiff_id)))).sub ((contDiff_const.sub (hw.comp contDiff_neg)).mul
    ((hg.comp contDiff_neg).add (contDiff_const.mul contDiff_id)))

/-- Its speed is positive. -/
theorem deriv_seamSlide_pos (t : ℝ) : 0 < deriv seamSlide t := by
  have hw := contDiff_slideWeight.differentiable (by simp)
  have hg := contDiff_seamPush.differentiable (by simp)
  suffices H : ∀ t < 1 / 2, 0 < deriv seamSlide t by
    rcases lt_or_ge t (1 / 2) with h | h
    · exact H t h
    · have hd : HasDerivAt seamSlide (deriv seamSlide (-t)) t := by
        have := ((contDiff_seamSlide.differentiable (by simp) (-t)).hasDerivAt.comp t
          (hasDerivAt_neg t)).fun_neg
        simp only [mul_neg, mul_one, neg_neg] at this
        exact this.congr_of_eventuallyEq
          (Eventually.of_forall fun s => by simp [seamSlide_neg])
      rw [hd.deriv]
      exact H _ (by linarith)
  intro t ht
  have hev : seamSlide =ᶠ[𝓝 t] fun s => (1 - slideWeight s) * (seamPush s - 4 * s) + 4 * s := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    rw [seamSlide, slideWeight_eq_one (t := -s) (by linarith [show s < 1 / 2 from hs])]
    ring
  have hd : HasDerivAt (fun s => (1 - slideWeight s) * (seamPush s - 4 * s) + 4 * s)
      (-deriv slideWeight t * (seamPush t - 4 * t) +
        (1 - slideWeight t) * (deriv seamPush t - 4) + 4) t := by
    have h4 : HasDerivAt (fun s : ℝ => 4 * s) 4 t := by
      simpa using (hasDerivAt_id t).const_mul (4 : ℝ)
    exact (((hw t).hasDerivAt.const_sub 1).fun_mul ((hg t).hasDerivAt.fun_sub h4)).fun_add h4
  rw [hev.deriv_eq, hd.deriv]
  have hpos := deriv_seamPush_pos t
  have hmono : Monotone slideWeight := fun a b hab =>
    Real.smoothTransition.monotone (by linarith)
  have hw0 : 0 ≤ slideWeight t ∧ slideWeight t ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hd0 : 0 ≤ deriv slideWeight t := hmono.deriv_nonneg
  have hprod : deriv slideWeight t * (seamPush t - 4 * t) ≤ 0 := by
    rcases lt_or_ge t (-1) with h1 | h1
    · have : slideWeight =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds h1] with s hs using slideWeight_eq_zero (le_of_lt hs)
      simp [this.deriv_eq]
    rcases le_or_gt t (-(1 / 2)) with h2 | h2
    · refine mul_nonpos_of_nonneg_of_nonpos hd0 ?_
      rw [seamPush_eq_sub_three (by linarith) (by linarith)]
      linarith
    · have : slideWeight =ᶠ[𝓝 t] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds h2] with s hs using slideWeight_eq_one (le_of_lt hs)
      simp [this.deriv_eq]
  nlinarith [mul_nonneg (sub_nonneg.2 hw0.2) hpos.le]

theorem strictMono_seamSlide : StrictMono seamSlide :=
  strictMono_of_deriv_pos deriv_seamSlide_pos

theorem surjective_seamSlide : Surjective seamSlide := by
  have h1 : Tendsto seamSlide atBot atBot := by
    refine tendsto_id.congr' ?_
    filter_upwards [eventually_le_atBot (-23 : ℝ)] with t ht
    rw [seamSlide_eq_seamPush (by linarith), seamPush_eq_self ht]
    rfl
  have h2 : Tendsto seamSlide atTop atTop := by
    refine tendsto_id.congr' ?_
    filter_upwards [eventually_ge_atTop (23 : ℝ)] with t ht
    show t = seamSlide t
    have h := seamSlide_neg t
    rw [seamSlide_eq_seamPush (by linarith), seamPush_eq_self (by linarith)] at h
    linarith
  exact contDiff_seamSlide.continuous.surjective h2 h1

/-- Far out it is the identity. -/
theorem seamSlide_eq_self {t : ℝ} (h : 23 ≤ |t|) : seamSlide t = t := by
  rcases le_abs.1 h with h | h
  · have h' := seamSlide_neg t
    rw [seamSlide_eq_seamPush (by linarith), seamPush_eq_self (by linarith)] at h'
    linarith
  · rw [seamSlide_eq_seamPush (by linarith), seamPush_eq_self (by linarith)]

/-- The sign is kept. -/
theorem seamSlide_neg_iff {t : ℝ} : seamSlide t < 0 ↔ t < 0 := by
  simpa using strictMono_seamSlide.lt_iff_lt (a := t) (b := 0)

/-- **The slide in coordinates.** -/
def slideLift (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  y + (seamSlide (y 2) - y 2) • Pi.single 2 1

@[simp] theorem slideLift_two (y : Fin 3 → ℝ) : slideLift y 2 = seamSlide (y 2) := by
  simp [slideLift]

theorem slideLift_apply_of_ne (y : Fin 3 → ℝ) {k : Fin 3} (hk : k ≠ 2) : slideLift y k = y k := by
  simp [slideLift, hk]

/-- Up to height `-1` it is the push in coordinates. -/
theorem slideLift_eq_seamLift {y : Fin 3 → ℝ} (h : y 2 ≤ -1) : slideLift y = seamLift y := by
  simp [slideLift, seamLift, seamSlide_eq_seamPush h]

/-- It commutes with the flip. -/
theorem slideLift_seamFlip (y : Fin 3 → ℝ) : slideLift (seamFlip y) = seamFlip (slideLift y) := by
  funext k
  fin_cases k <;> simp [slideLift, seamFlip, seamSlide_neg]

theorem contDiff_slideLift : ContDiff ℝ ∞ slideLift :=
  contDiff_id.add (((contDiff_seamSlide.comp (contDiff_apply ℝ ℝ 2)).sub
    (contDiff_apply ℝ ℝ 2)).smul contDiff_const)

/-- Its differential changes the component across by the speed. -/
theorem fderiv_slideLift (y v : Fin 3 → ℝ) :
    fderiv ℝ slideLift y v = v + ((deriv seamSlide (y 2) - 1) * v 2) • Pi.single 2 1 := by
  set P : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 2
  have hd : HasFDerivAt slideLift (ContinuousLinearMap.id ℝ (Fin 3 → ℝ) +
      (deriv seamSlide (y 2) • P - P).smulRight (Pi.single 2 1)) y :=
    (hasFDerivAt_id y).add (((((contDiff_seamSlide.differentiable (by simp)) (P y)).hasDerivAt
      |>.comp_hasFDerivAt y P.hasFDerivAt).sub P.hasFDerivAt).smul_const _)
  rw [hd.fderiv]
  simp [P, sub_mul, sub_smul]

theorem fderiv_slideLift_two (y v : Fin 3 → ℝ) :
    fderiv ℝ slideLift y v 2 = deriv seamSlide (y 2) * v 2 := by
  simp [fderiv_slideLift, sub_mul]

/-- The slide in coordinates is a local diffeomorphism. -/
theorem isLocalDiffeomorph_slideLift :
    IsLocalDiffeomorph 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) ∞ slideLift := fun y => by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall contDiff_slideLift.contMDiff) ?_
  rw [mfderiv_eq_fderiv]
  have hgen : ∀ T : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ), Injective T → Bijective T := fun T hT =>
    ⟨hT, (LinearMap.injective_iff_surjective
      (f := (T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)))).1 hT⟩
  refine hgen _ ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
  have h2 : v 2 = 0 := (mul_eq_zero.1 ((fderiv_slideLift_two y v).symm.trans
    (congrFun hv 2))).resolve_left (deriv_seamSlide_pos _).ne'
  simpa [fderiv_slideLift, h2] using hv

namespace TorusCut.IsMatched

variable {M : TorusManifold} {ι : Type} {P : ι → TorusManifold} {C : TorusCut M P}
  {n : ι → ℕ} {b : ∀ a, Basis (Fin (n a)) ℤ (P a).H} {d : ∀ a, (P a).Data (b a)} {r : ℝ}
  (h : C.IsMatched d r)
include h

omit h in
private theorem seamCollar_eq_iff (k : Fin C.numSeams) (y z : Fin 3 → ℝ) :
    C.seamCollar d k y = C.seamCollar d k z ↔ z - y ∈ C.seamPeriods d k :=
  (isTorusCollar_seamCollar k (|y 2| + |z 2| + 1)).eq_iff y
    (mem_slab.2 (by linarith [abs_nonneg (z 2)])) z (mem_slab.2 (by linarith [abs_nonneg (y 2)]))

open Classical in
/-- **The slide of a cut manifold**: an orientation preserving diffeomorphism which slides every
collar and pushes every piece below height `-1` of its ends. -/
theorem exists_seamSlide :
    ∃ Ψ : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M.carrier, M.orientation.Preserves M.orientation Ψ ∧
      (∀ k y, Ψ (C.seamCollar d k y) = C.seamCollar d k (slideLift y)) ∧
      ∀ a z, (∀ i, z ∉ (P a).torusEnd i '' {p | -1 ≤ p.2}) →
        Ψ (C.incl a z) = C.pushed d a z := by
  set F : M.carrier → M.carrier := fun x =>
    if hx : ∃ q : Fin C.numSeams × (Fin 3 → ℝ), C.seamCollar d q.1 q.2 = x then
      C.seamCollar d hx.choose.1 (slideLift hx.choose.2) else x
  -- sliding respects the periods
  have hshift : ∀ k, ∀ y z : Fin 3 → ℝ, z - y ∈ C.seamPeriods d k →
      slideLift z - slideLift y = z - y := fun k y z hl => by
    have h0 := (isTorusCollar_seamCollar k 1).horizontal _ hl
    rw [Pi.sub_apply, sub_eq_zero] at h0
    simp [slideLift, h0]
  have hF : ∀ k y, F (C.seamCollar d k y) = C.seamCollar d k (slideLift y) := fun k y => by
    have hx : ∃ q : Fin C.numSeams × (Fin 3 → ℝ),
        C.seamCollar d q.1 q.2 = C.seamCollar d k y := ⟨(k, y), rfl⟩
    simp only [F, dif_pos hx]
    have key : ∀ l z, C.seamCollar d l z = C.seamCollar d k y →
        C.seamCollar d l (slideLift z) = C.seamCollar d k (slideLift y) := fun l z e => by
      obtain rfl := h.eq_of_seamCollar_eq e
      rw [seamCollar_eq_iff] at e ⊢
      rwa [hshift l z y e]
    exact key _ _ hx.choose_spec
  have hFid : ∀ x, (∀ k y, C.seamCollar d k y ≠ x) → F x = x := fun x hx =>
    dif_neg fun ⟨q, hq⟩ => hx q.1 q.2 hq
  -- the part where nothing moves
  set K : Set M.carrier := ⋃ k, C.seamCollar d k '' {y | |y 2| ≤ 23}
  have hK : IsClosed K := isClosed_iUnion_of_finite fun k =>
    (isTorusCollar_seamCollar k 24).isClosed_core (by norm_num)
  have hstill : ∀ x ∉ K, F x = x := fun x hx => by
    by_cases hx' : ∃ k y, C.seamCollar d k y = x
    · obtain ⟨k, y, rfl⟩ := hx'
      have hy : 23 ≤ |y 2| := le_of_lt (not_le.1 fun hy => hx (mem_iUnion.2 ⟨k, y, hy, rfl⟩))
      rw [hF]
      simp [slideLift, seamSlide_eq_self hy]
    · exact hFid x fun k y e => hx' ⟨k, y, e⟩
  have hl : ∀ k (y : Fin 3 → ℝ),
      IsLocalDiffeomorphAt 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) ∞ (C.seamCollar d k) y := fun k y =>
    (isTorusCollar_seamCollar k (|y 2| + 1)).isLocalDiffeomorphAt
      (mem_slab.2 (lt_add_one |y 2|))
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ F := fun x => by
    by_cases hx : x ∈ K
    · obtain ⟨k, y, -, rfl⟩ := mem_iUnion.1 hx
      refine Manifold.isLocalDiffeomorphAt_of_comp_right (hl k y) ?_
      rw [show F ∘ C.seamCollar d k = C.seamCollar d k ∘ slideLift from funext (hF k)]
      exact IsLocalDiffeomorphAt.comp (𝓡 3) M.carrier (isLocalDiffeomorph_slideLift y) (hl k _)
    · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((Diffeomorph.refl (𝓡 3) M.carrier ∞).isLocalDiffeomorph x) ?_
      filter_upwards [hK.isOpen_compl.mem_nhds hx] with z hz using (hstill z hz).symm
  have hinj : Injective F := fun x x' e => by
    by_cases hx : ∃ k y, C.seamCollar d k y = x <;>
      by_cases hx' : ∃ k y, C.seamCollar d k y = x'
    · obtain ⟨k, y, rfl⟩ := hx
      obtain ⟨l, z, rfl⟩ := hx'
      rw [hF, hF] at e
      obtain rfl := h.eq_of_seamCollar_eq e
      rw [seamCollar_eq_iff] at e ⊢
      have h0 := (isTorusCollar_seamCollar k 1).horizontal _ e
      rw [Pi.sub_apply, slideLift_two, slideLift_two, sub_eq_zero] at h0
      have h2 := strictMono_seamSlide.injective h0
      have h1 : slideLift z - slideLift y = z - y := by simp [slideLift, h2]
      rwa [h1] at e
    · obtain ⟨k, y, rfl⟩ := hx
      rw [hF, hFid x' fun k y e => hx' ⟨k, y, e⟩] at e
      exact absurd ⟨k, _, e⟩ hx'
    · obtain ⟨k, y, rfl⟩ := hx'
      rw [hF, hFid x fun k y e => hx ⟨k, y, e⟩] at e
      exact absurd ⟨k, _, e.symm⟩ hx
    · rwa [hFid x fun k y e => hx ⟨k, y, e⟩, hFid x' fun k y e => hx' ⟨k, y, e⟩] at e
  have hsur : Surjective F := fun x => by
    by_cases hx : ∃ k y, C.seamCollar d k y = x
    · obtain ⟨k, y, rfl⟩ := hx
      obtain ⟨s, hs⟩ := surjective_seamSlide (y 2)
      refine ⟨C.seamCollar d k (Function.update y 2 s), (hF k _).trans (congrArg _ ?_)⟩
      funext j
      by_cases hj : j = 2
      · subst hj
        simp [hs]
      · simp [slideLift_apply_of_ne _ hj, Function.update_of_ne hj]
    · exact ⟨x, hFid x fun k y e => hx ⟨k, y, e⟩⟩
  refine ⟨hloc.diffeomorphOfBijective ⟨hinj, hsur⟩, ?_, hF, fun a z hz => ?_⟩
  · have hid : ∀ x ∉ K, M.orientation.PreservesAt M.orientation F x := fun x hx => by
      refine (Manifold.Orientation.preservesAt_id M.orientation x).congr_of_eventuallyEq ?_
      filter_upwards [hK.isOpen_compl.mem_nhds hx] with z hz using (hstill z hz).symm
    intro x
    by_cases hx : x ∈ K
    · obtain ⟨k, y, -, rfl⟩ := mem_iUnion.1 hx
      have hc : IsPreconnected (range (C.seamCollar d k)) :=
        isPreconnected_range (continuous_iff_continuousAt.2 fun y =>
          (hl k y).contMDiffAt.continuousAt)
      rcases Manifold.Orientation.forall_preservesAt_or_forall_neg M.orientation M.orientation
        (n := ∞) (by simp) hc fun y _ => hloc y with hp | hp
      · exact hp _ (mem_range_self y)
      · have hfar : C.seamCollar d k (Pi.single 2 24) ∉ K := fun hm => by
          obtain ⟨l, w, hw, e⟩ := mem_iUnion.1 hm
          obtain rfl := h.eq_of_seamCollar_eq e
          have h0 := (isTorusCollar_seamCollar l 1).horizontal _ ((seamCollar_eq_iff l _ _).1 e)
          rw [Pi.sub_apply, Pi.single_eq_same, sub_eq_zero] at h0
          rw [mem_ofPred_eq, ← h0] at hw
          norm_num at hw
        exact absurd (hp _ (mem_range_self _)) (hid _ hfar).not_neg
    · exact hid x hx
  -- below height `-1` it is the push
  · show F (C.incl a z) = C.pushed d a z
    rcases (d a).forall_notMem_or_exists_endMap z with hz' | ⟨i, u, rfl⟩
    · have hinner : z ∈ (P a).inner := fun hm => by
        obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 hm
        exact hz' i ⟨p, hp⟩
      rw [show C.pushed d a z = C.incl a z from
        congrArg (C.incl a) ((d a).push_of_forall_notMem hz')]
      refine hFid _ fun k y e => ?_
      have hside : ∀ c w, w 2 < 0 → C.sideMap d (k, c) w ≠ C.incl a z := fun c w hw he => by
        have ha := C.eq_of_incl_eq _ _ _ (sideMap_mem_inner (d := d) (k, c) hw) _ hinner he
        subst ha
        exact hz' _ ⟨_, (C.isOpenEmbedding_incl _).injective he⟩
      rcases lt_trichotomy (y 2) 0 with hy | hy | hy
      · exact hside false y hy e
      · obtain ⟨p, hp, e'⟩ := sideMap_eq_incl_torusEnd (C := C) (d := d) (k, false) y
        exact C.incl_ne_middle a z hinner k p (hp.trans hy) (e.symm.trans e')
      · exact hside true (seamFlip y) (by simpa [seamFlip] using hy)
          ((h.seamCollar_eq_sideMap_true k y).symm.trans e)
    · have hu : u 2 < -1 := not_le.1 fun hu => hz i ⟨_, by
        show -1 ≤ (d a).endCoord i u 2
        rwa [(d a).endCoord_two], rfl⟩
      obtain ⟨⟨k, c⟩, hs⟩ := C.side.surjective ⟨a, i⟩
      have key : ∀ σ : Σ a, Fin (P a).numEnds, C.side (k, c) = σ →
          F (C.incl σ.1 ((P _).endMap σ.2 ((d _).endCoord σ.2) u)) =
            C.pushed d σ.1 ((P _).endMap σ.2 ((d _).endCoord σ.2) u) := fun σ hσ => by
        subst hσ
        rw [C.pushed_endMap d (k, c) u, ← slideLift_eq_seamLift hu.le]
        cases c
        · exact hF k u
        · have e : ∀ w, C.sideMap d (k, true) w = C.seamCollar d k (seamFlip w) := fun w => by
            rw [h.seamCollar_eq_sideMap_true, seamFlip_seamFlip]
          show F (C.sideMap d (k, true) u) = _
          rw [e, e, hF, slideLift_seamFlip]
      exact key ⟨a, i⟩ hs

end TorusCut.IsMatched

end SeibergWitten.TorsionSide

end
