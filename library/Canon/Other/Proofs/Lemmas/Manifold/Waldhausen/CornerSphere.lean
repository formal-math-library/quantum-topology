import Canon.Other.Proofs.Lemmas.Manifold.Surface.Capped
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.PushRegion

/-!
# The sphere of two discs with a common rim at a crossing

In a crossing of `S` and `T` a disc in `S` and a disc in `T` with a common rim, both parametrised
along the tube, make a sphere. Bending the lines of the tube near the rim gives the sphere a
bicollar, positive on the side of the quarter of the tube between the two discs, which follows
the bands away from the rim.

## Main definitions

* `Canon.Crossing.RimDisc`, `Canon.Crossing.DiscPair`
* `Canon.Crossing.DiscPair.bicollar`

## Main results

* `Canon.Crossing.isClopen_range_circle`: a circle of the common part is clopen in it.
* `Canon.Crossing.DiscPair.exists_bicollar`
-/

noncomputable section

open Set Metric Function Topology Filter

namespace Canon

variable {X : Type*} [TopologicalSpace X] {S T O : Set X}

/-- The height `s` moved by `t`, less and less up to `s = 1 / 4`. -/
def shiftHeight (s t : ℝ) : ℝ := s + t * max 0 (1 - 4 * s)

@[simp]
theorem shiftHeight_zero_left (t : ℝ) : shiftHeight 0 t = t := by simp [shiftHeight]

@[simp]
theorem shiftHeight_zero_right (s : ℝ) : shiftHeight s 0 = s := by simp [shiftHeight]

theorem shiftHeight_of_le {s : ℝ} (hs : 1 / 4 ≤ s) (t : ℝ) : shiftHeight s t = s := by
  rw [shiftHeight, max_eq_left (by linarith), mul_zero, add_zero]

theorem strictMono_shiftHeight {t : ℝ} (ht : |t| ≤ 1 / 8) :
    StrictMono fun s => shiftHeight s t := by
  intro a b hab
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  simp only [shiftHeight]
  rcases le_total 0 (1 - 4 * a) with ha | ha <;> rcases le_total 0 (1 - 4 * b) with hb | hb <;>
    simp only [max_eq_left, max_eq_right, ha, hb] <;> nlinarith

theorem le_shiftHeight {s t : ℝ} (hs : 0 ≤ s) (ht : |t| ≤ 1 / 8) : t ≤ shiftHeight s t :=
  (shiftHeight_zero_left t).ge.trans ((strictMono_shiftHeight ht).monotone hs)

theorem abs_shiftHeight_le {s t : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1 / 2) (ht : |t| ≤ 1 / 8) :
    |shiftHeight s t| ≤ 1 / 2 := by
  refine abs_le.2 ⟨by linarith [le_shiftHeight hs ht, (abs_le.1 ht).1], ?_⟩
  have := (strictMono_shiftHeight ht).monotone hs'
  rwa [shiftHeight_of_le (by norm_num : (1 : ℝ) / 4 ≤ 1 / 2)] at this

/-- The plane coordinates of a point of the sphere. -/
def spherePlane (x : TwoSphere) : ℂ := ⟨x.1 1, x.1 2⟩

theorem continuous_spherePlane : Continuous spherePlane :=
  ((Complex.equivRealProdCLM.symm.continuous.comp
    ((((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).comp continuous_subtype_val)).prodMk
      (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp continuous_subtype_val)))) :)

theorem sq_add_norm_spherePlane (x : TwoSphere) : x.1 0 ^ 2 + ‖spherePlane x‖ ^ 2 = 1 := by
  have h := mem_sphere_zero_iff_norm.1 x.2
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at h
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [spherePlane, Real.norm_eq_abs, sq_abs] at h ⊢
  linarith

theorem norm_spherePlane_le (x : TwoSphere) : ‖spherePlane x‖ ≤ 1 := by
  nlinarith [sq_add_norm_spherePlane x, norm_nonneg (spherePlane x)]

theorem norm_spherePlane_eq_one_iff (x : TwoSphere) : ‖spherePlane x‖ = 1 ↔ x.1 0 = 0 := by
  constructor
  · intro h
    nlinarith [sq_add_norm_spherePlane x]
  · intro h
    nlinarith [sq_add_norm_spherePlane x, norm_nonneg (spherePlane x)]

theorem spherePlane_injective {x y : TwoSphere} (h : spherePlane x = spherePlane y)
    (hs : 0 ≤ x.1 0 * y.1 0) : x = y := by
  have h0 : x.1 0 = y.1 0 := by
    have := sq_add_norm_spherePlane x
    rw [h] at this
    have hy := sq_add_norm_spherePlane y
    replace this : x.1 0 ^ 2 = y.1 0 ^ 2 := by linarith
    rw [sq_eq_sq_iff_eq_or_eq_neg] at this
    rcases this with e | e
    · exact e
    · rw [e] at hs ⊢
      nlinarith
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i
  · exact h0
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h

theorem exists_spherePlane_eq {v : ℂ} (hv : ‖v‖ ≤ 1) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    ∃ x : TwoSphere, spherePlane x = v ∧ x.1 0 = σ * √(1 - ‖v‖ ^ 2) := by
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  refine ⟨⟨!₂[σ * √(1 - ‖v‖ ^ 2), v.re, v.im], mem_sphere_zero_iff_norm.2 ?_⟩,
    Complex.ext rfl rfl, rfl⟩
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
  have hn : v.re ^ 2 + v.im ^ 2 = ‖v‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  simp only [Real.norm_eq_abs, sq_abs]
  show (σ * √(1 - ‖v‖ ^ 2)) ^ 2 + v.re ^ 2 + v.im ^ 2 = 1
  rw [mul_pow, hσ2, Real.sq_sqrt (by nlinarith [norm_nonneg v])]
  linarith

namespace Crossing

variable (C : Crossing S T O)

include C in
/-- A circle of the common part is clopen in it. -/
theorem isClopen_range_circle [T2Space X] (hY : HasPlaneCharts (S ∩ O : Set X))
    {γ : Circle → (S ∩ T ∩ O : Set X)} (hγ : Continuous γ) (hi : Injective γ) :
    IsClopen (range γ) := by
  set U : Set ℂ := {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 3 / 2}
  let k : ℂ → (S ∩ O : Set X) := fun z => C.crossLeft (γ (circleDir z), halfClamp (‖z‖ - 1))
  have hne : ∀ z ∈ U, z ≠ 0 := fun z hz h => by
    rw [h] at hz
    linarith [hz.1, norm_zero (E := ℂ)]
  have hk : ContinuousOn k U := fun z hz => ContinuousAt.continuousWithinAt <| by
    refine C.continuous_crossLeft.continuousAt.comp (ContinuousAt.prodMk ?_ ?_)
    · exact hγ.continuousAt.comp (continuousAt_circleDir (hne z hz))
    · exact (continuous_halfClamp.comp (continuous_norm.sub continuous_const)).continuousAt
  have hki : InjOn k U := fun z hz w hw h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (C.injective_crossLeft h)
    have h3 := congrArg Subtype.val h2
    obtain ⟨hz1, hz2⟩ := hz
    obtain ⟨hw1, hw2⟩ := hw
    have hz' : |‖z‖ - 1| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    have hw' : |‖w‖ - 1| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    simp only [halfClamp_of_abs_le hz', halfClamp_of_abs_le hw'] at h3
    rw [← norm_mul_circleDir z, ← norm_mul_circleDir w, hi h1, show ‖z‖ = ‖w‖ by linarith]
  have hU : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have ho := isOpen_image_of_planeCharts hasPlaneCharts_plane hY hU hk hki
  refine ⟨(isCompact_range hγ).isClosed, ?_⟩
  have : range γ = (fun p => C.crossLeft (p, ⟨0, by simp⟩)) ⁻¹' (k '' U) := by
    ext p
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨(u : ℂ), ⟨by rw [Circle.norm_coe]; norm_num, by rw [Circle.norm_coe]; norm_num⟩, ?_⟩
      have hu : circleDir (u : ℂ) = u := by simpa using circleDir_mul one_pos u
      simp only [k, Circle.norm_coe, sub_self, hu, halfClamp_zero]
    · rintro ⟨z, -, h⟩
      exact ⟨_, (Prod.ext_iff.1 (C.injective_crossLeft h)).1⟩
  rw [this]
  exact ho.preimage (C.continuous_crossLeft.comp (by fun_prop))

/-- A disc of the first set with rim in the common part, parametrised along the tube. -/
structure RimDisc where
  /-- The rim. -/
  rim : Circle → (S ∩ T ∩ O : Set X)
  continuous_rim : Continuous rim
  injective_rim : Injective rim
  /-- The disc. -/
  disc : ℂ → (S ∩ O : Set X)
  isDiscMap : IsDiscMap disc
  /-- The outer half of the disc runs along the tube. -/
  disc_smul : ∀ (u : Circle) (r : ℝ), r ∈ Icc (1 / 2) 1 →
    disc (r • (u : ℂ)) = C.crossLeft (rim u, halfClamp (1 - r))
  /-- The disc is on the positive side of its rim in the tube. -/
  crossLeft_mem_iff : ∀ u (b : Ioo (-1 : ℝ) 1),
    C.crossLeft (rim u, b) ∈ disc '' closedBall 0 1 ↔ 0 ≤ (b : ℝ)

namespace RimDisc

variable {C} (D : C.RimDisc)

theorem disc_eq {v : ℂ} (h : ‖v‖ ∈ Icc (1 / 2 : ℝ) 1) :
    D.disc v = C.crossLeft (D.rim (circleDir v), halfClamp (1 - ‖v‖)) := by
  conv_lhs => rw [← norm_mul_circleDir v, ← Complex.real_smul]
  exact D.disc_smul _ _ h

theorem mem_rim_of_norm_eq_one {v : ℂ} (h : ‖v‖ = 1) :
    (D.disc v : X) = D.rim (circleDir v) := by
  rw [D.disc_eq ⟨by rw [h]; norm_num, h.le⟩, h, sub_self, halfClamp_zero]
  exact C.crossLeft_zero _

/-- The collar of the disc: the band, bent near the rim along the tube. -/
def collar (q : ℂ × ℝ) : X :=
  if 1 / 2 ≤ ‖q.1‖ then
    C.tube (D.rim (circleDir q.1), halfClamp q.2, halfClamp (shiftHeight (1 - ‖q.1‖) q.2))
  else C.left (D.disc q.1, halfClamp q.2)

theorem collar_of_ge {v : ℂ} (h : 1 / 2 ≤ ‖v‖) (t : ℝ) :
    D.collar (v, t) =
      C.tube (D.rim (circleDir v), halfClamp t, halfClamp (shiftHeight (1 - ‖v‖) t)) := if_pos h

theorem collar_of_le {v : ℂ} (h : ‖v‖ ≤ 3 / 4) (t : ℝ) :
    D.collar (v, t) = C.left (D.disc v, halfClamp t) := by
  by_cases h' : 1 / 2 ≤ ‖v‖
  · rw [D.collar_of_ge h', D.disc_eq ⟨h', h.trans (by norm_num)⟩,
      shiftHeight_of_le (by linarith), C.left_crossLeft]
  · exact if_neg h'

theorem collar_zero {v : ℂ} (h : ‖v‖ ≤ 1) : D.collar (v, 0) = D.disc v := by
  by_cases h' : 1 / 2 ≤ ‖v‖
  · rw [D.collar_of_ge h', shiftHeight_zero_right, halfClamp_zero, D.disc_eq ⟨h', h⟩]
    rfl
  · rw [D.collar_of_le (by linarith [not_le.1 h']), halfClamp_zero, C.left_zero]

theorem collar_mem (q : ℂ × ℝ) : D.collar q ∈ O := by
  unfold collar
  split_ifs
  exacts [C.tube_mem _, C.range_left (mem_range_self _)]

theorem continuousOn_collar : ContinuousOn D.collar (closedBall 0 1 ×ˢ univ) := by
  have hout : IsClosed {q : ℂ × ℝ | 1 / 2 ≤ ‖q.1‖} := isClosed_le continuous_const (by fun_prop)
  have hin : IsClosed {q : ℂ × ℝ | ‖q.1‖ ≤ 3 / 4} := isClosed_le (by fun_prop) continuous_const
  refine ContinuousOn.mono (ContinuousOn.union_of_isClosed (f := D.collar) ?_ ?_
    ((isClosed_closedBall.prod isClosed_univ).inter hout)
    ((isClosed_closedBall.prod isClosed_univ).inter hin)) fun q hq =>
      (le_total (1 / 2) ‖q.1‖).imp (fun h => ⟨hq, h⟩) fun h => ⟨hq, h.trans (by norm_num)⟩
  · refine ContinuousOn.congr (fun q hq => ?_) fun q hq => D.collar_of_ge hq.2 q.2
    have hne : q.1 ≠ 0 := fun h => by
      have h2 : (1 / 2 : ℝ) ≤ ‖q.1‖ := hq.2
      rw [h, norm_zero] at h2
      norm_num at h2
    have hd : ContinuousAt (fun q : ℂ × ℝ => circleDir q.1) q :=
      (continuousAt_circleDir hne).comp continuousAt_fst
    have hs : Continuous fun q : ℂ × ℝ => halfClamp (shiftHeight (1 - ‖q.1‖) q.2) :=
      continuous_halfClamp.comp (by unfold shiftHeight; fun_prop)
    exact (C.isOpenEmbedding_tube.continuous.continuousAt.comp
      ((D.continuous_rim.continuousAt.comp hd).prodMk
        ((continuous_halfClamp.comp continuous_snd).continuousAt.prodMk
          hs.continuousAt))).continuousWithinAt
  · refine ContinuousOn.congr ?_ fun q hq => D.collar_of_le hq.2 q.2
    exact C.isOpenEmbedding_left.continuous.comp_continuousOn
      ((D.isDiscMap.continuousOn.comp continuousOn_fst fun q hq => hq.1.1).prodMk
        (continuous_halfClamp.comp continuous_snd).continuousOn)

theorem injOn_collar_inner : InjOn D.collar {q | ‖q.1‖ ≤ 3 / 4 ∧ |q.2| ≤ 1 / 8} :=
  fun q hq r hr h => by
    rw [← Prod.mk.eta (p := q), ← Prod.mk.eta (p := r), D.collar_of_le hq.1, D.collar_of_le hr.1]
      at h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (C.isOpenEmbedding_left.injective h)
    have h3 := congrArg Subtype.val h2
    simp only [halfClamp_of_abs_le (hq.2.trans (by norm_num : (1 / 8 : ℝ) ≤ 1 / 2)),
      halfClamp_of_abs_le (hr.2.trans (by norm_num : (1 / 8 : ℝ) ≤ 1 / 2))] at h3
    exact Prod.ext (D.isDiscMap.injOn (mem_closedBall_zero_iff.2 (hq.1.trans (by norm_num)))
      (mem_closedBall_zero_iff.2 (hr.1.trans (by norm_num))) h1) h3

/-- The point of the collar at height `t` whose place in the tube is `b`, if `t ≤ b ≤ 1 / 4`. -/
theorem exists_collar_eq_tube (u : Circle) {t b : ℝ} (ht : |t| ≤ 1 / 8) (htb : t ≤ b)
    (hb : b ≤ 1 / 4) : ∃ v : ℂ, ‖v‖ ≤ 1 ∧
      D.collar (v, t) = C.tube (D.rim u, halfClamp t, halfClamp b) := by
  obtain ⟨ht1, ht2⟩ := abs_le.1 ht
  have h4 : 0 < 1 - 4 * t := by linarith
  set s := (b - t) / (1 - 4 * t) with hs
  have hs0 : 0 ≤ s := div_nonneg (by linarith) h4.le
  have hs1 : s ≤ 1 / 4 := by rw [hs, div_le_iff₀ h4]; linarith
  have hn : ‖(1 - s) • (u : ℂ)‖ = 1 - s := by
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (by linarith)]
  refine ⟨(1 - s) • (u : ℂ), hn.trans_le (by linarith), ?_⟩
  rw [D.collar_of_ge (by rw [hn]; linarith), hn, Complex.real_smul, circleDir_mul (by linarith),
    sub_sub_cancel]
  have : shiftHeight s t = b := by
    rw [shiftHeight, max_eq_right (by linarith)]
    have := div_mul_cancel₀ (b - t) h4.ne'
    rw [← hs] at this
    linarith
  rw [this]

/-- Just on the positive side of an inner point of the disc the collar runs along the band. -/
theorem eventually_exists_collar_eq_left {v : ℂ} (hv : ‖v‖ < 1) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ w : ℂ, ‖w‖ ≤ 1 ∧ D.collar (w, t) = C.left (D.disc v, halfClamp t) := by
  rcases le_or_gt ‖v‖ (3 / 4) with h | h
  · exact Eventually.of_forall fun t => ⟨v, hv.le, D.collar_of_le h t⟩
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min (1 - ‖v‖) (1 / 8) from
    lt_min (by linarith) (by norm_num))] with t ht
  obtain ⟨w, hw, he⟩ := D.exists_collar_eq_tube (circleDir v) (t := t) (b := 1 - ‖v‖)
    (abs_le.2 ⟨by linarith [ht.1], (ht.2.trans_le (min_le_right _ _)).le⟩)
    (ht.2.trans_le (min_le_left _ _)).le (by linarith)
  exact ⟨w, hw, by rw [he, D.disc_eq ⟨by linarith, hv.le⟩, C.left_crossLeft]⟩

end RimDisc

/-- Discs in the two sets with a common rim, parametrised alike, of which the first meets the
second set in the rim alone. -/
structure DiscPair where
  /-- The disc in the first set. -/
  fst : C.RimDisc
  /-- The disc in the second set. -/
  snd : C.swap.RimDisc
  rim_eq : ∀ u, (snd.rim u : X) = fst.rim u
  disc_notMem : ∀ v ∈ ball (0 : ℂ) 1, (fst.disc v : X) ∉ T

namespace DiscPair

variable {C} (P : C.DiscPair)

theorem disc_eq_of_norm_eq_one {v : ℂ} (h : ‖v‖ = 1) : (P.fst.disc v : X) = P.snd.disc v := by
  rw [P.fst.mem_rim_of_norm_eq_one h, P.snd.mem_rim_of_norm_eq_one h, P.rim_eq]

/-- The two discs meet only in the rim. -/
theorem eq_of_disc_eq {v w : ℂ} (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (h : (P.fst.disc v : X) = P.snd.disc w) : ‖v‖ = 1 ∧ v = w := by
  have h1 : ‖v‖ = 1 := hv.eq_or_lt.resolve_right fun hlt =>
    P.disc_notMem v (mem_ball_zero_iff.2 hlt) (h ▸ (P.snd.disc w).2.1)
  refine ⟨h1, P.snd.isDiscMap.injOn (mem_closedBall_zero_iff.2 hv)
    (mem_closedBall_zero_iff.2 hw) (Subtype.ext ?_)⟩
  rw [← P.disc_eq_of_norm_eq_one h1, h]

theorem tube_rim (u : Circle) (a b) :
    C.swap.tube (P.snd.rim u, a, b) = C.tube (P.fst.rim u, b, a) :=
  congrArg C.tube (Prod.ext (Subtype.ext (P.rim_eq u)) rfl)

theorem collar_eq_of_norm_eq_one {v : ℂ} (h : ‖v‖ = 1) (t : ℝ) :
    P.fst.collar (v, t) = P.snd.collar (v, t) := by
  rw [P.fst.collar_of_ge (by rw [h]; norm_num), P.snd.collar_of_ge (by rw [h]; norm_num), h,
    sub_self, shiftHeight_zero_left, P.tube_rim]

/-- The bicollar of the sphere of the two discs. -/
def bicollar (q : TwoSphere × ℝ) : X :=
  if 0 ≤ q.1.1 0 then P.fst.collar (spherePlane q.1, q.2)
  else P.snd.collar (spherePlane q.1, q.2)

theorem bicollar_fst {x : TwoSphere} (h : 0 ≤ x.1 0) (t : ℝ) :
    P.bicollar (x, t) = P.fst.collar (spherePlane x, t) := if_pos h

theorem bicollar_snd {x : TwoSphere} (h : x.1 0 ≤ 0) (t : ℝ) :
    P.bicollar (x, t) = P.snd.collar (spherePlane x, t) := by
  rcases h.eq_or_lt with h0 | h0
  · rw [P.bicollar_fst h0.ge, P.collar_eq_of_norm_eq_one ((norm_spherePlane_eq_one_iff x).2 h0)]
  · exact if_neg h0.not_ge

theorem continuous_bicollar : Continuous P.bicollar := by
  have hc : Continuous fun q : TwoSphere × ℝ => q.1.1 0 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp
      (continuous_subtype_val.comp continuous_fst)
  have hm : Continuous fun q : TwoSphere × ℝ => (spherePlane q.1, q.2) :=
    (continuous_spherePlane.comp continuous_fst).prodMk continuous_snd
  have hmaps : ∀ q : TwoSphere × ℝ, (spherePlane q.1, q.2) ∈ closedBall (0 : ℂ) 1 ×ˢ univ :=
    fun q => ⟨mem_closedBall_zero_iff.2 (norm_spherePlane_le _), mem_univ _⟩
  refine continuous_if_le continuous_const hc
    (P.fst.continuousOn_collar.comp_continuous hm hmaps).continuousOn
    (P.snd.continuousOn_collar.comp_continuous hm hmaps).continuousOn fun q h => ?_
  exact P.collar_eq_of_norm_eq_one ((norm_spherePlane_eq_one_iff _).2 h.symm) _

/-- The middle of the bicollar is the union of the two discs. -/
theorem range_bicollar_zero : range (fun x => P.bicollar (x, 0)) =
    (fun v => (P.fst.disc v : X)) '' closedBall 0 1 ∪
      (fun v => (P.snd.disc v : X)) '' closedBall 0 1 := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    simp only
    rcases le_total 0 (x.1 0) with h | h
    · exact .inl ⟨_, mem_closedBall_zero_iff.2 (norm_spherePlane_le x),
        by rw [P.bicollar_fst h, P.fst.collar_zero (norm_spherePlane_le x)]⟩
    · exact .inr ⟨_, mem_closedBall_zero_iff.2 (norm_spherePlane_le x),
        by rw [P.bicollar_snd h, P.snd.collar_zero (norm_spherePlane_le x)]⟩
  · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) <;> rw [mem_closedBall_zero_iff] at hv
    · obtain ⟨x, hx, hx0⟩ := exists_spherePlane_eq hv 1 (.inl rfl)
      exact ⟨x, by
        simp only [P.bicollar_fst (show (0 : ℝ) ≤ x.1 0 by rw [hx0]; positivity), hx,
          P.fst.collar_zero hv]⟩
    · obtain ⟨x, hx, hx0⟩ := exists_spherePlane_eq hv (-1) (.inr rfl)
      exact ⟨x, by
        simp only [P.bicollar_snd (show x.1 0 ≤ 0 by
            rw [hx0]; linarith [Real.sqrt_nonneg (1 - ‖v‖ ^ 2)]), hx, P.snd.collar_zero hv]⟩

theorem injOn_bicollar_zero : InjOn P.bicollar (univ ×ˢ {0}) := by
  rintro ⟨x, t⟩ ⟨-, ht⟩ ⟨y, t'⟩ ⟨-, ht'⟩ h
  simp only [mem_singleton_iff] at ht ht'
  subst ht ht'
  refine Prod.ext ?_ rfl
  have hx := norm_spherePlane_le x
  have hy := norm_spherePlane_le y
  rcases le_total 0 (x.1 0) with h1 | h1 <;> rcases le_total 0 (y.1 0) with h2 | h2
  · rw [P.bicollar_fst h1, P.bicollar_fst h2, P.fst.collar_zero hx, P.fst.collar_zero hy] at h
    exact spherePlane_injective (P.fst.isDiscMap.injOn (mem_closedBall_zero_iff.2 hx)
      (mem_closedBall_zero_iff.2 hy) (Subtype.ext h)) (mul_nonneg h1 h2)
  · rw [P.bicollar_fst h1, P.bicollar_snd h2, P.fst.collar_zero hx, P.snd.collar_zero hy] at h
    obtain ⟨hn, he⟩ := P.eq_of_disc_eq hx hy h
    refine spherePlane_injective he ?_
    rw [(norm_spherePlane_eq_one_iff x).1 hn, zero_mul]
  · rw [P.bicollar_snd h1, P.bicollar_fst h2, P.snd.collar_zero hx, P.fst.collar_zero hy] at h
    obtain ⟨hn, he⟩ := P.eq_of_disc_eq hy hx h.symm
    refine spherePlane_injective he.symm ?_
    rw [(norm_spherePlane_eq_one_iff y).1 hn, mul_zero]
  · rw [P.bicollar_snd h1, P.bicollar_snd h2, P.snd.collar_zero hx, P.snd.collar_zero hy] at h
    exact spherePlane_injective (P.snd.isDiscMap.injOn (mem_closedBall_zero_iff.2 hx)
      (mem_closedBall_zero_iff.2 hy) (Subtype.ext h)) (mul_nonneg_of_nonpos_of_nonpos h1 h2)

/-- Near the rim the bicollar is injective. -/
theorem injOn_bicollar_band :
    InjOn P.bicollar {q | 1 / 2 < ‖spherePlane q.1‖ ∧ |q.2| ≤ 1 / 8} := by
  -- on either half the place in the tube determines height and norm
  have hcore : ∀ (v w : ℂ) (t t' : ℝ) (a b a' b' : Ioo (-1 : ℝ) 1), (1 / 2 < ‖v‖ ∧ ‖v‖ ≤ 1) →
      (1 / 2 < ‖w‖ ∧ ‖w‖ ≤ 1) →
      C.tube (P.fst.rim (circleDir v), a, b) = C.tube (P.fst.rim (circleDir w), a', b') →
      ((a : ℝ) = a' ∧ (b : ℝ) = b') ∧ (t = t' → ‖v‖ = ‖w‖ → v = w) := by
    intro v w t t' a b a' b' _ _ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (C.isOpenEmbedding_tube.injective h)
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h2
    refine ⟨⟨congrArg Subtype.val h2, congrArg Subtype.val h3⟩, fun _ hn => ?_⟩
    rw [← norm_mul_circleDir v, ← norm_mul_circleDir w, P.fst.injective_rim h1, hn]
  rintro ⟨x, t⟩ ⟨hx1, ht⟩ ⟨y, t'⟩ ⟨hy1, ht'⟩ h
  simp only at hx1 hy1 ht ht'
  have hx := norm_spherePlane_le x
  have hy := norm_spherePlane_le y
  set s := 1 - ‖spherePlane x‖ with hs
  set s' := 1 - ‖spherePlane y‖ with hs'
  have hts : (halfClamp t : ℝ) = t := halfClamp_of_abs_le (ht.trans (by norm_num))
  have hts' : (halfClamp t' : ℝ) = t' := halfClamp_of_abs_le (ht'.trans (by norm_num))
  have hσ : (halfClamp (shiftHeight s t) : ℝ) = shiftHeight s t :=
    halfClamp_of_abs_le (abs_shiftHeight_le (by linarith) (by linarith) ht)
  have hσ' : (halfClamp (shiftHeight s' t') : ℝ) = shiftHeight s' t' :=
    halfClamp_of_abs_le (abs_shiftHeight_le (by linarith) (by linarith) ht')
  have e1 : ∀ (u : ℝ) (v : ℂ), 1 / 2 < ‖v‖ → P.snd.collar (v, u) =
      C.tube (P.fst.rim (circleDir v), halfClamp (shiftHeight (1 - ‖v‖) u), halfClamp u) :=
    fun u v hv => by rw [P.snd.collar_of_ge hv.le, P.tube_rim]
  have hle := le_shiftHeight (show 0 ≤ s by linarith) ht
  have hle' := le_shiftHeight (show 0 ≤ s' by linarith) ht'
  rcases le_total 0 (x.1 0) with g1 | g1 <;> rcases le_total 0 (y.1 0) with g2 | g2
  · rw [P.bicollar_fst g1, P.bicollar_fst g2, P.fst.collar_of_ge hx1.le,
      P.fst.collar_of_ge hy1.le] at h
    obtain ⟨⟨h1, h2⟩, he⟩ := hcore _ _ t t' _ _ _ _ ⟨hx1, hx⟩ ⟨hy1, hy⟩ h
    rw [hts, hts'] at h1
    rw [hσ, hσ', ← h1] at h2
    have := (strictMono_shiftHeight ht).injective h2
    exact Prod.ext (spherePlane_injective (he h1 (by linarith)) (mul_nonneg g1 g2)) h1
  · rw [P.bicollar_fst g1, P.bicollar_snd g2, P.fst.collar_of_ge hx1.le, e1 _ _ hy1] at h
    obtain ⟨⟨h1, h2⟩, he⟩ := hcore _ _ t t' _ _ _ _ ⟨hx1, hx⟩ ⟨hy1, hy⟩ h
    rw [hts, hσ'] at h1
    rw [hσ, hts'] at h2
    have htt : t = t' := le_antisymm (hle.trans h2.le) (hle'.trans h1.ge)
    subst htt
    have hs0 : s = 0 :=
      (strictMono_shiftHeight ht).injective (h2.trans (shiftHeight_zero_left t).symm)
    have hs0' : s' = 0 :=
      (strictMono_shiftHeight ht).injective (h1.symm.trans (shiftHeight_zero_left t).symm)
    refine Prod.ext (spherePlane_injective (he rfl (by linarith)) ?_) rfl
    rw [(norm_spherePlane_eq_one_iff x).1 (by linarith), zero_mul]
  · rw [P.bicollar_snd g1, P.bicollar_fst g2, e1 _ _ hx1, P.fst.collar_of_ge hy1.le] at h
    obtain ⟨⟨h1, h2⟩, he⟩ := hcore _ _ t t' _ _ _ _ ⟨hx1, hx⟩ ⟨hy1, hy⟩ h
    rw [hσ, hts'] at h1
    rw [hts, hσ'] at h2
    have htt : t = t' := le_antisymm (hle.trans h1.le) (hle'.trans h2.ge)
    subst htt
    have hs0 : s = 0 :=
      (strictMono_shiftHeight ht).injective (h1.trans (shiftHeight_zero_left t).symm)
    have hs0' : s' = 0 :=
      (strictMono_shiftHeight ht).injective (h2.symm.trans (shiftHeight_zero_left t).symm)
    refine Prod.ext (spherePlane_injective (he rfl (by linarith)) ?_) rfl
    rw [(norm_spherePlane_eq_one_iff x).1 (by linarith), zero_mul]
  · rw [P.bicollar_snd g1, P.bicollar_snd g2, e1 _ _ hx1, e1 _ _ hy1] at h
    obtain ⟨⟨h1, h2⟩, he⟩ := hcore _ _ t t' _ _ _ _ ⟨hx1, hx⟩ ⟨hy1, hy⟩ h
    rw [hts, hts'] at h2
    rw [hσ, hσ', ← h2] at h1
    have := (strictMono_shiftHeight ht).injective h1
    exact Prod.ext (spherePlane_injective (he h2 (by linarith))
      (mul_nonneg_of_nonpos_of_nonpos g1 g2)) h2

/-- The bicollar is an open embedding of a thin neighbourhood of the sphere, into any open set
round the two discs. -/
theorem exists_bicollar [T2Space X] (hX : HasSpaceChartsOn O) {U : Set X} (hU : IsOpen U)
    (hU₀ : ∀ v ∈ closedBall (0 : ℂ) 1, (P.fst.disc v : X) ∈ U ∧ (P.snd.disc v : X) ∈ U) :
    ∃ δ > 0, δ ≤ 1 / 8 ∧ InjOn P.bicollar (univ ×ˢ Ioo (-δ) δ) ∧
      MapsTo P.bicollar (univ ×ˢ Ioo (-δ) δ) U ∧
      IsOpen (P.bicollar '' univ ×ˢ Ioo (-δ) δ) := by
  have hc := P.continuous_bicollar
  have h8 : IsOpen {q : TwoSphere × ℝ | |q.2| < 1 / 8} := isOpen_lt (by fun_prop) continuous_const
  have hp : Continuous fun q : TwoSphere × ℝ => ‖spherePlane q.1‖ :=
    (continuous_spherePlane.comp continuous_fst).norm
  have h0 : Continuous fun q : TwoSphere × ℝ => q.1.1 0 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp
      (continuous_subtype_val.comp continuous_fst)
  have hK : IsCompact ((univ : Set TwoSphere) ×ˢ ({0} : Set ℝ)) :=
    isCompact_univ.prod isCompact_singleton
  obtain ⟨V, hV, hVi⟩ : ∃ V ∈ 𝓝ˢ ((univ : Set TwoSphere) ×ˢ ({0} : Set ℝ)),
      InjOn P.bicollar V := by
    refine InjOn.exists_mem_nhdsSet P.injOn_bicollar_zero hK (fun q _ => hc.continuousAt) ?_
    rintro ⟨x, t⟩ hq
    obtain rfl : t = 0 := hq.2
    by_cases hband : 1 / 2 < ‖spherePlane x‖
    · have hmem : (x, (0 : ℝ)) ∈ {q : TwoSphere × ℝ | 1 / 2 < ‖spherePlane q.1‖} ∩
          {q | |q.2| < 1 / 8} := ⟨hband, by simp⟩
      refine ⟨_, ((isOpen_lt continuous_const hp).inter h8).mem_nhds hmem, ?_⟩
      refine P.injOn_bicollar_band.mono ?_
      exact fun q hq => ⟨hq.1, hq.2.le⟩
    have hn : ‖spherePlane x‖ < 3 / 4 := by linarith [not_lt.1 hband]
    have hne : x.1 0 ≠ 0 := fun e => by
      rw [(norm_spherePlane_eq_one_iff x).2 e] at hn
      norm_num at hn
    rcases hne.lt_or_gt with hx | hx
    · refine ⟨_, (((isOpen_lt h0 continuous_const).inter
        (isOpen_lt hp continuous_const)).inter h8).mem_nhds ⟨⟨hx, hn⟩, by simp⟩, ?_⟩
      rintro ⟨a, s⟩ ⟨⟨ha, ha'⟩, hs⟩ ⟨b, s'⟩ ⟨⟨hb, hb'⟩, hs'⟩ h
      simp only [mem_ofPred_eq] at ha ha' hs hb hb' hs'
      rw [P.bicollar_snd ha.le, P.bicollar_snd hb.le] at h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1
        (P.snd.injOn_collar_inner ⟨ha'.le, hs.le⟩ ⟨hb'.le, hs'.le⟩ h)
      exact Prod.ext (spherePlane_injective h1
        (mul_nonneg_of_nonpos_of_nonpos ha.le hb.le)) h2
    · refine ⟨_, (((isOpen_lt continuous_const h0).inter
        (isOpen_lt hp continuous_const)).inter h8).mem_nhds ⟨⟨hx, hn⟩, by simp⟩, ?_⟩
      rintro ⟨a, s⟩ ⟨⟨ha, ha'⟩, hs⟩ ⟨b, s'⟩ ⟨⟨hb, hb'⟩, hs'⟩ h
      simp only [mem_ofPred_eq] at ha ha' hs hb hb' hs'
      rw [P.bicollar_fst ha.le, P.bicollar_fst hb.le] at h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1
        (P.fst.injOn_collar_inner ⟨ha'.le, hs.le⟩ ⟨hb'.le, hs'.le⟩ h)
      exact Prod.ext (spherePlane_injective h1 (mul_nonneg ha.le hb.le)) h2
  obtain ⟨W, hWo, hKW, hWV⟩ := mem_nhdsSet_iff_exists.1 hV
  have hU' : (univ : Set TwoSphere) ×ˢ ({0} : Set ℝ) ⊆ P.bicollar ⁻¹' U := by
    rintro ⟨x, t⟩ ⟨-, rfl : t = 0⟩
    rcases P.range_bicollar_zero.le (mem_range_self x) with ⟨v, hv, e⟩ | ⟨v, hv, e⟩
    · show P.bicollar (x, 0) ∈ U
      rw [← e]
      exact (hU₀ v hv).1
    · show P.bicollar (x, 0) ∈ U
      rw [← e]
      exact (hU₀ v hv).2
  obtain ⟨A, B, -, hB, hA', hB', hAB⟩ := generalized_tube_lemma isCompact_univ
    (isCompact_singleton (x := (0 : ℝ))) (hWo.inter (hU.preimage hc)) (subset_inter hKW hU')
  obtain ⟨δ₀, hδ₀, hδB⟩ := Metric.isOpen_iff.1 hB 0 (hB' rfl)
  set δ := min δ₀ (1 / 8) with hδ
  have hsub : (univ : Set TwoSphere) ×ˢ Ioo (-δ) δ ⊆ W ∩ P.bicollar ⁻¹' U := fun q hq =>
    hAB ⟨hA' (mem_univ _), hδB (mem_ball_zero_iff.2 ((abs_lt.2 hq.2).trans_le (min_le_left _ _)))⟩
  have hinj : InjOn P.bicollar (univ ×ˢ Ioo (-δ) δ) :=
    hVi.mono fun q hq => hWV (hsub hq).1
  refine ⟨δ, lt_min hδ₀ (by norm_num), min_le_right _ _, hinj, fun q hq => (hsub hq).2, ?_⟩
  refine isOpen_image_of_spaceCharts
    (fun q _ => hasSpaceChartsOn_prod_real hasPlaneCharts_sphere q (mem_univ q)) hX
    (isOpen_univ.prod isOpen_Ioo) hc.continuousOn hinj fun q _ => ?_
  show P.bicollar q ∈ O
  unfold bicollar
  split_ifs
  exacts [P.fst.collar_mem _, P.snd.collar_mem _]

end DiscPair

end Crossing

end Canon

end
