import Canon.Other.Proofs.FactorizationHomology.PunctureInterval
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PunctureKernel.DiscGerm
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PunctureKernel.Transport

/-!
# Lassos round a centre

Let a point `y` go once round a small circle about the centre `c` of the disc `i` of a family,
inside the disc of radius `2δ` about `c` which the other discs avoid. Moving `y` to the centre `x`
turns this loop into the loop of the disc `i` round `x`. Freely homotopically the other discs stop,
the disc `i` becomes round, and the circle grows to that of the marked disc while the other discs
are pushed off, so the loop is the renumbered puncture loop.

## Main results

* `Canon.PunctureKernel.IsLasso.pathImage_lasso`:
  a functor killing the puncture loops kills the lassos.
-/

open CategoryTheory Set Metric Topology Filter
open scoped unitInterval Real

noncomputable section

namespace Canon.PunctureKernel

universe v w u

open FibreDescent

/-- The permutation sending `i` to the first number and keeping the order of the others. -/
def toFirst {r : ℕ} (i : Fin (r + 1)) : Equiv.Perm (Fin (r + 1)) :=
  (finSuccEquiv' i).trans (finSuccEquiv' 0).symm

theorem toFirst_self {r : ℕ} (i : Fin (r + 1)) : toFirst i i = 0 := by
  simp [toFirst]

theorem toFirst_succAbove {r : ℕ} (i : Fin (r + 1)) (j : Fin r) :
    toFirst i (i.succAbove j) = j.succ := by
  simp [toFirst]

theorem toFirst_symm_succ {r : ℕ} (i : Fin (r + 1)) (j : Fin r) :
    (toFirst i).symm j.succ = i.succAbove j := by
  rw [Equiv.symm_apply_eq, toFirst_succAbove]

/-- The unit circle, as the space of directions. -/
abbrev Dir : Type := sphere (0 : ℂ) 1

/-- The direction east. -/
def east : Dir := ⟨1, by simp⟩

/-- Once round the circle, anticlockwise. -/
def dirLoop : Path east east where
  toFun t := ⟨Complex.exp ((2 * π * (t : ℝ) : ℝ) * Complex.I),
    mem_sphere_zero_iff_norm.2 (Complex.norm_exp_ofReal_mul_I _)⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (by simp [east])
  target' := Subtype.ext (by simp [east, Complex.exp_two_pi_mul_I])

theorem isPlaneOrientationPreservingAt_add_const {f : ℂ → ℂ} {p : ℂ} (a : ℂ)
    (hc : ContinuousAt f p) (hf : IsPlaneOrientationPreservingAt f p) :
    IsPlaneOrientationPreservingAt (fun z => f z + a) p :=
  (((SurfaceOrientation.isPositiveAt_plane (f := fun v : ℂ => v + a) (by fun_prop)
    ((isPlaneOrientationPreservingAt_affine one_ne_zero a _).congr
      (.of_forall fun v => by simp))).comp hf hc univ_mem (by fun_prop)
        (add_left_injective a).injOn).preserves)

variable {S : Type u} [TopologicalSpace S] [T2Space S] {o : SurfaceOrientation S}
  {d : DiscEmbeddings o 1} {r : ℕ}

section Ring

variable {B : Type*} [TopologicalSpace B]

variable (d) in
/-- Discs off the centre given continuously in the coordinates of `d`. -/
def coordDiscs (f : B → ℂ → ℂ)
    (hc : ContinuousOn (fun q : B × ℂ => f q.1 q.2) (univ ×ˢ ball 0 1))
    (hm : ∀ b, ∀ z ∈ ball (0 : ℂ) 1, f b z ∈ ball (0 : ℂ) 1 ∧ f b z ≠ 0)
    (hi : ∀ b, InjOn (f b) (ball 0 1))
    (hp : ∀ b, ∀ z ∈ ball (0 : ℂ) 1, IsPlaneOrientationPreservingAt (f b) z) :
    C(B, Punctured d 1) where
  toFun b := d.planeDiscs (fun _ => f b)
    (fun _ => hc.comp (Continuous.prodMk_right b).continuousOn fun _ hz => ⟨mem_univ _, hz⟩)
    (fun _ z hz => hm b z hz)
    (fun i j _ hz _ hw h => ⟨Subsingleton.elim i j, hi b hz hw h⟩) fun _ => hp b
  continuous_toFun := DiscEmbeddings.continuous_of_discs fun _ => Continuous.subtype_mk
    (d.continuousOn_coord_symm.comp_continuous
      (hc.comp_continuous (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
        fun q => ⟨mem_univ _, q.2.2⟩) fun q => (hm q.1 _ q.2.2).1) _

variable (d) in
/-- A disc in the place `i` of a family avoiding it. -/
def insertDisc (i : Fin (r + 1)) (a : C(B, Punctured d 1)) (T : C(B, Punctured d r))
    (h : ∀ b j z w, (a b).1 (0, z) ≠ (T b).1 (j, w)) : C(B, Punctured d (r + 1)) :=
  (DiscConfiguration.relabel (toFirst i)).precomp.comp
    ⟨fun b => DiscEmbeddings.beside (a b) (T b) (h b),
      DiscEmbeddings.continuous_beside a.continuous T.continuous h⟩

theorem insertDisc_self (i : Fin (r + 1)) (a : C(B, Punctured d 1)) (T : C(B, Punctured d r))
    (h : ∀ b j z w, (a b).1 (0, z) ≠ (T b).1 (j, w)) (b : B) (z : PlaneDisc) :
    (insertDisc d i a T h b).1 (i, z) = (a b).1 (0, z) := by
  show (DiscEmbeddings.beside (a b) (T b) (h b)).1 ((DiscConfiguration.relabel _).toFun (i, z)) = _
  rw [show (DiscConfiguration.relabel (toFirst i)).toFun (i, z) = (0, z) from
    Prod.ext (toFirst_self i) (Subtype.ext (by simp [DiscConfiguration.relabel,
      DiscConfiguration.toFun]))]
  rfl

theorem insertDisc_succAbove (i : Fin (r + 1)) (a : C(B, Punctured d 1))
    (T : C(B, Punctured d r)) (h : ∀ b j z w, (a b).1 (0, z) ≠ (T b).1 (j, w)) (b : B) (j : Fin r)
    (z : PlaneDisc) :
    (insertDisc d i a T h b).1 (i.succAbove j, z) = (T b).1 (j, z) := by
  show (DiscEmbeddings.beside (a b) (T b) (h b)).1 ((DiscConfiguration.relabel _).toFun (_, z)) = _
  rw [show (DiscConfiguration.relabel (toFirst i)).toFun (i.succAbove j, z) = (j.succ, z) from
    Prod.ext (toFirst_succAbove i j) (Subtype.ext (by simp [DiscConfiguration.relabel,
      DiscConfiguration.toFun]))]
  rfl

end Ring

/-- All discs of a family but the disc `i`. -/
def omitDisc (i : Fin (r + 1)) (e : DiscEmbeddings o (r + 1)) : DiscEmbeddings o r :=
  (DiscConfiguration.drop r).precomp ((DiscConfiguration.relabel (toFirst i).symm).precomp e)

omit [T2Space S] in
theorem slot_omitDisc (i : Fin (r + 1)) (e : DiscEmbeddings o (r + 1)) (j : Fin r) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : slot (omitDisc i e) j z = slot e (i.succAbove j) z := by
  rw [slot_of_mem _ j hz, slot_of_mem _ _ hz]
  exact congrArg e.1 (Prod.ext (toFirst_symm_succ i j) (Subtype.ext (by
    simp [DiscConfiguration.toFun, DiscConfiguration.drop, DiscConfiguration.relabel])))

variable (d) in
/-- The data of a lasso: the disc `i`, shrunk by `ρ`, is within `δ / 2` of its centre `c` in the
coordinates of `d`, and the others are not within `2 * δ` of it. -/
structure IsLasso (e : DiscEmbeddings o (r + 1)) (i : Fin (r + 1)) (c : ℂ) (δ ρ : ℝ) : Prop where
  pos : 0 < δ
  factor : ρ ∈ Ioo (0 : ℝ) 1
  small : ‖c‖ + 2 * δ < 1 / 8
  inner : ∀ z ∈ closedBall (0 : ℂ) ρ, slot e i z ∈ d.coord.symm '' ball c (δ / 2)
  outer : ∀ j ≠ i, ∀ z ∈ closedBall (0 : ℂ) ρ, slot e j z ∉ d.coord.symm '' closedBall c (2 * δ)

variable (d) in
/-- The shrunk disc `i` in coordinates centred at `c`. -/
def germ (e : DiscEmbeddings o (r + 1)) (i : Fin (r + 1)) (c : ℂ) (ρ : ℝ) (z : ℂ) : ℂ :=
  d.coord (slot e i (ρ * z)) + -c

namespace IsLasso

variable {e : DiscEmbeddings o (r + 1)} {i : Fin (r + 1)} {c : ℂ} {δ ρ : ℝ}
  (h : IsLasso d e i c δ ρ)

include h

omit [T2Space S] in
theorem mul_mem {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    (ρ : ℂ) * z ∈ closedBall (0 : ℂ) ρ ∧ (ρ : ℂ) * z ∈ ball (0 : ℂ) 1 := by
  have h1 : ‖(ρ : ℂ) * z‖ ≤ ρ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h.factor.1.le]
    exact mul_le_of_le_one_right h.factor.1.le (mem_closedBall_zero_iff.1 hz)
  exact ⟨mem_closedBall_zero_iff.2 h1, mem_ball_zero_iff.2 (h1.trans_lt h.factor.2)⟩

omit [T2Space S] in
theorem slot_eq {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    slot e i (ρ * z) ∈ d.coord.source ∧
      d.coord.symm (c + germ d e i c ρ z) = slot e i (ρ * z) ∧
      germ d e i c ρ z ∈ ball (0 : ℂ) (δ / 2) := by
  obtain ⟨v, hv, he⟩ := h.inner _ (h.mul_mem hz).1
  have hv1 : v ∈ d.coord.target := by
    rw [d.coord_target, mem_ball_zero_iff]
    have := norm_le_norm_add_norm_sub' v c
    have := mem_ball_iff_norm.1 hv
    linarith [h.small, h.pos]
  have e' : germ d e i c ρ z = v + -c := by rw [germ, ← he, d.coord.right_inv hv1]
  refine ⟨he ▸ d.coord.map_target hv1, ?_, ?_⟩
  · rw [e', show c + (v + -c) = v by ring, he]
  · rw [e', mem_ball_zero_iff, ← sub_eq_add_neg]
    exact mem_ball_iff_norm.1 hv

omit [T2Space S] in
theorem continuousOn_germ : ContinuousOn (germ d e i c ρ) (closedBall 0 1) :=
  (d.coord.continuousOn.comp ((continuousOn_slot (o := o) i).comp
    (f := fun z : ℂ => (e, (ρ : ℂ) * z)) (by fun_prop) fun _ hz => ⟨mem_univ _, (h.mul_mem hz).2⟩)
      fun _ hz => (h.slot_eq hz).1).add continuousOn_const

omit [T2Space S] in
theorem injOn_germ : InjOn (germ d e i c ρ) (closedBall 0 1) := fun _ hv _ hw hvw =>
  mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h.factor.1.ne')
    (eq_of_slot_eq e (h.mul_mem hv).2 (h.mul_mem hw).2
      ((h.slot_eq hv).2.1.symm.trans ((congrArg (fun u => d.coord.symm (c + u)) hvw).trans
        (h.slot_eq hw).2.1))).2

omit [T2Space S] in
theorem preserving_germ {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    IsPlaneOrientationPreservingAt (germ d e i c ρ) z := by
  have hz' := ball_subset_closedBall hz
  have hb := (h.mul_mem hz').2
  have hsl : ContinuousOn (slot e i) (ball 0 1) :=
    (continuousOn_slot (o := o) i).comp (f := fun w : ℂ => (e, w)) (by fun_prop)
      fun _ hw => ⟨mem_univ _, hw⟩
  have hpos : o.IsPositiveAt (fun v => slot e i (ρ * v)) z :=
    (e.2.2 i _ hb).comp
      ((isPlaneOrientationPreservingAt_affine (Complex.ofReal_ne_zero.2 h.factor.1.ne') 0 z).congr
        (.of_forall fun v => by simp)) (by fun_prop) (isOpen_ball.mem_nhds hb) hsl
      fun _ hv _ hw hvw => (eq_of_slot_eq e hv hw hvw).2
  exact isPlaneOrientationPreservingAt_add_const _
    ((d.coord.continuousAt (h.slot_eq hz').1).comp (f := fun v => slot e i (ρ * v)) hpos.2.1)
    (SurfaceOrientation.isPlaneOrientationPreservingAt_chart_comp
      (d.isPositiveAt_coord_symm (d.coord_mem_ball (h.slot_eq hz').1)) hpos (h.slot_eq hz').1)

omit [T2Space S] in
/-- A point off the disc of radius `2δ` about `c`, translated by some `-y` near `c`, is off the
points that this translation gives to that disc. -/
theorem translate_ne {u : S} (hu : u ∉ d.coord.symm '' closedBall c (2 * δ)) {y v : ℂ}
    (hy : ‖y - c‖ ≤ δ) (hv : ‖v + y - c‖ ≤ 2 * δ) : d.translate y u ≠ d.coord.symm v := by
  intro he
  have h1 := norm_le_norm_add_norm_sub' y c
  have h2 := norm_le_norm_add_norm_sub' (v + y) c
  have hs := h.small
  have hp := h.pos
  have hy2 : ‖y‖ < 1 / 2 := by linarith
  have hvy : v + y ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (by linarith)
  have e' : d.translate y (d.coord.symm (v + y)) = d.coord.symm v := by
    rw [d.translate_coord_symm y hvy, planeTranslation_of_le y (by linarith), add_sub_cancel_right]
  exact hu ⟨v + y, mem_closedBall_iff_norm.2 hv,
    (d.injective_translate hy2 (he.trans e'.symm)).symm⟩

omit [T2Space S] in
theorem norm_lt {y : ℂ} (hy : y ∈ closedBall c δ) : ‖y‖ < 1 / 2 := by
  have h1 := norm_le_norm_add_norm_sub' y c
  have := mem_closedBall_iff_norm.1 hy
  linarith [h.small, h.pos]

/-- The other discs, moved by translations near `c`. -/
def others : C(closedBall c δ, Punctured d r) :=
  DiscEmbeddings.intoOpen _
    ⟨fun y => moved d y.1 (h.norm_lt y.2) ρ ⟨h.factor.1, h.factor.2.le⟩ (omitDisc i e),
      continuous_moved continuous_subtype_val _ continuous_const _ continuous_const⟩
    fun y p hp => by
      obtain ⟨j, z⟩ := p
      have hz := h.mul_mem (ball_subset_closedBall z.2)
      refine h.translate_ne (h.outer _ (i.succAbove_ne j) _ hz.1) (v := 0)
        (mem_closedBall_iff_norm.1 y.2)
        (by rw [zero_add]; linarith [mem_closedBall_iff_norm.1 y.2, h.pos]) ?_
      have h0 : d.coord.symm 0 = d.centrePoint := by
        rw [← d.coord_centrePoint, d.coord.left_inv d.centrePoint_mem]
      rw [← slot_omitDisc i e j hz.2]
      exact ((moved_apply y.1 (h.norm_lt y.2) ρ ⟨h.factor.1, h.factor.2.le⟩ (omitDisc i e) j
        z).symm.trans hp).trans h0.symm

theorem others_apply (y : closedBall c δ) (j : Fin r) (z : PlaneDisc) :
    ((h.others y).1 (j, z) : S) = d.translate y (slot e (i.succAbove j) (ρ * z)) := by
  rw [← slot_omitDisc i e j (h.mul_mem (ball_subset_closedBall z.2)).2]
  exact moved_apply y.1 (h.norm_lt y.2) ρ ⟨h.factor.1, h.factor.2.le⟩ (omitDisc i e) j z

theorem others_ne (y : closedBall c δ) (j : Fin r) (z : PlaneDisc) {v : ℂ}
    (hv : ‖v + y - c‖ ≤ 2 * δ) : ((h.others y).1 (j, z) : S) ≠ d.coord.symm v := by
  rw [h.others_apply]
  exact h.translate_ne (h.outer _ (i.succAbove_ne j) _ (h.mul_mem (ball_subset_closedBall z.2)).1)
    (mem_closedBall_iff_norm.1 y.2) hv

omit [T2Space S] in
theorem sub_mem_ball {ω : Dir} {v : ℂ} (hv : v ∈ ball (0 : ℂ) (δ / 2)) :
    v + -(δ * ω.1) ∈ ball (0 : ℂ) 1 ∧ v + -(δ * ω.1) ≠ 0 := by
  have hn : ‖-((δ : ℂ) * ω.1)‖ = δ := by
    rw [norm_neg, norm_mul, mem_sphere_zero_iff_norm.1 ω.2, mul_one, Complex.norm_real,
      Real.norm_of_nonneg h.pos.le]
  have h1 := norm_add_le v (-((δ : ℂ) * ω.1))
  have h2 := mem_ball_zero_iff.1 hv
  refine ⟨mem_ball_zero_iff.2 ?_, fun h0 => ?_⟩
  · linarith [h.small, norm_nonneg c]
  · have h3 := eq_neg_of_add_eq_zero_left h0
    rw [h3, norm_neg, hn] at h2
    linarith [h.pos]

/-- The point of the circle used at a stage of stopping the other discs. -/
def stagePoint : C(I × Dir, closedBall c δ) :=
  ⟨fun b => ⟨c + (((1 - (b.1 : ℝ)) * δ : ℝ) : ℂ) * b.2.1, by
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        mem_sphere_zero_iff_norm.1 b.2.2, mul_one,
        Real.norm_of_nonneg (mul_nonneg (sub_nonneg.2 b.1.2.2) h.pos.le)]
      exact mul_le_of_le_one_left h.pos.le (by linarith [b.1.2.1])⟩, by fun_prop⟩

/-- The disc `i` at a stage of a family of germs, going round the centre. -/
def roundDisc (G : I → ℂ → ℂ)
    (hc : ContinuousOn (fun q : I × ℂ => G q.1 q.2) (univ ×ˢ ball 0 1))
    (hi : ∀ t, InjOn (G t) (ball 0 1))
    (hp : ∀ t, ∀ z ∈ ball (0 : ℂ) 1, IsPlaneOrientationPreservingAt (G t) z)
    (hm : ∀ t, MapsTo (G t) (ball 0 1) (ball 0 (δ / 2))) : C(I × Dir, Punctured d 1) :=
  coordDiscs d (fun b z => G b.1 z + -(δ * b.2.1))
    ((hc.comp (f := fun q : (I × Dir) × ℂ => (q.1.1, q.2)) (by fun_prop)
      fun q hq => ⟨mem_univ _, hq.2⟩).add (by fun_prop))
    (fun b z hz => h.sub_mem_ball (hm b.1 hz))
    (fun b _ hv _ hw hvw => hi b.1 hv hw (add_right_cancel hvw))
    fun b z hz => isPlaneOrientationPreservingAt_add_const _
      ((hc.comp (Continuous.prodMk_right b.1).continuousOn fun _ hw =>
        ⟨mem_univ _, hw⟩).continuousAt
        (isOpen_ball.mem_nhds hz)) (hp b.1 z hz)

theorem roundDisc_ne (G : I → ℂ → ℂ) (hc hi hp hm) (b : I × Dir) (y : closedBall c δ)
    (hy : ‖(y : ℂ) - c - δ * b.2.1‖ ≤ δ) (j : Fin r) (z w : PlaneDisc) :
    (h.roundDisc G hc hi hp hm b).1 (0, z) ≠ (h.others y).1 (j, w) := fun he => by
  have h1 := mem_ball_zero_iff.1 (hm b.1 z.2)
  refine h.others_ne y j w ?_ (congrArg Subtype.val he).symm
  rw [show G b.1 z + -(δ * b.2.1) + y - c = G b.1 z + ((y : ℂ) - c - δ * b.2.1) by ring]
  linarith [norm_add_le (G b.1 z) ((y : ℂ) - c - δ * b.2.1), h.pos]

/-- The factor of the straightened disc while the circle grows. -/
def growDisc {l : ℝ} (hl : 0 < l) (hl' : l < δ / 2) : C(I × Dir, Punctured d 1) :=
  coordDiscs d (fun b z => -((((1 - (b.1 : ℝ)) * δ + b.1 / 4 : ℝ) : ℂ) * b.2.1) +
      (((1 - (b.1 : ℝ)) * l + b.1 / 8 : ℝ) : ℂ) * z) (by fun_prop)
    (fun b z hz => by
      have hb : 0 < (1 - (b.1 : ℝ)) * (δ - l) + b.1 / 8 := by
        rcases b.1.2.1.eq_or_lt with h0 | h0
        · rw [← h0]; linarith [h.pos]
        · nlinarith [b.1.2.2, h.pos]
      have hA : 0 ≤ (1 - (b.1 : ℝ)) * δ + b.1 / 4 := by nlinarith [b.1.2.1, b.1.2.2, h.pos]
      have hB : 0 ≤ (1 - (b.1 : ℝ)) * l + b.1 / 8 := by nlinarith [b.1.2.1, b.1.2.2]
      have hn : ‖-((((1 - (b.1 : ℝ)) * δ + b.1 / 4 : ℝ) : ℂ) * b.2.1)‖ =
          (1 - (b.1 : ℝ)) * δ + b.1 / 4 := by
        rw [norm_neg, norm_mul, Complex.norm_real, mem_sphere_zero_iff_norm.1 b.2.2, mul_one,
          Real.norm_of_nonneg hA]
      have hz' : ‖(((1 - (b.1 : ℝ)) * l + b.1 / 8 : ℝ) : ℂ) * z‖ ≤
          (1 - (b.1 : ℝ)) * l + b.1 / 8 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hB]
        exact mul_le_of_le_one_right hB (mem_ball_zero_iff.1 hz).le
      refine ⟨mem_ball_zero_iff.2 ((norm_add_le _ _).trans_lt ?_), fun h0 => ?_⟩
      · rw [hn]
        nlinarith [b.1.2.1, b.1.2.2, h.small, norm_nonneg c, h.pos]
      · rw [eq_neg_of_add_eq_zero_left h0, norm_neg] at hn
        nlinarith)
    (fun b v _ w _ hvw => by
      have hb : (((1 - (b.1 : ℝ)) * l + b.1 / 8 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by
        rcases b.1.2.1.eq_or_lt with h0 | h0
        · rw [← h0]; linarith
        · nlinarith [b.1.2.2])
      exact mul_left_cancel₀ hb (add_left_cancel hvw))
    fun b z _ => (isPlaneOrientationPreservingAt_affine (Complex.ofReal_ne_zero.2 (by
        rcases b.1.2.1.eq_or_lt with h0 | h0
        · rw [← h0]; linarith
        · nlinarith [b.1.2.2])) _ z).congr (.of_forall fun v => add_comm _ _)

/-- The other discs, stopped at `c` and pushed off the growing disc. -/
def pushedOthers : C(I × Dir, Punctured d r) :=
  ⟨fun b => d.punctureInterval.pushStage b.1 (h.others ⟨c, mem_closedBall_self h.pos.le⟩),
    DiscEmbeddings.continuous_of_discs fun _ => d.punctureInterval.pushBy.continuous.comp
      ((continuous_fst.comp continuous_fst).prodMk
        ((h.others _).1.continuous.comp (continuous_const.prodMk continuous_snd)))⟩

theorem growDisc_ne {l : ℝ} (hl : 0 < l) (hl' : l < δ / 2) (b : I × Dir) (j : Fin r)
    (z w : PlaneDisc) : (h.growDisc hl hl' b).1 (0, z) ≠ (h.pushedOthers b).1 (j, w) := by
  intro he
  set v : ℂ := -((((1 - (b.1 : ℝ)) * δ + b.1 / 4 : ℝ) : ℂ) * b.2.1) +
    (((1 - (b.1 : ℝ)) * l + b.1 / 8 : ℝ) : ℂ) * z
  set u : S := ((h.others ⟨c, mem_closedBall_self h.pos.le⟩).1 (j, w) : S)
  have hs := h.small
  have hp := h.pos
  have hc0 := norm_nonneg c
  have ht := b.1.2.1
  have ht' := b.1.2.2
  have hA : 0 ≤ (1 - (b.1 : ℝ)) * δ + b.1 / 4 := by nlinarith
  have hB : 0 ≤ (1 - (b.1 : ℝ)) * l + b.1 / 8 := by nlinarith
  have hv : ‖v‖ ≤ (1 - (b.1 : ℝ)) * (δ + l) + 3 * b.1 / 8 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      mem_sphere_zero_iff_norm.1 b.2.2, mul_one, Real.norm_of_nonneg hA, Real.norm_of_nonneg hB]
    nlinarith [mul_le_of_le_one_right hB (mem_ball_zero_iff.1 z.2).le]
  have hv1 : v ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (by nlinarith)
  have he' : d.coord.symm v = d.pushPoint b.1 u := congrArg Subtype.val he
  by_cases hu : u ∈ d.coord.source
  · have h2 : 2 * δ < ‖d.coord u‖ := not_le.1 fun hle =>
      h.others_ne ⟨c, mem_closedBall_self h.pos.le⟩ j w (v := d.coord u)
        (by simpa using hle) (d.coord.left_inv hu).symm
    have h0 : d.coord u ≠ 0 := fun h0 => by rw [h0, norm_zero] at h2; linarith
    rw [d.pushPoint_of_mem _ hu] at he'
    rw [d.injOn_coord_symm hv1 (DiscEmbeddings.radialPush_mem b.1.2 (d.coord_mem_ball hu)) he',
      norm_radialPush ht h0] at hv
    have h3 := strictMono_pushRadius ht ht' h2
    rw [pushRadius_of_le (by linarith)] at h3
    nlinarith
  · rw [d.pushPoint_of_notMem _ hu] at he'
    exact hu (he' ▸ d.coord.map_target (d.coord_target.symm ▸ hv1))

variable {C : Type w} [Category.{v} C]

/-- A functor killing the renumbered puncture loops kills the lassos, moved off the centre. -/
theorem pathImage_lasso (F : FundamentalGroupoid (Punctured d (r + 1)) ⥤ C)
    (hloop : ∀ (τ : Equiv.Perm (Fin (r + 1))) (e' : Punctured d r),
      pathImage F ((d.punctureLoop e').map
        (DiscConfiguration.relabel τ).precomp.continuous) = 𝟙 _)
    {b : pairs d (r + 1)} (l : Path b b)
    (hl : ∀ t : I, (l t).1 = (e, (c + δ * Complex.exp ((2 * π * (t : ℝ) : ℝ) * Complex.I), ρ))) :
    pathImage F (l.map (moveOff d).continuous) = 𝟙 _ := by
  obtain ⟨m, G, hm0, hm, hGc, hGi, hGp, hGm, hG0, hG1⟩ :=
    exists_isotopy_scaling (half_pos h.pos) h.continuousOn_germ h.injOn_germ
      (fun z hz => h.preserving_germ hz) fun z hz => (h.slot_eq hz).2.2
  let c₀ : closedBall c δ := ⟨c, mem_closedBall_self h.pos.le⟩
  let still : C(I × Dir, Punctured d 1) := h.roundDisc (fun _ => germ d e i c ρ)
    ((h.continuousOn_germ.mono ball_subset_closedBall).comp continuous_snd.continuousOn
      fun q hq => hq.2)
    (fun _ => h.injOn_germ.mono ball_subset_closedBall) (fun _ _ hz => h.preserving_germ hz)
    fun _ z hz => (h.slot_eq (ball_subset_closedBall hz)).2.2
  let turned : C(I × Dir, Punctured d 1) := h.roundDisc G hGc hGi hGp hGm
  have hA : ∀ b : I × Dir, ‖(h.stagePoint b : ℂ) - c - δ * b.2.1‖ ≤ δ := fun b => by
    rw [show (h.stagePoint b : ℂ) - c - δ * b.2.1 = -(((b.1 : ℝ) : ℂ) * δ * b.2.1) by
      simp [stagePoint]; ring, norm_neg, norm_mul, norm_mul, mem_sphere_zero_iff_norm.1 b.2.2,
      mul_one, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg b.1.2.1,
      Real.norm_of_nonneg h.pos.le]
    exact mul_le_of_le_one_left h.pos.le b.1.2.2
  have hT : ∀ b : I × Dir, ‖(c₀ : ℂ) - c - δ * b.2.1‖ ≤ δ := fun b => le_of_eq <| by
    rw [sub_self, zero_sub, norm_neg, norm_mul, mem_sphere_zero_iff_norm.1 b.2.2, mul_one,
      Complex.norm_real, Real.norm_of_nonneg h.pos.le]
  let KA := insertDisc d i still (h.others.comp h.stagePoint)
    fun b j z w => h.roundDisc_ne _ _ _ _ _ b _ (hA b) j z w
  let KB := insertDisc d i turned (ContinuousMap.const _ (h.others c₀))
    fun b j z w => h.roundDisc_ne _ _ _ _ _ b _ (hT b) j z w
  let KC := insertDisc d i (h.growDisc hm0 hm) h.pushedOthers (h.growDisc_ne hm0 hm)
  refine pathImage_eq_id_of_coe F (((Path.refl (0 : I)).prod dirLoop).map KA.continuous) _
    (fun t => ?_) (pathImage_eq_id_of_homotopy F KA dirLoop
    (pathImage_eq_id_of_coe F (((Path.refl (0 : I)).prod dirLoop).map KB.continuous) _
      (fun t => ?_) (pathImage_eq_id_of_homotopy F KB dirLoop
      (pathImage_eq_id_of_coe F (((Path.refl (0 : I)).prod dirLoop).map KC.continuous) _
        (fun t => ?_) (pathImage_eq_id_of_homotopy F KC dirLoop
        (pathImage_eq_id_of_coe F _ _ (fun t => ?_)
          (hloop (toFirst i) (h.others c₀))))))))
  · refine DiscEmbeddings.ext fun k z => Subtype.ext ?_
    have hz := ball_subset_closedBall z.2
    have hl' := hl t
    show (incl d (moveOff d (l t))).1 (k, z) = _
    rw [incl_moveOff]
    change (moved d _ (norm_lt_half (l t)) _ (mem_Ioc_factor (l t)) (l t).1.1).1 (k, z) =
      ((KA (0, dirLoop t)).1 (k, z) : S)
    rw [moved_apply, hl']
    rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
    · simp only [KA, insertDisc_self]
      obtain ⟨-, hs, hb⟩ := h.slot_eq hz
      have h1 := norm_add_le c (germ d e k c ρ z)
      have h2 := mem_ball_zero_iff.1 hb
      have h3 : ‖c + germ d e k c ρ z‖ ≤ 1 / 4 := by linarith [h.small, h.pos]
      rw [← hs, d.translate_coord_symm _ (mem_ball_zero_iff.2 (by linarith)),
        planeTranslation_of_le _ h3]
      exact congrArg d.coord.symm (by simp [dirLoop]; ring)
    · simp only [KA, insertDisc_succAbove, ContinuousMap.comp_apply, h.others_apply]
      exact congrArg (fun y => d.translate y _) (by simp [stagePoint, dirLoop])
  · refine DiscEmbeddings.ext fun k z => ?_
    show (KA (1, dirLoop t)).1 (k, z) = (KB (0, dirLoop t)).1 (k, z)
    rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
    · refine (insertDisc_self _ _ _ _ _ z).trans (Eq.trans ?_ (insertDisc_self _ _ _ _ _ z).symm)
      exact Subtype.ext (congrArg (fun v => d.coord.symm (v + -(δ * (dirLoop t).1))) (hG0 z.2).symm)
    · refine (insertDisc_succAbove _ _ _ _ _ j z).trans
        (Eq.trans ?_ (insertDisc_succAbove _ _ _ _ _ j z).symm)
      rw [ContinuousMap.comp_apply, show h.stagePoint (1, dirLoop t) = c₀ from
        Subtype.ext (by simp [stagePoint, c₀])]
      rfl
  · refine DiscEmbeddings.ext fun k z => ?_
    show (KB (1, dirLoop t)).1 (k, z) = (KC (0, dirLoop t)).1 (k, z)
    rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
    · refine (insertDisc_self _ _ _ _ _ z).trans (Eq.trans ?_ (insertDisc_self _ _ _ _ _ z).symm)
      refine Subtype.ext (congrArg d.coord.symm ?_)
      simp [hG1 _ z.2, add_comm]
    · refine (insertDisc_succAbove _ _ _ _ _ j z).trans
        (Eq.trans ?_ (insertDisc_succAbove _ _ _ _ _ j z).symm)
      exact (d.punctureInterval.pushBy_zero _).symm
  · show (KC (1, dirLoop t)) = (DiscConfiguration.relabel (toFirst i)).precomp
      (d.punctureLoop (h.others c₀) t)
    refine congrArg (DiscConfiguration.relabel (toFirst i)).precomp
      (DiscEmbeddings.ext fun k z => ?_)
    induction k using Fin.cases with
    | zero => exact Subtype.ext (congrArg d.coord.symm (by simp [dirLoop]))
    | succ j => rfl

end IsLasso

end Canon.PunctureKernel

end
