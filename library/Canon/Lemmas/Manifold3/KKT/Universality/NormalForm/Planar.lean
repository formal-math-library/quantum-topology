/-
Closed two-forms on products of planar domains with three holes.
-/
import Canon.Clasper.Graph
import Canon.Lemmas.Clasper.ClaspSupport
import Canon.Lemmas.Clasper.EdgeTree
import Canon.Lemmas.Manifold.Propagator.AntisymmetricPrimitive
import Canon.Lemmas.Manifold3.KKT.Universality.Extension.FormCalculus
import Canon.Lemmas.Manifold3.KKT.Universality.NormalForm.TorusPrimitive

/-!
# The planar model of a Y-graph

The star charts of a Y-graph fit together on a planar domain: the disc of the node with three
strips going out beyond the centres of the leaves, without a closed disc about each of these
centres, times an interval of heights.  Filled in at the holes it is star-shaped.  So a closed
two-form on the product of two such domains has a primitive as soon as it has one on each product
of two annuli around holes.

## Main definitions and results

* `Manifold3.KKT.NormalForm.planeModel`: the domain, with `leafCentre k` the centres of its
  holes and `leafLoop k` the circles around them.
* `Manifold3.KKT.NormalForm.hasPrimitiveOn_planeModel_prod`: the primitive.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter
open scoped Manifold ContDiff Topology Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.KKT.NormalForm

open Manifold Clasper

/-- The centre of the leaf at the slot `k`, in the coordinates of the node. -/
def leafCentre (k : Fin 3) : ℂ := (26 / 5 : ℝ) * slotDir k

/-- The core of the leaf at the slot `k`, in the coordinates of the node. -/
def leafLoop (k : Fin 3) : ℝ → (ℝ × ℂ) := loop (leafCentre k) (-slotDir k)

/-- The coordinate in the direction of the slot `k`. -/
def slotRe (k : Fin 3) (ζ : ℂ) : ℝ := ((starRingEnd ℂ) (slotDir k) * ζ).re

/-- The coordinate across the direction of the slot `k`. -/
def slotIm (k : Fin 3) (ζ : ℂ) : ℝ := ((starRingEnd ℂ) (slotDir k) * ζ).im

/-- The node with the three strips out to the leaves. -/
def planeStar : Set (ℝ × ℂ) :=
  {p | |p.1| < 1 ∧
    (‖p.2‖ < 3 ∨ ∃ k, 0 < slotRe k p.2 ∧ slotRe k p.2 < 63 / 10 ∧ |slotIm k p.2| < 11 / 5)}

/-- The planar model: the star without the holes of the leaves. -/
def planeModel : Set (ℝ × ℂ) := planeStar ∩ {p | ∀ k, 2 / 5 < ‖p.2 - leafCentre k‖}

theorem continuous_slotRe (k : Fin 3) : Continuous (slotRe k) :=
  Complex.continuous_re.comp (continuous_const.mul continuous_id)

theorem continuous_slotIm (k : Fin 3) : Continuous (slotIm k) :=
  Complex.continuous_im.comp (continuous_const.mul continuous_id)

theorem isOpen_planeStar : IsOpen planeStar := by
  refine (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter ?_
  show IsOpen ({p : (ℝ × ℂ) | ‖p.2‖ < 3} ∪ {p | ∃ k, 0 < slotRe k p.2 ∧ slotRe k p.2 < 63 / 10 ∧
    |slotIm k p.2| < 11 / 5})
  refine (isOpen_lt continuous_snd.norm continuous_const).union ?_
  have e : {p : (ℝ × ℂ) | ∃ k, 0 < slotRe k p.2 ∧ slotRe k p.2 < 63 / 10 ∧ |slotIm k p.2| < 11 / 5}
    =
      ⋃ k, {p : (ℝ × ℂ) | 0 < slotRe k p.2 ∧ slotRe k p.2 < 63 / 10 ∧ |slotIm k p.2| < 11 / 5} := by
    ext p; simp
  rw [e]
  exact isOpen_iUnion fun k =>
    (isOpen_lt continuous_const ((continuous_slotRe k).comp continuous_snd)).inter
      ((isOpen_lt ((continuous_slotRe k).comp continuous_snd) continuous_const).inter
        (isOpen_lt ((continuous_slotIm k).comp continuous_snd).abs continuous_const))

theorem isOpen_planeModel : IsOpen planeModel := by
  refine isOpen_planeStar.inter ?_
  have e : {p : (ℝ × ℂ) | ∀ k, 2 / 5 < ‖p.2 - leafCentre k‖} =
      ⋂ k, {p : (ℝ × ℂ) | 2 / 5 < ‖p.2 - leafCentre k‖} := by ext p; simp
  rw [e]
  exact isOpen_iInter_of_finite fun k =>
    isOpen_lt continuous_const (continuous_snd.sub continuous_const).norm

theorem zero_mem_planeStar : (0 : (ℝ × ℂ)) ∈ planeStar := ⟨by simp, Or.inl (by simp)⟩

/-- The star contracts to the origin. -/
theorem smul_mem_planeStar {p : (ℝ × ℂ)} (hp : p ∈ planeStar) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    s • p ∈ planeStar := by
  rcases h0.eq_or_lt with rfl | hs
  · rw [zero_smul]
    exact zero_mem_planeStar
  obtain ⟨hh, hp⟩ := hp
  refine ⟨?_, ?_⟩
  · show |s * p.1| < 1
    rw [abs_mul, abs_of_nonneg h0]
    exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans_lt hh
  · rcases hp with hp | ⟨k, a, b, c⟩
    · left
      show ‖s • p.2‖ < 3
      rw [norm_smul, Real.norm_of_nonneg h0]
      exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans_lt hp
    · refine Or.inr ⟨k, ?_, ?_, ?_⟩ <;>
        simp only [slotRe, slotIm, Prod.smul_snd, mul_smul_comm, Complex.smul_re, Complex.smul_im,
          smul_eq_mul]
      · exact mul_pos hs a
      · exact (mul_le_of_le_one_left (le_of_lt a) h1).trans_lt b
      · rw [abs_mul, abs_of_nonneg h0]
        exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans_lt c

theorem norm_neg_slotDir (k : Fin 3) : ‖-slotDir k‖ = 1 := by rw [norm_neg, norm_slotDir]

/-- In the coordinates of a slot its leaf has the centre `26 / 5`. -/
theorem norm_sub_leafCentre (k : Fin 3) (ζ : ℂ) :
    ‖ζ - leafCentre k‖ = ‖(starRingEnd ℂ) (slotDir k) * ζ - ((26 / 5 : ℝ) : ℂ)‖ := by
  have h : (starRingEnd ℂ) (slotDir k) * ζ - ((26 / 5 : ℝ) : ℂ) =
      (starRingEnd ℂ) (slotDir k) * (ζ - leafCentre k) := by
    rw [mul_sub, leafCentre, mul_left_comm, mul_comm _ (slotDir k), slotDir_mul_conj, mul_one]
  rw [h, norm_mul, Complex.norm_conj, norm_slotDir, one_mul]

/-- The centres of two leaves are more than `3` apart. -/
theorem three_lt_norm_leafCentre_sub {k l : Fin 3} (h : k ≠ l) :
    3 < ‖leafCentre k - leafCentre l‖ := by
  rw [norm_sub_leafCentre l, leafCentre, mul_left_comm]
  have h1 : ((starRingEnd ℂ) (slotDir l) * slotDir k).re = -1 / 2 := by
    have h2 : ∀ i, slotDir i =
        Complex.exp ((2 * π * ((i : ℕ) : ℝ) / 3 : ℝ) * Complex.I) := fun _ => rfl
    rcases slotDir_eq_mul_of_ne (Ne.symm h) with hd | hd <;> rw [hd, ← mul_assoc,
      mul_comm ((starRingEnd ℂ) (slotDir l)), slotDir_mul_conj, one_mul]
  refine lt_of_lt_of_le ?_ (Complex.abs_re_le_norm _)
  rw [Complex.sub_re, Complex.re_ofReal_mul, h1, Complex.ofReal_re]
  norm_num

/-- An annulus around a hole lies in the model. -/
theorem annulus_subset_planeModel (k : Fin 3) : annulus (leafCentre k) ⊆ planeModel := by
  rintro p ⟨h1, h2, h3⟩
  refine ⟨⟨h1, Or.inr ⟨k, ?_⟩⟩, fun l => ?_⟩
  · rw [norm_sub_leafCentre] at h3
    have hr := (Complex.abs_re_le_norm _).trans_lt h3
    have hi := (Complex.abs_im_le_norm _).trans_lt h3
    rw [Complex.sub_re, Complex.ofReal_re, abs_lt] at hr
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at hi
    exact ⟨by unfold slotRe; linarith [hr.1], by unfold slotRe; linarith [hr.2],
      hi.trans (by norm_num)⟩
  · rcases eq_or_ne k l with rfl | hkl
    · exact h2
    · have := three_lt_norm_leafCentre_sub hkl
      have htri : ‖leafCentre k - leafCentre l‖ ≤ ‖p.2 - leafCentre l‖ + ‖p.2 - leafCentre k‖ := by
        simpa using norm_sub_le (p.2 - leafCentre l) (p.2 - leafCentre k)
      linarith

theorem leafLoop_mem_annulus (k : Fin 3) (u : ℝ) : leafLoop k u ∈ annulus (leafCentre k) :=
  loop_mem_annulus (norm_neg_slotDir k) u

theorem leafLoop_mem (k : Fin 3) (u : ℝ) : leafLoop k u ∈ planeModel :=
  annulus_subset_planeModel k (leafLoop_mem_annulus k u)

/-- The cut-off near the hole of the leaf at the slot `k`. -/
def holeCutoff (k : Fin 3) (p : (ℝ × ℂ)) : ℝ :=
  Real.smoothTransition (25 / 9 * (1 - ‖p.2 - leafCentre k‖ ^ 2))

theorem contDiff_holeCutoff (k : Fin 3) : ContDiff ℝ ∞ (holeCutoff k) :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_const.sub ((contDiff_snd.sub contDiff_const).norm_sq ℝ)))

theorem holeCutoff_of_le {k : Fin 3} {p : (ℝ × ℂ)} (h : ‖p.2 - leafCentre k‖ ≤ 4 / 5) :
    holeCutoff k p = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg (p.2 - leafCentre k)])

theorem holeCutoff_of_ge {k : Fin 3} {p : (ℝ × ℂ)} (h : 1 ≤ ‖p.2 - leafCentre k‖) :
    holeCutoff k p = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Across the holes**: on the product of an open set with the planar model a closed two-form
has a primitive if it has one on the products with the annuli around the holes and its slice at
the origin of the model has one. -/
theorem hasPrimitiveOn_prod_planeModel {X : Set V} (hX : IsOpen X)
    {ν : (p : V × (ℝ × ℂ)) → TangentSpace 𝓘(ℝ, V × (ℝ × ℂ)) p [⋀^Fin 2]→L[ℝ] ℝ}
    (hν : IsSmoothFormOn 𝓘(ℝ, V × (ℝ × ℂ)) (X ×ˢ planeModel) ν)
    (hd : ∀ p ∈ X ×ˢ planeModel, extDeriv 𝓘(ℝ, V × (ℝ × ℂ)) ν p = 0)
    (hA : ∀ k, HasPrimitiveOn 𝓘(ℝ, V × (ℝ × ℂ)) (X ×ˢ annulus (leafCentre k)) ν)
    (h0 : HasPrimitiveOn 𝓘(ℝ, V) X
      (pullback 𝓘(ℝ, V) 𝓘(ℝ, V × (ℝ × ℂ)) (fun x : V => (x, (0 : (ℝ × ℂ)))) ν)) :
    HasPrimitiveOn 𝓘(ℝ, V × (ℝ × ℂ)) (X ×ˢ planeModel) ν := by
  classical
  choose ξ hξ hξd using hA
  set W : Set (V × (ℝ × ℂ)) := X ×ˢ planeModel
  set S : Set (V × (ℝ × ℂ)) := X ×ˢ planeStar
  have hW : IsOpen W := hX.prod isOpen_planeModel
  have hS : IsOpen S := hX.prod isOpen_planeStar
  let θ : Fin 3 → (p : V × (ℝ × ℂ)) → TangentSpace 𝓘(ℝ, V × (ℝ × ℂ)) p [⋀^Fin 1]→L[ℝ] ℝ := fun k p
    =>
    holeCutoff k p.2 • ξ k p
  have hθ : ∀ k, IsSmoothFormOn 𝓘(ℝ, V × (ℝ × ℂ)) W (θ k) := fun k => by
    refine IsSmoothFormOn.fun_smul (U := {p : V × (ℝ × ℂ) | ‖p.2.2 - leafCentre k‖ < 109 / 100})
      ((hξ k).mono ?_) ((contDiff_holeCutoff k).comp contDiff_snd).contMDiff ?_
    · rintro p ⟨⟨hx, hy⟩, hr⟩
      exact ⟨hx, hy.1.1, hy.2 k, hr⟩
    · have hC : IsClosed {p : V × (ℝ × ℂ) | ‖p.2.2 - leafCentre k‖ ≤ 1} :=
        isClosed_le ((continuous_snd.comp continuous_snd).sub continuous_const).norm continuous_const
      refine (closure_minimal ?_ hC).trans fun p (hp : ‖p.2.2 - leafCentre k‖ ≤ 1) =>
        lt_of_le_of_lt hp (by norm_num : (1 : ℝ) < 109 / 100)
      intro p hp
      by_contra hle
      exact hp (holeCutoff_of_ge (le_of_not_ge hle))
  let near : Set (V × (ℝ × ℂ)) := {p | ∃ k, ‖p.2.2 - leafCentre k‖ < 4 / 5}
  have hnear : IsOpen near := by
    show IsOpen {p : V × (ℝ × ℂ) | ∃ k, ‖p.2.2 - leafCentre k‖ < 4 / 5}
    have e : {p : V × (ℝ × ℂ) | ∃ k, ‖p.2.2 - leafCentre k‖ < 4 / 5} =
        ⋃ k, {p : V × (ℝ × ℂ) | ‖p.2.2 - leafCentre k‖ < 4 / 5} := by ext p; simp
    rw [e]
    exact isOpen_iUnion fun k =>
      isOpen_lt ((continuous_snd.comp continuous_snd).sub continuous_const).norm continuous_const
  set ν₁ := ν - ∑ k, extDeriv 𝓘(ℝ, V × (ℝ × ℂ)) (θ k) with hν₁
  have hdθ := fun k => (hθ k).extDeriv hW
  have hν₁s : IsSmoothFormOn 𝓘(ℝ, V × (ℝ × ℂ)) W ν₁ :=
    hν.sub (isSmoothFormOn_sum _ fun k _ => hdθ k)
  have hν₁d : ∀ p ∈ W, extDeriv 𝓘(ℝ, V × (ℝ × ℂ)) ν₁ p = 0 := fun p hp => by
    rw [hν₁, hν.extDeriv_sub (isSmoothFormOn_sum _ fun k _ => hdθ k) hp, hd p hp,
      extDeriv_sum_apply _ (fun k _ => hdθ k) hp,
      Finset.sum_eq_zero fun k _ => extDeriv_extDeriv_apply hW (hθ k) hp, sub_zero]
  have hfar : ∀ k (p : V × (ℝ × ℂ)), 1 < ‖p.2.2 - leafCentre k‖ →
      extDeriv 𝓘(ℝ, V × (ℝ × ℂ)) (θ k) p = 0 := fun k p hp => by
    have hc : ∀ᶠ y in 𝓝 p, holeCutoff k y.2 = 0 :=
      eventually_of_mem (((isOpen_lt continuous_const
        ((continuous_snd.comp continuous_snd).sub continuous_const).norm)).mem_nhds hp)
        fun y hy => holeCutoff_of_ge (le_of_lt hy)
    rw [show θ k = fun y => holeCutoff k y.2 • ξ k y from rfl,
      extDeriv_smul_fun_of_eventually hc, zero_smul]
  have hvanish : ∀ p ∈ W, p ∈ near → ν₁ p = 0 := by
    rintro p hp ⟨k, hk⟩
    have hc : ∀ᶠ y in 𝓝 p, holeCutoff k y.2 = 1 :=
      eventually_of_mem (((isOpen_lt
        ((continuous_snd.comp continuous_snd).sub continuous_const).norm
        continuous_const)).mem_nhds hk) fun y hy => holeCutoff_of_le (le_of_lt hy)
    have hk' : extDeriv 𝓘(ℝ, V × (ℝ × ℂ)) (θ k) p = ν p := by
      rw [show θ k = fun y => holeCutoff k y.2 • ξ k y from rfl,
        extDeriv_smul_fun_of_eventually hc, one_smul]
      exact hξd k p ⟨hp.1, hp.2.1.1, hp.2.2 k, hk.trans (by norm_num)⟩
    have hl : ∀ l, l ≠ k → extDeriv 𝓘(ℝ, V × (ℝ × ℂ)) (θ l) p = 0 := fun l hl => hfar l p (by
      have := three_lt_norm_leafCentre_sub hl
      have htri : ‖leafCentre l - leafCentre k‖ ≤
          ‖p.2.2 - leafCentre k‖ + ‖p.2.2 - leafCentre l‖ := by
        simpa using norm_sub_le (p.2.2 - leafCentre k) (p.2.2 - leafCentre l)
      linarith)
    rw [hν₁, Pi.sub_apply, Finset.sum_apply,
      Finset.sum_eq_single k (fun l _ h => hl l h) (fun h => absurd (Finset.mem_univ k) h), hk',
      sub_self]
  let ν₂ : (p : V × (ℝ × ℂ)) → TangentSpace 𝓘(ℝ, V × (ℝ × ℂ)) p [⋀^Fin 2]→L[ℝ] ℝ := fun p =>
    if p ∈ near then 0 else ν₁ p
  have h21 : ∀ p ∈ W, ν₂ p = ν₁ p := fun p hp => by
    by_cases h : p ∈ near
    · simp only [ν₂, if_pos h, hvanish p hp h]
    · simp only [ν₂, if_neg h]
  have hcases : ∀ p ∈ S, p ∈ near ∨ p ∈ W := fun p hp => by
    refine or_iff_not_imp_left.2 fun h => ⟨hp.1, hp.2, fun k => ?_⟩
    have : 4 / 5 ≤ ‖p.2.2 - leafCentre k‖ := le_of_not_gt fun hk => h ⟨k, hk⟩
    linarith
  have hν₂s : IsSmoothFormOn 𝓘(ℝ, V × (ℝ × ℂ)) S ν₂ := fun p hp => by
    rcases hcases p hp with h | h
    · exact (isSmoothFormOn_zero (U := near)).congr hnear (fun x hx => if_pos hx) p h
    · exact hν₁s.congr hW h21 p h
  have hν₂d : ∀ p ∈ S, extDeriv 𝓘(ℝ, V × (ℝ × ℂ)) ν₂ p = 0 := fun p hp => by
    rcases hcases p hp with h | h
    · rw [extDeriv_congr_of_eqOn (η' := (0 : ℝ) • ν₁) hnear (fun x hx => by
        rw [Pi.smul_apply, zero_smul]; exact if_pos hx) h, Manifold.extDeriv_smul, Pi.smul_apply,
        zero_smul]
    · rw [extDeriv_congr_of_eqOn hW h21 h, hν₁d p h]
  have hprim : HasPrimitiveOn 𝓘(ℝ, V × (ℝ × ℂ)) S ν₂ := by
    refine HasPrimitiveOn.of_homotopy
      (G := fun q => (q.1.1, Real.smoothTransition q.2 • q.1.2)) hS
      (fun p hp t => ⟨⟨hp.1, smul_mem_planeStar hp.2 (Real.smoothTransition.nonneg t)
        (Real.smoothTransition.le_one t)⟩, contMDiffAt_prod_time
          ((contDiff_fst.comp contDiff_fst).prodMk
            ((Real.smoothTransition.contDiff.comp contDiff_snd).smul
              (contDiff_snd.comp contDiff_fst))).contDiffAt⟩)
      (fun p _ => by simp) hν₂s hν₂d ?_
    have hfst : ContMDiff 𝓘(ℝ, V × (ℝ × ℂ)) 𝓘(ℝ, V) ∞ (Prod.fst : V × (ℝ × ℂ) → V) :=
      contDiff_fst.contMDiff
    have hj : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V × (ℝ × ℂ)) ∞ fun x : V => (x, (0 : (ℝ × ℂ))) :=
      (contDiff_id.prodMk contDiff_const).contMDiff
    refine (h0.pullback hS (fun p _ => hfst p) fun p hp => hp.1).congr fun p hp => ?_
    rw [← pullback_comp (hj.mdifferentiable (by simp)) (hfst.mdifferentiable (by simp))]
    have he : ν₂ (p.1, 0) = ν (p.1, 0) := by
      have hc : ∀ k, 1 < ‖((p.1, (0 : (ℝ × ℂ))) : V × (ℝ × ℂ)).2.2 - leafCentre k‖ := fun k => by
        simp [leafCentre, norm_slotDir]
        norm_num
      have hm : ((p.1, (0 : (ℝ × ℂ))) : V × (ℝ × ℂ)) ∈ W :=
        ⟨hp.1, zero_mem_planeStar, fun k => lt_trans (by norm_num) (hc k)⟩
      rw [h21 _ hm, hν₁, Pi.sub_apply, Finset.sum_apply,
        Finset.sum_eq_zero fun k _ => hfar k _ (hc k), sub_zero]
    simp only [Real.smoothTransition.zero, zero_smul]
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [pullback_apply, pullback_apply]
    exact congrArg (fun χ : (V × (ℝ × ℂ)) [⋀^Fin 2]→L[ℝ] ℝ => χ _) he
  have hsum : HasPrimitiveOn 𝓘(ℝ, V × (ℝ × ℂ)) W (∑ k, extDeriv 𝓘(ℝ, V × (ℝ × ℂ)) (θ k)) :=
    ⟨∑ k, θ k, isSmoothFormOn_sum _ fun k _ => hθ k, fun p hp => by
      rw [extDeriv_sum_apply _ (fun k _ => hθ k) hp, Finset.sum_apply]⟩
  refine (((hprim.mono (prod_mono subset_rfl inter_subset_left)).congr fun p hp =>
    (h21 p hp).symm).add hsum).congr fun p _ => ?_
  simp [hν₁]

/-- A closed two-form on the planar model has a primitive. -/
theorem hasPrimitiveOn_planeModel {ν : (p : (ℝ × ℂ)) → TangentSpace 𝓘(ℝ, (ℝ × ℂ)) p [⋀^Fin 2]→L[ℝ]
    ℝ}
    (hν : IsSmoothFormOn 𝓘(ℝ, (ℝ × ℂ)) planeModel ν)
    (hd : ∀ p ∈ planeModel, extDeriv 𝓘(ℝ, (ℝ × ℂ)) ν p = 0) :
    HasPrimitiveOn 𝓘(ℝ, (ℝ × ℂ)) planeModel ν := by
  have hsnd : ContMDiff 𝓘(ℝ, ℝ × (ℝ × ℂ)) 𝓘(ℝ, (ℝ × ℂ)) ∞ (Prod.snd : ℝ × (ℝ × ℂ) → (ℝ × ℂ)) :=
    contDiff_snd.contMDiff
  have hj : ContMDiff 𝓘(ℝ, (ℝ × ℂ)) 𝓘(ℝ, ℝ × (ℝ × ℂ)) ∞ fun y : (ℝ × ℂ) => ((0 : ℝ), y) :=
    (contDiff_const.prodMk contDiff_id).contMDiff
  have hx : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℝ × (ℝ × ℂ)) ∞ fun x : ℝ => (x, (0 : (ℝ × ℂ))) :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  have hO : IsOpen ((univ : Set ℝ) ×ˢ planeModel) := isOpen_univ.prod isOpen_planeModel
  have h := hasPrimitiveOn_prod_planeModel (V := ℝ) isOpen_univ
    (hν.pullback hO (fun p _ => hsnd p) fun p hp => hp.2)
    (fun p hp => by
      rw [hν.extDeriv_pullback hO (fun p _ => hsnd p) (fun p hp => hp.2) hp]
      refine ContinuousAlternatingMap.ext fun v => ?_
      rw [pullback_apply, hd _ hp.2]
      rfl)
    (fun k => (hasPrimitiveOn_annulus _ (hν.mono (annulus_subset_planeModel k))
      fun p hp => hd p (annulus_subset_planeModel k hp)).pullback
        (isOpen_univ.prod (isOpen_annulus _)) (fun p _ => hsnd p) fun p hp => hp.2)
    ⟨0, isSmoothFormOn_zero, fun x _ => by
      rw [← pullback_comp (hsnd.mdifferentiable (by simp)) (hx.mdifferentiable (by simp)),
        show (Prod.snd ∘ fun x : ℝ => (x, (0 : (ℝ × ℂ)))) = fun _ => (0 : (ℝ × ℂ)) from rfl,
          pullback_const,
        ← zero_smul ℝ (0 : (p : ℝ) → TangentSpace 𝓘(ℝ) p [⋀^Fin 1]→L[ℝ] ℝ),
        Manifold.extDeriv_smul, zero_smul]⟩
  refine (h.pullback isOpen_planeModel (fun y _ => hj y)
    fun y hy => ⟨mem_univ _, hy⟩).congr fun y _ => ?_
  rw [← pullback_comp (hsnd.mdifferentiable (by simp)) (hj.mdifferentiable (by simp)),
    show (Prod.snd ∘ fun y : (ℝ × ℂ) => ((0 : ℝ), y)) = id from rfl, pullback_id]

/-- **On the product of two planar models** a closed two-form has a primitive if it has one on
the products of two annuli around holes. -/
theorem hasPrimitiveOn_planeModel_prod
    {ν : (p : (ℝ × ℂ) × (ℝ × ℂ)) → TangentSpace 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) p [⋀^Fin 2]→L[ℝ] ℝ}
    (hν : IsSmoothFormOn 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) (planeModel ×ˢ planeModel) ν)
    (hd : ∀ p ∈ planeModel ×ˢ planeModel, extDeriv 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) ν p = 0)
    (hA : ∀ k l, HasPrimitiveOn 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ))
      (annulus (leafCentre k) ×ˢ annulus (leafCentre l)) ν) :
    HasPrimitiveOn 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) (planeModel ×ˢ planeModel) ν := by
  have hj : ContMDiff 𝓘(ℝ, (ℝ × ℂ)) 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) ∞ fun x : (ℝ × ℂ) =>
    (x, (0 : (ℝ × ℂ))) :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  have h00 : (0 : (ℝ × ℂ)) ∈ planeModel := ⟨zero_mem_planeStar, fun k => by
    simp [leafCentre, norm_slotDir]; norm_num⟩
  have slice : ∀ {ρ : (p : (ℝ × ℂ) × (ℝ × ℂ)) → TangentSpace 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) p
    [⋀^Fin 2]→L[ℝ] ℝ}
      {X : Set (ℝ × ℂ)}, IsOpen X → X ⊆ planeModel →
      IsSmoothFormOn 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) (planeModel ×ˢ planeModel) ρ →
      (∀ p ∈ planeModel ×ˢ planeModel, extDeriv 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) ρ p = 0) →
      IsSmoothFormOn 𝓘(ℝ, (ℝ × ℂ)) X (pullback 𝓘(ℝ, (ℝ × ℂ)) 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ))
        (fun x => (x, 0)) ρ) ∧
      ∀ x ∈ X,
        extDeriv 𝓘(ℝ, (ℝ × ℂ)) (pullback 𝓘(ℝ, (ℝ × ℂ)) 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) (fun x => (x, 0)) ρ)
          x = 0 := by
    intro ρ X hX hXW hρ hρd
    have hm : MapsTo (fun x : (ℝ × ℂ) => (x, (0 : (ℝ × ℂ)))) X (planeModel ×ˢ planeModel) :=
      fun x hx => ⟨hXW hx, h00⟩
    refine ⟨hρ.pullback hX (fun x _ => hj x) hm, fun x hx => ?_⟩
    rw [hρ.extDeriv_pullback hX (fun x _ => hj x) hm hx]
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [pullback_apply, hρd _ (hm hx)]
    rfl
  have step : ∀ {ρ : (p : (ℝ × ℂ) × (ℝ × ℂ)) → TangentSpace 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) p
    [⋀^Fin 2]→L[ℝ] ℝ},
      IsSmoothFormOn 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) (planeModel ×ˢ planeModel) ρ →
      (∀ p ∈ planeModel ×ˢ planeModel, extDeriv 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) ρ p = 0) →
      (∀ k l, HasPrimitiveOn 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ))
        (annulus (leafCentre k) ×ˢ annulus (leafCentre l)) ρ) →
      ∀ k, HasPrimitiveOn 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) (annulus (leafCentre k) ×ˢ planeModel) ρ := by
    intro ρ hρ hρd hρA k
    have hsub : annulus (leafCentre k) ×ˢ planeModel ⊆ planeModel ×ˢ planeModel :=
      prod_mono (annulus_subset_planeModel k) subset_rfl
    obtain ⟨hs, hsd⟩ := slice (isOpen_annulus _) (annulus_subset_planeModel k) hρ hρd
    exact hasPrimitiveOn_prod_planeModel (isOpen_annulus _) (hρ.mono hsub)
      (fun p hp => hρd p (hsub hp)) (hρA k) (hasPrimitiveOn_annulus _ hs hsd)
  have hsw : ContMDiff 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) ∞ (Prod.swap : (ℝ × ℂ) ×
    (ℝ × ℂ) → (ℝ × ℂ) × (ℝ × ℂ)) :=
    (contDiff_snd.prodMk contDiff_fst).contMDiff
  have hswd := hsw.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hback : pullback 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) Prod.swap
      (pullback 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) Prod.swap ν) = ν := by
    rw [← pullback_comp hswd hswd, Prod.swap_swap_eq, pullback_id]
  have hW2 : IsOpen (planeModel ×ˢ planeModel) := isOpen_planeModel.prod isOpen_planeModel
  have hmW : MapsTo Prod.swap (planeModel ×ˢ planeModel) (planeModel ×ˢ planeModel) :=
    fun p hp => ⟨hp.2, hp.1⟩
  have hWA : ∀ k, HasPrimitiveOn 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) (planeModel ×ˢ annulus (leafCentre k))
    ν := by
    intro k
    have h := step (hν.pullback hW2 (fun p _ => hsw p) hmW) (fun p hp => by
        rw [hν.extDeriv_pullback hW2 (fun p _ => hsw p) hmW hp]
        refine ContinuousAlternatingMap.ext fun v => ?_
        rw [pullback_apply, hd _ (hmW hp)]
        rfl)
      (fun a b => (hA b a).pullback ((isOpen_annulus _).prod (isOpen_annulus _))
        (fun p _ => hsw p) fun p hp => ⟨hp.2, hp.1⟩) k
    refine (h.pullback (isOpen_planeModel.prod (isOpen_annulus _)) (fun p _ => hsw p)
      fun p hp => ⟨hp.2, hp.1⟩).congr fun p _ => ?_
    rw [hback]
  obtain ⟨hs, hsd⟩ := slice isOpen_planeModel subset_rfl hν hd
  exact hasPrimitiveOn_prod_planeModel isOpen_planeModel hν hd hWA
    (hasPrimitiveOn_planeModel hs hsd)

end Manifold3.KKT.NormalForm

end
