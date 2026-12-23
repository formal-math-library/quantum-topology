/-
A ribbon graph with a bent leg.
-/
import Canon.RibbonGraph.Family
import Canon.Lemmas.RibbonGraph.Carries
import Canon.Lemmas.RibbonGraph.SpaceDrawing
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# A ribbon graph with a bent leg

For an endomorphism `f` of an object `X`, the closure of the coupon `f` in the plane `x = 1 / 2`
has one ribbon, which leaves the top base of the coupon and comes back to its bottom base.  Bend
the ribbon out of the plane, keeping it tangent to the plane at its ends, with an order of
contact equal to one.  The deformation passes through ribbon graphs.  No diffeomorphism of space carries
the straight graph onto the bent one: a diffeomorphism keeps the order of contact of a leg with
its coupon.

## Main results

* `RibbonGraphB.BentLeg.family X f`: the deformation, through the diagrams
  `RibbonGraphB.BentLeg.diagram X f u`.
* `RibbonGraphB.BentLeg.not_carries`: no diffeomorphism of space carries the straight graph onto
  the bent one.
-/

universe v u

open CategoryTheory MonoidalCategory Set Filter Real
open scoped Manifold ContDiff Topology

noncomputable section

namespace RibbonGraphB.BentLeg

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- One coupon with one ribbon from its top base to its bottom base. -/
abbrev graph : RibbonGraphB where
  ribbons := 1
  coupons := 1
  dir _ := true
  annular _ := false
  legs _ top := [(0, !top)]
  legs_nodup _ _ := List.nodup_singleton _
  legs_disjoint c top c' top' h := by
    have : top ≠ top' := fun ht => h (by rw [ht, Subsingleton.elim c c'])
    cases top <;> cases top' <;> simp_all
  annular_not_leg _ _ _ _ h := by simp at h

/-- The colouring of the graph by an endomorphism `f` of `X`. -/
abbrev colouring (X : V) (f : X ⟶ X) : graph.Colouring V where
  ribbon _ := X
  coupon _ := f

/-- The ribbon of the bend `u`: a curve above the height `1 / 2` to begin with, and below it in
the end. -/
def strand (u s : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + u * (sin (π * s) ^ 2 / 4), 1 / 2 + sin (π * s) ^ 2 / 4,
    1 / 2 + cos (π * s) * (1 / 6 + sin (π * s) / 4))

/-- The differential of the square of the coupon. -/
def plaqueLinear : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
  (0 : ℝ × ℝ →L[ℝ] ℝ).prod
    (((1 / 4 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((1 / 3 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ))

/-- The square of the coupon, in the plane `x = 1 / 2`. -/
def plaque (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, 3 / 8, 1 / 3) + plaqueLinear q

theorem plaque_apply (q : ℝ × ℝ) : plaque q = (1 / 2, 3 / 8 + q.1 / 4, 1 / 3 + q.2 / 3) := by
  simp [plaque, plaqueLinear, div_eq_inv_mul]

theorem fderiv_plaque (q : ℝ × ℝ) : fderiv ℝ plaque q = plaqueLinear :=
  (plaqueLinear.hasFDerivAt.const_add _).fderiv

theorem contDiff_strand : ContDiff ℝ ∞ fun p : ℝ × ℝ => strand p.1 p.2 := by
  unfold strand
  fun_prop

theorem hasDerivAt_strand (u s : ℝ) : HasDerivAt (strand u)
    (u * (2 * sin (π * s) * (cos (π * s) * π) / 4), 2 * sin (π * s) * (cos (π * s) * π) / 4,
      -sin (π * s) * π * (1 / 6 + sin (π * s) / 4) + cos (π * s) * (cos (π * s) * π / 4)) s := by
  have hπ : HasDerivAt (fun s : ℝ => π * s) π s := by simpa using (hasDerivAt_id s).const_mul π
  have hS := hπ.sin
  have hC := hπ.cos
  have hS2 : HasDerivAt (fun s : ℝ => sin (π * s) ^ 2 / 4)
      (2 * sin (π * s) * (cos (π * s) * π) / 4) s := by
    simpa using (hS.pow 2).div_const 4
  exact ((hS2.const_mul u).const_add _).prodMk ((hS2.const_add _).prodMk
    ((hC.mul ((hS.div_const 4).const_add _)).const_add _))

theorem sin_nonneg_of_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 ≤ sin (π * s) :=
  sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le hs.1)
    (by nlinarith [pi_pos, hs.2])

theorem injOn_strand {u s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (h : strand u s = strand u s') : s = s' := by
  have hS := sin_nonneg_of_mem hs
  have hS' := sin_nonneg_of_mem hs'
  simp only [strand, Prod.mk.injEq] at h
  have h1 : sin (π * s) = sin (π * s') :=
    (sq_eq_sq₀ hS hS').1 (by linarith [h.2.1])
  have h2 : cos (π * s) = cos (π * s') := by
    have h3 : (cos (π * s) - cos (π * s')) * (1 / 6 + sin (π * s) / 4) = 0 := by
      have h4 := h.2.2
      rw [← h1] at h4
      linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right (by linarith))
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, π * t ∈ Icc (0 : ℝ) π := fun t ht =>
    ⟨mul_nonneg pi_pos.le ht.1, by nlinarith [pi_pos, ht.2]⟩
  exact mul_left_cancel₀ pi_ne_zero (injOn_cos (hmem s hs) (hmem s' hs') h2)

/-- The ribbon meets the square of the coupon at its two ends only. -/
theorem strand_eq_plaque {u s : ℝ} {q : ℝ × ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hq : q ∈ unitSquare)
    (h : strand u s = plaque q) : sin (π * s) = 0 := by
  rw [plaque_apply] at h
  simp only [strand, Prod.mk.injEq] at h
  obtain ⟨-, h2, h3⟩ := h
  have hS := sin_nonneg_of_mem hs
  have hC := sin_sq_add_cos_sq (π * s)
  by_contra hne
  have hSp : 0 < sin (π * s) := lt_of_le_of_ne hS (Ne.symm hne)
  have hS2 : sin (π * s) ^ 2 ≤ 1 / 2 := by linarith [hq.1.2]
  have hz : (cos (π * s) * (1 / 6 + sin (π * s) / 4)) ^ 2 ≤ (1 / 6) ^ 2 := by
    rw [sq_le_sq, abs_le, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
    constructor <;> linarith [hq.2.1, hq.2.2]
  have hS1 : sin (π * s) ≤ 1 := sin_le_one _
  rw [mul_pow, show cos (π * s) ^ 2 = 1 - sin (π * s) ^ 2 by linarith] at hz
  nlinarith [mul_pos hSp hSp, mul_le_mul_of_nonneg_left hS2 hS,
    mul_le_mul_of_nonneg_left hS1 hS, pow_pos hSp 3]

theorem sin_eq_zero_iff_of_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (h : sin (π * s) = 0) :
    s = 0 ∨ s = 1 := by
  rcases hs.1.eq_or_lt with h0 | h0
  · exact Or.inl h0.symm
  rcases hs.2.eq_or_lt with h1 | h1
  · exact Or.inr h1
  exact absurd h (sin_pos_of_pos_of_lt_pi (mul_pos pi_pos h0)
    (by nlinarith [pi_pos])).ne'

/-- The diagram with the bend `u`. -/
def diagram (X : V) (f : X ⟶ X) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    Diagram (Boundary.empty : Boundary V) Boundary.empty where
  graph := graph
  colouring := colouring X f
  strand _ := strand u
  framing _ _ := (1, 0, 0)
  plaque _ := plaque
  boundary_covered top a ha := by cases top <;> exact absurd ha (notMem_empty a)
  plaque_upward c q _ := by
    rw [fderiv_plaque]
    norm_num [plaqueLinear]
  strand_contDiff _ := contDiff_strand.comp (contDiff_const.prodMk contDiff_id)
  framing_contDiff _ := contDiff_const
  plaque_contDiff _ := contDiff_const.add plaqueLinear.contDiff
  framing_independent r s _ := by
    rw [(hasDerivAt_strand u s).deriv, LinearIndependent.pair_iff]
    intro a b hab
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk_eq_zero] at hab
    obtain ⟨h1, h2, h3⟩ := hab
    have hC := sin_sq_add_cos_sq (π * s)
    have ha : a = 0 := by
      by_contra ha
      have h2' : sin (π * s) * cos (π * s) = 0 :=
        mul_left_cancel₀ (mul_ne_zero ha pi_ne_zero) (by linarith)
      have h3' : -sin (π * s) * (1 / 6 + sin (π * s) / 4) + cos (π * s) ^ 2 / 4 = 0 :=
        mul_left_cancel₀ (mul_ne_zero ha pi_ne_zero) (by linarith)
      rcases mul_eq_zero.1 h2' with h | h
      · rw [h] at h3' hC
        linarith
      · rw [h] at h3' hC
        nlinarith [sq_nonneg (sin (π * s) + 1), sq_nonneg (sin (π * s) - 1)]
    subst ha
    exact ⟨rfl, by linarith⟩
  plaque_immersion c q _ := by
    rw [fderiv_plaque]
    intro v w h
    simp [plaqueLinear] at h
    exact Prod.ext h.1 h.2
  annular_periodic r hr := by simp at hr
  strand_injective r r' s s' hs hs' h :=
    ⟨Subsingleton.elim (α := Fin 1) _ _, Or.inl (injOn_strand hs hs' h)⟩
  plaque_injective c c' q q' _ _ h := by
    refine ⟨Subsingleton.elim (α := Fin 1) _ _, ?_⟩
    simp only [plaque_apply, Prod.mk.injEq] at h
    exact Prod.ext (by linarith [h.2.1]) (by linarith [h.2.2])
  strand_plaque r c s q hs hq h := by
    rcases sin_eq_zero_iff_of_mem hs (strand_eq_plaque hs hq h) with rfl | rfl
    · refine ⟨false, true, by simp [Fin.eq_zero r], by simp [level], ?_⟩
      simp only [plaque_apply, strand, Prod.mk.injEq, mul_zero, sin_zero, cos_zero] at h
      simp only [level, if_pos]
      linarith [h.2.2]
    · refine ⟨true, false, by simp [Fin.eq_zero r], by simp [level], ?_⟩
      simp only [plaque_apply, strand, Prod.mk.injEq, mul_one, sin_pi, cos_pi] at h
      simp only [level, Bool.false_eq_true, if_false]
      linarith [h.2.2]
  legs_attached c top := by
    refine ⟨[1 / 2], (List.pairwise_singleton _ _).sortedLT, fun x hx => ?_, List.Forall₂.cons ?_ List.Forall₂.nil⟩
    · rw [List.mem_singleton.1 hx]
      norm_num
    refine ⟨?_, ⟨0, 3 * π / 4, by positivity, ?_⟩, ?_⟩
    · cases top <;> norm_num [level, strand, plaque_apply]
    · rw [(hasDerivAt_strand u _).deriv, fderiv_plaque]
      cases top <;> norm_num [level, outward, plaqueLinear] <;> ring
    · rw [fderiv_plaque]
      norm_num [plaqueLinear, det3]
  strand_mem_openCube r s hs _ := by
    have hS := sin_nonneg_of_mem hs
    have hS1 := sin_le_one (π * s)
    have hC1 := cos_le_one (π * s)
    have hC2 := neg_one_le_cos (π * s)
    have hS2 : sin (π * s) ^ 2 ≤ 1 := by nlinarith
    have hzabs : |cos (π * s) * (1 / 6 + sin (π * s) / 4)| ≤ 5 / 12 := by
      rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 1 / 6 + sin (π * s) / 4 by linarith)]
      nlinarith [abs_nonneg (cos (π * s)), abs_cos_le_one (π * s)]
    rw [abs_le] at hzabs
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> simp only [strand] <;>
      nlinarith [hu.1, hu.2, sq_nonneg (sin (π * s)),
        mul_le_mul_of_nonneg_left hS2 hu.1, mul_nonneg hu.1 (sq_nonneg (sin (π * s)))]
  plaque_mem_openCube c q hq := by
    simp only [openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo, plaque_apply]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> linarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2]
  free_end b hb := by
    obtain ⟨r, e⟩ := b
    exact absurd (by simp [Fin.eq_zero r]) (hb.2 0 (!e))

/-- The family of diagrams that bends the ribbon. -/
def family (X : V) (f : X ⟶ X) :
    Diagram.Family (Boundary.empty : Boundary V) Boundary.empty (Icc (0 : ℝ) 1) where
  graph := graph
  colouring := colouring X f
  strand _ p := strand p.1 p.2
  framing _ _ := (1, 0, 0)
  plaque _ p := plaque p.2
  strand_contDiffOn _ := contDiff_strand.contDiffOn
  framing_contDiffOn _ := contDiffOn_const
  plaque_contDiffOn _ :=
    ((contDiff_const.add plaqueLinear.contDiff).comp contDiff_snd).contDiffOn
  exists_diagram t ht := ⟨diagram X f t ht, rfl⟩

/-- The diagrams of the family are those of the bends. -/
theorem family_diagram (X : V) (f : X ⟶ X) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    (family X f).diagram u hu = diagram X f u hu :=
  ((family X f).eq_diagram (D := diagram X f u hu) hu rfl).symm

/-- The graph of space with the straight leg. -/
abbrev straight (X : V) (f : X ⟶ X) : InManifold V spaceManifoldOrientation :=
  spaceGraph (diagram X f 0 (left_mem_Icc.2 zero_le_one))

/-- The graph of space with the bent leg. -/
abbrev bent (X : V) (f : X ⟶ X) : InManifold V spaceManifoldOrientation :=
  spaceGraph (diagram X f 1 (right_mem_Icc.2 zero_le_one))

/-- The derivative at `0` of a smooth function that vanishes on one side of `0` vanishes. -/
theorem deriv_eq_zero_of_side {S : Set ℝ} (hS : IsOpen S) [(𝓝[S] (0 : ℝ)).NeBot] {h : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (h0 : ∀ᶠ s in 𝓝[S] 0, h s = 0) :
    deriv h 0 = 0 ∧ deriv (deriv h) 0 = 0 := by
  have key : ∀ {g : ℝ → ℝ}, ContDiff ℝ ∞ g → (∀ᶠ s in 𝓝[S] 0, g s = 0) →
      (∀ᶠ s in 𝓝[S] 0, deriv g s = 0) ∧ deriv g 0 = 0 := by
    intro g hg hg0
    have h1 : ∀ᶠ s in 𝓝[S] 0, deriv g s = 0 := by
      filter_upwards [eventually_eventually_nhdsWithin.2 hg0, self_mem_nhdsWithin] with s hs hsS
      rw [hS.nhdsWithin_eq hsS] at hs
      rw [EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)) hs, deriv_const]
    refine ⟨h1, tendsto_nhds_unique (l := 𝓝[S] (0 : ℝ))
      ((hg.continuous_deriv (by simp)).continuousAt.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' ?_)⟩
    filter_upwards [h1] with s hs using hs.symm
  obtain ⟨h1, h2⟩ := key hh h0
  exact ⟨h2, (key (contDiff_infty_iff_deriv.1 hh).2 h1).2⟩

/-- Near the height `2 / 3` the bend dominates the square of the height above it. -/
theorem sq_le_bend {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hz : 1 / 2 < (strand 1 s).2.2) :
    ((strand 1 s).2.2 - 2 / 3) ^ 2 ≤ sin (π * s) ^ 2 / 4 := by
  simp only [strand] at hz ⊢
  have hS := sin_nonneg_of_mem hs
  have hS1 := sin_le_one (π * s)
  have hC := sin_sq_add_cos_sq (π * s)
  have hpos : 0 < cos (π * s) := by
    by_contra hneg
    nlinarith
  have hC1 := cos_le_one (π * s)
  rw [show sin (π * s) ^ 2 / 4 = (sin (π * s) / 2) ^ 2 by ring]
  apply sq_le_sq'
  · nlinarith
  · nlinarith

/-- No diffeomorphism of space carries the straight graph onto the bent one. -/
theorem not_carries (X : V) (f : X ⟶ X)
    (e : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ)) :
    ¬ InManifold.Carries e (straight X f) (bent X f) := by
  intro hC
  set D₀ := diagram X f 0 (left_mem_Icc.2 zero_le_one)
  set D₁ := diagram X f 1 (right_mem_Icc.2 zero_le_one)
  have hsup : ∀ D : Diagram (Boundary.empty : Boundary V) Boundary.empty,
      (spaceGraph D).support = D.support := fun D =>
    (InManifold.Drawing.support_graph (spaceDrawing D)).trans (image_id _)
  have himg : e '' D₀.support = D₁.support := by
    rw [← hsup, ← hsup]
    exact hC.image_support
  -- the square of the coupon goes to itself, its top base to its top base
  have hsquare : ∃ ρ : unitSquare ≃ₜ unitSquare,
      (∀ q : unitSquare, e (plaque q) = plaque (ρ q)) ∧
      ∀ q : unitSquare, (q : ℝ × ℝ).2 = 1 → (ρ q : ℝ × ℝ).2 = 1 := by
    have hw : (id ∘ unitSquare.domRestrict plaque, Arrow.mk ((colouring X f).coupon 0)) ∈
        (straight X f).coupons :=
      ⟨_, ⟨(0 : Fin 1), rfl⟩, rfl, IsSameCoupon.refl _⟩
    obtain ⟨w', hw', -, hsame⟩ := hC.2.1 _ hw
    obtain ⟨_, ⟨c, rfl⟩, -, hsame'⟩ := hw'
    obtain ⟨ρ, hρ, hb, -⟩ := hsame'.trans hsame.symm
    exact ⟨ρ, hρ, fun q hq => (hb q).2.2 hq⟩
  obtain ⟨ρ, hρ, htop⟩ := hsquare
  have he : ContDiff ℝ ∞ e := contMDiff_iff_contDiff.1 e.contMDiff
  have hγ : ∀ u, ContDiff ℝ ∞ (strand u) := fun u =>
    contDiff_strand.comp (contDiff_const.prodMk contDiff_id)
  set γ := fun s => e (strand 0 s) with hγdef
  have hγs : ContDiff ℝ ∞ γ := he.comp (hγ 0)
  set g := fun s => (γ s).2.2 with hgdef
  set h := fun s => (γ s).1 - 1 / 2 with hhdef
  set k := fun s => (γ s).2.1 - 1 / 2 with hkdef
  have hgs : ContDiff ℝ ∞ g := contDiff_snd.comp (contDiff_snd.comp hγs)
  have hhs : ContDiff ℝ ∞ h := (contDiff_fst.comp hγs).sub contDiff_const
  have hks : ContDiff ℝ ∞ k := (contDiff_fst.comp (contDiff_snd.comp hγs)).sub contDiff_const
  -- the end of the leg stays on the top base
  have hmid : ((1 / 2 : ℝ), (1 : ℝ)) ∈ unitSquare := by
    constructor <;> norm_num
  have hp : strand 0 0 = plaque (1 / 2, 1) := by norm_num [strand, plaque_apply]
  have hg0 : g 0 = 2 / 3 := by
    simp only [hgdef, hγdef, hp]
    rw [hρ ⟨_, hmid⟩, plaque_apply]
    simp only [htop ⟨_, hmid⟩ rfl]
    norm_num
  have hh0 : h 0 = 0 := by
    simp only [hhdef, hγdef, hp]
    rw [hρ ⟨_, hmid⟩, plaque_apply]
    norm_num
  -- before the end the curve runs in the square
  have hsmall : ∀ᶠ s in 𝓝 (0 : ℝ), sin (π * s) ^ 2 < 1 / 2 ∧ 0 < cos (π * s) ∧
      -1 / 2 < sin (π * s) ∧ -1 < s ∧ s < 1 := by
    have h1 : Continuous fun s : ℝ => sin (π * s) := by fun_prop
    have h2 : Continuous fun s : ℝ => cos (π * s) := by fun_prop
    have h3 : ∀ᶠ s in 𝓝 (0 : ℝ), sin (π * s) ^ 2 < 1 / 2 :=
      (h1.pow 2).continuousAt.eventually_lt continuousAt_const (by simp)
    have h4 : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < cos (π * s) :=
      continuousAt_const.eventually_lt h2.continuousAt (by simp)
    have h5 : ∀ᶠ s in 𝓝 (0 : ℝ), -1 / 2 < sin (π * s) :=
      continuousAt_const.eventually_lt h1.continuousAt (by norm_num)
    filter_upwards [h3, h4, h5,
      Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) zero_lt_one] with s a b c d
      using ⟨a, b, c, d.1, d.2⟩
  have hleft : ∀ᶠ s in 𝓝[<] (0 : ℝ), h s = 0 := by
    filter_upwards [nhdsWithin_le_nhds hsmall, self_mem_nhdsWithin] with s hsm hs
    obtain ⟨h1, h2, h3, h4, -⟩ := hsm
    have hsneg : sin (π * s) < 0 :=
      sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_pos_of_neg pi_pos hs) (by nlinarith [pi_pos])
    have hC1 := cos_le_one (π * s)
    have hq : (2 * (1 / 4 + sin (π * s) ^ 2 / 2),
        1 / 2 + 3 * (cos (π * s) * (1 / 6 + sin (π * s) / 4))) ∈ unitSquare := by
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
    have heq : strand 0 s = plaque ((⟨_, hq⟩ : unitSquare) : ℝ × ℝ) := by
      simp only [strand, plaque_apply, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_⟩ <;> ring
    simp only [hhdef, hγdef, heq]
    rw [hρ ⟨_, hq⟩, plaque_apply]
    norm_num
  -- after the end it runs in the bent ribbon
  have hright : ∀ᶠ s in 𝓝[>] (0 : ℝ), k s - h s = 0 ∧ (g s - 2 / 3) ^ 2 - h s ≤ 0 := by
    have hgev : ∀ᶠ s in 𝓝 (0 : ℝ), 1 / 2 < g s :=
      continuousAt_const.eventually_lt hgs.continuous.continuousAt (by rw [hg0]; norm_num)
    filter_upwards [nhdsWithin_le_nhds hsmall, nhdsWithin_le_nhds hgev, self_mem_nhdsWithin]
      with s hsm hg hs
    obtain ⟨-, -, -, -, h5⟩ := hsm
    have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt hs, h5.le⟩
    have hmem : e (strand 0 s) ∈ D₁.support := by
      rw [← himg]
      exact mem_image_of_mem _ (Or.inl (mem_iUnion.2 ⟨(0 : Fin 1), mem_image_of_mem _ hsI⟩))
    rcases hmem with hm | hm
    · obtain ⟨r, s', hs', heq⟩ := mem_iUnion.1 hm
      replace heq : strand 1 s' = γ s := heq
      have hz : 1 / 2 < (strand 1 s').2.2 := by rw [heq]; exact hg
      have hle := sq_le_bend hs' hz
      have hx : (γ s).1 = 1 / 2 + sin (π * s') ^ 2 / 4 := by rw [← heq]; simp [strand]
      have hy : (γ s).2.1 = 1 / 2 + sin (π * s') ^ 2 / 4 := by rw [← heq]; rfl
      rw [heq] at hle
      simp only [hkdef, hhdef, hgdef, hx, hy]
      exact ⟨sub_self _, by linarith⟩
    · obtain ⟨c, q, hq, heq⟩ := mem_iUnion.1 hm
      replace heq : plaque q = e (strand 0 s) := heq
      have hpre : strand 0 s = plaque (ρ.symm ⟨q, hq⟩ : ℝ × ℝ) := by
        refine e.injective ?_
        show e _ = e _
        rw [hρ, ρ.apply_symm_apply]
        exact heq.symm
      have h0 := strand_eq_plaque hsI (ρ.symm ⟨q, hq⟩).2 hpre
      rcases sin_eq_zero_iff_of_mem hsI h0 with rfl | rfl
      · exact (lt_irrefl (0 : ℝ) hs).elim
      · exact absurd h5 (lt_irrefl 1)
  -- so the curve has velocity zero at the end
  obtain ⟨hh1, hh2⟩ := deriv_eq_zero_of_side isOpen_Iio hhs hleft
  have hk1 : deriv k 0 = 0 := by
    have h1 := (deriv_eq_zero_of_side isOpen_Ioi (hks.sub hhs) (hright.mono fun s hs => hs.1)).1
    rw [deriv_fun_sub (hks.differentiable (by simp) _) (hhs.differentiable (by simp) _), hh1] at h1
    linarith
  have hg1 : deriv g 0 = 0 := by
    set j := fun s => (g s - 2 / 3) ^ 2 - h s with hjdef
    have hjs : ContDiff ℝ ∞ j := ((hgs.sub contDiff_const).pow 2).sub hhs
    have hdg : Differentiable ℝ g := hgs.differentiable (by simp)
    have hdh : Differentiable ℝ h := hhs.differentiable (by simp)
    have hj1 : deriv j = fun s => 2 * (g s - 2 / 3) * deriv g s - deriv h s := by
      funext s
      have h1 := (((hdg s).hasDerivAt.sub_const (2 / 3)).pow 2).sub (hdh s).hasDerivAt
      refine h1.deriv.trans ?_
      push_cast
      ring
    have hdd : ∀ {φ : ℝ → ℝ}, ContDiff ℝ ∞ φ → HasDerivAt (deriv φ) (deriv (deriv φ) 0) 0 :=
      fun hφ => (((contDiff_infty_iff_deriv.1 hφ).2.differentiable (by simp)) 0).hasDerivAt
    have hj2 : deriv (deriv j) 0 = 2 * deriv g 0 ^ 2 := by
      rw [hj1]
      have h1 := ((((hdg 0).hasDerivAt.sub_const (2 / 3)).const_mul 2).mul (hdd hgs)).sub (hdd hhs)
      refine h1.deriv.trans ?_
      rw [hg0, hh2]
      ring
    by_contra hne
    have hmin : IsLocalMin j 0 := isLocalMin_of_deriv_deriv_pos
      (by rw [hj2]; exact mul_pos two_pos (lt_of_le_of_ne (sq_nonneg _)
        (Ne.symm (pow_ne_zero 2 hne))))
      (by rw [hj1]; simp [hg0, hh1]) hjs.continuous.continuousAt
    have hj0 : j 0 = 0 := by simp [hjdef, hg0, hh0]
    have hzero : ∀ᶠ s in 𝓝[>] (0 : ℝ), j s = 0 := by
      filter_upwards [nhdsWithin_le_nhds hmin, hright] with s hs hs'
      exact le_antisymm hs'.2 (hj0 ▸ hs)
    have h1 := (deriv_eq_zero_of_side isOpen_Ioi hjs hzero).2
    rw [hj2] at h1
    exact hne (pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (by linarith))
  have hvel : HasDerivAt γ (0, 0, 0) 0 := by
    have hd := ((hγs.differentiable (by simp)) 0).hasDerivAt
    suffices deriv γ 0 = (0, 0, 0) by rwa [this] at hd
    have hx : HasDerivAt h (deriv γ 0).1 0 :=
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt 0 hd).sub_const _
    have hyz := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt 0 hd
    have hy : HasDerivAt k (deriv γ 0).2.1 0 :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hyz).sub_const _
    have hz : HasDerivAt g (deriv γ 0).2.2 0 :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hyz
    exact Prod.ext (hx.deriv.symm.trans hh1)
      (Prod.ext (hy.deriv.symm.trans hk1) (hz.deriv.symm.trans hg1))
  have hback := ((contMDiff_iff_contDiff.1 e.symm.contMDiff).differentiable (by simp)
    (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hvel
  have hsymm : (⇑e.symm ∘ γ) = strand 0 := funext fun s => e.symm_apply_apply _
  rw [hsymm, Prod.mk_zero_zero, Prod.mk_zero_zero, map_zero] at hback
  have h3 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) (hback.unique (hasDerivAt_strand 0 0))
  simp at h3
  linarith [pi_pos]

end RibbonGraphB.BentLeg

end
