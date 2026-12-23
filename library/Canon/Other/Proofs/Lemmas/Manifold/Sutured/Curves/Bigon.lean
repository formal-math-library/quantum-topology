import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarRegion
import Canon.Other.Proofs.Lemmas.Topology.Plane.DiscHalves

/-!
# Bigons of two sets of curves

A bigon is an embedded closed disc whose rim consists of an arc in a first set followed by an arc
in a second one. A disc whose rim is the union of two arcs with common ends is a bigon after a
change of parameter.

## Main definitions

* `Canon.Sutured.IsBigon`, `Canon.Sutured.HasBigon`
* `Canon.Sutured.NoTrivialCircle`: no closed curve in a set bounds a disc.

## Main results

* `Canon.Sutured.exists_isBigon_param`, `Canon.Sutured.exists_isBigon_of_arcs`
-/

noncomputable section

open Set Metric Function Complex
open scoped Real

namespace Canon.Sutured

variable {X : Type*} [TopologicalSpace X] {U U' A A' B B' : Set X} {g : ℂ → X}

/-- A bigon: a disc whose rim is an arc in `A` followed by an arc in `B`. Nothing is asked of the
inside. -/
structure IsBigon (A B : Set X) (g : ℂ → X) : Prop where
  isDiscMap : IsDiscMap g
  upper : MapsTo g {z | ‖z‖ = 1 ∧ 0 ≤ z.im} A
  lower : MapsTo g {z | ‖z‖ = 1 ∧ z.im ≤ 0} B

/-- `A` and `B` have a bigon in `U`. -/
def HasBigon (U A B : Set X) : Prop :=
  ∃ g : ℂ → X, IsBigon A B g ∧ MapsTo g (closedBall 0 1) U

/-- No closed curve in `A` bounds a disc in `U`. -/
def NoTrivialCircle (U A : Set X) : Prop :=
  ∀ g : ℂ → X, IsDiscMap g → MapsTo g (closedBall 0 1) U → ¬ MapsTo g (sphere 0 1) A

/-- A bigon of smaller sets is one of larger sets. -/
theorem IsBigon.mono (h : IsBigon A B g) (hA : A ⊆ A') (hB : B ⊆ B') : IsBigon A' B' g :=
  ⟨h.isDiscMap, h.upper.mono_right hA, h.lower.mono_right hB⟩

/-- Larger sets have a bigon when smaller ones have. -/
theorem HasBigon.mono (h : HasBigon U A B) (hU : U ⊆ U') (hA : A ⊆ A') (hB : B ⊆ B') :
    HasBigon U' A' B' := by
  obtain ⟨g, hg, hgU⟩ := h
  exact ⟨g, hg.mono hA hB, hgU.mono_right hU⟩

/-- A bigon read in the conjugate parameter has its arcs exchanged. -/
theorem IsBigon.symm (h : IsBigon A B g) : IsBigon B A (g ∘ ⇑(starRingEnd ℂ)) :=
  ⟨h.isDiscMap.comp ⟨continuous_conj.continuousOn, (RingHom.injective _).injOn⟩
      fun z hz => by simpa using hz,
    fun z hz => h.lower ⟨by simpa using hz.1, by simpa using hz.2⟩,
    fun z hz => h.upper ⟨by simpa using hz.1, by simpa using hz.2⟩⟩

/-- Smaller sets have no trivial circle when larger ones have none. -/
theorem NoTrivialCircle.mono (h : NoTrivialCircle U' A') (hU : U ⊆ U') (hA : A ⊆ A') :
    NoTrivialCircle U A :=
  fun g hg hgU hgA => h g hg (hgU.mono_right hU) (hgA.mono_right hA)

/-- A disc whose rim is the union of two arcs with common ends is a bigon: after a change of
parameter the first arc is above, with the given parameter. -/
theorem exists_isBigon_param [T2Space X] {G : ℂ → X} (hG : IsDiscMap G) {a b : ℝ → X}
    (ha : ContinuousOn a (Icc 0 1)) (hb : ContinuousOn b (Icc 0 1))
    (hai : InjOn a (Icc 0 1)) (hbi : InjOn b (Icc 0 1)) (h0 : a 0 = b 0) (h1 : a 1 = b 1)
    (hab : ∀ t ∈ Ioo (0 : ℝ) 1, a t ∉ b '' Icc 0 1)
    (hs : a '' Icc 0 1 ∪ b '' Icc 0 1 = G '' sphere 0 1) :
    ∃ g : ℂ → X, IsBigon (a '' Icc 0 1) (b '' Icc 0 1) g ∧
      g '' closedBall 0 1 = G '' closedBall 0 1 ∧ g '' ball 0 1 = G '' ball 0 1 ∧
      ∀ s ∈ Icc (0 : ℝ) 1, g (Circle.exp (π * s)) = a s := by
  classical
  set R := invFunOn G (closedBall 0 1)
  have hR : ContinuousOn R (G '' closedBall 0 1) :=
    continuousOn_invFunOn (isCompact_closedBall _ _) hG.continuousOn hG.injOn
  have hin : G '' sphere 0 1 ⊆ G '' closedBall 0 1 := image_mono sphere_subset_closedBall
  have hRn : ∀ x ∈ G '' sphere 0 1, ‖R x‖ = 1 := by
    rintro _ ⟨z, hz, rfl⟩
    show ‖invFunOn G (closedBall 0 1) (G z)‖ = 1
    rw [hG.injOn.leftInvOn_invFunOn (sphere_subset_closedBall hz)]
    exact mem_sphere_zero_iff_norm.1 hz
  have hRi : InjOn R (G '' sphere 0 1) := fun x hx y hy e => by
    rw [← invFunOn_eq (hin hx), ← invFunOn_eq (hin hy)]
    exact congrArg G e
  have hA : MapsTo a (Icc 0 1) (G '' sphere 0 1) := fun t ht =>
    hs ▸ Or.inl (mem_image_of_mem a ht)
  have hB : MapsTo b (Icc 0 1) (G '' sphere 0 1) := fun t ht =>
    hs ▸ Or.inr (mem_image_of_mem b ht)
  set γ : ℝ → ℂ := fun t => if t ≤ 1 / 2 then R (a (2 * t)) else R (b (2 - 2 * t))
  have hγc : ContinuousOn γ (Icc 0 1) := by
    refine ContinuousOn.if (fun t ht => ?_) ?_ ?_
    · obtain ⟨-, ht⟩ := ht
      rw [show {a : ℝ | a ≤ 1 / 2} = Iic (1 / 2) from rfl, frontier_Iic] at ht
      rw [mem_singleton_iff.1 ht]
      norm_num
      rw [h1]
    · rw [show {a : ℝ | a ≤ 1 / 2} = Iic (1 / 2) from rfl, closure_Iic]
      have hm : MapsTo (fun t : ℝ => 2 * t) (Icc 0 1 ∩ Iic (1 / 2)) (Icc 0 1) := fun t ht =>
        ⟨by linarith [ht.1.1], by linarith [mem_Iic.1 ht.2]⟩
      exact hR.comp (ha.comp (by fun_prop) hm) fun t ht => hin (hA (hm ht))
    · rw [show {a : ℝ | ¬a ≤ 1 / 2} = Ioi (1 / 2) by ext; simp, closure_Ioi]
      have hm : MapsTo (fun t : ℝ => 2 - 2 * t) (Icc 0 1 ∩ Ici (1 / 2)) (Icc 0 1) := fun t ht =>
        ⟨by linarith [ht.1.2], by linarith [mem_Ici.1 ht.2]⟩
      exact hR.comp (hb.comp (by fun_prop) hm) fun t ht => hin (hB (hm ht))
  have hγn : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ = 1 := fun t ht => by
    by_cases h : t ≤ 1 / 2
    · simp only [γ, if_pos h]
      exact hRn _ (hA ⟨by linarith [ht.1], by linarith⟩)
    · simp only [γ, if_neg h]
      exact hRn _ (hB ⟨by linarith [ht.2], by linarith [not_le.1 h]⟩)
  have hγi : InjOn γ (Ico 0 1) := by
    have mixed : ∀ {s t : ℝ}, s ∈ Ico (0 : ℝ) 1 → t ∈ Ico (0 : ℝ) 1 → s ≤ 1 / 2 → ¬t ≤ 1 / 2 →
        γ s ≠ γ t := fun {s t} hs' ht hsh hth e => by
      simp only [γ, if_pos hsh, if_neg hth] at e
      have hsI : 2 * s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs'.1], by linarith⟩
      have htI : 2 - 2 * t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [not_le.1 hth]⟩
      have e' := hRi (hA hsI) (hB htI) e
      rcases eq_or_ne (2 * s) 0 with h | h
      · rw [h, h0] at e'
        linarith [hbi (left_mem_Icc.2 zero_le_one) htI e', ht.2]
      rcases eq_or_ne (2 * s) 1 with h' | h'
      · rw [h', h1] at e'
        linarith [hbi (right_mem_Icc.2 zero_le_one) htI e', not_le.1 hth]
      · exact hab _ ⟨lt_of_le_of_ne hsI.1 (Ne.symm h), lt_of_le_of_ne hsI.2 h'⟩
          (e' ▸ mem_image_of_mem b htI)
    intro s hs' t ht e
    by_cases hsh : s ≤ 1 / 2 <;> by_cases hth : t ≤ 1 / 2
    · simp only [γ, if_pos hsh, if_pos hth] at e
      have hsI : 2 * s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs'.1], by linarith⟩
      have htI : 2 * t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith⟩
      linarith [hai hsI htI (hRi (hA hsI) (hA htI) e)]
    · exact absurd e (mixed hs' ht hsh hth)
    · exact absurd e.symm (mixed ht hs' hth hsh)
    · simp only [γ, if_neg hsh, if_neg hth] at e
      have hsI : 2 - 2 * s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs'.2], by linarith [not_le.1 hsh]⟩
      have htI : 2 - 2 * t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [not_le.1 hth]⟩
      linarith [hbi hsI htI (hRi (hB hsI) (hB htI) e)]
  obtain ⟨Q, hQn, hQ⟩ := exists_radial_extension hγc hγn hγi (by simp [γ, h0]; norm_num)
  obtain ⟨hQb, -, hQcb⟩ := image_ball_of_norm_eq hQn
  have hQm : MapsTo Q (closedBall 0 1) (closedBall 0 1) := fun z hz => by simpa [hQn] using hz
  have hup : ∀ s ∈ Icc (0 : ℝ) 1, G (Q (Circle.exp (π * s))) = a s := fun s hs' => by
    rw [show π * s = 2 * π * (s / 2) by ring, hQ _ ⟨by linarith [hs'.1], by linarith [hs'.2]⟩]
    simp only [γ, if_pos (show s / 2 ≤ 1 / 2 by linarith [hs'.2]), mul_div_cancel₀ s two_ne_zero]
    exact invFunOn_eq (hin (hA hs'))
  have hdown : ∀ s ∈ Ioc (1 : ℝ) 2, G (Q (Circle.exp (π * s))) = b (2 - s) := fun s hs' => by
    rw [show π * s = 2 * π * (s / 2) by ring, hQ _ ⟨by linarith [hs'.1], by linarith [hs'.2]⟩]
    simp only [γ, if_neg (show ¬s / 2 ≤ 1 / 2 by linarith [hs'.1]), mul_div_cancel₀ s two_ne_zero]
    exact invFunOn_eq (hin (hB ⟨by linarith [hs'.2], by linarith [hs'.1]⟩))
  have hpar : ∀ z : ℂ, ‖z‖ = 1 → z = Circle.exp (π * (z.arg / π)) := fun z hz => by
    rw [mul_div_cancel₀ _ Real.pi_ne_zero, Circle.coe_exp]
    simpa [hz] using (norm_mul_exp_arg_mul_I z).symm
  refine ⟨G ∘ Q, ⟨hG.comp ⟨Q.continuous.continuousOn, Q.injective.injOn⟩ hQm,
    fun z hz => ?_, fun z hz => ?_⟩, by rw [image_comp, hQcb], by rw [image_comp, hQb], hup⟩
  · have harg : z.arg / π ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (arg_nonneg_iff.2 hz.2) Real.pi_pos.le, by
        rw [div_le_one₀ Real.pi_pos]
        exact arg_le_pi z⟩
    rw [comp_apply, hpar z hz.1, hup _ harg]
    exact mem_image_of_mem a harg
  · rw [comp_apply, hpar z hz.1]
    rcases lt_or_ge z.arg 0 with h | h
    · have hs' : z.arg / π + 2 ∈ Ioc (1 : ℝ) 2 :=
        ⟨by have := (lt_div_iff₀ Real.pi_pos).2 (by linarith [neg_pi_lt_arg z] :
              (-1 : ℝ) * π < z.arg); linarith,
          by linarith [div_nonpos_of_nonpos_of_nonneg h.le Real.pi_pos.le]⟩
      rw [show Circle.exp (π * (z.arg / π)) = Circle.exp (π * (z.arg / π + 2)) by
        rw [mul_add, mul_comm π 2, Circle.exp_add, Circle.exp_two_pi, mul_one], hdown _ hs']
      exact mem_image_of_mem b ⟨by linarith [hs'.2], by linarith [hs'.1]⟩
    · have him : z.im = 0 := le_antisymm hz.2 (arg_nonneg_iff.1 h)
      have hz' : z = 1 ∨ z = -1 := by
        have hre : |z.re| = 1 := by rw [Complex.abs_re_eq_norm.2 him, hz.1]
        rcases abs_eq zero_le_one |>.1 hre with h' | h'
        exacts [Or.inl (Complex.ext (by simp [h']) (by simp [him])),
          Or.inr (Complex.ext (by simp [h']) (by simp [him]))]
      rcases hz' with rfl | rfl
      · rw [arg_one, zero_div, hup 0 (left_mem_Icc.2 zero_le_one), h0]
        exact mem_image_of_mem b (left_mem_Icc.2 zero_le_one)
      · rw [arg_neg_one, div_self Real.pi_ne_zero, hup 1 (right_mem_Icc.2 zero_le_one), h1]
        exact mem_image_of_mem b (right_mem_Icc.2 zero_le_one)

/-- A disc whose rim is the union of two arcs with common ends is a bigon: after a change of
parameter the first arc is above and starts at `1`. -/
theorem exists_isBigon_of_arcs [T2Space X] {G : ℂ → X} (hG : IsDiscMap G) {a b : ℝ → X}
    (ha : ContinuousOn a (Icc 0 1)) (hb : ContinuousOn b (Icc 0 1))
    (hai : InjOn a (Icc 0 1)) (hbi : InjOn b (Icc 0 1)) (h0 : a 0 = b 0) (h1 : a 1 = b 1)
    (hab : ∀ t ∈ Ioo (0 : ℝ) 1, a t ∉ b '' Icc 0 1)
    (hs : a '' Icc 0 1 ∪ b '' Icc 0 1 = G '' sphere 0 1) :
    ∃ g : ℂ → X, IsBigon (a '' Icc 0 1) (b '' Icc 0 1) g ∧
      g '' closedBall 0 1 = G '' closedBall 0 1 ∧ g '' ball 0 1 = G '' ball 0 1 ∧
      g 1 = a 0 ∧ g (-1) = a 1 := by
  obtain ⟨g, hg, hcb, hball, harc⟩ := exists_isBigon_param hG ha hb hai hbi h0 h1 hab hs
  exact ⟨g, hg, hcb, hball, by simpa using harc 0 (left_mem_Icc.2 zero_le_one),
    by simpa [Circle.coe_exp, exp_pi_mul_I] using harc 1 (right_mem_Icc.2 zero_le_one)⟩

end Canon.Sutured
