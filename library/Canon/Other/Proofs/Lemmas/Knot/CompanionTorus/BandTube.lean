import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.RimCollar
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.SphereFilling
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Manifold.SeifertFibred
import Canon.Other.Proofs.Lemmas.Manifold.SolidTorus.Extension
import Canon.Other.Proofs.Manifold.Tube

/-!
# The solid torus on the side of a compressing disc

A bicollared torus in the three-sphere that meets a thick disc in a band about a meridian bounds a
solid torus in which the disc is a meridian disc: cut along the disc, what remains is a ball by
Brown's theorem.

## Main results

* `Canon.exists_tube_of_band`
-/

noncomputable section

open Set Metric Topology Function Real

namespace Canon

open Manifold.CollaredDisc (direction)

namespace CompanionTorus

/-- The plane as the open disc of radius `1 + ρ`, the closed unit disc fixed. -/
def squash (ρ : ℝ) (w : ℂ) : ℂ := ((1 + ρ * (1 - (max 1 ‖w‖)⁻¹)) / max 1 ‖w‖) • w

theorem continuous_squash (ρ : ℝ) : Continuous (squash ρ) := by
  have h : ∀ w : ℂ, max 1 ‖w‖ ≠ 0 := fun w => ne_of_gt (lt_max_of_lt_left one_pos)
  unfold squash
  fun_prop (disch := exact fun w => h w)

theorem squash_of_le {ρ : ℝ} {w : ℂ} (h : ‖w‖ ≤ 1) : squash ρ w = w := by
  simp [squash, max_eq_left h]

theorem norm_squash {ρ : ℝ} (hρ : 0 ≤ ρ) (w : ℂ) :
    ‖squash ρ w‖ = if ‖w‖ ≤ 1 then ‖w‖ else 1 + ρ * (1 - ‖w‖⁻¹) := by
  split_ifs with h
  · rw [squash_of_le h]
  · push Not at h
    have h1 : 0 ≤ 1 - ‖w‖⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ h.le)
    rw [squash, max_eq_right h.le, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ (by positivity)]

theorem norm_squash_lt {ρ : ℝ} (hρ : 0 < ρ) (w : ℂ) : ‖squash ρ w‖ < 1 + ρ := by
  rw [norm_squash hρ.le]
  split_ifs with h
  · linarith
  · push Not at h
    nlinarith [inv_pos.2 (one_pos.trans h)]

theorem injective_squash {ρ : ℝ} (hρ : 0 < ρ) : Injective (squash ρ) := by
  intro v w h
  have hn := congrArg norm h
  rw [norm_squash hρ.le, norm_squash hρ.le] at hn
  have hlt : ∀ u : ℂ, 1 < ‖u‖ → 1 < 1 + ρ * (1 - ‖u‖⁻¹) := fun u hu => by
    nlinarith [inv_lt_one_of_one_lt₀ hu]
  have hvw : ‖v‖ = ‖w‖ := by
    split_ifs at hn with hv hw hw
    · exact hn
    · push Not at hw; linarith [hlt w hw]
    · push Not at hv; linarith [hlt v hv]
    · exact inv_inj.1 (by nlinarith)
  have hne : (1 + ρ * (1 - (max 1 ‖v‖)⁻¹)) / max 1 ‖v‖ ≠ 0 :=
    div_ne_zero (ne_of_gt (by
      nlinarith [inv_le_one_of_one_le₀ (le_max_left 1 ‖v‖)]))
      (ne_of_gt (lt_max_of_lt_left one_pos))
  unfold squash at h
  rw [← hvw] at h
  exact smul_right_injective ℂ hne h

/-- A continuous injective map of `S¹ × ℂ` into the three-sphere is an open embedding. -/
theorem isOpenEmbedding_of_injective_circle_prod {f : Circle × ℂ → SphereThree}
    (hf : Continuous f) (hinj : Injective f) : IsOpenEmbedding f := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  obtain ⟨i, hi⟩ := exists_isOpenEmbedding_circle_prod_complex
  refine .of_continuous_injective_isOpenMap hf hinj fun U hU => ?_
  let y₀ : SphereThree := f (1, 0)
  have hg : ∀ x, Function.extend i f (fun _ => y₀) (i x) = f x :=
    fun x => hi.injective.extend_apply _ _ x
  have h := (isOpen_image_and_subset_manifoldInterior
    (isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
      (M := SphereThree) manifoldInterior_eq_univ_of_chartedSpace)
    (hi.isOpenMap U hU) (f := Function.extend i f fun _ => y₀) ?_ ?_).1
  · rwa [← image_comp, show Function.extend i f (fun _ => y₀) ∘ i = f from funext hg] at h
  · rintro _ ⟨x, -, rfl⟩
    refine ContinuousAt.continuousWithinAt (hi.continuousAt_iff.1 ?_)
    rw [show Function.extend i f (fun _ => y₀) ∘ i = f from funext hg]
    exact hf.continuousAt
  · rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ h
    rw [hg, hg] at h
    rw [hinj h]

/-- The torus and a slab about the disc have a neighbourhood in `S¹ × ℂ` that is embedded in the
three-sphere, the torus by `e` and the slab by `d`. -/
theorem exists_injOn_nhd {e e' : Torus × ℝ → SphereThree} {d : ℂ × ℝ → SphereThree}
    (he : IsOpenEmbedding e) (hd : IsOpenEmbedding d)
    (hmeet : ∀ p, d p ∈ range (fun x => e (x, 0)) ↔ ‖p.1‖ = 1)
    (he'c : Continuous e') (he'i : Injective e') (he'0 : ∀ x, e' (x, 0) = e (x, 0))
    {η : ℝ} (hη : 0 < η) (hη1 : η < 1) {b c : ℝ} (hb1 : b ≤ 1) (hc : 0 ≤ c) (hcb : c < b)
    (hagree : ∀ (z : Circle) (s t : ℝ), |s| ≤ b → |t| < η →
      e' ((Circle.exp s, z), t) = d ((1 - t) • (z : ℂ), s)) :
    ∃ (F : Circle × ℂ → SphereThree) (U : Set (Circle × ℂ)) (ρ : ℝ),
      IsOpen U ∧ ContinuousOn F U ∧ InjOn F U ∧ 0 < ρ ∧
      (∀ p : Circle × ℂ, 1 ≤ ‖p.2‖ ∨ Real.arccos (p.1 : ℂ).re ≤ c → ‖p.2‖ ≤ 1 + ρ → p ∈ U) ∧
      (∀ x : Torus, F (x.1, (x.2 : ℂ)) = e (x, 0)) ∧ ∀ w, F (1, w) = d (w, 0) := by
  classical
  have hπ := Real.pi_gt_three
  -- the distance of the first angle from the middle of the band
  let S : Circle → ℝ := fun z => Real.arccos (z : ℂ).re
  have hSc : Continuous S := Real.continuous_arccos.comp (by fun_prop)
  have hS : ∀ z : Circle, S z = |Complex.arg z| := arccos_re_coe
  -- the embedding near the boundary torus and the disc
  let F : Circle × ℂ → SphereThree := fun p =>
    if S p.1 < b then d (p.2, Complex.arg p.1) else e' ((p.1, direction p.2), 1 - ‖p.2‖)
  have hFd : ∀ p : Circle × ℂ, S p.1 < b → F p = d (p.2, Complex.arg p.1) := fun p h => if_pos h
  have hFe : ∀ p : Circle × ℂ, |1 - ‖p.2‖| < η → F p = e' ((p.1, direction p.2), 1 - ‖p.2‖) := by
    intro p hp
    simp only [F]
    split_ifs with h
    · rw [hS] at h
      have := hagree (direction p.2) (Complex.arg p.1) (1 - ‖p.2‖) (by linarith) hp
      rw [Circle.exp_arg, sub_sub_cancel, SolidTorus.norm_smul_direction] at this
      exact this.symm
    · rfl
  have hF1 : ∀ p : Circle × ℂ, ‖p.2‖ = 1 → F p = e ((p.1, direction p.2), 0) := fun p hp => by
    rw [hFe p (by simpa [hp] using hη), hp, sub_self, he'0]
  let Ω₁ : Set (Circle × ℂ) := {p | S p.1 < b}
  let Ω₂ : Set (Circle × ℂ) := {p | |1 - ‖p.2‖| < η}
  have hΩ₁ : IsOpen Ω₁ := isOpen_lt (hSc.comp continuous_fst) continuous_const
  have hΩ₂ : IsOpen Ω₂ :=
    isOpen_lt (f := fun p : Circle × ℂ => |1 - ‖p.2‖|) (by fun_prop) continuous_const
  have hcont : ∀ p ∈ Ω₁ ∪ Ω₂, ContinuousAt F p := by
    rintro p (hp | hp)
    · refine ContinuousAt.congr ?_ (Filter.eventuallyEq_of_mem (hΩ₁.mem_nhds hp)
        fun q hq => (hFd q hq).symm)
      refine hd.continuous.continuousAt.comp (continuous_snd.continuousAt.prodMk ?_)
      refine (continuousAt_arg_coe ?_).comp (f := fun q : Circle × ℂ => q.1) (by fun_prop)
      have h' : |Complex.arg (p.1 : ℂ)| < b := hS p.1 ▸ hp
      linarith
    · refine ContinuousAt.congr ?_ (Filter.eventuallyEq_of_mem (hΩ₂.mem_nhds hp)
        fun q hq => (hFe q hq).symm)
      have hne : p.2 ≠ 0 := fun h0 => by
        simp only [Ω₂, mem_ofPred_eq, h0, norm_zero, sub_zero, abs_one] at hp
        linarith
      refine he'c.continuousAt.comp
        ((continuous_fst.continuousAt.prodMk ?_).prodMk (by fun_prop))
      exact (SolidTorus.continuousOn_direction.continuousAt (isOpen_ne.mem_nhds hne)).comp
        continuous_snd.continuousAt
  -- it is injective near the torus and the middle of the slab
  let C₀ : Set (Circle × ℂ) := {p | ‖p.2‖ = 1} ∪ {p | S p.1 ≤ c ∧ ‖p.2‖ ≤ 1}
  have hC₀Ω : C₀ ⊆ Ω₁ ∪ Ω₂ := by
    rintro p (hp | hp)
    · exact Or.inr (by simpa [Ω₂, show ‖p.2‖ = 1 from hp] using hη)
    · exact Or.inl (hp.1.trans_lt hcb)
  have hC₀c : IsCompact C₀ := by
    refine IsCompact.of_isClosed_subset (isCompact_univ.prod (isCompact_closedBall (0 : ℂ) 1))
      ((isClosed_eq (f := fun p : Circle × ℂ => ‖p.2‖) (by fun_prop) continuous_const).union
        ((isClosed_le (hSc.comp continuous_fst) continuous_const).inter
          (isClosed_le (f := fun p : Circle × ℂ => ‖p.2‖) (by fun_prop) continuous_const))) ?_
    rintro p (hp | hp)
    · exact ⟨trivial, by simp [show ‖p.2‖ = 1 from hp]⟩
    · exact ⟨trivial, by simpa using hp.2⟩
  have hin : ∀ p : Circle × ℂ, S p.1 ≤ c → ‖p.2‖ < 1 →
      F p ∉ range fun x => e (x, 0) := fun p hp hp' => by
    rw [hFd p (hp.trans_lt hcb), hmeet]
    exact hp'.ne
  have hC₀i : InjOn F C₀ := by
    intro p hp q hq h
    by_cases hp1 : ‖p.2‖ = 1 <;> by_cases hq1 : ‖q.2‖ = 1
    · rw [hF1 p hp1, hF1 q hq1] at h
      obtain ⟨h1, h2⟩ := Prod.mk.inj (Prod.mk.inj (he.injective h)).1
      refine Prod.ext h1 ?_
      rw [← SolidTorus.norm_smul_direction p.2, ← SolidTorus.norm_smul_direction q.2, hp1, hq1, h2]
    · obtain ⟨hq', hq''⟩ := hq.resolve_left hq1
      exact absurd ⟨_, (hF1 p hp1).symm.trans h⟩ (hin q hq' (hq''.lt_of_ne hq1))
    · obtain ⟨hp', hp''⟩ := hp.resolve_left hp1
      exact absurd ⟨_, (hF1 q hq1).symm.trans h.symm⟩ (hin p hp' (hp''.lt_of_ne hp1))
    · rw [hFd p ((hp.resolve_left hp1).1.trans_lt hcb),
        hFd q ((hq.resolve_left hq1).1.trans_lt hcb)] at h
      obtain ⟨h1, h2⟩ := Prod.mk.inj (hd.injective h)
      exact Prod.ext (by rw [← Circle.exp_arg p.1, h2, Circle.exp_arg]) h1
  have hloc : ∀ p ∈ C₀, ∃ u ∈ 𝓝 p, InjOn F u := fun p hp => by
    rcases hC₀Ω hp with h | h
    · refine ⟨Ω₁, hΩ₁.mem_nhds h, fun q hq q' hq' he => ?_⟩
      rw [hFd q hq, hFd q' hq'] at he
      obtain ⟨h1, h2⟩ := Prod.mk.inj (hd.injective he)
      exact Prod.ext (by rw [← Circle.exp_arg q.1, h2, Circle.exp_arg]) h1
    · refine ⟨Ω₂, hΩ₂.mem_nhds h, fun q hq q' hq' he => ?_⟩
      rw [hFe q hq, hFe q' hq'] at he
      obtain ⟨h1, h2⟩ := Prod.mk.inj (he'i he)
      obtain ⟨h3, h4⟩ := Prod.mk.inj h1
      refine Prod.ext h3 ?_
      rw [← SolidTorus.norm_smul_direction q.2, ← SolidTorus.norm_smul_direction q'.2, h4,
        show ‖q.2‖ = ‖q'.2‖ by linarith]
  obtain ⟨U', hU', hU'i⟩ := hC₀i.exists_mem_nhdsSet hC₀c (fun p hp => hcont p (hC₀Ω hp)) hloc
  obtain ⟨U'', hU''o, hC₀U, hU''U⟩ := mem_nhdsSet_iff_exists.1 hU'
  let U := U'' ∩ (Ω₁ ∪ Ω₂)
  have hUo : IsOpen U := hU''o.inter (hΩ₁.union hΩ₂)
  have hUi : InjOn F U := hU'i.mono (inter_subset_left.trans hU''U)
  have hUc : ContinuousOn F U := fun p hp => (hcont p hp.2).continuousWithinAt
  obtain ⟨ρ, hρ, hρU⟩ :=
    hC₀c.exists_cthickening_subset_open hUo (subset_inter hC₀U hC₀Ω)
  have hnear : ∀ p : Circle × ℂ, 1 ≤ ‖p.2‖ → ‖p.2‖ ≤ 1 + ρ → p ∈ U := fun p h1 h2 => by
    refine hρU (mem_cthickening_of_dist_le p (p.1, (direction p.2 : ℂ)) ρ _
      (Or.inl (Circle.norm_coe _)) ?_)
    have : p.2 - direction p.2 = (‖p.2‖ - 1) • (direction p.2 : ℂ) := by
      rw [sub_smul, one_smul, SolidTorus.norm_smul_direction]
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm, this, norm_smul,
      Circle.norm_coe, mul_one, Real.norm_of_nonneg (by linarith)]
    linarith
  have hnear' : ∀ p : Circle × ℂ, S p.1 ≤ c → ‖p.2‖ ≤ 1 + ρ → p ∈ U := fun p h1 h2 => by
    rcases le_or_gt ‖p.2‖ 1 with h | h
    · exact ⟨hC₀U (Or.inr ⟨h1, h⟩), hC₀Ω (Or.inr ⟨h1, h⟩)⟩
    · exact hnear p h.le h2
  refine ⟨F, U, ρ, hUo, hUc, hUi, hρ, fun p h h' => h.elim (fun h1 => hnear p h1 h')
    fun h1 => hnear' p h1 h', fun x => ?_, fun w => ?_⟩
  · rw [hF1 _ (Circle.norm_coe x.2), SolidTorus.direction_coe]
  · rw [hFd _ (by simpa [S] using hc.trans_lt hcb)]
    simp

/-- The circle cut open at `1`: an angle in `[c, 2π - c]` for the points at distance at least `c`
from `1`. -/
theorem exists_cutAngle {c : ℝ} (hc : 0 < c) :
    ∃ θ : Circle → ℝ, (∀ z, Circle.exp (θ z) = z) ∧
      ContinuousOn θ {z | c ≤ Real.arccos (z : ℂ).re} ∧
      ∀ z : Circle, c ≤ Real.arccos (z : ℂ).re → θ z ∈ Icc c (2 * π - c) ∧
        (Real.arccos (z : ℂ).re = c → θ z = c ∨ θ z = 2 * π - c) := by
  let θ : Circle → ℝ := fun z => π + Complex.arg (-(z : ℂ))
  have hθexp : ∀ z, Circle.exp (θ z) = z := fun z => Subtype.ext (by
    have h := Circle.coe_exp (θ z)
    rw [h, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
    have := Complex.norm_mul_exp_arg_mul_I (-(z : ℂ))
    rw [norm_neg, Circle.norm_coe, Complex.ofReal_one, one_mul] at this
    rw [this]; ring)
  refine ⟨θ, hθexp, fun z hz => ?_, fun z hz => ?_⟩
  · refine (continuousAt_const.add (ContinuousAt.comp (f := fun q : Circle => -(q : ℂ))
      (Complex.continuousAt_arg ?_) (by fun_prop))).continuousWithinAt
    by_contra hs
    rw [Complex.mem_slitPlane_iff] at hs
    push Not at hs
    obtain ⟨hs1, hs2⟩ := hs
    simp only [Complex.neg_re, Left.neg_nonpos_iff] at hs1
    simp only [Complex.neg_im, neg_eq_zero] at hs2
    have hn := Circle.normSq_coe z
    rw [Complex.normSq_apply, hs2] at hn
    have h0 : Real.arccos (z : ℂ).re = 0 := Real.arccos_eq_zero.2 (by nlinarith)
    linarith [show c ≤ Real.arccos (z : ℂ).re from hz]
  · have h1 : 0 < θ z ∧ θ z ≤ 2 * π :=
      ⟨by linarith [Complex.neg_pi_lt_arg (-(z : ℂ))], by linarith [Complex.arg_le_pi (-(z : ℂ))]⟩
    rcases le_or_gt (θ z) π with h | h
    · have := arccos_re_exp (s := θ z) (by rw [abs_of_pos h1.1]; exact h)
      rw [hθexp, abs_of_pos h1.1] at this
      exact ⟨⟨by linarith, by linarith⟩, fun h' => Or.inl (by linarith)⟩
    · have := arccos_re_exp (s := θ z - 2 * π) (by rw [abs_le]; constructor <;> linarith)
      rw [Circle.exp_sub_two_pi, hθexp, abs_of_nonpos (by linarith)] at this
      exact ⟨⟨by linarith, by linarith⟩, fun h' => Or.inr (by linarith)⟩

end CompanionTorus

open CompanionTorus

variable {e : Torus × ℝ → SphereThree} {d : ℂ × ℝ → SphereThree}

/-- The case of the standard band in the proof of `exists_tube_of_band`. -/
theorem exists_tube_of_standard_band (he : IsOpenEmbedding e) (hd : IsOpenEmbedding d)
    (hmeet : ∀ p, d p ∈ range (fun x => e (x, 0)) ↔ ‖p.1‖ = 1) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hband : ∀ (z : Circle) (s : ℝ), |s| ≤ a → d (z, s) = e ((Circle.exp s, z), 0)) :
    ∃ σ : SolidTorus → SphereThree, IsTube σ ∧
      (∀ x, σ (SolidTorus.boundaryMap x) = e (x, 0)) ∧
      ∀ w : ClosedDisc, σ (1, w) = d ((w : ℂ), 0) := by
  classical
  obtain ⟨e', he'c, he'i, he'0, η, hη, hη1, hagree⟩ :=
    exists_collar_of_band he hd hmeet ha ha1 hband
  have hπ := Real.pi_gt_three
  obtain ⟨c, hc, hc1, hca⟩ : ∃ c : ℝ, 0 < c ∧ c < 1 ∧ c < a / 2 :=
    ⟨a / 4, by linarith, by linarith, by linarith⟩
  obtain ⟨F, U, ρ, hUo, hUc, hUi, hρ, hU, hFe, hFd⟩ :=
    exists_injOn_nhd he hd hmeet he'c he'i he'0 hη hη1 (by linarith) hc.le hca hagree
  let S : Circle → ℝ := fun z => Real.arccos (z : ℂ).re
  have hSc : Continuous S := Real.continuous_arccos.comp (by fun_prop)
  have hS : ∀ z : Circle, S z = |Complex.arg z| := arccos_re_coe
  have hSexp : ∀ s, |s| ≤ π → S (Circle.exp s) = |s| := fun s hs => arccos_re_exp hs
  let C₀ : Set (Circle × ℂ) := {p | ‖p.2‖ = 1} ∪ {p | S p.1 ≤ c ∧ ‖p.2‖ ≤ 1}
  have hC₀U : C₀ ⊆ U := fun p hp => hp.elim
    (fun h => hU p (Or.inl (show ‖p.2‖ = 1 from h).ge) (by linarith [show ‖p.2‖ = 1 from h]))
    fun h => hU p (Or.inr h.1) (by linarith [h.2])
  -- the connected set left outside
  let A : Set (Circle × ℂ) := (Circle.exp '' Ioo (-c) c) ×ˢ ball (0 : ℂ) (1 + ρ)
  let R : Set (Circle × ℂ) := {p | 1 < ‖p.2‖ ∧ ‖p.2‖ < 1 + ρ}
  have hAS : ∀ p ∈ A, S p.1 < c := by
    rintro ⟨_, w⟩ ⟨⟨s, hs, rfl⟩, -⟩
    rw [hSexp s (by rw [abs_le]; constructor <;> linarith [hs.1, hs.2])]
    exact abs_lt.2 hs
  have hPU : A ∪ R ⊆ U := by
    rintro p (hp | hp)
    · exact hU p (Or.inr (hAS p hp).le) (mem_ball_zero_iff.1 hp.2).le
    · exact hU p (Or.inl hp.1.le) hp.2.le
  have hP : IsPreconnected (A ∪ R) := by
    refine IsPreconnected.union (1, ((1 + ρ / 2 : ℝ) : ℂ)) ?_ ?_ ?_ ?_
    · refine ⟨⟨0, by simp [hc], Circle.exp_zero⟩, mem_ball_zero_iff.2 ?_⟩
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
    · show 1 < ‖((1 + ρ / 2 : ℝ) : ℂ)‖ ∧ _
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      constructor <;> linarith
    · exact (isPreconnected_Ioo.image _ Circle.exp.continuous.continuousOn).prod
        (convex_ball _ _).isPreconnected
    · have hR : R = (fun q : Circle × Circle × ℝ => (q.1, q.2.2 • (q.2.1 : ℂ))) ''
          (univ ×ˢ univ ×ˢ Ioo 1 (1 + ρ)) := by
        ext p
        constructor
        · intro hp
          exact ⟨(p.1, direction p.2, ‖p.2‖), ⟨trivial, trivial, hp⟩,
            Prod.ext rfl (SolidTorus.norm_smul_direction _)⟩
        · rintro ⟨q, ⟨-, -, hq⟩, rfl⟩
          show 1 < ‖q.2.2 • (q.2.1 : ℂ)‖ ∧ ‖q.2.2 • (q.2.1 : ℂ)‖ < 1 + ρ
          rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (by linarith [hq.1])]
          exact hq
      rw [hR]
      exact (isPreconnected_univ.prod (isPreconnected_univ.prod isPreconnected_Ioo)).image _
        (by fun_prop)
  -- the complement of the slab is a ball
  let q : ℂ × ℝ → Circle × ℂ := fun p => (Circle.exp p.2, p.1)
  let K : Set (ℂ × ℝ) := closedBall (0 : ℂ) 1 ×ˢ Icc c (2 * π - c)
  have hcK : c < 2 * π - c := by linarith
  have hKfr : ∀ p, p ∈ frontier K → p ∈ K ∧ (‖p.1‖ = 1 ∨ p.2 = c ∨ p.2 = 2 * π - c) := by
    intro p hp
    refine ⟨(isClosed_closedBall.prod isClosed_Icc).frontier_subset hp, ?_⟩
    rw [frontier_prod_eq, closure_closedBall, frontier_closedBall _ one_ne_zero,
      closure_Icc, frontier_Icc hcK.le] at hp
    rcases hp with hp | hp
    · exact Or.inr hp.2
    · exact Or.inl (mem_sphere_zero_iff_norm.1 hp.1)
  have hKS : ∀ p, p ∈ K → c ≤ S (Circle.exp p.2) := fun p hp => by
    rcases le_or_gt p.2 π with h | h
    · rw [hSexp _ (by rw [abs_of_nonneg (hc.le.trans hp.2.1)]; exact h),
        abs_of_nonneg (hc.le.trans hp.2.1)]
      exact hp.2.1
    · rw [show Circle.exp p.2 = Circle.exp (p.2 - 2 * π) by rw [Circle.exp_sub_two_pi],
        hSexp _ (by rw [abs_le]; constructor <;> linarith [hp.2.2]),
        abs_of_nonpos (by linarith [hp.2.2])]
      linarith [hp.2.2]
  have hfrS : ∀ p ∈ frontier K, q p ∈ C₀ ∧ q p ∉ A ∪ R := by
    intro p hp
    obtain ⟨hpK, hp'⟩ := hKfr p hp
    have h1 : ‖p.1‖ ≤ 1 := mem_closedBall_zero_iff.1 hpK.1
    refine ⟨?_, fun h => h.elim (fun hA => (hAS _ hA).not_ge (hKS p hpK)) fun hR => ?_⟩
    · rcases hp' with h | h | h
      · exact Or.inl h
      · refine Or.inr ⟨?_, h1⟩
        show S (Circle.exp p.2) ≤ c
        rw [hSexp _ (by rw [h, abs_of_pos hc]; linarith), h, abs_of_pos hc]
      · refine Or.inr ⟨?_, h1⟩
        show S (Circle.exp p.2) ≤ c
        rw [h, show Circle.exp (2 * π - c) = Circle.exp (-c) by
          rw [← Circle.exp_sub_two_pi]; congr 1; ring,
          hSexp _ (by rw [abs_neg, abs_of_pos hc]; linarith), abs_neg, abs_of_pos hc]
    · exact h1.not_gt hR.1
  let N : Set (ℂ × ℝ) := {p | p.2 ∈ Ioo 0 (2 * π)} ∩ q ⁻¹' U
  obtain ⟨ψ, hψc, hψi, hψF, hψC⟩ := exists_injOn_extension_of_frontier
    (F := ℂ × ℝ) (by simp) (K := K) ((isCompact_closedBall _ _).prod isCompact_Icc)
    ((convex_closedBall _ _).prod (convex_Icc _ _))
    ⟨(0, π), by
      rw [interior_prod_eq, interior_Icc, interior_closedBall _ one_ne_zero]
      exact ⟨by simp, by linarith, by linarith⟩⟩
    (N := N) ((isOpen_Ioo.preimage continuous_snd).inter (hUo.preimage (by fun_prop)))
    (fun p hp => ⟨⟨by linarith [(hKfr p hp).1.2.1], by linarith [(hKfr p hp).1.2.2]⟩,
      hC₀U (hfrS p hp).1⟩)
    (G := F ∘ q) (hUc.comp (by fun_prop) fun p hp => hp.2)
    (hUi.comp (fun p hp p' hp' h => Prod.ext (congrArg Prod.snd h) (by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h)
      have h0 : |(m : ℝ)| < 1 := by
        rw [abs_lt]; constructor <;> nlinarith [hp.1.1, hp.1.2, hp'.1.1, hp'.1.2]
      rw [Int.abs_lt_one_iff.1 (by exact_mod_cast h0 : |m| < 1)] at hm
      simpa using hm)) fun p hp => hp.2)
    (hP.image F (hUc.mono hPU)) ((Nonempty.image F
      ⟨((1 : Circle), (0 : ℂ)), Or.inl ⟨⟨0, by simp [hc], Circle.exp_zero⟩, by simp; linarith⟩⟩))
    (by
      refine disjoint_left.2 ?_
      rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', h⟩
      exact (hfrS p' hp').2 (hUi (hC₀U (hfrS p' hp').1) (hPU hp) h ▸ hp))
  -- the solid torus
  obtain ⟨θ, hθexp, hθc, hθ⟩ := exists_cutAngle hc
  have hθI : ∀ z, c ≤ S z → θ z ∈ Icc c (2 * π - c) := fun z hz => (hθ z hz).1
  let f : Circle × ℂ → SphereThree := fun p =>
    if ‖p.2‖ ≤ 1 ∧ c ≤ S p.1 then ψ (p.2, θ p.1) else F p
  let V : Set (Circle × ℂ) := {p | ‖p.2‖ < 1 + ρ}
  have hmem : ∀ p : Circle × ℂ, ‖p.2‖ ≤ 1 ∧ c ≤ S p.1 → (p.2, θ p.1) ∈ K := fun p hp =>
    ⟨mem_closedBall_zero_iff.2 hp.1, hθI _ hp.2⟩
  have hout : ∀ p ∈ V, ¬ (‖p.2‖ ≤ 1 ∧ c ≤ S p.1) → p ∈ A ∪ R := fun p hp h => by
    rcases le_or_gt ‖p.2‖ 1 with h1 | h1
    · have h2 : |Complex.arg (p.1 : ℂ)| < c := hS p.1 ▸ not_le.1 fun h2 => h ⟨h1, h2⟩
      exact Or.inl ⟨⟨_, abs_lt.1 h2, Circle.exp_arg _⟩, mem_ball_zero_iff.2 hp⟩
    · exact Or.inr ⟨h1, hp⟩
  have hedge : ∀ p : Circle × ℂ, ‖p.2‖ ≤ 1 ∧ c ≤ S p.1 → ‖p.2‖ = 1 ∨ S p.1 = c →
      ψ (p.2, θ p.1) = F p := fun p hp hp' => by
    have hfrK : (p.2, θ p.1) ∈ frontier K := by
      rw [frontier_prod_eq, closure_closedBall, frontier_closedBall _ one_ne_zero, closure_Icc,
        frontier_Icc hcK.le]
      rcases hp' with h | h
      · exact Or.inr ⟨mem_sphere_zero_iff_norm.2 h, hθI _ hp.2⟩
      · exact Or.inl ⟨mem_closedBall_zero_iff.2 hp.1, (hθ _ hp.2).2 h⟩
    rw [hψF hfrK]
    simp only [Function.comp_apply, q, hθexp]
  have hfc : ContinuousOn f V := by
    have hclosed : IsClosed {p : Circle × ℂ | ‖p.2‖ ≤ 1 ∧ c ≤ S p.1} :=
      (isClosed_le (f := fun p : Circle × ℂ => ‖p.2‖) (by fun_prop) continuous_const).inter
        (isClosed_le continuous_const (hSc.comp continuous_fst))
    have hcl : closure {p : Circle × ℂ | ¬ (‖p.2‖ ≤ 1 ∧ c ≤ S p.1)} ⊆
        {p | 1 ≤ ‖p.2‖} ∪ {p | S p.1 ≤ c} :=
      closure_minimal (fun p hp => (not_and_or.1 hp).imp (fun h => (not_le.1 h).le)
        fun h => (not_le.1 h).le) ((isClosed_le continuous_const (by fun_prop)).union
          (isClosed_le (hSc.comp continuous_fst) continuous_const))
    refine ContinuousOn.if (fun p hp => ?_) ?_ ?_
    · have h1 := hclosed.frontier_subset hp.2
      have h2 := hcl (by
        have := hp.2
        rw [← frontier_compl] at this
        exact frontier_subset_closure this)
      exact hedge p h1 (h2.imp (fun h => le_antisymm h1.1 h) fun h => le_antisymm h h1.2)
    · rw [hclosed.closure_eq]
      exact hψc.comp (ContinuousOn.prodMk (by fun_prop)
        (hθc.comp continuousOn_fst fun p hp => hp.2.2)) fun p hp => hmem p hp.2
    · refine hUc.mono fun p hp => ?_
      exact hU p (hcl hp.2) (le_of_lt hp.1)
  have hfi : InjOn f V := by
    intro p hp p' hp' h
    simp only [f] at h
    split_ifs at h with h1 h2 h2
    · obtain ⟨ha, hb⟩ := Prod.mk.inj (hψi (hmem p h1) (hmem p' h2) h)
      exact Prod.ext (by rw [← hθexp p.1, hb, hθexp]) ha
    · exact absurd ⟨_, hout p' hp' h2, rfl⟩
        (hψC.notMem_of_mem_left ⟨_, hmem p h1, h⟩)
    · exact absurd ⟨_, hout p hp h1, rfl⟩
        (hψC.notMem_of_mem_left ⟨_, hmem p' h2, h.symm⟩)
    · exact hUi (hPU (hout p hp h1)) (hPU (hout p' hp' h2)) h
  have hV : ∀ p : Circle × ℂ, (p.1, squash ρ p.2) ∈ V := fun p => norm_squash_lt hρ _
  let g : Circle × ℂ → SphereThree := fun p => f (p.1, squash ρ p.2)
  have hg : IsOpenEmbedding g := isOpenEmbedding_of_injective_circle_prod
    (hfc.comp_continuous (continuous_fst.prodMk ((continuous_squash ρ).comp continuous_snd)) hV)
    fun p p' h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj (hfi (hV p) (hV p') h)
      exact Prod.ext h1 (injective_squash hρ h2)
  refine ⟨fun p => g (p.1, p.2), ⟨g, hg, fun p => rfl⟩, fun x => ?_, fun w => ?_⟩
  · simp only [g, SolidTorus.boundaryMap]
    rw [squash_of_le (Circle.norm_coe _).le]
    have : f (x.1, (x.2 : ℂ)) = F (x.1, (x.2 : ℂ)) := by
      simp only [f]
      split_ifs with h
      · exact hedge (x.1, (x.2 : ℂ)) h (Or.inl (Circle.norm_coe x.2))
      · rfl
    rw [this, hFe]
  · have h0 : S (1 : Circle) = 0 := by simp [S]
    simp only [g, squash_of_le (mem_closedBall_zero_iff.1 w.2)]
    simp only [f]
    rw [if_neg (fun h => by rw [h0] at h; linarith [h.2]), hFd]

/-- A bicollared torus in the three-sphere that meets a thick disc in a band about a meridian,
read by a homeomorphism `g` of the torus, bounds a solid torus with the disc as meridian disc. -/
theorem exists_tube_of_band (he : IsOpenEmbedding e) (hd : IsOpenEmbedding d)
    (hmeet : ∀ p, d p ∈ range (fun x => e (x, 0)) ↔ ‖p.1‖ = 1) (g : Torus ≃ₜ Torus) {a : ℝ}
    (ha : 0 < a)
    (hband : ∀ (z : Circle) (s : ℝ), |s| ≤ a → d (z, s) = e (g (Circle.exp s, z), 0)) :
    ∃ σ : SolidTorus → SphereThree, IsTube σ ∧
      (∀ x, σ (SolidTorus.boundaryMap x) = e (g x, 0)) ∧
      ∀ w : ClosedDisc, σ (1, w) = d ((w : ℂ), 0) := by
  refine exists_tube_of_standard_band (e := fun p => e (g p.1, p.2))
    (he.comp (g.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding) hd (fun p => ?_)
    (lt_min ha one_pos) (min_le_right _ _) fun z s hs => hband z s (hs.trans (min_le_left _ _))
  rw [← hmeet p, ← g.surjective.range_comp fun x => e (x, 0)]
  rfl

end Canon

end
