/-
The solid torus or the ball of a torus with a thick compressing disc in an irreducible 3-manifold.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.SphereExtension
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.CutTorus

/-!
# A torus with a compressing disc in an irreducible 3-manifold

A bicollared torus that meets a thick disc in a band about an essential rim either bounds a solid
torus with the disc as meridian disc or lies in a ball: cut along the disc, the torus leaves a
sphere, and the ball that it bounds either misses the outer side of the torus or holds it. The
corners are rounded as in `Canon.exists_tube_of_standard_band`, which is the case of the 3-sphere.

## Main results

* `NormalSurfaces.CompressedTorus.exists_tube_or_ball_of_band`
* `NormalSurfaces.CompressedTorus.exists_tube_or_ball_of_thickDisc`
-/

noncomputable section

open Set Metric Topology Function Real
open Canon.Manifold.CollaredDisc (direction)
open Canon (SolidTorus)
open Canon.CompanionTorus (squash continuous_squash squash_of_le norm_squash_lt injective_squash
  exists_cutAngle)

namespace NormalSurfaces.CompressedTorus

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  {e : Canon.Torus × ℝ → X} {d : ℂ × ℝ → X}

omit [T2Space X] in
/-- A continuous injective map of an open solid torus into a 3-manifold is an open embedding. -/
theorem isOpenEmbedding_of_injective {f : Circle × ℂ → X} (hf : Continuous f) (hinj : Injective f) :
    IsOpenEmbedding f := by
  refine .of_continuous_injective_isOpenMap hf hinj fun U hU => isOpen_iff_forall_mem_open.2 ?_
  rintro _ ⟨⟨z, w⟩, hz, rfl⟩
  let q : ℝ × ℂ → Circle × ℂ := fun p => (Circle.exp p.1, p.2)
  have hq : Continuous q := by fun_prop
  let I : Set ℝ := Ioo (Complex.arg z - π) (Complex.arg z + π)
  have hI : InjOn q (I ×ˢ univ) := fun a ha b hb h => by
    refine Prod.ext ?_ (congrArg Prod.snd h :)
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h)
    have h0 : |(m : ℝ)| < 1 := by
      rw [abs_lt]
      constructor <;> nlinarith [ha.1.1, ha.1.2, hb.1.1, hb.1.2, Real.pi_pos]
    rw [Int.abs_lt_one_iff.1 (by exact_mod_cast h0 : |m| < 1)] at hm
    simpa using hm
  refine ⟨(f ∘ q) '' (I ×ˢ univ ∩ q ⁻¹' U), ?_,
    Canon.isOpen_image_of_injOn_of_chartedSpace (n := 3) (by simp)
      ((isOpen_Ioo.prod isOpen_univ).inter (hU.preimage hq)) (hf.comp hq).continuousOn
      (hinj.comp_injOn (hI.mono inter_subset_left)),
    ⟨(Complex.arg z, w), ⟨⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, trivial⟩, ?_⟩,
      ?_⟩⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨q p, hp.2, rfl⟩
  · simpa [q, Circle.exp_arg] using hz
  · simp [q, Circle.exp_arg]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] in
/-- The torus and a slab about the disc have a neighbourhood in the model solid torus that is
embedded, the torus by `e` and the slab by `d`. -/
theorem exists_injOn_nhd (hd : IsOpenEmbedding d)
    (hmeet : ∀ p, d p ∈ range (fun x => e (x, 0)) ↔ ‖p.1‖ = 1) {e' : Canon.Torus × ℝ → X}
    (he'c : Continuous e') (he'i : Injective e') (he'0 : ∀ x, e' (x, 0) = e (x, 0)) {η : ℝ}
    (hη : 0 < η) (hη1 : η < 1) {b c : ℝ} (hb1 : b ≤ 1) (hc : 0 ≤ c) (hcb : c < b)
    (hagree : ∀ (z : Circle) (s t : ℝ), |s| ≤ b → |t| < η →
      e' ((Circle.exp s, z), t) = d ((1 - t) • (z : ℂ), s)) :
    ∃ (F : Circle × ℂ → X) (U : Set (Circle × ℂ)) (ρ : ℝ),
      IsOpen U ∧ ContinuousOn F U ∧ InjOn F U ∧ 0 < ρ ∧
      (∀ p : Circle × ℂ, 1 ≤ ‖p.2‖ ∨ |Complex.arg p.1| ≤ c → ‖p.2‖ ≤ 1 + ρ → p ∈ U) ∧
      (∀ p : Circle × ℂ, ‖p.2‖ = 1 → F p = e ((p.1, direction p.2), 0)) ∧
      ∀ w, F (1, w) = d (w, 0) := by
  classical
  have hSc : Continuous fun z : Circle => |Complex.arg (z : ℂ)| :=
    ((Real.continuous_arccos.comp (by fun_prop : Continuous fun z : Circle => (z : ℂ).re))).congr
      fun z => Canon.CompanionTorus.arccos_re_coe z
  let F : Circle × ℂ → X := fun p =>
    if |Complex.arg p.1| < b then d (p.2, Complex.arg p.1)
    else e' ((p.1, direction p.2), 1 - ‖p.2‖)
  let Ω₁ : Set (Circle × ℂ) := {p | |Complex.arg (p.1 : ℂ)| < b}
  let Ω₂ : Set (Circle × ℂ) := {p | |1 - ‖p.2‖| < η}
  have hFd : EqOn F (fun p => d (p.2, Complex.arg p.1)) Ω₁ := fun p hp => if_pos hp
  have hFe : EqOn F (fun p => e' ((p.1, direction p.2), 1 - ‖p.2‖)) Ω₂ := by
    intro p hp
    by_cases h : |Complex.arg (p.1 : ℂ)| < b
    · refine (if_pos h).trans ?_
      have := hagree (direction p.2) _ _ h.le hp
      rw [Circle.exp_arg, sub_sub_cancel, SolidTorus.norm_smul_direction] at this
      exact this.symm
    · exact if_neg h
  have hF1 : ∀ p : Circle × ℂ, ‖p.2‖ = 1 → F p = e ((p.1, direction p.2), 0) := fun p hp => by
    rw [hFe (show p ∈ Ω₂ by simpa [Ω₂, hp] using hη)]
    simp only [hp, sub_self, he'0]
  have hΩ₁ : IsOpen Ω₁ := isOpen_lt (hSc.comp continuous_fst) continuous_const
  have hΩ₂ : IsOpen Ω₂ :=
    isOpen_lt (f := fun p : Circle × ℂ => |1 - ‖p.2‖|) (by fun_prop) continuous_const
  have hΩ₂0 : ∀ p ∈ Ω₂, p.2 ≠ 0 := fun p hp h0 => by
    simp only [Ω₂, mem_ofPred_eq, h0, norm_zero, sub_zero, abs_one] at hp
    linarith
  have hcont : ContinuousOn F (Ω₁ ∪ Ω₂) := by
    refine ContinuousOn.union_of_isOpen ?_ ?_ hΩ₁ hΩ₂
    · refine ContinuousOn.congr (hd.continuous.comp_continuousOn
        (continuousOn_snd.prodMk fun p hp => ?_)) hFd
      refine ((Canon.CompanionTorus.continuousAt_arg_coe ?_).comp
        (f := fun q : Circle × ℂ => q.1) (by fun_prop)).continuousWithinAt
      linarith [show |Complex.arg (p.1 : ℂ)| < b from hp, Real.pi_gt_three]
    · refine ContinuousOn.congr (he'c.comp_continuousOn
        ((continuousOn_fst.prodMk ?_).prodMk (by fun_prop))) hFe
      exact SolidTorus.continuousOn_direction.comp continuousOn_snd hΩ₂0
  let C₀ : Set (Circle × ℂ) :=
    {p | ‖p.2‖ = 1} ∪ {p | |Complex.arg (p.1 : ℂ)| ≤ c ∧ ‖p.2‖ ≤ 1}
  have hC₀Ω : C₀ ⊆ Ω₁ ∪ Ω₂ := by
    rintro p (hp | hp)
    · exact Or.inr (by simpa [Ω₂, show ‖p.2‖ = 1 from hp] using hη)
    · exact Or.inl (hp.1.trans_lt hcb)
  have hC₀c : IsCompact C₀ := by
    refine (isCompact_univ.prod (isCompact_closedBall (0 : ℂ) 1)).of_isClosed_subset
      ((isClosed_eq (f := fun p : Circle × ℂ => ‖p.2‖) (by fun_prop) continuous_const).union
        ((isClosed_le (hSc.comp continuous_fst) continuous_const).inter
          (isClosed_le (f := fun p : Circle × ℂ => ‖p.2‖) (by fun_prop) continuous_const))) ?_
    rintro p (hp | hp)
    · exact ⟨trivial, by simp [show ‖p.2‖ = 1 from hp]⟩
    · exact ⟨trivial, by simpa using hp.2⟩
  have hon : ∀ p ∈ C₀, F p ∈ range (fun x => e (x, 0)) ↔ ‖p.2‖ = 1 := fun p hp => by
    refine ⟨fun h => ?_, fun h => ⟨_, (hF1 p h).symm⟩⟩
    rcases hp with hp | hp
    · exact hp
    · rwa [hFd (hp.1.trans_lt hcb), hmeet] at h
  have hloc₁ : InjOn F Ω₁ := fun p hp q hq h => by
    rw [hFd hp, hFd hq] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hd.injective h)
    exact Prod.ext (by rw [← Circle.exp_arg p.1, h2, Circle.exp_arg]) h1
  have hloc₂ : InjOn F Ω₂ := fun p hp q hq h => by
    rw [hFe hp, hFe hq] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj (he'i h)
    obtain ⟨h3, h4⟩ := Prod.mk.inj h1
    refine Prod.ext h3 ?_
    rw [← SolidTorus.norm_smul_direction p.2, ← SolidTorus.norm_smul_direction q.2, h4,
      show ‖p.2‖ = ‖q.2‖ by linarith]
  have hC₀i : InjOn F C₀ := fun p hp q hq h => by
    have hpq : ‖p.2‖ = 1 ↔ ‖q.2‖ = 1 := (hon p hp).symm.trans (h ▸ hon q hq)
    by_cases hp1 : ‖p.2‖ = 1
    · exact hloc₂ (by simpa [Ω₂, hp1] using hη) (by simpa [Ω₂, hpq.1 hp1] using hη) h
    · exact hloc₁ ((hp.resolve_left hp1).1.trans_lt hcb)
        ((hq.resolve_left (mt hpq.2 hp1)).1.trans_lt hcb) h
  obtain ⟨U', hU', hU'i⟩ := hC₀i.exists_mem_nhdsSet hC₀c
    (fun p hp => hcont.continuousAt ((hΩ₁.union hΩ₂).mem_nhds (hC₀Ω hp)))
    fun p hp => (hC₀Ω hp).elim (fun h => ⟨Ω₁, hΩ₁.mem_nhds h, hloc₁⟩)
      fun h => ⟨Ω₂, hΩ₂.mem_nhds h, hloc₂⟩
  obtain ⟨U, hUo, hC₀U, hUU⟩ := mem_nhdsSet_iff_exists.1 hU'
  obtain ⟨ρ, hρ, hρU⟩ := hC₀c.exists_cthickening_subset_open (hUo.inter (hΩ₁.union hΩ₂))
    (subset_inter hC₀U hC₀Ω)
  refine ⟨F, U ∩ (Ω₁ ∪ Ω₂), ρ, hUo.inter (hΩ₁.union hΩ₂), hcont.mono inter_subset_right,
    hU'i.mono (inter_subset_left.trans hUU), hρ, fun p hp hp' => ?_, hF1, fun w => ?_⟩
  · rcases le_or_gt ‖p.2‖ 1 with h | h
    · have hp0 : p ∈ C₀ := hp.elim (fun h1 => Or.inl (le_antisymm h h1)) fun h1 => Or.inr ⟨h1, h⟩
      exact ⟨hC₀U hp0, hC₀Ω hp0⟩
    · refine hρU (mem_cthickening_of_dist_le p (p.1, (direction p.2 : ℂ)) ρ _
        (Or.inl (Circle.norm_coe _)) ?_)
      have : p.2 - direction p.2 = (‖p.2‖ - 1) • (direction p.2 : ℂ) := by
        rw [sub_smul, one_smul, SolidTorus.norm_smul_direction]
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm, this, norm_smul,
        Circle.norm_coe, mul_one, Real.norm_of_nonneg (by linarith)]
      linarith
  · rw [hFd (show (1, w) ∈ Ω₁ by simpa [Ω₁] using hc.trans_lt hcb)]
    simp

/-- The model solid torus outside the slab left by cutting along the disc: an open slab about the
disc and an open ring outside the torus. -/
def outside (c ρ : ℝ) : Set (Circle × ℂ) :=
  (Circle.exp '' Ioo (-c) c) ×ˢ ball (0 : ℂ) (1 + ρ) ∪
    univ ×ˢ {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < 1 + ρ}

theorem abs_arg_exp {s : ℝ} (hs : |s| ≤ π) : |Complex.arg (Circle.exp s : ℂ)| = |s| := by
  rw [← Canon.CompanionTorus.arccos_re_coe, Canon.CompanionTorus.arccos_re_exp hs]

/-- A point outside the slab is on the ring or at an angle less than `c` from the disc. -/
theorem mem_outside_imp {c ρ : ℝ} (hc : c ≤ π) {p : Circle × ℂ} (hp : p ∈ outside c ρ) :
    (1 < ‖p.2‖ ∨ |Complex.arg (p.1 : ℂ)| < c) ∧ ‖p.2‖ < 1 + ρ := by
  rcases hp with ⟨⟨s, hs, hsp⟩, hw⟩ | ⟨-, h1, h2⟩
  · refine ⟨Or.inr ?_, mem_ball_zero_iff.1 hw⟩
    rw [← hsp, abs_arg_exp (by rw [abs_le]; constructor <;> linarith [hs.1, hs.2])]
    exact abs_lt.2 hs
  · exact ⟨Or.inl h1, h2⟩

theorem isPreconnected_outside {c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ) :
    IsPreconnected (outside c ρ) := by
  have hring : {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < 1 + ρ} =
      (fun p : Circle × ℝ => p.2 • (p.1 : ℂ)) '' (univ ×ˢ Ioo 1 (1 + ρ)) := by
    ext w
    constructor
    · exact fun hw => ⟨(direction w, ‖w‖), ⟨trivial, hw⟩, SolidTorus.norm_smul_direction _⟩
    · rintro ⟨p, ⟨-, hp⟩, rfl⟩
      show 1 < ‖p.2 • (p.1 : ℂ)‖ ∧ ‖p.2 • (p.1 : ℂ)‖ < 1 + ρ
      rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (by linarith [hp.1])]
      exact hp
  refine IsPreconnected.union (1, ((1 + ρ / 2 : ℝ) : ℂ)) ?_ ⟨trivial, ?_⟩ ?_ ?_
  · refine ⟨⟨0, by simp [hc], Circle.exp_zero⟩, mem_ball_zero_iff.2 ?_⟩
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  · show 1 < ‖((1 + ρ / 2 : ℝ) : ℂ)‖ ∧ _
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    constructor <;> linarith
  · exact (isPreconnected_Ioo.image _ Circle.exp.continuous.continuousOn).prod
      (convex_ball _ _).isPreconnected
  · rw [hring]
    exact isPreconnected_univ.prod
      ((isPreconnected_univ.prod isPreconnected_Ioo).image _ (by fun_prop))

/-- The frontier of a solid cylinder. -/
theorem mem_frontier_slab {a b : ℝ} (hab : a ≤ b) (p : ℂ × ℝ) :
    p ∈ frontier (closedBall (0 : ℂ) 1 ×ˢ Icc a b) ↔
      p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc a b ∧ (‖p.1‖ = 1 ∨ p.2 = a ∨ p.2 = b) := by
  rw [frontier_prod_eq, closure_closedBall, frontier_closedBall _ one_ne_zero, closure_Icc,
    frontier_Icc hab]
  simp only [mem_union, mem_prod, mem_sphere_zero_iff_norm, mem_insert_iff, mem_singleton_iff,
    mem_closedBall_zero_iff, mem_Icc]
  constructor
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    · exact ⟨⟨h, by rcases h' with h' | h' <;> constructor <;> linarith⟩, Or.inr h'⟩
    · exact ⟨⟨h.le, h'⟩, Or.inl h⟩
  · rintro ⟨⟨h, h'⟩, h'' | h''⟩
    · exact Or.inr ⟨h'', h'⟩
    · exact Or.inl ⟨h, h''⟩

/-- The frontier of the cut slab, read in the model solid torus, lies on the torus or on the two
sides of the slab about the disc, and misses the outside. -/
theorem exp_mem_of_mem_frontier_slab {c : ℝ} (hc : 0 < c) (hcπ : c < π) {p : ℂ × ℝ}
    (hp : p ∈ frontier (closedBall (0 : ℂ) 1 ×ˢ Icc c (2 * π - c))) (ρ : ℝ) :
    (1 ≤ ‖p.1‖ ∨ |Complex.arg (Circle.exp p.2 : ℂ)| ≤ c) ∧ ‖p.1‖ ≤ 1 ∧
      ((Circle.exp p.2, p.1) : Circle × ℂ) ∉ outside c ρ := by
  obtain ⟨⟨h1, h2, h3⟩, hp'⟩ := (mem_frontier_slab (by linarith) p).1 hp
  rw [mem_closedBall_zero_iff] at h1
  have hge : c ≤ |Complex.arg (Circle.exp p.2 : ℂ)| := by
    rcases le_or_gt p.2 π with h | h
    · rw [abs_arg_exp (by rw [abs_of_nonneg (hc.le.trans h2)]; exact h),
        abs_of_nonneg (hc.le.trans h2)]
      exact h2
    · rw [← Circle.exp_sub_two_pi, abs_arg_exp (by rw [abs_le]; constructor <;> linarith),
        abs_of_nonpos (by linarith)]
      linarith
  refine ⟨?_, h1, fun h => (mem_outside_imp hcπ.le h).1.elim h1.not_gt hge.not_gt⟩
  rcases hp' with h | h | h
  · exact Or.inl h.ge
  · rw [h, abs_arg_exp (by rw [abs_of_pos hc]; linarith), abs_of_pos hc]
    exact Or.inr le_rfl
  · rw [← Circle.exp_sub_two_pi, h, show 2 * π - c - 2 * π = -c by ring,
      abs_arg_exp (by rw [abs_neg, abs_of_pos hc]; linarith), abs_neg, abs_of_pos hc]
    exact Or.inr le_rfl

omit [T2Space X] in
/-- The solid torus: when the filling `ψ` of the cut slab misses the outside, it and the map `F`
near the torus and the disc fit together. -/
theorem exists_tube_of_disjoint_outside {F : Circle × ℂ → X} {U : Set (Circle × ℂ)} {c ρ : ℝ}
    (hc : 0 < c) (hcπ : c < π) (hρ : 0 < ρ) (hUc : ContinuousOn F U) (hUi : InjOn F U)
    (hU : ∀ p : Circle × ℂ, 1 ≤ ‖p.2‖ ∨ |Complex.arg p.1| ≤ c → ‖p.2‖ ≤ 1 + ρ → p ∈ U)
    {ψ : ℂ × ℝ → X} (hψc : ContinuousOn ψ (closedBall 0 1 ×ˢ Icc c (2 * π - c)))
    (hψi : InjOn ψ (closedBall 0 1 ×ˢ Icc c (2 * π - c)))
    (hψF : ∀ p ∈ frontier (closedBall (0 : ℂ) 1 ×ˢ Icc c (2 * π - c)),
      ψ p = F (Circle.exp p.2, p.1))
    (hψC : Disjoint (ψ '' (closedBall 0 1 ×ˢ Icc c (2 * π - c))) (F '' outside c ρ)) :
    ∃ σ : SolidTorus → X, Canon.IsTube σ ∧
      (∀ x, σ (SolidTorus.boundaryMap x) = F (x.1, (x.2 : ℂ))) ∧
      ∀ w : Canon.ClosedDisc, σ (1, w) = F (1, (w : ℂ)) := by
  classical
  obtain ⟨θ, hθexp, hθc, hθ⟩ := exists_cutAngle hc
  simp only [Canon.CompanionTorus.arccos_re_coe] at hθc hθ
  let f : Circle × ℂ → X := fun p =>
    if ‖p.2‖ ≤ 1 ∧ c ≤ |Complex.arg (p.1 : ℂ)| then ψ (p.2, θ p.1) else F p
  let V : Set (Circle × ℂ) := {p | ‖p.2‖ < 1 + ρ}
  have hmem : ∀ p : Circle × ℂ, ‖p.2‖ ≤ 1 ∧ c ≤ |Complex.arg (p.1 : ℂ)| →
      (p.2, θ p.1) ∈ closedBall (0 : ℂ) 1 ×ˢ Icc c (2 * π - c) :=
    fun p hp => ⟨mem_closedBall_zero_iff.2 hp.1, (hθ _ hp.2).1⟩
  have hout : ∀ p ∈ V, ¬(‖p.2‖ ≤ 1 ∧ c ≤ |Complex.arg (p.1 : ℂ)|) → p ∈ outside c ρ := by
    intro p hp h
    rcases le_or_gt ‖p.2‖ 1 with h1 | h1
    · exact Or.inl ⟨⟨_, abs_lt.1 (not_le.1 fun h2 => h ⟨h1, h2⟩), Circle.exp_arg _⟩,
        mem_ball_zero_iff.2 hp⟩
    · exact Or.inr ⟨trivial, h1, hp⟩
  have houtU : ∀ p ∈ outside c ρ, p ∈ U := fun p hp =>
    hU p ((mem_outside_imp hcπ.le hp).1.imp le_of_lt le_of_lt) (mem_outside_imp hcπ.le hp).2.le
  have hedge : ∀ p : Circle × ℂ, ‖p.2‖ ≤ 1 ∧ c ≤ |Complex.arg (p.1 : ℂ)| →
      ‖p.2‖ = 1 ∨ |Complex.arg (p.1 : ℂ)| = c → ψ (p.2, θ p.1) = F p := fun p hp hp' => by
    rw [hψF _ ((mem_frontier_slab (by linarith) _).2 ⟨hmem p hp, hp'.imp id ((hθ _ hp.2).2)⟩)]
    simp only [hθexp]
  have hSc : Continuous fun p : Circle × ℂ => |Complex.arg (p.1 : ℂ)| :=
    (Real.continuous_arccos.comp (by fun_prop : Continuous fun p : Circle × ℂ =>
      (p.1 : ℂ).re)).congr fun p => Canon.CompanionTorus.arccos_re_coe p.1
  have hfc : ContinuousOn f V := by
    have hclosed : IsClosed {p : Circle × ℂ | ‖p.2‖ ≤ 1 ∧ c ≤ |Complex.arg (p.1 : ℂ)|} :=
      (isClosed_le (f := fun p : Circle × ℂ => ‖p.2‖) (by fun_prop) continuous_const).inter
        (isClosed_le continuous_const hSc)
    have hcl : closure {p : Circle × ℂ | ¬(‖p.2‖ ≤ 1 ∧ c ≤ |Complex.arg (p.1 : ℂ)|)} ⊆
        {p | 1 ≤ ‖p.2‖} ∪ {p | |Complex.arg (p.1 : ℂ)| ≤ c} :=
      closure_minimal (fun p hp => (not_and_or.1 hp).imp (fun h => (not_le.1 h).le)
        fun h => (not_le.1 h).le)
        ((isClosed_le continuous_const (by fun_prop)).union (isClosed_le hSc continuous_const))
    refine ContinuousOn.if (fun p hp => ?_) ?_ ?_
    · have h1 := hclosed.frontier_subset hp.2
      refine hedge p h1 ((hcl ?_).imp (fun h => le_antisymm h1.1 h) fun h => le_antisymm h h1.2)
      have := hp.2
      rw [← frontier_compl] at this
      exact frontier_subset_closure this
    · rw [hclosed.closure_eq]
      exact hψc.comp (ContinuousOn.prodMk (by fun_prop)
        (hθc.comp continuousOn_fst fun p hp => hp.2.2)) fun p hp => hmem p hp.2
    · exact hUc.mono fun p hp => hU p (hcl hp.2) (le_of_lt hp.1)
  have hfi : InjOn f V := by
    intro p hp p' hp' h
    simp only [f] at h
    split_ifs at h with h1 h2 h2
    · obtain ⟨ha, hb⟩ := Prod.mk.inj (hψi (hmem p h1) (hmem p' h2) h)
      exact Prod.ext (by rw [← hθexp p.1, hb, hθexp]) ha
    · exact absurd ⟨_, hout p' hp' h2, rfl⟩ (hψC.notMem_of_mem_left ⟨_, hmem p h1, h⟩)
    · exact absurd ⟨_, hout p hp h1, rfl⟩ (hψC.notMem_of_mem_left ⟨_, hmem p' h2, h.symm⟩)
    · exact hUi (houtU _ (hout p hp h1)) (houtU _ (hout p' hp' h2)) h
  have hV : ∀ p : Circle × ℂ, (p.1, squash ρ p.2) ∈ V := fun p => norm_squash_lt hρ _
  let g : Circle × ℂ → X := fun p => f (p.1, squash ρ p.2)
  have hg : IsOpenEmbedding g := isOpenEmbedding_of_injective
    (hfc.comp_continuous (continuous_fst.prodMk ((continuous_squash ρ).comp continuous_snd)) hV)
    fun p p' h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj (hfi (hV p) (hV p') h)
      exact Prod.ext h1 (injective_squash hρ h2)
  refine ⟨fun p => g (p.1, p.2), ⟨g, hg, fun p => rfl⟩, fun x => ?_, fun w => ?_⟩
  · simp only [g, f, SolidTorus.boundaryMap, squash_of_le (Circle.norm_coe _).le]
    split_ifs with h
    · exact hedge (x.1, (x.2 : ℂ)) h (Or.inl (Circle.norm_coe x.2))
    · rfl
  · simp only [g, f, squash_of_le (mem_closedBall_zero_iff.1 w.2)]
    rw [if_neg (fun h => by have := h.2; simp at this; linarith)]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] in
/-- A compact set that holds the image of the outside holds the torus. -/
theorem image_torus_subset_of_image_outside_subset {F : Circle × ℂ → X} {U : Set (Circle × ℂ)}
    {c ρ : ℝ} (hρ : 0 < ρ) (hUc : ContinuousOn F U)
    (hU : ∀ p : Circle × ℂ, 1 ≤ ‖p.2‖ ∨ |Complex.arg p.1| ≤ c → ‖p.2‖ ≤ 1 + ρ → p ∈ U)
    {B : Set X} (hB : IsCompact B) (hsub : F '' outside c ρ ⊆ B) (x : Canon.Torus) :
    F (x.1, (x.2 : ℂ)) ∈ B := by
  refine hB.isClosed.closure_subset_iff.2 ((image_mono subset_union_right).trans hsub) ?_
  have hxU : ((x.1, (x.2 : ℂ)) : Circle × ℂ) ∈ U :=
    hU _ (Or.inl (Circle.norm_coe _).ge) (by rw [Circle.norm_coe]; linarith)
  refine ((hUc _ hxU).mono fun p hp => hU p (Or.inl hp.2.1.le) hp.2.2.le).mem_closure_image ?_
  simp only [closure_prod_eq, mem_prod, closure_univ, mem_univ, true_and]
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  refine ⟨(1 + min ε ρ / 2 : ℝ) • (x.2 : ℂ), ?_, ?_⟩
  · show 1 < ‖(1 + min ε ρ / 2 : ℝ) • (x.2 : ℂ)‖ ∧ _
    have := lt_min hε hρ
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (by linarith)]
    exact ⟨by linarith, by linarith [min_le_right ε ρ]⟩
  · rw [dist_eq_norm, add_smul, one_smul, sub_add_cancel_left, norm_neg, norm_smul,
      Circle.norm_coe, mul_one, Real.norm_of_nonneg (by linarith [lt_min hε hρ])]
    linarith [lt_min hε hρ, min_le_left ε ρ]

/-- In an irreducible 3-manifold a bicollared torus that meets a thick disc in the standard band
about a meridian bounds a solid torus with the disc as meridian disc, or lies in a ball. -/
theorem exists_tube_or_ball_of_standard_band (hirr : Manifold3.IsIrreducible X)
    (he : IsOpenEmbedding e) (hd : IsOpenEmbedding d)
    (hmeet : ∀ p, d p ∈ range (fun x => e (x, 0)) ↔ ‖p.1‖ = 1) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hband : ∀ (z : Circle) (s : ℝ), |s| ≤ a → d (z, s) = e ((Circle.exp s, z), 0)) :
    (∃ σ : SolidTorus → X, Canon.IsTube σ ∧
      (∀ x, σ (SolidTorus.boundaryMap x) = e (x, 0)) ∧
      ∀ w : Canon.ClosedDisc, σ (1, w) = d ((w : ℂ), 0)) ∨
    ∃ φ : (EuclideanSpace ℝ (Fin 3)) → X, IsOpenEmbedding φ ∧
      range (fun x => e (x, 0)) ⊆ φ '' closedBall 0 1 := by
  classical
  obtain ⟨e', he'c, he'i, he'0, η, hη, hη1, hagree⟩ :=
    Canon.exists_collar_of_band he hd hmeet ha ha1 hband
  have hπ := Real.pi_gt_three
  obtain ⟨c, hc, hcπ, hca⟩ : ∃ c : ℝ, 0 < c ∧ c < π ∧ c < a / 2 :=
    ⟨a / 4, by linarith, by linarith, by linarith⟩
  obtain ⟨F, U, ρ, hUo, hUc, hUi, hρ, hU, hFe, hFd⟩ :=
    exists_injOn_nhd hd hmeet he'c he'i he'0 hη hη1 (by linarith) hc.le hca hagree
  have hFx : ∀ x : Canon.Torus, F (x.1, (x.2 : ℂ)) = e (x, 0) := fun x => by
    rw [hFe _ (Circle.norm_coe _), SolidTorus.direction_coe]
  let q : ℂ × ℝ → Circle × ℂ := fun p => (Circle.exp p.2, p.1)
  have hPU : outside c ρ ⊆ U := fun p hp =>
    hU p ((mem_outside_imp hcπ.le hp).1.imp le_of_lt le_of_lt) (mem_outside_imp hcπ.le hp).2.le
  -- the frontier of the slab left by cutting along the disc
  let K : Set (ℂ × ℝ) := closedBall (0 : ℂ) 1 ×ˢ Icc c (2 * π - c)
  have hfrS : ∀ p ∈ frontier K, p.2 ∈ Ioo 0 (2 * π) ∧ q p ∈ U ∧ q p ∉ outside c ρ := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := exp_mem_of_mem_frontier_slab hc hcπ hp ρ
    have hK := ((mem_frontier_slab (by linarith) p).1 hp).1.2
    exact ⟨⟨hc.trans_le hK.1, hK.2.trans_lt (by linarith)⟩, hU _ h1
      (by show ‖p.1‖ ≤ 1 + ρ; linarith), h3⟩
  let N : Set (ℂ × ℝ) := {p | p.2 ∈ Ioo 0 (2 * π)} ∩ q ⁻¹' U
  have hqN : InjOn q N := fun p hp p' hp' h => Prod.ext (congrArg Prod.snd h :) (by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h)
    have h0 : |(m : ℝ)| < 1 := by
      rw [abs_lt]; constructor <;> nlinarith [hp.1.1, hp.1.2, hp'.1.1, hp'.1.2]
    rw [Int.abs_lt_one_iff.1 (by exact_mod_cast h0 : |m| < 1)] at hm
    simpa using hm)
  obtain ⟨ψ, hψc, hψi, hψF, hψC⟩ := exists_injOn_extension hirr (F := ℂ × ℝ) (by simp) (K := K)
    ((isCompact_closedBall _ _).prod isCompact_Icc)
    ((convex_closedBall _ _).prod (convex_Icc _ _))
    ⟨(0, π), by
      rw [interior_prod_eq, interior_Icc, interior_closedBall _ one_ne_zero]
      exact ⟨by simp, by linarith, by linarith⟩⟩
    (N := N) ((isOpen_Ioo.preimage continuous_snd).inter (hUo.preimage (by fun_prop)))
    (fun p hp => ⟨(hfrS p hp).1, (hfrS p hp).2.1⟩)
    (G := F ∘ q) (hUc.comp (by fun_prop) fun p hp => hp.2)
    (hUi.comp hqN fun p hp => hp.2)
    ((isPreconnected_outside hc hρ).image F (hUc.mono hPU))
    (by
      refine disjoint_left.2 ?_
      rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', h⟩
      exact (hfrS p' hp').2.2 (hUi (hfrS p' hp').2.1 (hPU hp) h ▸ hp))
  rcases hψC with hψC | ⟨b, hb, hbC⟩
  · -- the ball misses the outside: the solid torus
    obtain ⟨σ, hσ, hσb, hσd⟩ :=
      exists_tube_of_disjoint_outside hc hcπ hρ hUc hUi hU hψc hψi (fun p hp => hψF hp) hψC
    exact Or.inl ⟨σ, hσ, fun x => (hσb x).trans (hFx x), fun w => (hσd w).trans (hFd w)⟩
  · -- the ball holds the outside, hence the torus in its closure
    exact Or.inr ⟨b, hb, range_subset_iff.2 fun x => hFx x ▸
      image_torus_subset_of_image_outside_subset hρ hUc hU
        ((isCompact_closedBall _ _).image hb.continuous) hbC x⟩

/-- In an irreducible 3-manifold a bicollared torus that meets a thick disc in a band about a
meridian, read by a homeomorphism `g` of the torus, bounds a solid torus with the disc as meridian
disc, or lies in a ball. -/
theorem exists_tube_or_ball_of_band (hirr : Manifold3.IsIrreducible X) (he : IsOpenEmbedding e)
    (hd : IsOpenEmbedding d) (hmeet : ∀ p, d p ∈ range (fun x => e (x, 0)) ↔ ‖p.1‖ = 1)
    (g : Canon.Torus ≃ₜ Canon.Torus) {a : ℝ} (ha : 0 < a)
    (hband : ∀ (z : Circle) (s : ℝ), |s| ≤ a → d (z, s) = e (g (Circle.exp s, z), 0)) :
    (∃ σ : SolidTorus → X, Canon.IsTube σ ∧
      (∀ x, σ (SolidTorus.boundaryMap x) = e (g x, 0)) ∧
      ∀ w : Canon.ClosedDisc, σ (1, w) = d ((w : ℂ), 0)) ∨
    ∃ φ : (EuclideanSpace ℝ (Fin 3)) → X, IsOpenEmbedding φ ∧
      range (fun x => e (x, 0)) ⊆ φ '' closedBall 0 1 := by
  have hr : range (fun x => e (g x, 0)) = range fun x => e (x, 0) :=
    g.surjective.range_comp fun x => e (x, 0)
  rcases exists_tube_or_ball_of_standard_band hirr (e := fun p => e (g p.1, p.2))
    (he.comp (g.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding) hd (fun p => hr ▸ hmeet p)
    (lt_min ha one_pos) (min_le_right _ _) (fun z s hs => hband z s (hs.trans (min_le_left _ _)))
    with h | ⟨b, hb, hbT⟩
  · exact Or.inl h
  · exact Or.inr ⟨b, hb, hr ▸ hbT⟩

omit [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] in
/-- The band in which a thick disc meets a torus, as an open band on the torus. -/
theorem exists_rim_band (he : IsOpenEmbedding e) (hd : IsOpenEmbedding d)
    (hmeet : ∀ p, d p ∈ range (fun x => e (x, 0)) ↔ ‖p.1‖ = 1) :
    ∃ J : Circle × Ioo (-1 : ℝ) 1 → Canon.Torus, IsOpenEmbedding J ∧
      ∀ (z : Circle) (t : Ioo (-1 : ℝ) 1), e (J (z, t), 0) = d ((z : ℂ), (t : ℝ)) := by
  let j : Circle × Ioo (-1 : ℝ) 1 → ℂ × ℝ := fun q => ((q.1 : ℂ), (q.2 : ℝ))
  have hj : IsEmbedding j :=
    (IsEmbedding.subtypeVal (p := (· ∈ sphere (0 : ℂ) 1))).prodMap IsEmbedding.subtypeVal
  have hi : IsEmbedding fun x : Canon.Torus => e (x, 0) :=
    he.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  have hmem : ∀ q, d (j q) ∈ range fun x => e (x, 0) := fun q => (hmeet _).2 (Circle.norm_coe _)
  choose J hJ using hmem
  have hcomp : (fun x => e (x, 0)) ∘ J = d ∘ j := funext hJ
  have hJc : Continuous J := hi.continuous_iff.2 (hcomp ▸ hd.continuous.comp hj.continuous)
  have hJe : IsEmbedding J :=
    IsEmbedding.of_comp hJc hi.continuous (hcomp ▸ hd.isEmbedding.comp hj)
  refine ⟨J, ⟨hJe, ?_⟩, fun z t => hJ (z, t)⟩
  convert (hd.isOpenMap _ (isOpen_univ.prod isOpen_Ioo :
    IsOpen (univ ×ˢ Ioo (-1 : ℝ) 1 : Set (ℂ × ℝ)))).preimage hi.continuous using 1
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨j q, ⟨trivial, q.2.2⟩, (hJ q).symm⟩
  · rintro ⟨⟨w, s⟩, ⟨-, hs⟩, hx⟩
    exact ⟨(⟨w, mem_sphere_zero_iff_norm.2 ((hmeet (w, s)).1 ⟨x, hx.symm⟩)⟩, ⟨s, hs⟩),
      hi.injective ((hJ _).trans hx)⟩

/-- The solid torus theorem of an irreducible 3-manifold: a bicollared torus with a thick disc
whose rim is essential on it bounds a solid torus or lies in a ball. -/
theorem exists_tube_or_ball_of_thickDisc (hirr : Manifold3.IsIrreducible X)
    (he : IsOpenEmbedding e) (hd : IsOpenEmbedding d)
    (hmeet : ∀ p, d p ∈ range (fun x => e (x, 0)) ↔ ‖p.1‖ = 1) (δ : C(Circle, Canon.Torus))
    (hδ : ∀ z, e (δ z, 0) = d ((z : ℂ), 0)) (hess : ¬ δ.Nullhomotopic) :
    (∃ σ : SolidTorus → X, Canon.IsTube σ ∧
      σ '' range SolidTorus.boundaryMap = range fun x => e (x, 0)) ∨
    ∃ φ : (EuclideanSpace ℝ (Fin 3)) → X, IsOpenEmbedding φ ∧
      range (fun x => e (x, 0)) ⊆ φ '' closedBall 0 1 := by
  obtain ⟨J, hJo, hJ⟩ := exists_rim_band he hd hmeet
  obtain ⟨ψ, θ, hψ⟩ := Canon.exists_homeomorph_band hJo (δ := δ)
    (fun z => congrArg Prod.fst (he.injective ((hδ z).trans (hJ z ⟨0, by norm_num⟩).symm)))
    hess (a := 1 / 4) (by norm_num) (by norm_num)
  let g : Canon.Torus ≃ₜ Canon.Torus := (Homeomorph.prodComm Circle Circle).trans
    ((θ.symm.prodCongr (Homeomorph.refl Circle)).trans ψ.symm)
  have h2π : (0 : ℝ) < (2 * π)⁻¹ := by positivity
  refine (exists_tube_or_ball_of_band hirr he
    (hd.comp ((Homeomorph.refl ℂ).prodCongr (Homeomorph.mulLeft₀ _ h2π.ne')).isOpenEmbedding)
    (fun p => hmeet _) g (a := 2 * π * (1 / 4)) (by positivity) fun z s hs => ?_).imp_left ?_
  · have hs' : |(2 * π)⁻¹ * s| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_pos h2π, inv_mul_le_iff₀ (by positivity)]
      exact hs
    let t : Ioo (-1 : ℝ) 1 := ⟨(2 * π)⁻¹ * s, abs_lt.1 (hs'.trans_lt (by norm_num))⟩
    have h := hψ (θ.symm z) t hs'
    rw [θ.apply_symm_apply, mul_inv_cancel_left₀ (by positivity : (2 : ℝ) * π ≠ 0)] at h
    show d ((z : ℂ), (2 * π)⁻¹ * s) = e (g (Circle.exp s, z), 0)
    rw [show g (Circle.exp s, z) = J (z, t) from ψ.symm_apply_eq.2 h.symm, hJ]
  · rintro ⟨σ, hσ, hσb, -⟩
    refine ⟨σ, hσ, ?_⟩
    rw [← range_comp, show σ ∘ SolidTorus.boundaryMap = (fun x => e (x, 0)) ∘ g from funext hσb,
      g.surjective.range_comp]

end NormalSurfaces.CompressedTorus

end
