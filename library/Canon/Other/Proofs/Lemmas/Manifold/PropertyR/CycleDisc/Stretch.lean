import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarRegion
import Canon.Other.Proofs.Lemmas.Topology.InverseOn
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# An open disc stretched onto the centres of discs it touches

An open disc in the 2-sphere that enters some disjoint closed discs only outside their halves
becomes, when each of these discs is stretched radially so that its half shrinks to the centre, an
open plane: the disc off the discs and, in each of them, the stretched trace.

## Main results

* `Canon.PropertyR.exists_isOpenEmbedding_stretch`
-/

noncomputable section

open Set Metric Topology Function

namespace Canon.PropertyR

/-- The radial map of the plane that takes the radii `1 / 2 < r ≤ 1` to `2 r - 1`. -/
def stretch (w : ℂ) : ℂ := (2 - ‖w‖⁻¹ : ℝ) • w

theorem norm_stretch {w : ℂ} (hw : 1 / 2 < ‖w‖) : ‖stretch w‖ = 2 * ‖w‖ - 1 := by
  have h0 : 0 < ‖w‖ := by linarith
  have h2 : ‖w‖⁻¹ < 2 := by
    rw [inv_lt_comm₀ h0 two_pos]; linarith
  rw [stretch, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), sub_mul,
    inv_mul_cancel₀ h0.ne']

theorem stretch_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) : stretch w = w := by
  norm_num [stretch, hw]

theorem injOn_stretch : InjOn stretch {w | 1 / 2 < ‖w‖} := fun a ha b hb h => by
  have hn : ‖a‖ = ‖b‖ := by
    have := congrArg norm h
    rw [norm_stretch ha, norm_stretch hb] at this
    linarith
  have ha0 : (0 : ℝ) < ‖a‖ := lt_trans (by norm_num) ha
  have h2 : (2 - ‖a‖⁻¹ : ℝ) ≠ 0 := by
    have := norm_stretch ha
    intro h0
    rw [stretch, h0, zero_smul, norm_zero] at this
    have : (1 : ℝ) / 2 < ‖a‖ := ha
    linarith
  rw [stretch, stretch, ← hn] at h
  exact smul_right_injective ℂ h2 h

theorem continuousOn_stretch : ContinuousOn stretch {w | w ≠ 0} :=
  (continuousOn_const.sub
    (continuous_norm.continuousOn.inv₀ fun _ hw => norm_ne_zero_iff.2 hw)).smul
      continuousOn_id

variable {ι : Type*} [Finite ι] {π : ι → ℂ → TwoSphere}

/-- An open disc that enters disjoint closed discs only outside their halves gives a plane, in
which these halves have shrunk to the centres. -/
theorem exists_isOpenEmbedding_stretch (hπ : ∀ i, ContinuousOn (π i) (closedBall 0 1))
    (hπi : ∀ i, InjOn (π i) (closedBall 0 1))
    (hdisj : Pairwise fun i j => Disjoint (π i '' closedBall 0 1) (π j '' closedBall 0 1))
    {h : ℂ → TwoSphere} (hh : ContinuousOn h (ball 0 1)) (hhi : InjOn h (ball 0 1))
    (havoid : ∀ x ∈ ball (0 : ℂ) 1, ∀ i, ∀ w, ‖w‖ ≤ 1 / 2 → π i w ≠ h x) :
    ∃ e : ℂ → TwoSphere, IsOpenEmbedding e ∧ range e = (h '' ball 0 1 \ ⋃ i, π i '' ball 0 1) ∪
      ⋃ i, π i '' (stretch '' {w | ‖w‖ < 1 ∧ π i w ∈ h '' ball 0 1}) := by
  classical
  set ρ := fun i => invFunOn (π i) (closedBall (0 : ℂ) 1)
  set g : ℂ → TwoSphere := fun x =>
    if hx : ∃ i, h x ∈ π i '' ball 0 1 then π hx.choose (stretch (ρ hx.choose (h x))) else h x
  have huniq : ∀ {i j : ι} {y}, y ∈ π i '' closedBall 0 1 → y ∈ π j '' closedBall 0 1 → i = j :=
    fun {i j y} hi hj => by_contra fun hne => disjoint_left.1 (hdisj hne) hi hj
  have hsub : ∀ i, π i '' ball 0 1 ⊆ π i '' closedBall 0 1 := fun i =>
    image_mono ball_subset_closedBall
  have hρ : ∀ i, ∀ w ∈ closedBall (0 : ℂ) 1, ρ i (π i w) = w := fun i w hw =>
    (hπi i).leftInvOn_invFunOn hw
  -- in a disc
  have hin : ∀ x ∈ ball (0 : ℂ) 1, ∀ i, ∀ w ∈ closedBall (0 : ℂ) 1, π i w = h x →
      1 / 2 < ‖w‖ ∧ g x = π i (stretch w) := by
    intro x hx i w hw he
    have hw' : 1 / 2 < ‖w‖ := not_le.1 fun hle => havoid x hx i w hle he
    refine ⟨hw', ?_⟩
    rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with hlt | heq
    · have hex : ∃ i, h x ∈ π i '' ball 0 1 := ⟨i, w, mem_ball_zero_iff.2 hlt, he⟩
      simp only [g, dif_pos hex]
      obtain rfl := huniq (hsub _ hex.choose_spec) ⟨w, hw, he⟩
      exact congrArg _ (congrArg stretch ((congrArg _ he.symm).trans (hρ _ w hw)))
    · have hex : ¬ ∃ i, h x ∈ π i '' ball 0 1 := by
        rintro ⟨j, v, hv, hve⟩
        obtain rfl := huniq ⟨w, hw, he⟩ ⟨v, ball_subset_closedBall hv, hve⟩
        obtain rfl := hπi i (ball_subset_closedBall hv) hw (hve.trans he.symm)
        simp [heq] at hv
      simp only [g, dif_neg hex]
      rw [stretch_of_norm_eq_one heq, he]
  -- off the open discs
  have hout : ∀ x, (∀ i, h x ∉ π i '' ball 0 1) → g x = h x := fun x hx => by
    simp only [g, dif_neg (not_exists.2 hx)]
  have hopen : ∀ i, IsOpen (π i '' ball 0 1) := fun i =>
    isOpen_image_of_planeCharts hasPlaneCharts_plane hasPlaneCharts_sphere isOpen_ball
      ((hπ i).mono ball_subset_closedBall) ((hπi i).mono ball_subset_closedBall)
  have hg : ContinuousOn g (ball 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let A : Option ι → Set (ball (0 : ℂ) 1) := fun o =>
      o.elim {x | ∀ i, h x ∉ π i '' ball 0 1} fun i => {x | h x ∈ π i '' closedBall 0 1}
    have hhr : Continuous fun x : ball (0 : ℂ) 1 => h x := hh.domRestrict
    refine (locallyFinite_of_finite A).continuous ?_ ?_ ?_
    · refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
      by_cases hx : ∃ i, h x ∈ π i '' ball 0 1
      · obtain ⟨i, hi⟩ := hx; exact ⟨some i, hsub i hi⟩
      · exact ⟨none, not_exists.1 hx⟩
    · rintro (_ | i)
      · show IsClosed {x : ball (0 : ℂ) 1 | ∀ i, h x ∉ π i '' ball 0 1}
        simp only [ofPred_forall]
        exact isClosed_iInter fun i => (hopen i).isClosed_compl.preimage hhr
      · exact ((isCompact_closedBall _ _).image_of_continuousOn (hπ i)).isClosed.preimage hhr
    · rintro (_ | i)
      · exact hhr.continuousOn.congr fun x hx => hout _ hx
      · have hmem : ∀ x ∈ A (some i), ρ i (h (x : ℂ)) ∈ closedBall (0 : ℂ) 1 := fun x hx =>
          invFunOn_mem hx
        have hgt : ∀ x ∈ A (some i), 1 / 2 < ‖ρ i (h (x : ℂ))‖ := fun x hx =>
          (hin _ x.2 i _ (hmem x hx) (invFunOn_eq hx)).1
        refine ContinuousOn.congr ?_ fun x hx => (hin _ x.2 i _ (hmem x hx) (invFunOn_eq hx)).2
        refine (hπ i).comp (continuousOn_stretch.comp ((continuousOn_invFunOn
          (isCompact_closedBall _ _) (hπ i) (hπi i)).comp hhr.continuousOn fun x hx => hx) ?_) ?_
        · exact fun x hx h0 => absurd (hgt x hx) (by simp [show ρ i (h (x : ℂ)) = 0 from h0])
        · intro x hx
          have := mem_closedBall_zero_iff.1 (hmem x hx)
          refine mem_closedBall_zero_iff.2 ((norm_stretch (hgt x hx)).trans_le ?_)
          linarith
  have hgi : InjOn g (ball 0 1) := by
    have key : ∀ x ∈ ball (0 : ℂ) 1, ∀ i, h x ∈ π i '' ball 0 1 →
        g x ∈ π i '' ball 0 1 := fun x hx i ⟨w, hw, he⟩ => by
      obtain ⟨hgt, he'⟩ := hin x hx i w (ball_subset_closedBall hw) he
      refine he' ▸ mem_image_of_mem _ (mem_ball_zero_iff.2 ?_)
      rw [norm_stretch hgt]
      have := mem_ball_zero_iff.1 hw
      linarith
    intro x hx y hy hxy
    by_cases hX : ∃ i, h x ∈ π i '' ball 0 1 <;> by_cases hY : ∃ i, h y ∈ π i '' ball 0 1
    · obtain ⟨i, hi⟩ := hX
      obtain ⟨j, hj⟩ := hY
      obtain rfl := huniq (hsub _ (key x hx i hi)) (hsub _ (hxy ▸ key y hy j hj))
      obtain ⟨w, hw, hwe⟩ := hi
      obtain ⟨v, hv, hve⟩ := hj
      obtain ⟨hw', hgw⟩ := hin x hx i w (ball_subset_closedBall hw) hwe
      obtain ⟨hv', hgv⟩ := hin y hy i v (ball_subset_closedBall hv) hve
      have hn : ∀ {u : ℂ}, u ∈ ball (0 : ℂ) 1 → 1 / 2 < ‖u‖ → stretch u ∈ closedBall (0 : ℂ) 1 :=
        fun {u} hu hu' => mem_closedBall_zero_iff.2 <| by
          have := mem_ball_zero_iff.1 hu
          rw [norm_stretch hu']
          linarith
      rw [hgw, hgv] at hxy
      obtain rfl := injOn_stretch hw' hv' (hπi i (hn hw hw') (hn hv hv') hxy)
      exact hhi hx hy (hwe.symm.trans hve)
    · obtain ⟨i, hi⟩ := hX
      exact absurd ⟨i, hout y (not_exists.1 hY) ▸ hxy ▸ key x hx i hi⟩ hY
    · obtain ⟨i, hi⟩ := hY
      exact absurd ⟨i, hout x (not_exists.1 hX) ▸ hxy.symm ▸ key y hy i hi⟩ hX
    · rw [hout x (not_exists.1 hX), hout y (not_exists.1 hY)] at hxy
      exact hhi hx hy hxy
  set b : ℂ → ℂ := fun x => (Homeomorph.unitBall x : ℂ)
  have hb : Continuous b := continuous_subtype_val.comp Homeomorph.unitBall.continuous
  have hbm : ∀ x, b x ∈ ball (0 : ℂ) 1 := fun x => (Homeomorph.unitBall x).2
  have hec : Continuous (g ∘ b) := hg.comp_continuous hb hbm
  have hei : Injective (g ∘ b) := fun x y he =>
    Homeomorph.unitBall.injective (Subtype.ext (hgi (hbm x) (hbm y) he))
  refine ⟨g ∘ b, .of_continuous_injective_isOpenMap hec hei fun U hU =>
    isOpen_image_of_planeCharts hasPlaneCharts_plane hasPlaneCharts_sphere hU hec.continuousOn
      hei.injOn, ?_⟩
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    by_cases hx : ∃ i, h (b x) ∈ π i '' ball 0 1
    · obtain ⟨i, w, hw, he⟩ := hx
      refine Or.inr (mem_iUnion.2 ⟨i, ?_⟩)
      rw [comp_apply, (hin _ (hbm x) i w (ball_subset_closedBall hw) he).2]
      exact mem_image_of_mem _ (mem_image_of_mem _ ⟨mem_ball_zero_iff.1 hw, b x, hbm x, he.symm⟩)
    · refine Or.inl ?_
      rw [comp_apply, hout _ (not_exists.1 hx)]
      exact ⟨⟨b x, hbm x, rfl⟩, by simpa using hx⟩
  · have hbs : ∀ x ∈ ball (0 : ℂ) 1, ∃ x', b x' = x := fun x hx =>
      ⟨Homeomorph.unitBall.symm ⟨x, hx⟩, congrArg Subtype.val (Homeomorph.apply_symm_apply _ _)⟩
    rintro (⟨⟨x, hx, rfl⟩, hne⟩ | hy)
    · obtain ⟨x', rfl⟩ := hbs x hx
      exact ⟨x', hout _ fun i hi => hne (mem_iUnion.2 ⟨i, hi⟩)⟩
    · obtain ⟨i, _, ⟨w, ⟨hw, x, hx, he⟩, rfl⟩, rfl⟩ := mem_iUnion.1 hy
      obtain ⟨x', rfl⟩ := hbs x hx
      exact ⟨x', (hin _ hx i w (mem_closedBall_zero_iff.2 hw.le) he.symm).2⟩

end Canon.PropertyR
