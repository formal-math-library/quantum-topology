/-
The cusp ends of a cone metric on the space of a fundamental shadow link.
-/
import Canon.Lemmas.Hyperbolic.Branched.AxisTurns
import Canon.Lemmas.Hyperbolic.Branched.CompletionFibres
import Canon.Lemmas.Hyperbolic.Branched.CuspSeparation
import Canon.Lemmas.Topology.FundamentalShadowLink.EdgeLimit
import Canon.Lemmas.Topology.FundamentalShadowLink.Periphery

/-!
# Cusp ends

A complete cone metric on the space of a fundamental shadow link without its cusps gives the
completed universal cover of the complement.  In it a point moved very little by the meridian of a
cusp lies over the inner neighbourhood of that cusp and in the tube of that meridian, so the
meridian has a cusp function whose deep sublevels lie in that tube and away from the singular set.

## Main definitions

* `FundamentalShadowLink.deckInclusion`, `FundamentalShadowLink.deckHom`: the deck transformations of the covering of the complement
  acting on the completion.

## Main results

* `FundamentalShadowLink.Periphery.exists_cusp_thick`: **small displacement puts a point in its
  tube**.
* `FundamentalShadowLink.Periphery.exists_sep`: meridian and shift act freely and discretely.
* `FundamentalShadowLink.Periphery.exists_cuspFun`: **the cusp functions**, with one constant.
-/

open Set Metric Filter Topology Hyperbolic Hyperbolic.Branched
open Hyperbolic.Branched.LiftedSpace (proj)
open UniformSpace (Completion)

noncomputable section

namespace FundamentalShadowLink

variable {g : ℕ} {D : FundamentalShadowLink g} {a : ConnectedComponents D.link → ℝ}
  {Y : Type*} [MetricSpace Y] {e : ↥(deformedLinkVolume.cusps D.link a)ᶜ ≃ₜ Y}
  {E : Type*} [TopologicalSpace E] {p : E → D.Complement}

variable (h : IsLiftCover (smoothInclusion e ∘ p))

variable (e p) in
/-- The deck transformations of the covering of the complement are those of the covering of the
smooth part. -/
def deckInclusion : deckTransformations p ≃* deckTransformations (smoothInclusion e ∘ p) where
  toFun φ := ⟨φ.1, funext fun q => congrArg (smoothInclusion e) (congrFun φ.2 q)⟩
  invFun φ := ⟨φ.1, funext fun q =>
    (isOpenEmbedding_smoothInclusion e).injective (congrFun φ.2 q)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- The deck transformations of the covering of the complement act on the completion by
isometries. -/
def deckHom :
    deckTransformations p →* (Completion (LiftedSpace h) ≃ᵢ Completion (LiftedSpace h)) :=
  (deckAction h).comp (deckInclusion e p).toMonoidHom

/-- The action on the points of the covering space. -/
theorem deckHom_coe (φ : deckTransformations p) (q : LiftedSpace h) :
    deckHom h φ (q : Completion (LiftedSpace h)) =
      ((↑) : LiftedSpace h → Completion (LiftedSpace h)) (φ.1 q) :=
  LiftedSpace.deckIsometry_coe _ _ q

/-- The projection is invariant. -/
theorem proj_deckHom [CompleteSpace Y] (φ : deckTransformations p)
    (x : Completion (LiftedSpace h)) :
    proj (deckHom h φ x) = proj x :=
  LiftedSpace.proj_deckIsometry _ _ x

variable [CompleteSpace Y]

/-- The points over the link project to it. -/
theorem mem_singularSet_cover_iff (hsurj : Function.Surjective p)
    {x : Completion (LiftedSpace h)} :
    x ∈ Branched.singularSet h ↔ proj x ∈ singularSet e :=
  mem_singularSet_iff (range_smoothInclusion_comp e hsurj)

namespace Periphery

variable [SimplyConnectedSpace E] {hp : IsCoveringMap p} {ι : Type*} (P : D.Periphery hp ι)
  (hsurj : Function.Surjective p)
  (haxes : ∀ y ∈ singularSet e,
    ∃ C : AxisChart Y (singularSet e) y, MeridianFree C (smoothInclusion e ∘ p))
  (hstab : ∀ x ∈ Branched.singularSet h, ∃ j, a (P.comp j) ≠ 0 ∧ deckHom h (P.mer j) x = x ∧
    ∀ φ, deckHom h φ x = x → ∃ k : ℤ, k ≠ 0 ∧ φ ^ k ∈ Subgroup.zpowers (P.mer j))

omit [CompleteSpace Y] in
/-- A nontrivial product of the meridian and the shift of a cusp fixes no point. -/
theorem mer_zpow_mul_shift_zpow_apply_ne (hstab : ∀ x ∈ Branched.singularSet h, ∃ j,
      a (P.comp j) ≠ 0 ∧ deckHom h (P.mer j) x = x ∧
      ∀ φ, deckHom h φ x = x → ∃ k : ℤ, k ≠ 0 ∧ φ ^ k ∈ Subgroup.zpowers (P.mer j))
    {i : ι} (hi : a (P.comp i) = 0) {m n : ℤ} (hmn : (m, n) ≠ (0, 0))
    (x : Completion (LiftedSpace h)) :
    deckHom h (P.mer i ^ m * P.shift i ^ n) x ≠ x := by
  intro hx
  have hone : P.mer i ^ m * P.shift i ^ n = 1 → False := fun he => by
    obtain ⟨hn, -⟩ := P.eq_of_zpow i i m n 0 (by rw [he, zpow_zero])
    rw [hn, zpow_zero, mul_one] at he
    exact hmn (by rw [P.zpow_mer_eq_one i m he, hn])
  by_cases hS : x ∈ Branched.singularSet h
  · obtain ⟨j, hj, -, hk⟩ := hstab x hS
    obtain ⟨k, hk0, r, hr⟩ := hk _ hx
    simp only at hr
    rw [((P.commute_shift i).zpow_zpow m n).mul_zpow, ← zpow_mul, ← zpow_mul] at hr
    obtain ⟨hn, hij⟩ := P.eq_of_zpow i j _ _ r hr.symm
    rcases eq_or_ne r 0 with rfl | hr0
    · rw [hn, zpow_zero, zpow_zero, mul_one] at hr
      exact hmn (by
        rw [(mul_eq_zero.1 (P.zpow_mer_eq_one i _ hr.symm)).resolve_right hk0,
          (mul_eq_zero.1 hn).resolve_right hk0])
    · exact hj (hij hr0 ▸ hi)
  · obtain ⟨q, rfl⟩ := notMem_compl_iff.1 hS
    rw [deckHom_coe] at hx
    exact hone (PieceLift.deck_ext hp (show E from q) (Completion.coe_injective (LiftedSpace h) hx))

include hsurj haxes hstab in
/-- Meridian and shift of a cusp act freely and discretely. -/
theorem exists_sep {i : ι} (hi : a (P.comp i) = 0) (x : Completion (LiftedSpace h)) :
    ∃ ε > 0, ∀ m n : ℤ, (m, n) ≠ (0, 0) →
      ε ≤ dist x ((deckHom h (P.mer i) ^ m * deckHom h (P.shift i) ^ n) x) := by
  obtain ⟨ε, hε, hmov⟩ := exists_pos_forall_le_dist_completion
    (range_smoothInclusion_comp e hsurj) haxes
    (isCompact_singleton (x := proj x))
    (S := {φ | ∃ mn : ℤ × ℤ, mn ≠ 0 ∧ φ = deckHom h (P.mer i ^ mn.1 * P.shift i ^ mn.2)})
    (fun _ ⟨_, _, hφ⟩ z => hφ ▸ proj_deckHom h _ z)
    (fun _ ⟨_, hmn, hφ⟩ z _ => hφ ▸ P.mer_zpow_mul_shift_zpow_apply_ne h hstab hi hmn z)
  refine ⟨ε, hε, fun m n hmn => ?_⟩
  rw [← map_zpow, ← map_zpow, ← map_mul]
  exact hmov x rfl _ ⟨(m, n), hmn, rfl⟩

variable [CompactSpace D.Space] [Finite (ConnectedComponents D.link)]
  (hX : ∀ (x : Completion (LiftedSpace h)) (r : ℝ), 0 < r → HypConvex.IsHypBall x r)

include hsurj haxes hstab hX in
/-- **A point moved very little by the meridian of a cusp lies in its tube.** -/
theorem exists_cusp_thick : ∃ δ > 0, ∀ i, a (P.comp i) = 0 → ∀ x : Completion (LiftedSpace h),
    dist x (deckHom h (P.mer i) x) < δ →
      ball x δ ⊆ (Branched.singularSet h)ᶜ ∧
        ∃ q : LiftedSpace h, (q : Completion (LiftedSpace h)) = x ∧ P.tube q = i := by
  -- near a point of the link only its own component passes
  have hnear : ∀ c (z : D.link), (z : D.Space) ∈ closure (P.nbhd c) →
      ConnectedComponents.mk z = c := fun c z hz => by
    by_contra hne
    exact Set.disjoint_left.1 (P.disjoint_nbhd hne)
      (subset_closure (P.closure_inner _ (subset_closure (P.mem_inner z)))) hz
  -- the thick part
  set U : Set D.Space := ⋃ c ∈ {c | a c = 0}, P.inner c
  have hUcusp : deformedLinkVolume.cusps D.link a ⊆ U := fun z ⟨hz, hz0⟩ =>
    mem_biUnion (show ConnectedComponents.mk ⟨z, hz⟩ ∈ {c | a c = 0} from hz0)
      (P.mem_inner ⟨z, hz⟩)
  have hcpt : ∀ C : Set D.Space, IsClosed C → C ⊆ (deformedLinkVolume.cusps D.link a)ᶜ →
      IsCompact (e '' (Subtype.val ⁻¹' C)) := fun C hC hsub =>
    (IsEmbedding.subtypeVal.isCompact_preimage' hC.isCompact
      (by rwa [Subtype.range_coe])).image e.continuous
  obtain ⟨δ₁, hδ₁, hmov⟩ := exists_pos_forall_le_dist_completion
    (range_smoothInclusion_comp e hsurj) haxes
    (hcpt Uᶜ (isOpen_biUnion fun c _ => P.isOpen_inner c).isClosed_compl
      (compl_subset_compl.2 hUcusp))
    (S := {φ | ∃ i, a (P.comp i) = 0 ∧ φ = deckHom h (P.mer i)})
    (fun _ ⟨_, _, hφ⟩ z => hφ ▸ proj_deckHom h _ z)
    (fun _ ⟨i, hi, hφ⟩ z _ => hφ ▸ by
      simpa using P.mer_zpow_mul_shift_zpow_apply_ne h hstab hi (m := 1) (n := 0) (by simp) z)
  -- the gap between a neighbourhood and the inner one
  have hgap : ∀ c, ∃ η > 0, ∀ z w : ↥(deformedLinkVolume.cusps D.link a)ᶜ,
      (z : D.Space) ∈ frontier (P.nbhd c) → (w : D.Space) ∈ closure (P.inner c) →
        η ≤ dist (e w) (e z) := fun c => by
    have hF : frontier (P.nbhd c) ⊆ (deformedLinkVolume.cusps D.link a)ᶜ := fun z hz ⟨hzl, _⟩ => by
      have hc := hnear c ⟨z, hzl⟩ (frontier_subset_closure hz)
      have hin := P.closure_inner c (subset_closure (hc ▸ P.mem_inner ⟨z, hzl⟩))
      exact hz.2 ((P.isOpen_nbhd c).interior_eq.symm ▸ hin)
    have hdis : Disjoint (e '' (Subtype.val ⁻¹' frontier (P.nbhd c)))
        (e '' (Subtype.val ⁻¹' closure (P.inner c))) :=
      disjoint_image_of_injective e.injective (Disjoint.preimage _ (Set.disjoint_left.2
        fun z hz hz' => hz.2 ((P.isOpen_nbhd c).interior_eq.symm ▸ P.closure_inner c hz')))
    obtain ⟨r, hr, hrd⟩ := hdis.exists_thickenings (hcpt _ isClosed_frontier hF)
      (e.isClosedMap _ (isClosed_closure.preimage continuous_subtype_val))
    exact ⟨r, hr, fun z w hz hw => le_of_not_gt fun hlt => Set.disjoint_left.1 hrd
      (self_subset_thickening hr _ (mem_image_of_mem e hz))
      (mem_thickening_iff.2 ⟨e w, mem_image_of_mem e hw, (dist_comm _ _).trans_lt hlt⟩)⟩
  choose η hη hηd using hgap
  obtain ⟨δ₂, hδ₂, hδ₂η⟩ : ∃ δ₂ > 0, ∀ c, δ₂ ≤ η c := by
    rcases isEmpty_or_nonempty (ConnectedComponents D.link) with hc | hc
    · exact ⟨1, one_pos, fun c => isEmptyElim c⟩
    · obtain ⟨c, hc⟩ := Finite.exists_min η
      exact ⟨η c, hη c, hc⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun i hi x hx => ?_⟩
  obtain ⟨c, hc0, hxc⟩ : ∃ c, a c = 0 ∧ ∃ z : ↥(deformedLinkVolume.cusps D.link a)ᶜ,
      e z = proj x ∧ (z : D.Space) ∈ P.inner c := by
    by_contra hne
    push Not at hne
    refine (hmov x ⟨e.symm (proj x), fun hU => ?_, e.apply_symm_apply _⟩ _ ⟨i, hi, rfl⟩).not_gt
      (hx.trans_le (min_le_left _ _))
    obtain ⟨c, hc, hzc⟩ := mem_iUnion₂.1 hU
    exact hne c hc _ (e.apply_symm_apply _) hzc
  obtain ⟨z₀, hz₀, hz₀c⟩ := hxc
  -- near `x` the projection stays in the neighbourhood
  have hstay : ∀ w, dist x w < min δ₁ δ₂ →
      ((e.symm (proj w) : ↥(deformedLinkVolume.cusps D.link a)ᶜ) : D.Space) ∈ P.nbhd c := by
    intro w hw
    by_contra hnw
    obtain ⟨σ, hσ, -⟩ := (hX x _ (show 0 < dist x w + 1 by positivity)).segment x
      (mem_ball_self (by positivity)) w (mem_ball.2 (by rw [dist_comm]; linarith))
    set f : ℝ → D.Space := fun t =>
      ((e.symm (proj (σ t)) : ↥(deformedLinkVolume.cusps D.link a)ᶜ) : D.Space)
    have hf : ContinuousOn f (Icc 0 1) :=
      (continuous_subtype_val.comp (e.symm.continuous.comp
        LiftedSpace.lipschitz_proj_completion.continuous)).comp_continuousOn hσ.continuousOn
    have h0 : f 0 = z₀ := by simp only [f, hσ.zero, ← hz₀, e.symm_apply_apply]
    obtain ⟨t, ht, htF⟩ : ∃ t ∈ Icc (0 : ℝ) 1, f t ∈ frontier (P.nbhd c) := by
      by_contra hno
      push Not at hno
      have hcl : ∀ t ∈ Icc (0 : ℝ) 1, f t ∉ P.nbhd c → f t ∉ closure (P.nbhd c) :=
        fun t ht hn hcl => hno t ht ⟨hcl, fun hin => hn ((P.isOpen_nbhd c).interior_eq ▸ hin)⟩
      obtain ⟨_, -, hy, hy'⟩ := isPreconnected_Icc.image f hf (P.nbhd c) (closure (P.nbhd c))ᶜ
        (P.isOpen_nbhd c) isClosed_closure.isOpen_compl
        (image_subset_iff.2 fun t ht => (em (f t ∈ P.nbhd c)).imp_right (hcl t ht))
        ⟨f 0, mem_image_of_mem f (by simp), h0 ▸ P.closure_inner c (subset_closure hz₀c)⟩
        ⟨f 1, mem_image_of_mem f (by simp),
          hcl 1 (by simp) (by simp only [f, hσ.one]; exact hnw)⟩
      exact hy' (subset_closure hy)
    have h1 := hηd c (e.symm (proj (σ t))) z₀ htF (subset_closure hz₀c)
    rw [hz₀, e.apply_symm_apply] at h1
    have h2 := LiftedSpace.dist_proj_le x (σ t)
    have h3 := hσ.dist_eq 0 (by simp) t ht
    rw [hσ.zero, zero_sub, abs_neg, abs_of_nonneg ht.1] at h3
    have h4 := mul_le_of_le_one_left (dist_nonneg (x := x) (y := w)) ht.2
    linarith [hδ₂η c, min_le_right δ₁ δ₂]
  have hsmooth : ∀ w, dist x w < min δ₁ δ₂ → w ∉ Branched.singularSet h := fun w hw hwS => by
    obtain ⟨z, hz, hzw⟩ := (mem_singularSet_cover_iff h hsurj).1 hwS
    have h1 := hstay w hw
    rw [← hzw, e.symm_apply_apply] at h1
    exact z.2 ⟨hz, by rw [hnear c ⟨z.1, hz⟩ (subset_closure h1)]; exact hc0⟩
  refine ⟨fun w hw => hsmooth w (mem_ball'.1 hw), ?_⟩
  obtain ⟨q, rfl⟩ := notMem_compl_iff.1 (hsmooth x (by rw [dist_self]; exact lt_min hδ₁ hδ₂))
  refine ⟨q, rfl, ?_⟩
  have hproj : ∀ w : LiftedSpace h, ((e.symm (proj (w : Completion (LiftedSpace h))) :
      ↥(deformedLinkVolume.cusps D.link a)ᶜ) : D.Space) = (p w : D.Space) := fun w => by
    rw [LiftedSpace.proj_coe]
    show ((e.symm (e _) : ↥(deformedLinkVolume.cusps D.link a)ᶜ) : D.Space) = _
    rw [e.symm_apply_apply]
  -- the tube is constant along the segment
  obtain ⟨σ, hσ, -⟩ := (hX (q : Completion (LiftedSpace h)) _
    (show 0 < dist (q : Completion (LiftedSpace h)) (deckHom h (P.mer i) q) + 1 by
      positivity)).segment _ (mem_ball_self (by positivity)) (deckHom h (P.mer i) q)
      (mem_ball.2 (by rw [dist_comm]; linarith))
  have hin : ∀ t ∈ Icc (0 : ℝ) 1,
      dist (q : Completion (LiftedSpace h)) (σ t) < min δ₁ δ₂ := fun t ht => by
    have h3 := hσ.dist_eq 0 (by simp) t ht
    rw [hσ.zero, zero_sub, abs_neg, abs_of_nonneg ht.1] at h3
    exact h3 ▸ (mul_le_of_le_one_left dist_nonneg ht.2).trans_lt hx
  choose w hw using fun t : Icc (0 : ℝ) 1 => notMem_compl_iff.1 (hsmooth _ (hin t.1 t.2))
  have hwc : Continuous w :=
    (Completion.coe_isometry (α := LiftedSpace h)).isEmbedding.continuous_iff.2
    ((continuousOn_iff_continuous_domRestrict.1 hσ.continuousOn).congr fun t => (hw t).symm)
  have hwn : ∀ t, (p (w t) : D.Space) ∈ P.nbhd c := fun t => by
    have h1 := hstay _ (hin t.1 t.2)
    rwa [← hw t, hproj] at h1
  have hconst := ((IsLocallyConstant.iff_eventually_eq _).2 fun t =>
    (hwc.tendsto t).eventually (P.eventually_tube c (w t) (hwn t))).apply_eq_of_isPreconnected
      isPreconnected_univ (x := ⟨0, by simp⟩) (mem_univ _) (y := ⟨1, by simp⟩) (mem_univ _)
  have h0 : w ⟨0, by simp⟩ = q :=
    Completion.coe_injective (LiftedSpace h) ((hw _).trans hσ.zero)
  have h1 : w ⟨1, by simp⟩ = ((P.mer i).1 q : E) :=
    Completion.coe_injective (LiftedSpace h) (((hw _).trans hσ.one).trans (deckHom_coe h _ q))
  simp only [h0, h1] at hconst
  refine (P.eq_of_conj i _ ?_).symm
  have := P.tube_deck c (P.mer i) q (by rw [← h0]; exact hwn _)
  rwa [← hconst] at this

variable {dev : E → Hyperbolic.UpperHalfSpace}
  (hdev : ∀ q, ∃ U ∈ 𝓝 q, ∀ q₁ ∈ U, ∀ q₂ ∈ U, dist (dev q₁) (dev q₂) =
    dist (smoothInclusion e (p q₁)) (smoothInclusion e (p q₂)))

include hsurj haxes hstab hX hdev in
/-- **The cusp functions**, with one constant for all cusps. -/
theorem exists_cuspFun [Nonempty E] : ∃ δ > 0, ∀ i, a (P.comp i) = 0 →
    ∃ (k : Completion (LiftedSpace h) → ℝ) (hol : Matrix.SpecialLinearGroup (Fin 2) ℂ),
      IsCuspFun (deckHom h (P.mer i)) δ k ∧
      (∀ x, k x ≤ Real.log (δ / 8) →
        ball x δ ⊆ (Branched.singularSet h)ᶜ ∧
          ∃ q : LiftedSpace h, (q : Completion (LiftedSpace h)) = x ∧ P.tube q = i) ∧
      ∀ c : ℝ, Real.exp c < δ / 4 → IsEnd (LiftedSpace.extend dev) (Branched.singularSet h)
        ⟨{x | k x ≤ c}, deckHom h (P.mer i), hol, Real.exp c / 2, 0⟩ := by
  obtain ⟨δ, hδ, hthick⟩ := P.exists_cusp_thick h hsurj haxes hstab hX
  refine ⟨δ, hδ, fun i hi => ?_⟩
  have : Nonempty (Completion (LiftedSpace h)) :=
    ⟨((↑) : LiftedSpace h → Completion (LiftedSpace h)) (Classical.arbitrary E)⟩
  obtain ⟨G, hG⟩ := LiftedSpace.exists_holonomy (h := h) hdev (P.mer i).1
    (fun q => congrArg (smoothInclusion e) (congrFun (P.mer i).2 q))
  obtain ⟨k, hol, hk, -, -, hEnd⟩ := exists_cuspEnd hX
    (LiftedSpace.isDeveloping_extension (h := h) hdev) (deckHom h (P.mer i))
    (deckHom h (P.shift i)) ((P.commute_shift i).map (deckHom h))
    (P.exists_sep h hsurj haxes hstab hi) hδ (fun x hx => (hthick i hi x hx).1) G hG
  refine ⟨k, hol, hk, fun x hx => hthick i hi x (hk.dist_lt_of_exp_lt ?_),
    fun c hc => (hEnd c hc).1⟩
  refine lt_of_le_of_lt (Real.exp_le_exp.2 hx) ?_
  rw [Real.exp_log (by linarith)]
  linarith

end Periphery

end FundamentalShadowLink
