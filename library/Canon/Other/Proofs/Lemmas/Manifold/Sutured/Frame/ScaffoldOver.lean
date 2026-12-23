import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.Extension
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.ScaffoldStep
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.DiscClasses

/-!
# Scaffolds over smaller stages

A scaffold is over stages `k` in the side when its cores are images of these, discs retreat from
the side into them and maps to the circle on them come from the side up to lifts. This passes back
along a disc cut: a map to the circle on the cut side has lifts on the two caps, as these are
discs, so it extends over the handle, and it comes from the side along the shrink.

## Main definitions

* `Canon.Sutured.Scaffold.IsOver`

## Main results

* `Canon.Sutured.hasLiftOn_div_of_homotopy`
* `Canon.Sutured.Scaffold.IsOver.exists_of_cut`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff unitInterval

namespace Canon.Sutured

/-- A map to the circle followed by a homotopy of the identity differs from itself by a map with a
lift. -/
theorem hasLiftOn_div_of_homotopy {X : Type*} [TopologicalSpace X] {g : X → Circle} {S T : Set X}
    (hg : ContinuousOn g T) {H : ℝ × X → X} (hH : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ S))
    (hT : MapsTo H (Icc (0 : ℝ) 1 ×ˢ S) T) (h0 : ∀ x ∈ S, H (0, x) = x) :
    HasLiftOn (fun x => g (H (1, x)) / g x) S := by
  have hg0 : ContinuousOn g S := (hg.comp (hH.comp (by fun_prop : ContinuousOn
      (fun x => ((0 : ℝ), x)) S) fun x hx => ⟨left_mem_Icc.2 zero_le_one, hx⟩)
    fun x hx => hT ⟨left_mem_Icc.2 zero_le_one, hx⟩).congr fun x hx => congrArg g (h0 x hx).symm
  exact hasLiftOn_of_homotopy (H := fun p => g (H p) / g p.2)
    ((hg.comp hH hT).div' (hg0.comp continuousOn_snd fun p hp => hp.2))
    ⟨fun _ => 0, continuousOn_const, fun x hx => by simp [h0 x hx]⟩

/-- A map to the circle on a cap has a lift that depends on the point of the disc below it. -/
private theorem exists_lift_handleCap {τ : ℝ} (hτ : 0 < τ) {g : ℂ × ℝ → Circle}
    (hg : ContinuousOn g (Chartwise.handleCap τ)) :
    ∃ θ : C(ℂ, ℝ), ∀ p ∈ Chartwise.handleCap τ, Circle.exp (θ p.1) = g p := by
  have : CompactSpace (Chartwise.handleCap τ) :=
    isCompact_iff_compactSpace.1 (Chartwise.isCompact_handleCap τ)
  let q : Chartwise.handleCap τ → closedBall (0 : ℂ) 1 := fun p =>
    ⟨p.1.1, mem_closedBall_zero_iff.2 (Chartwise.norm_le_one_of_mem_handleCap p.2)⟩
  have hqc : Continuous q := by fun_prop
  have hq : Bijective q := by
    refine ⟨fun p r hpr => ?_, fun w => ?_⟩
    · have h1 : p.1.1 = r.1.1 := congrArg Subtype.val hpr
      refine Subtype.ext (Prod.ext h1 ((Chartwise.strictMonoOn_handleModel hτ p.1.1).injOn
        p.2.2 r.2.2 ?_))
      show Chartwise.handleModel τ (p.1.1, p.1.2) = Chartwise.handleModel τ (p.1.1, r.1.2)
      rw [Prod.mk.eta, p.2.1, h1, Prod.mk.eta, r.2.1]
    · have hend : Chartwise.handleModel τ ((w : ℂ), τ) = 1 - ‖(w : ℂ)‖ ^ 2 :=
        Chartwise.handleModel_of_le (p := ((w : ℂ), τ)) hτ (le_abs_self τ)
      have h1 : ‖(w : ℂ)‖ ^ 2 ≤ 1 :=
        pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 w.2)
      obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc hτ.le
        (f := fun t => Chartwise.handleModel τ ((w : ℂ), t))
        ((Chartwise.contDiff_handleModel τ).continuous.comp
          (continuous_const.prodMk continuous_id)).continuousOn
        (show (0 : ℝ) ∈ Icc _ _ from
          ⟨(Chartwise.handleModel_neg (w : ℂ)).le, by rw [hend]; linarith⟩)
      exact ⟨⟨((w : ℂ), t), ht0, ht⟩, rfl⟩
  let r := hqc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective q hq)
  let G : C(ℂ, Circle) :=
    ⟨fun z => g (r.symm ⟨_, Chartwise.discRetraction_mem z⟩ : Chartwise.handleCap τ),
      hg.comp_continuous (continuous_subtype_val.comp (r.symm.continuous.comp
        (Chartwise.continuous_discRetraction.subtype_mk _))) fun z => Subtype.coe_prop _⟩
  obtain ⟨t, ht⟩ := Circle.exp_surjective (G 0)
  obtain ⟨θ, ⟨-, hθ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts G 0 t ht
  refine ⟨θ, fun p hp => (congrFun hθ p.1).trans ?_⟩
  have hz : Chartwise.discRetraction p.1 = p.1 := Chartwise.discRetraction_of_mem
    (mem_closedBall_zero_iff.2 (Chartwise.norm_le_one_of_mem_handleCap hp))
  show g (r.symm ⟨Chartwise.discRetraction p.1, _⟩ : Chartwise.handleCap τ) = g p
  rw [show r.symm ⟨Chartwise.discRetraction p.1, Chartwise.discRetraction_mem p.1⟩ = ⟨p, hp⟩ from
    r.symm_apply_eq.2 (Subtype.ext hz)]

variable {N : Type} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h h₁ : N → ℝ}
  {e : OpenPartialHomeomorph (ℂ × ℝ) N} {τ : ℝ}

/-- A map to the circle on a cut side extends over the handle. -/
theorem exists_extend_handleCut (he : Chartwise.IsMeridianChart h e)
    (hc : Chartwise.IsHandleCut h e τ h₁) {g : N → Circle}
    (hg : ContinuousOn g {x | 0 ≤ h₁ x}) :
    ∃ G : N → Circle, ContinuousOn G {x | 0 ≤ h x} ∧ EqOn G g {x | 0 ≤ h₁ x} := by
  classical
  have hτ := hc.pos
  set C := Chartwise.handleCap τ
  set H := e '' Chartwise.handleRegion τ
  have hflip : ∀ p ∈ C, (p.1, -p.2) ∈ e.source := fun p hp => hc.slab_subset
    ⟨mem_closedBall_zero_iff.2 ((Chartwise.norm_le_one_of_mem_handleCap hp).trans
      (le_add_of_nonneg_right hτ.le)), by constructor <;> linarith [hp.2.1, hp.2.2]⟩
  have hsrc : C ⊆ e.source := fun p hp => hc.slab_subset
    ⟨mem_closedBall_zero_iff.2 ((Chartwise.norm_le_one_of_mem_handleCap hp).trans
      (le_add_of_nonneg_right hτ.le)), by constructor <;> linarith [hp.2.1, hp.2.2]⟩
  have hzero : ∀ p ∈ C, 0 ≤ h₁ (e p) ∧ 0 ≤ h₁ (e (p.1, -p.2)) := fun p hp =>
    ⟨((hc.eq_zero_iff_chart p (hsrc hp)).2 hp.1).ge, ((hc.eq_zero_iff_chart _ (hflip p hp)).2
      ((Chartwise.handleModel_neg_snd τ p.1 p.2).trans hp.1)).ge⟩
  obtain ⟨θp, hθp⟩ := exists_lift_handleCap hτ (g := fun p => g (e p))
    (hg.comp (e.continuousOn.mono hsrc) fun p hp => (hzero p hp).1)
  obtain ⟨θm, hθm⟩ := exists_lift_handleCap hτ (g := fun p => g (e (p.1, -p.2)))
    (hg.comp (e.continuousOn.comp (by fun_prop) hflip) fun p hp => (hzero p hp).2)
  obtain ⟨t, ht, ht0⟩ := Chartwise.exists_handleCap_center hτ
  obtain ⟨q, hq, hqmin⟩ := (Chartwise.isCompact_handleCap τ).exists_isMinOn
    ⟨((0 : ℂ), t), ht0⟩ continuous_snd.continuousOn
  have hm : 0 < q.2 := Chartwise.pos_of_mem_handleCap hq
  -- the blend of the two lifts along the axis
  let θ : ℂ × ℝ → ℝ := fun p =>
    θm p.1 + max 0 (min 1 ((p.2 + q.2) / (2 * q.2))) * (θp p.1 - θm p.1)
  have hθc : Continuous θ := by fun_prop
  have hup : ∀ p ∈ C, Circle.exp (θ p) = g (e p) := fun p hp => by
    have h1 : 1 ≤ (p.2 + q.2) / (2 * q.2) :=
      (one_le_div (by linarith)).2 (by linarith [show q.2 ≤ p.2 from hqmin hp])
    simp only [θ, min_eq_left h1, max_eq_right zero_le_one, one_mul, add_sub_cancel]
    exact hθp p hp
  have hdown : ∀ p ∈ C, Circle.exp (θ (p.1, -p.2)) = g (e (p.1, -p.2)) := fun p hp => by
    have h1 : (-p.2 + q.2) / (2 * q.2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [show q.2 ≤ p.2 from hqmin hp]) (by linarith)
    simp only [θ, max_eq_left ((min_le_right _ _).trans h1), zero_mul, add_zero]
    exact hθm p hp
  have hagree : ∀ x ∈ H, 0 ≤ h₁ x → g x = Circle.exp (θ (e.symm x)) := fun x hx hx0 => by
    obtain ⟨p, hp, rfl⟩ := hx
    have hm := (hc.eq_zero_iff_chart p (hc.handleRegion_subset hp)).1
      ((hc.nonneg_and_nonpos_of_mem he (mem_image_of_mem e hp)).2.antisymm hx0)
    rw [e.left_inv (hc.handleRegion_subset hp)]
    rcases le_total 0 p.2 with h2 | h2
    · exact (hup p ⟨hm, h2, (le_abs_self _).trans hp.2.1⟩).symm
    · have := hdown (p.1, -p.2) ⟨(Chartwise.handleModel_neg_snd τ p.1 p.2).trans hm,
        neg_nonneg.2 h2, (neg_le_abs _).trans hp.2.1⟩
      simpa using this.symm
  let G : N → Circle := fun x => if 0 ≤ h₁ x then g x else Circle.exp (θ (e.symm x))
  refine ⟨G, ?_, fun x hx => if_pos hx⟩
  have hH : ContinuousOn G H := by
    have hsub : H ⊆ e.target := by
      rintro _ ⟨p, hp, rfl⟩
      exact e.map_source (hc.handleRegion_subset hp)
    refine ((Circle.exp.continuous.comp hθc).comp_continuousOn (e.continuousOn_symm.mono hsub)
      ).congr fun x hx => ?_
    by_cases h0 : 0 ≤ h₁ x
    · exact (if_pos h0).trans (hagree x hx h0)
    · exact if_neg h0
  refine ((hg.congr fun x hx => if_pos hx).union_of_isClosed hH
    (isClosed_le continuous_const hc.contMDiff.continuous) hc.isClosed_image_handleRegion).mono
    fun x hx => ?_
  by_cases hxH : x ∈ H
  · exact .inr hxH
  · refine .inl (show 0 ≤ h₁ x from ?_)
    obtain ⟨h1, h2⟩ := hc.sign_iff_of_notMem he hxH
    rw [le_iff_lt_or_eq, h1, eq_comm, h2, @eq_comm _ (h x), ← le_iff_lt_or_eq]
    exact hx

namespace Scaffold

/-- The cores are images of the stages `k` in the side, discs retreat into these from the side,
and maps to the circle on them come from the side up to lifts. -/
structure IsOver {h : N → ℝ} (S : Scaffold h) (k : Fin S.card → N → ℝ) : Prop where
  isStage : ∀ i, Chartwise.IsStage {x | 0 ≤ k i x} (k i)
  disjoint : Pairwise fun i j => Disjoint {x | 0 ≤ k i x} {x | 0 ≤ k j x}
  subset : ∀ i, {x | 0 ≤ k i x} ⊆ {x | 0 ≤ h x}
  discsRetreat : ∀ i, Chartwise.DiscsRetreat {x | 0 ≤ h x} {x | 0 ≤ k i x}
  image : ∀ i, ∃ Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, S.core i = k i ∘ Φ.symm
  extend : ∀ g : Fin S.card → N → Circle, (∀ i, ContinuousOn (g i) {x | 0 ≤ k i x}) →
    ∃ G : N → Circle, ContinuousOn G {x | 0 ≤ h x} ∧
      ∀ i, HasLiftOn (fun x => G x / g i x) {x | 0 ≤ k i x}

variable [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N]

/-- A scaffold of a cut side over stages gives one of the side over some of them. -/
theorem IsOver.exists_of_cut {S₁ : Scaffold h₁} {k : Fin S₁.card → N → ℝ} (ho : S₁.IsOver k)
    (hh : Chartwise.IsCompactSide h) {ε : ℝ} (hε : 0 < ε) (hs : Chartwise.IsShrinkHeight h ε)
    {Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N}
    (hΦ : ∀ x, (0 < h (Φ x) ↔ 0 < h x - ε) ∧ (h (Φ x) = 0 ↔ h x - ε = 0))
    (hhε : Chartwise.IsCompactSide fun x => h x - ε)
    (he : Chartwise.IsMeridianChart (fun x => h x - ε) e)
    (hc : Chartwise.IsHandleCut (fun x => h x - ε) e τ h₁)
    (hb : Chartwise.SpheresBoundBalls {x | 0 < h₁ x}) :
    ∃ (S : Scaffold h) (idx : Fin S.card → Fin S₁.card), S.IsOver (k ∘ idx) := by
  obtain ⟨S', Ψ, hS'⟩ := Scaffold.exists_of_cut S₁ hhε hb he hc
  choose idx hidx using hS'
  have hinj : Injective idx := fun i j hij => by_contra fun hne => by
    obtain ⟨x, hx⟩ := (S'.isStage i).isConnected.nonempty
    exact disjoint_left.1 (S'.disjoint hne) hx
      (show 0 ≤ S'.core j x by rw [hidx j, ← hij, ← hidx i]; exact hx)
  obtain ⟨hsub, hr⟩ := hc.discsRetreat he hh (hc.isCompactSide he hhε) hε hs
  refine ⟨S'.map hhε.contMDiff hh Φ hΦ, idx, fun i => ho.isStage _,
    fun i j hij => ho.disjoint (hinj.ne hij),
    fun i x hx => (show 0 < h x from hsub (ho.subset _ hx)).le,
    fun i => hr.trans (ho.discsRetreat _) (ho.subset _), fun i => ?_, fun g hg => ?_⟩
  · obtain ⟨Θ, hΘ⟩ := ho.image (idx i)
    refine ⟨Θ.trans (Ψ.trans Φ), funext fun x => ?_⟩
    show S'.core i (Φ.symm x) = _
    rw [hidx i, hΘ]
    rfl
  classical
  -- the maps on all stages, then on the cut side, over the handle and along the shrink
  let g₁ : Fin S₁.card → N → Circle := Function.extend idx g fun _ _ => 1
  have hg₁ : ∀ i, g₁ (idx i) = g i := fun i => hinj.extend_apply g _ i
  obtain ⟨G₁, hG₁, hlift⟩ := ho.extend g₁ fun j => by
    by_cases hj : ∃ i, idx i = j
    · obtain ⟨i, rfl⟩ := hj
      exact (hg₁ i).symm ▸ hg i
    · rw [show g₁ j = fun _ => 1 from Function.extend_apply' g _ j hj]
      exact continuousOn_const
  obtain ⟨G, hG, hGeq⟩ := exists_extend_handleCut he hc hG₁
  obtain ⟨c, F, hF, hc1, -⟩ := hs
  refine ⟨fun x => G (c x), hG.comp c.continuous.continuousOn
    fun x hx => sub_nonneg.2 ((hc1 x).2 hx), fun i => ?_⟩
  have hside : {x | 0 ≤ k (idx i) x} ⊆ {x | 0 ≤ h₁ x} := ho.subset _
  have hhom := hasLiftOn_div_of_homotopy hG (S := {x | 0 ≤ h x - ε})
    (H := fun p => F (projIcc 0 1 zero_le_one p.1, p.2)) (by fun_prop)
    (fun p hp => sub_nonneg.2 ((sub_nonneg.1 hp.2).trans (hF _ _)))
    fun x _ => by simp
  refine (((hhom.mono fun x hx => hc.nonneg_of_nonneg he (hside hx)).congr
    fun x hx => ?_).mul (hg₁ i ▸ hlift (idx i))).congr fun x _ => div_mul_div_cancel _ _ _
  show G (F (projIcc 0 1 zero_le_one 1, x)) / G x = G (c x) / G₁ x
  rw [hGeq (hside hx), projIcc_right]
  exact congrArg (fun y => G y / G₁ x) (F.apply_one x)

end Scaffold

end Canon.Sutured

end
