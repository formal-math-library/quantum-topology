/-
Curves converging to a cover eventually follow its discs.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.OfLe
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Recognition.Follows
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Recognition.Lift
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Recognition.Liftable

/-!
# Curves near a cover follow its discs

Curves nearly within `C` outside discs shrinking to the branches and marks, with functions with
simple poles converging to a cover `f` away from these and the poles, eventually follow the discs
of the cover cut at any small radius, by a lift as near to the maps as desired.

## Main results

* `StableMappingClass.Moduli.CoverDiscs.Normalises.eventually_follows`
-/

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli.CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n} {F : CoverDiscs C} {f : C.carrier → ℂ}
  {P : Finset C.carrier} {r : ℂ} {R : ℝ}

/-- The branches and marks are no poles. -/
theorem HasNormalForms.disjoint_siteCentre (hR : F.HasNormalForms f P r R) :
    Disjoint (P : Set C.carrier) (range F.siteCentre) := by
  rw [disjoint_right]
  rintro _ ⟨s, rfl⟩ hP
  exact hR.pole_notMem _ hP _ ⟨0, mem_closedBall_self (by linarith [hR.two_lt]), rfl⟩

/-- A point of a disc is a branch or mark only at the centre of the disc of that site. -/
theorem HasNormalForms.symm_notMem_range_siteCentre (hR : F.HasNormalForms f P r R)
    {s : Cut F.crit C.nodes ⊕ Fin n} {z : ℂ} (hz : ‖z‖ ≤ R)
    (h : ∀ s', Sum.map Sum.inr id s' = s → z ≠ 0) :
    (F.coord s).symm z ∉ range F.siteCentre := by
  rintro ⟨s', he⟩
  obtain ⟨he', rfl⟩ := hR.eq_of_symm_eq (z := 0) (by simpa using by linarith [hR.two_lt]) hz he
  exact h s' he' rfl

/-- Off the open discs of radius `η` the cover is at a simple pole or unramified. -/
theorem Normalises.mem_or_order_eq_one (hN : F.Normalises f P r) {η : ℝ} (hη : 0 < η)
    {x : C.carrier} (hx : x ∈ F.outside η) :
    x ∈ P ∨ RiemannSurface.order (fun v => f v - f x) x = ((1 : ℤ) : WithTop ℤ) :=
  or_iff_not_imp_left.2 fun hP => hN.regular x hP fun _ he =>
    hx _ ⟨0, mem_ball_self hη, he.symm⟩

/-- **Eventually the curves follow the discs of the cover**, by lifts within any given
neighbourhood of the diagonal of the maps. -/
theorem Normalises.eventually_follows (hN : F.Normalises f P r) (hR : F.HasNormalForms f P r R)
    (hf0 : ∀ p ∈ P, f p = 0) {α : Type*} {l : Filter α} {D : α → StableNodalCurve g n}
    {h : ∀ a, C.carrier → (D a).carrier} {ρ ε : α → ℝ} (hρ : Tendsto ρ l (𝓝[>] 0))
    (hD : ∀ᶠ a in l, IsNearlyWithinBy F.siteCoord (ρ a) (ε a) (D a) (h a))
    (H : IsCurveLimit l C.node (fun a => (D a).node) h (range F.siteCentre))
    {q : ∀ a, P → (D a).carrier} (hq : IsPoleFamily l h Subtype.val q)
    {G : ∀ a, (D a).carrier → ℂ} (hG : ∀ a, G a ∈ polarFunctions (D a).node (q a))
    (hconv : ∀ K, IsCompact K → Disjoint K (range F.siteCentre ∪ P) →
      TendstoUniformlyOn (fun a x => G a (h a x)) f l K)
    {η : ℝ} (hη : 0 < η) (hη' : η < 1 / 32) (hgap : η < R - 2)
    {O : Set (C.carrier × C.carrier)} (hO : IsOpen O) (hdiag : ∀ x, (x, x) ∈ O) :
    ∀ᶠ a in l, ∃ neck cap U Φ, F.Follows f P r R η (D a) (h a) (G a) (q a) neck cap U Φ ∧
      ∀ x ∈ U, ∃ x', (x, x') ∈ O ∧ h a x' = Φ x := by
  have := C.compactSpace
  have hR2 := hR.two_lt
  have hηR : η ≤ R := by linarith
  have hr := norm_pos_iff.2 hN.scale_ne_zero
  -- the region of the lift
  have hK : IsCompact (F.outside η) := by
    rw [show F.outside η = ⋂ s, (F.openDisc s η)ᶜ from Set.ext fun x => by simp [outside]]
    exact (isClosed_iInter fun s => (hR.isOpen_openDisc s hηR).isClosed_compl).isCompact
  set Ω : Set C.carrier := {x | ∀ s, x ∉ F.disc (Sum.map Sum.inr id s) (η / 2)} with hΩdef
  have hΩ : IsOpen Ω := by
    rw [hΩdef, ofPred_forall]
    exact isOpen_iInter_of_finite fun s =>
      (hR.isCompact_disc _ (by linarith)).isClosed.isOpen_compl
  have hKΩ : F.outside η ⊆ Ω := fun x hx s hs =>
    hx _ (image_mono (closedBall_subset_ball (by linarith)) hs)
  have hΩB : Disjoint Ω (range F.siteCentre) := by
    rw [disjoint_right]
    rintro _ ⟨s, rfl⟩ hx
    exact hx s ⟨0, mem_closedBall_self (by linarith), rfl⟩
  obtain ⟨U, _, hU, hKU, hUΩ, -, -, hlift⟩ := eventually_exists_lift (F := G) hK hΩ hKΩ
    (fun K hKc hKΩ => (H.eventually_injOn K hKc (hΩB.mono_left hKΩ)).mono fun a ha => ha.1)
    fun x hx => isLiftablePoint_of_converges H hR.disjoint_siteCentre hN.mdifferentiableAt
      hN.order_pole hf0 hq hG hconv (disjoint_left.1 hΩB (hKΩ hx))
      (hN.mem_or_order_eq_one hη hx)
  have hlift' := hlift (O ∩ F.nearDiscs R (η / 4)) (hO.inter (isOpen_nearDiscs hR))
    fun x => ⟨hdiag x, mem_nearDiscs_self hR (by positivity) x⟩
  -- the values on the small discs and circles
  have hPdisc : ∀ s (t : ℝ), t ≤ R → Disjoint (F.disc s t) (P : Set C.carrier) := fun s t ht =>
    disjoint_left.2 fun x hx hP =>
      hR.pole_notMem x hP s (image_mono (closedBall_subset_closedBall ht) hx)
  have hcrit : ∀ᶠ a in l, ∀ j (z : ℂ), ‖z‖ ≤ η →
      ‖G a (h a ((F.coord (.inl (.inl j))).symm z)) - f (F.center (.inl (.inl j)))‖ <
        2 * ‖r‖ ^ 2 * η ^ 2 := by
    refine eventually_all.2 fun j => ?_
    have hd : Disjoint (F.disc (.inl (.inl j)) η) (range F.siteCentre ∪ P) := by
      refine disjoint_union_right.2 ⟨disjoint_left.2 ?_, hPdisc _ _ hηR⟩
      rintro _ ⟨z, hz, rfl⟩
      refine hR.symm_notMem_range_siteCentre ((mem_closedBall_zero_iff.1 hz).trans hηR) ?_
      rintro (p | i) he <;> simp at he
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hconv _ (hR.isCompact_disc _ hηR) hd)
      (‖r‖ ^ 2 * η ^ 2) (by positivity)] with a ha z hz
    have h₁ := ha _ ⟨z, mem_closedBall_zero_iff.2 hz, rfl⟩
    rw [hR.apply_symm _ z (mem_closedBall_zero_iff.2 (hz.trans hηR)), dist_eq_norm',
      ← sub_sub] at h₁
    refine (norm_le_norm_add_norm_sub' _ (r ^ 2 * z ^ 2)).trans_lt ?_
    have h₂ : ‖r ^ 2 * z ^ 2‖ ≤ ‖r‖ ^ 2 * η ^ 2 := by
      rw [norm_mul, norm_pow, norm_pow]
      gcongr
    exact lt_of_le_of_lt (add_le_add_left h₂ _) (by simp only [normalForm] at h₁; linarith)
  have hsite : ∀ᶠ a in l, ∀ s (z : ℂ), ‖z‖ = η →
      ‖G a (h a ((F.siteCoord s).symm z)) - f (F.siteCentre s)‖ < 2 * ‖r‖ * η := by
    refine eventually_all.2 fun s => ?_
    have hsub : sphere (0 : ℂ) η ⊆ closedBall 0 R :=
      sphere_subset_closedBall.trans (closedBall_subset_closedBall hηR)
    have hc : IsCompact ((F.siteCoord s).symm '' sphere 0 η) :=
      (isCompact_sphere _ _).image_of_continuousOn
        ((F.siteCoord s).continuousOn_symm.mono (hsub.trans (hR.subset_target _)))
    have hd : Disjoint ((F.siteCoord s).symm '' sphere 0 η) (range F.siteCentre ∪ P) := by
      refine disjoint_union_right.2 ⟨disjoint_left.2 ?_,
        (hPdisc _ R le_rfl).mono_left (image_mono hsub)⟩
      rintro _ ⟨z, hz, rfl⟩
      exact hR.symm_notMem_range_siteCentre (mem_closedBall_zero_iff.1 (hsub hz))
        fun _ _ => ne_of_mem_sphere hz hη.ne'
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hconv _ hc hd) (‖r‖ * η) (by positivity)]
      with a ha z hz
    have h₁ := ha _ ⟨z, mem_sphere_zero_iff_norm.2 hz, rfl⟩
    rw [show f ((F.siteCoord s).symm z) = f (F.siteCentre s) + r * z from
      (hR.apply_symm _ z (mem_closedBall_zero_iff.2 (hz.le.trans hηR))).trans
        (by rcases s with p | i <;> rfl), dist_eq_norm', ← sub_sub] at h₁
    refine (norm_le_norm_add_norm_sub' _ (r * z)).trans_lt ?_
    rw [norm_mul, hz]
    linarith
  -- the poles
  have hpole : ∀ᶠ a in l, ∀ j, ∃ x ∈ Moduli.core F.siteCoord η,
      (∀ s, x ∉ F.disc s R) ∧ h a x = q a j := by
    refine eventually_all.2 fun j => ?_
    refine (hq j _ ((isOpen_iInter_of_finite fun s =>
      (hR.isCompact_disc s le_rfl).isClosed.isOpen_compl).mem_nhds
        (mem_iInter.2 fun s => hR.pole_notMem _ j.2 s))).mono fun a ha => ?_
    obtain ⟨x, hx, hxq⟩ := ha
    exact ⟨x, fun s hs => mem_iInter.1 hx (Sum.map Sum.inr id s) (image_mono
      (ball_subset_closedBall.trans (closedBall_subset_closedBall hηR)) hs),
      fun s => mem_iInter.1 hx s, hxq⟩
  filter_upwards [hlift', hcrit, hsite, hpole, hD, hρ.eventually self_mem_nhdsWithin,
    (tendsto_nhds_of_tendsto_nhdsWithin hρ).eventually
      (ge_mem_nhds (show (0 : ℝ) < η / 8 by positivity))] with a ⟨Φ, hΦ, hΦi, hval, _, honto⟩ hc hs
      hp hDa hρ0 hρη
  obtain ⟨-, neck, cap, -, -, -, -, -, hfree, hneck, hcap, hdisj, hcover⟩ :=
    hDa.of_le F.isCoordinateSystem_siteCoord hρ0 (by linarith) (by linarith : η ≤ 1)
  obtain ⟨V, -, -, -, hVsub, hh, hinj, -⟩ := hDa
  have hsub : Moduli.core F.siteCoord (η / 8) ⊆ V := (core_antitone hρη).trans hVsub
  refine ⟨neck, cap, U, Φ, ⟨hR, hN.scale_ne_zero, hN.node_eq, hη, hη', hgap,
    hh.continuousOn.mono hsub, hinj.mono hsub, hfree, fun k => (hneck k).1,
    fun k => (hneck k).2, fun i => (hcap i).1, fun i => (hcap i).2, hdisj, hcover, hU, hKU, hΦ,
    hΦi, fun x hx => (hval x hx).1, fun x hx => ?_, honto, hc, hs, hp, hG a⟩, fun x hx => ?_⟩
  · obtain ⟨x', hxx', hx'⟩ := (hval x hx).2
    refine ⟨x', fun s hmem => ?_, hxx'.2, hx'⟩
    obtain ⟨v, hv, rfl⟩ := hmem
    rw [mem_ball_zero_iff] at hv
    obtain ⟨⟨u, hu, rfl⟩, -, hd⟩ := hxx'.2 (Sum.map Sum.inr id s)
      (Or.inr ⟨v, mem_closedBall_zero_iff.2 (by linarith), rfl⟩)
    rw [mem_ball_zero_iff] at hu
    have hvR : ‖v‖ ≤ R := by linarith
    simp only [siteCoord] at hd
    rw [(hR.coord_symm hu.le).2, (hR.coord_symm hvR).2] at hd
    refine hUΩ hx s ⟨u, mem_closedBall_zero_iff.2 ?_, rfl⟩
    linarith [norm_sub_norm_le u v]
  · exact (hval x hx).2.imp fun x' hx' => ⟨hx'.1.1, hx'.2⟩

end StableMappingClass.Moduli.CoverDiscs
