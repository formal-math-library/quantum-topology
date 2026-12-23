/-
Simple closed curves of a hyperbolic surface with a closed lift bound discs, and conversely.
-/
import Canon.Lemmas.Teichmuller.Penner.PantsLifts
import Mathlib.Analysis.Convex.Contractible

/-!
# Simple closed curves with a closed lift

Let `p : ℍ → S` uniformise a surface and let `γ` be a closed curve of `S` without double points.
If a lift of `γ` is closed, it bounds a disc of the upper half-plane, and a deck transformation
that is not trivial moves this disc off itself: otherwise it would move the disc into itself and
have a finite orbit there.  So the disc goes injectively to a disc of `S` bounded by `γ`.
Conversely, the boundary of a disc of `S` has closed lifts.

## Main statements

* `Teichmuller.IsUniformization.exists_disc_of_periodic_lift`: the disc.
* `Teichmuller.IsUniformization.periodic_lift_of_disc`: the converse.
-/

open UpperHalfPlane Set Topology
open scoped MatrixGroups

noncomputable section

namespace Teichmuller

variable {S : Type*} [TopologicalSpace S] {Δ : Subgroup SL(2, ℝ)} {p : ℍ → S}

/-- A closed path of the upper half-plane without double points traces a Jordan curve. -/
theorem isJordanCurve_coe_range_of_periodic {l : C(ℝ, ℍ)} (hl : Function.Periodic l 1)
    (hinj : ∀ s t, l s = l t → ∃ m : ℤ, t = s + m) :
    Jordan.IsJordanCurve (UpperHalfPlane.coe '' range l) := by
  set e := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm
  have hlift : Continuous hl.lift := by
    rw [isQuotientMap_quotient_mk'.continuous_iff]
    exact l.continuous
  refine ⟨fun u => (hl.lift (e u) : ℂ), UpperHalfPlane.continuous_coe.comp
    (hlift.comp e.continuous), fun u v huv => e.injective ?_, ?_⟩
  · replace huv : hl.lift (e u) = hl.lift (e v) := UpperHalfPlane.ext huv
    revert huv
    generalize e u = a
    generalize e v = b
    induction a using QuotientAddGroup.induction_on with | _ a =>
    induction b using QuotientAddGroup.induction_on with | _ b =>
    intro hab
    obtain ⟨k, rfl⟩ := hinj a b hab
    simp
  · rw [range_comp' UpperHalfPlane.coe, show (fun u => hl.lift (e u)) = hl.lift ∘ e from rfl,
      e.surjective.range_comp hl.lift]
    congr 1
    ext z
    constructor
    · rintro ⟨a, rfl⟩
      induction a using QuotientAddGroup.induction_on with | _ a => exact ⟨a, rfl⟩
    · rintro ⟨s, rfl⟩
      exact ⟨(s : AddCircle (1 : ℝ)), rfl⟩

/-- The inside and the cell of a Jordan curve of the upper half-plane, read in the half-plane. -/
theorem isPreconnected_and_isCompact_of_isJordanCurve {L : Set ℍ}
    (hJ : Jordan.IsJordanCurve (UpperHalfPlane.coe '' L)) :
    IsPreconnected (UpperHalfPlane.coe ⁻¹' Jordan.inside (UpperHalfPlane.coe '' L)) ∧
      IsCompact (UpperHalfPlane.coe ⁻¹' Jordan.cell (UpperHalfPlane.coe '' L)) ∧
      UpperHalfPlane.coe '' (UpperHalfPlane.coe ⁻¹' Jordan.cell (UpperHalfPlane.coe '' L)) =
        Jordan.cell (UpperHalfPlane.coe '' L) := by
  set J := UpperHalfPlane.coe '' L
  have him : ∀ w ∈ J, 0 < w.im := by
    rintro _ ⟨u, -, rfl⟩
    exact u.im_pos
  have hsub : Jordan.cell J ⊆ range UpperHalfPlane.coe := fun w hw =>
    ⟨⟨w, cell_subset_upperHalfPlane hJ.isCompact him w hw⟩, rfl⟩
  have himg : UpperHalfPlane.coe '' (UpperHalfPlane.coe ⁻¹' Jordan.cell J) = Jordan.cell J := by
    rw [image_preimage_eq_inter_range, inter_eq_left.2 hsub]
  refine ⟨?_, ?_, himg⟩
  · rw [← UpperHalfPlane.isEmbedding_coe.isPreconnected_image, image_preimage_eq_inter_range,
      inter_eq_left.2 (subset_union_left.trans hsub)]
    exact hJ.isConnected_inside.isPreconnected
  · rw [UpperHalfPlane.isEmbedding_coe.isCompact_iff, himg]
    obtain ⟨γ, hγ, hγi, hγr⟩ := hJ
    obtain ⟨f, hf, -, hfr⟩ := Jordan.exists_isEmbedding_closedBall hγ hγi
    have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
    rw [← hγr, ← hfr]
    exact isCompact_range hf.continuous

/-- **Deck transformations move the disc of a closed lift off itself.**  If two points of the
cell of a closed lift without double points lie in one orbit, they are equal. -/
theorem IsUniformization.injOn_cell (hp : IsUniformization Δ p) [T1Space S] {l : C(ℝ, ℍ)}
    (hl : Function.Periodic l 1) (hinj : ∀ s t, p (l s) = p (l t) → ∃ m : ℤ, t = s + m) :
    InjOn p (UpperHalfPlane.coe ⁻¹' Jordan.cell (UpperHalfPlane.coe '' range l)) := by
  set J := UpperHalfPlane.coe '' range l
  have hJ : Jordan.IsJordanCurve J :=
    isJordanCurve_coe_range_of_periodic hl fun s t e => hinj s t (congrArg p e)
  obtain ⟨hRc, hQ, hQimg⟩ := isPreconnected_and_isCompact_of_isJordanCurve hJ
  set R : Set ℍ := UpperHalfPlane.coe ⁻¹' Jordan.inside J
  set Q : Set ℍ := UpperHalfPlane.coe ⁻¹' Jordan.cell J
  have hQ' : ∀ u ∈ Q, u ∈ R ∨ u ∈ range l := fun u hu => hu.imp_right fun h => by
    obtain ⟨v, hv, e⟩ := h
    rwa [← UpperHalfPlane.ext e]
  -- an element that carries a point of the curve to the curve is trivial
  have hcurve : ∀ N ∈ Δ, ∀ u ∈ range l, N • u ∈ range l → ∀ z : ℍ, N • z = z := by
    rintro N hN _ ⟨s, rfl⟩ ⟨t, ht⟩
    obtain ⟨m, rfl⟩ := hinj s t (by rw [ht, hp.apply_smul hN])
    refine hp.smul_eq_of_fix hN (z := l s) ?_
    rw [← ht]
    simpa using hl.int_mul m s
  -- a forward orbit in the cell makes an element trivial
  have horbit : ∀ N ∈ Δ, ∀ u : ℍ, (∀ n : ℕ, N ^ n • u ∈ Q) → ∀ z : ℍ, N • z = z := by
    intro N hN u h
    have cov : IsCoveringMap p := isCoveringMap_of_orbits Δ p hp.2.1 hp.2.2.1 hp.2.2.2
    have hfin : (Q ∩ p ⁻¹' {p u}).Finite :=
      (hQ.inter_right (isClosed_singleton.preimage cov.continuous)).finite
        ((IsDiscrete.mk (cov (p u)).discreteTopology_fiber).mono inter_subset_right)
    have := hfin.to_subtype
    obtain ⟨n, m, hnm, e⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ =>
      (⟨N ^ n • u, h n, hp.apply_smul (Δ.pow_mem hN n) u⟩ : ↥(Q ∩ p ⁻¹' {p u})))
    refine hp.smul_eq_of_zpow hN (sub_ne_zero.2 (by exact_mod_cast hnm : (n : ℤ) ≠ m)) (z := u) ?_
    have e' : N ^ (n : ℤ) • u = N ^ (m : ℤ) • u := by
      rw [zpow_natCast, zpow_natCast]
      exact congrArg Subtype.val e
    rw [sub_eq_neg_add, zpow_add, mul_smul, e', ← mul_smul, ← zpow_add, neg_add_cancel, zpow_zero,
      one_smul]
  -- an element that carries a point of the curve into the inside is trivial
  have hnested : ∀ N ∈ Δ, ∀ u ∈ range l, N • u ∈ R → ∀ z : ℍ, N • z = z := by
    intro N hN u hu hNu
    by_contra hne
    have hd : ∀ w ∈ range l, N • w ∉ range l := fun w hw h => hne (hcurve N hN w hw h)
    set T : Set ℍ → Set ℂ := fun A => UpperHalfPlane.coe '' ((fun z : ℍ => N • z) '' A)
    have hTl : T (range l) ⊆ Jordan.inside J := by
      refine Jordan.subset_inside_of_isPreconnected
        (((isPreconnected_range l.continuous).image _ (continuous_const_smul N).continuousOn).image
          _ UpperHalfPlane.continuous_coe.continuousOn) ?_
        (mem_image_of_mem _ (mem_image_of_mem _ hu)) hNu
      rw [disjoint_left]
      rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩ ⟨v, hv, e⟩
      exact hd w hw ((UpperHalfPlane.ext e : v = N • w) ▸ hv)
    have hU : IsOpen (T R) := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _
      ((Homeomorph.smul N).isOpenMap _ (hJ.isOpen_inside.preimage UpperHalfPlane.continuous_coe))
    have hTQ : IsCompact (T Q) :=
      (hQ.image (continuous_const_smul N)).image UpperHalfPlane.continuous_coe
    have hRQ : T R ⊆ T Q := image_mono (image_mono fun z hz => Or.inl hz)
    have hout : Disjoint (Jordan.outside J) (T R) := by
      refine disjoint_left.2 fun a ha haU => Jordan.not_isBounded_outside hJ.isCompact
        (hTQ.isBounded.subset fun b hb => hRQ ?_)
      refine (hJ.isConnected_outside.isPreconnected.subset_left_of_subset_union hU
        isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure)
        (fun x hx => ?_) ⟨a, ha, haU⟩) hb
      by_contra h
      rw [mem_union, mem_compl_iff, not_or, not_not] at h
      obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := (hTQ.isClosed.closure_subset_iff.2 hRQ) h.2
      rcases hQ' w hw with hw' | hw'
      · exact h.1 (mem_image_of_mem _ (mem_image_of_mem _ hw'))
      · exact disjoint_left.1 (Jordan.disjoint_inside_outside J)
          (hTl (mem_image_of_mem _ (mem_image_of_mem _ hw'))) hx
    have hstep : ∀ w ∈ Q, N • w ∈ Q := by
      intro w hw
      rcases hQ' w hw with hw' | hw'
      · show (N • w : ℍ).1 ∈ Jordan.cell J
        by_contra h
        refine disjoint_left.1 hout ((Jordan.mem_inside_or_mem_outside fun h' => h (Or.inr h'))
          |>.resolve_left fun h' => h (Or.inl h')) (mem_image_of_mem _ (mem_image_of_mem _ hw'))
      · exact Or.inl (hTl (mem_image_of_mem _ (mem_image_of_mem _ hw')))
    refine hne (horbit N hN u fun n => ?_)
    induction n with
    | zero => rw [pow_zero, one_smul]; exact Or.inr (mem_image_of_mem _ hu)
    | succ n ih => rw [pow_succ', mul_smul]; exact hstep _ ih
  intro u hu v hv huv
  obtain ⟨N, hN, rfl⟩ := (hp.2.2.2 u v).1 huv
  by_contra hne
  have hd1 : ∀ M ∈ Δ, (∃ z : ℍ, M • z ≠ z) → ∀ w ∈ range l, M • w ∉ Q := by
    rintro M hM ⟨z, hz⟩ w hw h
    rcases hQ' _ h with h' | h'
    exacts [hz (hnested M hM w hw h' z), hz (hcurve M hM w hw h' z)]
  have hN' : ∃ z : ℍ, N • z ≠ z := ⟨u, Ne.symm hne⟩
  have hNi : ∃ z : ℍ, N⁻¹ • z ≠ z := ⟨N • u, by rwa [inv_smul_smul]⟩
  have huR : u ∈ R := (hQ' u hu).resolve_right fun h => hd1 N hN hN' u h hv
  have hvR : N • u ∈ R :=
    (hQ' _ hv).resolve_right fun h => hd1 _ (Δ.inv_mem hN) hNi _ h (by rwa [inv_smul_smul])
  have hstep : ∀ w ∈ R, N • w ∈ R := fun w hw =>
    Jordan.subset_inside_of_isPreconnected
      ((hRc.image _ (continuous_const_smul N).continuousOn).image _
        UpperHalfPlane.continuous_coe.continuousOn)
      (by
        rw [disjoint_left]
        rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ ⟨y, hy, e⟩
        exact hd1 _ (Δ.inv_mem hN) hNi y hy
          (Or.inl (by rw [UpperHalfPlane.ext e, inv_smul_smul]; exact hx)))
      (mem_image_of_mem _ (mem_image_of_mem _ huR)) hvR
      (mem_image_of_mem _ (mem_image_of_mem _ hw))
  refine hne (horbit N hN u (fun n => ?_) u).symm
  induction n with
  | zero => rw [pow_zero, one_smul]; exact hu
  | succ n ih =>
    rw [pow_succ', mul_smul]
    refine Or.inl (hstep _ ?_)
    clear ih
    induction n with
    | zero => rwa [pow_zero, one_smul]
    | succ n ih => rw [pow_succ', mul_smul]; exact hstep _ ih

/-- **A simple closed curve with a closed lift bounds a disc.** -/
theorem IsUniformization.exists_disc_of_periodic_lift (hp : IsUniformization Δ p) [T2Space S]
    {l : C(ℝ, ℍ)} (hl : Function.Periodic l 1)
    (hinj : ∀ s t, p (l s) = p (l t) → ∃ m : ℤ, t = s + m) :
    ∃ d : C(Metric.closedBall (0 : ℂ) 1, S), IsEmbedding d ∧
      d '' {z | ‖(z : ℂ)‖ = 1} = range fun s => p (l s) := by
  have hJ := isJordanCurve_coe_range_of_periodic hl fun s t e => hinj s t (congrArg p e)
  obtain ⟨-, -, hQimg⟩ := isPreconnected_and_isCompact_of_isJordanCurve hJ
  have hinjQ := hp.injOn_cell hl hinj
  obtain ⟨γ, hγ, hγi, hγr⟩ := hJ
  obtain ⟨f, hf, hfS, hfr⟩ := Jordan.exists_isEmbedding_closedBall hγ hγi
  rw [hγr] at hfS hfr
  have hmem : ∀ z, ∃ w : ℍ,
      w ∈ UpperHalfPlane.coe ⁻¹' Jordan.cell (UpperHalfPlane.coe '' range l) ∧
        (w : ℂ) = f z := fun z => by
    have h : f z ∈ Jordan.cell (UpperHalfPlane.coe '' range l) := hfr ▸ mem_range_self z
    rw [← hQimg] at h
    exact h
  choose F hF hFf using hmem
  have hFc : Continuous F := by
    rw [UpperHalfPlane.isEmbedding_coe.continuous_iff]
    exact hf.continuous.congr fun z => (hFf z).symm
  have hcont : Continuous fun z => p (F z) := hp.2.1.continuous.comp hFc
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  refine ⟨⟨_, hcont⟩, (hcont.isClosedEmbedding fun x y e => hf.injective ?_).isEmbedding, ?_⟩
  · rw [← hFf, ← hFf, hinjQ (hF x) (hF y) e]
  · ext a
    constructor
    · rintro ⟨z, hz, rfl⟩
      have h : f z ∈ UpperHalfPlane.coe '' range l := hfS ▸ mem_image_of_mem f hz
      obtain ⟨_, ⟨s, rfl⟩, e⟩ := h
      exact ⟨s, congrArg p (UpperHalfPlane.ext (e.trans (hFf z).symm))⟩
    · rintro ⟨s, rfl⟩
      have h : (l s : ℂ) ∈ f '' {z | ‖(z : ℂ)‖ = 1} :=
        hfS ▸ mem_image_of_mem _ (mem_range_self s)
      obtain ⟨z, hz, e⟩ := h
      exact ⟨z, hz, congrArg p (UpperHalfPlane.ext ((hFf z).trans e))⟩

/-- **The boundary of a disc has closed lifts.** -/
theorem IsUniformization.periodic_lift_of_disc (hp : IsUniformization Δ p) {γ : ℝ → S}
    (hγ : Continuous γ) (hper : Function.Periodic γ 1) {d : C(Metric.closedBall (0 : ℂ) 1, S)}
    (hd : IsEmbedding d) (hrange : range γ ⊆ range d) {l : C(ℝ, ℍ)}
    (hl : ∀ s, p (l s) = γ s) : Function.Periodic l 1 := by
  have cov : IsCoveringMap p := isCoveringMap_of_orbits Δ p hp.2.1 hp.2.2.1 hp.2.2.2
  obtain ⟨e, he⟩ : ∃ e : ℍ, p e = d ⟨0, by simp⟩ := hp.2.1.surjective _
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall 0 1).contractibleSpace ⟨0, by simp⟩
  have : LocallyPathConnectedSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  obtain ⟨D, ⟨-, hD⟩, -⟩ := cov.existsUnique_continuousMap_lifts d _ e he
  choose z hz using fun s => hrange (mem_range_self (f := γ) s)
  have hzc : Continuous z := hd.continuous_iff.2 (hγ.congr fun s => (hz s).symm)
  have hzper : ∀ s, z (s + 1) = z s := fun s => hd.injective (by rw [hz, hz, hper])
  have hD' : ∀ s, p (D (z s)) = γ s := fun s => (congrFun hD _).trans (hz s)
  obtain ⟨N, hN, hN0⟩ := (hp.2.2.2 (D (z 0)) (l 0)).1 (by rw [hD', hl])
  have h := congrFun (cov.eq_of_comp_eq (g₁ := fun s => N • D (z s)) (g₂ := l)
    ((continuous_const_smul N).comp (D.continuous.comp hzc)) l.continuous
    (funext fun s => by simp only [Function.comp_apply]; rw [hp.apply_smul hN, hD', hl]) 0 hN0)
  intro s
  rw [← h, ← h, hzper]

end Teichmuller
