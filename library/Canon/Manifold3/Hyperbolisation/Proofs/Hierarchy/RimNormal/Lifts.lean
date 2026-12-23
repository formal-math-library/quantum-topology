/-
Lifted circles, sections over simply connected sets, and arcs of a circle.
-/
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.RimNormal.Crossing
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Lifted circles and the arcs of a circle

A circle lifts to lines and circles of the cover, a simply connected set to copies of itself. A
component of the trace of a closed set on a circle that leaves it is an arc, and if the circle
crosses at the finitely many marked points of the frontier the arc has two marked points, its
ends. A lifted circle that crosses a lifted collared set changes sides.

## Main results

* `Manifold3.Hyperbolisation.exists_lifted_circle`: the lifts of a circle.
* `Manifold3.Hyperbolisation.exists_section_component`: the lifts of a simply connected set.
* `Manifold3.Hyperbolisation.exists_pair_component`: the two ends of an arc.
* `Canon.TwoSidedCut.sides_of_both_sides`: a crossing changes sides.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Function Topology Filter
open scoped Real

namespace Manifold3.Hyperbolisation

variable {M W : Type*} [TopologicalSpace M] [TopologicalSpace W] {p : W → M}

/-- The exponential of the circle is open. -/
theorem isOpenMap_circleExp : IsOpenMap Circle.exp :=
  Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap

/-- **A circle lifts to lines and circles**: a parametrised component of what lies over a circle,
injective and not compact, or periodic and injective on periods. -/
theorem exists_lifted_circle [T2Space M] (hp : IsCoveringMap p) {e : Circle → M}
    (he : IsEmbedding e) {Q : Set M} {w : W} (hw : p w ∈ Q)
    (her : range e = connectedComponentIn Q (p w)) :
    ∃ Γ : ℝ → W, Continuous Γ ∧ (∀ t, p (Γ t) = e (Circle.exp t)) ∧
      range Γ = connectedComponentIn (p ⁻¹' Q) w ∧
      ((Injective Γ ∧ ¬ IsCompact (range Γ)) ∨
        (∃ l > 0, Periodic Γ l ∧ ∀ a, InjOn Γ (Ico a (a + l))) ∧ IsCompact (range Γ)) := by
  classical
  obtain ⟨u, hu⟩ : p w ∈ range e := her ▸ mem_connectedComponentIn hw
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  let f : C(ℝ, M) := ⟨e ∘ Circle.exp, he.continuous.comp Circle.exp.continuous⟩
  obtain ⟨F, ⟨hFθ, hF⟩, -⟩ := hp.existsUnique_continuousMap_lifts f θ w hu.symm
  have hFe : ∀ t, p (F t) = e (Circle.exp t) := congrFun hF
  have hshift : ∀ (G : C(ℝ, W)), (∀ t, p (G t) = e (Circle.exp t)) → ∀ s s', G s = F s' →
      ∀ t, G (t + s) = F (t + s') := fun G hG s s' h => by
    have hexp : Circle.exp s = Circle.exp s' :=
      he.injective ((hG s).symm.trans ((congrArg p h).trans (hFe s')))
    refine congrFun (hp.eq_of_comp_eq (g₁ := fun t => G (t + s)) (g₂ := fun t => F (t + s'))
      (by fun_prop) (by fun_prop) (funext fun t => ?_) 0 (by simpa using h))
    simp only [comp_apply, hG, hFe, Circle.exp_add, hexp]
  have hsub : range F ⊆ connectedComponentIn (p ⁻¹' Q) w :=
    (isPreconnected_range F.continuous).subset_connectedComponentIn ⟨θ, hFθ⟩ (by
      rintro _ ⟨t, rfl⟩
      rw [mem_preimage, hFe]
      exact connectedComponentIn_subset Q (p w) (her.le (mem_range_self _)))
  have hsup : connectedComponentIn (p ⁻¹' Q) w ⊆ range F := by
    set ℓ := connectedComponentIn (p ⁻¹' Q) w
    have hℓ : p '' ℓ ⊆ range e := her ▸
      (isPreconnected_connectedComponentIn.image p hp.continuous.continuousOn
        ).subset_connectedComponentIn ⟨w, mem_connectedComponentIn hw, rfl⟩
        ((image_mono (connectedComponentIn_subset _ _)).trans (image_preimage_subset _ _))
    have := isPreconnected_iff_preconnectedSpace.1
      (isPreconnected_connectedComponentIn (F := p ⁻¹' Q) (x := w))
    suffices hlc : IsLocallyConstant fun y : ℓ => y.1 ∈ range F by
      exact fun y hy => (iff_of_eq (hlc.apply_eq_of_preconnectedSpace
        ⟨w, mem_connectedComponentIn hw⟩ ⟨y, hy⟩)).1 ⟨θ, hFθ⟩
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_
    obtain ⟨v, hv⟩ := hℓ ⟨y.1, y.2, rfl⟩
    obtain ⟨s, rfl⟩ := Circle.exp_surjective v
    obtain ⟨G, ⟨hGs, hG⟩, -⟩ := hp.existsUnique_continuousMap_lifts f s y.1 hv.symm
    have hGe : ∀ t, p (G t) = e (Circle.exp t) := congrFun hG
    obtain ⟨U, hUy, hUo, hUinj⟩ : ∃ U : Set W, y.1 ∈ U ∧ IsOpen U ∧ InjOn p U := by
      obtain ⟨φ, hφ, rfl⟩ := hp.isLocalHomeomorph y.1
      exact ⟨φ.source, hφ, φ.open_source, φ.injOn⟩
    -- nearby, the lifts are on the lift through `y`
    have hV : IsOpen (Circle.exp '' (G ⁻¹' U)) :=
      isOpenMap_circleExp _ (hUo.preimage G.continuous)
    obtain ⟨O, hO, hOV⟩ := he.isInducing.isOpen_iff.1 hV
    have hsO : p y.1 ∈ O := by
      have : Circle.exp s ∈ e ⁻¹' O := hOV ▸ ⟨s, by simpa [hGs] using hUy, rfl⟩
      simpa [hv] using this
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      ((hUo.inter (hO.preimage hp.continuous)).mem_nhds ⟨hUy, hsO⟩)] with z hz
    obtain ⟨v', hv'⟩ := hℓ ⟨z.1, z.2, rfl⟩
    obtain ⟨s', hs', hexp⟩ : v' ∈ Circle.exp '' (G ⁻¹' U) := by
      rw [← hOV, mem_preimage, hv']
      exact hz.2
    have hzG : z.1 = G s' := hUinj hz.1 hs' (by rw [hGe, hexp, hv'])
    refine propext ⟨fun ⟨t, ht⟩ => ⟨s - s' + t, ?_⟩, fun ⟨t, ht⟩ => ⟨s' - s + t, ?_⟩⟩
    · rw [← hshift G hGe s' t (hzG.symm.trans ht.symm) (s - s'), sub_add_cancel, hGs]
    · rw [← hshift G hGe s t (hGs.trans ht.symm) (s' - s), sub_add_cancel, hzG]
  refine ⟨F, F.continuous, hFe, Subset.antisymm hsub hsup, ?_⟩
  by_cases hex : ∃ n : ℕ, 0 < n ∧ F (θ + n * (2 * π)) = F θ
  · right
    obtain ⟨hn, hnF⟩ := Nat.find_spec hex
    set n := Nat.find hex
    have hl : (0 : ℝ) < n * (2 * π) := by positivity
    have hper : Periodic F (n * (2 * π)) := fun t => by
      have := hshift F hFe _ θ hnF (t - θ)
      simpa [show t - θ + (θ + n * (2 * π)) = t + n * (2 * π) by ring] using this
    refine ⟨⟨_, hl, hper, fun a s hs t ht hst => ?_⟩,
      (hper.compact_of_continuous hl.ne' F.continuous)⟩
    wlog hle : s ≤ t generalizing s t with H
    · exact (H t ht s hs hst.symm (le_of_not_ge hle)).symm
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (he.injective ((hFe t).symm.trans
      ((congrArg p hst.symm).trans (hFe s))))
    have hk0 : (0 : ℤ) ≤ k := by
      by_contra hlt
      have : (k : ℝ) < 0 := by exact_mod_cast not_le.1 hlt
      nlinarith [Real.pi_pos]
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
    have hmn : m < n := by
      have : (m : ℝ) * (2 * π) < n * (2 * π) := by push_cast at hk; linarith [hs.1, ht.2]
      exact_mod_cast lt_of_mul_lt_mul_right this (by positivity)
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa using hk.symm
    · refine absurd ⟨hm, ?_⟩ (Nat.find_min hex hmn)
      have := hshift F hFe t s hst.symm (θ - s)
      push_cast at hk
      rw [show θ - s + t = θ + m * (2 * π) by linarith, sub_add_cancel] at this
      exact this
  · left
    push Not at hex
    have hinj : Injective F := fun s t hst => by
      wlog hle : s ≤ t generalizing s t with H
      · exact (H t s hst.symm (le_of_not_ge hle)).symm
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (he.injective ((hFe t).symm.trans
        ((congrArg p hst.symm).trans (hFe s))))
      have hk0 : (0 : ℤ) ≤ k := by
        by_contra hlt
        have : (k : ℝ) < 0 := by exact_mod_cast not_le.1 hlt
        nlinarith [Real.pi_pos]
      obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simpa using hk.symm
      · refine absurd ?_ (hex m hm)
        have := hshift F hFe t s hst.symm (θ - s)
        push_cast at hk
        rw [show θ - s + t = θ + m * (2 * π) by linarith, sub_add_cancel] at this
        exact this
    refine ⟨hinj, fun hc => ?_⟩
    -- infinitely many points of the lift over one point would have a cluster point
    have hinf : (range fun n : ℕ => F (θ + n * (2 * π))).Infinite :=
      infinite_range_of_injective fun a b hab => by
        have := hinj hab
        have hπ := Real.pi_pos
        exact_mod_cast (mul_right_cancel₀ (by positivity : (2 * π) ≠ 0)
          (add_left_cancel this) : (a : ℝ) = b)
    obtain ⟨y, -, hy⟩ := hinf.exists_accPt_of_subset_isCompact hc (by
      rintro _ ⟨n, rfl⟩; exact mem_range_self _)
    obtain ⟨φ, hφ, hφp⟩ := hp.isLocalHomeomorph y
    have h2 : ∀ z ∈ range fun n : ℕ => F (θ + n * (2 * π)), p z = p w := by
      rintro _ ⟨n, rfl⟩
      rw [hFe, Circle.exp_add, show Circle.exp (n * (2 * π)) = 1 from
        Circle.exp_eq_one.2 ⟨n, by push_cast; ring⟩, mul_one, hu]
    have hyu : p y = p w := by
      by_contra hne
      obtain ⟨z, hz, hzr⟩ := accPt_iff_nhds.1 hy _
        ((isClosed_singleton.isOpen_compl.preimage hp.continuous).mem_nhds hne)
      exact hz.1 (h2 z hz.2)
    obtain ⟨z, hz, hzy⟩ := accPt_iff_nhds.1 hy _ (φ.open_source.mem_nhds hφ)
    refine hzy (φ.injOn hz.1 hφ ?_)
    rw [← hφp, h2 z hz.2, hyu]

omit [TopologicalSpace M] in
/-- A lift of a finite set of a circle has finitely many parameters on an interval. -/
theorem finite_icc_inter_exp_preimage {e : Circle → M} (he : Injective e) (a b : ℝ) {F : Set M}
    (hF : F.Finite) : (Icc a b ∩ (fun t => e (Circle.exp t)) ⁻¹' F).Finite := by
  have hfib : ∀ u : Circle, (Icc a b ∩ Circle.exp ⁻¹' {u}).Finite := fun u =>
    (isCompact_Icc.inter_right (isClosed_singleton.preimage Circle.exp.continuous)).finite
      ((show IsDiscrete (Circle.exp ⁻¹' {u}) from ⟨(Circle.isCoveringMap_exp u).1⟩).mono
        inter_subset_right)
  refine (((hF.preimage he.injOn).biUnion fun u _ => hfib u).subset ?_)
  exact fun t ht => mem_biUnion (show Circle.exp t ∈ e ⁻¹' F from ht.2) ⟨ht.1, rfl⟩

/-- **A simply connected set lifts to copies of itself.** -/
theorem exists_section_component (hp : IsCoveringMap p) {S : Set M} [SimplyConnectedSpace S]
    [LocallyPathConnectedSpace S] {w : W} (hw : p w ∈ S) :
    ∃ σ : C(S, W), (∀ x, p (σ x) = x) ∧ σ ⟨p w, hw⟩ = w ∧
      range σ = connectedComponentIn (p ⁻¹' S) w := by
  obtain ⟨σ, ⟨hσw, hσ⟩, -⟩ :=
    hp.existsUnique_continuousMap_lifts ⟨Subtype.val, continuous_subtype_val⟩ ⟨p w, hw⟩ w rfl
  have hσp : ∀ x, p (σ x) = x := congrFun hσ
  refine ⟨σ, hσp, hσw, Subset.antisymm ?_ fun y hy => ?_⟩
  · exact (isPreconnected_range σ.continuous).subset_connectedComponentIn ⟨_, hσw⟩ (by
      rintro _ ⟨x, rfl⟩
      rw [mem_preimage, hσp]
      exact x.2)
  · have := isPreconnected_iff_preconnectedSpace.1
      (isPreconnected_connectedComponentIn (F := p ⁻¹' S) (x := w))
    have hmem : ∀ z : connectedComponentIn (p ⁻¹' S) w, p z.1 ∈ S := fun z =>
      show z.1 ∈ p ⁻¹' S from connectedComponentIn_subset _ _ z.2
    let g : connectedComponentIn (p ⁻¹' S) w → W := fun z => σ ⟨p z.1, hmem z⟩
    have h := congrFun (hp.eq_of_comp_eq (g₁ := g) (g₂ := Subtype.val)
      (σ.continuous.comp ((hp.continuous.comp continuous_subtype_val).subtype_mk _))
      continuous_subtype_val (funext fun z => hσp ⟨p z.1, hmem z⟩)
      ⟨w, mem_connectedComponentIn hw⟩ hσw) ⟨y, hy⟩
    exact ⟨_, h⟩

/-- The lifted components of a part of a set with a section are the images of its components. -/
theorem connectedComponentIn_preimage_eq_image (hp : Continuous p) {S B : Set M} {σ : C(S, W)}
    (hσp : ∀ x, p (σ x) = x) {w : W} (hw : p w ∈ S ∩ B) (hσw : σ ⟨p w, hw.1⟩ = w)
    (hσr : range σ = connectedComponentIn (p ⁻¹' S) w) :
    connectedComponentIn (p ⁻¹' (S ∩ B)) w =
      σ '' (Subtype.val ⁻¹' connectedComponentIn (S ∩ B) (p w)) := by
  have hsub : connectedComponentIn (S ∩ B) (p w) ⊆ S :=
    (connectedComponentIn_subset _ _).trans inter_subset_left
  refine Subset.antisymm (fun y hy => ?_) ?_
  · obtain ⟨x, rfl⟩ := hσr.ge (connectedComponentIn_mono w (preimage_mono inter_subset_left) hy)
    refine ⟨x, ?_, rfl⟩
    rw [mem_preimage, ← hσp x]
    exact ((isPreconnected_connectedComponentIn.image p hp.continuousOn
      ).subset_connectedComponentIn ⟨w, mem_connectedComponentIn hw, rfl⟩
        ((image_mono (connectedComponentIn_subset _ _)).trans (image_preimage_subset _ _)))
      ⟨_, hy, rfl⟩
  · refine IsPreconnected.subset_connectedComponentIn ?_ ⟨⟨p w, hw.1⟩,
      mem_connectedComponentIn hw, hσw⟩ ?_
    · refine IsPreconnected.image ?_ σ σ.continuous.continuousOn
      rw [← IsInducing.subtypeVal.isPreconnected_image, image_preimage_eq_of_subset
        (hsub.trans_eq Subtype.range_coe.symm)]
      exact isPreconnected_connectedComponentIn
    · rintro _ ⟨x, hx, rfl⟩
      rw [mem_preimage, hσp]
      exact connectedComponentIn_subset (S ∩ B) (p w) hx

/-- A preconnected set that meets a closed set and its complement meets their common closure. -/
theorem exists_mem_closure_compl {X : Type*} [TopologicalSpace X] {s Z : Set X}
    (hs : IsPreconnected s) (hZ : IsClosed Z) {x y : X} (hx : x ∈ s) (hxZ : x ∈ Z) (hy : y ∈ s)
    (hyZ : y ∉ Z) : ∃ q ∈ s, q ∈ Z ∩ closure Zᶜ := by
  by_contra! hno
  have hint : ∀ z ∈ s, z ∈ Z → z ∈ interior Z := fun z hz hzZ => by
    rw [← compl_compl (interior Z), ← closure_compl]
    exact fun hz' => hno z hz ⟨hzZ, hz'⟩
  have hcov : s ⊆ interior Z ∪ Zᶜ := fun z hz => by
    by_cases h : z ∈ Z
    exacts [.inl (hint z hz h), .inr h]
  obtain ⟨q, -, hqi, hqZ⟩ := hs (interior Z) Zᶜ isOpen_interior hZ.isOpen_compl hcov
    ⟨x, hx, hint x hx hxZ⟩ ⟨y, hy, hyZ⟩
  exact hqZ (interior_subset hqi)

/-- A closed set of the line that crosses at isolated marked points, the points of its frontier,
is near a point inside a segment between two of them. -/
theorem exists_pair_line {Z T : Set ℝ} (hZ : IsClosed Z) (hfr : Z ∩ closure Zᶜ ⊆ T)
    (hT : ∀ a b, (Icc a b ∩ T).Finite)
    (hcross : ∀ t ∈ T, t ∈ closure Zᶜ ∧ t ∈ closure (Z \ {t})) {θ θ' t₁ : ℝ}
    (hθ : θ ∉ Z) (hθ' : θ' ∉ Z) (hθt : θ ≤ t₁) (htθ : t₁ ≤ θ') (ht : t₁ ∈ Z) :
    ∃ a b, θ < a ∧ a ≤ t₁ ∧ t₁ ≤ b ∧ b < θ' ∧ a < b ∧ Icc a b ⊆ Z ∧ Icc a b ∩ T = {a, b} ∧
      a ∈ closure (Icc θ t₁ \ Z) ∧ b ∈ closure (Icc t₁ θ' \ Z) := by
  have hsub₁ : closure (Icc θ t₁ \ Z) ⊆ Icc θ t₁ :=
    closure_minimal sdiff_subset isClosed_Icc
  have hsub₂ : closure (Icc t₁ θ' \ Z) ⊆ Icc t₁ θ' :=
    closure_minimal sdiff_subset isClosed_Icc
  obtain ⟨a, haC, hamax⟩ : ∃ a, IsGreatest (closure (Icc θ t₁ \ Z)) a :=
    (isCompact_Icc.of_isClosed_subset isClosed_closure hsub₁).exists_isGreatest
      ⟨θ, subset_closure ⟨⟨le_rfl, hθt⟩, hθ⟩⟩
  obtain ⟨b, hbC, hbmin⟩ : ∃ b, IsLeast (closure (Icc t₁ θ' \ Z)) b :=
    (isCompact_Icc.of_isClosed_subset isClosed_closure hsub₂).exists_isLeast
      ⟨θ', subset_closure ⟨⟨htθ, le_rfl⟩, hθ'⟩⟩
  obtain ⟨hθa, hat⟩ := hsub₁ haC
  obtain ⟨htb, hbθ⟩ := hsub₂ hbC
  have hin : ∀ t ∈ Ioo a b, t ∈ Z := fun t h => by
    by_contra hn
    rcases le_total t t₁ with h' | h'
    · exact h.1.not_ge (hamax (subset_closure ⟨⟨hθa.trans h.1.le, h'⟩, hn⟩))
    · exact h.2.not_ge (hbmin (subset_closure ⟨⟨h', h.2.le.trans hbθ⟩, hn⟩))
  have haZ : a ∈ Z := by
    rcases hat.lt_or_eq with h | h
    · exact closure_minimal hin hZ (by
        rw [closure_Ioo (h.trans_le htb).ne]; exact left_mem_Icc.2 (hat.trans htb))
    · exact h.symm ▸ ht
  have hbZ : b ∈ Z := by
    rcases htb.lt_or_eq with h | h
    · exact closure_minimal hin hZ (by
        rw [closure_Ioo (hat.trans_lt h).ne]; exact right_mem_Icc.2 (hat.trans htb))
    · exact h ▸ ht
  have haT : a ∈ T := hfr ⟨haZ, closure_mono (fun x hx => hx.2) haC⟩
  have hbT : b ∈ T := hfr ⟨hbZ, closure_mono (fun x hx => hx.2) hbC⟩
  have hθa' : θ < a := hθa.lt_of_ne fun h => hθ (h ▸ haZ)
  have hbθ' : b < θ' := hbθ.lt_of_ne fun h => hθ' (h ▸ hbZ)
  have hab : a < b := by
    refine (hat.trans htb).lt_of_ne fun hab => ?_
    obtain rfl : a = t₁ := le_antisymm hat (hab ▸ htb)
    obtain rfl : b = a := hab.symm
    -- near the single point no other marked point, and points of `Z`
    have hN : Ioo θ θ' \ ((Icc θ θ' ∩ T) \ {b}) ∈ 𝓝 b :=
      inter_mem (Ioo_mem_nhds hθa' hbθ')
        (((hT θ θ').subset sdiff_subset).isClosed.isOpen_compl.mem_nhds
        fun h => h.2 rfl)
    obtain ⟨l, r, hlr, hN'⟩ := mem_nhds_iff_exists_Ioo_subset.1 hN
    obtain ⟨s, hs, hsZ, hsb⟩ :=
      mem_closure_iff.1 (hcross b haT).2 _ isOpen_Ioo hlr
    rcases lt_or_gt_of_ne (hsb : s ≠ b) with h | h
    · obtain ⟨y, hy, hyZ⟩ := mem_closure_iff.1 haC _ isOpen_Ioi (show b ∈ Ioi s from h)
      obtain ⟨q, hq, hqT⟩ := exists_mem_closure_compl (isPreconnected_Icc (a := s) (b := y)) hZ
        (left_mem_Icc.2 (le_of_lt hy)) hsZ (right_mem_Icc.2 (le_of_lt hy)) hyZ.2
      have hyb : y < b := hyZ.1.2.lt_of_ne fun e => hyZ.2 (e ▸ ht)
      exact (hN' ⟨hs.1.trans_le hq.1, (hq.2.trans_lt hyb).trans hlr.2⟩).2
        ⟨⟨Ioo_subset_Icc_self (hN' ⟨hs.1.trans_le hq.1, (hq.2.trans_lt hyb).trans hlr.2⟩).1,
          hfr hqT⟩, (hq.2.trans_lt hyb).ne⟩
    · obtain ⟨y, hy, hyZ⟩ := mem_closure_iff.1 hbC _ isOpen_Iio (show b ∈ Iio s from h)
      obtain ⟨q, hq, hqT⟩ := exists_mem_closure_compl (isPreconnected_Icc (a := y) (b := s)) hZ
        (right_mem_Icc.2 (le_of_lt hy)) hsZ (left_mem_Icc.2 (le_of_lt hy)) hyZ.2
      have hyb : b < y := hyZ.1.1.lt_of_ne fun e => hyZ.2 (e ▸ ht)
      exact (hN' ⟨hlr.1.trans (hyb.trans_le hq.1), hq.2.trans_lt hs.2⟩).2
        ⟨⟨Ioo_subset_Icc_self (hN' ⟨hlr.1.trans (hyb.trans_le hq.1), hq.2.trans_lt hs.2⟩).1,
          hfr hqT⟩, (hyb.trans_le hq.1).ne'⟩
  have hIZ : Icc a b ⊆ Z := closure_Ioo hab.ne ▸ closure_minimal hin hZ
  refine ⟨a, b, hθa', hat, htb, hbθ', hab, hIZ, Subset.antisymm ?_ ?_, haC, hbC⟩
  · rintro t ⟨⟨h₁, h₂⟩, htT⟩
    by_contra hne
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
    obtain ⟨y, hy, hyZ⟩ := mem_closure_iff.1 (hcross t htT).1 _ isOpen_Ioo
      (show t ∈ Ioo a b from ⟨h₁.lt_of_ne' hne.1, h₂.lt_of_ne hne.2⟩)
    exact hyZ (hin y hy)
  · rintro t (rfl | rfl)
    exacts [⟨left_mem_Icc.2 hab.le, haT⟩, ⟨right_mem_Icc.2 hab.le, hbT⟩]

/-- **An arc has two ends.** A component of the trace of a closed set `K` on a circle that leaves
it and crosses at the finitely many points of `Q`, the frontier of `K` on it, has two of them. -/
theorem exists_pair_component {c : Circle → M} (hc : IsEmbedding c) {K Q : Set M}
    (hK : IsClosed K) (hfin : (Q ∩ range c).Finite) (hout : ∃ u, c u ∉ K)
    (hfr : K ∩ closure (range c \ K) ⊆ Q)
    (hcross : ∀ z ∈ Q ∩ range c, z ∈ closure (range c \ K) ∧ z ∈ closure ((range c ∩ K) \ {z}))
    {z : M} (hz : z ∈ range c ∩ K) :
    ∃ a b, a ≠ b ∧ connectedComponentIn (range c ∩ K) z ∩ Q = {a, b} := by
  obtain ⟨u, hu⟩ := hout
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  obtain ⟨⟨v, rfl⟩, hvK⟩ := hz
  obtain ⟨s, rfl⟩ := Circle.exp_surjective v
  obtain ⟨t₁, ht₁, hts⟩ := Circle.periodic_exp.exists_mem_Ico Real.two_pi_pos s θ
  rw [hts] at hvK ⊢
  clear hts
  set φ : ℝ → M := fun t => c (Circle.exp t) with hφdef
  have hφ : Continuous φ := hc.continuous.comp Circle.exp.continuous
  -- closures along the parameter
  have hcl : ∀ {B : Set M}, B ⊆ range c → φ ⁻¹' closure B = closure (φ ⁻¹' B) := fun {B} hB => by
    rw [hφdef, show (fun t => c (Circle.exp t)) = c ∘ Circle.exp from rfl, preimage_comp,
      preimage_comp, ← isOpenMap_circleExp.preimage_closure_eq_closure_preimage
        Circle.exp.continuous, hc.isInducing.closure_eq_preimage_closure_image (c ⁻¹' B),
      image_preimage_eq_of_subset hB]
  obtain ⟨a, b, hθa, hat, htb, hbθ, hab, hIZ, hIT, haC, hbC⟩ := exists_pair_line
    (Z := φ ⁻¹' K) (T := φ ⁻¹' Q) (θ := θ) (θ' := θ + 2 * π) (t₁ := t₁) (hK.preimage hφ)
    (fun t ⟨htK, ht'⟩ => hfr ⟨htK, by
      have : φ t ∈ closure (range c \ K) := (hcl sdiff_subset).ge (closure_mono
        (fun x (hx : φ x ∉ K) => show φ x ∈ range c \ K from ⟨mem_range_self _, hx⟩) ht')
      exact this⟩)
    (fun a b => (finite_icc_inter_exp_preimage hc.injective a b hfin).subset fun t ht =>
      ⟨ht.1, ht.2, mem_range_self _⟩)
    (fun t ht => by
      obtain ⟨h₁, h₂⟩ := hcross (φ t) ⟨ht, mem_range_self _⟩
      refine ⟨closure_mono (fun x (hx : φ x ∈ range c \ K) => hx.2) ((hcl sdiff_subset).le h₁),
        closure_mono (fun x (hx : φ x ∈ (range c ∩ K) \ {φ t}) =>
          show x ∈ φ ⁻¹' K \ {t} from ⟨hx.1.2, fun he => hx.2 (congrArg φ he)⟩)
          ((hcl (sdiff_subset.trans inter_subset_left)).le h₂)⟩)
    hu (by show c _ ∉ K; rwa [Circle.periodic_exp θ]) ht₁.1 ht₁.2.le hvK
  have hper : ∀ t, φ (t + 2 * π) = φ t := fun t => congrArg c (Circle.periodic_exp t)
  have hinj : InjOn φ (Ico θ (θ + 2 * π)) := fun x hx y hy hxy => by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (hc.injective hxy)
    have h1 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos, hx.2, hy.1]
    have h2 : (-1 : ℝ) < k := by nlinarith [Real.pi_pos, hx.1, hy.2]
    have hk0 : k = 0 := by
      have : k < 1 := by exact_mod_cast h1
      have : -1 < k := by exact_mod_cast h2
      omega
    simpa [hk0] using hk
  refine ⟨φ a, φ b, fun h => hab.ne (hinj ⟨hθa.le, hab.trans hbθ⟩ ⟨hθa.le.trans hab.le, hbθ⟩ h),
    Subset.antisymm ?_ ?_⟩
  · rintro y ⟨hy, hyQ⟩
    obtain ⟨⟨w, rfl⟩, -⟩ := connectedComponentIn_subset (range c ∩ K) (φ t₁) hy
    obtain ⟨t', rfl⟩ := Circle.exp_surjective w
    obtain ⟨t, ht, htt⟩ := Circle.periodic_exp.exists_mem_Ico Real.two_pi_pos t' θ
    rw [htt] at hy hyQ ⊢
    -- the component lies in the arc between any two nearby points outside `K`
    have hpre : IsPreconnected (c ⁻¹' connectedComponentIn (range c ∩ K) (φ t₁)) := by
      rw [← hc.isInducing.isPreconnected_image, image_preimage_eq_of_subset
        ((connectedComponentIn_subset _ _).trans inter_subset_left)]
      exact isPreconnected_connectedComponentIn
    have harc : ∀ r r', θ ≤ r → r < t₁ → t₁ < r' → r' ≤ θ + 2 * π → φ r ∉ K → φ r' ∉ K →
        t ∈ Icc r r' := by
      intro r r' hr hrt htr hr' hrK hr'K
      by_contra hout
      obtain ⟨-, -, ⟨x, hx, rfl⟩, ⟨x', hx', he⟩⟩ := hpre (Circle.exp '' Ioo r r')
        (Circle.exp '' Ioo r' (r + 2 * π)) (isOpenMap_circleExp _ isOpen_Ioo)
        (isOpenMap_circleExp _ isOpen_Ioo) (fun v hv => by
          obtain ⟨x, rfl⟩ := Circle.exp_surjective v
          obtain ⟨x₁, hx₁, hxx⟩ := Circle.periodic_exp.exists_mem_Ico Real.two_pi_pos x r
          rw [hxx] at hv ⊢
          have hK' : φ x₁ ∈ K := (connectedComponentIn_subset _ _ hv).2
          rcases lt_trichotomy x₁ r' with h | h | h
          · exact .inl ⟨x₁, ⟨hx₁.1.lt_of_ne fun e => hrK (e ▸ hK'), h⟩, rfl⟩
          · exact absurd (h ▸ hK') hr'K
          · exact .inr ⟨x₁, ⟨h, hx₁.2⟩, rfl⟩)
        ⟨Circle.exp t₁, mem_connectedComponentIn ⟨mem_range_self _, hvK⟩, t₁, ⟨hrt, htr⟩, rfl⟩
        (by
          refine ⟨Circle.exp t, hy, ?_⟩
          rcases le_or_gt r t with h | h
          · exact ⟨t, ⟨not_le.1 fun hle => hout ⟨h, hle⟩, by linarith [ht.2]⟩, rfl⟩
          · have htθ : θ < t := ht.1.lt_of_ne fun e =>
              hu (e.symm ▸ (connectedComponentIn_subset _ _ hy).2)
            exact ⟨t + 2 * π, ⟨by linarith, by linarith⟩, Circle.periodic_exp t⟩)
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 he
      have h1 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos, hx.1, hx'.2]
      have h2 : (0 : ℝ) < k := by nlinarith [Real.pi_pos, hx.2, hx'.1]
      have : k < 1 := by exact_mod_cast h1
      have : 0 < k := by exact_mod_cast h2
      omega
    have hat' : t ∈ Icc a b := by
      constructor
      · by_contra h
        obtain ⟨r, hr, hrC⟩ := mem_closure_iff.1 haC _ isOpen_Ioi (show a ∈ Ioi t from not_le.1 h)
        have hrt : r < t₁ := hrC.1.2.lt_of_ne fun e => hrC.2 (e ▸ hvK)
        exact (hr : t < r).not_ge
          (harc r _ hrC.1.1 hrt ht₁.2 le_rfl hrC.2 (by rw [hper]; exact hu)).1
      · by_contra h
        obtain ⟨r, hr, hrC⟩ := mem_closure_iff.1 hbC _ isOpen_Iio (show b ∈ Iio t from not_le.1 h)
        have hrt : t₁ < r := hrC.1.1.lt_of_ne fun e => hrC.2 (e ▸ hvK)
        exact (hr : r < t).not_ge
          (harc θ r le_rfl (ht₁.1.lt_of_ne fun e => hu (e.symm ▸ hvK : φ θ ∈ K)) hrt hrC.1.2
            hu hrC.2).2
    rcases hIT.le ⟨hat', hyQ⟩ with rfl | rfl
    exacts [.inl rfl, .inr rfl]
  · have hsub := (isPreconnected_Icc.image φ hφ.continuousOn).subset_connectedComponentIn
      (F := range c ∩ K) ⟨t₁, ⟨hat, htb⟩, rfl⟩ (by
        rintro _ ⟨t, ht, rfl⟩
        exact ⟨mem_range_self _, hIZ ht⟩)
    rintro y (rfl | rfl)
    · exact ⟨hsub (mem_image_of_mem φ (left_mem_Icc.2 hab.le)), (hIT.ge (.inl rfl)).2⟩
    · exact ⟨hsub (mem_image_of_mem φ (right_mem_Icc.2 hab.le)), (hIT.ge (.inr rfl)).2⟩

end Manifold3.Hyperbolisation

namespace Canon.TwoSidedCut

open Manifold3.Hyperbolisation

variable {M W : Type*} [TopologicalSpace M] [TopologicalSpace W] {p : W → M}

/-- **A crossing changes sides.**  A lifted circle at a point of a collared set, reached along the
circle from both sides and isolated, has different sides before and after. -/
theorem sides_of_both_sides (C : Canon.TwoSidedCut M) (hp : Continuous p) {σ : W → Prop}
    {Γ : ℝ → W} {u : ℝ}
    (hnear : ∀ᶠ z in 𝓝 (Γ u), ∀ hz : p z ∈ range C.collar, p z ∉ C.surface →
      (σ z ↔ 0 < C.height z hz))
    (hΓ : Continuous Γ) {e : Circle → M} (he : IsEmbedding e)
    (hΓe : ∀ t, p (Γ t) = e (Circle.exp t)) {Q : Set M} {U : Set M} (hU : IsOpen U)
    (hQU : range e = Q ∩ U) (hS : p (Γ u) ∈ C.surface) (hfin : (Q ∩ C.surface).Finite)
    (hboth : p (Γ u) ∈ closure (Q ∩ C.collar '' {q | 0 < q.2}) ∧
      p (Γ u) ∈ closure (Q ∩ C.collar '' {q | q.2 < 0})) :
    ∀ᶠ s in 𝓝[<] u, ∀ᶠ t in 𝓝[>] u, ¬ (σ (Γ s) ↔ σ (Γ t)) := by
  classical
  have hc : Continuous fun t => p (Γ t) := hp.comp hΓ
  have hF : (Icc (u - 1) (u + 1) ∩ (fun t => e (Circle.exp t)) ⁻¹' (Q ∩ C.surface)).Finite :=
    finite_icc_inter_exp_preimage he.injective _ _ hfin
  obtain ⟨l, r, hu, hI⟩ := mem_nhds_iff_exists_Ioo_subset.1 (inter_mem (inter_mem
    (hc.continuousAt.preimage_mem_nhds (C.isOpenEmbedding.isOpen_range.mem_nhds
      (C.surface_subset_range hS)))
    (hΓ.continuousAt.preimage_mem_nhds hnear))
    (inter_mem (Ioo_mem_nhds (sub_one_lt u) (lt_add_one u))
      ((hF.subset (sdiff_subset (t := {u}))).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)))
  have hoff : ∀ t ∈ Ioo l r, t ≠ u → p (Γ t) ∉ C.surface := fun t ht htu hS' =>
    (hI ht).2.2 ⟨⟨Ioo_subset_Icc_self (hI ht).2.1,
      show e (Circle.exp t) ∈ Q ∩ C.surface from
        ⟨(hQU.le (mem_range_self _)).1, by rw [← hΓe]; exact hS'⟩⟩, htu⟩
  let g : Ioo l r → ℝ := fun t => C.height (Γ t) (hI t.2).1.1
  have hg : Continuous g :=
    continuous_snd.comp (C.continuous_coord.comp ((hc.comp continuous_subtype_val).subtype_mk _))
  have hg0 : ∀ t : Ioo l r, t.1 ≠ u → g t ≠ 0 := fun t htu h =>
    hoff t t.2 htu ((C.height_eq_zero_iff _).1 h)
  -- one sign on each half
  have hconst : ∀ {J : Set ℝ}, IsPreconnected J → J ⊆ Ioo l r → u ∉ J →
      ∀ x y : Ioo l r, x.1 ∈ J → y.1 ∈ J → 0 < g x → 0 < g y := by
    intro J hJ hJs huJ x y hx hy hgx
    have hJ' : IsPreconnected (Subtype.val ⁻¹' J : Set (Ioo l r)) := by
      rw [← IsInducing.subtypeVal.isPreconnected_image, image_preimage_eq_of_subset
        (hJs.trans_eq Subtype.range_coe.symm)]
      exact hJ
    by_contra hgy
    obtain ⟨z, hz, hz0⟩ := (hJ'.image g hg.continuousOn).ordConnected.out ⟨y, hy, rfl⟩
      ⟨x, hx, rfl⟩ ⟨not_lt.1 hgy, hgx.le⟩
    exact hg0 z (fun h => huJ (h ▸ hz)) hz0
  -- both signs occur
  obtain ⟨O, hO, hOV⟩ := he.isInducing.isOpen_iff.1 (isOpenMap_circleExp _
    (isOpen_Ioo (a := l) (b := r)))
  have hsign : ∀ B : Set ℝ, p (Γ u) ∈ closure (Q ∩ C.collar '' {q | q.2 ∈ B}) →
      ∃ t : Ioo l r, g t ∈ B := fun B hB => by
    have huO : p (Γ u) ∈ O ∩ U := by
      refine ⟨?_, (hQU.le (hΓe u ▸ mem_range_self _)).2⟩
      rw [hΓe, ← mem_preimage, hOV]
      exact mem_image_of_mem _ hu
    obtain ⟨_, ⟨hyO, hyU⟩, hyQ, q, hq, rfl⟩ := mem_closure_iff.1 hB _ (hO.inter hU) huO
    obtain ⟨v, hv⟩ := hQU.ge ⟨hyQ, hyU⟩
    obtain ⟨t, ht, htv⟩ : v ∈ Circle.exp '' Ioo l r := by
      rw [← hOV, mem_preimage, hv]; exact hyO
    refine ⟨⟨t, ht⟩, ?_⟩
    have heq : C.coord ⟨p (Γ t), (hI ht).1.1⟩ = q := C.isOpenEmbedding.injective
      ((C.collar_coord _).trans ((hΓe t).trans ((congrArg e htv).trans hv)))
    show (C.coord _).2 ∈ B
    rw [heq]
    exact hq
  obtain ⟨x, hx⟩ := hsign (Ioi 0) hboth.1
  obtain ⟨y, hy⟩ := hsign (Iio 0) hboth.2
  have hxu : x.1 ≠ u := fun h => by
    have : g x = 0 := (C.height_eq_zero_iff _).2 (by rw [h]; exact hS)
    exact lt_irrefl (0 : ℝ) (this ▸ hx : (0 : ℝ) ∈ Ioi (0 : ℝ))
  have hyu : y.1 ≠ u := fun h => by
    have : g y = 0 := (C.height_eq_zero_iff _).2 (by rw [h]; exact hS)
    exact lt_irrefl (0 : ℝ) (this ▸ hy : (0 : ℝ) ∈ Iio (0 : ℝ))
  filter_upwards [Ioo_mem_nhdsLT hu.1] with s hs
  filter_upwards [Ioo_mem_nhdsGT hu.2] with t ht
  have hsI : s ∈ Ioo l r := ⟨hs.1, hs.2.trans hu.2⟩
  have htI : t ∈ Ioo l r := ⟨hu.1.trans ht.1, ht.2⟩
  rw [(hI hsI).1.2 (hI hsI).1.1 (hoff s hsI hs.2.ne),
    (hI htI).1.2 (hI htI).1.1 (hoff t htI ht.1.ne')]
  have hL := hconst isPreconnected_Ioo (Ioo_subset_Ioo_right hu.2.le : Ioo l u ⊆ Ioo l r)
    (fun h => lt_irrefl u h.2)
  have hR := hconst isPreconnected_Ioo (Ioo_subset_Ioo_left hu.1.le : Ioo u r ⊆ Ioo l r)
    (fun h => lt_irrefl u h.1)
  intro hiff
  change (0 < g ⟨s, hsI⟩) ↔ (0 < g ⟨t, htI⟩) at hiff
  have hside : ∀ z : Ioo l r, z.1 ≠ u → (0 < g z ↔ 0 < g ⟨s, hsI⟩) := fun z hz => by
    rcases lt_or_gt_of_ne hz with h | h
    · exact ⟨hL z _ ⟨z.2.1, h⟩ hs, hL _ z hs ⟨z.2.1, h⟩⟩
    · exact (Iff.intro (hR z ⟨t, htI⟩ ⟨h, z.2.2⟩ ht) (hR _ z ht ⟨h, z.2.2⟩)).trans hiff.symm
  exact lt_asymm ((hside y hyu).2 ((hside x hxu).1 hx)) hy

end Canon.TwoSidedCut

end
