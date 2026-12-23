/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Topology.AngleCocycle.Slices

/-!
# Cocycles in degree one on a product

Let `Y` be compact, simply connected and locally path connected and `V` compact.  A cocycle in
degree one on `Y × V` whose slices over all points of `V` are coboundaries is a coboundary, with
prescribed values on the line through a point of `Y`, as soon as its restriction to that line is
one.  So products inherit the absence of nontrivial line bundles.

## Main results

* `AngleCocycle.exists_isTrivial₁_extends`: coboundaries from slices and a line.
* `AngleCocycle.HasTrivialLineBundles.prod`: products.
-/

open Set Filter Topology

noncomputable section

namespace AngleCocycle

variable {Y V : Type} [TopologicalSpace Y] [TopologicalSpace V]

/-- A function on the product with a subspace extends to one that is continuous where it was. -/
theorem exists_continuousOn_extension {L : Set V} (g : Y × L → UnitAddCircle) :
    ∃ g' : Y × V → UnitAddCircle, (∀ (q : Y × V) (h : q.2 ∈ L), g' q = g (q.1, ⟨q.2, h⟩)) ∧
      ∀ S : Set (Y × V), ContinuousOn g (Prod.map id Subtype.val ⁻¹' S) →
        ContinuousOn g' (S ∩ Prod.snd ⁻¹' L) := by
  classical
  let g' : Y × V → UnitAddCircle := fun q => if h : q.2 ∈ L then g (q.1, ⟨q.2, h⟩) else 0
  have hg' : ∀ (q : Y × V) (h : q.2 ∈ L), g' q = g (q.1, ⟨q.2, h⟩) := fun q h => dif_pos h
  refine ⟨g', hg', fun S hS => ?_⟩
  have hi : IsInducing (Prod.map id Subtype.val : Y × L → Y × V) :=
    IsInducing.id.prodMap IsInducing.subtypeVal
  have he : S ∩ Prod.snd ⁻¹' L = Prod.map id Subtype.val ''
      (Prod.map id (Subtype.val : L → V) ⁻¹' S) := by
    ext q
    refine ⟨fun h => ⟨(q.1, ⟨q.2, h.2⟩), h.1, rfl⟩, ?_⟩
    rintro ⟨p, hp, rfl⟩
    exact ⟨hp, p.2.2⟩
  rw [he, hi.continuousOn_image_iff]
  exact hS.congr fun p _ => hg' _ p.2.2

variable [CompactSpace Y] [T2Space Y] [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]
  [CompactSpace V] [T2Space V]

omit [T2Space Y] [CompactSpace V] [T2Space V] in
/-- Functions with values in the circle on products with closed sets, vanishing on a line, have
lifts vanishing there. -/
theorem exists_lift_on {S : Set V} {d : Y × V → UnitAddCircle}
    (hd : ContinuousOn d (Prod.snd ⁻¹' S)) {y₀ : Y} (h₀ : ∀ v ∈ S, d (y₀, v) = 0) :
    ∃ r : Y × V → ℝ, ContinuousOn r (Prod.snd ⁻¹' S) ∧
      (∀ q : Y × V, q.2 ∈ S → (r q : UnitAddCircle) = d q) ∧ ∀ v, r (y₀, v) = 0 := by
  classical
  let j : Y × S → Y × V := Prod.map id Subtype.val
  obtain ⟨r, hr, hrd, hr₀⟩ := UnitAddCircle.exists_continuous_lift_family (f := d ∘ j)
    (hd.comp_continuous (continuous_id.prodMap continuous_subtype_val) fun q => q.2.2) (a₀ := y₀)
    fun v => h₀ v v.2
  let r' : Y × V → ℝ := fun q => if h : q.2 ∈ S then r (q.1, ⟨q.2, h⟩) else 0
  have hr' : ∀ (q : Y × V) (h : q.2 ∈ S), r' q = r (q.1, ⟨q.2, h⟩) := fun q h => dif_pos h
  refine ⟨r', ?_, fun q h => by rw [hr' q h, hrd]; rfl, fun v => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (hr.comp (f := fun q : ↥(Prod.snd ⁻¹' S : Set (Y × V)) =>
      ((q.1.1, ⟨q.1.2, q.2⟩) : Y × S)) (by fun_prop)).congr fun q => (hr' q.1 q.2).symm
  · by_cases h : v ∈ S
    · rw [hr' _ h]
      exact hr₀ _
    · exact dif_neg h

omit [CompactSpace Y] [T2Space Y] [CompactSpace V] [T2Space V] [LocallyPathConnectedSpace Y] in
/-- Real functions on a slice with the same image in the circle that agree at a point agree. -/
theorem eq_zero_on_slice {S : Set V} {r : Y × V → ℝ} (hr : ContinuousOn r (Prod.snd ⁻¹' S))
    (hd : ∀ q : Y × V, q.2 ∈ S → (r q : UnitAddCircle) = 0) {y₀ : Y}
    (h₀ : ∀ v ∈ S, r (y₀, v) = 0) {q : Y × V} (hq : q.2 ∈ S) : r q = 0 :=
  congrFun (UnitAddCircle.lift_unique (r := fun y => r (y, q.2)) (r' := fun _ => 0)
    (hr.comp_continuous (continuous_id.prodMk continuous_const) fun _ => hq) continuous_const
    (fun y => by simp [hd (y, q.2) hq]) (h₀ q.2 hq)) q.1

/-- **Coboundaries from slices and a line.** A cocycle in degree one on `Y × V` with all slices
coboundaries is a coboundary, equal to given primitives `g` of its restriction to the line. -/
theorem exists_isTrivial₁_extends {ι : Type} {W : ι → Set (Y × V)} (hW : ∀ a, IsOpen (W a))
    (hcov : ∀ q, ∃ a, q ∈ W a) {z : ι → ι → Y × V → UnitAddCircle} (hz : IsCocycle₁ W z)
    (hs : ∀ v, IsTrivial₁ (fun a => (fun y => (y, v)) ⁻¹' W a) fun a b y => z a b (y, v))
    (y₀ : Y) {g : ι → V → UnitAddCircle}
    (hg : ∀ a, ContinuousOn (g a) ((fun v => (y₀, v)) ⁻¹' W a))
    (hgz : ∀ a b v, (y₀, v) ∈ W a ∩ W b → z a b (y₀, v) = g b v - g a v) :
    ∃ f : ι → Y × V → UnitAddCircle, (∀ a, ContinuousOn (f a) (W a)) ∧
      (∀ a b, ∀ q ∈ W a ∩ W b, z a b q = f b q - f a q) ∧
      ∀ a v, (y₀, v) ∈ W a → f a (y₀, v) = g a v := by
  classical
  have hloc : ∀ v, ∃ L ∈ 𝓝 v, IsClosed L ∧ ∃ F : ι → Y × V → UnitAddCircle,
      (∀ a, ContinuousOn (F a) (W a ∩ Prod.snd ⁻¹' L)) ∧
      ∀ a b, ∀ q ∈ W a ∩ W b, q.2 ∈ L → z a b q = F b q - F a q := fun v => by
    obtain ⟨L, hL, hLc, h⟩ := exists_nhds_isTrivial₁ hW hcov hz v
    obtain ⟨f, hf, hfz⟩ := h v (mem_of_mem_nhds hL) (hs v)
    choose F hF hFc using fun a => exists_continuousOn_extension (f a)
    refine ⟨L, hL, hLc, F, fun a => hFc a _ (hf a), fun a b q hq hqL => ?_⟩
    rw [hF a q hqL, hF b q hqL]
    exact hfz a b (q.1, ⟨q.2, hqL⟩) hq
  choose L hL hLc F hF hFz using hloc
  choose a₀ ha₀ using hcov
  let φ : V → V → UnitAddCircle := fun k v => F k (a₀ (y₀, v)) (y₀, v) - g (a₀ (y₀, v)) v
  have hφ : ∀ k a v, (y₀, v) ∈ W a → v ∈ L k → φ k v = F k a (y₀, v) - g a v := by
    intro k a v hv hk
    have e₁ := hFz k (a₀ (y₀, v)) a (y₀, v) ⟨ha₀ _, hv⟩ hk
    have e₂ := hgz (a₀ (y₀, v)) a v ⟨ha₀ _, hv⟩
    rw [e₂] at e₁
    linear_combination (norm := (simp only [φ]; abel)) e₁
  have hφc : ∀ k, ContinuousOn (φ k) (L k) := fun k v hv => by
    have ho : IsOpen ((fun w => (y₀, w)) ⁻¹' W (a₀ (y₀, v))) :=
      (hW _).preimage (continuous_const.prodMk continuous_id)
    have hc : ContinuousOn (fun w => F k (a₀ (y₀, v)) (y₀, w) - g (a₀ (y₀, v)) w)
        ((fun w => (y₀, w)) ⁻¹' W (a₀ (y₀, v)) ∩ L k) :=
      ((hF k _).comp (f := fun w : V => (y₀, w)) (by fun_prop) fun w hw => ⟨hw.1, hw.2⟩).sub
        ((hg _).mono inter_subset_left)
    refine (continuousWithinAt_inter (ho.mem_nhds (ha₀ (y₀, v)))).1 ?_
    rw [inter_comm]
    exact (hc v ⟨ha₀ (y₀, v), hv⟩).congr (fun w hw => hφ k _ w hw.1 hw.2)
      (hφ k _ v (ha₀ (y₀, v)) hv)
  let G : V → ι → Y × V → UnitAddCircle := fun k a q => F k a q - φ k q.2
  have hG : ∀ k a, ContinuousOn (G k a) (W a ∩ Prod.snd ⁻¹' L k) := fun k a =>
    (hF k a).sub ((hφc k).comp continuousOn_snd fun q hq => hq.2)
  let d : V → V → Y × V → UnitAddCircle := fun k l q => G l (a₀ q) q - G k (a₀ q) q
  have hd : ∀ k l a q, q ∈ W a → q.2 ∈ L k → q.2 ∈ L l → d k l q = G l a q - G k a q := by
    intro k l a q hq hk hl
    have e₁ := hFz k (a₀ q) a q ⟨ha₀ q, hq⟩ hk
    have e₂ := hFz l (a₀ q) a q ⟨ha₀ q, hq⟩ hl
    rw [e₂] at e₁
    linear_combination (norm := (simp only [d, G]; abel)) -e₁
  have hdc : ∀ k l, ContinuousOn (d k l) (Prod.snd ⁻¹' (L k ∩ L l)) := fun k l q hq => by
    refine (continuousWithinAt_inter ((hW (a₀ q)).mem_nhds (ha₀ q))).1 ?_
    have hc : ContinuousOn (fun p => G l (a₀ q) p - G k (a₀ q) p)
        (Prod.snd ⁻¹' (L k ∩ L l) ∩ W (a₀ q)) :=
      ((hG l _).mono fun p hp => ⟨hp.2, hp.1.2⟩).sub
        ((hG k _).mono fun p hp => ⟨hp.2, hp.1.1⟩)
    exact (hc q ⟨hq, ha₀ q⟩).congr (fun p hp => hd k l _ p hp.2 hp.1.1 hp.1.2)
      (hd k l _ q (ha₀ q) hq.1 hq.2)
  have hd₀ : ∀ k l, ∀ v ∈ L k ∩ L l, d k l (y₀, v) = 0 := fun k l v hv => by
    rw [hd k l _ (y₀, v) (ha₀ _) hv.1 hv.2]
    simp only [G, hφ k _ v (ha₀ (y₀, v)) hv.1, hφ l _ v (ha₀ (y₀, v)) hv.2]
    abel
  choose r hr hrd hr₀ using fun k l => exists_lift_on (hdc k l) (hd₀ k l)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun k => interior (L k))
    (fun _ => isOpen_interior) fun v _ => mem_iUnion.2 ⟨v, mem_interior_iff_mem_nhds.2 (hL v)⟩
  let O : t → Set (Y × V) := fun k => Prod.snd ⁻¹' interior (L k)
  have hO : ∀ k, IsOpen (O k) := fun k => isOpen_interior.preimage continuous_snd
  have hOcov : ∀ q : Y × V, ∃ k, q ∈ O k := fun q => by
    obtain ⟨k, hk, hq⟩ := mem_iUnion₂.1 (ht (mem_univ q.2))
    exact ⟨⟨k, hk⟩, hq⟩
  have hOL : ∀ k : t, O k ⊆ Prod.snd ⁻¹' L k := fun k => preimage_mono interior_subset
  obtain ⟨h, hh, hhd⟩ := isTrivial₁_of_lift hO hOcov (z := fun k l : t => d k l)
    (fun k l => r k l) (fun k l => (hr _ _).mono fun q hq => ⟨hOL k hq.1, hOL l hq.2⟩)
    (fun k l q hq => hrd k l q ⟨hOL k hq.1, hOL l hq.2⟩) fun k l m q hq => by
      have hS : q.2 ∈ L (k : V) ∩ L l ∩ L m := ⟨⟨hOL k hq.1.1, hOL l hq.1.2⟩, hOL m hq.2⟩
      refine sub_eq_zero.1 (eq_zero_on_slice (r := fun p => r k l p + r l m p - r k m p)
        (((hr k l).mono (preimage_mono inter_subset_left)).add
          ((hr l m).mono fun p hp => ⟨hp.1.2, hp.2⟩) |>.sub
          ((hr k m).mono fun p hp => ⟨hp.1.1, hp.2⟩)) (fun p hp => ?_)
        (y₀ := y₀) (fun v _ => by simp [hr₀]) hS)
      rw [AddCircle.coe_sub, AddCircle.coe_add, hrd k l p hp.1, hrd l m p ⟨hp.1.2, hp.2⟩,
        hrd k m p ⟨hp.1.1, hp.2⟩, hd k l _ p (ha₀ p) hp.1.1 hp.1.2,
        hd l m _ p (ha₀ p) hp.1.2 hp.2, hd k m _ p (ha₀ p) hp.1.1 hp.2]
      abel
  choose ko hko using hOcov
  let E : ι → Y × V → UnitAddCircle := fun a q =>
    G (ko q) a q - h (ko q) q + h (ko q) (y₀, q.2)
  have hline : ∀ (k : t) (q : Y × V), q ∈ O k → (y₀, q.2) ∈ O k := fun k q hq => hq
  have hE : ∀ a (k : t) q, q ∈ W a → q ∈ O k → E a q = G k a q - h k q + h k (y₀, q.2) := by
    intro a k q ha hk
    have e₁ := hd (ko q) k a q ha (hOL _ (hko q)) (hOL _ hk)
    have e₂ := hhd (ko q) k q ⟨hko q, hk⟩
    have e₃ := hhd (ko q) k (y₀, q.2) ⟨hline _ q (hko q), hline _ q hk⟩
    dsimp only at e₂ e₃
    rw [e₁] at e₂
    rw [hd₀ _ _ q.2 ⟨hOL _ (hko q), hOL _ hk⟩] at e₃
    linear_combination (norm := (simp only [E]; abel)) -e₂ + e₃
  refine ⟨E, fun a => (hW a).continuousOn_iff.2 fun q hq => ?_, fun a b q hq => ?_,
    fun a v hv => ?_⟩
  · have ho : IsOpen (W a ∩ O (ko q)) := (hW a).inter (hO _)
    have hc : ContinuousOn (fun p => G (ko q) a p - h (ko q) p + h (ko q) (y₀, p.2))
        (W a ∩ O (ko q)) :=
      ((hG _ _).mono fun p hp => ⟨hp.1, hOL _ hp.2⟩).sub ((hh _).mono inter_subset_right) |>.add
        ((hh (ko q)).comp (f := fun p : Y × V => (y₀, p.2)) (by fun_prop)
          fun p hp => hline _ p hp.2)
    refine (hc.continuousAt (ho.mem_nhds ⟨hq, hko q⟩)).congr ?_
    filter_upwards [ho.mem_nhds ⟨hq, hko q⟩] with p hp
    exact (hE a _ p hp.1 hp.2).symm
  · simp only [E, G, hFz (ko q) a b q hq (hOL _ (hko q))]
    abel
  · simp only [E, G, hφ _ a v hv (hOL _ (hko (y₀, v)))]
    abel

/-- **Products have trivial line bundles when the factors do.** -/
theorem HasTrivialLineBundles.prod (hY : HasTrivialLineBundles Y) (hV : HasTrivialLineBundles V) :
    HasTrivialLineBundles (Y × V) := by
  intro ι _ W hW hcov z hz
  obtain ⟨y₀⟩ : Nonempty Y := inferInstance
  obtain ⟨g, hg, hgz⟩ := hV ι (fun a => (fun v => (y₀, v)) ⁻¹' W a)
    (fun a => (hW a).preimage (by fun_prop)) (fun v => hcov (y₀, v))
    (fun a b v => z a b (y₀, v))
    (hz.restrict (j := fun v : V => (y₀, v)) (π := id) (by fun_prop) fun a => subset_rfl)
  obtain ⟨f, hf, hfz, -⟩ := exists_isTrivial₁_extends hW hcov hz (fun v => hY ι _
    (fun a => (hW a).preimage (by fun_prop)) (fun y => hcov (y, v)) _
    (hz.restrict (j := fun y : Y => (y, v)) (π := id) (by fun_prop) fun a => subset_rfl))
    y₀ hg fun a b v hv => hgz a b v hv
  exact ⟨f, hf, hfz⟩

end AngleCocycle
