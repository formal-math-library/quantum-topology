import Canon.Other.Proofs.Lemmas.Knot.SeifertCollar.Collar
import Canon.Other.Proofs.Lemmas.Knot.SeifertCollar.Push
import Canon.Other.Proofs.Lemmas.Knot.Seifert.LinkingMap
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# The complement of a Seifert surface

The two open sides of the collar lie in the complement of the surface and are path connected, and
so is the complement, since one can pass from one side to the other round the boundary. The surface
less the link has the first homology of the surface.

## Main results

* `Canon.SeifertSurface.isPathConnected_compl`
* `Canon.SeifertSurface.bijective_map_interiorInclusion`
* `Canon.SeifertSurface.image_collar_diff_carrier`
-/

noncomputable section

open scoped Topology unitInterval
open Set Filter Metric

namespace Canon

namespace SeifertSurface

variable {L : Link} (F : SeifertSurface L)

/-- Euclidean three-space. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- The inclusion of the surface less the link in the surface. -/
def interiorInclusion : C(↥(F.carrier \ L.image), F.carrier) :=
  ⟨fun p => ⟨p, p.2.1⟩, continuous_subtype_val.subtype_mk _⟩

/-- The inclusion of the surface less the link gives an isomorphism of first homology. -/
theorem bijective_map_interiorInclusion (x : ↥(F.carrier \ L.image)) :
    Function.Bijective (AbelianizedFundamentalGroup.map F.interiorInclusion x) := by
  obtain ⟨e, he⟩ := F.exists_homotopyEquiv_interior
  have heq : e.toFun = F.interiorInclusion := ContinuousMap.ext fun p => Subtype.ext (he p)
  let f : FundamentalGroup ↥(F.carrier \ L.image) x ≃* FundamentalGroup F.carrier (e x) :=
    (FundamentalGroupoidFunctor.equivOfHomotopyEquiv e).fullyFaithfulFunctor.mulEquivEnd ⟨x⟩
  have hb : Function.Bijective (FundamentalGroup.map e.toFun x) := f.bijective
  rw [← heq]
  exact (MulEquiv.ofBijective _ hb).abelianizationCongr.toAdditive.bijective

/-- The collar less the surface consists of its positive and its negative side. -/
theorem image_collar_diff_carrier {δ : ℝ}
    (h : InjOn (fun q : Space × ℝ => F.pushOff q.2 q.1) (F.carrier ×ˢ Ioo (-δ) δ)) :
    (fun q : Space × ℝ => F.pushOff q.2 q.1) '' ((F.carrier \ L.image) ×ˢ Ioo (-δ) δ) \ F.carrier =
      (fun q : Space × ℝ => F.pushOff q.2 q.1) '' ((F.carrier \ L.image) ×ˢ Ioo 0 δ) ∪
      (fun q : Space × ℝ => F.pushOff q.2 q.1) '' ((F.carrier \ L.image) ×ˢ Ioo (-δ) 0) := by
  ext y
  constructor
  · rintro ⟨⟨q, ⟨hp, hs⟩, rfl⟩, hy⟩
    rcases lt_trichotomy q.2 0 with h' | h' | h'
    · exact Or.inr ⟨q, ⟨hp, hs.1, h'⟩, rfl⟩
    · exact absurd (by simpa [pushOff, h'] using hp.1) hy
    · exact Or.inl ⟨q, ⟨hp, h', hs.2⟩, rfl⟩
  · rintro (⟨q, ⟨hp, hs⟩, rfl⟩ | ⟨q, ⟨hp, hs⟩, rfl⟩)
    · have hs' : q.2 ∈ Ioo (-δ) δ := ⟨by linarith [hs.1, hs.2], hs.2⟩
      exact ⟨⟨q, ⟨hp, hs'⟩, rfl⟩, F.pushOff_notMem h hp.1 hs' hs.1.ne'⟩
    · have hs' : q.2 ∈ Ioo (-δ) δ := ⟨hs.1, by linarith [hs.1, hs.2]⟩
      exact ⟨⟨q, ⟨hp, hs'⟩, rfl⟩, F.pushOff_notMem h hp.1 hs' hs.2.ne⟩

/-- The two sides of the collar are disjoint. -/
theorem disjoint_collar_sides {δ : ℝ}
    (h : InjOn (fun q : Space × ℝ => F.pushOff q.2 q.1) (F.carrier ×ˢ Ioo (-δ) δ)) :
    Disjoint ((fun q : Space × ℝ => F.pushOff q.2 q.1) '' ((F.carrier \ L.image) ×ˢ Ioo 0 δ))
      ((fun q : Space × ℝ => F.pushOff q.2 q.1) '' ((F.carrier \ L.image) ×ˢ Ioo (-δ) 0)) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨a, ⟨ha, ha'⟩, rfl⟩ ⟨b, ⟨hb, hb'⟩, hab⟩
  have hδ : 0 < δ := ha'.1.trans ha'.2
  have := congrArg Prod.snd (h (x₁ := b) ⟨hb.1, hb'.1, hb'.2.trans hδ⟩ (x₂ := a)
    ⟨ha.1, by linarith [ha'.1], ha'.2⟩ hab)
  linarith [ha'.1, hb'.2]

/-- A side of the collar, over any interval of amounts, is path connected. -/
theorem isPathConnected_collar_side {a b : ℝ} (hab : a < b) :
    IsPathConnected
      ((fun q : Space × ℝ => F.pushOff q.2 q.1) '' ((F.carrier \ L.image) ×ˢ Ioo a b)) := by
  refine (F.isPathConnected_interior.prod
    ((convex_Ioo a b).isPathConnected (nonempty_Ioo.2 hab))).image' ?_
  exact (continuous_fst.continuousOn.add (continuous_snd.continuousOn.smul
    ((F.continuousOn_normal.comp continuous_fst.continuousOn fun q hq => hq.1.1))))

/-- In any neighbourhood of a point of the link the points off the surface that are near enough
are joined to one of them off the surface. -/
lemma exists_nhds_joinedIn_compl {k : Space} (hk : k ∈ L.image) {O : Set Space} (hO : O ∈ 𝓝 k) :
    ∃ B ∈ 𝓝 k, ∃ c : Space, ∀ y ∈ B, y ∉ F.carrier → JoinedIn (O \ F.carrier) c y := by
  obtain ⟨φ, α, β, m, hks, hαm, hβm, hα0, hβ0, hcar, -⟩ := F.exists_halfPlane_chart hk
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.1 (inter_mem
    (φ.open_target.mem_nhds (φ.map_source hks))
    ((φ.continuousAt_symm (φ.map_source hks)).preimage_mem_nhds (by rwa [φ.left_inv hks])))
  have hball : ball (φ k) r ⊆ φ.target := fun z hz => (hrsub hz).1
  have hm : 0 < ‖m‖ := norm_pos_iff.2 fun e => by simp [e] at hβm
  obtain ⟨ε, hε, hεm⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * ‖m‖ < r :=
    ⟨r / (2 * ‖m‖), div_pos hr (by positivity), by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith⟩
  set z₀ : Space := φ k - ε • m
  set C : Set Space := ball (φ k) r ∩ {z | ¬(α z = 0 ∧ 0 ≤ β z)}
  have hz₀ : z₀ ∈ ball (φ k) r := by
    rw [mem_ball_iff_norm, show z₀ - φ k = -(ε • m) from sub_sub_cancel_left _ _, norm_neg,
      norm_smul, Real.norm_of_nonneg hε.le]
    exact hεm
  have hαz : α z₀ = 0 := by simp [z₀, hαm, hα0]
  have hβz : β z₀ = -ε := by simp [z₀, hβm, hβ0]
  have hstar : StarConvex ℝ z₀ C := by
    intro z ⟨hzb, hz⟩ a b ha hb hab
    refine ⟨(convex_ball _ _) hz₀ hzb ha hb hab, fun ⟨h1, h2⟩ => ?_⟩
    rw [map_add, map_smul, map_smul, hαz, smul_zero, zero_add, smul_eq_mul] at h1
    rw [map_add, map_smul, map_smul, hβz, smul_eq_mul, smul_eq_mul] at h2
    rcases mul_eq_zero.1 h1 with hb0 | hαz'
    · rw [hb0] at h2 hab
      nlinarith
    · rcases hb.eq_or_lt with rfl | hb'
      · nlinarith
      · exact hz ⟨hαz', by nlinarith [mul_nonneg ha hε.le]⟩
  have hC : IsPathConnected C :=
    hstar.isPathConnected ⟨hz₀, fun h => by linarith [h.2, hβz]⟩
  have himg : IsPathConnected (φ.symm '' C) :=
    hC.image' (φ.continuousOn_symm.mono fun z hz => hball hz.1)
  have hsub : φ.symm '' C ⊆ O \ F.carrier := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨(hrsub hz.1).2, fun hc => ?_⟩
    have := (hcar _ (φ.map_target (hball hz.1))).1 hc
    rw [φ.right_inv (hball hz.1)] at this
    exact hz.2 this
  have hmem : φ k ∈ ball (φ k) r := mem_ball_self hr
  have hB : φ.source ∩ φ ⁻¹' ball (φ k) r ∈ 𝓝 k :=
    (φ.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hks, hmem⟩
  have hz₀C : z₀ ∈ C := ⟨hz₀, fun h => by linarith [h.2, hβz]⟩
  refine ⟨_, hB, φ.symm z₀, fun y hy hyc => ?_⟩
  have hyC : φ y ∈ C := ⟨hy.2, fun h => hyc ((hcar y hy.1).2 h)⟩
  exact (himg.joinedIn _ (mem_image_of_mem _ hz₀C) _ ⟨φ y, hyC, φ.left_inv hy.1⟩).mono hsub

/-- The push-off of a point by an amount tending to zero tends to the point. -/
lemma tendsto_pushOff (p : Space) : Tendsto (fun s => F.pushOff s p) (𝓝 0) (𝓝 p) :=
  (continuous_const.add (continuous_id.smul continuous_const)).tendsto' _ _ (by simp)

/-- The complement of a Seifert surface in space is path connected. -/
theorem isPathConnected_compl : IsPathConnected F.carrierᶜ := by
  obtain ⟨δ, ⟨hinj, hemb⟩, hδ⟩ := (F.eventually_collar.and self_mem_nhdsWithin).exists
  set P : Space × ℝ → Space := fun q => F.pushOff q.2 q.1
  obtain ⟨p₀, hp₀⟩ := F.isPathConnected_interior.nonempty
  set q₀ : Space := F.pushOff (δ / 2) p₀
  have hside : ∀ {a b : ℝ}, a < b → Ioo a b ⊆ Ioo (-δ) δ → (0 : ℝ) ∉ Ioo a b →
      ∀ p ∈ F.carrier \ L.image, ∀ p' ∈ F.carrier \ L.image, ∀ s ∈ Ioo a b, ∀ s' ∈ Ioo a b,
        JoinedIn F.carrierᶜ (F.pushOff s p) (F.pushOff s' p') := by
    intro a b hab hsub h0 p hp p' hp' s hs s' hs'
    refine ((F.isPathConnected_collar_side hab).joinedIn (F.pushOff s p) ⟨(p, s), ⟨hp, hs⟩, rfl⟩
      (F.pushOff s' p') ⟨(p', s'), ⟨hp', hs'⟩, rfl⟩).mono ?_
    rintro _ ⟨q, ⟨hq, hqs⟩, rfl⟩
    exact F.pushOff_notMem hinj hq.1 (hsub hqs) fun h => h0 (h ▸ hqs)
  have hpos := fun p hp p' hp' s hs s' hs' => hside hδ (Ioo_subset_Ioo_left (by linarith))
    (fun h => lt_irrefl _ h.1) p hp p' hp' s hs s' hs'
  have hneg := fun p hp p' hp' s hs s' hs' => hside (neg_lt_zero.2 hδ)
    (Ioo_subset_Ioo_right hδ.le) (fun h => lt_irrefl _ h.2) p hp p' hp' s hs s' hs'
  -- near a point of the link both sides meet a connected part of the complement
  have hedge : ∀ k ∈ L.image, ∀ᶠ y in 𝓝 k, y ∉ F.carrier → ∀ p ∈ F.carrier \ L.image,
      ∀ s ∈ Ioo (-δ) δ, s ≠ 0 → JoinedIn F.carrierᶜ y (F.pushOff s p) := by
    intro k hk
    obtain ⟨B, hB, c, hc'⟩ := F.exists_nhds_joinedIn_compl hk univ_mem
    have hc : ∀ y ∈ B, y ∉ F.carrier → JoinedIn F.carrierᶜ c y := fun y hy hyF =>
      (hc' y hy hyF).mono fun z hz => hz.2
    obtain ⟨p, hpB, hp⟩ := mem_closure_iff_nhds.1 (F.carrier_subset_closure_diff
      (F.image_subset hk)) _ (interior_mem_nhds.2 hB)
    have hev : ∀ᶠ s in 𝓝 (0 : ℝ), F.pushOff s p ∈ B :=
      (F.tendsto_pushOff p).eventually (mem_interior_iff_mem_nhds.1 hpB)
    obtain ⟨s₁, hs₁B, hs₁⟩ :=
      ((hev.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hδ)).exists
    obtain ⟨s₂, hs₂B, hs₂⟩ :=
      ((hev.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT (neg_lt_zero.2 hδ))).exists
    filter_upwards [hB] with y hy hyc p' hp' s hs hs0
    have hout₁ := F.pushOff_notMem hinj hp.1 ⟨by linarith [hs₁.1], hs₁.2⟩ hs₁.1.ne'
    have hout₂ := F.pushOff_notMem hinj hp.1 ⟨hs₂.1, by linarith [hs₂.2]⟩ hs₂.2.ne
    rcases hs0.lt_or_gt with h | h
    · exact ((hc y hy hyc).symm.trans (hc _ hs₂B hout₂)).trans
        (hneg p hp p' hp' s₂ hs₂ s ⟨hs.1, h⟩)
    · exact ((hc y hy hyc).symm.trans (hc _ hs₁B hout₁)).trans
        (hpos p hp p' hp' s₁ hs₁ s ⟨h, hs.2⟩)
  obtain ⟨k₀, hk₀⟩ : L.image.Nonempty :=
    ⟨L.curve ⟨0, F.numComponents_pos⟩ 0, mem_iUnion.2 ⟨⟨0, F.numComponents_pos⟩, 0, rfl⟩⟩
  have hhalf : δ / 2 ∈ Ioo (-δ) δ := ⟨by linarith, by linarith⟩
  have hjoin : ∀ p ∈ F.carrier \ L.image, ∀ s ∈ Ioo (-δ) δ, s ≠ 0 →
      JoinedIn F.carrierᶜ q₀ (F.pushOff s p) := by
    intro p hp s hs hs0
    obtain ⟨B, hBs, hBo, hkB⟩ := _root_.mem_nhds_iff.1 (hedge k₀ hk₀)
    obtain ⟨p', hp'B, hp'⟩ := mem_closure_iff_nhds.1 (F.carrier_subset_closure_diff
      (F.image_subset hk₀)) B (hBo.mem_nhds hkB)
    obtain ⟨s', hs'B, hs'⟩ :=
      ((((F.tendsto_pushOff p').eventually (hBo.mem_nhds hp'B)).filter_mono
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and (Ioo_mem_nhdsGT hδ)).exists
    have hout := F.pushOff_notMem hinj hp'.1 ⟨by linarith [hs'.1], hs'.2⟩ hs'.1.ne'
    exact (hBs hs'B hout p₀ hp₀ _ hhalf (by linarith : 0 < δ / 2).ne').symm.trans
      (hBs hs'B hout p hp s hs hs0)
  have hnear : ∀ x ∈ F.carrier, ∀ᶠ y in 𝓝 x, y ∉ F.carrier → JoinedIn F.carrierᶜ q₀ y := by
    intro x hx
    by_cases hxL : x ∈ L.image
    · filter_upwards [hedge x hxL] with y hy hyc
      exact (hy hyc p₀ hp₀ _ hhalf (by linarith : 0 < δ / 2).ne').symm
    · have hN := hemb.isOpen_range.mem_nhds (show x ∈ _ from
        ⟨(⟨x, hx, hxL⟩, ⟨0, neg_lt_zero.2 hδ, hδ⟩), by simp [pushOff]⟩)
      filter_upwards [hN] with y ⟨q, hq⟩ hyc
      subst hq
      exact hjoin q.1 q.1.2 q.2 q.2.2 fun h0 => hyc (by simpa [pushOff, h0] using q.1.2.1)
  refine ⟨q₀, F.pushOff_notMem hinj hp₀.1 hhalf (by linarith : 0 < δ / 2).ne', fun {y} hy => ?_⟩
  set D : Set Space := {z | z ∉ F.carrier ∧ ¬JoinedIn F.carrierᶜ q₀ z}
  suffices D = ∅ by
    by_contra hny
    exact Set.notMem_empty y (this ▸ show y ∈ D from ⟨hy, hny⟩)
  have hloc : ∀ z ∉ F.carrier, ∀ᶠ w in 𝓝 z, JoinedIn F.carrierᶜ z w := by
    intro z hz
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 F.isCompact.isClosed.isOpen_compl z hz
    filter_upwards [ball_mem_nhds z hr] with w hw
    exact (((convex_ball z r).isPathConnected ⟨z, mem_ball_self hr⟩).joinedIn z (mem_ball_self hr)
      w hw).mono hb
  have hopen : IsOpen D := isOpen_iff_mem_nhds.2 fun z ⟨hz, hzj⟩ => by
    filter_upwards [hloc z hz] with w hw
    exact ⟨hw.target_mem, fun h => hzj (h.trans hw.symm)⟩
  have hclosed : IsClosed D := isClosed_iff_frequently.2 fun z hz => by
    by_cases hzc : z ∈ F.carrier
    · obtain ⟨w, ⟨hw, hwj⟩, hw'⟩ := (hz.and_eventually (hnear z hzc)).exists
      exact absurd (hw' hw) hwj
    · obtain ⟨w, ⟨-, hwj⟩, hw'⟩ := (hz.and_eventually (hloc z hzc)).exists
      exact ⟨hzc, fun h => hwj (h.trans hw')⟩
  rcases isClopen_iff.1 ⟨hclosed, hopen⟩ with h | h
  · exact h
  · obtain ⟨x, hx⟩ := F.isConnected.nonempty
    exact absurd hx (show x ∈ D from h ▸ trivial).1

end SeifertSurface

end Canon
