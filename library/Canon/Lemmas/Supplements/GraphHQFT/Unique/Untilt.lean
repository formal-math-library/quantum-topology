/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Tips
import Canon.Lemmas.Supplements.GraphHQFT.Unique.Slope
import Canon.Lemmas.Manifold.SupportedPerturbationFibre

/-!
# Tilting the framing of a composite

In a composite of coloured cobordisms arcs are shortened where coupons are inserted.  Next to such
an end the framing of the composite may be tilted along the arc, compared with that of the part.  An
isotopy that fixes the graph gives both the same direction.

## Main results

* `Supplements.GraphHQFT.exists_shear`: isotopies of space with a given slope along a line.
* `Supplements.GraphHQFT.exists_isotopy_of_slopes`: isotopies with given slopes along the arcs of
  a ribbon graph.
* `Supplements.GraphHQFT.exists_untilt`: the isotopy of a composite.
-/

open Set Function Filter Topology Manifold Clasper RibbonGraphB CategoryTheory MonoidalCategory
open TensorCat HQFT FurtherTheory.GraphHQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace Supplements.GraphHQFT

open FurtherTheorems.GraphHQFT (IsPiece exists_isLocalDiffeomorphAt isPiece_left isPiece_right)
open FurtherTheorems.GraphHQFT.Thickening (exists_isotopy_of_family exists_isotopy_pieces mid
  mid_mem_box speed)
open FieldTheoryResults.SurgeryHQFT (box portPlace)

/-- **Shearing space along the middle line**, with a given slope `m`. -/
theorem exists_shear {m : ℝ → ℝ} (hm : ContDiff ℝ ∞ m) {C : Set ℝ} (hC : IsCompact C)
    (hmC : ∀ t ∉ C, m t = 0) {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U) (hCU : ∀ t ∈ C, mid t ∈ U) :
    ∃ ψ : SupportedIsotopy 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ), (∀ p ∈ ψ.support, p ∈ U ∧ p.2.1 ∈ C) ∧
      (∀ u p, p.2.2 = 0 ∨ m p.2.1 = 0 → ψ.toFun u p = p) ∧
      ∀ t, HasDerivAt (fun z => ψ.toFun 1 (1 / 2, t, z)) (0, m t, 1) 0 := by
  let e : ((ℝ × ℝ) × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ := (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ).trans
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ))
  obtain ⟨δ, hδ, H⟩ := exists_forall_isSupportedFamily_add_fibre (A := ℝ × ℝ) (O := C)
    (G := fun q t : ℝ => q * m t) (by fun_prop) (by simp) hC subset_rfl fun q t ht => by
      simp [hmC t ht]
  obtain ⟨V, V', hV, -, h0V, hCV', hVV'⟩ := generalized_tube_lemma
    (isCompact_singleton (x := ((1 / 2, 0) : ℝ × ℝ))) hC (hU.preimage e.continuous) (by
      rintro ⟨_, t⟩ ⟨rfl, ht⟩
      exact hCU t ht)
  obtain ⟨χ, hχ, hχI, hχ₁, D, hD, hDV, hχ₀⟩ := exists_contDiff_eq_one_near
    (isCompact_singleton (x := ((1 / 2, 0) : ℝ × ℝ)))
    (hV.inter (isOpen_lt (f := fun p : ℝ × ℝ => |p.2|) (by fun_prop) continuous_const))
    (singleton_subset_iff.2 ⟨h0V rfl, by simpa using hδ⟩)
  rw [nhdsSet_singleton] at hχ₁
  obtain ⟨ψ, hψ, hψΘ⟩ := exists_isotopy_of_family (isSupportedFamily_conj e
    (H (V := D) (fun u a => Real.smoothTransition u * (χ a * a.2))
      (by have := Real.smoothTransition.contDiff (n := ⊤); fun_prop) (by simp) hD subset_rfl
      (fun u a ha => by simp [hχ₀ a ha]) fun u a => by
        by_cases ha : a ∈ D
        · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg u),
            abs_of_nonneg (hχI a).1, ← mul_assoc]
          exact (mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀
            (Real.smoothTransition.le_one u) (hχI a).1 (hχI a).2)).trans_lt (hDV ha).2
        · simpa [hχ₀ a ha] using hδ))
  have hψ' : ∀ u p, ψ.toFun u p = (p.1, p.2.1 + Real.smoothTransition u *
      (χ (p.1, p.2.2) * p.2.2) * m p.2.1, p.2.2) := fun u p => by
    rw [hψΘ]
    rfl
  refine ⟨ψ, fun p hp => ?_, fun u p hp => ?_, fun t => ?_⟩
  · obtain ⟨⟨a, t⟩, ⟨ha, ht⟩, rfl⟩ := hψ hp
    exact ⟨hVV' ⟨(hDV ha).1, hCV' ht⟩, ht⟩
  · rw [hψ']
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    rcases hp with hp | hp <;> simp [hp]
  · have h₁ : (fun z => ψ.toFun 1 (1 / 2, t, z)) =ᶠ[𝓝 0] fun z => (1 / 2, t + z * m t, z) := by
      have h₂ : Continuous fun z : ℝ => ((1 / 2, z) : ℝ × ℝ) := by fun_prop
      filter_upwards [h₂.continuousAt.eventually hχ₁] with z hz
      rw [hψ', hz, Real.smoothTransition.one, one_mul, one_mul]
    refine HasDerivAt.congr_of_eventuallyEq ?_ h₁
    exact (hasDerivAt_const _ _).prodMk ((((hasDerivAt_id' (0 : ℝ)).mul_const (m t)).const_add
      t |>.congr_deriv (one_mul _)).prodMk (hasDerivAt_id' 0))

/-- **Tilting the framing along the arcs** of a ribbon graph, with given slopes. -/
theorem exists_isotopy_of_slopes {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W}
    {m : Fin Γ.arcs → ℝ → ℝ} (hm : ∀ r, ContDiff ℝ ∞ (m r))
    (h₀ : ∀ r, ∀ t ∉ Ioo (0 : ℝ) 1, m r t = 0)
    (h₁ : ∀ r e, (∀ c top, (r, e) ∉ Γ.legs c top) → ∀ t, |t - level e| < 1 / 2 → m r t = 0)
    {O : Set W.W} (hO : IsOpen O) (hΓO : Γ.support ⊆ O) :
    ∃ D : SupportedIsotopy (𝓡∂ (2 + 1)) W.W, D.support ⊆ O ∧
      (∀ u c, ∀ p ∈ box, D.toFun u (Γ.coupon c p) = Γ.coupon c p) ∧
      ∀ r, ∃ ψ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ,
        (∀ u, ∀ p ∈ box, D.toFun u (Γ.arc r p) = Γ.arc r (ψ u p)) ∧
        (∀ u p, p.2.2 = 0 ∨ m r p.2.1 = 0 → ψ u p = p) ∧
        ∀ t, HasDerivAt (fun z => ψ 1 (1 / 2, t, z)) (0, m r t, 1) 0 := by
  have key : ∀ r, ∃ (ψ : SupportedIsotopy 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ))
      (Ψ : SupportedIsotopy (𝓡∂ (2 + 1)) W.W), ψ.support ⊆ box ∧ Ψ.support = Γ.arc r '' ψ.support ∧
        Ψ.support ⊆ O ∧ (∀ u, ∀ p ∈ box, Ψ.toFun u (Γ.arc r p) = Γ.arc r (ψ.toFun u p)) ∧
        (∀ u p, p.2.2 = 0 ∨ m r p.2.1 = 0 → ψ.toFun u p = p) ∧
        ∀ t, HasDerivAt (fun z => ψ.toFun 1 (1 / 2, t, z)) (0, m r t, 1) 0 := fun r => by
    obtain ⟨V, hV, hbV, hi, hd⟩ := exists_isLocalDiffeomorphAt (Γ.isThick_arc r)
    have hs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (Γ.arc r) V := fun p hp =>
      (hd p hp).contMDiffAt.contMDiffWithinAt
    let C : Set ℝ := Icc 0 1 ∩ {t | ∀ e, (∀ c top, (r, e) ∉ Γ.legs c top) → 1 / 2 ≤ |t - level e|}
    have hC : IsCompact C := isCompact_Icc.inter_right (by
      simp only [ofPred_forall]
      exact isClosed_iInter fun e => isClosed_iInter fun _ =>
        isClosed_le continuous_const (by fun_prop))
    obtain ⟨ψ, hψ, hψ₀, hψd⟩ := exists_shear (hm r) hC (fun t ht => by
      by_cases ht' : t ∈ Icc (0 : ℝ) 1
      · obtain ⟨e, he, hte⟩ : ∃ e, (∀ c top, (r, e) ∉ Γ.legs c top) ∧ |t - level e| < 1 / 2 := by
          by_contra! h
          exact ht ⟨ht', h⟩
        exact h₁ r e he t hte
      · exact h₀ r t fun h => ht' (Ioo_subset_Icc_self h)) ((hs.continuousOn.isOpen_inter_preimage
      hV hO).inter ((isOpen_Ioo (a := (0 : ℝ)) (b := 1)).prod (isOpen_univ.prod
        (isOpen_Ioo (a := (-1 : ℝ)) (b := 1))))) fun t ht => by
      refine ⟨⟨hbV _ (mid_mem_box ht.1) fun e he hte => ?_, hΓO (.inr (mem_iUnion.2
        ⟨r, mem_image_of_mem _ ⟨rfl, ht.1, rfl⟩⟩))⟩, by norm_num [mid], trivial, by norm_num [mid]⟩
      have hte : t = level e := hte
      have h := ht.2 e he
      norm_num [hte] at h
    have hψb : ψ.support ⊆ box := fun p hp =>
      ⟨Ioo_subset_Icc_self (hψ p hp).1.2.1, (hψ p hp).2.1, Ioo_subset_Icc_self (hψ p hp).1.2.2.2⟩
    obtain ⟨Ψ, hΨ, hΨψ, -⟩ := ψ.exists_push hV (fun _ _ => BoundarylessManifold.isInteriorPoint)
      hs hi (fun p hp => ((hd p hp).mfderivToContinuousLinearEquiv (by simp)).bijective)
      fun p hp => (hψ p hp).1.1.1
    refine ⟨ψ, Ψ, hψb, hΨ, ?_, fun u p hp => ?_, hψ₀, hψd⟩
    · rw [hΨ]
      rintro _ ⟨p, hp, rfl⟩
      exact (hψ p hp).1.1.2
    · by_cases hpV : p ∈ V
      · exact hΨψ u p hpV
      · have hp' : p ∉ ψ.support := fun h => hpV (hψ p h).1.1.1
        rw [ψ.fixed u p hp', Ψ.fixed u _ fun h => ?_]
        rw [hΨ] at h
        obtain ⟨q, hq, hqp⟩ := h
        exact hp' (Γ.injOn_thick (.inl r) (hψb hq) hp hqp ▸ hq)
  choose ψ Ψ hψ hΨ hΨO hΨψ hψ₀ hψd using key
  have hΨb : ∀ r, (Ψ r).support ⊆ Γ.arc r '' box := fun r => hΨ r ▸ image_mono (hψ r)
  obtain ⟨D, hD₀, hD⟩ := exists_isotopy_pieces Ψ fun r r' hr =>
    (Γ.arc_disjoint r r' hr).mono (hΨb r) (hΨb r')
  have hDr : ∀ u r, ∀ p ∈ box, D.toFun u (Γ.arc r p) = Γ.arc r ((ψ r).toFun u p) := fun u r p hp =>
    (hD r u _ fun r' hr h => disjoint_left.1 (Γ.arc_disjoint r' r hr) (hΨb r' h)
      (mem_image_of_mem _ hp)).trans (hΨψ r u p hp)
  refine ⟨{ D with
    support := ⋃ r, (Ψ r).support
    isCompact_support := isCompact_iUnion fun r => (Ψ r).isCompact_support
    support_subset_interior := iUnion_subset fun r => (Ψ r).support_subset_interior
    fixed := fun t w hw => hD₀ t w fun r hr => hw (mem_iUnion.2 ⟨r, hr⟩) }, iUnion_subset hΨO,
    fun u c p hp => ?_, fun r => ⟨(ψ r).toFun, fun u => hDr u r, hψ₀ r, hψd r⟩⟩
  by_cases h : ∃ r, Γ.coupon c p ∈ (Ψ r).support
  · obtain ⟨r, hr⟩ := h
    obtain ⟨q, hq, hqp⟩ := hΨb r hr
    obtain ⟨e, -, -, he⟩ := Γ.arc_coupon r c q hq p hp hqp
    change D.toFun u _ = _
    rw [← hqp, hDr u r q hq, hψ₀ r u q (.inr (h₀ r _ fun h => ?_))]
    rw [he] at h
    cases e
    exacts [h.1.ne rfl, h.2.ne rfl]
  · exact hD₀ u _ fun r hr => h ⟨r, hr⟩

section IsPart

variable {X : Type*} [TopologicalSpace X] {x : X} {P Q : GGraph X x} {g : P.mapClass.Rep}
  {h : Q.mapClass.Rep} {j : P.space.W → Q.space.W} {arc : Fin P.graph.arcs → Fin Q.graph.arcs}
  {coupon : Fin P.graph.coupons → Fin Q.graph.coupons}

/-- **Beyond a shortened end** an arc has the framing of the part, as it runs on in the coupon that
is inserted there. -/
theorem eventually_beyond (F : GGraph.IsPart g h j arc coupon) (hj : IsClosedEmbedding j)
    {a : Fin P.graph.arcs × Bool} {c : Fin Q.graph.coupons} {top : Bool}
    (hl : Q.graph.legs c top = [(arc a.1, a.2)])
    (hm : Q.graph.coupon c (1 / 2, 1 / 2, 0) = j (P.graph.tip a))
    (hc : ∀ t ∈ uIcc (1 / 2) (level top), ∃ t' ∈ Icc (0 : ℝ) 1,
      let d z := j (P.graph.rise (.inl a.1) (1 / 2, t') z)
      Q.graph.rise (.inr c) (1 / 2, t) 0 = d 0 ∧
        SameRay ℝ (velocity (Q.graph.rise (.inr c) (1 / 2, t))) (velocity d)) :
    ∀ᶠ t in 𝓝 (level a.2), t ∉ Ioo (0 : ℝ) 1 → ∃ t' ∈ Icc (0 : ℝ) 1, (∀ e, t' ≠ level e) ∧
      j (P.graph.arc a.1 (mid t')) = Q.graph.arc (arc a.1) (mid t) ∧
        SameRay ℝ (speed fun z => j (P.graph.arc a.1 (1 / 2, t', z)))
          (speed fun z => Q.graph.arc (arc a.1) (1 / 2, t, z)) := by
  have hn : (Q.graph.legs c top).length = 1 := by rw [hl]; rfl
  let i : Fin (Q.graph.legs c top).length := ⟨0, hn ▸ one_pos⟩
  have hi : (Q.graph.legs c top).get i = (arc a.1, a.2) := List.mem_singleton.1
    ((congrArg ((Q.graph.legs c top).get i ∈ ·) hl).mp (List.get_mem _ i))
  obtain ⟨δ, hδ, H⟩ := Q.graph.arc_eq_coupon c top i
  rw [hi] at H
  filter_upwards [Metric.ball_mem_nhds (level a.2) (lt_min hδ (by norm_num : (0 : ℝ) < 1 / 6))]
    with t ht ht₀
  rw [Metric.mem_ball, Real.dist_eq, lt_min_iff] at ht
  -- the place in the coupon
  obtain ⟨y, hy, hy₀, hyc⟩ : ∃ y ∈ uIcc (1 / 2) (level top), y ≠ 1 / 2 ∧ ∀ z ∈ Icc (-1 : ℝ) 1,
      Q.graph.arc (arc a.1) (1 / 2, t, z) = Q.graph.coupon c (1 / 2, y, z) := by
    have hd : (if a.2 then t - level a.2 else level a.2 - t) ∈ Ico (0 : ℝ) (1 / 6) := by
      have h₁ := abs_lt.1 ht.2
      rcases h : a.2 with _ | _ <;>
        simp only [h, level, Bool.false_eq_true, if_true, if_false] at h₁ ⊢ <;>
          exact ⟨not_lt.1 fun h' => ht₀ ⟨by linarith, by linarith⟩, by linarith⟩
    refine ⟨if top then 1 - 3 * (if a.2 then t - level a.2 else level a.2 - t) else
      3 * (if a.2 then t - level a.2 else level a.2 - t), ?_, ?_, fun z hz => ?_⟩
    · generalize (if a.2 then t - level a.2 else level a.2 - t) = d at hd
      cases top
      · exact Icc_subset_uIcc' ⟨by simp [level]; linarith [hd.1], by simp; linarith [hd.2]⟩
      · exact Icc_subset_uIcc ⟨by simp; linarith [hd.2], by simp [level]; linarith [hd.1]⟩
    · generalize (if a.2 then t - level a.2 else level a.2 - t) = d at hd
      cases top
      · simp; linarith [hd.2]
      · simp; linarith [hd.2]
    · have h := H (1 / 2) (by norm_num) z hz _ ht.1
      rw [add_sub_cancel] at h
      refine h.trans (congrArg (Q.graph.coupon c) ?_)
      unfold joint
      cases a.2 <;> cases top <;> norm_num [portPlace, i, hn, level]
  obtain ⟨t', ht', h₁, h₂⟩ := hc y hy
  have hyb : ((1 / 2, y, 0) : ℝ × ℝ × ℝ) ∈ box :=
    mid_mem_box (uIcc_subset_Icc (by norm_num) (RibbonGraph.level_mem top) hy)
  refine ⟨t', ht', fun e he => hy₀ ?_, h₁.symm.trans (hyc 0 (by norm_num)).symm, ?_⟩
  · have h₃ : e = a.2 := F.eq_of_coupon hj hl (by norm_num)
      (fun t ht => (hc t ht).imp fun t' h => ⟨h.1, h.2.1⟩) hy (h₁.trans (by rw [he]; rfl))
    exact congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) (Q.graph.injOn_thick (.inr c) hyb
      (mid_mem_box (by norm_num)) (h₁.trans ((by rw [he, h₃]; rfl : _ = _).trans hm.symm)))
  · have h₃ : (fun z => Q.graph.arc (arc a.1) (1 / 2, t, z)) =ᶠ[𝓝 0]
        fun z => Q.graph.coupon c (1 / 2, y, z) := by
      filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) one_pos] using hyc
    have h₄ : (speed fun z => Q.graph.arc (arc a.1) (1 / 2, t, z)) =
        speed fun z => Q.graph.coupon c (1 / 2, y, z) := DFunLike.congr_fun h₃.mfderiv_eq (1 : ℝ)
    rw [h₄]
    exact h₂.symm

/-- The slope of the framing of a part along an arc. -/
theorem exists_partSlope (F : GGraph.IsPart g h j arc coupon) (H : IsPiece j)
    (hc : ∀ a, P.graph.tip a ∈ (𝓡∂ (2 + 1)).boundary P.space.W →
      j (P.graph.tip a) ∈ (𝓡∂ (2 + 1)).interior Q.space.W → ∃ c top,
        Q.graph.legs c top = [(arc a.1, a.2)] ∧
        Q.graph.coupon c (1 / 2, 1 / 2, 0) = j (P.graph.tip a) ∧
        ∀ t ∈ uIcc (1 / 2) (level top), ∃ t' ∈ Icc (0 : ℝ) 1,
          let d z := j (P.graph.rise (.inl a.1) (1 / 2, t') z)
          Q.graph.rise (.inr c) (1 / 2, t) 0 = d 0 ∧
            SameRay ℝ (velocity (Q.graph.rise (.inr c) (1 / 2, t))) (velocity d))
    (r : Fin P.graph.arcs) :
    ∃ m : ℝ → ℝ, ContDiff ℝ ∞ m ∧ (∀ t ∉ Ioo (0 : ℝ) 1, m t = 0) ∧ m (1 / 2) = 0 ∧
      (∀ e, (∀ c top, (arc r, e) ∉ Q.graph.legs c top) → ∀ t, |t - level e| < 1 / 2 → m t = 0) ∧
      IsSlope (Q.graph.arc (arc r)) (fun t z => j (P.graph.arc r (1 / 2, t, z))) m := by
  have hE : ∀ e, P.graph.tip (r, e) ∈ (𝓡∂ (2 + 1)).boundary P.space.W ∧
      j (P.graph.tip (r, e)) ∈ (𝓡∂ (2 + 1)).interior Q.space.W →
        ¬∀ c top, (arc r, e) ∉ Q.graph.legs c top := fun e he h => by
    obtain ⟨c, top, hl, -⟩ := hc (r, e) he.1 he.2
    exact h c top (by simp [hl])
  obtain ⟨m, hm, h₀, h₁, h₂⟩ := exists_arcSlope H (P.graph.isThick_arc r)
    (Q.graph.isThick_arc (arc r)) (E := {e | P.graph.tip (r, e) ∈ (𝓡∂ (2 + 1)).boundary P.space.W ∧
      j (P.graph.tip (r, e)) ∈ (𝓡∂ (2 + 1)).interior Q.space.W}) hE
    (fun p hp => (F.2.2.1 r p hp).imp fun t h => ⟨h.1, h.2.1, h.2.2.imp_right fun ⟨e, h⟩ =>
      ⟨e, ⟨h.1, h.2.1⟩, h.2.2⟩⟩) fun e he => by
    obtain ⟨c, top, hl, hm, hc⟩ := hc (r, e) he.1 he.2
    filter_upwards [eventually_beyond F H.isClosedEmbedding hl hm hc] with t h ht
    exact (h ht).imp fun t' h => ⟨h.1, fun e _ => h.2.1 e, h.2.2⟩
  refine ⟨m, hm, h₀, h₁ _ fun e _ => ?_, fun e he t ht => h₁ t fun e' he' => half_le_abs ?_ ht, h₂⟩
  · cases e <;> norm_num [level, abs_of_nonneg, abs_of_nonpos]
  · rintro rfl
    exact hE _ he' he

end IsPart

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {L M N : ColouredSurface S φ} {P : ColouredCobordism L M} {R : ColouredCobordism M N}
  {Q : ColouredCobordism L N}

/-- **Tilting the framing of a composite** along its arcs gives it the direction that it has in both
parts. -/
theorem exists_untilt (K : P.Composite R Q) {O : Set Q.space.W} (hO : IsOpen O)
    (hQO : Q.graph.support ⊆ O) :
    ∃ D : SupportedIsotopy (𝓡∂ (2 + 1)) Q.space.W, D.support ⊆ O ∧
      (∀ u, ∀ w ∈ Q.graph.support, D.toFun u w = w) ∧
      (∀ u e, ∀ z ∈ Icc (0 : ℝ) 1,
        D.toFun u (Q.graph.rise e (1 / 2, 1 / 2) z) = Q.graph.rise e (1 / 2, 1 / 2) z) ∧
      (∀ c, ∀ p ∈ Q.graph.face (.inr c), SameRay ℝ (velocity (Q.graph.rise (.inr c) p))
        (velocity fun z => D.toFun 1 (Q.graph.rise (.inr c) p z))) ∧
      (∀ r, ∀ t ∈ Icc (0 : ℝ) 1, ∃ t' ∈ Icc (0 : ℝ) 1,
        Q.graph.rise (.inl (K.part₀.arc r)) (1 / 2, t) 0 =
          K.j₀ (P.graph.rise (.inl r) (1 / 2, t') 0) ∧
        SameRay ℝ (velocity fun z => D.toFun 1 (Q.graph.rise (.inl (K.part₀.arc r)) (1 / 2, t) z))
          (velocity fun z => K.j₀ (P.graph.rise (.inl r) (1 / 2, t') z))) ∧
      ∀ r, ∀ t ∈ Icc (0 : ℝ) 1, ∃ t' ∈ Icc (0 : ℝ) 1,
        Q.graph.rise (.inl (K.part₁.arc r)) (1 / 2, t) 0 =
          K.j₁ (R.graph.rise (.inl r) (1 / 2, t') 0) ∧
        SameRay ℝ (velocity fun z => D.toFun 1 (Q.graph.rise (.inl (K.part₁.arc r)) (1 / 2, t) z))
          (velocity fun z => K.j₁ (R.graph.rise (.inl r) (1 / 2, t') z)) := by
  have h₀ := exists_partSlope K.part₀.isPart (isPiece_left K.toManifoldGluing)
    fun a ha hi => by
      obtain ⟨m, hm⟩ : P.graph.tip a ∈ range P.target.toFun := by
        refine (P.range_union.ge ha).resolve_left fun ⟨m, hm⟩ => ?_
        exact disjoint_left.1 ModelWithCorners.disjoint_interior_boundary hi
          (hm ▸ Q.space.range_union.subset (.inl ⟨_, (K.incl₀_comp _).symm⟩))
      obtain ⟨b, rfl⟩ := P.target.exists_tip_eq hm
      exact ⟨_, false, (K.junction b).legs_bottom, (K.junction b).coupon_mid.trans
        (congrArg K.j₀ (P.target.apply_mark b)), fun t ht => (K.junction b).bottom_eq t (by
          rwa [uIcc_of_ge (by norm_num [level])] at ht)⟩
  have h₁ := exists_partSlope K.part₁.isPart (isPiece_right K.toManifoldGluing)
    fun a ha hi => by
      obtain ⟨m, hm⟩ : R.graph.tip a ∈ range R.source.toFun := by
        refine (R.range_union.ge ha).resolve_right fun ⟨m, hm⟩ => ?_
        exact disjoint_left.1 ModelWithCorners.disjoint_interior_boundary hi
          (hm ▸ Q.space.range_union.subset (.inr ⟨_, (K.incl₁_comp _).symm⟩))
      obtain ⟨b, rfl⟩ := R.source.exists_tip_eq hm
      refine ⟨_, true, (K.junction b).legs_top, (K.junction b).coupon_mid.trans
        ((K.glue _).trans (congrArg K.j₁ ?_)), fun t ht => (K.junction b).top_eq t (by
          rwa [uIcc_of_le (by norm_num [level])] at ht)⟩
      exact (congrArg (R.space.incl₀ ∘ R.source.toDiffeomorph)
        (P.target.toDiffeomorph.symm_apply_apply _)).trans (R.source.apply_mark b)
  choose m₀ hm₀ using h₀
  choose m₁ hm₁ using h₁
  let e := Equiv.ofBijective _ K.bijective_arc
  let m : Fin Q.graph.arcs → ℝ → ℝ := fun q => Sum.elim m₀ m₁ (e.symm q)
  have e₀ : ∀ r, m (K.part₀.arc r) = m₀ r := fun r =>
    congrArg (Sum.elim m₀ m₁) (e.symm_apply_apply (.inl r))
  have e₁ : ∀ r, m (K.part₁.arc r) = m₁ r := fun r =>
    congrArg (Sum.elim m₀ m₁) (e.symm_apply_apply (.inr r))
  have hm : ∀ q, ContDiff ℝ ∞ (m q) ∧ (∀ t ∉ Ioo (0 : ℝ) 1, m q t = 0) ∧ m q (1 / 2) = 0 ∧
      ∀ e, (∀ c top, (q, e) ∉ Q.graph.legs c top) → ∀ t, |t - level e| < 1 / 2 → m q t = 0 :=
    fun q => by
      obtain ⟨r | r, rfl⟩ := K.bijective_arc.2 q
      · simp only [Sum.elim_inl, e₀]
        exact ⟨(hm₀ r).1, (hm₀ r).2.1, (hm₀ r).2.2.1, (hm₀ r).2.2.2.1⟩
      · simp only [Sum.elim_inr, e₁]
        exact ⟨(hm₁ r).1, (hm₁ r).2.1, (hm₁ r).2.2.1, (hm₁ r).2.2.2.1⟩
  obtain ⟨D, hDO, hDc, hD⟩ := exists_isotopy_of_slopes (fun q => (hm q).1) (fun q => (hm q).2.1)
    (fun q => (hm q).2.2.2) hO hQO
  choose ψ hψ hψ₀ hψd using hD
  have hz : Icc (-1 : ℝ) 1 ∈ 𝓝 0 := Icc_mem_nhds (by norm_num) one_pos
  have key : ∀ q d, IsSlope (Q.graph.arc q) d (m q) → ∀ t ∈ Icc (0 : ℝ) 1, ∃ t' ∈ Icc (0 : ℝ) 1,
      Q.graph.rise (.inl q) (1 / 2, t) 0 = d t' 0 ∧ SameRay ℝ
        (velocity fun z => D.toFun 1 (Q.graph.rise (.inl q) (1 / 2, t) z)) (velocity (d t')) := by
    intro q d h t ht
    obtain ⟨t', ht', h₁, h₂⟩ := h t ht
    have h₃ : (fun z => D.toFun 1 (Q.graph.rise (.inl q) (1 / 2, t) z)) =ᶠ[𝓝 0]
        fun z => Q.graph.arc q (ψ q 1 (1 / 2, t, z)) := by
      filter_upwards [hz] with z hz using hψ q 1 _ ⟨by norm_num, ht, hz⟩
    have h₄ : (velocity fun z => D.toFun 1 (Q.graph.rise (.inl q) (1 / 2, t) z)) =
        speed fun z => Q.graph.arc q (ψ q 1 (1 / 2, t, z)) :=
      DFunLike.congr_fun h₃.mfderiv_eq (1 : ℝ)
    refine ⟨t', ht', h₁, ?_⟩
    rw [h₄]
    exact h₂ _ (hψ₀ q 1 _ (.inl rfl)) (hψd q t) fun h z => hψ₀ q 1 _ (.inr h)
  refine ⟨D, hDO, fun u w hw => ?_, fun u e z hz => ?_, fun c p hp => ?_,
    fun r => key _ _ (by rw [e₀]; exact (hm₀ r).2.2.2.2),
    fun r => key _ _ (by rw [e₁]; exact (hm₁ r).2.2.2.2)⟩
  · rcases hw with hw | hw <;> obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hw
    · exact hDc u i p (RibbonGraph.square_subset hp)
    · rw [hψ i u p (RibbonGraph.line_subset hp), hψ₀ i u p (.inl hp.2.2)]
  · have hb : ((1 / 2, 1 / 2, z) : ℝ × ℝ × ℝ) ∈ box :=
      ⟨by norm_num, by norm_num, by linarith [hz.1], hz.2⟩
    rcases e with q | c
    · exact (hψ q u _ hb).trans (congrArg _ (hψ₀ q u _ (.inr (hm q).2.2.1)))
    · exact hDc u c _ hb
  · have h : (fun z => D.toFun 1 (Q.graph.rise (.inr c) p z)) =ᶠ[𝓝 0] Q.graph.rise (.inr c) p := by
      filter_upwards [hz] with z hz using hDc 1 c _ ⟨hp.1, hp.2, hz⟩
    have h' : (velocity fun z => D.toFun 1 (Q.graph.rise (.inr c) p z)) =
        velocity (Q.graph.rise (.inr c) p) := DFunLike.congr_fun h.mfderiv_eq (1 : ℝ)
    rw [h']

end Supplements.GraphHQFT

end
