import Canon.Other.Proofs.Knot.Link.Basic
import Canon.Other.Proofs.Knot.Tangle.IntervalReparam
import Canon.Other.Proofs.Lemmas.Analysis.MonotoneExtension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# Curves with the same points differ by a change of parameter

An embedded arc or circle in space determines its parametrisation up to a diffeomorphism of the
interval or of the circle, possibly reversing it.
-/

noncomputable section

open Set Function Filter Topology
open scoped ContDiff

namespace Canon

/-- Near a regular value of a smooth curve a smooth function recovers the parameter. -/
theorem exists_local_inverse {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {g : ℝ → E}
    (hg : ContDiff ℝ ∞ g) {t₀ : ℝ} (hv : deriv g t₀ ≠ 0) :
    ∃ U ∈ 𝓝 (g t₀), ∃ τ : E → ℝ, ContDiffOn ℝ ∞ τ U ∧
      ∀ᶠ t in 𝓝 t₀, g t ∈ U ∧ τ (g t) = t := by
  let L : E →L[ℝ] ℝ := innerSL ℝ (deriv g t₀)
  have hLv : L (deriv g t₀) ≠ 0 := by simpa [L] using hv
  have hf : ContDiff ℝ ∞ (L ∘ g) := L.contDiff.comp hg
  have hdf : ∀ t, HasDerivAt (L ∘ g) (L (deriv g t)) t := fun t =>
    L.hasFDerivAt.comp_hasDerivAt t (hg.differentiable (by simp) t).hasDerivAt
  have hF : ∀ t (h : L (deriv g t) ≠ 0), HasFDerivAt (L ∘ g)
      ((ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ h) : ℝ →L[ℝ] ℝ)) t := fun t h =>
    (hdf t).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun x => by
      simp [ContinuousLinearEquiv.unitsEquivAut])
  set e := hf.contDiffAt.toOpenPartialHomeomorph (L ∘ g) (hF t₀ hLv) (by simp)
  have hsrc : t₀ ∈ e.source := hf.contDiffAt.mem_toOpenPartialHomeomorph_source (hF t₀ hLv) (by simp)
  set V := e.target ∩ e.symm ⁻¹' {t | L (deriv g t) ≠ 0}
  have hopen : IsOpen {t : ℝ | L (deriv g t) ≠ 0} :=
    isOpen_ne_fun (L.continuous.comp (hg.continuous_deriv (by simp))) continuous_const
  have hV : IsOpen V := e.isOpen_inter_preimage_symm hopen
  have hmem : L (g t₀) ∈ V := ⟨hf.contDiffAt.image_mem_toOpenPartialHomeomorph_target (hF t₀ hLv)
    (by simp), by
      show L (deriv g (e.symm (L (g t₀)))) ≠ 0
      rwa [show e.symm (L (g t₀)) = t₀ from e.left_inv hsrc]⟩
  refine ⟨L ⁻¹' V, L.continuous.continuousAt (hV.mem_nhds hmem), fun x => e.symm (L x),
    fun x hx => ((e.contDiffAt_symm hx.1 (hF _ hx.2) hf.contDiffAt).comp x
      L.contDiff.contDiffAt).contDiffWithinAt, ?_⟩
  filter_upwards [e.open_source.mem_nhds hsrc,
    (L.continuous.comp hg.continuous).continuousAt (hV.mem_nhds hmem)] with t ht hV'
  exact ⟨hV', e.left_inv ht⟩

/-- Where one curve is read in the parameter of another, the parameter is locally smooth with
derivative other than zero. -/
lemma exists_smooth_param {γ γ' : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ)
    (hγ' : ContDiff ℝ ∞ γ') {S : Set ℝ} {t₀ : ℝ} (hS : UniqueDiffWithinAt ℝ S t₀) (ht₀ : t₀ ∈ S)
    (hd : deriv γ t₀ ≠ 0) {u : ℝ → ℝ} (hu : ContinuousWithinAt u S t₀)
    (he : ∀ t ∈ S, γ' (u t) = γ t) (hd' : deriv γ' (u t₀) ≠ 0) :
    ∃ (f : ℝ → ℝ) (V : Set ℝ), IsOpen V ∧ t₀ ∈ V ∧ ContDiffOn ℝ ∞ f V ∧ deriv f t₀ ≠ 0 ∧
      u =ᶠ[𝓝[S] t₀] f := by
  obtain ⟨U, hU, τ, hτ, hinv⟩ := exists_local_inverse hγ' hd'
  rw [he t₀ ht₀] at hU
  have hf : ContDiffAt ℝ ∞ (fun t => τ (γ t)) t₀ :=
    (hτ.contDiffAt hU).comp t₀ hγ.contDiffAt
  have hV : IsOpen (γ ⁻¹' interior U) := isOpen_interior.preimage hγ.continuous
  have heq : u =ᶠ[𝓝[S] t₀] fun t => τ (γ t) := by
    filter_upwards [hu.eventually hinv, self_mem_nhdsWithin] with t ht htS
    rw [← he t htS, ht.2]
  refine ⟨_, _, hV, mem_interior_iff_mem_nhds.2 hU,
    hτ.comp hγ.contDiffOn fun t ht => interior_subset ht, fun h0 => hd ?_, heq⟩
  have hτ₀ : τ (γ t₀) = u t₀ := (heq.eq_of_nhdsWithin ht₀).symm
  have h1 : HasDerivWithinAt (fun t => γ' (τ (γ t))) 0 S t₀ := by
    have := ((hγ'.differentiable (by simp) (u t₀)).hasDerivAt.scomp_of_eq t₀
      ((hf.differentiableAt (by simp)).hasDerivAt) hτ₀.symm).hasDerivWithinAt (s := S)
    rw [show deriv (fun t => τ (γ t)) t₀ = 0 from h0, zero_smul] at this
    exact this
  have h2 : HasDerivWithinAt γ 0 S t₀ := h1.congr_of_eventuallyEq
    (by filter_upwards [heq, self_mem_nhdsWithin] with t ht htS; rw [← ht, he t htS])
    (by rw [hτ₀, he t₀ ht₀])
  rw [← (hγ.differentiable (by simp) t₀).derivWithin hS, h2.derivWithin hS]

/-- An arc with the points of an embedded arc differs from it by a change of parameter, after reversing one
if needed. -/
theorem exists_intervalReparam {γ γ' : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ)
    (hγ' : ContDiff ℝ ∞ γ') (hd : ∀ t ∈ Icc (0 : ℝ) 1, deriv γ t ≠ 0)
    (hd' : ∀ t ∈ Icc (0 : ℝ) 1, deriv γ' t ≠ 0) (hi' : InjOn γ' (Icc 0 1))
    (h : γ '' Icc 0 1 = γ' '' Icc 0 1) :
    ∃ (r : Bool) (g : IntervalReparam),
      ∀ t ∈ Icc (0 : ℝ) 1, γ (if r then 1 - t else t) = γ' (g.toFun t) := by
  -- it suffices to treat the increasing case
  have main : ∀ {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {v : ℝ → ℝ} {O : Set ℝ}, IsOpen O →
      Icc (0 : ℝ) 1 ⊆ O → ContDiffOn ℝ ∞ v O → (∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv v t) →
      v '' Icc 0 1 = Icc 0 1 → (∀ t ∈ Icc (0 : ℝ) 1, γ t = γ' (v t)) →
      ∃ g : IntervalReparam, ∀ t ∈ Icc (0 : ℝ) 1, γ t = γ' (g.toFun t) := by
    intro γ v O hO hI hv hpos him he
    obtain ⟨H, hH, hHd, hHs, hHv⟩ := exists_extension_deriv_pos hO zero_le_one hI hv hpos
    have hm := (strictMono_of_deriv_pos hHd).monotone
    have h0 : H 0 = 0 := by
      refine le_antisymm ?_ ?_
      · obtain ⟨t, ht, e⟩ := him.ge (left_mem_Icc.2 zero_le_one)
        exact (hm ht.1).trans_eq ((hHv ht).trans e)
      · rw [hHv (left_mem_Icc.2 zero_le_one)]
        exact (him.le ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩).1
    have h1 : H 1 = 1 := by
      refine le_antisymm ?_ ?_
      · rw [hHv (right_mem_Icc.2 zero_le_one)]
        exact (him.le ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩).2
      · obtain ⟨t, ht, e⟩ := him.ge (right_mem_Icc.2 zero_le_one)
        exact ((hHv ht).trans e).symm.trans_le (hm ht.2)
    exact ⟨⟨H, hH, hHd, h0, h1, hHs⟩, fun t ht => by
      show γ t = γ' (H t)
      rw [he t ht, hHv ht]⟩
  -- the parameter on the second arc
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1, γ' s = γ t := fun t ht =>
    h.le ⟨t, ht, rfl⟩
  choose! u huI hu using hmem
  have hemb : IsEmbedding fun s : Icc (0 : ℝ) 1 => γ' s :=
    ((hγ'.continuous.comp continuous_subtype_val).isClosedEmbedding hi'.injective).isEmbedding
  have huc : ContinuousOn u (Icc 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_subtype_val.comp (f := fun t : Icc (0 : ℝ) 1 =>
      (⟨u t, huI t t.2⟩ : Icc (0 : ℝ) 1)) (hemb.continuous_iff.2 ?_)
    rw [show (fun s : Icc (0 : ℝ) 1 => γ' s) ∘ (fun t : Icc (0 : ℝ) 1 =>
      (⟨u t, huI t t.2⟩ : Icc (0 : ℝ) 1)) = fun t : Icc (0 : ℝ) 1 => γ t from
        funext fun t => hu t t.2]
    exact hγ.continuous.comp continuous_subtype_val
  have him : u '' Icc 0 1 = Icc 0 1 := by
    refine Subset.antisymm (image_subset_iff.2 huI) fun s hs => ?_
    obtain ⟨t, ht, e⟩ := h.ge ⟨s, hs, rfl⟩
    exact ⟨t, ht, hi' (huI t ht) hs ((hu t ht).trans e)⟩
  have hloc := fun (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) => exists_smooth_param hγ hγ'
    (uniqueDiffOn_Icc zero_lt_one t ht) ht (hd t ht) (huc t ht) hu (hd' _ (huI t ht))
  obtain ⟨f₀, V₀, hV₀, hm₀, hf₀, hn₀, he₀⟩ := hloc 0 (left_mem_Icc.2 zero_le_one)
  obtain ⟨f₁, V₁, hV₁, hm₁, hf₁, hn₁, he₁⟩ := hloc 1 (right_mem_Icc.2 zero_le_one)
  set v : ℝ → ℝ := fun t => if t < 0 then f₀ t else if 1 < t then f₁ t else u t with hv
  have hvu : EqOn v u (Icc 0 1) := fun t ht => by simp [hv, not_lt.2 ht.1, not_lt.2 ht.2]
  have hsm : ∀ t ∈ Icc (0 : ℝ) 1,
      ∃ V, IsOpen V ∧ t ∈ V ∧ ContDiffOn ℝ ∞ v V ∧ deriv v t ≠ 0 := by
    intro t ht
    obtain ⟨f, V, hV, hm, hf, hn, he⟩ := hloc t ht
    suffices heq : ∃ f V, IsOpen V ∧ t ∈ V ∧ ContDiffOn ℝ ∞ f V ∧ deriv f t ≠ 0 ∧ v =ᶠ[𝓝 t] f by
      obtain ⟨f, V, hV, hm, hf, hn, he⟩ := heq
      obtain ⟨W, hW, hWo, hWt⟩ := eventually_nhds_iff.1 he
      exact ⟨V ∩ W, hV.inter hWo, ⟨hm, hWt⟩,
        (hf.mono inter_subset_left).congr fun s hs => hW s hs.2, he.deriv_eq ▸ hn⟩
    rcases ht.1.eq_or_lt with rfl | h0
    · refine ⟨f₀, V₀, hV₀, hm₀, hf₀, hn₀, ?_⟩
      filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num),
        eventually_nhdsWithin_iff.1 he₀] with s (hs : s < 1) hs'
      rcases lt_or_ge s 0 with h | h
      · simp [hv, h]
      · rw [hvu ⟨h, hs.le⟩]
        exact hs' ⟨h, hs.le⟩
    rcases ht.2.eq_or_lt with rfl | h1
    · refine ⟨f₁, V₁, hV₁, hm₁, hf₁, hn₁, ?_⟩
      filter_upwards [Ioi_mem_nhds h0, eventually_nhdsWithin_iff.1 he₁] with s (hs : 0 < s) hs'
      rcases lt_or_ge 1 s with h | h
      · simp [hv, h, not_lt.2 hs.le]
      · rw [hvu ⟨hs.le, h⟩]
        exact hs' ⟨hs.le, h⟩
    refine ⟨f, V, hV, hm, hf, hn, ?_⟩
    filter_upwards [Ioo_mem_nhds h0 h1, eventually_nhdsWithin_iff.1 he] with s hs hs'
    rw [hvu (Ioo_subset_Icc_self hs)]
    exact hs' (Ioo_subset_Icc_self hs)
  choose! V hV hmV hvV hne using hsm
  set O : Set ℝ := ⋃ t ∈ Icc (0 : ℝ) 1, V t
  have hO : IsOpen O := isOpen_biUnion hV
  have hIO : Icc (0 : ℝ) 1 ⊆ O := fun t ht => mem_biUnion ht (hmV t ht)
  have hvO : ContDiffOn ℝ ∞ v O := fun s hs => by
    obtain ⟨t, ht, hst⟩ := mem_iUnion₂.1 hs
    exact ((hvV t ht).contDiffAt ((hV t ht).mem_nhds hst)).contDiffWithinAt
  have hdc : ContinuousOn (deriv v) (Icc 0 1) :=
    ((hvO.deriv_of_isOpen hO (m := ∞) (by simp)).continuousOn).mono hIO
  have himv : v '' Icc 0 1 = Icc 0 1 := by rw [image_congr hvu, him]
  have hev : ∀ t ∈ Icc (0 : ℝ) 1, γ t = γ' (v t) := fun t ht => by rw [hvu ht, hu t ht]
  rcases (hne 0 (left_mem_Icc.2 zero_le_one)).lt_or_gt with hneg | hpos
  · have hall : ∀ t ∈ Icc (0 : ℝ) 1, deriv v t < 0 := fun t ht => by
      by_contra hn
      obtain ⟨s, hs, e⟩ := isPreconnected_Icc.intermediate_value (left_mem_Icc.2 zero_le_one) ht
        hdc ⟨hneg.le, not_lt.1 hn⟩
      exact hne s hs e
    have hflip : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    obtain ⟨g, hg⟩ := main (γ := fun t => γ (1 - t)) (v := fun t => v (1 - t))
      (hO.preimage (continuous_const.sub continuous_id)) (fun t ht => hIO (hflip t ht))
      (hvO.comp (contDiff_const.sub contDiff_id).contDiffOn fun t ht => ht)
      (fun t ht => by rw [deriv_comp_const_sub]; linarith [hall _ (hflip t ht)])
      ((Set.image_image v (fun t => 1 - t) (Icc 0 1)).symm.trans (by simpa using himv))
      fun t ht => hev _ (hflip t ht)
    exact ⟨true, g, fun t ht => by simpa using hg t ht⟩
  · have hall : ∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv v t := fun t ht => by
      by_contra hn
      obtain ⟨s, hs, e⟩ := isPreconnected_Icc.intermediate_value ht (left_mem_Icc.2 zero_le_one)
        hdc ⟨not_lt.1 hn, hpos.le⟩
      exact hne s hs e
    obtain ⟨g, hg⟩ := main hO hIO hvO hall himv hev
    exact ⟨false, g, fun t ht => by simpa using hg t ht⟩

/-- Two embedded circles with the same points differ by a change of parameter, after reversing
one if needed. -/
theorem exists_circleReparam {γ γ' : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ)
    (hγ' : ContDiff ℝ ∞ γ') (hp : Periodic γ 1) (hp' : Periodic γ' 1)
    (hd : ∀ t, deriv γ t ≠ 0) (hd' : ∀ t, deriv γ' t ≠ 0)
    (hi : ∀ s t, γ s = γ t → ∃ k : ℤ, t = s + k) (hi' : ∀ s t, γ' s = γ' t → ∃ k : ℤ, t = s + k)
    (h : range γ ⊆ range γ') :
    ∃ (r : Bool) (g : CircleReparam), ∀ t, γ (if r then -t else t) = γ' (g.toFun t) := by
  set G : AddCircle (1 : ℝ) → EuclideanSpace ℝ (Fin 3) := hp'.lift with hG
  have hGc : Continuous G := hγ'.continuous.quotient_liftOn' _
  have hGi : Injective G := fun a b => by
    induction a using QuotientAddGroup.induction_on with
    | H a =>
    induction b using QuotientAddGroup.induction_on with
    | H b =>
      intro hab
      obtain ⟨k, hk⟩ := hi' a b hab
      exact (QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2
        ⟨k, by rw [hk, zsmul_one]; ring⟩))
  have hemb := (hGc.isClosedEmbedding hGi).isEmbedding
  have hmem : ∀ t, γ t ∈ range G := fun t => by
    obtain ⟨w, hw⟩ := h ⟨t, rfl⟩
    exact ⟨(w : AddCircle (1 : ℝ)), hw⟩
  choose f hf using hmem
  have hfc : Continuous f := hemb.continuous_iff.2 (by
    rw [show G ∘ f = γ from funext hf]; exact hγ.continuous)
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (f 0)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    ⟨f, hfc⟩ 0 a ha
  have hu : ∀ t, γ' (F t) = γ t := fun t => by
    rw [← hf t, show f t = ((F t : ℝ) : AddCircle (1 : ℝ)) from (congrFun hF t).symm]; rfl
  have hloc := fun t : ℝ => exists_smooth_param hγ hγ' uniqueDiffWithinAt_univ (mem_univ t)
    (hd t) F.continuous.continuousWithinAt (fun s _ => hu s) (hd' _)
  have hsmooth : ContDiff ℝ ∞ F := contDiff_iff_contDiffAt.2 fun t => by
    obtain ⟨f, V, hV, hm, hf, -, he⟩ := hloc t
    rw [nhdsWithin_univ] at he
    exact (hf.contDiffAt (hV.mem_nhds hm)).congr_of_eventuallyEq he
  have hder : ∀ t, deriv F t ≠ 0 := fun t => by
    obtain ⟨f, -, -, -, -, hn, he⟩ := hloc t
    rw [nhdsWithin_univ] at he
    rwa [he.deriv_eq]
  have hshift : ∀ t, ∃ k : ℤ, F (t + 1) = F t + k := fun t =>
    hi' _ _ ((hu t).trans ((hp t).symm.trans (hu (t + 1)).symm))
  choose k hk using hshift
  have hkc : Continuous k := Int.isClosedEmbedding_coe_real.continuous_iff.2 <| by
    rw [show ((↑) : ℤ → ℝ) ∘ k = fun t => F (t + 1) - F t from funext fun t => by simp [hk]]
    exact (F.continuous.comp (continuous_id.add continuous_const)).sub F.continuous
  have hk0 : ∀ t, F (t + 1) = F t + k 0 := fun t => by
    rw [hk t, PreconnectedSpace.constant (α := ℝ) inferInstance hkc]
  have hone : (k 0).natAbs = 1 := by
    have hk00 : k 0 ≠ 0 := fun h0 => by
      obtain ⟨c, -, hc⟩ := exists_deriv_eq_zero (show (0 : ℝ) < 0 + 1 by norm_num)
        F.continuous.continuousOn (by have := hk0 0; rw [h0] at this; simpa using this.symm)
      exact hder c hc
    by_contra hne
    -- an intermediate turn would meet the starting point again
    obtain ⟨v, hvk⟩ : ∃ v : ℤ, ((F 0 : ℝ) + v) ∈ Ioo (F 0) (F 0 + k 0) ∨
        ((F 0 : ℝ) + v) ∈ Ioo (F 0 + k 0) (F 0) := by
      rcases lt_or_gt_of_ne hk00 with hneg | hpos
      · have : (k 0 : ℝ) < -1 := by exact_mod_cast (show k 0 < -1 by omega)
        exact ⟨-1, .inr ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
      · have : (1 : ℝ) < k 0 := by exact_mod_cast (show 1 < k 0 by omega)
        exact ⟨1, .inl ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
    have hIoo : (F 0 + v : ℝ) ∈ F '' Ioo 0 1 := by
      have e : F 1 = F 0 + k 0 := by simpa using hk0 0
      rcases hvk with hv | hv
      · exact intermediate_value_Ioo zero_le_one F.continuous.continuousOn (e ▸ hv)
      · exact intermediate_value_Ioo' zero_le_one F.continuous.continuousOn (e ▸ hv)
    obtain ⟨c, hc, hcF⟩ := hIoo
    obtain ⟨q, hq⟩ := hi 0 c (by
      rw [← hu, ← hu, hcF]; simpa using (hp'.int_mul v (F 0)).symm)
    rw [zero_add] at hq
    have h1 : (0 : ℤ) < q := by exact_mod_cast hq ▸ hc.1
    have h2 : q < 1 := by exact_mod_cast hq ▸ hc.2
    omega
  have hcd : Continuous (deriv F) := hsmooth.continuous_deriv (by simp)
  obtain ⟨c, -, hc⟩ := exists_deriv_eq_slope F (show (0 : ℝ) < 0 + 1 by norm_num)
    F.continuous.continuousOn (hsmooth.differentiable (by simp)).differentiableOn
  rw [hk0, add_sub_cancel_left, zero_add, sub_zero, div_one] at hc
  rcases Int.natAbs_eq_iff.1 hone with h1 | h1 <;> rw [h1] at hc <;> simp at hc
  · refine ⟨false, ⟨F, hsmooth, fun t => ?_, fun t => by simp [hk0, h1]⟩,
      fun t => by simp [hu]⟩
    by_contra hle
    obtain ⟨z, hz⟩ := intermediate_value_univ t c hcd ⟨not_lt.1 hle, by rw [hc]; norm_num⟩
    exact hder z hz
  · refine ⟨true, ⟨fun t => F (-t), hsmooth.comp contDiff_neg, fun t => ?_, fun t => ?_⟩,
      fun t => by simp [hu]⟩
    · rw [deriv_comp_neg, neg_pos]
      by_contra hle
      obtain ⟨z, hz⟩ := intermediate_value_univ c (-t) hcd ⟨by rw [hc]; norm_num, not_lt.1 hle⟩
      exact hder z hz
    · have := hk0 (-(t + 1))
      rw [show -(t + 1) + 1 = -t by ring, h1] at this
      push_cast at this
      linarith

end Canon
