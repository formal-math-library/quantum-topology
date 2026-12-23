import Canon.Other.Proofs.Lemmas.Analysis.SmoothExtension
import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.CurveReparam
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabBox
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabRelabel

/-!
# Bands with the same framed points

A slab band is determined by its framed points up to a change of parameters, a numbering and
directions of the components, and changes of parameters are made by homotopies.

## Main results

* `Canon.SlabHomotopic.comp_param`, `Canon.IsSlabBand.ends_eq`
* `Canon.IsSlabBand.exists_relabel_of_framedPoints_eq`
-/

noncomputable section

open scoped ContDiff
open Set Filter Topology Function

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n m a l a' l' : ℕ}
  {e e₂ : Fin a × Fin 2 ≃ Fin n ⊕ Fin m} {γ W : Fin a ⊕ Fin l → ℝ → E}
  {e' : Fin a' × Fin 2 ≃ Fin n ⊕ Fin m} {γ' W' : Fin a' ⊕ Fin l' → ℝ → E}

/-- Increasing changes of parameters that keep the ends and commute with the period. -/
structure IsSlabParam (φ : Fin a ⊕ Fin l → ℝ → ℝ) : Prop where
  contDiff : ∀ c, ContDiff ℝ ∞ (φ c)
  deriv_pos : ∀ c t, 0 < deriv (φ c) t
  fix_end : ∀ i (b : Fin 2), φ (.inl i) ((b : ℕ) : ℝ) = ((b : ℕ) : ℝ)
  map_add_one : ∀ i t, φ (.inr i) (t + 1) = φ (.inr i) t + 1

namespace IsSlabParam

variable {φ : Fin a ⊕ Fin l → ℝ → ℝ}

lemma mapsTo (h : IsSlabParam φ) (c : Fin a ⊕ Fin l) :
    MapsTo (φ c) (slabTimes c) (slabTimes c) := by
  rcases c with i | i
  · intro t ht
    have hm := (strictMono_of_deriv_pos (h.deriv_pos (.inl i))).monotone
    have h0 : φ (.inl i) 0 = 0 := by simpa using h.fix_end i 0
    have h1 : φ (.inl i) 1 = 1 := by simpa using h.fix_end i 1
    exact ⟨h0 ▸ hm ht.1, h1 ▸ hm ht.2⟩
  · exact fun _ _ => mem_univ _

/-- The segment from the identity consists of changes of parameters. -/
lemma segment (h : IsSlabParam φ) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    IsSlabParam fun c t => (1 - s) * φ c t + s * t where
  contDiff c := (contDiff_const.mul (h.contDiff c)).add (contDiff_const.mul contDiff_id)
  deriv_pos c t := by
    have hd : HasDerivAt (fun t => (1 - s) * φ c t + s * t)
        ((1 - s) * deriv (φ c) t + s * 1) t :=
      ((((h.contDiff c).differentiable (by simp) t).hasDerivAt).const_mul (1 - s)).add
        ((hasDerivAt_id t).const_mul s)
    rw [hd.deriv]
    rcases h0.eq_or_lt with rfl | h0'
    · simpa using h.deriv_pos c t
    · nlinarith [h.deriv_pos c t]
  fix_end i b := by rw [h.fix_end]; ring
  map_add_one i t := by rw [h.map_add_one]; ring

end IsSlabParam

/-- A band with its parameters changed is a band. -/
theorem IsSlabBand.comp_param {φ : Fin a ⊕ Fin l → ℝ → ℝ} (h : IsSlabBand e γ W)
    (hφ : IsSlabParam φ) :
    IsSlabBand e (fun c t => γ c (φ c t)) fun c t => W c (φ c t) := by
  have hinj : ∀ c, Injective (φ c) := fun c => (strictMono_of_deriv_pos (hφ.deriv_pos c)).injective
  have hd : ∀ c, ∀ t ∈ slabTimes c, derivWithin (fun t => γ c (φ c t)) (slabTimes c) t =
      deriv (φ c) t • derivWithin (γ c) (slabTimes c) (φ c t) := fun c t ht =>
    ((((h.smooth c).differentiableOn (by simp) _ (hφ.mapsTo c ht)).hasDerivWithinAt).scomp t
      ((hφ.contDiff c).differentiable (by simp) t).hasDerivAt.hasDerivWithinAt
      (hφ.mapsTo c)).derivWithin (uniqueDiffOn_slabTimes c t ht)
  exact
  { smooth := fun c => (h.smooth c).comp (hφ.contDiff c).contDiffOn (hφ.mapsTo c)
    smooth_field := fun c => (h.smooth_field c).comp (hφ.contDiff c).contDiffOn (hφ.mapsTo c)
    periodic := fun i t => by simp only [hφ.map_add_one, h.periodic i _]
    periodic_field := fun i t => by simp only [hφ.map_add_one, h.periodic_field i _]
    independent := fun c t ht => by
      rw [hd c t ht]
      refine LinearIndependent.pair_iff.2 fun x y he => ?_
      obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 (h.independent c _ (hφ.mapsTo c ht))
        (x * deriv (φ c) t) y (by rw [mul_smul]; exact he)
      exact ⟨(mul_eq_zero.1 h1).resolve_right (hφ.deriv_pos c t).ne', h2⟩
    eq_imp := fun c d s hs t ht he => by
      obtain ⟨rfl, h'⟩ := h.eq_imp _ _ _ (hφ.mapsTo c hs) _ (hφ.mapsTo d ht) he
      refine ⟨rfl, ?_⟩
      rcases h' with h' | ⟨⟨i, rfl⟩, j, hj⟩
      · exact .inl (hinj c h')
      · refine .inr ⟨⟨i, rfl⟩, j, hinj _ (hj.trans ?_)⟩
        exact ((⟨_, hφ.contDiff _, hφ.deriv_pos _, hφ.map_add_one i⟩ :
          CircleReparam).map_add_int s j).symm
    arc_mem_slab := fun i t ht => by
      have hm := strictMono_of_deriv_pos (hφ.deriv_pos (.inl i))
      have h0 : φ (.inl i) 0 = 0 := by simpa using hφ.fix_end i 0
      have h1 : φ (.inl i) 1 = 1 := by simpa using hφ.fix_end i 1
      exact h.arc_mem_slab i _ ⟨h0 ▸ hm ht.1, h1 ▸ hm ht.2⟩
    circle_mem_slab := fun i t => h.circle_mem_slab i _
    end_height := fun i b => by rw [hφ.fix_end]; exact h.end_height i b
    bottom_strictMono := fun j k hjk => by
      simp only [hφ.fix_end]; exact h.bottom_strictMono hjk
    top_strictMono := fun j k hjk => by
      simp only [hφ.fix_end]; exact h.top_strictMono hjk
    transverse := fun i b => by
      have hb : ((b : ℕ) : ℝ) ∈ slabTimes (.inl i : Fin a ⊕ Fin l) := by
        fin_cases b <;> simp [slabTimes]
      have := hd (.inl i) _ hb
      rw [hφ.fix_end] at this
      rw [show Icc (0 : ℝ) 1 = slabTimes (.inl i : Fin a ⊕ Fin l) from rfl, this,
        PiLp.smul_apply, smul_eq_mul]
      have ht := h.transverse i b
      rw [show Icc (0 : ℝ) 1 = slabTimes (.inl i : Fin a ⊕ Fin l) from rfl] at ht
      have := mul_pos (hφ.deriv_pos (.inl i) ((b : ℕ) : ℝ)) ht
      linarith
    end_field := fun i b => by simp only [hφ.fix_end]; exact h.end_field i b }

/-- A change of parameters is made by a homotopy. -/
theorem SlabHomotopic.comp_param {φ : Fin a ⊕ Fin l → ℝ → ℝ} (h : IsSlabBand e γ W)
    (hφ : IsSlabParam φ) :
    SlabHomotopic e (fun c t => γ c (φ c t), fun c t => W c (φ c t)) (γ, W) := by
  set σ : ℝ → ℝ := Real.smoothTransition
  have hf : ∀ u, IsSlabParam fun c t => (1 - σ u) * φ c t + σ u * t := fun u =>
    hφ.segment (Real.smoothTransition.nonneg u) (Real.smoothTransition.le_one u)
  have hσ : ContDiff ℝ ∞ fun p : ℝ × ℝ => σ p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hsm : ∀ c, ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - σ p.1) * φ c p.2 + σ p.1 * p.2 := fun c =>
    ((contDiff_const.sub hσ).mul ((hφ.contDiff c).comp contDiff_snd)).add (hσ.mul contDiff_snd)
  refine ⟨fun c p => γ c ((1 - σ p.1) * φ c p.2 + σ p.1 * p.2),
    fun c p => W c ((1 - σ p.1) * φ c p.2 + σ p.1 * p.2),
    ⟨fun c => (h.smooth c).comp (hsm c).contDiffOn fun p hp => (hf p.1).mapsTo c hp.2,
      fun c => (h.smooth_field c).comp (hsm c).contDiffOn fun p hp => (hf p.1).mapsTo c hp.2,
      fun u => h.comp_param (hf u)⟩, fun c t _ => ?_⟩
  simp [σ, show Real.smoothTransition 0 = 0 from Real.smoothTransition.zero_of_nonpos le_rfl,
    show Real.smoothTransition 1 = 1 from Real.smoothTransition.one_of_one_le le_rfl]

namespace IsSlabBand

/-- A band determines the numbering of its ends. -/
theorem ends_eq (h : IsSlabBand e γ W) (h₂ : IsSlabBand e₂ γ W) : e = e₂ := by
  set f : Fin n ⊕ Fin m → Fin n ⊕ Fin m := fun p => e₂ (e.symm p)
  have hh : ∀ p, tangleBoundaryPoint (f p) 2 = tangleBoundaryPoint p 2 := fun p => by
    have h1 := h.end_height (e.symm p).1 (e.symm p).2
    have h2 := h₂.end_height (e.symm p).1 (e.symm p).2
    rw [Prod.mk.eta, Equiv.apply_symm_apply] at h1
    rw [Prod.mk.eta] at h2
    exact h2.symm.trans h1
  have hbot : ∀ j, ∃ k, f (.inl j) = .inl k := fun j => by
    have := hh (.inl j)
    rcases hf : f (.inl j) with k | k
    · exact ⟨k, rfl⟩
    · rw [hf] at this; simp [tangleBoundaryPoint] at this
  have htop : ∀ j, ∃ k, f (.inr j) = .inr k := fun j => by
    have := hh (.inr j)
    rcases hf : f (.inr j) with k | k
    · rw [hf] at this; simp [tangleBoundaryPoint] at this
    · exact ⟨k, rfl⟩
  choose g hg using hbot
  choose g' hg' using htop
  have hinj : Injective f := e₂.injective.comp e.symm.injective
  have hs : ∀ {j k}, f j = k → e₂.symm k = e.symm j := fun {j k} hjk =>
    e₂.symm_apply_eq.2 hjk.symm
  have hgid : g = id := by
    have hm : StrictMono g := fun j k hjk => h₂.bottom_strictMono.lt_iff_lt.1 (by
      simp only [hs (hg j), hs (hg k)]
      exact h.bottom_strictMono hjk)
    exact hm.range_inj strictMono_id |>.1 (by
      rw [range_id, (Finite.injective_iff_surjective.1 hm.injective).range_eq])
  have hgid' : g' = id := by
    have hm : StrictMono g' := fun j k hjk => h₂.top_strictMono.lt_iff_lt.1 (by
      simp only [hs (hg' j), hs (hg' k)]
      exact h.top_strictMono hjk)
    exact hm.range_inj strictMono_id |>.1 (by
      rw [range_id, (Finite.injective_iff_surjective.1 hm.injective).range_eq])
  refine Equiv.ext fun q => ?_
  have key : ∀ p, f p = p := by
    rintro (j | j)
    · rw [hg, hgid]; rfl
    · rw [hg', hgid']; rfl
  simpa [f] using (key (e q)).symm

lemma image_slabTimes (h : IsSlabBand e γ W) (c : Fin a ⊕ Fin l) :
    γ c '' slabTimes c = γ c '' Icc 0 1 := by
  rcases c with i | i
  · rfl
  · refine Subset.antisymm ?_ (image_mono (subset_univ _))
    rintro _ ⟨t, -, rfl⟩
    refine ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
    have := (h.periodic i).sub_int_mul_eq (x := t) ⌊t⌋
    rwa [mul_one] at this

/-- A connected set of points of a band lies on one component. -/
lemma exists_component (h : IsSlabBand e γ W) {s : Set E} (hs : IsPreconnected s)
    (hne : s.Nonempty) (hsub : s ⊆ ⋃ c, γ c '' slabTimes c) : ∃ c, s ⊆ γ c '' slabTimes c := by
  have hcl : ∀ c, IsClosed (γ c '' slabTimes c) := fun c => by
    rw [h.image_slabTimes]
    exact (isCompact_Icc.image_of_continuousOn
      ((h.smooth c).continuousOn.mono (Icc_subset_slabTimes c))).isClosed
  obtain ⟨x, hx⟩ := hne
  obtain ⟨c, hc⟩ := mem_iUnion.1 (hsub hx)
  refine ⟨c, fun y hy => ?_⟩
  by_contra hyc
  obtain ⟨d, hd⟩ := mem_iUnion.1 (hsub hy)
  obtain ⟨z, -, ⟨hzc, hzo⟩⟩ := isPreconnected_closed_iff.1 hs (γ c '' slabTimes c)
    (⋃ d ∈ {d | d ≠ c}, γ d '' slabTimes d) (hcl c)
    ((toFinite _).isClosed_biUnion fun d _ => hcl d) (fun w hw => by
      obtain ⟨d, hd⟩ := mem_iUnion.1 (hsub hw)
      by_cases hdc : d = c
      · exact .inl (hdc ▸ hd)
      · exact .inr (mem_biUnion (s := {d | d ≠ c}) hdc hd))
    ⟨x, hx, hc⟩ ⟨y, hy, mem_biUnion (s := {d | d ≠ c}) (fun hdc => hyc (hdc ▸ hd)) hd⟩
  obtain ⟨d, hdc, t, ht, rfl⟩ := mem_iUnion₂.1 hzo
  obtain ⟨u, hu, he⟩ := hzc
  exact hdc (h.eq_imp c d u hu t ht he).1.symm

/-- The components have smooth continuations to the line. -/
lemma exists_extension (h : IsSlabBand e γ W) (c : Fin a ⊕ Fin l) :
    ∃ g : ℝ → E, ContDiff ℝ ∞ g ∧ EqOn g (γ c) (slabTimes c) ∧
      (∀ t ∈ slabTimes c, deriv g t ≠ 0) := by
  suffices ∃ g : ℝ → E, ContDiff ℝ ∞ g ∧ EqOn g (γ c) (slabTimes c) by
    obtain ⟨g, hg, he⟩ := this
    refine ⟨g, hg, he, fun t ht h0 => h.deriv_ne_zero c ht ?_⟩
    rw [← derivWithin_congr he (he ht), (hg.differentiable (by simp) t).derivWithin
      (uniqueDiffOn_slabTimes c t ht), h0]
  rcases c with i | i
  · exact exists_contDiff_eqOn_Icc one_pos (h.smooth (.inl i))
  · exact ⟨_, contDiffOn_univ.1 (h.smooth (.inr i)), fun _ _ => rfl⟩

/-- Two bands with the same framed points differ by a homotopy, a numbering and directions of
their components. -/
theorem exists_relabel_of_framedPoints_eq (h : IsSlabBand e γ W) (h' : IsSlabBand e' γ' W')
    (hpts : slabFramedPoints γ W = slabFramedPoints γ' W') :
    ∃ (σ : Fin a' ≃ Fin a) (τ : Fin l' ≃ Fin l) (r : Fin a' → Bool) (r' : Fin l' → Bool),
      e' = (relabelEnd σ r).trans e ∧
        SlabHomotopic e' (relabelCurve σ τ r r' γ, relabelCurve σ τ r r' W) (γ', W') := by
  have hU : ⋃ c, γ c '' slabTimes c = ⋃ c, γ' c '' slabTimes c := by
    simpa only [slabFramedPoints, image_iUnion, image_image] using congrArg (Prod.fst '' ·) hpts
  have hconn : ∀ c, IsConnected (γ c '' slabTimes c) := fun c => by
    refine IsConnected.image ?_ _ (h.smooth c).continuousOn
    rcases c with i | i
    exacts [isConnected_Icc zero_le_one, isConnected_univ]
  have hconn' : ∀ c, IsConnected (γ' c '' slabTimes c) := fun c => by
    refine IsConnected.image ?_ _ (h'.smooth c).continuousOn
    rcases c with i | i
    exacts [isConnected_Icc zero_le_one, isConnected_univ]
  have hmatch : ∀ c', ∃ c, γ' c' '' slabTimes c' = γ c '' slabTimes c := fun c' => by
    obtain ⟨c, hc⟩ := h.exists_component (hconn' c').isPreconnected (hconn' c').nonempty
      (hU ▸ subset_iUnion (fun c => γ' c '' slabTimes c) c')
    obtain ⟨c'', hc''⟩ := h'.exists_component (hconn c).isPreconnected (hconn c).nonempty
      (hU ▸ subset_iUnion (fun c => γ c '' slabTimes c) c)
    obtain ⟨x, t, ht, rfl⟩ := (hconn' c').nonempty
    obtain ⟨u, hu, he⟩ := hc'' (hc ⟨t, ht, rfl⟩)
    exact ⟨c, hc.antisymm ((h'.eq_imp c'' c' u hu t ht he).1 ▸ hc'')⟩
  choose f hf using hmatch
  have hfi : Injective f := fun c d hcd => by
    obtain ⟨x, hx⟩ := (hconn' c).nonempty
    have hx' : x ∈ γ' d '' slabTimes d := by rw [hf d, ← hcd, ← hf c]; exact hx
    obtain ⟨t, ht, rfl⟩ := hx
    obtain ⟨u, hu, he⟩ := hx'
    exact (h'.eq_imp d c u hu t ht he).1.symm
  have hfs : Surjective f := fun c => by
    obtain ⟨x, hx⟩ := (hconn c).nonempty
    obtain ⟨d, hd⟩ := mem_iUnion.1 (hU ▸ mem_iUnion.2 ⟨c, hx⟩ : x ∈ ⋃ c, γ' c '' slabTimes c)
    rw [hf d] at hd
    obtain ⟨t, ht, rfl⟩ := hx
    obtain ⟨u, hu, he⟩ := hd
    exact ⟨d, (h.eq_imp (f d) c u hu t ht he).1⟩
  have hout : ∀ i, γ (.inl i) ((0 : Fin 2) : ℕ) 2 ∉ Ioo (0 : ℝ) 1 := fun i => by
    rw [h.end_height i 0]
    rcases e (i, 0) <;> simp [tangleBoundaryPoint]
  have hout' : ∀ i, γ' (.inl i) ((0 : Fin 2) : ℕ) 2 ∉ Ioo (0 : ℝ) 1 := fun i => by
    rw [h'.end_height i 0]
    rcases e' (i, 0) <;> simp [tangleBoundaryPoint]
  have harc : ∀ i, ∃ j, f (.inl i) = .inl j := fun i => by
    rcases hfc : f (.inl i) with j | j
    · exact ⟨j, rfl⟩
    · obtain ⟨t, -, ht⟩ := (hf (.inl i)).le ⟨((0 : Fin 2) : ℕ), by simp [slabTimes], rfl⟩
      rw [hfc] at ht
      exact absurd (ht ▸ h.circle_mem_slab j t) (hout' i)
  have hcirc : ∀ i, ∃ j, f (.inr i) = .inr j := fun i => by
    rcases hfc : f (.inr i) with j | j
    · obtain ⟨t, -, ht⟩ := (hf (.inr i)).ge
        (show γ (.inl j) ((0 : Fin 2) : ℕ) ∈ _ from hfc ▸ ⟨_, by simp [slabTimes, hfc], rfl⟩)
      exact absurd (ht ▸ h'.circle_mem_slab i t) (hout j)
    · exact ⟨j, rfl⟩
  choose σ₀ hσ₀ using harc
  choose τ₀ hτ₀ using hcirc
  let σ : Fin a' ≃ Fin a := Equiv.ofBijective σ₀ ⟨fun i j hij => by
      simpa using hfi (show f (.inl i) = f (.inl j) by rw [hσ₀, hσ₀, hij]), fun j => by
      obtain ⟨c, hc⟩ := hfs (.inl j)
      rcases c with i | i
      · exact ⟨i, by simpa [hσ₀] using hc⟩
      · simp [hτ₀] at hc⟩
  let τ : Fin l' ≃ Fin l := Equiv.ofBijective τ₀ ⟨fun i j hij => by
      simpa using hfi (show f (.inr i) = f (.inr j) by rw [hτ₀, hτ₀, hij]), fun j => by
      obtain ⟨c, hc⟩ := hfs (.inr j)
      rcases c with i | i
      · simp [hσ₀] at hc
      · exact ⟨i, by simpa [hτ₀] using hc⟩⟩
  have hI : ∀ i, ∃ (r : Bool) (g : IntervalReparam), ∀ t ∈ Icc (0 : ℝ) 1,
      γ (.inl (σ i)) (if r then 1 - t else t) = γ' (.inl i) (g.toFun t) := fun i => by
    obtain ⟨u, hu, hue, hud⟩ := h.exists_extension (.inl (σ i))
    obtain ⟨v, hv, hve, hvd⟩ := h'.exists_extension (.inl i)
    obtain ⟨r, g, hg⟩ := exists_intervalReparam hu hv hud hvd (fun s hs t ht he => by
      rw [hve hs, hve ht] at he
      simpa using (h'.eq_imp (.inl i) (.inl i) s hs t ht he).2) (by
      have := hf (.inl i)
      rw [hσ₀] at this
      exact (image_congr hue).trans (this.symm.trans (image_congr hve).symm))
    refine ⟨r, g, fun t ht => ?_⟩
    have hg' := (strictMono_of_deriv_pos g.deriv_pos).monotone
    rw [← hue (show (if r then 1 - t else t) ∈ Icc (0 : ℝ) 1 by
      split_ifs; exacts [⟨by linarith [ht.2], by linarith [ht.1]⟩, ht]), hg t ht]
    exact hve ⟨g.map_zero ▸ hg' ht.1, g.map_one ▸ hg' ht.2⟩
  have hC : ∀ i, ∃ (r : Bool) (g : CircleReparam), ∀ t,
      γ (.inr (τ i)) (if r then -t else t) = γ' (.inr i) (g.toFun t) := fun i => by
    obtain ⟨u, hu, hue, hud⟩ := h.exists_extension (.inr (τ i))
    obtain ⟨v, hv, hve, hvd⟩ := h'.exists_extension (.inr i)
    obtain rfl : u = γ (.inr (τ i)) := funext fun t => hue (mem_univ t)
    obtain rfl : v = γ' (.inr i) := funext fun t => hve (mem_univ t)
    refine exists_circleReparam hu hv (h.periodic _) (h'.periodic _) (fun t => hud t (mem_univ t))
      (fun t => hvd t (mem_univ t)) (fun s t he => ?_) (fun s t he => ?_) ?_
    · rcases (h.eq_imp _ _ s (mem_univ _) t (mem_univ _) he).2 with rfl | ⟨-, hk⟩
      exacts [⟨0, by simp⟩, hk]
    · rcases (h'.eq_imp _ _ s (mem_univ _) t (mem_univ _) he).2 with rfl | ⟨-, hk⟩
      exacts [⟨0, by simp⟩, hk]
    · have := hf (.inr i)
      rw [hτ₀] at this
      simp only [slabTimes, Sum.elim_inr, image_univ] at this
      exact fun x hx => this.ge hx
  choose r g hg using hI
  choose r' k hk using hC
  set φ : Fin a' ⊕ Fin l' → ℝ → ℝ := Sum.elim (fun i => (g i).toFun) fun i => (k i).toFun
  have hφ : IsSlabParam φ :=
    { contDiff := fun c => by rcases c with i | i; exacts [(g i).smooth, (k i).smooth]
      deriv_pos := fun c => by rcases c with i | i; exacts [(g i).deriv_pos, (k i).deriv_pos]
      fix_end := fun i b => by fin_cases b <;> simp [φ, (g i).map_zero, (g i).map_one]
      map_add_one := fun i => (k i).map_add_one }
  have hcurve : ∀ c, ∀ t ∈ slabTimes c, relabelCurve σ τ r r' γ c t = γ' c (φ c t) := by
    rintro (i | i) t ht
    exacts [hg i t ht, hk i t]
  have hfield : ∀ c, ∀ t ∈ slabTimes c, relabelCurve σ τ r r' W c t = W' c (φ c t) := by
    intro c t ht
    have hm : (relabelCurve σ τ r r' γ c t, relabelCurve σ τ r r' W c t) ∈
        slabFramedPoints γ' W' :=
      hpts ▸ mem_iUnion.2 ⟨c.map σ τ, _, relabelTime_mem c ht, rfl⟩
    obtain ⟨d, u, hu, he⟩ := mem_iUnion.1 hm
    rw [Prod.mk.injEq, hcurve c t ht] at he
    obtain ⟨rfl, h'eq⟩ := h'.eq_imp _ _ _ hu _ (hφ.mapsTo c ht) he.1
    rcases h'eq with h'eq | ⟨⟨i, rfl⟩, j, hj⟩
    · rw [← h'eq, he.2]
    · rw [hj, ← he.2]
      have := (h'.periodic_field i).int_mul j u
      rw [mul_one] at this
      exact this.symm
  have hrel := (h.relabel (σ := σ) (τ := τ) (r := r) (r' := r')).congr
    (fun c t ht => (hcurve c t ht).symm) fun c t ht => (hfield c t ht).symm
  have he' : e' = (relabelEnd σ r).trans e := (h'.comp_param hφ).ends_eq hrel
  refine ⟨σ, τ, r, r', he', ?_⟩
  exact ((SlabHomotopic.of_eqOn (p := (fun c t => γ' c (φ c t), fun c t => W' c (φ c t)))
    (q := (relabelCurve σ τ r r' γ, relabelCurve σ τ r r' W))
    (h'.comp_param hφ) hcurve hfield).symm).trans (SlabHomotopic.comp_param h' hφ)

end IsSlabBand

end Canon
