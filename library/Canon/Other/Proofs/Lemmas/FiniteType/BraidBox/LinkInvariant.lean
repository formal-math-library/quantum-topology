import Canon.Other.Proofs.Lemmas.FiniteType.BraidBox.Straightening
import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.CurveReparam
import Canon.Other.Proofs.Lemmas.Knot.FramingNumber
import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.PushOff

/-!
# Linking numbers are unchanged by braids without winding

Two families of closed curves that agree outside the image of a box, one meeting it in a pure
braid that turns no pair and the other in straight strands, have the same linking numbers.
-/

noncomputable section

open scoped ContDiff
open Set Topology Filter Function
open Canon.BraidGroup (ofWord)

namespace Canon

/-- Changes of parameter of two disjoint smooth loops keep their Gauss integral. -/
lemma gaussLinkingIntegral_comp_circleReparam {γ δ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiff ℝ ∞ γ) (hδ : ContDiff ℝ ∞ δ) (h : AreDisjointLoops γ δ) (a b : CircleReparam) :
    gaussLinkingIntegral (fun t => γ (a.toFun t)) (fun t => δ (b.toFun t)) =
      gaussLinkingIntegral γ δ := by
  have hA : ∀ {φ : ℝ → EuclideanSpace ℝ (Fin 3)} (c : CircleReparam), ContDiff ℝ ∞ φ →
      ContDiff ℝ ∞ (uncurry fun u t => φ ((c.path u).toFun t)) := fun c hφ =>
    hφ.comp c.contDiff_path
  have key := gaussLinkingIntegral_eq_of_homotopy (X := ℝ)
    (Γ := fun u t => γ ((a.path u).toFun t)) (Δ := fun u t => δ ((b.path u).toFun t))
    (hA a hγ).continuous (contDiff_deriv_snd (hA a hγ)).continuous
    (hA b hδ).continuous (contDiff_deriv_snd (hA b hδ)).continuous
    (fun u => ⟨(hγ.comp (a.path u).smooth).of_le (by simp),
      (hδ.comp (b.path u).smooth).of_le (by simp),
      periodic_comp_circleReparam h.periodic_left _,
      periodic_comp_circleReparam h.periodic_right _, fun s t => h.apply_ne _ _⟩) 1 0
  simpa [CircleReparam.path] using key

namespace BraidWord

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {c m : ℕ} {e : V → V} {w : BraidWord m} {g g' : Fin c → ℝ → V}

namespace SeesBraid

/-- A curve cannot run inside the box through a point where its height there is greatest. -/
lemma not_localMax (h : SeesBraid e w g) {i : Fin c} {t₀ : ℝ} {p : Fin m} {z₀ : ℝ}
    (ht₀ : g i t₀ = e (strand w p z₀)) (hin : ∀ᶠ t in 𝓝 t₀, g i t ∈ e '' box m)
    (hmax : ∀ᶠ t in 𝓝 t₀, ∀ x, g i t = e x → x 2 ≤ z₀) : False := by
  obtain ⟨y, hy, hy₀, hev⟩ := h.exists_chart ht₀
  have hz : DifferentiableAt ℝ (fun t => y t 2) t₀ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt.comp t₀
      (hy.differentiableAt (by simp))
  have hzmax : IsLocalMax (fun t => y t 2) t₀ := by
    filter_upwards [hev, hmax] with t ⟨hge, _, _⟩ hm
    rw [hy₀, strand_two]
    exact hm _ hge
  have h0 : HasDerivAt (fun t => y t 2) 0 t₀ := hzmax.deriv_eq_zero ▸ hz.hasDerivAt
  have hg : g i =ᶠ[𝓝 t₀] fun t => e (strand w p (y t 2)) := by
    filter_upwards [hev, hin] with t ⟨hge, hin', _⟩ hb
    obtain ⟨x, hx, hxe⟩ := hb
    rw [hge, ← hin' (h.isOpenEmbedding.injective (hxe.trans hge) ▸ hx)]
  refine h.deriv_ne_zero i t₀ ?_
  rw [hg.deriv_eq]
  have hf : ContDiff ℝ ∞ fun z => e (strand w p z) := h.contDiff_map.comp (contDiff_strand w p)
  have := ((hf.differentiable (by simp)) (y t₀ 2)).hasDerivAt.scomp t₀ h0
  simpa [Function.comp_def] using this.deriv

lemma exists_notMem (h : SeesBraid e w g) (i : Fin c) : ∃ t, g i t ∉ e '' box m := by
  by_contra hall
  push Not at hall
  set K : Set ℝ := {z | z ∈ Icc (0 : ℝ) 1 ∧ ∃ p, e (strand w p z) ∈ range (g i)}
  have hK : K = ⋃ p, Icc (0 : ℝ) 1 ∩ (fun z => e (strand w p z)) ⁻¹' range (g i) := by
    ext z
    simp [K]
  have hc : IsCompact K := hK ▸ isCompact_iUnion fun p => isCompact_Icc.inter_right
    ((h.isClosed_range i).preimage (h.contDiff_map.continuous.comp
        (contDiff_strand w p).continuous))
  have hne : K.Nonempty := by
    rcases h.inside_or_outside i 0 with ⟨p, z, hz, h0⟩ | h0
    · exact ⟨z, hz, p, 0, h0⟩
    · exact absurd (hall 0) h0
  obtain ⟨z₀, ⟨-, p, t₀, ht₀⟩, hmax⟩ := hc.exists_isGreatest hne
  refine h.not_localMax ht₀ (Eventually.of_forall hall) (Eventually.of_forall fun t x hx => ?_)
  rcases h.inside_or_outside i t with ⟨q, z, hz, ht⟩ | ht
  · rw [h.isOpenEmbedding.injective (hx.symm.trans ht), strand_two]
    exact hmax ⟨hz, q, t, ht⟩
  · exact absurd (hall t) ht

/-- The top end of a strand is approached by its curve from outside the box. -/
lemma top_mem_closure (h : SeesBraid e w g) {i : Fin c} {p : Fin m}
    (hp : Carries e w g i p) : e (strand w p 1) ∈ closure (range (g i) \ e '' box m) := by
  by_contra hn
  obtain ⟨t₀, ht₀⟩ := hp 1 (by simp)
  have hin : ∀ᶠ t in 𝓝 t₀, g i t ∈ e '' box m := by
    filter_upwards [(h.contDiff i).continuous.continuousAt (isClosed_closure.isOpen_compl.mem_nhds
      (ht₀.symm ▸ hn))] with t ht
    by_contra hb
    exact ht (subset_closure ⟨mem_range_self t, hb⟩)
  refine h.not_localMax ht₀ hin ?_
  filter_upwards [hin] with t ⟨a, ha, hae⟩ x hx
  rw [← h.isOpenEmbedding.injective (hae.trans hx)]
  exact ha.2.2.2

lemma carries_straight (h : SeesBraid e w g) (h' : SeesBraid e ([] : BraidWord m) g') {i : Fin c}
    (hag : range (g i) \ e '' box m = range (g' i) \ e '' box m) {p : Fin m}
    (hp : Carries e w g i p) : Carries e ([] : BraidWord m) g' i p := by
  refine h'.carries_of_mem (z := 1) (by simp) ?_
  rw [← strand_eq_nil w h.isPure p (by simp)]
  exact (h'.isClosed_range i).closure_subset_iff.2 sdiff_subset (hag ▸ h.top_mem_closure hp)

lemma deriv_relink_straight_ne_zero (h : SeesBraid e w g) (i : Fin c) (t₀ : ℝ) :
    deriv (fun t => relink e (strand w) (strand ([] : BraidWord m)) (g i t)) t₀ ≠ 0 := by
  rcases h.inside_or_outside i t₀ with ⟨p, z₀, -, ht₀⟩ | ht₀
  · obtain ⟨y, hy, -, hev⟩ := h.exists_chart ht₀
    have hζ : ContDiffAt ℝ ∞ (fun t => y t 2) t₀ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt.comp t₀ hy
    set v : ℝ → V := fun t => y t + (strand ([] : BraidWord m) p (y t 2) - strand w p (y t 2))
    have hv : (fun t => relink e (strand w) (strand ([] : BraidWord m)) (g i t)) =ᶠ[𝓝 t₀]
        fun t => e (v t) := by
      filter_upwards [hev] with t ⟨hge, hin, hbeyond⟩
      by_cases hb : y t ∈ box m
      · rw [hge, hin hb, h.relink_strand _ _ hb.2.2]
        simp only [v]
        rw [hin hb, strand_two, add_sub_cancel]
      · rw [hge, relink_of_notMem _ (fun ⟨a, ha, hae⟩ => hb (h.isOpenEmbedding.injective hae ▸ ha))]
        simp only [v]
        rw [strand_eq_nil w h.isPure p (hbeyond hb), sub_self, add_zero]
    rw [hv.deriv_eq]
    have hzd := (hζ.differentiableAt (by simp)).hasDerivAt
    have hS : ∀ u : BraidWord m, HasDerivAt (fun t => strand u p (y t 2))
        (deriv (fun t => y t 2) t₀ • deriv (strand u p) (y t₀ 2)) t₀ := fun u =>
      HasDerivAt.scomp (g₁ := strand u p) t₀
        (((contDiff_strand u p).differentiable (by simp)) (y t₀ 2)).hasDerivAt hzd
    have hyd := (hy.differentiableAt (by simp)).hasDerivAt
    have hvd : HasDerivAt v _ t₀ := hyd.add ((hS []).sub (hS w))
    intro h0
    have hcomp : HasDerivAt (fun t => e (v t)) (fderiv ℝ e (v t₀) (deriv v t₀)) t₀ :=
      (h.contDiff_map.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t₀
        hvd.differentiableAt.hasDerivAt
    rw [hcomp.deriv] at h0
    have hdv : deriv v t₀ = 0 := h.fderiv_injective _ (h0.trans (map_zero _).symm)
    have h2 : ∀ u : BraidWord m, deriv (strand u p) (y t₀ 2) 2 = 1 := fun u => by
      have := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt (y t₀ 2)
        (((contDiff_strand u p).differentiable (by simp)) (y t₀ 2)).hasDerivAt
      exact this.unique ((hasDerivAt_id _).congr_of_eventuallyEq
        (Eventually.of_forall fun z => by simp [strand_two]))
    have hy2 : deriv y t₀ 2 = deriv (fun t => y t 2) t₀ :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t₀ hyd).unique hzd
    rw [hvd.deriv] at hdv
    have hz0 : deriv (fun t => y t 2) t₀ = 0 := by
      have := congrArg (fun x : V => x 2) hdv
      simpa [h2, hy2] using this
    refine h.deriv_ne_zero i t₀ ?_
    have hge : g i =ᶠ[𝓝 t₀] fun t => e (y t) := hev.mono fun t ht => ht.1
    have hy0 : deriv y t₀ = 0 := by simpa [hz0] using hdv
    rw [hge.deriv_eq]
    exact ((h.contDiff_map.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t₀
      (hy0 ▸ hyd)).deriv.trans (map_zero _)
  · have hev : (fun t => relink e (strand w) (strand ([] : BraidWord m)) (g i t)) =ᶠ[𝓝 t₀] g i := by
      filter_upwards [(h.contDiff i).continuous.continuousAt (((isCompact_box m).image
        h.contDiff_map.continuous).isClosed.isOpen_compl.mem_nhds ht₀)] with t ht
      exact relink_of_notMem _ ht
    rw [hev.deriv_eq]
    exact h.deriv_ne_zero i t₀

lemma relink_straight_injective (h : SeesBraid e w g) {i : Fin c} {s t : ℝ}
    (he : relink e (strand w) (strand ([] : BraidWord m)) (g i s) =
      relink e (strand w) (strand ([] : BraidWord m)) (g i t)) : ∃ k : ℤ, t = s + k := by
  refine (h.injective i i s t ?_).2
  rcases h.inside_or_outside i s with ⟨p, z, hz, hs⟩ | hs <;>
    rcases h.inside_or_outside i t with ⟨q, z', hz', ht⟩ | ht
  · rw [hs, ht, h.relink_strand _ _ hz, h.relink_strand _ _ hz'] at he
    obtain ⟨rfl, rfl⟩ := strand_injective _ (h.isOpenEmbedding.injective he)
    rw [hs, ht]
  · rw [hs, h.relink_strand _ _ hz, relink_of_notMem _ ht] at he
    exact absurd ⟨_, strand_mem _ p hz, he⟩ ht
  · rw [ht, h.relink_strand _ _ hz', relink_of_notMem _ hs] at he
    exact absurd ⟨_, strand_mem _ q hz', he.symm⟩ hs
  · rwa [relink_of_notMem _ hs, relink_of_notMem _ ht] at he

/-- The straightened curve is the other one with a change of parameter. -/
lemma exists_reparam_straight (h : SeesBraid e w g) (h' : SeesBraid e ([] : BraidWord m) g')
    (i : Fin c) (hag : range (g i) \ e '' box m = range (g' i) \ e '' box m)
    (hray : ∀ s t, g i s = g' i t → g i s ∉ e '' box m →
      SameRay ℝ (deriv (g i) s) (deriv (g' i) t)) :
    ∃ a : CircleReparam, (fun t => relink e (strand w) (strand ([] : BraidWord m)) (g i t)) =
      fun t => g' i (a.toFun t) := by
  set γ : ℝ → V := fun t => relink e (strand w) (strand ([] : BraidWord m)) (g i t)
  have hγ : ContDiff ℝ ∞ γ := (h.contDiff_relink (P := fun _ => strand ([] : BraidWord m))
    (fun p => (contDiff_strand _ p).comp contDiff_snd) (fun _ _ _ _ => rfl) i).comp
    (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun t : ℝ => ((0 : ℝ), t))
  have hrange : range γ ⊆ range (g' i) := by
    rintro _ ⟨t, rfl⟩
    rcases h.inside_or_outside i t with ⟨p, z, hz, ht⟩ | ht
    · simp only [γ, ht, h.relink_strand _ _ hz]
      exact h.carries_straight h' hag (h.carries_of_mem hz ⟨t, ht⟩) z hz
    · simp only [γ, relink_of_notMem _ ht]
      exact (hag.subset ⟨mem_range_self t, ht⟩).1
  obtain ⟨r, a, ha⟩ := exists_circleReparam hγ (h'.contDiff i) (h.relink_periodic _ i)
    (h'.periodic i) (h.deriv_relink_straight_ne_zero i) (h'.deriv_ne_zero i)
    (fun s t => h.relink_straight_injective) (fun s t hst => (h'.injective i i s t hst).2) hrange
  cases r
  · exact ⟨a, funext fun t => by simpa using ha t⟩
  exfalso
  obtain ⟨u, hu⟩ := h.exists_notMem i
  have hev : γ =ᶠ[𝓝 u] g i := by
    filter_upwards [(h.contDiff i).continuous.continuousAt (((isCompact_box m).image
      h.contDiff_map.continuous).isClosed.isOpen_compl.mem_nhds hu)] with t ht
    exact relink_of_notMem _ ht
  have e1 : g i u = g' i (a.toFun (-u)) := by
    rw [← hev.eq_of_nhds]
    simpa using ha (-u)
  have hd1 : HasDerivAt (fun t => γ (-t)) (-deriv γ u) (-u) := by
    simpa [Function.comp_def] using (hγ.differentiable (by simp) u).hasDerivAt.scomp_of_eq (-u)
      (hasDerivAt_neg (-u)) (by simp)
  have hd2 : HasDerivAt (fun t => g' i (a.toFun t))
      (deriv a.toFun (-u) • deriv (g' i) (a.toFun (-u))) (-u) :=
    ((h'.contDiff i).differentiable (by simp) _).hasDerivAt.scomp (-u)
      (a.smooth.differentiable (by simp) _).hasDerivAt
  have heq := (hd1.congr_of_eventuallyEq (Eventually.of_forall fun t => by
    simpa using (ha t).symm)).unique hd2
  rw [hev.deriv_eq] at heq
  have hpos := a.deriv_pos (-u)
  have hsame : SameRay ℝ (deriv (g i) u) (-deriv (g i) u) :=
    heq ▸ (hray u _ e1 hu).pos_smul_right hpos
  exact h.deriv_ne_zero i u (eq_zero_of_sameRay_self_neg hsame)

/-- Closed curves that agree outside a box in which the ones run in a pure braid that turns no
pair and the others in straight strands have the same linking numbers. -/
theorem gaussLinkingIntegral_eq (h : SeesBraid e w g) (h' : SeesBraid e ([] : BraidWord m) g')
    (ht : BraidGroup.pairTurn (ofWord w) = 1)
    (hag : ∀ i, range (g i) \ e '' box m = range (g' i) \ e '' box m ∧
      ∀ s t, g i s = g' i t → g i s ∉ e '' box m → SameRay ℝ (deriv (g i) s) (deriv (g' i) t))
    {i j : Fin c} (hij : i ≠ j) :
    gaussLinkingIntegral (g i) (g j) = gaussLinkingIntegral (g' i) (g' j) := by
  obtain ⟨a, ha⟩ := h.exists_reparam_straight h' i (hag i).1 (hag i).2
  obtain ⟨b, hb⟩ := h.exists_reparam_straight h' j (hag j).1 (hag j).2
  have hself : ∀ k t, relink e (strand w) (strand w) (g k t) = g k t := fun k t => by
    rcases h.inside_or_outside k t with ⟨p, z, hz, hg⟩ | hg
    · rw [hg, h.relink_strand _ _ hz]
    · rw [relink_of_notMem _ hg]
  have key := h.relinkedIntegral_strand_eq_straight ht hij
  simp only [relinkedIntegral, hself, ha, hb] at key
  rw [key]
  exact gaussLinkingIntegral_comp_circleReparam (h'.contDiff i) (h'.contDiff j)
    ⟨(h'.contDiff i).of_le (by simp), (h'.contDiff j).of_le (by simp), h'.periodic i,
      h'.periodic j, fun s t hst => hij (h'.injective i j s t hst).1⟩ a b

end SeesBraid

end BraidWord

end Canon
