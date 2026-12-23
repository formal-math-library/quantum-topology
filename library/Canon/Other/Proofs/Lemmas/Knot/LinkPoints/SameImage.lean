import Canon.Other.Proofs.Knot.Link.Basic
import Canon.Other.Proofs.Lemmas.Knot.ProperImmersion
import Canon.Other.Proofs.Lemmas.Manifold.Curve.Reparam
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport

/-!
# Links with arcs that have the same components

Two links whose components cover the same points, the circles in the same direction and the arcs
with the same first and last ends, differ by increasing changes of parameter and are isotopic.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function

namespace Canon.ProperLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {c a : ℕ}

/-- An increasing change of parameter of the interval. -/
lemma strictMonoOn_and_mapsTo_of_derivWithin_pos {v : ℝ → ℝ}
    (hv : ContDiffOn ℝ ∞ v (Icc 0 1))
    (hv' : ∀ t ∈ Icc (0 : ℝ) 1, 0 < derivWithin v (Icc 0 1) t) (hv0 : v 0 = 0) (hv1 : v 1 = 1) :
    StrictMonoOn v (Icc 0 1) ∧ MapsTo v (Icc (0 : ℝ) 1) (Icc 0 1) := by
  have hmono : StrictMonoOn v (Icc 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1) hv.continuousOn fun t ht => by
      rw [interior_Icc] at ht
      rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
      exact hv' t (Ioo_subset_Icc_self ht)
  exact ⟨hmono, fun t ht => ⟨hv0 ▸ hmono.monotoneOn (by simp) ht ht.1,
    hv1 ▸ hmono.monotoneOn ht (by simp) ht.2⟩⟩

/-- Increasing changes of parameter of the components give a link. -/
lemma isProperLinkFamily_comp [FiniteDimensional ℝ E] [IsManifold J ∞ M] [T2Space M]
    (L : ProperLink J M c a) (u : Fin c → ℝ → ℝ)
    (v : Fin a → ℝ → ℝ) (hu : ∀ i, ContDiff ℝ ∞ (u i)) (hu' : ∀ i t, 0 < deriv (u i) t)
    (hu1 : ∀ i t, u i (t + 1) = u i t + 1) (hv : ∀ i, ContDiffOn ℝ ∞ (v i) (Icc 0 1))
    (hv' : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, 0 < derivWithin (v i) (Icc 0 1) t)
    (hv0 : ∀ i, v i 0 = 0) (hv1 : ∀ i, v i 1 = 1) :
    IsProperLinkFamily J (fun i t => L.circle i (u i t)) (fun i t => L.arc i (v i t)) := by
  have hL := L.isProperLinkFamily
  have hvM := fun i => strictMonoOn_and_mapsTo_of_derivWithin_pos (hv i) (hv' i) (hv0 i) (hv1 i)
  have hmono : ∀ i, StrictMonoOn (v i) (Icc 0 1) := fun i => (hvM i).1
  have hmaps : ∀ i, MapsTo (v i) (Icc (0 : ℝ) 1) (Icc 0 1) := fun i => (hvM i).2
  have huM : ∀ i, StrictMono (u i) := fun i => strictMono_of_deriv_pos (hu' i)
  have hvel : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      mfderivWithin 𝓘(ℝ) J (L.arc i ∘ v i) (Icc 0 1) t (1 : ℝ) =
        derivWithin (v i) (Icc 0 1) t •
          mfderivWithin 𝓘(ℝ) J (L.arc i) (Icc 0 1) (v i t) (1 : ℝ) := fun i t ht =>
    mfderivWithin_curve_reparam ((hL.arc_smooth i _ (hmaps i ht)).mdifferentiableWithinAt
      (by simp)) ((hv i).differentiableOn (by simp) t ht) (hmaps i)
      (uniqueDiffOn_Icc zero_lt_one t ht)
  refine
    { toIsProperImmersionFamily := ⟨fun i => (hL.circle_smooth i).comp (hu i).contMDiff,
        fun i t => ?_, fun i t => ?_, fun i t => hL.circle_interior i _,
        fun i => (hL.arc_smooth i).comp (hv i).contMDiffOn (hmaps i), fun i t ht => ?_,
        fun i t ht => ?_, fun i t ht => ?_⟩
      circle_injective := fun i j s t e => ?_
      arc_injective := fun i j s hs t ht e => ?_
      disjoint := fun i j s t ht => hL.disjoint i j _ _ (hmaps j ht) }
  · show L.circle i (u i (t + 1)) = _
    rw [hu1, hL.circle_periodic i]
  · show curveVelocity J (L.circle i ∘ u i) t ≠ 0
    rw [curveVelocity_comp ((hL.circle_smooth i).mdifferentiableAt (by simp))
      ((hu i).differentiable (by simp) t)]
    exact smul_ne_zero (hu' i t).ne' (hL.circle_velocity i _)
  · show mfderivWithin 𝓘(ℝ) J (L.arc i ∘ v i) (Icc 0 1) t (1 : ℝ) ≠ 0
    rw [hvel i t ht]
    exact smul_ne_zero (hv' i t ht).ne' (hL.arc_velocity i _ (hmaps i ht))
  · have h0 : v i t = 0 ↔ t = 0 :=
      ⟨fun e => (hmono i).injOn ht (by simp) (e.trans (hv0 i).symm), fun e => e ▸ hv0 i⟩
    have h1 : v i t = 1 ↔ t = 1 :=
      ⟨fun e => (hmono i).injOn ht (by simp) (e.trans (hv1 i).symm), fun e => e ▸ hv1 i⟩
    rw [hL.arc_boundary i _ (hmaps i ht), h0, h1]
  · have hI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    have hvt : v i t = t := by rcases ht with rfl | rfl; exacts [hv0 i, hv1 i]
    show ¬IsTangentToBoundary J (L.arc i (v i t))
      (mfderivWithin 𝓘(ℝ) J (L.arc i ∘ v i) (Icc 0 1) t (1 : ℝ))
    rw [hvel i t hI]
    exact not_isTangentToBoundary_smul (hv' i t hI).ne'
      (hL.arc_transverse i _ (hvt.symm ▸ ht))
  · obtain ⟨rfl, k, hk⟩ := hL.circle_injective i j _ _ e
    refine ⟨rfl, k, (huM i).injective (hk.trans ?_)⟩
    have hper : Periodic (fun x => u i x - x) 1 := fun x => by simp only [hu1]; ring
    have h : u i (s + k) - (s + k) = u i s - s := by
      simpa only [mul_one] using (hper.int_mul k) s
    linarith
  · obtain ⟨rfl, e'⟩ := hL.arc_injective i j _ (hmaps i hs) _ (hmaps j ht) e
    exact ⟨rfl, (hmono i).injOn hs ht e'⟩

variable [FiniteDimensional ℝ E] [IsManifold J ∞ M] [T2Space M]

/-- An arc that covers the points of another with the same ends in the same order is an increasing
change of parameter of it. -/
lemma exists_arc_reparam (L L' : ProperLink J M c a) (i : Fin a)
    (h : L.arc i '' Icc 0 1 = L'.arc i '' Icc 0 1) (h0 : L.arc i 0 = L'.arc i 0)
    (h1 : L.arc i 1 = L'.arc i 1) :
    ∃ F : ℝ → ℝ, (∀ t ∈ Icc (0 : ℝ) 1, L'.arc i (F t) = L.arc i t) ∧
      ContDiffOn ℝ ∞ F (Icc 0 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, 0 < derivWithin F (Icc 0 1) t) ∧
      F 0 = 0 ∧ F 1 = 1 := by
  set I : Set ℝ := Icc 0 1 with hI
  have hL := L.isProperLinkFamily
  have hL' := L'.isProperLinkFamily
  set γ := L.arc i
  set γ' := L'.arc i
  have hγ : ContMDiffOn 𝓘(ℝ) J ∞ γ I := hL.arc_smooth i
  have hγ' : ContMDiffOn 𝓘(ℝ) J ∞ γ' I := hL'.arc_smooth i
  have : CompactSpace I := isCompact_iff_compactSpace.1 isCompact_Icc
  have hemb : Topology.IsEmbedding (I.domRestrict γ') :=
    ((hγ'.continuousOn.domRestrict).isClosedEmbedding fun s t e =>
      Subtype.ext (hL'.arc_injective i i s s.2 t t.2 e).2).isEmbedding
  have hex : ∀ t : I, ∃ s : I, γ' s = γ t := fun t => by
    obtain ⟨s, hs, e⟩ := h.subset (mem_image_of_mem γ t.2)
    exact ⟨⟨s, hs⟩, e⟩
  choose f hf using hex
  have hfc : Continuous f := hemb.continuous_iff.2 <| by
    rw [show I.domRestrict γ' ∘ f = I.domRestrict γ from funext hf]
    exact hγ.continuousOn.domRestrict
  set F : ℝ → ℝ := IccExtend zero_le_one fun t => (f t : ℝ)
  have hFI : ∀ t : I, F t = f t := fun t => IccExtend_val _ (fun t => (f t : ℝ)) t
  have hFc : Continuous F := (continuous_subtype_val.comp hfc).Icc_extend'
  have hFmem : MapsTo F I I := fun t ht => by rw [hFI ⟨t, ht⟩]; exact (f _).2
  have hFe : ∀ t ∈ I, γ' (F t) = γ t := fun t ht => by rw [hFI ⟨t, ht⟩]; exact hf _
  have hI0 : (0 : ℝ) ∈ I := by simp [hI]
  have hI1 : (1 : ℝ) ∈ I := by simp [hI]
  have hF0 : F 0 = 0 := (hL'.arc_injective i i _ (hFmem hI0) 0 hI0
    ((hFe 0 hI0).trans h0)).2
  have hF1 : F 1 = 1 := (hL'.arc_injective i i _ (hFmem hI1) 1 hI1
    ((hFe 1 hI1).trans h1)).2
  have hinj : InjOn F I := fun s hs t ht e => (hL.arc_injective i i s hs t ht
    ((hFe s hs).symm.trans ((congrArg γ' e).trans (hFe t ht)))).2
  have hmono : StrictMonoOn F I := ContinuousOn.strictMonoOn_of_injOn_Icc zero_le_one
    (by rw [hF0, hF1]; exact zero_le_one) hFc.continuousOn hinj
  have hsm : ContDiffOn ℝ ∞ F I :=
    contDiffOn_of_curve_reparam hγ' (hL'.arc_velocity i) hγ hFc.continuousOn hFmem hFe
  refine ⟨F, hFe, hsm, fun t ht => (hmono.monotoneOn.derivWithin_nonneg).lt_of_ne' fun h => ?_,
    hF0, hF1⟩
  refine hL.arc_velocity i t ht ?_
  have hcongr : EqOn γ (γ' ∘ F) I := fun y hy => (hFe y hy).symm
  rw [mfderivWithin_congr hcongr (hcongr ht)]
  refine (mfderivWithin_curve_reparam ((hγ' _ (hFmem ht)).mdifferentiableWithinAt (by simp))
    (hsm.differentiableOn (by simp) t ht) hFmem (uniqueDiffOn_Icc zero_lt_one t ht)).trans ?_
  rw [h]
  exact zero_smul ℝ _

/-- A circle that covers the points of another, in the same direction at one of them, is an
increasing change of parameter of it. -/
lemma exists_circle_reparam (L L' : ProperLink J M c a) (i : Fin c)
    (h : range (L.circle i) = range (L'.circle i)) {s t : ℝ} (hst : L.circle i s = L'.circle i t)
    (hdir : SameRay ℝ (curveVelocity J (L.circle i) s : E) (curveVelocity J (L'.circle i) t)) :
    ∃ F : ℝ → ℝ, (∀ t, L'.circle i (F t) = L.circle i t) ∧ ContDiff ℝ ∞ F ∧
      (∀ t, 0 < deriv F t) ∧ ∀ t, F (t + 1) = F t + 1 := by
  have hL := L.isProperLinkFamily
  have hL' := L'.isProperLinkFamily
  obtain ⟨F, d, hFe, hF, ⟨rfl, hpos⟩ | ⟨rfl, hneg⟩, hF1⟩ :=
    exists_reparam_of_range_subset (hL.circle_smooth i) (hL'.circle_smooth i)
      (hL.circle_periodic i) (hL'.circle_periodic i) (hL.circle_velocity i)
      (hL'.circle_velocity i) (fun s t e => (hL.circle_injective i i s t e).2)
      (fun s t e => (hL'.circle_injective i i s t e).2) h.subset
  · exact ⟨F, hFe, hF, hpos, hF1⟩
  exfalso
  obtain ⟨-, k, hk⟩ := hL'.circle_injective i i (F s) t ((hFe s).trans hst)
  have hvel : (curveVelocity J (L.circle i) s : E) =
      deriv F s • (curveVelocity J (L'.circle i) (F s) : E) := by
    rw [show L.circle i = L'.circle i ∘ F from funext fun x => (hFe x).symm]
    exact curveVelocity_comp ((hL'.circle_smooth i).mdifferentiableAt (by simp))
      (hF.differentiable (by simp) s)
  have hper : L'.circle i = fun x => L'.circle i (x + k) := funext fun x =>
    (by simpa using ((hL'.circle_periodic i).int_mul k x).symm)
  have hv' : (curveVelocity J (L'.circle i) t : E) = curveVelocity J (L'.circle i) (F s) := by
    have he := curveVelocity_comp (I := J) (γ := L'.circle i) (h := fun x => x + (k : ℝ))
      (t := F s) ((hL'.circle_smooth i).mdifferentiableAt (by simp)) (by fun_prop)
    rw [show L'.circle i ∘ (fun x => x + (k : ℝ)) = L'.circle i from hper.symm,
      deriv_add_const, deriv_id'', one_smul, ← hk] at he
    exact he.symm
  rw [hv', hvel] at hdir
  set v : E := curveVelocity J (L'.circle i) (F s)
  obtain ⟨r, hr, hrv⟩ := hdir.exists_pos_left
    (smul_ne_zero (hneg s).ne (hL'.circle_velocity i (F s))) (hL'.circle_velocity i (F s))
  have := smul_left_injective ℝ (hL'.circle_velocity i (F s) : v ≠ 0)
    (show (r * deriv F s) • v = (1 : ℝ) • v by rw [one_smul, ← smul_smul]; exact hrv)
  nlinarith [hneg s]

/-- Links with the same components, the circles in the same direction and the arcs with the same
ends in the same order, are isotopic. -/
theorem isIsotopic_of_range_eq {L L' : ProperLink J M c a}
    (hc : ∀ i, range (L.circle i) = range (L'.circle i) ∧ ∃ s t, L.circle i s = L'.circle i t ∧
      SameRay ℝ (curveVelocity J (L.circle i) s : E) (curveVelocity J (L'.circle i) t))
    (ha : ∀ i, L.arc i '' Icc 0 1 = L'.arc i '' Icc 0 1 ∧ L.arc i 0 = L'.arc i 0 ∧
      L.arc i 1 = L'.arc i 1) : L.IsIsotopic L' := by
  have hex : ∀ i, ∃ F : ℝ → ℝ, (∀ t, L'.circle i (F t) = L.circle i t) ∧ ContDiff ℝ ∞ F ∧
      (∀ t, 0 < deriv F t) ∧ ∀ t, F (t + 1) = F t + 1 := fun i => by
    obtain ⟨hr, s, t, hst, hdir⟩ := hc i
    exact exists_circle_reparam L L' i hr hst hdir
  choose F hF hFs hF' hF1 using hex
  choose G hG hGs hG' hG0 hG1 using fun i =>
    exists_arc_reparam L L' i (ha i).1 (ha i).2.1 (ha i).2.2
  set σ := Real.smoothTransition
  have hσ : ∀ u, σ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  let f : ℝ → Fin c → ℝ → ℝ := fun u i t => σ u * t + (1 - σ u) * F i t
  let g : ℝ → Fin a → ℝ → ℝ := fun u i t => σ u * t + (1 - σ u) * G i t
  have hmix : ∀ u (x : ℝ), 0 < x → 0 < σ u + (1 - σ u) * x := fun u x hx => by
    rcases eq_or_lt_of_le (hσ u).1 with h | h
    · rw [← h]; simpa using hx
    · exact add_pos_of_pos_of_nonneg h (mul_nonneg (by linarith [(hσ u).2]) hx.le)
  have hfd : ∀ u i t, HasDerivAt (f u i) (σ u + (1 - σ u) * deriv (F i) t) t := fun u i t => by
    simpa [f] using ((hasDerivAt_id' t).const_mul (σ u)).fun_add
      (((hFs i).differentiable (by simp) t).hasDerivAt.const_mul (1 - σ u))
  have hgd : ∀ u i, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (g u i)
      (σ u + (1 - σ u) * derivWithin (G i) (Icc 0 1) t) (Icc 0 1) t := fun u i t ht => by
    simpa [g] using ((hasDerivWithinAt_id t (Icc (0 : ℝ) 1)).const_mul (σ u)).fun_add
      (((hGs i).differentiableOn (by simp) t ht).hasDerivWithinAt.const_mul (1 - σ u))
  have hfam : ∀ u, IsProperLinkFamily J (fun i t => L'.circle i (f u i t))
      (fun i t => L'.arc i (g u i t)) := fun u =>
    L'.isProperLinkFamily_comp (f u) (g u)
      (fun i => (contDiff_const.mul contDiff_id).add (contDiff_const.mul (hFs i)))
      (fun i t => by rw [(hfd u i t).deriv]; exact hmix u _ (hF' i t))
      (fun i t => by simp only [f, hF1]; ring)
      (fun i => ((contDiff_const.mul contDiff_id).contDiffOn).add
        (contDiffOn_const.mul (hGs i)))
      (fun i t ht => by
        rw [(hgd u i t ht).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
        exact hmix u _ (hG' i t ht))
      (fun i => by simp [g, hG0]) (fun i => by simp [g, hG1])
  have hσs : ContDiff ℝ ∞ fun q : ℝ × ℝ => σ q.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hL' := L'.isProperLinkFamily
  refine .rel _ _ ⟨fun i q => L'.circle i (f q.1 i q.2), fun i q => L'.arc i (g q.1 i q.2),
    fun i => (hL'.circle_smooth i).comp ((hσs.mul contDiff_snd).add
      ((contDiff_const.sub hσs).mul ((hFs i).comp contDiff_snd))).contMDiff,
    fun i => ?_, hfam, fun i u => ⟨?_, ?_⟩, fun i t => ⟨?_, ?_⟩, fun i t ht => ⟨?_, ?_⟩⟩
  · refine (hL'.arc_smooth i).comp
      (((hσs.mul contDiff_snd).contDiffOn).add
        (((contDiff_const.sub hσs).contDiffOn).mul ((hGs i).comp contDiff_snd.contDiffOn
          fun q hq => hq.2))).contMDiffOn fun q hq => ?_
    have hGm : G i q.2 ∈ Icc (0 : ℝ) 1 :=
      (strictMonoOn_and_mapsTo_of_derivWithin_pos (hGs i) (hG' i) (hG0 i) (hG1 i)).2 hq.2
    exact (convex_Icc (0 : ℝ) 1) hq.2 hGm (hσ q.1).1 (by linarith [(hσ q.1).2]) (by ring)
  · simp [g, hG0, (ha i).2.1]
  · simp [g, hG1, (ha i).2.2]
  · simp [f, σ, hF]
  · simp [f, σ]
  · simp [g, σ, hG i t ht]
  · simp [g, σ]

/-- Links without circles that cover the same points and whose arcs begin and end at the same
points are isotopic. -/
theorem isIsotopic_of_image_eq {L L' : ProperLink J M 0 a} (h : L.image = L'.image)
    (h0 : ∀ i, L.arc i 0 = L'.arc i 0) (h1 : ∀ i, L.arc i 1 = L'.arc i 1) : L.IsIsotopic L' := by
  have hsub : ∀ {A B : ProperLink J M 0 a}, A.image = B.image →
      (∀ i, A.arc i 0 = B.arc i 0) → ∀ i, A.arc i '' Icc 0 1 ⊆ B.arc i '' Icc 0 1 := by
    intro A B hAB hA0 i
    have hcl : ∀ j, IsClosed (B.arc j '' Icc 0 1) := fun j =>
      (isCompact_Icc.image_of_continuousOn
        (B.isProperLinkFamily.arc_smooth j).continuousOn).isClosed
    have hconn : IsPreconnected (A.arc i '' Icc 0 1) :=
      isPreconnected_Icc.image _ (A.isProperLinkFamily.arc_smooth i).continuousOn
    have hu : A.arc i '' Icc 0 1 ⊆
        B.arc i '' Icc 0 1 ∪ ⋃ j : {j // j ≠ i}, B.arc j '' Icc 0 1 := fun y hy => by
      have hy' : y ∈ B.image := hAB ▸ Or.inr (mem_iUnion.2 ⟨i, hy⟩)
      rcases hy' with hc | ha
      · exact (mem_iUnion.1 hc).choose.elim0
      · obtain ⟨j, hj⟩ := mem_iUnion.1 ha
        by_cases e : j = i
        · exact Or.inl (e ▸ hj)
        · exact Or.inr (mem_iUnion.2 ⟨⟨j, e⟩, hj⟩)
    have hd : A.arc i '' Icc 0 1 ∩
        (B.arc i '' Icc 0 1 ∩ ⋃ j : {j // j ≠ i}, B.arc j '' Icc 0 1) = ∅ := by
      refine eq_empty_of_forall_notMem fun y ⟨_, ⟨s, hs, e⟩, hm⟩ => ?_
      obtain ⟨⟨j, hj⟩, t, ht, e'⟩ := mem_iUnion.1 hm
      exact hj (B.isProperLinkFamily.arc_injective j i t ht s hs (e'.trans e.symm)).1
    refine (isPreconnected_iff_subset_of_disjoint_closed.1 hconn _ _ (hcl i)
      (isClosed_iUnion_of_finite fun j => hcl _) hu hd).resolve_right fun hh => ?_
    obtain ⟨⟨j, hj⟩, t, ht, e⟩ := mem_iUnion.1 (hh ⟨0, by simp, rfl⟩)
    exact hj (B.isProperLinkFamily.arc_injective j i t ht 0 (by simp) (e.trans (hA0 i))).1
  exact isIsotopic_of_range_eq (fun i => i.elim0) fun i =>
    ⟨(hsub h h0 i).antisymm (hsub h.symm (fun i => (h0 i).symm) i), h0 i, h1 i⟩

end Canon.ProperLink
