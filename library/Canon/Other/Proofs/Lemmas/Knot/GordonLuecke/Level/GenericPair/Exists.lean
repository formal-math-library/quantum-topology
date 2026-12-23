import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.GenericPair.Avoidance
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.GenericPair.Compact
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.GenericPair.Nudge

/-!
# A moved pair with generic heights

Over a compact set of pairs of heights, with no tangency near the core, a small move of the dual
sphere supported over a neighbourhood of the set makes the two heights generic.

## Main results

* `Canon.GordonLuecke.SurgeryPair.exists_isGenericOver`
-/

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.GordonLuecke.SurgeryPair

open ThinPosition BirthJet

variable {S : SurgeryPair}

/-- A compact set in an open set has a smooth cutoff supported in the open set. -/
private theorem exists_cutoff {K U : Set SphereThree} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) : ∃ f : SphereThree → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ tsupport f ⊆ U ∧
      K ⊆ interior {x | f x = 1} := by
  obtain ⟨V, hV, hKV, hVU⟩ := normal_exists_closure_subset hK.isClosed hU hKU
  obtain ⟨f, hf0, hf1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) (𝓡 3)
    hV.isClosed_compl hK.isClosed (disjoint_left.2 fun x hx hx' => hx (hKV hx'))
  exact ⟨f, f.contMDiff, (closure_mono fun x (hx : f x ≠ 0) => by_contra fun h =>
      hx (hf0.self_of_nhdsSet x h)).trans hVU,
    fun x hx => mem_interior_iff_mem_nhds.2 (hf1.filter_mono (nhds_le_nhdsSet hx))⟩

/-- For small coefficients the tangencies over the values in a compact piece of the sphere stay
near those of the pair. -/
private theorem eventually_mem_of_critical {W : Set (ℝ × ℝ)} (hW : IsClosed W)
    (hpole : ∀ p ∈ W, p.1 ^ 2 ≠ 1) {ψ : Bool → SphereThree → ℝ}
    (hψ : ∀ b, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (ψ b))
    (hsupp : ∀ b, tsupport (ψ b) ⊆ range (levelPoint b)) {N Q : Set SphereThree} (hN : IsOpen N)
    (hK : S.tangencies ∩ S.heights ⁻¹' W ⊆ N) (hQ : IsCompact Q)
    (hQK : ∀ x ∈ Q, x ∉ coreCircle S.tube) :
    ∀ᶠ c in 𝓝 (0 : Parameters), ∀ x ∈ Q, (x.1 3, (S.map x).1 3 + perturbation ψ c x) ∈ W →
      (∀ b q, levelPoint b q = x → spaceD (S.levelFamily b + chartPerturbation ψ b c) q = 0) →
        x ∈ N := by
  refine hQ.eventually_forall_of_forall_eventually (x₀ := (0 : Parameters)) fun x hx => ?_
  have hoff := S.isReciprocalGluing.isOpen_compl
  by_cases hxN : x ∈ N
  · exact (continuousAt_snd.eventually (hN.eventually_mem hxN)).mono fun z hz _ _ => hz
  by_cases hxW : S.heights x ∈ W
  swap
  · have hc : ContinuousAt (fun z : Parameters × SphereThree =>
        (z.2.1 3, (S.map z.2).1 3 + perturbation ψ z.1 z.2)) (0, x) := by
      have hA := continuous_apply_parameters (fun y => (LinearMap.proj y).comp (perturbation ψ))
        fun c => (contMDiff_perturbation hψ hsupp c).continuous
      have h1 : ContinuousAt (fun z : Parameters × SphereThree => S.heights z.2) (0, x) :=
        ContinuousAt.comp (g := S.heights) (x := ((0 : Parameters), x))
          (S.contMDiffOn_heights.continuousOn.continuousAt (hoff.mem_nhds (hQK x hx)))
          continuousAt_snd
      exact h1.fst.prodMk (h1.snd.add hA.continuousAt)
    refine (hc.eventually (hW.isOpen_compl.eventually_mem
      (show (x.1 3, (S.map x).1 3 + perturbation ψ 0 x) ∈ Wᶜ by
        simpa [heights] using hxW))).mono fun z hz h => absurd h hz
  obtain ⟨b, q, rfl⟩ := exists_mem_range_levelPoint (x := x) (hpole _ hxW)
  have hq : spaceD (S.levelFamily b) q ≠ 0 := fun h =>
    hxN (hK ⟨(levelPoint_mem_tangencies_iff (hQK _ hx)).2 h, hxW⟩)
  have hU := S.isOpen_levelPoint_offCore b
  have hΛ := contDiff_chartPerturbation hψ hsupp b
  obtain ⟨L, hL⟩ : ∃ L : ℝ × ℂ → Parameters →ₗ[ℝ] ℂ →L[ℝ] ℝ,
      ∀ y c, L y c = spaceD (chartPerturbation ψ b c) y := ⟨fun y =>
    { toFun := fun c => spaceD (chartPerturbation ψ b c) y
      map_add' := fun c c' => by
        rw [map_add, spaceD_add ((hΛ c).differentiable (by simp) y)
          ((hΛ c').differentiable (by simp) y)]
      map_smul' := fun a c => by
        rw [map_smul, RingHom.id_apply, spaceD_smul a ((hΛ c).differentiable (by simp) y)] },
    fun _ _ => rfl⟩
  have hA : Continuous fun z : Parameters × (ℝ × ℂ) => L z.2 z.1 :=
    continuous_apply_parameters L fun c => (continuousOn_univ.1
      (contDiffOn_spaceD isOpen_univ (hΛ c).contDiffOn).continuousOn).congr fun y => (hL y c).symm
  have h0 : ContinuousAt (fun z : Parameters × (ℝ × ℂ) => spaceD (S.levelFamily b) z.2) (0, q) :=
    ContinuousAt.comp (g := spaceD (S.levelFamily b)) (x := ((0 : Parameters), q))
      ((contDiffOn_spaceD hU (S.contDiffOn_levelFamily b)).continuousOn.continuousAt
        (hU.mem_nhds (hQK _ hx))) continuousAt_snd
  have hc : ContinuousAt (fun z : Parameters × (ℝ × ℂ) =>
      spaceD (S.levelFamily b) z.2 + L z.2 z.1) (0, q) := h0.add hA.continuousAt
  rw [show ((0 : Parameters), levelPoint b q) = Prod.map id (levelPoint b) ((0 : Parameters), q)
      from rfl, ← (IsOpenEmbedding.id.prodMap (isOpenEmbedding_levelPoint b)).map_nhds_eq,
    eventually_map]
  filter_upwards [hc.eventually_ne (y := 0) (by simpa using hq),
    continuousAt_snd.eventually (hU.eventually_mem (hQK _ hx))] with z hz hzU _ hcrit
  refine absurd ?_ hz
  refine Eq.trans ?_ (hcrit b z.2 rfl)
  show _ = spaceD (S.levelFamily b + chartPerturbation ψ b z.1) z.2
  rw [spaceD_add (differentiableAt_of_mem hU (S.contDiffOn_levelFamily b) hzU)
    ((hΛ z.1).differentiable (by simp) z.2), hL]

/-- Over a compact set of pairs of heights other than the poles', with no tangency within a radius,
some small move of the dual sphere makes the two heights generic; it fixes the tube of that radius
about the dual knot and moves no point as far as a given distance. -/
theorem exists_isGenericOver {W : Set (ℝ × ℝ)} (hW : IsCompact W)
    (hpole : ∀ p ∈ W, p.1 ^ 2 ≠ 1 ∧ p.2 ^ 2 ≠ 1) {r : ℝ} (hr : 0 < r)
    (htube : ∀ z w, w ≠ 0 → ‖w‖ ≤ r → S.heights (S.tube (z, w)) ∈ W →
      S.tube (z, w) ∉ S.tangencies) {ε : ℝ} (hε : 0 < ε) :
    ∃ (D : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree)
      (hD : IsOrientationPreserving (ManifoldOrientation.sphere 3)
        (ManifoldOrientation.sphere 3) D)
      (hK : D '' S.dual.1.sphereImage = S.dual.1.sphereImage),
      (∀ z w, ‖w‖ ≤ r → D (S.dualTube (z, w)) = S.dualTube (z, w)) ∧
      (∀ p, dist (D p) p < ε) ∧ (S.moveDual D S.dual hD hK).IsGenericOver W := by
  have hoff := S.isReciprocalGluing.isOpen_compl
  have htc : Continuous S.tube := S.seifert.1.isOpenEmbedding.continuous
  set K₀ := S.tangencies ∩ S.heights ⁻¹' W
  have hK₀ : IsCompact K₀ :=
    isCompact_tangencies_inter hW.isClosed (fun p hp => (hpole p hp).1) hr htube
  -- the region open to perturbation
  set Tr := S.tube '' (univ ×ˢ closedBall (0 : ℂ) r)
  have hTr : IsClosed Tr :=
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image htc).isClosed
  set O := ((coreCircle S.tube)ᶜ ∩ S.heights ⁻¹' {p | p.2 ^ 2 ≠ 1}) \ Tr
  have hO : IsOpen O :=
    (S.contMDiffOn_heights.continuousOn.isOpen_inter_preimage hoff
      (isOpen_ne_fun (continuous_snd.pow 2) continuous_const)).sdiff hTr
  have hKO : K₀ ⊆ O := fun x hx => by
    refine ⟨⟨hx.1.1, (hpole _ hx.2).2⟩, ?_⟩
    rintro ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩
    rcases eq_or_ne w 0 with rfl | h0
    · exact hx.1.1 ⟨z, rfl⟩
    · exact htube z w h0 (mem_closedBall_zero_iff.1 hw) hx.2 hx.1
  obtain ⟨K₁, K₂, hK₁, hK₂, hK₁O, hK₂O, hKeq⟩ := hK₀.binary_compact_cover
    ((isOpenEmbedding_levelPoint false).isOpen_range.inter hO)
    ((isOpenEmbedding_levelPoint true).isOpen_range.inter hO) fun x hx => by
      obtain ⟨b, hb⟩ := exists_mem_range_levelPoint (hpole _ hx.2).1
      cases b
      exacts [.inl ⟨hb, hKO hx⟩, .inr ⟨hb, hKO hx⟩]
  obtain ⟨f₁, hf₁, hf₁O, hf₁K⟩ := exists_cutoff hK₁
    ((isOpenEmbedding_levelPoint false).isOpen_range.inter hO) hK₁O
  obtain ⟨f₂, hf₂, hf₂O, hf₂K⟩ := exists_cutoff hK₂
    ((isOpenEmbedding_levelPoint true).isOpen_range.inter hO) hK₂O
  set ψ : Bool → SphereThree → ℝ := fun b => bif b then f₂ else f₁
  have hψ : ∀ b, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (ψ b) := fun b => by cases b <;> assumption
  have hψO : ∀ b, tsupport (ψ b) ⊆ range (levelPoint b) ∩ O := fun b => by cases b <;> assumption
  have hsupp : ∀ b, tsupport (ψ b) ⊆ range (levelPoint b) := fun b x hx => (hψO b hx).1
  set N := ⋃ b, interior {x | ψ b x = 1}
  have hKN : K₀ ⊆ N := fun x hx => mem_iUnion.2 <| by
    rw [hKeq] at hx
    rcases hx with h | h
    exacts [⟨false, hf₁K h⟩, ⟨true, hf₂K h⟩]
  have h1tsupport : ∀ b x, x ∈ interior {x | ψ b x = 1} → x ∈ tsupport (ψ b) := fun b x hx =>
    subset_tsupport _ (by simp [show ψ b x = 1 from interior_subset (s := {x | ψ b x = 1}) hx])
  have hcut : ∀ b q, q ∈ cutoffDomain ψ b → levelPoint b q ∉ coreCircle S.tube := fun b q hq =>
    (hψO b (h1tsupport b _ hq)).2.1.1
  set Q := (S.tube '' (univ ×ˢ ball (0 : ℂ) r))ᶜ
  have hQ : IsCompact Q := (S.seifert.1.isOpenEmbedding.isOpenMap _
    (isOpen_univ.prod isOpen_ball)).isClosed_compl.isCompact
  have hQK : ∀ x ∈ Q, x ∉ coreCircle S.tube := fun x hx ⟨z, hz⟩ =>
    hx ⟨(z, 0), ⟨trivial, mem_ball_self hr⟩, hz⟩
  -- choose the coefficients
  obtain ⟨O', hO'sub, hO', hO'0⟩ := _root_.eventually_nhds_iff.1 ((eventually_exists_move hψ hsupp
    (fun b x hx => ⟨(hψO b hx).2.1.1, (hψO b hx).2.1.2⟩) hε).and
    (eventually_mem_of_critical (S := S) hW.isClosed
      (fun p hp => (hpole p hp).1) hψ hsupp (isOpen_iUnion fun _ => isOpen_interior) hKN hQ hQK))
  obtain ⟨c, hcO, hgen₁, hgen₂, hgen₃⟩ := (dense_setOf_generic hψ hsupp
    (B := fun b => S.levelFamily b)
    fun b => (S.contDiffOn_levelFamily b).mono fun q hq => hcut b q hq).inter_open_nonempty O' hO'
      ⟨0, hO'0⟩
  obtain ⟨⟨D, hD, hfix, hDout, hDε, hDG⟩, hnear⟩ := hO'sub c hcO
  have hzero : ∀ z : Circle, ∀ w : ℂ, ‖w‖ ≤ r →
      S.tube (z, w) ∉ tsupport (ψ false) ∧ S.tube (z, w) ∉ tsupport (ψ true) := fun z w hw =>
    ⟨fun h => (hψO _ h).2.2 ⟨(z, w), ⟨trivial, mem_closedBall_zero_iff.2 hw⟩, rfl⟩,
      fun h => (hψO _ h).2.2 ⟨(z, w), ⟨trivial, mem_closedBall_zero_iff.2 hw⟩, rfl⟩⟩
  have hK : D '' S.dual.1.sphereImage = S.dual.1.sphereImage := by
    rw [← S.coreCircle_dualTube, hfix.image_eq, image_id]
  refine ⟨D, hD, hK, fun z w hw => ?_, hDε, ?_⟩
  · refine hDout _ fun ⟨x, hx, he⟩ => ?_
    obtain ⟨b, hb⟩ := mem_iUnion.1 hx
    rcases eq_or_ne w 0 with rfl | h0
    · exact S.image_map.subset (mem_image_of_mem _ (hψO b hb).2.1.1) ⟨z, he.symm⟩
    obtain ⟨v, hv⟩ : ∃ v, v * Circle.exp w.arg ^ (-S.framing) = z :=
      ⟨z / Circle.exp w.arg ^ (-S.framing), div_mul_cancel _ _⟩
    have hn : S.tube (v, w) ∉ coreCircle S.tube := fun ⟨u, hu⟩ =>
      h0 (congrArg Prod.snd (S.seifert.1.isOpenEmbedding.injective hu)).symm
    have := S.injOn_map (hψO b hb).2.1.1 hn (he.trans (by rw [S.map_tube v w h0, hv]))
    obtain ⟨hf, ht⟩ := hzero v w hw
    cases b
    exacts [hf (this ▸ hb), ht (this ▸ hb)]
  set S' := S.moveDual D S.dual hD hK
  have hG : ∀ b q, levelPoint b q ∉ coreCircle S.tube →
      S'.levelFamily b q = (S.levelFamily b + chartPerturbation ψ b c) q := fun b q hq => hDG _ hq
  have hGev : ∀ b q, levelPoint b q ∉ coreCircle S.tube →
      S'.levelFamily b =ᶠ[𝓝 q] S.levelFamily b + chartPerturbation ψ b c := fun b q hq =>
    ((S.isOpen_levelPoint_offCore b).eventually_mem hq).mono fun y hy => hG b y hy
  have hcrit : ∀ x ∈ S'.tangencies, ∀ b q, levelPoint b q = x →
      spaceD (S.levelFamily b + chartPerturbation ψ b c) q = 0 := by
    rintro x hx b q rfl
    rw [← (eventuallyEq_spaceD (hGev b q hx.1)).self_of_nhds]
    exact (levelPoint_mem_tangencies_iff (S := S') hx.1).1 hx
  have hheights : ∀ x ∉ coreCircle S.tube,
      S'.heights x = (x.1 3, (S.map x).1 3 + perturbation ψ c x) := fun x hx =>
    Prod.ext rfl (hDG x hx)
  have htube' : ∀ z w, w ≠ 0 → ‖w‖ ≤ r → S'.heights (S.tube (z, w)) ∈ W →
      S.tube (z, w) ∉ S'.tangencies := by
    intro z w h0 hw hh ht
    have hev : S'.heights =ᶠ[𝓝 (S.tube (z, w))] S.heights := by
      filter_upwards [hoff.mem_nhds ht.1,
        (isClosed_tsupport (ψ false)).isOpen_compl.mem_nhds (hzero z w hw).1,
        (isClosed_tsupport (ψ true)).isOpen_compl.mem_nhds (hzero z w hw).2] with y hy h₁ h₂
      rw [hheights y hy, perturbation_eq_zero fun b => ?_, add_zero]
      · rfl
      · cases b
        exacts [image_eq_zero_of_notMem_tsupport h₁, image_eq_zero_of_notMem_tsupport h₂]
    refine htube z w h0 hw (hev.self_of_nhds ▸ hh) ⟨ht.1, ?_⟩
    rw [← hev.mfderiv_eq]
    exact ht.2
  have hchart : ∀ x ∈ S'.tangencies, S'.heights x ∈ W →
      ∃ b q, levelPoint b q = x ∧ q ∈ cutoffDomain ψ b := by
    intro x hx hxW
    have hxQ : x ∈ Q := fun ⟨⟨z, w⟩, ⟨_, hw⟩, he⟩ => by
      subst he
      rcases eq_or_ne w 0 with rfl | h0
      · exact hx.1 ⟨z, rfl⟩
      · exact htube' z w h0 (mem_ball_zero_iff.1 hw).le hxW hx
    obtain ⟨b, hb⟩ := mem_iUnion.1 (hnear x hxQ (hheights x hx.1 ▸ hxW) (hcrit x hx))
    obtain ⟨q, rfl⟩ := hsupp b (h1tsupport b x hb)
    exact ⟨b, q, rfl, hb⟩
  -- two points over one pair have one time
  have htime : ∀ {b b' : Bool} {q q' : ℝ × ℂ},
      S'.heights (levelPoint b q) = S'.heights (levelPoint b' q') →
      q' = (q.1, q'.2) ∧ S'.levelFamily b q = S'.levelFamily b' q' := fun {b b' q q'} h => by
    rw [heights_levelPoint, heights_levelPoint, Prod.mk.injEq] at h
    exact ⟨Prod.ext (strictMono_levelHeight.injective h.1).symm rfl, h.2⟩
  refine ⟨?_, fun x hx hxW => ?_, fun x hx y hy z hz hxW hxy hyz => ?_⟩
  · exact isCompact_tangencies_inter (S := S') hW.isClosed (fun p hp => (hpole p hp).1) hr htube'
  · obtain ⟨b, q, rfl, hq⟩ := hchart x hx hxW
    refine ⟨b, q, rfl, fun h => hgen₁ b q hq ((isBadJet_congr (hGev b q hx.1)).1 h),
      fun v hv y hy hyx => by_contra fun hne => ?_⟩
    obtain ⟨b', q', rfl, hq'⟩ := hchart y hy (hyx ▸ hxW)
    obtain ⟨he, hval⟩ := htime hyx.symm
    rw [hG b q hx.1, hG b' q' hy.1] at hval
    rw [he] at hq' hne hval
    refine hgen₂ b b' q.1 q.2 q'.2 hq hq' (Ne.symm hne) v
      ((isDegenerateJet_congr (hGev b q hx.1)).1 hv) ?_ hval
    rw [← he]
    exact hcrit _ hy b' q' rfl
  · obtain ⟨b, q, rfl, hq⟩ := hchart x hx hxW
    obtain ⟨b', q', rfl, hq'⟩ := hchart y hy (hxy ▸ hxW)
    obtain ⟨b'', q'', rfl, hq''⟩ := hchart z hz (hyz ▸ hxy ▸ hxW)
    by_contra! hne
    obtain ⟨he, hval⟩ := htime hxy
    obtain ⟨he', hval'⟩ := htime hyz
    have he'' : q'' = (q.1, q''.2) := by rw [he', congrArg Prod.fst he]
    rw [hG b q hx.1, hG b' q' hy.1] at hval
    rw [hG b' q' hy.1, hG b'' q'' hz.1] at hval'
    have c₁ := hcrit _ hx b q rfl
    have c₂ := hcrit _ hy b' q' rfl
    have c₃ := hcrit _ hz b'' q'' rfl
    rw [he] at hq' hne hval hval' c₂
    rw [he''] at hq'' hne hval' c₃
    exact hgen₃ b b' b'' q.1 q.2 q'.2 q''.2 hq hq' hq'' hne.1 hne.2.1 hne.2.2 c₁ c₂ c₃ hval hval'

end Canon.GordonLuecke.SurgeryPair

end
