/-
Homeomorphisms fixed on the boundary of a single cell are isotopic to the identity.
-/
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.ExtendFrom

/-!
# The Alexander trick in a cell

Let a space be a closed disc with points of the rim identified, the characteristic map being
injective near each point of the rim and some point of the rim being identified with no other.  A
homeomorphism fixing the image of the rim lifts to the disc as one fixed on the rim, so shrinking
it towards the centre is an isotopy from the identity.

## Main results

* `ShortProofs.TuraevViroExtended.exists_isotopy_of_cell`
-/

open Set Filter Topology Metric Function
open scoped unitInterval

noncomputable section

namespace ShortProofs.TuraevViroExtended

/-- **The Alexander trick in a cell.**  A bijective continuous map of a space with one open cell
that fixes the image of the rim is the end of an isotopy from the identity which fixes it too. -/
theorem exists_isotopy_of_cell {X : Type*} [TopologicalSpace X] [T2Space X] {χ : ℂ → X}
    (hχ : ContinuousOn χ (closedBall 0 1)) (hsurj : χ '' closedBall 0 1 = univ)
    (hinj : InjOn χ (ball 0 1)) (hrim : Disjoint (χ '' ball 0 1) (χ '' sphere 0 1))
    (hloc : ∀ b ∈ sphere (0 : ℂ) 1, ∃ U ∈ 𝓝 b, InjOn χ (U ∩ sphere 0 1))
    (hone : ∃ b ∈ sphere (0 : ℂ) 1, ∀ b' ∈ sphere (0 : ℂ) 1, χ b' = χ b → b' = b)
    (g : X → X) (hg : Continuous g) (hgb : Bijective g)
    (hfix : ∀ b ∈ sphere (0 : ℂ) 1, g (χ b) = χ b) :
    ∃ G : I → X → X, Continuous (fun q : I × X => G q.1 q.2) ∧ (∀ t, Bijective (G t)) ∧
      (∀ x, G 0 x = x) ∧ (∀ x, G 1 x = g x) ∧ ∀ t, ∀ b ∈ sphere (0 : ℂ) 1, G t (χ b) = χ b := by
  set B := closedBall (0 : ℂ) 1
  set D := ball (0 : ℂ) 1
  set S := sphere (0 : ℂ) 1
  have hcases : ∀ z ∈ B, z ∈ D ∨ z ∈ S := fun z hz =>
    (show B = D ∪ S from ball_union_sphere.symm).subset hz
  have hDB : D ⊆ B := ball_subset_closedBall
  have hSB : S ⊆ B := sphere_subset_closedBall
  have hsep : ∀ z ∈ D, ∀ b ∈ S, χ z ≠ χ b := fun z hz b hb h =>
    disjoint_left.1 hrim ⟨z, hz, h⟩ ⟨b, hb, rfl⟩
  have hmem : ∀ x, ∃ z ∈ B, χ z = x := fun x => hsurj.symm.subset (mem_univ x)
  choose sec hsec hχsec using hmem
  -- the lift over the open disc
  let ψ : ℂ → ℂ := fun z => sec (g (χ z))
  have hψD : ∀ z ∈ D, ψ z ∈ D := fun z hz => (hcases _ (hsec _)).resolve_right fun hS => by
    have h := hfix _ hS
    rw [hχsec, ← hχsec (g (χ z))] at h
    exact hsep z hz (ψ z) hS (hgb.1 ((hχsec (g (χ z))).symm.trans (hfix _ hS).symm))
  have hnear : ∀ b ∈ B, ∀ V, IsOpen V → (∀ w ∈ B, χ w = g (χ b) → w ∈ V) →
      ∀ᶠ z in 𝓝[D] b, ψ z ∈ V := fun b hb V hV hbV => by
    have hcl : IsClosed (χ '' (B \ V)) :=
      (((isCompact_closedBall 0 1).diff hV).image_of_continuousOn (hχ.mono sdiff_subset)).isClosed
    have hev : ∀ᶠ z in 𝓝[D] b, g (χ z) ∈ (χ '' (B \ V))ᶜ :=
      ((hg.continuousAt.comp_continuousWithinAt (hχ b hb)).mono hDB).eventually
        (hcl.isOpen_compl.mem_nhds fun ⟨w, hw, he⟩ => hw.2 (hbV w hw.1 he))
    filter_upwards [hev] with z hz
    exact by_contra fun h => hz ⟨_, ⟨hsec _, h⟩, hχsec _⟩
  have hlim : ∀ b ∈ B, ∃ c, Tendsto ψ (𝓝[D] b) (𝓝 c) := fun b hb => by
    rcases hcases b hb with hbD | hbS
    · refine ⟨ψ b, tendsto_nhds.2 fun V hV hbV => hnear b hb V hV fun w hw he => ?_⟩
      rcases hcases w hw with hwD | hwS
      · rwa [hinj hwD (hψD b hbD) (he.trans (hχsec _).symm)]
      · exact absurd ((hχsec (g (χ b))).trans he.symm) (hsep _ (hψD b hbD) w hwS)
    -- at the rim the fibre is finite and the image of a small half disc is connected
    set Fb : Set ℂ := {w | w ∈ S ∧ χ w = χ b}
    have hfib : ∀ w ∈ B, χ w = g (χ b) → w ∈ Fb := fun w hw he => by
      rw [hfix b hbS] at he
      exact ⟨(hcases w hw).resolve_left fun hwD => hsep w hwD b hbS he, he⟩
    have hFc : IsCompact Fb := (isCompact_sphere 0 1).of_isClosed_subset
      ((hχ.mono hSB).preimage_isClosed_of_isClosed isClosed_sphere isClosed_singleton)
      fun _ h => h.1
    have hFfin : Fb.Finite := hFc.finite <| isDiscrete_iff_forall_mem_exists_isOpen.2 fun w hw => by
      obtain ⟨U, hU, hUi⟩ := hloc w hw.1
      obtain ⟨O, hOU, hO, hwO⟩ := _root_.mem_nhds_iff.1 hU
      exact ⟨O, hO, eq_singleton_iff_unique_mem.2 ⟨⟨hwO, hw⟩, fun v hv =>
        hUi ⟨hOU hv.1, hv.2.1⟩ ⟨hOU hwO, hw.1⟩ (hv.2.2.trans hw.2.symm)⟩⟩
    obtain ⟨V, hV, hVd⟩ := hFfin.t2_separation
    have hVu : IsOpen (⋃ w ∈ Fb, V w) := isOpen_biUnion fun w _ => (hV w).2
    obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhdsWithin_iff.1 (hnear b hb _ hVu
      fun w hw he => mem_biUnion (hfib w hw he) (hV w).1)
    have hconn : IsPreconnected (ψ '' (ball b δ ∩ D)) :=
      ((convex_ball b δ).inter (convex_ball 0 1)).isPreconnected.image _ fun z hz => by
        refine ContinuousWithinAt.mono (show Tendsto ψ (𝓝[D] z) (𝓝 (ψ z)) from ?_) inter_subset_right
        refine tendsto_nhds.2 fun W hW hzW => hnear z (hDB hz.2) W hW fun w hw he => ?_
        rcases hcases w hw with hwD | hwS
        · rwa [hinj hwD (hψD z hz.2) (he.trans (hχsec _).symm)]
        · exact absurd ((hχsec (g (χ z))).trans he.symm) (hsep _ (hψD z hz.2) w hwS)
    have hne : (ψ '' (ball b δ ∩ D)).Nonempty := by
      have h : b ∈ closure D := by rw [closure_ball 0 one_ne_zero]; exact hb
      exact (mem_closure_iff.1 h _ isOpen_ball (mem_ball_self hδ)).image ψ
    obtain ⟨_, z₀, hz₀, rfl⟩ := id hne
    obtain ⟨c, hc, hz₀c⟩ := mem_iUnion₂.1 (hδV hz₀)
    refine ⟨c, tendsto_nhds.2 fun W hW hcW => ?_⟩
    have hsub : ψ '' (ball b δ ∩ D) ⊆ V c := by
      refine hconn.subset_left_of_subset_union (hV c).2
        (isOpen_biUnion (s := Fb \ {c}) fun w _ => (hV w).2) ?_ ?_ ⟨_, mem_image_of_mem ψ hz₀, hz₀c⟩
      · exact disjoint_iUnion₂_right.2 fun w hw => hVd hc hw.1 (Ne.symm hw.2)
      · rintro _ ⟨z, hz, rfl⟩
        obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 (hδV hz)
        by_cases e : w = c
        · exact Or.inl (e ▸ hzw)
        · exact Or.inr (mem_biUnion (x := w) ⟨hw, e⟩ hzw)
    filter_upwards [hnear b hb (W ∪ ⋃ w ∈ Fb \ {c}, V w)
      (hW.union (isOpen_biUnion fun w _ => (hV w).2)) (fun w hw he => by
        by_cases e : w = c
        · exact Or.inl (e ▸ hcW)
        · exact Or.inr (mem_biUnion (x := w) ⟨hfib w hw he, e⟩ (hV w).1)),
      inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds b hδ)) self_mem_nhdsWithin]
      with z hz hzb
    refine hz.resolve_right fun h => ?_
    obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 h
    exact disjoint_left.1 (hVd hw.1 hc hw.2) hzw (hsub (mem_image_of_mem ψ hzb))
  -- it extends to the rim by the identity
  let ψ' := extendFrom D ψ
  have hclD : closure D = B := closure_ball 0 one_ne_zero
  have hψ'c : ContinuousOn ψ' B := continuousOn_extendFrom hclD.symm.subset hlim
  have hψ'D : ∀ z ∈ D, ψ' z = ψ z := fun z hz => by
    obtain ⟨c, hc⟩ := hlim z (hDB hz)
    have h := tendsto_pure_nhds ψ z
    have he : ψ z = c := tendsto_nhds_unique h (hc.mono_left (pure_le_nhdsWithin hz))
    exact (extendFrom_eq (subset_closure hz) hc).trans he.symm
  have hψ'B : ∀ z ∈ B, ψ' z ∈ B := fun z hz => by
    obtain ⟨c, hc⟩ := hlim z hz
    rw [show ψ' z = c from extendFrom_eq (hclD.symm.subset hz) hc]
    have : NeBot (𝓝[D] z) := mem_closure_iff_nhdsWithin_neBot.1 (hclD.symm.subset hz)
    exact isClosed_closedBall.mem_of_tendsto hc (Eventually.of_forall fun _ => hsec _)
  have hψ'χ : EqOn (χ ∘ ψ') (g ∘ χ) B :=
    EqOn.of_subset_closure (fun z hz => by simp only [comp_apply, hψ'D z hz, ψ, hχsec])
      (hχ.comp hψ'c hψ'B) (hg.comp_continuousOn hχ) hDB hclD.symm.subset
  have hψ'S : ∀ b ∈ S, ψ' b ∈ S ∧ χ (ψ' b) = χ b := fun b hb => by
    have h : χ (ψ' b) = χ b := (hψ'χ (hSB hb)).trans (hfix b hb)
    exact ⟨(hcases _ (hψ'B b (hSB hb))).resolve_left fun hD => hsep _ hD b hb h, h⟩
  have hψ'id : ∀ b ∈ S, ψ' b = b := by
    have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1
      (isConnected_sphere (by simp [Complex.rank_real_complex]) 0 zero_le_one).isPreconnected
    let P : Set S := {b | ψ' b = b}
    have hc : Continuous fun b : S => ψ' b := (hψ'c.mono hSB).domRestrict
    have hP : IsClopen P := by
      refine ⟨isClosed_eq hc continuous_subtype_val, isOpen_iff_mem_nhds.2 fun b hb => ?_⟩
      obtain ⟨U, hU, hUi⟩ := hloc b b.2
      filter_upwards [hc.continuousAt.preimage_mem_nhds (show U ∈ 𝓝 (ψ' b) by rwa [hb]),
        continuous_subtype_val.continuousAt.preimage_mem_nhds hU] with b' h₁ h₂
      exact hUi ⟨h₁, (hψ'S b' b'.2).1⟩ ⟨h₂, b'.2⟩ (hψ'S b' b'.2).2
    obtain ⟨b₀, hb₀, hb₁⟩ := hone
    have hu := hP.eq_univ ⟨⟨b₀, hb₀⟩, hb₁ _ (hψ'S b₀ hb₀).1 (hψ'S b₀ hb₀).2⟩
    exact fun b hb => hu.symm.subset (mem_univ (⟨b, hb⟩ : S))
  -- as a map of the plane, and shrunk towards the centre
  classical
  let Ψ : ℂ → ℂ := B.piecewise ψ' id
  have hΨc : Continuous Ψ := by
    refine continuous_piecewise (fun z hz => ?_) (by rwa [isClosed_closedBall.closure_eq])
      continuousOn_id
    rw [frontier_closedBall (0 : ℂ) one_ne_zero] at hz
    exact hψ'id z hz
  have hΨo : ∀ z ∉ D, Ψ z = z := fun z hz => by
    by_cases hB : z ∈ B
    · rw [show Ψ z = ψ' z from piecewise_eq_of_mem _ _ _ hB]
      exact hψ'id z ((hcases z hB).resolve_left hz)
    · exact piecewise_eq_of_notMem _ _ _ hB
  have hΨψ : ∀ z ∈ D, Ψ z = ψ z := fun z hz =>
    (piecewise_eq_of_mem _ _ _ (hDB hz)).trans (hψ'D z hz)
  have hΨD : ∀ z, Ψ z ∈ D ↔ z ∈ D := fun z =>
    ⟨fun h => by_contra fun hz => hz (hΨo z hz ▸ h), fun hz => hΨψ z hz ▸ hψD z hz⟩
  have hΨb : Bijective Ψ := by
    refine ⟨fun z z' h => ?_, fun w => ?_⟩
    · by_cases hz : z ∈ D
      · have hz' : z' ∈ D := (hΨD z').1 (h ▸ (hΨD z).2 hz)
        rw [hΨψ z hz, hΨψ z' hz'] at h
        exact hinj hz hz' (hgb.1 ((hχsec _).symm.trans ((congrArg χ h).trans (hχsec _))))
      · have hz' : z' ∉ D := fun h' => hz ((hΨD z).1 (h.symm ▸ (hΨD z').2 h'))
        rwa [hΨo z hz, hΨo z' hz'] at h
    · by_cases hw : w ∈ D
      · obtain ⟨x, hx⟩ := hgb.2 (χ w)
        have hsD : sec x ∈ D := (hcases _ (hsec x)).resolve_right fun hS => by
          have h := hfix _ hS
          rw [hχsec, hx] at h
          exact hsep w hw _ hS (h.trans (hχsec x).symm)
        refine ⟨sec x, (hΨψ _ hsD).trans (hinj (hψD _ hsD) hw ?_)⟩
        rw [hχsec, hχsec, hx]
      · exact ⟨w, hΨo w hw⟩
  let Ω : I → ℂ → ℂ := fun t z => if (t : ℝ) = 0 then z else (t : ℝ) • Ψ ((t : ℝ)⁻¹ • z)
  have hsmall : ∀ (t : I) (z : ℂ), (t : ℝ) ≠ 0 → ((t : ℝ)⁻¹ • z ∈ D ↔ ‖z‖ < t) := fun t z ht => by
    have h0 : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 (Ne.symm ht)
    rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg h0.le, inv_mul_lt_iff₀ h0,
      mul_one]
  have hΩo : ∀ (t : I) (z : ℂ), (t : ℝ) ≤ ‖z‖ → Ω t z = z := fun t z h => by
    by_cases ht : (t : ℝ) = 0
    · exact if_pos ht
    · simp only [Ω, if_neg ht]
      rw [hΨo _ fun hD => ((hsmall t z ht).1 hD).not_ge h, smul_inv_smul₀ ht]
  have hΩi : ∀ (t : I) (z : ℂ), ‖z‖ < (t : ℝ) → ‖Ω t z‖ < t := fun t z h => by
    have h0 : (0 : ℝ) < t := lt_of_le_of_lt (norm_nonneg z) h
    simp only [Ω, if_neg h0.ne']
    have hD := mem_ball_zero_iff.1 ((hΨD _).2 ((hsmall t z h0.ne').2 h))
    rw [norm_smul, Real.norm_of_nonneg h0.le]
    exact mul_lt_of_lt_one_right h0 hD
  have hΩc : Continuous fun q : I × ℂ => Ω q.1 q.2 := continuous_iff_continuousAt.2 fun q => by
    by_cases ht : (q.1 : ℝ) = 0
    · have hq : Ω q.1 q.2 = q.2 := if_pos ht
      have hd : ∀ r : I × ℂ, dist (Ω r.1 r.2) r.2 ≤ 2 * (r.1 : ℝ) := fun r => by
        rcases le_or_gt (r.1 : ℝ) ‖r.2‖ with h | h
        · rw [hΩo _ _ h, dist_self]
          linarith [r.1.2.1]
        · rw [dist_eq_norm]
          linarith [norm_sub_le (Ω r.1 r.2) r.2, hΩi _ _ h]
      rw [ContinuousAt, hq, tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ => dist_nonneg) (fun r => (dist_triangle _ r.2 q.2).trans
        (add_le_add (hd r) le_rfl)) ?_
      have hc : Continuous fun r : I × ℂ => 2 * (r.1 : ℝ) + dist r.2 q.2 :=
        (continuous_const.mul (continuous_subtype_val.comp continuous_fst)).add
          (continuous_snd.dist continuous_const)
      simpa [ht] using hc.tendsto q
    · have hc : ContinuousAt (fun r : I × ℂ => (r.1 : ℝ) • Ψ ((r.1 : ℝ)⁻¹ • r.2)) q := by
        have h₁ : ContinuousAt (fun r : I × ℂ => (r.1 : ℝ)) q :=
          (continuous_subtype_val.comp continuous_fst).continuousAt
        exact h₁.smul (hΨc.continuousAt.comp' ((h₁.inv₀ ht).smul continuous_snd.continuousAt))
      refine hc.congr ?_
      filter_upwards [(isOpen_ne_fun (continuous_subtype_val.comp continuous_fst)
        continuous_const).mem_nhds ht] with r hr
      exact (if_neg hr).symm
  have hΩb : ∀ t, Bijective (Ω t) := fun t => by
    by_cases ht : (t : ℝ) = 0
    · simp only [Ω, if_pos ht]
      exact bijective_id
    · simp only [Ω, if_neg ht]
      exact ((MulAction.bijective₀ ht).comp hΨb).comp (MulAction.bijective₀ (inv_ne_zero ht))
  have hΩS : ∀ t, ∀ z ∈ S, Ω t z = z := fun t z hz => hΩo t z (by
    rw [mem_sphere_zero_iff_norm.1 hz]; exact t.2.2)
  have hΩD : ∀ t z, z ∈ D → Ω t z ∈ D := fun t z hz => by
    rcases le_or_gt (t : ℝ) ‖z‖ with h | h
    · rwa [hΩo t z h]
    · exact mem_ball_zero_iff.2 ((hΩi t z h).trans_le t.2.2)
  have hΩB : ∀ t z, z ∈ B → Ω t z ∈ B := fun t z hz =>
    (hcases z hz).elim (fun h => hDB (hΩD t z h)) fun h => (hΩS t z h).symm ▸ hz
  -- down in the space
  let G : I → X → X := fun t x => χ (Ω t (sec x))
  have heq : ∀ z ∈ B, ∀ z' ∈ B, χ z = χ z' → z = z' ∨ z ∈ S ∧ z' ∈ S := fun z hz z' hz' h => by
    rcases hcases z hz with hD | hS <;> rcases hcases z' hz' with hD' | hS'
    · exact Or.inl (hinj hD hD' h)
    · exact absurd h (hsep z hD z' hS')
    · exact absurd h.symm (hsep z' hD' z hS)
    · exact Or.inr ⟨hS, hS'⟩
  have hGχ : ∀ t, ∀ z ∈ B, G t (χ z) = χ (Ω t z) := fun t z hz => by
    rcases heq _ (hsec (χ z)) z hz (hχsec _) with h | ⟨h, h'⟩
    · exact congrArg (fun w => χ (Ω t w)) h
    · simp only [G, hΩS t _ h, hΩS t _ h', hχsec]
  refine ⟨G, ?_, fun t => ?_, fun x => ?_, fun x => ?_, fun t b hb => ?_⟩
  · have : CompactSpace B := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    let q : I × B → I × X := Prod.map id fun z => χ z
    have hq : Continuous q := continuous_id.prodMap hχ.domRestrict
    have hqs : Surjective q := fun r => ⟨(r.1, ⟨sec r.2, hsec _⟩), Prod.ext rfl (hχsec _)⟩
    refine (hq.isClosedMap.isQuotientMap hq hqs).continuous_iff.2 ?_
    have h : Continuous fun r : I × B => χ (Ω r.1 r.2) :=
      hχ.comp_continuous (hΩc.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd))) fun r => hΩB _ _ r.2.2
    exact h.congr fun r => (hGχ r.1 r.2 r.2.2).symm
  · refine ⟨fun x x' h => ?_, fun x => ?_⟩
    · rcases heq _ (hΩB t _ (hsec x)) _ (hΩB t _ (hsec x')) h with e | ⟨e, e'⟩
      · rw [← hχsec x, ← hχsec x', (hΩb t).1 e]
      · have hS : ∀ y, Ω t (sec y) ∈ S → sec y ∈ S := fun y he =>
          (hcases _ (hsec y)).resolve_left fun hD =>
            absurd (mem_sphere_zero_iff_norm.1 he) (mem_ball_zero_iff.1 (hΩD t _ hD)).ne
        simp only [G, hΩS t _ (hS x e), hΩS t _ (hS x' e'), hχsec] at h
        exact h
    · obtain ⟨z, hz⟩ := (hΩb t).2 (sec x)
      have hzB : z ∈ B := by_contra fun hn => hn (by
        have : Ω t z = z := hΩo t z (by
          have := not_le.1 fun h => hn (mem_closedBall_zero_iff.2 h)
          linarith [t.2.2])
        rw [← this, hz]
        exact hsec x)
      exact ⟨χ z, by rw [hGχ t z hzB, hz, hχsec]⟩
  · simp only [G, Ω, Icc.coe_zero, if_true, hχsec]
  · simp only [G, Ω, Icc.coe_one, one_ne_zero, if_false, inv_one, one_smul]
    rw [show Ψ (sec x) = ψ' (sec x) from piecewise_eq_of_mem _ _ _ (hsec x)]
    exact (hψ'χ (hsec x)).trans (congrArg g (hχsec x))
  · rw [hGχ t b (hSB hb), hΩS t b hb]

end ShortProofs.TuraevViroExtended
