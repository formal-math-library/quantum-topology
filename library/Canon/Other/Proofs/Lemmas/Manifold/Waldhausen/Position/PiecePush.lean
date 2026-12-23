import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.Piece
import Canon.Other.Proofs.Lemmas.Topology.InjectiveUnion
import Canon.Other.Proofs.Manifold.ThreeManifold.Incompressible
import Mathlib.Topology.UnitInterval

/-!
# The band at the rim of a one-sided piece

Along the whole rim of a one-sided piece with compact common part the piece is a half band in the
coordinates of the tube, of one width and with a locally constant sign. So the closure of the piece
can be pushed into the piece, which is π₁-injective when the piece is.

## Main results

* `Canon.SideCrossing.exists_band`
* `Canon.SideCrossing.exists_push`
* `Canon.fundamentalGroup_map_injective_of_push`, `Canon.isPi1Injective_of_push`
-/

noncomputable section

open Set Topology Filter
open scoped unitInterval

namespace Canon

namespace SideCrossing

variable {M : Type*} [TopologicalSpace M] [LocallyPathConnectedSpace M] {S T E : Set M} {y₀ : M}
  (C : SideCrossing S T E)

/-- Along the rim a one-sided piece is a half band of one width, with a locally constant sign,
positive at the rim points on the edge. -/
theorem exists_band [LocallyPathConnectedSpace ↥(T \ S)] (hT : IsClosed T)
    (hP : C.IsOneSided (pathComponentIn (T \ S) y₀)) :
    ∃ (δ : ℝ) (sgn : ↥(S ∩ T) → ℝ), 0 < δ ∧ δ < 1 ∧ (∀ p, sgn p = 1 ∨ sgn p = -1) ∧
      (∀ p ∈ C.rim (pathComponentIn (T \ S) y₀), ∀ᶠ p' in 𝓝 p,
        p' ∈ C.rim (pathComponentIn (T \ S) y₀) ∧ sgn p' = sgn p) ∧
      (∀ p ∈ C.rim (pathComponentIn (T \ S) y₀), (p : M) ∈ E → sgn p = 1) ∧
      ∀ q : SideCrossingDomain S T E, q.1.1 ∈ C.rim (pathComponentIn (T \ S) y₀) →
        |q.1.2.1| < δ → |q.1.2.2| < δ →
        (C.tube q ∈ pathComponentIn (T \ S) y₀ ↔ q.1.2.2 = 0 ∧ 0 < sgn q.1.1 * q.1.2.1) ∧
        (C.tube q ∈ closure (pathComponentIn (T \ S) y₀) ↔
          q.1.2.2 = 0 ∧ 0 ≤ sgn q.1.1 * q.1.2.1) := by
  classical
  set P := pathComponentIn (T \ S) y₀
  set R := C.rim P
  let sgn : ↥(S ∩ T) → ℝ := fun p => if ∃ᶠ s in 𝓝[>] (0 : ℝ),
    ∃ q : SideCrossingDomain S T E, q.1 = (p, s, 0) ∧ C.tube q ∈ P then 1 else -1
  have hRc : IsCompact R := by
    have : CompactSpace ↥(S ∩ T) := isCompact_iff_compactSpace.1 C.isCompact_inter
    exact (isClosed_closure.preimage continuous_subtype_val).isCompact
  have key : ∀ z ∈ R, ∃ U ∈ 𝓝 z, U ⊆ R ∧ ∃ ε : ℝ, 0 < ε ∧
      (∀ p ∈ U, sgn p = sgn z ∧ ((p : M) ∈ E → sgn p = 1)) ∧
      ∀ q : SideCrossingDomain S T E, q.1.1 ∈ U → |q.1.2.1| < ε → |q.1.2.2| < ε →
        (C.tube q ∈ P ↔ q.1.2.2 = 0 ∧ 0 < sgn q.1.1 * q.1.2.1) ∧
        (C.tube q ∈ closure P ↔ q.1.2.2 = 0 ∧ 0 ≤ sgn q.1.1 * q.1.2.1) := fun z hz => by
    obtain ⟨G, hG, hGc, hzG, ε, hε, hε1, sg, hσ, hσE, -, hbox⟩ := C.exists_half hT hP hz
    have hpE : ∀ p ∈ G, (p : M) ∈ E → 0 < sg := fun p hp he =>
      hσE (hGc.subset_isClopen C.isClopen_edge ⟨p, hp, he⟩ hzG)
    have hmem : ∀ q : SideCrossingDomain S T E, q.1.1 ∈ G → |q.1.2.1| < ε → |q.1.2.2| < ε →
        C.tube q ∈ C.box G (Ioo (-ε) ε ×ˢ Ioo (-ε) ε) := fun q hq h1 h2 =>
      C.tube_mem_box.2 ⟨hq, abs_lt.1 h1, abs_lt.1 h2⟩
    have hsgn : ∀ p ∈ G, (0 < sg → sgn p = 1) ∧ (sg < 0 → sgn p = -1) := fun p hp => by
      refine ⟨fun h => if_pos ?_, fun h => if_neg ?_⟩
      · refine Eventually.frequently ?_
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Iio_mem_nhds hε)] with s (hs : 0 < s) (hsε : s < ε)
        have hs1 : |s| < 1 := by rw [abs_of_pos hs]; linarith
        refine ⟨⟨(p, s, 0), hs1, by simp, fun _ => by simp [hs.le]⟩, rfl, ?_⟩
        exact (hbox _ (hmem _ hp (by rw [abs_of_pos hs]; exact hsε) (by simpa using hε))).1.2
          ⟨rfl, mul_pos h hs⟩
      · rw [not_frequently]
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Iio_mem_nhds hε)] with s (hs : 0 < s) (hsε : s < ε)
        rintro ⟨q, hq, hqP⟩
        have h1 : q.1.1 = p := by rw [hq]
        have h2 : q.1.2.1 = s := by rw [hq]
        have h3 : q.1.2.2 = 0 := by rw [hq]
        have := ((hbox q (hmem q (h1 ▸ hp) (by rw [h2, abs_of_pos hs]; exact hsε)
          (by rw [h3, abs_zero]; exact hε))).1.1 hqP).2
        rw [h2] at this
        exact (mul_neg_of_neg_of_pos h hs).not_gt this
    have hGR : G ⊆ R := fun p hp => by
      have h := (hbox ⟨(p, 0, 0), by simp⟩ (hmem _ hp (by simpa using hε)
        (by simpa using hε))).2.2 ⟨rfl, by simp⟩
      rwa [C.tube_zero] at h
    refine ⟨G, hG.mem_nhds hzG, hGR, ε, hε, fun p hp => ⟨?_, fun he => (hsgn p hp).1 (hpE p hp he)⟩,
      fun q hq h1 h2 => ?_⟩
    · rcases hσ.lt_or_gt with h | h
      · rw [(hsgn p hp).2 h, (hsgn z hzG).2 h]
      · rw [(hsgn p hp).1 h, (hsgn z hzG).1 h]
    · rcases hσ.lt_or_gt with h | h
      · rw [(hsgn _ hq).2 h, (hbox q (hmem q hq h1 h2)).1, (hbox q (hmem q hq h1 h2)).2]
        refine ⟨and_congr_right fun _ => ?_, and_congr_right fun _ => ?_⟩ <;> constructor <;>
          intro hx <;> nlinarith
      · rw [(hsgn _ hq).1 h, (hbox q (hmem q hq h1 h2)).1, (hbox q (hmem q hq h1 h2)).2]
        refine ⟨and_congr_right fun _ => ?_, and_congr_right fun _ => ?_⟩ <;> constructor <;>
          intro hx <;> nlinarith
  choose U hU hUR ε hε hloc hiff using key
  obtain ⟨t, ht⟩ := hRc.elim_nhdsWithin_subcover' (fun z hz => U z hz)
    fun z hz => nhdsWithin_le_nhds (hU z hz)
  obtain ⟨δ, hδ, hδ1, hδt⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ z ∈ t, δ ≤ ε z.1 z.2 := by
    rcases t.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1 / 2, by norm_num, by norm_num, fun z hz => absurd hz (Finset.notMem_empty z)⟩
    · refine ⟨min (1 / 2) (t.inf' hne fun z => ε z.1 z.2), lt_min (by norm_num)
        ((Finset.lt_inf'_iff hne).2 fun z _ => hε _ _), (min_le_left _ _).trans_lt (by norm_num),
        fun z hz => (min_le_right _ _).trans (Finset.inf'_le (fun z : R => ε z.1 z.2) hz)⟩
  refine ⟨δ, sgn, hδ, hδ1, fun p => (em _).imp (fun h => if_pos h) fun h => if_neg h,
    fun p hp => mem_of_superset (hU p hp) fun p' hp' => ⟨hUR p hp hp', (hloc p hp p' hp').1⟩,
    fun p hp he => (hloc p hp p (mem_of_mem_nhds (hU p hp))).2 he, fun q hq h1 h2 => ?_⟩
  obtain ⟨z, hz, hqz⟩ := mem_iUnion₂.1 (ht hq)
  exact hiff z.1 z.2 q hqz (h1.trans_le (hδt z hz)) (h2.trans_le (hδt z hz))

/-- The closure of a one-sided piece can be pushed into the piece, which is kept in itself. -/
theorem exists_push [T2Space M] [LocallyPathConnectedSpace ↥(T \ S)]
    [LocallyPathConnectedSpace T] (hT : IsClosed T) (hS : IsClosed S)
    (hP : C.IsOneSided (pathComponentIn (T \ S) y₀)) :
    ∃ Φ : I × M → M, ContinuousOn Φ (univ ×ˢ closure (pathComponentIn (T \ S) y₀)) ∧
      (∀ x, Φ (0, x) = x) ∧
      (∀ s, ∀ x ∈ pathComponentIn (T \ S) y₀, Φ (s, x) ∈ pathComponentIn (T \ S) y₀) ∧
      ∀ s : I, 0 < s → ∀ x ∈ closure (pathComponentIn (T \ S) y₀),
        Φ (s, x) ∈ pathComponentIn (T \ S) y₀ := by
  classical
  obtain ⟨δ, sgn, hδ, hδ1, hsgn, hsgnc, hsgnE, hband⟩ := C.exists_band hT hP
  set P := pathComponentIn (T \ S) y₀
  set R := C.rim P
  set B : Set (SideCrossingDomain S T E) :=
    {q | q.1.1 ∈ R ∧ |q.1.2.1| < δ ∧ q.1.2.2 = 0 ∧ 0 ≤ sgn q.1.1 * q.1.2.1}
  have hPcl := closure_piece_sdiff_subset (y₀ := y₀) hT hS
  -- the moved height
  let h : I × SideCrossingDomain S T E → ℝ := fun w =>
    sgn w.2.1.1 * (|w.2.1.2.1| + (w.1 : ℝ) * max 0 (δ / 2 - |w.2.1.2.1|))
  have hsq : ∀ p, sgn p * sgn p = 1 := fun p => by rcases hsgn p with e | e <;> rw [e] <;> norm_num
  have habs : ∀ w, |h w| < 1 := fun w => by
    have h1 : |sgn w.2.1.1| = 1 := by rcases hsgn w.2.1.1 with e | e <;> rw [e] <;> norm_num
    simp only [h, abs_mul, h1, one_mul]
    have := w.2.2.1
    rw [abs_of_nonneg (by have := w.1.2.1; positivity)]
    rcases max_choice (0 : ℝ) (δ / 2 - |w.2.1.2.1|) with e | e <;> rw [e]
    · linarith
    · nlinarith [w.1.2.1, w.1.2.2, abs_nonneg w.2.1.2.1]
  let H : ∀ w : I × SideCrossingDomain S T E, w.2.1.1 ∈ R → SideCrossingDomain S T E :=
    fun w hw => ⟨(w.2.1.1, h w, 0), habs w, by simp, fun he => by
      simp only [h, hsgnE _ hw he, one_mul, add_zero]
      have := w.1.2.1
      positivity⟩
  let Φ : I × M → M := fun w =>
    if hx : ∃ q, q ∈ B ∧ C.tube q = w.2 then C.tube (H (w.1, hx.choose) hx.choose_spec.1.1)
    else w.2
  have hval : ∀ s q (hq : q ∈ B), Φ (s, C.tube q) = C.tube (H (s, q) hq.1) := fun s q hq => by
    have hx : ∃ q', q' ∈ B ∧ C.tube q' = C.tube q := ⟨q, hq, rfl⟩
    simp only [Φ, dif_pos hx]
    congr 1
    exact Subtype.ext (by
      simp only [H, C.isOpenEmbedding_tube.injective hx.choose_spec.2])
  have hBK : ∀ q ∈ B, C.tube q ∈ closure P := fun q hq =>
    (hband q hq.1 hq.2.1 (by rw [hq.2.2.1, abs_zero]; exact hδ)).2.2 ⟨hq.2.2.1, hq.2.2.2⟩
  -- away from the band nothing moves
  have hfix : ∀ s q (hq : q ∈ B), δ / 2 ≤ |q.1.2.1| → Φ (s, C.tube q) = C.tube q := fun s q hq hge => by
    rw [hval s q hq]
    congr 1
    refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ hq.2.2.1.symm))
    show sgn q.1.1 * (|q.1.2.1| + (s : ℝ) * max 0 (δ / 2 - |q.1.2.1|)) = q.1.2.1
    rw [max_eq_left (by linarith), mul_zero, add_zero]
    rcases hsgn q.1.1 with e | e <;> rw [e] <;> have := hq.2.2.2 <;> rw [e] at this
    · rw [one_mul, abs_of_nonneg (by linarith)]
    · rw [abs_of_nonpos (by linarith)]; ring
  have hin : ∀ (s : I) q (hq : q ∈ B), (0 < s ∨ q.1.2.1 ≠ 0) →
      C.tube (H (s, q) hq.1) ∈ P := fun s q hq hpos => by
    have hs := s.2.1
    have hmax := le_max_left (0 : ℝ) (δ / 2 - |q.1.2.1|)
    refine (hband (H (s, q) hq.1) hq.1 ?_ (by simpa [H] using hδ)).1.2 ⟨rfl, ?_⟩
    · show |sgn q.1.1 * (|q.1.2.1| + (s : ℝ) * max 0 (δ / 2 - |q.1.2.1|))| < δ
      have h1 : |sgn q.1.1| = 1 := by rcases hsgn q.1.1 with e | e <;> rw [e] <;> norm_num
      rw [abs_mul, h1, one_mul, abs_of_nonneg (by positivity)]
      rcases max_choice (0 : ℝ) (δ / 2 - |q.1.2.1|) with e | e <;> rw [e]
      · linarith [hq.2.1]
      · nlinarith [hq.2.1, s.2.2, abs_nonneg q.1.2.1]
    · show 0 < sgn q.1.1 * (sgn q.1.1 * (|q.1.2.1| + (s : ℝ) * max 0 (δ / 2 - |q.1.2.1|)))
      rw [← mul_assoc, hsq, one_mul]
      rcases hpos with hs0 | hne
      · by_cases h0 : q.1.2.1 = 0
        · rw [h0, abs_zero, sub_zero, max_eq_right (by linarith)]
          have : (0 : ℝ) < s := hs0
          positivity
        · positivity
      · positivity
  refine ⟨Φ, ?_, fun x => ?_, fun s x hx => ?_, fun s hs x hx => ?_⟩
  · rintro ⟨s, x⟩ ⟨-, hx⟩
    by_cases hB : ∃ q, q ∈ B ∧ C.tube q = x
    · -- continuous in the band
      obtain ⟨q, hq, rfl⟩ := hB
      set O : Set (SideCrossingDomain S T E) := {q' | q'.1.1 ∈ R ∧ sgn q'.1.1 = sgn q.1.1 ∧
        |q'.1.2.1| < δ ∧ |q'.1.2.2| < δ} with hO
      have hOn : O ∈ 𝓝 q := by
        have h1 : Continuous fun q' : SideCrossingDomain S T E => q'.1.1 := by fun_prop
        filter_upwards [h1.continuousAt.eventually (hsgnc _ hq.1),
          (isOpen_lt (f := fun q' : SideCrossingDomain S T E => |q'.1.2.1|) (by fun_prop)
            (continuous_const (y := δ))).mem_nhds hq.2.1,
          (isOpen_lt (f := fun q' : SideCrossingDomain S T E => |q'.1.2.2|) (by fun_prop)
            (continuous_const (y := δ))).mem_nhds (by simpa [hq.2.2.1] using hδ)]
          with q' h h2 h3 using ⟨h.1, h.2, h2, h3⟩
      let e := C.isOpenEmbedding_tube.isEmbedding.toHomeomorph
      have hin' : ∀ w ∈ (univ : Set I) ×ˢ (C.tube '' O), w.2 ∈ closure P →
          ∃ q' ∈ O, q' ∈ B ∧ C.tube q' = w.2 := by
        rintro ⟨_, _⟩ ⟨-, q', hq', rfl⟩ hK
        obtain ⟨hb, ha⟩ := (hband q' hq'.1 hq'.2.2.1 hq'.2.2.2).2.1 hK
        exact ⟨q', hq', ⟨hq'.1, hq'.2.2.1, hb, ha⟩, rfl⟩
      refine ContinuousWithinAt.mono_of_mem_nhdsWithin
        (t := univ ×ˢ (closure P ∩ C.tube '' O)) ?_ (mem_of_superset (inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds (prod_mem_nhds univ_mem
            (C.isOpenEmbedding_tube.image_mem_nhds.2 hOn)))) fun w hw => ⟨trivial, hw.1.2, hw.2.2⟩)
      refine (?_ : ContinuousOn Φ _) (s, C.tube q)
        ⟨trivial, hx, mem_image_of_mem _ (mem_of_mem_nhds hOn)⟩
      rw [continuousOn_iff_continuous_domRestrict]
      let co : ↥((univ : Set I) ×ˢ (closure P ∩ C.tube '' O)) → SideCrossingDomain S T E :=
        fun w => e.symm ⟨w.1.2, image_subset_range _ _ w.2.2.2⟩
      have hco : ∀ w, C.tube (co w) = w.1.2 := fun w =>
        congrArg Subtype.val (e.apply_symm_apply ⟨w.1.2, image_subset_range _ _ w.2.2.2⟩)
      have hcoc : Continuous co := e.symm.continuous.comp
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
      have hcoO : ∀ w, co w ∈ O ∧ co w ∈ B := fun w => by
        obtain ⟨q', hq'O, hq'B, he⟩ := hin' w.1 ⟨trivial, w.2.2.2⟩ w.2.2.1
        rw [C.isOpenEmbedding_tube.injective ((hco w).trans he.symm)]
        exact ⟨hq'O, hq'B⟩
      let G : ↥((univ : Set I) ×ˢ (closure P ∩ C.tube '' O)) → SideCrossingDomain S T E := fun w =>
        ⟨((co w).1.1, sgn q.1.1 * (|(co w).1.2.1| +
          (w.1.1 : ℝ) * max 0 (δ / 2 - |(co w).1.2.1|)), 0), by
            have := habs (w.1.1, co w)
            simp only [h, (hcoO w).1.2.1] at this
            exact this, by simp, fun he => by
              have h1 := hsgnE _ (hcoO w).1.1 he
              rw [(hcoO w).1.2.1] at h1
              simp only [h1, one_mul, add_zero]
              have := w.1.1.2.1
              positivity⟩
      have hG : Continuous G := by
        refine Continuous.subtype_mk ?_ _
        have h1 : Continuous fun w => (co w).1 := continuous_subtype_val.comp hcoc
        fun_prop
      refine (C.isOpenEmbedding_tube.continuous.comp hG).congr fun w => ?_
      show C.tube _ = Φ (w.1.1, w.1.2)
      rw [← hco w, hval _ _ (hcoO w).2]
      congr 1
      refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ rfl))
      show _ = sgn (co w).1.1 * _
      rw [(hcoO w).1.2.1]
    · -- near a point off the band the points do not move
      set B' : Set M := C.tube '' {q | q ∈ B ∧ |q.1.2.1| ≤ δ / 2}
      have hB' : IsClosed B' := by
        refine (IsCompact.image ?_ C.isOpenEmbedding_tube.continuous).isClosed
        have : CompactSpace ↥(S ∩ T) := isCompact_iff_compactSpace.1 C.isCompact_inter
        have hRcl : IsClosed R := isClosed_closure.preimage continuous_subtype_val
        rw [Subtype.isCompact_iff]
        refine ((hRcl.isCompact.prod ((isCompact_Icc (a := -(δ / 2)) (b := δ / 2)).prod
          (isCompact_singleton (x := (0 : ℝ))))).of_isClosed_subset ?_ ?_)
        · -- the constraint of the sign is closed as the sign is locally constant
          refine isClosed_iff_clusterPt.2 fun w hw => ?_
          have hcl := fun {U : Set (↥(S ∩ T) × ℝ × ℝ)} (hU : U ∈ 𝓝 w) =>
            mem_closure_iff_nhds.1 (mem_closure_iff_clusterPt.2 hw) U hU
          have hwR : w.1 ∈ R := by
            by_contra hc
            obtain ⟨_, hu, q, hq, rfl⟩ := hcl
              ((hRcl.isOpen_compl.preimage continuous_fst).mem_nhds hc)
            exact hu hq.1.1
          have hlim : ∀ g : ↥(S ∩ T) × ℝ × ℝ → ℝ, Continuous g →
              (∀ q : SideCrossingDomain S T E, q ∈ B → |q.1.2.1| ≤ δ / 2 →
                sgn q.1.1 = sgn w.1 → 0 ≤ g q.1) → 0 ≤ g w := fun g hg hnn => by
            by_contra! hlt
            obtain ⟨_, hu, q, hq, rfl⟩ := hcl (inter_mem
              ((isOpen_lt hg continuous_const).mem_nhds hlt)
              (continuous_fst.continuousAt.preimage_mem_nhds (hsgnc _ hwR)))
            exact (hnn q hq.1 hq.2 hu.2.2).not_gt hu.1
          have h1 := hlim (fun u => δ / 2 - |u.2.1|) (by fun_prop) fun q _ h _ => by linarith
          have h2 := hlim (fun u => -|u.2.2|) (by fun_prop) fun q h _ _ => by simp [h.2.2.1]
          have h3 := hlim (fun u => sgn w.1 * u.2.1) (by fun_prop) fun q h _ e => e ▸ h.2.2.2
          have hb : w.2.2 = 0 := abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg _))
          refine ⟨⟨w, by linarith, by simp [hb], fun he => ?_⟩,
            ⟨⟨hwR, show |w.2.1| < δ by linarith, hb, h3⟩, show |w.2.1| ≤ δ / 2 by linarith⟩, rfl⟩
          rw [hsgnE _ hwR he, one_mul] at h3
          linarith
        · rintro _ ⟨q, ⟨⟨hq1, -, hq3, -⟩, hq⟩, rfl⟩
          exact ⟨hq1, abs_le.1 hq, hq3⟩
      refine (continuous_snd.continuousWithinAt (s := univ ×ˢ closure P)).congr_of_eventuallyEq ?_
        (by simp only [Φ, dif_neg hB])
      have hxB' : x ∉ B' := fun ⟨q, hq, he⟩ => hB ⟨q, hq.1, he⟩
      filter_upwards [nhdsWithin_le_nhds
        (prod_mem_nhds univ_mem (hB'.isOpen_compl.mem_nhds hxB'))] with w hw
      by_cases hw' : ∃ q, q ∈ B ∧ C.tube q = w.2
      · obtain ⟨q, hq, he⟩ := hw'
        rw [← Prod.mk.eta (p := w), ← he, hfix _ q hq]
        exact le_of_not_ge fun hle => hw.2 ⟨q, ⟨hq, hle⟩, he⟩
      · simp only [Φ, dif_neg hw']
  · by_cases hB : ∃ q, q ∈ B ∧ C.tube q = x
    · obtain ⟨q, hq, rfl⟩ := hB
      rw [hval _ q hq]
      congr 1
      refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ hq.2.2.1.symm))
      show sgn q.1.1 * (|q.1.2.1| + ((0 : I) : ℝ) * _) = q.1.2.1
      rcases hsgn q.1.1 with e | e <;> rw [e] <;> have := hq.2.2.2 <;> rw [e] at this <;>
        simp only [Icc.coe_zero, zero_mul, add_zero]
      · rw [one_mul, abs_of_nonneg (by linarith)]
      · rw [abs_of_nonpos (by linarith)]; ring
    · simp only [Φ, dif_neg hB]
  · by_cases hB : ∃ q, q ∈ B ∧ C.tube q = x
    · obtain ⟨q, hq, rfl⟩ := hB
      rw [hval _ q hq]
      refine hin s q hq (.inr fun h0 => ?_)
      exact (pathComponentIn_subset hx).2 ((C.mem_left q).2 h0)
    · simp only [Φ, dif_neg hB]
      exact hx
  · by_cases hB : ∃ q, q ∈ B ∧ C.tube q = x
    · obtain ⟨q, hq, rfl⟩ := hB
      rw [hval _ q hq]
      exact hin s q hq (.inl hs)
    · simp only [Φ, dif_neg hB]
      by_contra hxP
      have hxS : x ∈ S := by_contra fun h => hxP (hPcl ⟨hx, h⟩)
      have hxT : x ∈ T := hT.closure_subset_iff.2 (fun y hy => (pathComponentIn_subset hy).1) hx
      refine hB ⟨⟨(⟨x, hxS, hxT⟩, 0, 0), by simp⟩, ⟨hx, by simpa using hδ, rfl, by simp⟩,
        C.tube_zero _⟩

end SideCrossing

/-- An embedding that after a homotopy of its source goes into a π₁-injective part of its range
is injective on fundamental groups. -/
theorem fundamentalGroup_map_injective_of_push {A M : Type*} [TopologicalSpace A]
    [TopologicalSpace M] {ι : C(A, M)} (hι : IsEmbedding ι) {P : Set M} (hP : IsPi1Injective P)
    (hPι : P ⊆ range ι) {φ : C(A, A)} (hφ : φ.Homotopic (.id A)) (hφP : ∀ a, ι (φ a) ∈ P) (a : A) :
    Function.Injective (FundamentalGroup.map ι a) := by
  let iP : C(P, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let r : C(A, P) := ⟨fun x => ⟨ι (φ x), hφP x⟩, by fun_prop⟩
  let s : C(P, A) := ⟨fun y => hι.toHomeomorph.symm ⟨y, hPι y.2⟩,
    hι.toHomeomorph.symm.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  have hr : s.comp r = φ := ContinuousMap.ext fun x =>
    hι.toHomeomorph.symm_apply_eq.2 (Subtype.ext rfl)
  refine fundamentalGroup_map_injective_of_homotopic
    (f := iP.comp r) ((ContinuousMap.Homotopic.refl ι).comp hφ) fun p q hpq => ?_
  refine (fundamentalGroup_map_injective_of_comp (g := s) (f := r) (x := a) ?_) (hP (r a) ?_)
  · rw [hr]
    exact fundamentalGroup_map_injective_of_homotopic hφ.symm (fundamentalGroup_map_id_injective a)
  · simpa only [fundamentalGroup_map_comp_apply] using hpq

/-- A set that can be pushed within itself into a π₁-injective part is π₁-injective. -/
theorem isPi1Injective_of_push {M : Type*} [TopologicalSpace M] {P K : Set M} (hPK : P ⊆ K)
    {Φ : I × M → M} (hΦ : ContinuousOn Φ (univ ×ˢ K)) (hΦ0 : ∀ x, Φ (0, x) = x)
    (hΦP : ∀ s : I, 0 < s → ∀ x ∈ K, Φ (s, x) ∈ P) (hP : IsPi1Injective P) :
    IsPi1Injective K := by
  have hmem : ∀ (s : I) (x : K), Φ (s, x) ∈ K := fun s x => by
    rcases eq_or_ne s 0 with rfl | hs
    · rw [hΦ0]; exact x.2
    · exact hPK (hΦP s (unitInterval.pos_iff_ne_zero.2 hs) x x.2)
  have hc : Continuous fun w : I × K => (⟨Φ (w.1, w.2), hmem w.1 w.2⟩ : K) :=
    (hΦ.comp_continuous (by fun_prop) fun w => ⟨trivial, w.2.2⟩).subtype_mk _
  let H : ContinuousMap.Homotopy (ContinuousMap.id K)
      ⟨_, hc.comp (Continuous.prodMk_right (1 : I))⟩ :=
    { toFun := fun w => ⟨Φ (w.1, w.2), hmem w.1 w.2⟩
      continuous_toFun := hc
      map_zero_left := fun x => Subtype.ext (hΦ0 x)
      map_one_left := fun x => rfl }
  exact fundamentalGroup_map_injective_of_push IsEmbedding.subtypeVal hP
    (fun y hy => ⟨⟨y, hPK hy⟩, rfl⟩) ⟨H.symm⟩ fun x => hΦP 1 zero_lt_one x x.2

end Canon

end
