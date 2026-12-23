/-
A round arc at a marked point, crossed by a segment.
-/
import Canon.Lemmas.Skein.PlaneMarkedCurves
import Canon.Skein.MulticurveLink

/-!
# A contractible arc which is crossed

In the plane with the marked points `1` and `±2i` the circle arc at `1` cuts out a disc without
marked points, and the segment from `-2i` to `2i` crosses it at `±i`.
-/

open Set
open scoped Manifold ContDiff Real

namespace Skein.CrossedRoundArc

open HomotopicMulticurves PlaneMarkedCurve

attribute [local instance] Complex.finrank_real_complex_fact

noncomputable section

/-- The marked points `1`, `2i` and `-2i`. -/
def marked : Set ℂ := {1, 2 * Complex.I, -(2 * Complex.I)}

/-- The round arc at `1`. -/
def round : MarkedCurve 𝓘(ℝ, ℂ) ℂ marked :=
  circleArc marked 0 1 one_ne_zero (by simp [marked]) fun w hw h => by
    simp only [marked, mem_insert_iff, mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl <;> simp at h ⊢

/-- The path of the segment. -/
def chordPath (t : ℝ) : ℂ := Complex.ofRealCLM (4 * t - 2) * Complex.I

/-- The velocity of the segment. -/
theorem deriv_chordPath (t : ℝ) : deriv chordPath t = 4 * Complex.I := by
  have h := (((hasDerivAt_id t).const_mul 4).sub_const 2).ofReal_comp.mul_const Complex.I
  exact h.deriv.trans (by simp)

/-- The segment is smooth. -/
theorem contDiff_chordPath : ContDiff ℝ ∞ chordPath :=
  (Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
    contDiff_const

/-- The segment from `-2i` to `2i`, as an arc. -/
def chord : MarkedCurve 𝓘(ℝ, ℂ) ℂ marked :=
  arc marked chordPath contDiff_chordPath (fun t _ => by rw [deriv_chordPath]; simp)
    (by simp [chordPath, marked]) (by norm_num [chordPath, marked]) fun t ht hm => by
      simp only [marked, mem_insert_iff, mem_singleton_iff] at hm
      rcases hm with h | h | h <;> simp [chordPath, Complex.ext_iff] at h <;>
        linarith [ht.1, ht.2]

/-- The points of the round arc. -/
theorem round_apply {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : round.toFun t = circlePath 0 1 t :=
  comp_projIcc_of_mem (circlePath 0 1) ht

/-- The points of the segment. -/
theorem chord_apply {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : chord.toFun t = chordPath t :=
  comp_projIcc_of_mem chordPath ht

/-- The velocity with which a curve leaves, up to sign. -/
theorem outward_eq {c : MarkedCurve 𝓘(ℝ, ℂ) ℂ marked} {γ : ℝ → ℂ} (hl : c.loop = false)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, c.toFun t = γ t) (hγ : ContDiff ℝ ∞ γ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    c.outward t = (if t = 1 then (-1 : ℝ) else 1) • deriv γ t := by
  have key := mfderivWithin_of_arc_eq hl h hγ ht
  by_cases h1 : t = 1
  · rw [if_pos h1, neg_one_smul]
    exact (if_pos h1).trans (congrArg (fun v : ℂ => -v) key)
  · rw [if_neg h1, one_smul]
    exact (if_neg h1).trans key

/-- The points of the round arc are at distance `1` from the centre. -/
theorem norm_round {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖round.toFun t‖ = 1 := by
  rw [round_apply ht]
  simpa using norm_circlePath_sub 0 1 t

/-- Where two different strands of the round arc and the segment meet: a marked point left
along different rays, or a crossing of the round arc and the segment. -/
theorem meet {a b : MarkedCurve 𝓘(ℝ, ℂ) ℂ marked} (ha : a = round ∨ a = chord)
    (hb : b = round ∨ b = chord) {t u : ℝ} (ht : t ∈ MarkedCurve.params a.loop)
    (hu : u ∈ MarkedCurve.params b.loop) (he : a.toFun t = b.toFun u) (hne : a ≠ b ∨ t ≠ u) :
    (a.toFun t ∈ marked → ¬SameRay ℝ (a.outward t) (b.outward u)) ∧
      (a.toFun t ∉ marked →
        Submodule.span ℝ {a.outward t} ≠ Submodule.span ℝ {b.outward u} ∧ a ≠ b) := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := by rcases ha with rfl | rfl <;> exact ht
  have hu' : u ∈ Icc (0 : ℝ) 1 := by rcases hb with rfl | rfl <;> exact hu
  have hmix : ∀ t u : ℝ, t ∈ Icc (0 : ℝ) 1 → u ∈ Icc (0 : ℝ) 1 →
      round.toFun t = chord.toFun u → round.toFun t ∉ marked ∧
        Submodule.span ℝ {round.outward t} ≠ Submodule.span ℝ {chord.outward u} := by
    intro t u ht hu he
    have hn := norm_round ht
    rw [he, chord_apply hu] at hn
    rw [round_apply ht, chord_apply hu] at he
    have hre : (circlePath 0 1 t).re = 0 := by rw [he]; simp [chordPath]
    refine ⟨?_, ?_⟩
    · rw [round_apply ht, he]
      intro hm
      simp only [marked, mem_insert_iff, mem_singleton_iff] at hm
      rcases hm with h | h | h <;> rw [h] at hn
      · simp [h, Complex.ext_iff] at hre he
        simp [chordPath, Complex.ext_iff] at h
      · norm_num at hn
      · norm_num at hn
    · rw [outward_eq rfl (fun _ => round_apply) (contDiff_circlePath 0 1) ht,
        outward_eq rfl (fun _ => chord_apply) contDiff_chordPath hu, deriv_chordPath,
        Submodule.span_singleton_smul_eq (by split_ifs <;> simp),
        Submodule.span_singleton_smul_eq (by split_ifs <;> simp)]
      intro h
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1
        (h ▸ Submodule.mem_span_singleton_self (deriv (circlePath 0 1) t))
      have hd : deriv (circlePath 0 1) t = ((2 * π : ℝ) : ℂ) * Complex.I * circlePath 0 1 t := by
        rw [deriv_circlePath, circlePath]; push_cast; ring
      rw [hd] at hr
      have h1 := congrArg Complex.re hr
      simp [hre] at h1
      have h2 : circlePath 0 1 t = 0 := Complex.ext hre (by simpa using h1)
      rw [he] at h2
      rw [h2] at hn
      simp at hn
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · have htu := hne.resolve_left fun h => h rfl
    rw [round_apply ht', round_apply hu'] at he
    have hends : t = 0 ∧ u = 1 ∨ t = 1 ∧ u = 0 := by
      rcases eq_or_lt_of_le ht'.2 with rfl | ht1 <;> rcases eq_or_lt_of_le hu'.2 with rfl | hu1
      · exact absurd rfl htu
      · rw [circlePath_one, ← circlePath_zero] at he
        exact Or.inr ⟨rfl,
          (injOn_circlePath 0 one_ne_zero ⟨le_rfl, one_pos⟩ ⟨hu'.1, hu1⟩ he).symm⟩
      · rw [circlePath_one, ← circlePath_zero] at he
        exact Or.inl ⟨injOn_circlePath 0 one_ne_zero ⟨ht'.1, ht1⟩ ⟨le_rfl, one_pos⟩ he, rfl⟩
      · exact absurd (injOn_circlePath 0 one_ne_zero ⟨ht'.1, ht1⟩ ⟨hu'.1, hu1⟩ he) htu
    refine ⟨fun _ hs => ?_, fun hm => absurd ?_ hm⟩
    · rw [outward_eq rfl (fun _ => round_apply) (contDiff_circlePath 0 1) ht',
        outward_eq rfl (fun _ => round_apply) (contDiff_circlePath 0 1) hu'] at hs
      have hv : deriv (circlePath 0 1) 1 = deriv (circlePath 0 1) 0 := by
        rw [deriv_circlePath, deriv_circlePath, mul_one, mul_zero, Circle.exp_two_pi,
          Circle.exp_zero]
      refine deriv_circlePath_ne_zero 0 one_ne_zero 0 (eq_zero_of_sameRay_self_neg (R := ℝ) ?_)
      rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa [hv] using hs
      · simpa [hv] using hs.symm
    · rw [round_apply ht']
      rcases hends with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [circlePath_zero, circlePath_one, marked]
  · obtain ⟨h1, h2⟩ := hmix t u ht' hu' he
    exact ⟨fun h => absurd h h1, fun _ => ⟨h2, fun e => by
      have := congrArg (fun c : MarkedCurve 𝓘(ℝ, ℂ) ℂ marked => c.toFun 0) e
      simp [round_apply, chord_apply, circlePath_zero, chordPath,
        Complex.ext_iff] at this⟩⟩
  · obtain ⟨h1, h2⟩ := hmix u t hu' ht' he.symm
    exact ⟨fun h => absurd (he ▸ h) h1, fun _ => ⟨h2.symm, fun e => by
      have := congrArg (fun c : MarkedCurve 𝓘(ℝ, ℂ) ℂ marked => c.toFun 0) e
      simp [round_apply, chord_apply, circlePath_zero, chordPath,
        Complex.ext_iff] at this⟩⟩
  · have htu := hne.resolve_left fun h => h rfl
    rw [chord_apply ht', chord_apply hu'] at he
    simp [chordPath, Complex.ext_iff] at he
    exact absurd (by linarith) htu

open Classical in
/-- A member of the pair is the round arc or the segment. -/
theorem mem_pair (x : ({round, chord} : Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ marked))) :
    x.1 = round ∨ x.1 = chord :=
  (Multiset.mem_cons.1 (Multiset.coe_mem (x := x))).imp_right Multiset.mem_singleton.1

open Classical in
/-- The round arc and the segment are different curves. -/
theorem nodup_pair : ({round, chord} : Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ marked)).Nodup := by
  have h : round ≠ chord := fun e => by
    have := congrArg (fun c : MarkedCurve 𝓘(ℝ, ℂ) ℂ marked => c.toFun 0) e
    simp [round_apply, chord_apply, circlePath_zero, chordPath,
      Complex.ext_iff] at this
  simp [h]

open Classical in
/-- The round arc crossed by the segment, the segment on top at both crossings. -/
def link : MulticurveLink 𝓘(ℝ, ℂ) marked where
  curves := {round, chord}
  transverse p := by
    have key := fun s hs s' hs' (hne : s ≠ s') =>
      meet (a := (s : ({round, chord} : Multiset _) × ℝ).1.1)
        (b := (s' : ({round, chord} : Multiset _) × ℝ).1.1) (mem_pair s.1) (mem_pair s'.1)
        (show s ∈ multicurveStrands _ p from hs).1 (show s' ∈ multicurveStrands _ p from hs').1
        (hs.2.trans hs'.2.symm) (by
          by_contra h
          rw [not_or, not_not, not_not] at h
          exact hne ((pair_eq_iff_of_nodup nodup_pair s s').2 h))
    refine ⟨fun s hs s' hs' hne => ?_, fun hp => ?_⟩
    · have h := key s hs s' hs' hne
      rw [hs.2] at h
      exact ⟨h.1, fun hp => (h.2 hp).1⟩
    · refine le_trans (encard_le_encard_of_injOn (f := fun a => a.1.1)
        (t := ({round, chord} : Set (MarkedCurve 𝓘(ℝ, ℂ) ℂ marked))) (fun s _ => mem_pair s.1)
        fun s hs s' hs' e => ?_) ((encard_insert_le _ _).trans (by simp [one_add_one_eq_two]))
      by_contra hne
      exact ((key s hs s' hs' hne).2 (by rw [hs.2]; exact hp)).2 e
  Over a b := (∃ p, a ∈ multicurveStrands _ p ∧ b ∈ multicurveStrands _ p) ∧
    (b.1.1 = chord → a.1.1 = chord)
  mem_of_over _ _ h := h.1
  over_total p a ha b hb := by
    by_cases h : a.1.1 = chord
    · exact Or.inl ⟨⟨p, ha, hb⟩, fun _ => h⟩
    · exact Or.inr ⟨⟨p, hb, ha⟩, fun e => absurd e h⟩
  over_trans a b c := by
    rintro ⟨⟨p, ha, hb⟩, h₁⟩ ⟨⟨q, hb', hc⟩, h₂⟩
    exact ⟨⟨p, ha, (hb.2.symm.trans hb'.2 : p = q) ▸ hc⟩, h₁ ∘ h₂⟩
  over_antisymm p hp a ha b hb h h' := by
    by_contra hne
    have hd := ((meet (mem_pair a.1) (mem_pair b.1) ha.1 hb.1 (ha.2.trans hb.2.symm) (by
      by_contra h
      rw [not_or, not_not, not_not] at h
      exact hne ((pair_eq_iff_of_nodup nodup_pair a b).2 h))).2 (by rw [ha.2]; exact hp)).2
    rcases mem_pair a.1 with e | e <;> rcases mem_pair b.1 with e' | e'
    · exact hd (e.trans e'.symm)
    · exact hd ((h.2 e').trans e'.symm)
    · exact hd (e.trans (h'.2 e).symm)
    · exact hd (e.trans e'.symm)

/-- The crossing `i` is a point of both curves. -/
theorem mem_both : Complex.I ∈ range round.toFun ∩ range chord.toFun := by
  refine ⟨⟨1 / 4, ?_⟩, ⟨3 / 4, ?_⟩⟩
  · rw [round_apply ⟨by norm_num, by norm_num⟩, circlePath,
      show 2 * π * (1 / 4) = π / 2 by ring]
    simp
  · rw [chord_apply ⟨by norm_num, by norm_num⟩]
    norm_num [chordPath]

/-- The round arc is a contractible arc. -/
theorem isContractibleArc_round : round.IsContractibleArc := by
  refine ⟨rfl, fun s hs t ht e => ?_, ?_, discMap 0 1, isEmbedding_discMap 0 one_ne_zero, ?_,
    fun w hw => ?_⟩
  · rw [round_apply (Ioo_subset_Icc_self hs), round_apply (Ioo_subset_Icc_self ht)] at e
    exact injOn_circlePath 0 one_ne_zero (Ioo_subset_Ico_self hs) (Ioo_subset_Ico_self ht) e
  · simp [round_apply, circlePath_zero, circlePath_one]
  · rw [image_discMap_sphere 0 one_ne_zero, range_toFun_of_arc_eq (c := round) rfl
      (fun _ => round_apply), image_circlePath 0 one_ne_zero]
  · have h := norm_discMap_sub_le 0 1 w
    rw [round_apply (left_mem_Icc.2 zero_le_one), circlePath_zero]
    simp only [marked, mem_insert_iff, mem_singleton_iff] at hw
    rcases hw with e | e | e
    · simp [e]
    · rw [e] at h; norm_num at h
    · rw [e] at h; norm_num at h

end

end Skein.CrossedRoundArc
