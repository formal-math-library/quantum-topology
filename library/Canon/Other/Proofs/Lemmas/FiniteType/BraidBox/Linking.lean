import Canon.Other.Proofs.Lemmas.Analysis.NatCastSub
import Canon.Other.Proofs.Lemmas.Braid.PairWinding
import Canon.Other.Proofs.Lemmas.FiniteType.BraidBox.Relink
import Canon.Other.Proofs.Lemmas.Knot.LinkingNumber
import Mathlib.Data.Real.Sign

/-!
# Linking numbers and braids without winding

If closed curves meet a chart in a pure braid no two strands of which wind about one another, then
straight strands in its place give curves with the same linking numbers: each strand of the second
curve is straightened on its own, with the others pushed out of reach, and the Gauss integral is
additive over the strands.
-/

noncomputable section

open scoped ContDiff
open Set Topology Filter Real
open Canon.BraidGroup (ofWord)

namespace Canon.BraidWord

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {c m : ℕ} {e : V → V} {w : BraidWord m} {g : Fin c → ℝ → V}

/-! ### Plane paths along which one strand turns about another -/

/-- The offset along the line of the strands at angle `θ`, equal to `d` at angle zero and never
further than one half on the other side. -/
def turnX (d θ : ℝ) : ℝ :=
  cos θ * (Real.sign d / 2 + (d - Real.sign d / 2) * smoothTransition (cos θ))

/-- The offset towards the back at angle `θ`. -/
def turnY (d θ : ℝ) : ℝ := Real.sign d * sin θ / 4

lemma turnX_zero (d : ℝ) : turnX d 0 = d := by
  simp [turnX, smoothTransition.one_of_one_le le_rfl]

lemma turnY_zero (d : ℝ) : turnY d 0 = 0 := by simp [turnY]

lemma turnX_weight {d : ℝ} (hd : 1 ≤ |d|) (θ : ℝ) :
    0 < d * (Real.sign d / 2 + (d - Real.sign d / 2) * smoothTransition (cos θ)) := by
  have h0 := smoothTransition.nonneg (cos θ)
  rcases le_abs'.1 hd with h | h
  · rw [Real.sign_of_neg (by linarith)]
    exact mul_pos_of_neg_of_neg (by linarith) (by nlinarith)
  · rw [Real.sign_of_pos (by linarith)]
    exact mul_pos (by linarith) (by nlinarith)

lemma turnX_mem {d : ℝ} (hd : 1 ≤ |d|) (θ : ℝ) :
    min d (-1 / 2) ≤ turnX d θ ∧ turnX d θ ≤ max d (1 / 2) := by
  have h0 := smoothTransition.nonneg (cos θ)
  have h1 := smoothTransition.le_one (cos θ)
  have c1 := cos_le_one θ
  have c0 := neg_one_le_cos θ
  rcases le_total (cos θ) 0 with hc | hc <;> rcases le_abs'.1 hd with h | h
  · rw [turnX, Real.sign_of_neg (by linarith), smoothTransition.zero_of_nonpos hc]
    exact ⟨(min_le_right _ _).trans (by linarith), le_max_of_le_right (by linarith)⟩
  · rw [turnX, Real.sign_of_pos (by linarith), smoothTransition.zero_of_nonpos hc]
    exact ⟨(min_le_right _ _).trans (by linarith), le_max_of_le_right (by linarith)⟩
  · rw [turnX, Real.sign_of_neg (by linarith)]
    have a : d ≤ -1 / 2 + (d - -1 / 2) * smoothTransition (cos θ) := by nlinarith
    have b : -1 / 2 + (d - -1 / 2) * smoothTransition (cos θ) ≤ 0 := by nlinarith
    exact ⟨(min_le_left _ _).trans (by nlinarith), le_max_of_le_right (by nlinarith)⟩
  · rw [turnX, Real.sign_of_pos (by linarith)]
    have a : 1 / 2 + (d - 1 / 2) * smoothTransition (cos θ) ≤ d := by nlinarith
    have b : 0 ≤ 1 / 2 + (d - 1 / 2) * smoothTransition (cos θ) := by nlinarith
    exact ⟨(min_le_right _ _).trans (by nlinarith), le_max_of_le_left (by nlinarith)⟩

lemma abs_turnY_le (d θ : ℝ) : |turnY d θ| ≤ 1 / 4 := by
  have h := abs_sin_le_one θ
  rw [turnY]
  rcases Real.sign_apply_eq d with e | e | e <;> rw [e] <;>
    simp only [abs_le] at h ⊢ <;> constructor <;> linarith

lemma contDiff_turnX (d : ℝ) : ContDiff ℝ ∞ (turnX d) :=
  contDiff_cos.mul (contDiff_const.add (contDiff_const.mul (smoothTransition.contDiff.comp
    contDiff_cos)))

/-- The straight segment from a vector in direction `θ` to the turned offset misses the origin. -/
lemma turn_combination_ne_zero {d r s : ℝ} (hd : 1 ≤ |d|) (hr : 0 < r) (h0 : 0 ≤ s) (h1 : s ≤ 1)
    (θ : ℝ) : (1 - s) * (d * r * cos θ) + s * turnX d θ ≠ 0 ∨
      (1 - s) * (d * r * sin θ) + s * turnY d θ ≠ 0 := by
  have hd0 : d ≠ 0 := fun h => by simp [h] at hd; linarith
  by_cases hs : sin θ = 0
  · refine Or.inl fun hz => ?_
    have hc : cos θ ≠ 0 := fun hc => by simpa [hs, hc] using sin_sq_add_cos_sq θ
    set k := Real.sign d / 2 + (d - Real.sign d / 2) * smoothTransition (cos θ)
    have hk : 0 < d * k := turnX_weight hd θ
    have hz' : cos θ * ((1 - s) * (d * r) + s * k) = 0 := by rw [← hz, turnX]; ring
    have hsum := (mul_eq_zero.1 hz').resolve_left hc
    have h3 : (1 - s) * (d * d * r) + s * (d * k) = 0 := by linear_combination d * hsum
    have : 0 < d * d * r := mul_pos (mul_self_pos.2 hd0) hr
    rcases h1.lt_or_eq with hs1 | rfl
    · nlinarith [mul_pos (sub_pos.2 hs1) this, mul_nonneg h0 hk.le]
    · linarith
  · refine Or.inr fun hz => ?_
    have hz' : sin θ * ((1 - s) * (d * r) + s * (Real.sign d / 4)) = 0 := by
      rw [← hz, turnY]; ring
    have hsum := (mul_eq_zero.1 hz').resolve_left hs
    have h3 : (1 - s) * (d * d * r) + s * (d * Real.sign d / 4) = 0 := by
      linear_combination d * hsum
    have hk : 0 < d * Real.sign d := mul_comm (Real.sign d) d ▸ Real.sign_mul_pos_of_ne_zero d hd0
    have : 0 < d * d * r := mul_pos (mul_self_pos.2 hd0) hr
    rcases h1.lt_or_eq with hs1 | rfl
    · nlinarith [mul_pos (sub_pos.2 hs1) this, mul_nonneg h0 hk.le]
    · linarith

/-! ### The angle between two strands -/

/-- A continuous real function that is an integral multiple of a full turn on a connected set is
constant there. -/
lemma eq_of_int_turns {s : Set ℝ} (hs : IsPreconnected s) {f : ℝ → ℝ} (hf : Continuous f) {a : ℝ}
    (ha : a ∈ s) (h : ∀ u ∈ s, ∃ n : ℤ, f u = f a + n * (2 * π)) {u : ℝ} (hu : u ∈ s) :
    f u = f a := by
  obtain ⟨n, hn⟩ := h u hu
  by_contra hne
  have hn0 : n ≠ 0 := fun h0 => hne (by simpa [h0] using hn)
  obtain ⟨x, hx, hfx⟩ : ∃ x ∈ s, f x = f a + (if 0 < n then 1 else -1) * π := by
    rcases lt_or_gt_of_ne hn0 with hneg | hpos
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
      refine hs.intermediate_value hu ha hf.continuousOn ⟨?_, ?_⟩ <;>
        simp only [if_neg hneg.not_gt] <;> nlinarith [Real.pi_pos]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hpos
      refine hs.intermediate_value ha hu hf.continuousOn ⟨?_, ?_⟩ <;>
        simp only [if_pos hpos] <;> nlinarith [Real.pi_pos]
  obtain ⟨k, hk⟩ := h x hx
  have e : ((if 0 < n then 1 else -1 : ℤ) : ℝ) = 2 * k := by
    have := Real.pi_ne_zero
    have h2 : ((if 0 < n then 1 else -1 : ℝ)) * π = 2 * k * π := by linarith
    simpa using mul_right_cancel₀ this h2
  have e' : (if 0 < n then 1 else -1 : ℤ) = 2 * k := by exact_mod_cast e
  split_ifs at e' <;> omega

open Complex in
/-- A strand of a pure word turns about another through an angle that is zero at and beyond
both ends when the braid turns no pair. -/
lemma exists_angle (w : BraidWord m) (hw : BraidGroup.toPerm (ofWord w) = 1)
    (ht : BraidGroup.pairTurn (ofWord w) = 1) (p q : Fin m) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ z ∉ Ioo (0 : ℝ) 1, φ z = 0) ∧
      (p ≠ q → ∀ z, ∃ r > 0,
        strand w p z 0 - strand w q z 0 = (((p : ℕ) : ℝ) - (q : ℕ)) * r * Real.cos (φ z) ∧
        strand w p z 1 - strand w q z 1 = (((p : ℕ) : ℝ) - (q : ℕ)) * r * Real.sin (φ z)) := by
  by_cases h : p = q
  · exact ⟨0, contDiff_const, fun _ _ => rfl, fun hn => absurd h hn⟩
  obtain ⟨L, hLc, hLe, hLk⟩ := exists_log_strandDiff w h
  have hdiff : ContDiff ℝ ∞ (strandDiff w p q) := by
    have hs : ∀ r j, ContDiff ℝ ∞ fun u : ℝ => strand w r (1 - u / w.length) j := fun r j =>
      contDiff_euclidean.1 ((contDiff_strand w r).comp
        (contDiff_const.sub (contDiff_id.div_const _))) j
    rcases (Nat.cast_nonneg w.length : (0 : ℝ) ≤ _).eq_or_lt with hlen | hlen
    · obtain rfl : w = [] := List.eq_nil_of_length_eq_zero (by exact_mod_cast hlen.symm)
      rw [show strandDiff ([] : BraidWord m) p q = fun _ => strandDiff ([] : BraidWord m) p q 0 from
        funext fun u => by simp [strandDiff, strandX, strandY]]
      exact contDiff_const
    · have e : strandDiff w p q = fun u =>
          ((strand w p (1 - u / w.length) 0 - strand w q (1 - u / w.length) 0 : ℝ) : ℂ) +
            ((strand w p (1 - u / w.length) 1 - strand w q (1 - u / w.length) 1 : ℝ) : ℂ) * I := by
        funext u
        simp [strandDiff, strand, Complex.mk_eq_add_mul_I, mul_div_cancel₀ _ hlen.ne']
      rw [e]
      exact (Complex.ofRealCLM.contDiff.comp ((hs p 0).sub (hs q 0))).add
        ((Complex.ofRealCLM.contDiff.comp ((hs p 1).sub (hs q 1))).mul contDiff_const)
  have hL : ContDiff ℝ ∞ L := contDiff_of_exp_eq hLc hdiff hLe
  set d : ℝ := ((p : ℕ) : ℝ) - (q : ℕ) with hd
  have hd0 : d ≠ 0 := fun h0 =>
      by have := one_le_abs_natCast_sub h; rw [← hd, h0] at this; norm_num at this
  have hval : ∀ u : ℝ, (u ≤ 0 ∨ (w.length : ℝ) ≤ u) → strandDiff w p q u = d := by
    rintro u (hu | hu)
    · simp [strandDiff, strandX_above w _ hu, strandY_above w _ hu, Complex.ext_iff, hd]
    · simp [strandDiff, strandX_below w _ hu, strandY_below w _ hu, hw, Complex.ext_iff, hd]
  have hend : (L w.length).im = (L 0).im := by
    have := hLk 0
    simp [ht] at this
    linarith
  have hconst : ∀ u : ℝ, (u ≤ 0 ∨ (w.length : ℝ) ≤ u) → (L u).im = (L 0).im := by
    have hint : ∀ a u : ℝ, strandDiff w p q u = strandDiff w p q a →
        ∃ n : ℤ, (L u).im = (L a).im + n * (2 * π) := fun a u hu => by
      obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 (((hLe u).trans hu).trans (hLe a).symm)
      exact ⟨n, by simp [hn]⟩
    rintro u (hu | hu)
    · exact eq_of_int_turns (f := fun v => (L v).im) isPreconnected_Iic
        (continuous_im.comp hLc) self_mem_Iic
        (fun v hv => hint 0 v (by rw [hval v (Or.inl hv), hval 0 (Or.inl le_rfl)])) hu
    · exact (eq_of_int_turns (f := fun v => (L v).im) isPreconnected_Ici
        (continuous_im.comp hLc) self_mem_Ici
        (fun v hv => hint _ v (by rw [hval v (Or.inr hv), hval _ (Or.inr le_rfl)])) hu).trans hend
  refine ⟨fun z => (L (w.length * (1 - z))).im - (L 0).im,
    ((imCLM.contDiff.comp (hL.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))).sub
      contDiff_const), fun z hz => ?_, fun _ z => ?_⟩
  · rw [sub_eq_zero]
    simp only [mem_Ioo, not_and_or, not_lt] at hz
    refine hconst _ ?_
    rcases hz with hz | hz
    · exact Or.inr (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith))
    · exact Or.inl (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith))
  · set u := (w.length : ℝ) * (1 - z) with hu
    refine ⟨Real.exp ((L u).re - (L 0).re), Real.exp_pos _, ?_⟩
    have key : strandDiff w p q u = d * exp (L u - L 0) := by
      rw [Complex.exp_sub, hLe, hLe 0, hval 0 (Or.inl le_rfl), mul_div_cancel₀]
      simpa using hd0
    have hre := congrArg Complex.re key
    have him := congrArg Complex.im key
    simp [Complex.exp_re, Complex.exp_im, strandDiff] at hre him
    simp only [strand, Matrix.cons_val_zero, Matrix.cons_val_one, ← hu]
    exact ⟨by rw [hre]; ring, by rw [him]; ring⟩

/-! ### Replacing the strands on two of the curves -/

/-- The strand in position `p` lies on the curve `i`. -/
def Carries (e : V → V) (w : BraidWord m) (g : Fin c → ℝ → V) (i : Fin c) (p : Fin m) : Prop :=
  ∀ z ∈ Icc (0 : ℝ) 1, e (strand w p z) ∈ range (g i)

/-- Conditions on strands put in place of the braid on the curves `i` and `j`. -/
structure IsAdmissible (e : V → V) (w : BraidWord m) (g : Fin c → ℝ → V) (i j : Fin c)
    (P : Fin m → ℝ → V) : Prop where
  height : ∀ p z, P p z 2 = z
  mem_box : ∀ p, ∀ z ∈ Icc (0 : ℝ) 1, P p z ∈ box m
  apply_ne : ∀ p q, Carries e w g i p → Carries e w g j q → ∀ z ∈ Icc (0 : ℝ) 1, P p z ≠ P q z

/-- The Gauss integral of the curves `i` and `j` with the strands replaced. -/
def relinkedIntegral (e : V → V) (w : BraidWord m) (g : Fin c → ℝ → V) (i j : Fin c)
    (P : Fin m → ℝ → V) : ℝ :=
  gaussLinkingIntegral (fun t => relink e (strand w) P (g i t))
    fun t => relink e (strand w) P (g j t)

namespace SeesBraid

lemma isClosed_range (h : SeesBraid e w g) (i : Fin c) : IsClosed (range (g i)) := by
  have hr : range (g i) = g i '' Icc 0 (0 + 1) :=
    ((h.periodic i).image_Icc one_pos 0).symm
  rw [hr]
  exact (isCompact_Icc.image (h.contDiff i).continuous).isClosed

lemma carries_unique (h : SeesBraid e w g) {i j : Fin c} {p : Fin m} (hi : Carries e w g i p)
    (hj : Carries e w g j p) : i = j := by
  obtain ⟨s, hs⟩ := hi 0 (by simp)
  obtain ⟨t, ht⟩ := hj 0 (by simp)
  exact (h.injective i j s t (hs.trans ht.symm)).1

lemma carries_of_mem (h : SeesBraid e w g) {i : Fin c} {p : Fin m} {z : ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1) (hmem : e (strand w p z) ∈ range (g i)) : Carries e w g i p := by
  set A := (fun y => e (strand w p y)) '' Icc (0 : ℝ) 1 with hA
  have hpre : IsPreconnected A := isPreconnected_Icc.image _
    (h.contDiff_map.continuous.comp (contDiff_strand w p).continuous).continuousOn
  set others : Set V := ⋃ k ∈ {k : Fin c | k ≠ i}, range (g k)
  have hcl : IsClosed others := (Set.toFinite _).isClosed_biUnion fun k _ => h.isClosed_range k
  have hsub : A ⊆ range (g i) ∪ others := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 (h.inter_box.superset ⟨_, mem_iUnion.2 ⟨p, y, hy, rfl⟩, rfl⟩).1
    rcases eq_or_ne k i with rfl | hki
    · exact Or.inl hk
    · exact Or.inr (mem_iUnion₂.2 ⟨k, hki, hk⟩)
  have hdisj : A ∩ (range (g i) ∩ others) = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨s, hs⟩ := hx.2.1
    obtain ⟨k, hk, t, ht⟩ := mem_iUnion₂.1 hx.2.2
    exact hk (h.injective i k s t (hs.trans ht.symm)).1.symm
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hpre _ _ (h.isClosed_range i) hcl hsub
    hdisj with hA | hA
  · exact fun y hy => hA ⟨y, hy, rfl⟩
  · exact absurd (hA ⟨z, hz, rfl⟩) fun hx => (eq_empty_iff_forall_notMem.1 hdisj _)
      ⟨⟨z, hz, rfl⟩, hmem, hx⟩

lemma relink_congr (h : SeesBraid e w g) {i : Fin c} {P P' : Fin m → ℝ → V}
    (hPP : ∀ p, Carries e w g i p → P p = P' p) (t : ℝ) :
    relink e (strand w) P (g i t) = relink e (strand w) P' (g i t) := by
  rcases h.inside_or_outside i t with ⟨p, z, hz, ht⟩ | ht
  · rw [ht, h.relink_strand _ _ hz, h.relink_strand _ _ hz,
      hPP p (h.carries_of_mem hz ⟨t, ht⟩)]
  · rw [relink_of_notMem _ ht, relink_of_notMem _ ht]

lemma areDisjointLoops_relink (h : SeesBraid e w g) {i j : Fin c} (hij : i ≠ j)
    {P : Fin m → ℝ → V} (hP : IsAdmissible e w g i j P)
    (hs : ∀ p, ContDiff ℝ ∞ (P p))
    (hout : ∀ p, ∀ z ∉ Ioo (0 : ℝ) 1, P p z = strand ([] : BraidWord m) p z) :
    AreDisjointLoops (fun t => relink e (strand w) P (g i t))
      fun t => relink e (strand w) P (g j t) := by
  have hsm : ∀ k, ContDiff ℝ 1 fun t => relink e (strand w) P (g k t) := fun k =>
    ((h.contDiff_relink (P := fun _ => P) (fun p => (hs p).comp contDiff_snd) (fun _ => hout)
      k).comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun t : ℝ => ((0 : ℝ), t))).of_le
      (by simp)
  refine ⟨hsm i, hsm j, h.relink_periodic P i, h.relink_periodic P j, fun s t he => ?_⟩
  rcases h.inside_or_outside i s with ⟨p, z, hz, hs'⟩ | hs' <;>
    rcases h.inside_or_outside j t with ⟨q, z', hz', ht'⟩ | ht'
  · rw [hs', ht', h.relink_strand _ _ hz, h.relink_strand _ _ hz'] at he
    have he' := h.isOpenEmbedding.injective he
    obtain rfl : z = z' := (hP.height p z).symm.trans
      ((congrArg (fun x : V => x 2) he').trans (hP.height q z'))
    exact hP.apply_ne p q (h.carries_of_mem hz ⟨s, hs'⟩) (h.carries_of_mem hz ⟨t, ht'⟩) z hz he'
  · rw [hs', h.relink_strand _ _ hz, relink_of_notMem _ ht'] at he
    exact ht' ⟨_, hP.mem_box p z hz, he⟩
  · rw [ht', h.relink_strand _ _ hz', relink_of_notMem _ hs'] at he
    exact hs' ⟨_, hP.mem_box q z' hz', he.symm⟩
  · rw [relink_of_notMem _ hs', relink_of_notMem _ ht'] at he
    exact hij (h.injective i j s t he).1

/-- The integral does not change along a smooth family of admissible strands. -/
lemma relinkedIntegral_eq_of_family (h : SeesBraid e w g) {i j : Fin c} (hij : i ≠ j)
    (P : ℝ → Fin m → ℝ → V) (hs : ∀ p, ContDiff ℝ ∞ fun x : ℝ × ℝ => P x.1 p x.2)
    (hout : ∀ s p, ∀ z ∉ Ioo (0 : ℝ) 1, P s p z = strand ([] : BraidWord m) p z)
    (hP : ∀ s ∈ Icc (0 : ℝ) 1, IsAdmissible e w g i j (P s)) :
    relinkedIntegral e w g i j (P 0) = relinkedIntegral e w g i j (P 1) := by
  have hsm : ∀ k, Continuous (fun x : Icc (0 : ℝ) 1 × ℝ => relink e (strand w) (P x.1) (g k x.2)) ∧
      Continuous fun x : Icc (0 : ℝ) 1 × ℝ =>
        deriv (fun t => relink e (strand w) (P x.1) (g k t)) x.2 := by
    intro k
    have hF := h.contDiff_relink hs hout k
    set F := fun x : ℝ × ℝ => relink e (strand w) (P x.1) (g k x.2) with hFdef
    have hd : ∀ s t : ℝ, deriv (fun u => F (s, u)) t = fderiv ℝ F (s, t) ((0 : ℝ), 1) :=
      fun s t => ((hF.differentiable (by simp) (s, t)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))).deriv
    have hincl : Continuous fun x : Icc (0 : ℝ) 1 × ℝ => ((x.1 : ℝ), x.2) :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    refine ⟨hF.continuous.comp hincl, ?_⟩
    simp only [hFdef] at hd
    simp only [hd]
    exact ((hF.continuous_fderiv (by simp)).comp hincl).clm_apply continuous_const
  exact gaussLinkingIntegral_eq_of_homotopy (X := Icc (0 : ℝ) 1)
    (Γ := fun s t => relink e (strand w) (P s) (g i t))
    (Δ := fun s t => relink e (strand w) (P s) (g j t)) (hsm i).1 (hsm i).2 (hsm j).1 (hsm j).2
    (fun s => h.areDisjointLoops_relink hij (hP s s.2)
      (fun p => (hs p).comp (contDiff_const.prodMk contDiff_id)) (hout s))
    ⟨0, by simp⟩ ⟨1, by simp⟩

lemma eventuallyEq_relink (h : SeesBraid e w g) {j : Fin c} {t₀ : ℝ} {q : Fin m} {z₀ : ℝ}
    (ht₀ : g j t₀ = e (strand w q z₀)) {P P' : Fin m → ℝ → V} (hPP : P q = P' q) :
    (fun t => relink e (strand w) P (g j t)) =ᶠ[𝓝 t₀]
      fun t => relink e (strand w) P' (g j t) := by
  obtain ⟨y, -, -, hev⟩ := h.exists_chart ht₀
  filter_upwards [hev] with t ⟨hge, hin, _⟩
  by_cases hb : y t ∈ box m
  · rw [hge, hin hb, h.relink_strand _ _ hb.2.2, h.relink_strand _ _ hb.2.2, hPP]
  · have : g j t ∉ e '' box m := fun ⟨a, ha, hae⟩ =>
      hb (h.isOpenEmbedding.injective (hae.trans hge) ▸ ha)
    rw [relink_of_notMem _ this, relink_of_notMem _ this]

/-- The integral is additive in the strands of the second curve. -/
lemma relinkedIntegral_sum (h : SeesBraid e w g) {i j : Fin c} (hij : i ≠ j)
    (P P₀ : Fin m → ℝ → V) (Pq : Fin m → Fin m → ℝ → V)
    (hi₀ : ∀ p, Carries e w g i p → P₀ p = P p)
    (hiq : ∀ q p, Carries e w g i p → Pq q p = P p)
    (hjq : ∀ q p, Carries e w g j p → Pq q p = if p = q then P p else P₀ p)
    (ha : ∀ F, F = P ∨ F = P₀ ∨ (∃ q, F = Pq q) → IsAdmissible e w g i j F ∧
      (∀ p, ContDiff ℝ ∞ (F p)) ∧ ∀ p, ∀ z ∉ Ioo (0 : ℝ) 1, F p z = strand ([] : BraidWord m) p z) :
    relinkedIntegral e w g i j P - relinkedIntegral e w g i j P₀ =
      ∑ q, (relinkedIntegral e w g i j (Pq q) - relinkedIntegral e w g i j P₀) := by
  set J : (Fin m → ℝ → V) → ℝ → ℝ := fun F t => ∫ s in (0 : ℝ)..1, GaussIntegral.density
    (fun u => relink e (strand w) F (g i u)) (fun u => relink e (strand w) F (g j u)) s t with hJ
  have hc : ∀ F, F = P ∨ F = P₀ ∨ (∃ q, F = Pq q) → IntervalIntegrable (J F)
      MeasureTheory.volume 0 1 :=
    fun F hF => by
      obtain ⟨h1, h2, h3⟩ := ha F hF
      obtain ⟨l1, l2, -, -, l5⟩ := h.areDisjointLoops_relink hij h1 h2 h3
      exact (GaussIntegral.continuous_inner_integral l1 l2 l5).intervalIntegrable 0 1
  have hloc : ∀ t F F', (∀ p, Carries e w g i p → F p = P p) →
      (∀ p, Carries e w g i p → F' p = P p) →
      ((fun u => relink e (strand w) F (g j u)) =ᶠ[𝓝 t]
        fun u => relink e (strand w) F' (g j u)) → J F t = J F' t := fun t F F' hF hF' hev => by
    simp only [hJ, GaussIntegral.density, h.relink_congr hF, h.relink_congr hF', hev.deriv_eq,
      hev.eq_of_nhds]
  have key : ∀ t, J P t - J P₀ t = ∑ q, (J (Pq q) t - J P₀ t) := fun t => by
    rcases h.inside_or_outside j t with ⟨q₀, z, hz, ht⟩ | ht
    · have hq₀ := h.carries_of_mem hz ⟨t, ht⟩
      rw [Finset.sum_eq_single q₀ (fun q _ hq => ?_) (by simp)]
      · rw [hloc t P (Pq q₀) (fun p _ => rfl) (hiq q₀)
          (h.eventuallyEq_relink ht (by rw [hjq q₀ q₀ hq₀, if_pos rfl]))]
      · rw [hloc t (Pq q) P₀ (hiq q) hi₀
          (h.eventuallyEq_relink ht (by rw [hjq q q₀ hq₀, if_neg hq.symm])), sub_self]
    · have hev : ∀ F F' : Fin m → ℝ → V, (fun u => relink e (strand w) F (g j u)) =ᶠ[𝓝 t]
          fun u => relink e (strand w) F' (g j u) := fun F F' => by
        filter_upwards [(h.contDiff j).continuous.continuousAt (((isCompact_box m).image
          h.contDiff_map.continuous).isClosed.isOpen_compl.mem_nhds ht)] with u hu
        rw [relink_of_notMem _ hu, relink_of_notMem _ hu]
      rw [hloc t P P₀ (fun p _ => rfl) hi₀ (hev _ _), sub_self,
        Finset.sum_eq_zero fun q _ => sub_eq_zero.2 (hloc t (Pq q) P₀ (hiq q) hi₀ (hev _ _))]
  simp only [relinkedIntegral, gaussLinkingIntegral_eq_density, ← mul_sub, ← Finset.mul_sum]
  congr 1
  rw [← intervalIntegral.integral_sub (hc P (.inl rfl)) (hc P₀ (.inr (.inl rfl))),
    intervalIntegral.integral_congr fun t _ => key t, intervalIntegral.integral_finsetSum
      fun q _ => (hc _ (.inr (.inr ⟨q, rfl⟩))).sub (hc P₀ (.inr (.inl rfl)))]
  exact Finset.sum_congr rfl fun q _ =>
    intervalIntegral.integral_sub (hc _ (.inr (.inr ⟨q, rfl⟩))) (hc P₀ (.inr (.inl rfl)))

end SeesBraid

end Canon.BraidWord
