/-
Tangles whose diagram reads as the empty word: every level is regular, so the tangle is a bundle
of strands that run from face to face; two such tangles with the same word of signs on the bottom
line are isotopic with free ends, and so are their blackboard framings.
-/
import Canon.Lemmas.Tangle.FreeSegment
import Canon.Lemmas.Tangle.MorseWord
import Canon.Lemmas.Tangle.EndInvariants
import Canon.Lemmas.Tangle.Box
import Canon.Lemmas.Tangle.CollaredCurves
import Canon.Lemmas.Tangle.IdentityLaw
import Canon.Lemmas.Analysis.MorseReparam

/-!
# Tangles with the empty word

A tangle whose diagram reads as the empty word (`TangleB.IsMorseWord T []`) has no node: every
level of its box is regular. Such a tangle is a *bundle of strands*: it has no closed
component, the height is strictly monotone along every arc, which therefore joins the two
faces of the box, and different arcs never meet over a point of the plane.

* `TangleB.IsBundle`, `TangleB.IsMorseWord.isBundle`: the bundle of strands of the empty word.
* `TangleB.IsLevelBundle`, `TangleB.IsBundle.exists_isLevelBundle`: a bundle of strands
  parametrised by the height.
* `TangleB.IsLevelBundle.exists_perm`: two level bundles with the same word of signs on the
  bottom line are matched, strand by strand, from left to right.
* `TangleB.IsLevelBundle.exists_isSmoothFamily`: the straight-line family between two matched
  level bundles in one box.
* `TangleB.IsBundle.freeEndIsotopic`, `FramedTangleB.freeEndIsotopic_of_isBundle`: two bundles of
  strands with the same word of signs on the bottom line are isotopic with free ends; the same
  for framed tangles with the blackboard framing.
* `TangleB.freeEndIsotopic_of_isMorseWord_nil`,
  `FramedTangleB.freeEndIsotopic_of_isMorseWord_nil`: two tangles with the empty word and the
  same word of signs on the bottom line are isotopic with free ends; the same for framed tangles
  with the blackboard framing.
-/

open Set Autonomous.WordCat
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

/-! ### The empty word: a bundle of strands -/

/-- Every level of a tangle whose diagram reads as the empty word is regular. -/
theorem IsMorseWord.exists_isLevelWord {T : TangleB a c} (h : T.IsMorseWord []) {z : ℝ}
    (hz : z ∈ Icc (0 : ℝ) T.height) : ∃ l, T.IsLevelWord 0 T.width z l := by
  obtain ⟨zs, ws, -, -, hf, hw, hrest⟩ := h
  have hzs : zs = [] := by
    cases hf with
    | nil => rfl
    | cons h1 h2 =>
      exfalso
      rcases h1 with ⟨-, s, -, rfl⟩ | ⟨m, hm, -⟩
      · simp at hw
      · simp at hm
  subst hzs
  exact (hrest z hz List.not_mem_nil).1

/-- A tangle is a *bundle of strands* when it has no closed component, the height has
non-zero derivative at every point of every arc, and two points of different arcs never lie
over the same point of the plane. -/
def IsBundle (T : TangleB a c) : Prop :=
  c = 0 ∧ (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (deriv (T.arc i) t).2.2 ≠ 0) ∧
  ∀ i i', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
    (T.arc i t).2.2 = (T.arc i' t').2.2 → (T.arc i t).1 = (T.arc i' t').1 → i = i'

/-- At a regular level of the whole box, a point of the tangle is a regular point of the
height. -/
theorem IsLevelWord.snd_snd_ne_zero {T : TangleB a c} {z : ℝ} {l : List Bool}
    (h : T.IsLevelWord 0 T.width z l) {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ T.jets)
    (hz : j.1.2.2 = z) (hx : j.1.1 ∈ Ioo (0 : ℝ) T.width) : j.2.2.2 ≠ 0 := by
  obtain ⟨-, js, hmem, -, hreg, -⟩ := h
  exact hreg j ((hmem j).2 ⟨hj, hz, hx.1, hx.2⟩)

/-- At a regular level of the whole box, two points of the tangle over the same point of the
plane are equal. -/
theorem IsLevelWord.eq_of_fst_eq {T : TangleB a c} {z : ℝ} {l : List Bool}
    (h : T.IsLevelWord 0 T.width z l) {j j' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ T.jets)
    (hj' : j' ∈ T.jets) (hz : j.1.2.2 = z) (hz' : j'.1.2.2 = z)
    (hx : j.1.1 ∈ Ioo (0 : ℝ) T.width) (hxx : j.1.1 = j'.1.1) : j = j' := by
  obtain ⟨-, js, hmem, hpw, -, -⟩ := h
  have h1 : j ∈ js := (hmem j).2 ⟨hj, hz, hx.1, hx.2⟩
  have h2 : j' ∈ js := (hmem j').2 ⟨hj', hz', hxx ▸ hx.1, hxx ▸ hx.2⟩
  have hne : js.Pairwise fun x y => x.1.1 ≠ y.1.1 := hpw.imp fun hlt => ne_of_lt hlt
  have : Std.Symm fun x y : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => x.1.1 ≠ y.1.1 :=
    ⟨fun _ _ h => h.symm⟩
  by_contra hjj
  exact hne.forall h1 h2 hjj hxx

/-- A tangle whose diagram reads as the empty word is a bundle of strands. -/
theorem IsMorseWord.isBundle {T : TangleB a c} (h : T.IsMorseWord []) : T.IsBundle := by
  refine ⟨?_, fun i t ht => ?_, fun i i' t ht t' ht' hz hx => ?_⟩
  · -- a closed curve has a critical point of the height
    by_contra hc
    obtain ⟨j⟩ : Nonempty (Fin c) := ⟨⟨0, Nat.pos_of_ne_zero hc⟩⟩
    have hd : Differentiable ℝ (T.circle j) := (T.circle_contDiff j).differentiable (by simp)
    have hd2 : Differentiable ℝ fun s => (T.circle j s).2.2 := fun s =>
      (hd s).snd.snd
    obtain ⟨t, ht, h0⟩ := exists_deriv_eq_zero (f := fun s => (T.circle j s).2.2) zero_lt_one
      hd2.continuous.continuousOn (by
        show (T.circle j 0).2.2 = (T.circle j 1).2.2
        have := T.circle_periodic j 0
        rw [zero_add] at this
        rw [this])
    have hbox := T.circle_mem_openBox j t
    obtain ⟨l, hl⟩ := h.exists_isLevelWord (z := (T.circle j t).2.2)
      ⟨hbox.2.2.2.2.1.le, hbox.2.2.2.2.2.le⟩
    refine hl.snd_snd_ne_zero (j := (T.circle j t, deriv (T.circle j) t))
      (Or.inr ⟨j, t, rfl⟩) rfl ⟨hbox.1, hbox.2.1⟩ ?_
    show (deriv (T.circle j) t).2.2 = 0
    rw [Curve.deriv_snd_snd (hd t)]
    exact h0
  · obtain ⟨l, hl⟩ := h.exists_isLevelWord (T.arc_snd_snd_mem_Icc i ht)
    exact hl.snd_snd_ne_zero (j := (T.arc i t, deriv (T.arc i) t)) (Or.inl ⟨i, t, ht, rfl⟩) rfl
      (T.arc_fst_mem_Ioo i ht)
  · obtain ⟨l, hl⟩ := h.exists_isLevelWord (T.arc_snd_snd_mem_Icc i ht)
    have e := hl.eq_of_fst_eq (j := (T.arc i t, deriv (T.arc i) t))
      (j' := (T.arc i' t', deriv (T.arc i') t')) (Or.inl ⟨i, t, ht, rfl⟩)
      (Or.inl ⟨i', t', ht', rfl⟩) rfl hz.symm (T.arc_fst_mem_Ioo i ht) hx
    exact (T.arc_injective i i' t ht t' ht' (congrArg Prod.fst e)).1

/-- A rescaling of the box of a bundle of strands gives a bundle of strands. -/
theorem IsBundle.rescale {T : TangleB a c} (h : T.IsBundle) {f g : ℝ → ℝ} (hf : IsIncrDiffeo f)
    (hg : IsIncrDiffeo g) (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
    (T.rescale f g hf hg hf0 hg0).IsBundle := by
  obtain ⟨hc, hd, hx⟩ := h
  refine ⟨hc, fun i t ht => ?_, fun i i' t ht t' ht' hz hxx => ?_⟩
  · have hγ : HasDerivAt (T.arc i) (deriv (T.arc i) t) t :=
      (((T.arc_contDiff i).differentiable (by simp)) t).hasDerivAt
    show (deriv (fun t => (f (T.arc i t).1, (T.arc i t).2.1, g (T.arc i t).2.2)) t).2.2 ≠ 0
    rw [(hasDerivAt_scale (hf.hasDerivAt _) (hg.hasDerivAt _) hγ).deriv]
    exact mul_ne_zero (hg.deriv_pos _).ne' (hd i t ht)
  · exact hx i i' t ht t' ht' (hg.strictMono.injective hz) (hf.strictMono.injective hxx)

/-! ### The direction of the strands of a bundle -/

/-- Every arc of a bundle of strands runs from one face of the box to the other, and the
height is strictly monotone along it: it descends from the top face to the bottom face when
`d` holds, and ascends from the bottom face to the top face otherwise. -/
theorem IsBundle.exists_direction {T : TangleB a c} (h : T.IsBundle) (i : Fin a) :
    ∃ d : Bool, (T.arc i 0).2.2 = (if d then T.height else 0) ∧
      (T.arc i 1).2.2 = (if d then 0 else T.height) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, 0 < (if d then -1 else 1) * (deriv (T.arc i) t).2.2 := by
  have hd : Differentiable ℝ (T.arc i) := (T.arc_contDiff i).differentiable (by simp)
  have hz : ∀ t, HasDerivAt (fun s => (T.arc i s).2.2) (deriv (T.arc i) t).2.2 t := fun t =>
    (hd t).hasDerivAt.snd.snd
  have hzc : ContinuousOn (fun s => (T.arc i s).2.2) (Icc (0 : ℝ) 1) := fun t _ =>
    (hz t).continuousAt.continuousWithinAt
  have hcont : Continuous fun t => (deriv (T.arc i) t).2.2 :=
    continuous_snd.comp (continuous_snd.comp ((T.arc_contDiff i).continuous_deriv (by simp)))
  have h0 := (T.arc_zero_mem i).2.2.2
  have h1 := (T.arc_one_mem i).2.2.2
  have hpos := T.height_pos
  have hint : interior (Icc (0 : ℝ) 1) ⊆ Icc (0 : ℝ) 1 := interior_subset
  rcases forall_pos_or_forall_neg_of_ne_zero hcont (h.2.1 i) with hp | hn
  · have hmono : StrictMonoOn (fun s => (T.arc i s).2.2) (Icc (0 : ℝ) 1) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 1) hzc fun t ht => by
        rw [(hz t).deriv]
        exact hp t (hint ht)
    have hlt : (T.arc i 0).2.2 < (T.arc i 1).2.2 :=
      hmono (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
    refine ⟨false, ?_, ?_, fun t ht => by simpa using hp t ht⟩
    · rcases h0 with h0 | h0
      · simpa using h0
      · rcases h1 with h1 | h1 <;> rw [h0, h1] at hlt <;> linarith
    · rcases h1 with h1 | h1
      · rcases h0 with h0 | h0 <;> rw [h0, h1] at hlt <;> linarith
      · simpa using h1
  · have hanti : StrictAntiOn (fun s => (T.arc i s).2.2) (Icc (0 : ℝ) 1) :=
      strictAntiOn_of_deriv_neg (convex_Icc 0 1) hzc fun t ht => by
        rw [(hz t).deriv]
        exact hn t (hint ht)
    have hlt : (T.arc i 1).2.2 < (T.arc i 0).2.2 :=
      hanti (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
    refine ⟨true, ?_, ?_, fun t ht => by simpa using hn t ht⟩
    · rcases h0 with h0 | h0
      · rcases h1 with h1 | h1 <;> rw [h0, h1] at hlt <;> linarith
      · simpa using h0
    · rcases h1 with h1 | h1
      · simpa using h1
      · rcases h0 with h0 | h0 <;> rw [h0, h1] at hlt <;> linarith

/-! ### Parametrisation by the height -/

/-- A tangle without closed components is a *level bundle* with the directions `d` when its
arcs are parametrised by the height - the arc `i` descends at constant vertical speed from the
top face to the bottom face when `d i` holds, and ascends at constant vertical speed from the
bottom face to the top face otherwise - and two points of different arcs never lie over the
same point of the plane. -/
def IsLevelBundle (T : TangleB a 0) (d : Fin a → Bool) : Prop :=
  (∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
    (T.arc i t).2.2 = if d i then T.height * (1 - t) else T.height * t) ∧
  ∀ i i', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
    (T.arc i t).2.2 = (T.arc i' t').2.2 → (T.arc i t).1 = (T.arc i' t').1 → i = i'

/-- Every bundle of strands can be parametrised by the height. -/
theorem IsBundle.exists_isLevelBundle {T : TangleB a 0} (h : T.IsBundle) :
    ∃ (T' : TangleB a 0) (d : Fin a → Bool), T.IsReparam T' ∧ T'.IsLevelBundle d := by
  choose d hd0 hd1 hdpos using h.exists_direction
  have hh := T.height_pos
  -- the normalised height along the arcs, increasing from `0` to `1`
  have key : ∀ i, ∃ φ : ℝ → ℝ, IsIncrDiffeo φ ∧ φ 0 = 0 ∧ φ 1 = 1 ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      (T.arc i (φ t)).2.2 = if d i then T.height * (1 - t) else T.height * t := by
    intro i
    have hsm : ContDiff ℝ ∞ fun t => (T.arc i t).2.2 := (T.arc_contDiff i).snd.snd
    have hder : ∀ t, HasDerivAt (fun s => (T.arc i s).2.2) (deriv (T.arc i) t).2.2 t := fun t =>
      (((T.arc_contDiff i).differentiable (by simp)) t).hasDerivAt.snd.snd
    obtain ⟨φ, hφ, φ0, φ1, hinv⟩ := MorseReparam.exists_isIncrDiffeo_comp_eq_of_deriv_pos
      (f := fun t => t) (g := fun t => (if d i then 1 else 0) +
        (if d i then -1 else 1) * ((T.arc i t).2.2 / T.height))
      contDiff_id (contDiff_const.add (contDiff_const.mul (hsm.div_const _)))
      zero_le_one zero_le_one (fun t _ => by simp)
      (fun t ht => by
        have hd' : HasDerivAt (fun t => (if d i then (1 : ℝ) else 0) +
            (if d i then -1 else 1) * ((T.arc i t).2.2 / T.height))
            ((if d i then -1 else 1) * ((deriv (T.arc i) t).2.2 / T.height)) t :=
          (((hder t).div_const T.height).const_mul _).const_add _
        rw [hd'.deriv, ← mul_div_assoc]
        exact div_pos (hdpos i t ht) hh)
      (by
        show (0 : ℝ) = (if d i then (1 : ℝ) else 0) +
          (if d i then -1 else 1) * ((T.arc i 0).2.2 / T.height)
        rw [hd0 i]
        cases d i <;> simp [hh.ne'])
      (by
        show (1 : ℝ) = (if d i then (1 : ℝ) else 0) +
          (if d i then -1 else 1) * ((T.arc i 1).2.2 / T.height)
        rw [hd1 i]
        cases d i <;> simp [hh.ne'])
    refine ⟨φ, hφ, φ0, φ1, fun t ht => ?_⟩
    have e := (hinv t ht).symm
    cases hdi : d i
    · rw [hdi] at e
      simp only [Bool.false_eq_true, if_false, zero_add, one_mul] at e ⊢
      rw [div_eq_iff hh.ne'] at e
      rw [e, mul_comm]
    · rw [hdi] at e
      simp only [if_true] at e ⊢
      have e2 : (T.arc i (φ t)).2.2 / T.height = 1 - t := by linarith
      rw [div_eq_iff hh.ne'] at e2
      rw [e2, mul_comm]
  choose φ hφ φ0 φ1 hheight using key
  have hR : T.IsReparamOf T.width T.height (fun i t => T.arc i (φ i t)) T.circle :=
    ⟨Equiv.refl _, Equiv.refl _, φ, fun _ t => t, rfl, rfl,
      fun i => ⟨hφ i, φ0 i, φ1 i, fun t _ => rfl⟩,
      fun j => ⟨isIncrDiffeo_id, fun _ => rfl, fun _ => rfl⟩⟩
  have hsmooth : ∀ i, ContDiff ℝ ∞ fun t => T.arc i (φ i t) := fun i =>
    (T.arc_contDiff i).comp (hφ i).contDiff
  refine ⟨mkOfReparam T.width T.height (fun i t => T.arc i (φ i t)) T.circle hsmooth ⟨T, hR⟩, d,
    isReparam_mkOfReparam hsmooth ⟨T, hR⟩ hR, fun i t ht => hheight i t ht,
    fun i i' t ht t' ht' hz hx => ?_⟩
  exact h.2.2 i i' _ ((hφ i).mem_Icc (φ0 i) (φ1 i) ht) _ ((hφ i').mem_Icc (φ0 i') (φ1 i') ht') hz hx

/-! ### The strands of a level bundle from left to right -/

/-- In a level bundle with the directions `d`, the end point `(i, b)` lies on the top face
exactly when `b` is not `d i`: the bottom end point of the arc `i` is `(i, d i)`. -/
theorem IsLevelBundle.isTopEnd_iff {T : TangleB a 0} {d : Fin a → Bool} (h : T.IsLevelBundle d)
    (e : Fin a × Bool) : T.IsTopEnd e ↔ e.2 = !d e.1 := by
  obtain ⟨i, b⟩ := e
  have hh := T.height_pos
  have h0 := h.1 i 0 (left_mem_Icc.2 zero_le_one)
  have h1 := h.1 i 1 (right_mem_Icc.2 zero_le_one)
  cases b
  · show (T.arc i 0).2.2 = T.height ↔ false = !d i
    rw [h0]
    cases d i <;> simp [hh.ne]
  · show (T.arc i 1).2.2 = T.height ↔ true = !d i
    rw [h1]
    cases d i <;> simp [hh.ne]

/-- The arcs of a level bundle with the directions `d` can be listed from left to right, by the
first coordinate of their end points on the bottom face; the word of signs on the bottom line is
then the list of their directions. -/
theorem IsLevelBundle.exists_list {T : TangleB a 0} {d : Fin a → Bool} (h : T.IsLevelBundle d) :
    ∃ L : List (Fin a), L.Nodup ∧ (∀ i, i ∈ L) ∧
      L.Pairwise (fun i i' => (T.endPoint (i, d i)).1 < (T.endPoint (i', d i')).1) ∧
      T.botWord = L.map d := by
  obtain ⟨L₀, hmem, hs⟩ := T.exists_list_faceWord false
  have hbot : ∀ e, e ∈ L₀ ↔ e.2 = d e.1 := by
    intro e
    rw [hmem e, h.isTopEnd_iff e]
    cases e.2 <;> cases d e.1 <;> simp
  have hpair : ∀ e ∈ L₀, (e.1, d e.1) = e := fun e he => Prod.ext rfl ((hbot e).1 he).symm
  have hs' : (L₀.map Prod.fst).Pairwise
      fun i i' => (T.endPoint (i, d i)).1 < (T.endPoint (i', d i')).1 := by
    rw [List.pairwise_map]
    refine hs.imp_of_mem ?_
    intro e e' he he' hlt
    rw [hpair e he, hpair e' he']
    exact hlt
  refine ⟨L₀.map Prod.fst, hs'.imp fun hlt heq => ?_, fun i => ?_, hs', ?_⟩
  · subst heq
    exact lt_irrefl _ hlt
  · exact List.mem_map.2 ⟨(i, d i), (hbot _).2 rfl, rfl⟩
  · show T.faceWord false = _
    rw [T.faceWord_eq_map false hmem hs, List.map_map]
    refine List.map_congr_left fun e he => ?_
    have hnt : ¬ T.IsTopEnd e := fun ht => by simpa using (hmem e).1 he |>.1 ht
    simp [endSign, hnt, (hbot e).1 he]

/-- Two level bundles with the same word of signs on the bottom line are matched by a bijection
between their arcs that keeps the directions and the left-to-right order of the end points on
the bottom face. -/
theorem IsLevelBundle.exists_perm {T T' : TangleB a 0} {d d' : Fin a → Bool}
    (h : T.IsLevelBundle d) (h' : T'.IsLevelBundle d') (hb : T.botWord = T'.botWord) :
    ∃ σ : Equiv.Perm (Fin a), (∀ i, d' (σ i) = d i) ∧
      ∀ i i', (T.endPoint (i, d i)).1 < (T.endPoint (i', d i')).1 →
        (T'.endPoint (σ i, d' (σ i))).1 < (T'.endPoint (σ i', d' (σ i'))).1 := by
  classical
  obtain ⟨L, hnd, hmem, hs, hw⟩ := h.exists_list
  obtain ⟨L', hnd', hmem', hs', hw'⟩ := h'.exists_list
  have hmap : L.map d = L'.map d' := by rw [← hw, ← hw', hb]
  have hlen : L.length = L'.length := by simpa using congrArg List.length hmap
  obtain ⟨e, he⟩ : ∃ e : Fin L.length ≃ Fin a, ∀ k, e k = L.get k :=
    ⟨List.Nodup.getEquivOfForallMemList L hnd hmem, fun _ => rfl⟩
  obtain ⟨e', he'⟩ : ∃ e' : Fin L'.length ≃ Fin a, ∀ k, e' k = L'.get k :=
    ⟨List.Nodup.getEquivOfForallMemList L' hnd' hmem', fun _ => rfl⟩
  have hσ : ∀ k : Fin L.length,
      (e.symm.trans ((finCongr hlen).trans e')) (L.get k) = L'.get (Fin.cast hlen k) := by
    intro k
    rw [← he k]
    simp [he']
  have hsurj : ∀ i, ∃ k : Fin L.length, L.get k = i := fun i =>
    ⟨e.symm i, by rw [← he, Equiv.apply_symm_apply]⟩
  have hd : ∀ k : Fin L.length, d' (L'.get (Fin.cast hlen k)) = d (L.get k) := by
    intro k
    have h1 := List.getElem_of_eq hmap (show k.1 < (L.map d).length by simp)
    simp only [List.getElem_map] at h1
    exact h1.symm
  refine ⟨e.symm.trans ((finCongr hlen).trans e'), fun i => ?_, fun i i' hlt => ?_⟩
  · obtain ⟨k, rfl⟩ := hsurj i
    rw [hσ k, hd k]
  · obtain ⟨k, rfl⟩ := hsurj i
    obtain ⟨k', rfl⟩ := hsurj i'
    have hkk : k < k' := by
      by_contra hge
      rcases (not_lt.1 hge).eq_or_lt with heq | hlt'
      · subst heq
        exact lt_irrefl _ hlt
      · exact lt_asymm hlt (List.pairwise_iff_get.1 hs k' k hlt')
    rw [hσ k, hσ k']
    exact List.pairwise_iff_get.1 hs' _ _ (by simpa using hkk)

/-- The arcs of a tangle can be renumbered by a change of parametrisation. -/
theorem exists_isReparam_arc_eq (T : TangleB a c) (σ : Equiv.Perm (Fin a)) :
    ∃ T' : TangleB a c, T.IsReparam T' ∧ T'.width = T.width ∧ T'.height = T.height ∧
      ∀ i, T'.arc i = T.arc (σ i) := by
  have hR : T.IsReparamOf T.width T.height (fun i => T.arc (σ i)) T.circle :=
    ⟨σ.symm, Equiv.refl _, fun _ t => t, fun _ t => t, rfl, rfl,
      fun k => ⟨isIncrDiffeo_id, rfl, rfl, fun t _ => by simp⟩,
      fun j => ⟨isIncrDiffeo_id, fun _ => rfl, fun _ => rfl⟩⟩
  exact ⟨mkOfReparam T.width T.height (fun i => T.arc (σ i)) T.circle
    (fun i => T.arc_contDiff (σ i)) ⟨T, hR⟩,
    isReparam_mkOfReparam (fun i => T.arc_contDiff (σ i)) ⟨T, hR⟩ hR, rfl, rfl, fun _ => rfl⟩

/-! ### The straight-line family between two level bundles -/

/-- The vertical velocity of the arcs of a level bundle is constant. -/
theorem IsLevelBundle.deriv_snd_snd {T : TangleB a 0} {d : Fin a → Bool} (h : T.IsLevelBundle d)
    (i : Fin a) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (deriv (T.arc i) t).2.2 = if d i then -T.height else T.height := by
  have hd : DifferentiableAt ℝ (T.arc i) t := ((T.arc_contDiff i).differentiable (by simp)) t
  rw [Curve.deriv_snd_snd hd]
  cases hdi : d i
  · have hlin : HasDerivAt (fun s : ℝ => T.height * s) T.height t := by
      simpa using (hasDerivAt_id t).const_mul T.height
    rw [deriv_eq_of_eqOn_Icc ht hd.snd.snd hlin.differentiableAt
      (fun s hs => by simpa [hdi] using h.1 i s hs), hlin.deriv]
    simp
  · have hlin : HasDerivAt (fun s : ℝ => T.height * (1 - s)) (-T.height) t := by
      simpa using ((hasDerivAt_id t).const_sub 1).const_mul T.height
    rw [deriv_eq_of_eqOn_Icc ht hd.snd.snd hlin.differentiableAt
      (fun s hs => by simpa [hdi] using h.1 i s hs), hlin.deriv]
    simp

/-- In a level bundle, two points of different arcs at the same height are in the left-to-right
order of the end points of their arcs on the bottom face. -/
theorem IsLevelBundle.fst_lt_iff {T : TangleB a 0} {d : Fin a → Bool} (h : T.IsLevelBundle d)
    {i i' : Fin a} (hne : i ≠ i') {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (hz : (T.arc i t).2.2 = (T.arc i' t').2.2) :
    (T.arc i t).1 < (T.arc i' t').1 ↔ (T.endPoint (i, d i)).1 < (T.endPoint (i', d i')).1 := by
  have hh := T.height_pos
  -- the parameter of the point at the height `T.height * u` on an arc of direction `b`
  obtain ⟨θ, hθ⟩ : ∃ θ : Bool → ℝ → ℝ, ∀ b u, θ b u = if b then 1 - u else u :=
    ⟨fun b u => if b then 1 - u else u, fun _ _ => rfl⟩
  have hθc : ∀ b, Continuous (θ b) := by
    intro b
    have : θ b = fun u => if b then 1 - u else u := funext (hθ b)
    rw [this]
    cases b
    · simp only [Bool.false_eq_true, if_false]
      fun_prop
    · simp only [if_true]
      fun_prop
  have hθm : ∀ b, ∀ u ∈ Icc (0 : ℝ) 1, θ b u ∈ Icc (0 : ℝ) 1 := by
    intro b u hu
    rw [hθ]
    cases b
    · simpa using hu
    · simp only [if_true]
      exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hheight : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, (T.arc k (θ (d k) u)).2.2 = T.height * u := by
    intro k u hu
    rw [h.1 k _ (hθm _ u hu), hθ]
    cases d k
    · simp
    · simp
  obtain ⟨D, hD⟩ : ∃ D : ℝ → ℝ,
      ∀ u, D u = (T.arc i' (θ (d i') u)).1 - (T.arc i (θ (d i) u)).1 := ⟨_, fun _ => rfl⟩
  have hDc : Continuous D := by
    have : D = fun u => (T.arc i' (θ (d i') u)).1 - (T.arc i (θ (d i) u)).1 := funext hD
    rw [this]
    exact (((T.arc_contDiff i').continuous.comp (hθc _)).fst).sub
      (((T.arc_contDiff i).continuous.comp (hθc _)).fst)
  have hD0 : ∀ u ∈ Icc (0 : ℝ) 1, D u ≠ 0 := by
    intro u hu h0
    rw [hD] at h0
    exact hne (h.2 i i' _ (hθm _ u hu) _ (hθm _ u hu)
      ((hheight i u hu).trans (hheight i' u hu).symm) (by linarith))
  -- the two points lie at one height `T.height * u`
  obtain ⟨u, hu, e1, e2⟩ : ∃ u ∈ Icc (0 : ℝ) 1, θ (d i) u = t ∧ θ (d i') u = t' := by
    have h1 := h.1 i t ht
    have h2 := h.1 i' t' ht'
    rw [hz] at h1
    rw [h1] at h2
    refine ⟨if d i then 1 - t else t, ?_, ?_, ?_⟩
    · cases d i
      · simpa using ht
      · simp only [if_true]
        exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    · rw [hθ]
      cases d i <;> simp
    · rw [hθ]
      cases hdi : d i <;> cases hdi' : d i' <;> simp only [hdi, hdi', if_true, if_false,
        Bool.false_eq_true] at h2 ⊢
      · exact mul_left_cancel₀ hh.ne' h2
      · have := mul_left_cancel₀ hh.ne' h2
        linarith
      · have := mul_left_cancel₀ hh.ne' h2
        linarith
      · have := mul_left_cancel₀ hh.ne' h2
        linarith
  have hbot : ∀ k, T.endPoint (k, d k) = T.arc k (θ (d k) 0) := by
    intro k
    rw [hθ]
    show T.arc k (if d k then 1 else 0) = _
    cases d k <;> simp
  have hu0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hDu : (T.arc i t).1 < (T.arc i' t').1 ↔ 0 < D u := by
    rw [hD, e1, e2, sub_pos]
  have hDz : (T.endPoint (i, d i)).1 < (T.endPoint (i', d i')).1 ↔ 0 < D 0 := by
    rw [hD, hbot i, hbot i', sub_pos]
  rw [hDu, hDz]
  rcases forall_pos_or_forall_neg_of_ne_zero hDc hD0 with hp | hn
  · exact ⟨fun _ => hp 0 hu0, fun _ => hp u hu⟩
  · exact ⟨fun h1 => absurd h1 (not_lt.2 (hn u hu).le),
      fun h1 => absurd h1 (not_lt.2 (hn 0 hu0).le)⟩

/-- A convex combination of two strict inequalities is a strict inequality. -/
theorem combo_lt_combo {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {x y x' y' : ℝ} (hxy : x < y)
    (hxy' : x' < y') : (1 - s) * x + s * x' < (1 - s) * y + s * y' := by
  rcases le_or_gt s (1 / 2) with h | h
  · have h1 := mul_pos (by linarith : (0 : ℝ) < 1 - s) (sub_pos.2 hxy)
    have h2 := mul_nonneg hs.1 (sub_pos.2 hxy').le
    nlinarith
  · have h1 := mul_pos (by linarith : (0 : ℝ) < s) (sub_pos.2 hxy')
    have h2 := mul_nonneg (by linarith [hs.2] : (0 : ℝ) ≤ 1 - s) (sub_pos.2 hxy).le
    nlinarith

/-- **The straight-line family between two level bundles.** Two level bundles in one box with
the same directions and the same left-to-right order of the end points on the bottom face are
the two ends, up to parametrisation, of a smooth family of tangles, the family of their convex
combinations; the height has non-zero derivative along all arcs of all members of the
family. -/
theorem IsLevelBundle.exists_isSmoothFamily {T T' : TangleB a 0} {d : Fin a → Bool}
    (h : T.IsLevelBundle d) (h' : T'.IsLevelBundle d) (hw : T.width = T'.width)
    (hh : T.height = T'.height)
    (hord : ∀ i i', (T.endPoint (i, d i)).1 < (T.endPoint (i', d i')).1 →
      (T'.endPoint (i, d i)).1 < (T'.endPoint (i', d i')).1) :
    ∃ F : ℝ → TangleB a 0, IsSmoothFamily F ∧ T.IsReparam (F 0) ∧ (F 1).IsReparam T' ∧
      ∀ s i, ∀ t ∈ Icc (0 : ℝ) 1, (deriv ((F s).arc i) t).2.2 ≠ 0 := by
  have hpos := T.height_pos
  -- the two tangles have the same height at equal parameters
  have hzz : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (T'.arc i t).2.2 = (T.arc i t).2.2 := by
    intro i t ht
    rw [h.1 i t ht, h'.1 i t ht, hh]
  have hzc : ∀ (s : ℝ) i, ∀ t ∈ Icc (0 : ℝ) 1,
      ((1 - s) • T.arc i t + s • T'.arc i t).2.2 = (T.arc i t).2.2 := by
    intro s i t ht
    show (1 - s) * (T.arc i t).2.2 + s * (T'.arc i t).2.2 = _
    rw [hzz i t ht]
    ring
  -- the vertical velocity of the combinations
  have hvel : ∀ (s : ℝ) i, ∀ t ∈ Icc (0 : ℝ) 1,
      ((1 - s) • deriv (T.arc i) t + s • deriv (T'.arc i) t).2.2 ≠ 0 := by
    intro s i t ht
    show (1 - s) * (deriv (T.arc i) t).2.2 + s * (deriv (T'.arc i) t).2.2 ≠ 0
    rw [h.deriv_snd_snd i ht, h'.deriv_snd_snd i ht, ← hh]
    have e : (1 - s) * (if d i then -T.height else T.height) +
        s * (if d i then -T.height else T.height) = if d i then -T.height else T.height := by
      ring
    rw [e]
    cases d i <;> simp [hpos.ne']
  obtain ⟨F, hF, hF0, hF1, hmem⟩ := exists_isSmoothFamily_of_segment hw hh
    (fun i => hzz i 0 (left_mem_Icc.2 zero_le_one))
    (fun i => hzz i 1 (right_mem_Icc.2 zero_le_one))
    (fun s _ i t ht h0 => hvel s i t ht (by rw [h0]; rfl))
    (fun _ _ j => j.elim0)
    (fun s hs i i' t ht t' ht' e => by
      have hz : (T.arc i t).2.2 = (T.arc i' t').2.2 := by
        rw [← hzc s i t ht, ← hzc s i' t' ht', e]
      have hz' : (T'.arc i t).2.2 = (T'.arc i' t').2.2 := by
        rw [hzz i t ht, hzz i' t' ht', hz]
      by_cases hii : i = i'
      · subst hii
        refine ⟨rfl, ?_⟩
        rw [h.1 i t ht, h.1 i t' ht'] at hz
        cases hdi : d i <;> simp only [hdi, if_true, if_false, Bool.false_eq_true] at hz
        · exact mul_left_cancel₀ hpos.ne' hz
        · have := mul_left_cancel₀ hpos.ne' hz
          linarith
      · exfalso
        have ex : (1 - s) * (T.arc i t).1 + s * (T'.arc i t).1 =
            (1 - s) * (T.arc i' t').1 + s * (T'.arc i' t').1 := congrArg Prod.fst e
        rcases lt_trichotomy (T.arc i t).1 (T.arc i' t').1 with hlt | heq | hgt
        · have hlt' := (h'.fst_lt_iff hii ht ht' hz').2
            (hord i i' ((h.fst_lt_iff hii ht ht' hz).1 hlt))
          exact (combo_lt_combo hs hlt hlt').ne ex
        · exact hii (h.2 i i' t ht t' ht' hz heq)
        · have hgt' := (h'.fst_lt_iff (Ne.symm hii) ht' ht hz'.symm).2
            (hord i' i ((h.fst_lt_iff (Ne.symm hii) ht' ht hz.symm).1 hgt))
          exact (combo_lt_combo hs hgt hgt').ne ex.symm)
    (fun _ _ j => j.elim0) (fun _ _ _ j => j.elim0)
  refine ⟨F, hF, hF0, hF1, fun u i t ht => ?_⟩
  obtain ⟨s, -, harc, -⟩ := hmem u
  have e : (F u).arc i = fun t => (1 - s) • T.arc i t + s • T'.arc i t := funext (harc i)
  rw [e, deriv_combo s t ((T.arc_contDiff i).differentiable (by simp)).differentiableAt
    ((T'.arc_contDiff i).differentiable (by simp)).differentiableAt]
  exact hvel s i t ht

/-! ### Bundles of strands with the same word -/

/-- Two bundles of strands with the same word of signs on the bottom line are joined, after a
rescaling of the box of the first and up to parametrisation, by a smooth family of tangles
along whose arcs the height has non-zero derivative; and they have no closed components. -/
theorem IsBundle.exists_isSmoothFamily {T T' : TangleB a c} (hB : T.IsBundle)
    (hB' : T'.IsBundle) (hb : T.botWord = T'.botWord) :
    ∃ T₁ : TangleB a c, T.IsRescaling T₁ ∧ ∃ F : ℝ → TangleB a c, IsSmoothFamily F ∧
      T₁.IsReparam (F 0) ∧ (F 1).IsReparam T' ∧
      (∀ s i, ∀ t ∈ Icc (0 : ℝ) 1, (deriv ((F s).arc i) t).2.2 ≠ 0) ∧ c = 0 := by
  obtain rfl : c = 0 := hB.1
  -- the first tangle in the box of the second
  have hf := FramedTangleB.isIncrDiffeo_const_mul (div_pos T'.width_pos T.width_pos)
  have hg := FramedTangleB.isIncrDiffeo_const_mul (div_pos T'.height_pos T.height_pos)
  obtain ⟨T₁, hT₁⟩ : ∃ T₁ : TangleB a 0, T₁ = T.rescale _ _ hf hg (mul_zero _) (mul_zero _) :=
    ⟨_, rfl⟩
  have hres : T.IsRescaling T₁ := by
    rw [hT₁]
    exact ⟨_, _, isRescalingVia_rescale T hf hg _ _⟩
  have hB₁ : T₁.IsBundle := by
    rw [hT₁]
    exact hB.rescale hf hg _ _
  have hw₁ : T₁.width = T'.width := by
    rw [hT₁]
    exact div_mul_cancel₀ _ T.width_pos.ne'
  have hh₁ : T₁.height = T'.height := by
    rw [hT₁]
    exact div_mul_cancel₀ _ T.height_pos.ne'
  -- both bundles parametrised by the height
  obtain ⟨S, d, hS, hSd⟩ := hB₁.exists_isLevelBundle
  obtain ⟨S', d', hS', hSd'⟩ := hB'.exists_isLevelBundle
  -- the matching of the arcs
  have hbot : S.botWord = S'.botWord := by
    rw [← hS.botWord_eq, ← hres.botWord_eq, hb, hS'.botWord_eq]
  obtain ⟨σ, hσd, hσx⟩ := hSd.exists_perm hSd' hbot
  obtain ⟨S'', hS'', hw'', hh'', harc''⟩ := exists_isReparam_arc_eq S' σ
  have hSd'' : S''.IsLevelBundle d := by
    refine ⟨fun i t ht => ?_, fun i i' t ht t' ht' hz hx => ?_⟩
    · rw [harc'' i, hh'', hSd'.1 (σ i) t ht, hσd i]
    · rw [harc'' i, harc'' i'] at hz hx
      exact σ.injective (hSd'.2 _ _ t ht t' ht' hz hx)
  have hend : ∀ i, S''.endPoint (i, d i) = S'.endPoint (σ i, d' (σ i)) := by
    intro i
    show S''.arc i (if d i then 1 else 0) = S'.arc (σ i) (if d' (σ i) then 1 else 0)
    rw [harc'' i, hσd i]
  obtain ⟨F, hF, hF0, hF1, hvel⟩ := hSd.exists_isSmoothFamily hSd''
    (hS.width_eq.symm.trans (hw₁.trans (hS'.width_eq.trans hw''.symm)))
    (hS.height_eq.symm.trans (hh₁.trans (hS'.height_eq.trans hh''.symm)))
    (fun i i' hlt => by
      rw [hend i, hend i']
      exact hσx i i' hlt)
  exact ⟨T₁, hres, F, hF, hS.trans hF0, hF1.trans (hS''.symm.trans hS'.symm), hvel, rfl⟩

/-- Two bundles of strands with the same word of signs on the bottom line are isotopic with
free ends: the strands run from face to face in the same left-to-right order and with the same
directions. -/
theorem IsBundle.freeEndIsotopic {T T' : TangleB a c} (h : T.IsBundle) (h' : T'.IsBundle)
    (hb : T.botWord = T'.botWord) : T.FreeEndIsotopic T' := by
  obtain ⟨T₁, hres, F, hF, h0, h1, -, -⟩ := h.exists_isSmoothFamily h' hb
  exact ⟨T₁, hres, F, hF, h0, h1⟩

/-! ### Tangles with the empty word -/

/-- Two tangles whose diagrams read as the empty word, with the same word of signs on the
bottom line, are joined, after a rescaling of the box of the first and up to parametrisation,
by a smooth family of tangles along whose arcs the height has non-zero derivative; and they
have no closed components. -/
theorem IsMorseWord.exists_isSmoothFamily_of_nil {T T' : TangleB a c} (h : T.IsMorseWord [])
    (h' : T'.IsMorseWord []) (hb : T.botWord = T'.botWord) :
    ∃ T₁ : TangleB a c, T.IsRescaling T₁ ∧ ∃ F : ℝ → TangleB a c, IsSmoothFamily F ∧
      T₁.IsReparam (F 0) ∧ (F 1).IsReparam T' ∧
      (∀ s i, ∀ t ∈ Icc (0 : ℝ) 1, (deriv ((F s).arc i) t).2.2 ≠ 0) ∧ c = 0 :=
  h.isBundle.exists_isSmoothFamily h'.isBundle hb

/-- **One node, the empty word.** Two tangles whose diagrams read as the empty word - every
level is regular - and which have the same word of signs on the bottom line are isotopic with
free ends: both are bundles of strands that run from face to face, in the same left-to-right
order and with the same directions. -/
theorem freeEndIsotopic_of_isMorseWord_nil {T T' : TangleB a c} (h : T.IsMorseWord [])
    (h' : T'.IsMorseWord []) (hb : T.botWord = T'.botWord) : T.FreeEndIsotopic T' :=
  h.isBundle.freeEndIsotopic h'.isBundle hb

end TangleB

namespace FramedTangleB

variable {a c : ℕ}

/-- Two framed tangles with the blackboard framing whose underlying tangles are bundles of
strands with the same word of signs on the bottom line are isotopic with free ends. -/
theorem freeEndIsotopic_of_isBundle {T T' : FramedTangleB a c} (hT : T.IsBlackboard)
    (hT' : T'.IsBlackboard) (h : T.toTangleB.IsBundle) (h' : T'.toTangleB.IsBundle)
    (hb : T.botWord = T'.botWord) : T.FreeEndIsotopic T' := by
  obtain ⟨T₁, hres, F, hF, h0, h1, hvel, hc⟩ := h.exists_isSmoothFamily h' hb
  subst hc
  exact freeEndIsotopic_of_isBlackboard hT hT' hres hF h0 h1
    (fun s i t ht => Or.inr (hvel s i t ht)) (fun _ j => j.elim0)

/-- **One node, the empty word, framed.** Two framed tangles with the blackboard framing whose
diagrams read as the empty word and which have the same word of signs on the bottom line are
isotopic with free ends. -/
theorem freeEndIsotopic_of_isMorseWord_nil {T T' : FramedTangleB a c} (hT : T.IsBlackboard)
    (hT' : T'.IsBlackboard) (h : T.toTangleB.IsMorseWord []) (h' : T'.toTangleB.IsMorseWord [])
    (hb : T.botWord = T'.botWord) : T.FreeEndIsotopic T' :=
  freeEndIsotopic_of_isBundle hT hT' h.isBundle h'.isBundle hb

end FramedTangleB
