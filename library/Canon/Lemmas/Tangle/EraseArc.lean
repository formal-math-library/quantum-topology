/-
Deleting an arc of a tangle without closed components, tangles made of one descending arc, and
two strands twisted around each other in the box of two parallel strands: the tools behind the
examples of Brunnian tangles.
-/
import Canon.Tangle.Isotopy
import Canon.Tangle.Elementary
import Canon.Tangle.EndWord
import Canon.Lemmas.Tangle.OfStrands
import Canon.Lemmas.Tangle.ElementaryWords
import Canon.Lemmas.Tangle.Isotopy
import Canon.Lemmas.Tangle.EndInvariants
import Canon.Lemmas.Tangle.Family
import Canon.Lemmas.Tangle.StrandExamples

open Set
open scoped ContDiff

namespace TangleB

variable {a : ℕ}

/-! ### Deleting an arc -/

/-- The place, among `a` arcs, of the `j`-th of the arcs other than the `i`-th: the place `j`
before `i`, and the place `j + 1` from `i` on. -/
def skipArc (i : Fin a) (j : Fin (a - 1)) : Fin a :=
  ⟨if (j : ℕ) < i then j else j + 1, by
    have hj := j.2
    have hi := i.2
    split_ifs <;> omega⟩

/-- Distinct arcs that are kept have distinct places. -/
theorem skipArc_injective (i : Fin a) : Function.Injective (skipArc i) := by
  intro j j' h
  have h' := congrArg Fin.val h
  simp only [skipArc] at h'
  apply Fin.ext
  split_ifs at h' <;> omega

/-- The deleted arc is not among the arcs that are kept. -/
theorem skipArc_ne (i : Fin a) (j : Fin (a - 1)) : skipArc i j ≠ i := by
  intro h
  have h' := congrArg Fin.val h
  simp only [skipArc] at h'
  split_ifs at h' <;> omega

/-- Every arc other than the deleted one is kept. -/
theorem exists_skipArc_eq {i k : Fin a} (h : k ≠ i) : ∃ j, skipArc i j = k := by
  have hk := k.2
  have hi := i.2
  have hne : (k : ℕ) ≠ i := fun e => h (Fin.ext e)
  by_cases hlt : (k : ℕ) < i
  · exact ⟨⟨k, by omega⟩, Fin.ext (by simp [skipArc, hlt])⟩
  · refine ⟨⟨k - 1, by omega⟩, Fin.ext ?_⟩
    simp only [skipArc]
    split_ifs <;> omega

/-- The tangle without closed components `T` with its `i`-th arc deleted: the other arcs of `T`,
in their order, in the box of `T`. -/
def eraseArc (T : TangleB a 0) (i : Fin a) : TangleB (a - 1) 0 :=
  ofStrands T.width T.height T.width_pos T.height_pos (fun j => T.arc (skipArc i j))
    (fun _ => T.arc_contDiff _) (fun _ => T.arc_deriv_ne_zero _)
    (fun _ _ t ht t' ht' e =>
      ⟨skipArc_injective i (T.arc_injective _ _ t ht t' ht' e).1,
        (T.arc_injective _ _ t ht t' ht' e).2⟩)
    (fun _ => T.arc_mem_openBox _) (fun _ => T.arc_zero_mem _) (fun _ => T.arc_one_mem _)

/-- Deleting an arc does not change the width of the box. -/
@[simp] theorem eraseArc_width (T : TangleB a 0) (i : Fin a) : (T.eraseArc i).width = T.width :=
  rfl

/-- Deleting an arc does not change the height of the box. -/
@[simp] theorem eraseArc_height (T : TangleB a 0) (i : Fin a) :
    (T.eraseArc i).height = T.height :=
  rfl

/-- The arcs of a tangle with an arc deleted. -/
theorem eraseArc_arc (T : TangleB a 0) (i : Fin a) (j : Fin (a - 1)) :
    (T.eraseArc i).arc j = T.arc (skipArc i j) :=
  rfl

/-- The end points of a tangle with an arc deleted. -/
theorem eraseArc_endPoint (T : TangleB a 0) (i : Fin a) (e : Fin (a - 1) × Bool) :
    (T.eraseArc i).endPoint e = T.endPoint (skipArc i e.1, e.2) :=
  rfl

/-- Deleting an arc removes the points of that arc from the tangle and no others. -/
theorem carrier_eraseArc (T : TangleB a 0) (i : Fin a) :
    (T.eraseArc i).carrier = T.carrier \ (T.arc i '' Icc (0 : ℝ) 1) := by
  ext p
  constructor
  · rintro (hp | hp)
    · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hp
      refine ⟨Or.inl (mem_iUnion.2 ⟨skipArc i j, t, ht, rfl⟩), ?_⟩
      rintro ⟨t', ht', e⟩
      exact skipArc_ne i j (T.arc_injective _ _ t' ht' t ht e).1.symm
    · obtain ⟨j, -⟩ := mem_iUnion.1 hp
      exact j.elim0
  · rintro ⟨hp | hp, hn⟩
    · obtain ⟨k, t, ht, rfl⟩ := mem_iUnion.1 hp
      have hk : k ≠ i := by
        rintro rfl
        exact hn ⟨t, ht, rfl⟩
      obtain ⟨j, rfl⟩ := exists_skipArc_eq hk
      exact Or.inl (mem_iUnion.2 ⟨j, t, ht, rfl⟩)
    · obtain ⟨j, -⟩ := mem_iUnion.1 hp
      exact j.elim0

/-- Deleting an arc of a tangle and the corresponding arc of a reparametrisation of it gives a
tangle and a reparametrisation of it. -/
theorem IsReparamVia.eraseArc {T T' : TangleB a 0} {σ : Equiv.Perm (Fin a)}
    {τ : Equiv.Perm (Fin 0)} {φ : Fin a → ℝ → ℝ} {ψ : Fin 0 → ℝ → ℝ}
    (h : T.IsReparamVia T' σ τ φ ψ) (i : Fin a) :
    (T.eraseArc i).IsReparam (T'.eraseArc (σ i)) := by
  have hex : ∀ j, ∃ j', skipArc (σ i) j' = σ (skipArc i j) := fun j =>
    exists_skipArc_eq fun e => skipArc_ne i j (σ.injective e)
  choose ρ hρ using hex
  have hinj : Function.Injective ρ := by
    intro j j' e
    apply skipArc_injective i
    apply σ.injective
    rw [← hρ j, ← hρ j', e]
  refine ⟨Equiv.ofBijective ρ (Finite.injective_iff_bijective.1 hinj), 1,
    fun j => φ (skipArc i j), fun j => j.elim0, h.1, h.2.1,
    fun j => ⟨(h.2.2.1 _).1, (h.2.2.1 _).2.1, (h.2.2.1 _).2.2.1, fun t ht => ?_⟩,
    fun j => j.elim0⟩
  show T'.arc (skipArc (σ i) (ρ j)) t = T.arc (skipArc i j) (φ (skipArc i j) t)
  rw [hρ j]
  exact (h.2.2.1 _).2.2.2 t ht

/-- A fixed-end isotopy between two tangles restricts, for every arc of the first, to a fixed-end
isotopy between the first tangle without that arc and the second without the arc to which the
isotopy carries it. -/
theorem FixedEndIsotopic.exists_eraseArc {T T' : TangleB a 0} (h : T.FixedEndIsotopic T')
    (i : Fin a) : ∃ i', (T.eraseArc i).FixedEndIsotopic (T'.eraseArc i') := by
  obtain ⟨F, hF, hE, ⟨σ, τ, φ, ψ, h0⟩, ⟨σ', τ', φ', ψ', h1⟩⟩ := h
  exact ⟨σ' (σ i), fun s => (F s).eraseArc (σ i),
    ⟨fun s => hF.1 s, fun s => hF.2.1 s, fun j => hF.2.2.1 (skipArc (σ i) j), fun j => j.elim0⟩,
    fun s j => hE s (skipArc (σ i) j), h0.eraseArc i, h1.eraseArc (σ i)⟩

/-- Fixed-end isotopic tangles have the same end points. -/
theorem FixedEndIsotopic.range_endPoint_eq {c : ℕ} {T T' : TangleB a c}
    (h : T.FixedEndIsotopic T') : range T.endPoint = range T'.endPoint := by
  obtain ⟨σ, hσ⟩ := h.exists_perm_endPoint
  ext p
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨(σ e.1, e.2), hσ e⟩
  · rintro ⟨e, rfl⟩
    exact ⟨(σ.symm e.1, e.2), by rw [← hσ (σ.symm e.1, e.2), Equiv.apply_symm_apply]⟩

/-- If a tangle without one of its arcs is fixed-end isotopic to a second tangle without one of
its arcs, then every other arc of the first tangle has the initial point and the final point of
one of the other arcs of the second. -/
theorem FixedEndIsotopic.exists_arc_eq_of_eraseArc {T T' : TangleB a 0} {k k' : Fin a}
    (h : (T.eraseArc k).FixedEndIsotopic (T'.eraseArc k')) {i : Fin a} (hi : i ≠ k) :
    ∃ i', i' ≠ k' ∧ T.arc i 0 = T'.arc i' 0 ∧ T.arc i 1 = T'.arc i' 1 := by
  obtain ⟨j, rfl⟩ := exists_skipArc_eq hi
  obtain ⟨σ, hσ⟩ := h.exists_perm_endPoint
  exact ⟨skipArc k' (σ j), skipArc_ne k' (σ j), (hσ (j, false)).symm, (hσ (j, true)).symm⟩

/-! ### Tangles made of one descending arc -/

/-- A point dividing a segment whose two ends lie above a level lies above that level. -/
theorem lt_mix {l x y c : ℝ} (hx : l < x) (hy : l < y) (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    l < (1 - c) * x + c * y := by
  have h2 : 0 ≤ (1 - c) * (x - l) := mul_nonneg (by linarith) (by linarith)
  rcases eq_or_lt_of_le h0 with rfl | hc
  · linarith
  · have h4 : 0 < c * (y - l) := mul_pos hc (by linarith)
    nlinarith

/-- A point dividing a segment whose two ends lie below a level lies below that level. -/
theorem mix_lt {l x y c : ℝ} (hx : x < l) (hy : y < l) (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    (1 - c) * x + c * y < l := by
  have h := lt_mix (neg_lt_neg hx) (neg_lt_neg hy) h0 h1
  linarith

/-- The tangle with one arc whose points divide, in the ratio `c : 1 - c`, the segments between
the points with the same parameter of two tangles `T` and `T'` with one arc each, in the same
box, whose arcs descend from the top face to the bottom face at constant speed. -/
noncomputable def mixArc (T T' : TangleB 1 0) (hw : T.width = T'.width)
    (hh : T.height = T'.height) (hT : ∀ i t, (T.arc i t).2.2 = T.height * (1 - t))
    (hT' : ∀ i t, (T'.arc i t).2.2 = T'.height * (1 - t)) (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    TangleB 1 0 :=
  have hz : ∀ i t, ((1 - c) • T.arc i t + c • T'.arc i t).2.2 = T.height * (1 - t) := by
    intro i t
    show (1 - c) * (T.arc i t).2.2 + c * (T'.arc i t).2.2 = _
    rw [hT, hT', ← hh]
    ring
  ofStrands T.width T.height T.width_pos T.height_pos
    (fun i t => (1 - c) • T.arc i t + c • T'.arc i t)
    (fun i => ((T.arc_contDiff i).const_smul _).add ((T'.arc_contDiff i).const_smul _))
    (fun i t _ hd => by
      have hγ : ContDiff ℝ ∞ fun t => (1 - c) • T.arc i t + c • T'.arc i t :=
        ((T.arc_contDiff i).const_smul _).add ((T'.arc_contDiff i).const_smul _)
      have h1 := ((hγ.differentiable (by simp)).differentiableAt (x := t)).hasDerivAt
      have h2 := (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt).comp_hasDerivAt t h1
      have h3 : HasDerivAt (fun t : ℝ => T.height * (1 - t)) (T.height * (0 - 1)) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).const_mul T.height
      have h4 := h2.unique (h3.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => hz i t))
      rw [hd] at h4
      have h5 : (0 : ℝ) = T.height * (0 - 1) := by simpa using h4
      linarith [T.height_pos])
    (fun i i' t _ t' _ e => by
      refine ⟨Subsingleton.elim i i', ?_⟩
      have h2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
      simp only [hz] at h2
      have h3 := mul_left_cancel₀ T.height_pos.ne' h2
      linarith)
    (fun i t ht => by
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := T.arc_mem_openBox i t ht
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := T'.arc_mem_openBox i t ht
      rw [← hw] at b2
      rw [← hh] at b6
      exact ⟨lt_mix a1 b1 h0 h1, mix_lt a2 b2 h0 h1, lt_mix a3 b3 h0 h1, mix_lt a4 b4 h0 h1,
        lt_mix a5 b5 h0 h1, mix_lt a6 b6 h0 h1⟩)
    (fun i => by
      obtain ⟨a1, a2, a3, -⟩ := T.arc_zero_mem i
      obtain ⟨b1, b2, b3, -⟩ := T'.arc_zero_mem i
      rw [← hw] at b2
      refine ⟨lt_mix a1 b1 h0 h1, mix_lt a2 b2 h0 h1, ?_, Or.inr ?_⟩
      · show (1 - c) * (T.arc i 0).2.1 + c * (T'.arc i 0).2.1 = 0
        rw [a3, b3]
        ring
      · rw [hz]
        ring)
    (fun i => by
      obtain ⟨a1, a2, a3, -⟩ := T.arc_one_mem i
      obtain ⟨b1, b2, b3, -⟩ := T'.arc_one_mem i
      rw [← hw] at b2
      refine ⟨lt_mix a1 b1 h0 h1, mix_lt a2 b2 h0 h1, ?_, Or.inl ?_⟩
      · show (1 - c) * (T.arc i 1).2.1 + c * (T'.arc i 1).2.1 = 0
        rw [a3, b3]
        ring
      · rw [hz]
        ring)

/-- The arc of `TangleB.mixArc`. -/
theorem mixArc_arc (T T' : TangleB 1 0) (hw : T.width = T'.width) (hh : T.height = T'.height)
    (hT : ∀ i t, (T.arc i t).2.2 = T.height * (1 - t))
    (hT' : ∀ i t, (T'.arc i t).2.2 = T'.height * (1 - t)) (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1)
    (i : Fin 1) (t : ℝ) :
    (mixArc T T' hw hh hT hT' c h0 h1).arc i t = (1 - c) • T.arc i t + c • T'.arc i t :=
  rfl

/-- The family of tangles that moves a descending arc to another one in the same box along the
segments between their points, with its first and last members. -/
theorem exists_family_of_descending {T T' : TangleB 1 0} (hw : T.width = T'.width)
    (hh : T.height = T'.height) (hT : ∀ i t, (T.arc i t).2.2 = T.height * (1 - t))
    (hT' : ∀ i t, (T'.arc i t).2.2 = T'.height * (1 - t)) :
    ∃ F : ℝ → TangleB 1 0, IsSmoothFamily F ∧ T.IsReparam (F 0) ∧ (F 1).IsReparam T' ∧
      ∀ s i t, ∃ c : ℝ, (F s).arc i t = (1 - c) • T.arc i t + c • T'.arc i t := by
  refine ⟨fun s => mixArc T T' hw hh hT hT' (Real.smoothTransition s)
    (Real.smoothTransition.nonneg s) (Real.smoothTransition.le_one s),
    IsSmoothFamily.of_forall (fun _ => rfl) (fun _ => rfl) (fun i => ?_) (fun j => j.elim0),
    isReparam_of_eqOn rfl rfl (fun i t _ => ?_) (fun j => j.elim0),
    isReparam_of_eqOn hw hh (fun i t _ => ?_) (fun j => j.elim0), fun s i t => ⟨_, rfl⟩⟩
  · have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    exact ((contDiff_const.sub hc).smul ((T.arc_contDiff i).comp contDiff_snd)).add
      (hc.smul ((T'.arc_contDiff i).comp contDiff_snd))
  · rw [mixArc_arc, Real.smoothTransition.zero]
    simp
  · rw [mixArc_arc, Real.smoothTransition.one]
    simp

/-- Two tangles with one arc each, in the same box, whose arcs descend from the top face to the
bottom face at constant speed, are isotopic with free ends. -/
theorem freeEndIsotopic_of_descending {T T' : TangleB 1 0} (hw : T.width = T'.width)
    (hh : T.height = T'.height) (hT : ∀ i t, (T.arc i t).2.2 = T.height * (1 - t))
    (hT' : ∀ i t, (T'.arc i t).2.2 = T'.height * (1 - t)) : T.FreeEndIsotopic T' := by
  obtain ⟨F, hF, h0, h1, -⟩ := exists_family_of_descending hw hh hT hT'
  exact ⟨T, IsRescaling.refl T, F, hF, h0, h1⟩

/-- Two tangles with one arc each, in the same box, whose arcs descend from the top face to the
bottom face at constant speed and have the same end points, are fixed-end isotopic. -/
theorem fixedEndIsotopic_of_descending {T T' : TangleB 1 0} (hw : T.width = T'.width)
    (hh : T.height = T'.height) (hT : ∀ i t, (T.arc i t).2.2 = T.height * (1 - t))
    (hT' : ∀ i t, (T'.arc i t).2.2 = T'.height * (1 - t)) (h0 : ∀ i, T.arc i 0 = T'.arc i 0)
    (h1 : ∀ i, T.arc i 1 = T'.arc i 1) : T.FixedEndIsotopic T' := by
  obtain ⟨F, hF, hr0, hr1, hc⟩ := exists_family_of_descending hw hh hT hT'
  have key : ∀ s i, (F s).arc i 0 = T.arc i 0 ∧ (F s).arc i 1 = T.arc i 1 := by
    intro s i
    obtain ⟨c, e⟩ := hc s i 0
    obtain ⟨c', e'⟩ := hc s i 1
    rw [e, e', ← h0, ← h1]
    constructor <;> module
  exact ⟨F, hF, fun s i => ⟨(key s i).1.trans (key 0 i).1.symm,
    (key s i).2.trans (key 0 i).2.symm⟩, hr0, hr1⟩

/-! ### Tangles without components and tangles of one strand -/

/-- Two tangles without components in the same box are fixed-end isotopic. -/
theorem fixedEndIsotopic_of_isEmpty {T T' : TangleB 0 0} (hw : T.width = T'.width)
    (hh : T.height = T'.height) : T.FixedEndIsotopic T' :=
  (isReparam_of_eqOn hw hh (fun i => i.elim0) (fun j => j.elim0)).fixedEndIsotopic

/-- The end points of a single vertical strand, whatever its direction. -/
theorem range_endPoint_strands_singleton (b : Bool) :
    range (strands [b]).endPoint =
      {((1 / 2 : ℝ), (0 : ℝ), (0 : ℝ)), ((1 / 2 : ℝ), (0 : ℝ), (1 : ℝ))} := by
  ext p
  constructor
  · rintro ⟨⟨i, e⟩, rfl⟩
    rw [strands_endPoint]
    fin_cases i
    cases e <;> cases b <;> simp
  · rintro (rfl | rfl)
    · refine ⟨(⟨0, by simp⟩, b), ?_⟩
      rw [strands_endPoint]
      simp
    · refine ⟨(⟨0, by simp⟩, !b), ?_⟩
      rw [strands_endPoint]
      cases b <;> simp

/-! ### Two strands twisted around each other -/

/-- The arcs of two parallel strands directed downwards. -/
theorem strands_true_true_arc (i : Fin [true, true].length) (t : ℝ) :
    (strands [true, true]).arc i t = ((1 / 2 + (i : ℕ) : ℝ), (0 : ℝ), 1 * (1 - t)) := by
  rw [strands_arc, one_mul]
  fin_cases i <;> rfl

/-- The signed radii of the two strands of `TangleB.twistedPair` have absolute value `1 / 2`. -/
theorem abs_two_mul_twoHelixRadius (i : Fin 2) : |2 * twoHelixRadius i| = 1 / 2 := by
  rw [abs_mul, abs_twoHelixRadius]
  norm_num

/-- Two strands in the box of width `2` and height `1` that start at the points `(1/2, 0, 1)`
and `(3/2, 0, 1)` and descend while turning around the axis `x = 1`, `y = 0` through the total
angle `a`, whose sine vanishes. For `a = 0` these are the two vertical strands of
`strands [true, true]`, for `a = π` a half twist, which exchanges the two end points, and for
`a = 2π` a full twist: the two strands clasp each other. -/
noncomputable def twistedPair (a : ℝ) (ha : Real.sin a = 0) : TangleB 2 0 :=
  ofStrands 2 1 two_pos one_pos (fun i : Fin 2 => helixStrand 1 (2 * twoHelixRadius i) 1 a)
    (fun _ => helixStrand_contDiff _ _ 1 a)
    (fun _ t _ => deriv_helixStrand_ne_zero _ _ a t one_ne_zero)
    (fun i i' t _ t' _ hst => by
      have htt : t = t' := helixStrand_eq_param one_ne_zero hst
      refine ⟨?_, htt⟩
      by_contra hne
      exact helixStrand_ne one_ne_zero
        (fun h' => hne (twoHelixRadius_injective (mul_left_cancel₀ two_ne_zero h'))) t t' hst)
    (fun i t ht => helixStrand_mem_openBox one_pos (by rw [abs_two_mul_twoHelixRadius]; norm_num)
      (by rw [abs_two_mul_twoHelixRadius]; norm_num)
      (by rw [abs_two_mul_twoHelixRadius]; norm_num) ht)
    (fun i => helixStrand_zero_mem (by rw [abs_two_mul_twoHelixRadius]; norm_num)
      (by rw [abs_two_mul_twoHelixRadius]; norm_num))
    (fun i => helixStrand_one_mem (by rw [abs_two_mul_twoHelixRadius]; norm_num)
      (by rw [abs_two_mul_twoHelixRadius]; norm_num) ha)

/-- The box of `TangleB.twistedPair` has width `2`. -/
@[simp] theorem twistedPair_width (a : ℝ) (ha : Real.sin a = 0) : (twistedPair a ha).width = 2 :=
  rfl

/-- The box of `TangleB.twistedPair` has height `1`. -/
@[simp] theorem twistedPair_height (a : ℝ) (ha : Real.sin a = 0) :
    (twistedPair a ha).height = 1 :=
  rfl

/-- The arcs of `TangleB.twistedPair` are the two helix strands of radius `1/2` around the axis
`x = 1`, `y = 0`. -/
theorem twistedPair_arc (a : ℝ) (ha : Real.sin a = 0) (i : Fin 2) (t : ℝ) :
    (twistedPair a ha).arc i t =
      (1 + 2 * twoHelixRadius i * Real.cos (a * t), 2 * twoHelixRadius i * Real.sin (a * t),
        1 * (1 - t)) :=
  rfl

/-- The strands of `TangleB.twistedPair` start at the upper end points of two parallel
strands. -/
theorem twistedPair_arc_zero (a : ℝ) (ha : Real.sin a = 0) (i : Fin 2) :
    (twistedPair a ha).arc i 0 = ((1 / 2 + (i : ℕ) : ℝ), (0 : ℝ), (1 : ℝ)) := by
  rw [twistedPair_arc]
  fin_cases i <;> simp [twoHelixRadius] <;> norm_num

/-- When the total angle is a multiple of `2π`, the strands of `TangleB.twistedPair` end below
their initial points. -/
theorem twistedPair_arc_one (a : ℝ) (ha : Real.sin a = 0) (hc : Real.cos a = 1) (i : Fin 2) :
    (twistedPair a ha).arc i 1 = ((1 / 2 + (i : ℕ) : ℝ), (0 : ℝ), (0 : ℝ)) := by
  rw [twistedPair_arc, mul_one, ha, hc]
  fin_cases i <;> simp [twoHelixRadius] <;> norm_num

/-- When the total angle is an odd multiple of `π`, each strand of `TangleB.twistedPair` ends
below the initial point of the other one. -/
theorem twistedPair_arc_one_of_cos_eq_neg_one (a : ℝ) (ha : Real.sin a = 0)
    (hc : Real.cos a = -1) (i : Fin 2) :
    (twistedPair a ha).arc i 1 = ((3 / 2 - (i : ℕ) : ℝ), (0 : ℝ), (0 : ℝ)) := by
  rw [twistedPair_arc, mul_one, ha, hc]
  fin_cases i <;> simp [twoHelixRadius] <;> norm_num

/-- The end points of `TangleB.twistedPair` are those of two parallel strands. -/
theorem range_endPoint_twistedPair (a : ℝ) (ha : Real.sin a = 0) :
    range (twistedPair a ha).endPoint = range (strands [true, true]).endPoint := by
  rcases Real.sin_eq_zero_iff_cos_eq.1 ha with hc | hc
  · refine congrArg range (funext ?_)
    rintro ⟨i, b⟩
    cases b
    · show (twistedPair a ha).arc i 0 = (strands [true, true]).arc i 0
      rw [twistedPair_arc_zero, strands_true_true_arc]
      norm_num
    · show (twistedPair a ha).arc i 1 = (strands [true, true]).arc i 1
      rw [twistedPair_arc_one a ha hc, strands_true_true_arc]
      norm_num
  · let g : Fin 2 × Bool → Fin 2 × Bool := fun e => (if e.2 then Fin.rev e.1 else e.1, e.2)
    have hg : Function.Surjective g := by
      have hinv : Function.Involutive g := by
        rintro ⟨i, b⟩
        cases b <;> simp [g]
      exact hinv.surjective
    have hE : (twistedPair a ha).endPoint = (strands [true, true]).endPoint ∘ g := by
      funext e
      obtain ⟨i, b⟩ := e
      cases b
      · show (twistedPair a ha).arc i 0 = (strands [true, true]).arc i 0
        rw [twistedPair_arc_zero, strands_true_true_arc]
        norm_num
      · show (twistedPair a ha).arc i 1 = (strands [true, true]).arc (Fin.rev i) 1
        rw [twistedPair_arc_one_of_cos_eq_neg_one a ha hc, strands_true_true_arc]
        fin_cases i <;> norm_num [Fin.rev]
    rw [hE, hg.range_comp]

/-- Each strand of `TangleB.twistedPair` alone is isotopic with free ends to each of two parallel
strands alone. -/
theorem freeEndIsotopic_eraseArc_twistedPair (a : ℝ) (ha : Real.sin a = 0) (i i' : Fin 2) :
    ((twistedPair a ha).eraseArc i).FreeEndIsotopic ((strands [true, true]).eraseArc i') := by
  refine freeEndIsotopic_of_descending (T := (twistedPair a ha).eraseArc i)
    (T' := (strands [true, true]).eraseArc i') ?_ rfl (fun _ _ => rfl) (fun j t => ?_)
  · show (2 : ℝ) = max 1 ((2 : ℕ) : ℝ)
    norm_num
  · rw [eraseArc_arc, strands_true_true_arc]
    rfl

/-- When the total angle is a multiple of `2π`, each strand of `TangleB.twistedPair` alone is
fixed-end isotopic to the parallel strand with the same end points alone. -/
theorem fixedEndIsotopic_eraseArc_twistedPair (a : ℝ) (ha : Real.sin a = 0)
    (hc : Real.cos a = 1) (i : Fin 2) :
    ((twistedPair a ha).eraseArc i).FixedEndIsotopic ((strands [true, true]).eraseArc i) := by
  refine fixedEndIsotopic_of_descending (T := (twistedPair a ha).eraseArc i)
    (T' := (strands [true, true]).eraseArc i) ?_ rfl (fun _ _ => rfl) (fun j t => ?_)
    (fun j => ?_) (fun j => ?_)
  · show (2 : ℝ) = max 1 ((2 : ℕ) : ℝ)
    norm_num
  · rw [eraseArc_arc, strands_true_true_arc]
    rfl
  · rw [eraseArc_arc, eraseArc_arc, twistedPair_arc_zero, strands_true_true_arc]
    norm_num
  · rw [eraseArc_arc, eraseArc_arc, twistedPair_arc_one a ha hc, strands_true_true_arc]
    norm_num

end TangleB
