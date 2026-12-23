/-
The lifts of the curves of a pants system.
-/
import Canon.Lemmas.Covering.Lines
import Canon.Lemmas.Teichmuller.Penner.CuspNormalForm
import Canon.Lemmas.Teichmuller.Penner.LengthTrace
import Canon.Lemmas.Teichmuller.Penner.PantsPiece

/-!
# Lifts of the curves of a pants system

The lifts of the curves are disjoint closed lines, finitely many near each compact set, and no
lift is a closed curve: an innermost one would bound a disc over a piece.

* `Teichmuller.IsUniformization.smul_eq_of_zpow`: there is no torsion.
* `Teichmuller.mem_of_isPreconnected`: a connected set over the pieces stays in a component.
* `Teichmuller.deck_smul_ne`: **no lift is closed**.
-/

open UpperHalfPlane Topology Filter Set
open scoped MatrixGroups Pointwise

noncomputable section

namespace Teichmuller

variable {S : Type*} [TopologicalSpace S] {Δ : Subgroup SL(2, ℝ)} {p : ℍ → S} {κ : Type*}
  {c : κ → C(Circle, S)}

/-- A closed curve read on the line, one turn for each unit. -/
def turns (c : C(Circle, S)) (s : ℝ) : S := c (Circle.exp (2 * Real.pi * s))

/-- The turns form a continuous curve. -/
theorem continuous_turns (c : C(Circle, S)) : Continuous (turns c) :=
  c.continuous.comp (by fun_prop)

/-- The turns repeat after one unit. -/
theorem turns_add_one (c : C(Circle, S)) (s : ℝ) : turns c (s + 1) = turns c s :=
  congrArg c (circle_exp_two_pi_add_one s)

/-- The turns cover the whole curve. -/
theorem range_turns (c : C(Circle, S)) : range (turns c) = range c := by
  refine Function.Surjective.range_comp (f := fun s : ℝ => Circle.exp (2 * Real.pi * s)) (fun u => ?_) c
  exact ⟨Complex.arg u / (2 * Real.pi), by
    show Circle.exp (2 * Real.pi * (_ / (2 * Real.pi))) = u
    rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg]⟩

/-- Along a simple curve equal values lie whole turns apart. -/
theorem exists_int_of_turns_eq {c : C(Circle, S)} (hc : Function.Injective c) (s t : ℝ)
    (h : turns c s = turns c t) : ∃ k : ℤ, t = s + k := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hc h).symm
  exact ⟨m, mul_left_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) (by rw [hm]; ring)⟩

/-- No element that moves a point has a power that fixes it. -/
theorem IsUniformization.smul_eq_of_zpow (hp : IsUniformization Δ p) {g : SL(2, ℝ)} (hg : g ∈ Δ)
    {n : ℤ} (hn : n ≠ 0) {z : ℍ} (h : g ^ n • z = z) (w : ℍ) : g • w = w := by
  by_contra hw
  have hne : ∀ u : ℍ, g • u ≠ u := fun u hu => hw (hp.smul_eq_of_fix hg hu w)
  have hn' := hp.smul_eq_of_fix (Δ.zpow_mem hg n) h
  obtain ⟨q, ⟨t, ht, hq⟩ | ⟨t, ht, hq⟩⟩ := exists_translation_or_dilation hne
  · have e := zpow_smul_of_smul hq n UpperHalfPlane.I
    rw [hn', smul_left_cancel_iff, trans_zpow] at e
    have := congrArg UpperHalfPlane.re e
    rw [trans_smul_re] at this
    exact mul_ne_zero (Int.cast_ne_zero.2 hn) ht (by linarith)
  · have e := zpow_smul_of_smul hq n UpperHalfPlane.I
    rw [hn', smul_left_cancel_iff, dil_zpow] at e
    have := congrArg UpperHalfPlane.im e
    rw [dil_smul_im, UpperHalfPlane.I_im, mul_one, eq_comm, Real.exp_eq_one_iff] at this
    exact mul_ne_zero (Int.cast_ne_zero.2 hn) ht (by linarith)

/-- A finite orbit is an orbit of a fixed point. -/
theorem IsUniformization.smul_eq_of_mem_compact (hp : IsUniformization Δ p) [T1Space S]
    {g : SL(2, ℝ)} (hg : g ∈ Δ) {K : Set ℍ} (hK : IsCompact K) {z : ℍ}
    (h : ∀ n : ℤ, g ^ n • z ∈ K) (w : ℍ) : g • w = w := by
  have cov : IsCoveringMap p := isCoveringMap_of_orbits Δ p hp.2.1 hp.2.2.1 hp.2.2.2
  have hfin : (K ∩ p ⁻¹' {p z}).Finite :=
    (hK.inter_right (isClosed_singleton.preimage cov.continuous)).finite
      ((IsDiscrete.mk (cov (p z)).discreteTopology_fiber).mono inter_subset_right)
  have := hfin.to_subtype
  obtain ⟨n, m, hnm, e⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℤ =>
    (⟨g ^ n • z, h n, hp.apply_smul (Δ.zpow_mem hg n) z⟩ : ↥(K ∩ p ⁻¹' {p z})))
  refine hp.smul_eq_of_zpow hg (sub_ne_zero.2 hnm) (z := z) ?_ w
  have e' : g ^ n • z = g ^ m • z := congrArg Subtype.val e
  rw [sub_eq_neg_add, zpow_add, mul_smul, e', ← mul_smul, ← zpow_add,
    neg_add_cancel, zpow_zero, one_smul]

/-- The union of a finite system of curves is closed. -/
theorem isClosed_iUnion_range [Finite κ] [T2Space S] (c : κ → C(Circle, S)) :
    IsClosed (⋃ i, range (c i)) :=
  isClosed_iUnion_of_finite fun i => (isCompact_range (c i).continuous).isClosed

/-- A connected set over the pieces that meets an open set bounded over the curves lies in it. -/
theorem mem_of_isPreconnected {R A : Set ℍ} (hR : IsOpen R)
    (hfr : ∀ z ∈ frontier R, p z ∈ ⋃ i, range (c i)) (hA : IsPreconnected A)
    (hfree : ∀ z ∈ A, p z ∉ ⋃ i, range (c i)) (hne : (R ∩ A).Nonempty) : A ⊆ R := by
  refine hA.subset_left_of_subset_union hR isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) (fun a ha => ?_) (by rwa [inter_comm])
  by_contra h
  rw [mem_union, mem_compl_iff, not_or, not_not] at h
  exact hfree a ha (hfr a ⟨h.2, by rw [hR.interior_eq]; exact h.1⟩)

/-- The group permutes the open connected sets bounded over the curves. -/
theorem smul_mem_of_mem (hp : IsUniformization Δ p) {R : Set ℍ} (hR : IsOpen R)
    (hconn : IsPreconnected R) (hfree : ∀ z ∈ R, p z ∉ ⋃ i, range (c i))
    (hfr : ∀ z ∈ frontier R, p z ∈ ⋃ i, range (c i)) {γ : SL(2, ℝ)} (hγ : γ ∈ Δ) {z : ℍ}
    (hz : z ∈ R) (hγz : γ • z ∈ R) (n : ℤ) : γ ^ n • z ∈ R := by
  have hfwd : ∀ δ ∈ Δ, (∃ u ∈ R, δ • u ∈ R) → ∀ w ∈ R, δ • w ∈ R := by
    rintro δ hδ ⟨u, hu, hδu⟩ w hw
    exact mem_of_isPreconnected hR hfr (hconn.image _ (continuous_const_smul δ).continuousOn)
      (by rintro _ ⟨v, hv, rfl⟩; rw [hp.apply_smul hδ]; exact hfree v hv)
      ⟨δ • u, hδu, mem_image_of_mem _ hu⟩ (mem_image_of_mem _ hw)
  induction n using Int.induction_on with
  | zero => simpa using hz
  | succ k ih =>
    rw [zpow_add_one, (Commute.self_zpow γ _).symm.eq, mul_smul]
    exact hfwd γ hγ ⟨z, hz, hγz⟩ _ ih
  | pred k ih =>
    rw [zpow_sub_one, (Commute.self_zpow γ _).symm.inv_right.eq, mul_smul]
    exact hfwd γ⁻¹ (Δ.inv_mem hγ) ⟨γ • z, hγz, by rwa [inv_smul_smul]⟩ _ ih

variable [Finite κ] [T2Space S] (hp : IsUniformization Δ p) (hc : IsPantsSystem c)

include hp hc

omit [Finite κ] [T2Space S] in
/-- Lifts that meet lift one curve and differ by whole turns. -/
theorem eq_and_exists_int_of_lift_eq {i j : κ} {l m : C(ℝ, ℍ)}
    (hl : ∀ s, p (l s) = turns (c i) s) (hm : ∀ s, p (m s) = turns (c j) s) {s t : ℝ}
    (h : l s = m t) : i = j ∧ ∃ k : ℤ, ∀ u, m (u + k) = l u := by
  have hij : i = j := by
    by_contra hij
    have hmem : turns (c i) s ∈ range (c j) :=
      ⟨Circle.exp (2 * Real.pi * t), by rw [← hl, h, hm]; rfl⟩
    exact disjoint_left.1 (hc.2.1 hij) ⟨_, rfl⟩ hmem
  subst hij
  have cov : IsCoveringMap p := isCoveringMap_of_orbits Δ p hp.2.1 hp.2.2.1 hp.2.2.2
  obtain ⟨k, -, hk⟩ := cov.exists_int_forall_eq_add_of_lift_eq (turns_add_one (c i))
    (exists_int_of_turns_eq (hc.1 i).injective) l.continuous m.continuous hl hm h
  exact ⟨rfl, k, hk⟩

omit [Finite κ] [T2Space S] in
/-- Lifts that meet have one image. -/
theorem range_eq_of_lift_eq {i j : κ} {l m : C(ℝ, ℍ)}
    (hl : ∀ s, p (l s) = turns (c i) s) (hm : ∀ s, p (m s) = turns (c j) s) {s t : ℝ}
    (h : l s = m t) : range l = range m := by
  obtain ⟨-, k, hk⟩ := eq_and_exists_int_of_lift_eq hp hc hl hm h
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨u, rfl⟩
    exact ⟨u + k, hk u⟩
  · rintro _ ⟨u, rfl⟩
    exact ⟨u - k, by rw [← hk, sub_add_cancel]⟩

omit hc [Finite κ] [T2Space S] in
/-- The translate of a lift is a lift. -/
theorem exists_lift_smul {i : κ} {l : C(ℝ, ℍ)} (hl : ∀ s, p (l s) = turns (c i) s)
    {γ : SL(2, ℝ)} (hγ : γ ∈ Δ) :
    ∃ m : C(ℝ, ℍ), (∀ s, p (m s) = turns (c i) s) ∧ ∀ s, m s = γ • l s :=
  ⟨⟨fun s => γ • l s, (continuous_const_smul γ).comp l.continuous⟩,
    fun s => (hp.apply_smul hγ _).trans (hl s), fun _ => rfl⟩

omit hc [Finite κ] [T2Space S] in
/-- A lift moves on by a deck element in each turn. -/
theorem exists_deck_lift {i : κ} {l : C(ℝ, ℍ)} (hl : ∀ s, p (l s) = turns (c i) s) :
    ∃ N ∈ Δ, ∀ (n : ℤ) (s : ℝ), l (s + n) = N ^ n • l s := by
  obtain ⟨N, hN, hN0⟩ := (hp.2.2.2 (l 0) (l 1)).1 (by
    rw [hl, hl, ← turns_add_one _ 0, zero_add])
  have h1 := hp.lift_add_one hl hN hN0
  refine ⟨N, hN, fun n => ?_⟩
  induction n using Int.induction_on with
  | zero => intro s; simp
  | succ k ih =>
    intro s
    rw [zpow_add_one, mul_smul, ← h1, ← ih]
    push_cast
    ring_nf
  | pred k ih =>
    intro s
    have e : N⁻¹ • l s = l (s - 1) := by rw [inv_smul_eq_iff, ← h1, sub_add_cancel]
    rw [zpow_sub_one, mul_smul, e, ← ih]
    push_cast
    ring_nf

omit [Finite κ] [T2Space S] in
/-- An element carrying a point of a lift to the lift acts as a power of its deck element. -/
theorem exists_zpow_of_smul_mem_range {i : κ} {l : C(ℝ, ℍ)}
    (hl : ∀ s, p (l s) = turns (c i) s) {N : SL(2, ℝ)} (hN : N ∈ Δ)
    (hNl : ∀ (n : ℤ) (s : ℝ), l (s + n) = N ^ n • l s) {γ : SL(2, ℝ)} (hγ : γ ∈ Δ) {s : ℝ}
    (h : γ • l s ∈ range l) : ∃ n : ℤ, ∀ z : ℍ, γ • z = N ^ n • z := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨k, rfl⟩ := exists_int_of_turns_eq (hc.1 i).injective s t (by
    rw [← hl, ← hl, ht, hp.apply_smul hγ])
  exact ⟨k, hp.smul_eq_smul hγ (Δ.zpow_mem hN k) (z := l s) (by rw [← ht, hNl])⟩

omit hc [Finite κ] [T2Space S] in
/-- Every point over the curves lies on a lift. -/
theorem exists_lift_of_mem {z : ℍ} (hz : p z ∈ ⋃ i, range (c i)) :
    ∃ (i : κ) (l : C(ℝ, ℍ)), (∀ s, p (l s) = turns (c i) s) ∧ z ∈ range l := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 hz
  rw [← range_turns] at hi
  obtain ⟨t, ht⟩ := hi
  have cov : IsCoveringMap p := isCoveringMap_of_orbits Δ p hp.2.1 hp.2.2.1 hp.2.2.2
  obtain ⟨K, hK, hpK, hKt⟩ := cov.exists_lift_of_eq (continuous_turns (c i)) t z ht.symm
  exact ⟨i, ⟨K, hK⟩, hpK, t, hKt⟩

/-- The lifts are locally finite. -/
theorem finite_lifts_meeting {K : Set ℍ} (hK : IsCompact K) :
    {L : Set ℍ | ∃ (i : κ) (l : C(ℝ, ℍ)), (∀ s, p (l s) = turns (c i) s) ∧ range l = L ∧
      (L ∩ K).Nonempty}.Finite := by
  have cov : IsCoveringMap p := isCoveringMap_of_orbits Δ p hp.2.1 hp.2.2.1 hp.2.2.2
  refine (finite_iUnion fun i => cov.finite_setOf_mem_lines_inter_nonempty
    (continuous_turns (c i)) (turns_add_one (c i)) (exists_int_of_turns_eq (hc.1 i).injective)
    hK).subset ?_
  rintro L ⟨i, l, hl, rfl, hne⟩
  exact mem_iUnion.2 ⟨i, Separation.range_mem_lines l.continuous hl, hne⟩

omit [Finite κ] in
/-- A lift is closed in the half-plane. -/
theorem isClosed_range_lift {i : κ} {l : C(ℝ, ℍ)} (hl : ∀ s, p (l s) = turns (c i) s) :
    IsClosed (range l) :=
  (isCoveringMap_of_orbits Δ p hp.2.1 hp.2.2.1 hp.2.2.2).isClosed_range_of_lift
    (continuous_turns (c i)) (turns_add_one (c i)) (exists_int_of_turns_eq (hc.1 i).injective)
    l.continuous hl

omit [Finite κ] in
/-- A lift with compact image is a Jordan curve, and its deck element moves no point. -/
theorem isJordanCurve_of_isCompact {i : κ} {l : C(ℝ, ℍ)} (hl : ∀ s, p (l s) = turns (c i) s)
    {K : Set ℍ} (hK : IsCompact K) (hlK : range l ⊆ K) :
    Jordan.IsJordanCurve (UpperHalfPlane.coe '' range l) := by
  obtain ⟨N, hN, hNl⟩ := exists_deck_lift hp hl
  have hfix : ∀ z : ℍ, N • z = z := hp.smul_eq_of_mem_compact hN hK (z := l 0) fun n =>
    hlK ⟨0 + n, hNl n 0⟩
  have hper : Function.Periodic l 1 := fun s => by
    have := hNl 1 s
    rw [Int.cast_one, zpow_one, hfix] at this
    exact this
  set e := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm
  have hlift : Continuous hper.lift := by
    rw [isQuotientMap_quotient_mk'.continuous_iff]
    exact l.continuous
  refine ⟨fun u => (hper.lift (e u) : ℂ), UpperHalfPlane.continuous_coe.comp
    (hlift.comp e.continuous), fun u v huv => e.injective ?_, ?_⟩
  · replace huv : hper.lift (e u) = hper.lift (e v) := UpperHalfPlane.ext huv
    revert huv
    generalize e u = a
    generalize e v = b
    induction a using QuotientAddGroup.induction_on with | _ a =>
    induction b using QuotientAddGroup.induction_on with | _ b =>
    intro hab
    obtain ⟨k, rfl⟩ := exists_int_of_turns_eq (hc.1 i).injective a b (by
      rw [← hl, ← hl]; exact congrArg p hab)
    simp
  · rw [range_comp' UpperHalfPlane.coe, show (fun u => hper.lift (e u)) = hper.lift ∘ e from rfl,
      e.surjective.range_comp hper.lift]
    congr 1
    ext z
    constructor
    · rintro ⟨a, rfl⟩
      induction a using QuotientAddGroup.induction_on with | _ a => exact ⟨a, rfl⟩
    · rintro ⟨s, rfl⟩
      exact ⟨(s : AddCircle (1 : ℝ)), rfl⟩

omit hp hc [Finite κ] [T2Space S] in
/-- The cell of a Jordan curve of the half-plane is in the half-plane. -/
theorem cell_subset_upperHalfPlane {J : Set ℂ} (hJ : IsCompact J) (him : ∀ w ∈ J, 0 < w.im) :
    ∀ w ∈ Jordan.cell J, 0 < w.im := by
  rintro w (hw | hw)
  · by_contra hle
    have hsub : {v : ℂ | v.im ≤ 0} ⊆ Jordan.inside J :=
      ((convex_halfSpace_im_le (r := 0)).isPreconnected.subset_connectedComponentIn
        (show w ∈ {v : ℂ | v.im ≤ 0} from not_lt.1 hle)
        (fun v hv hv' => absurd hv (not_le.2 (him v hv')) : _ ⊆ Jᶜ)).trans
          (Jordan.connectedComponentIn_subset_inside hw)
    obtain ⟨r, hr⟩ := (Jordan.isBounded_inside hJ).subset_closedBall 0
    have h := hr (hsub (show ((|r| + 1 : ℝ) : ℂ).im ≤ 0 by simp))
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)] at h
    linarith [le_abs_self r]
  · exact him w hw

/-- **No lift is closed.** The deck element of a lift moves every point. -/
theorem deck_smul_ne {i : κ} {l : C(ℝ, ℍ)} (hl : ∀ s, p (l s) = turns (c i) s) {N : SL(2, ℝ)}
    (hN : N ∈ Δ) (hNl : ∀ (n : ℤ) (s : ℝ), l (s + n) = N ^ n • l s) (z : ℍ) : N • z ≠ z := by
  intro hz
  -- the closed lift and the cell it bounds
  have hK : IsCompact (range l) := by
    have hper : Function.Periodic l 1 := fun s => by
      have := hNl 1 s
      rw [Int.cast_one, zpow_one, hp.smul_eq_of_fix hN hz] at this
      exact this
    rw [← hper.image_Icc one_pos 0]
    exact isCompact_Icc.image l.continuous
  have hJ₀ := isJordanCurve_of_isCompact hp hc hl hK Subset.rfl
  have him₀ : ∀ w ∈ UpperHalfPlane.coe '' range l, 0 < w.im := by
    rintro _ ⟨u, -, rfl⟩
    exact u.im_pos
  set Q : Set ℍ := UpperHalfPlane.coe ⁻¹' Jordan.cell (UpperHalfPlane.coe '' range l)
  have hQ : IsCompact Q := by
    have hcell : IsCompact (Jordan.cell (UpperHalfPlane.coe '' range l)) := by
      obtain ⟨γ, hγ, hγi, hγr⟩ := hJ₀
      obtain ⟨f, hf, -, hfr⟩ := Jordan.exists_isEmbedding_closedBall hγ hγi
      have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
        isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
      rw [← hγr, ← hfr]
      exact isCompact_range hf.continuous
    rw [UpperHalfPlane.isEmbedding_coe.isCompact_iff, image_preimage_eq_inter_range,
      inter_eq_left.2 (?_ : _ ⊆ range UpperHalfPlane.coe)]
    · exact hcell
    · exact fun w hw => ⟨⟨w, cell_subset_upperHalfPlane hJ₀.isCompact him₀ w hw⟩, rfl⟩
  -- an innermost lift in the cell
  set F := {L : Set ℍ | ∃ (j : κ) (m : C(ℝ, ℍ)), (∀ s, p (m s) = turns (c j) s) ∧ range m = L ∧
    L ⊆ Q}
  have hF : F.Finite := (finite_lifts_meeting hp hc hQ).subset fun L ⟨j, m, hm, hL, hLQ⟩ =>
    ⟨j, m, hm, hL, hL ▸ ⟨m 0, mem_range_self 0, hLQ (hL ▸ mem_range_self 0)⟩⟩
  have hlF : range l ∈ F := ⟨i, l, hl, rfl, fun u hu => Or.inr (mem_image_of_mem _ hu)⟩
  obtain ⟨L, ⟨⟨j, m, hm, rfl, hLQ⟩, hJsub⟩, hmin⟩ := (hF.inter_of_left
      {L | Jordan.inside (UpperHalfPlane.coe '' L) ⊆
        Jordan.inside (UpperHalfPlane.coe '' range l)}).exists_minimalFor
    (fun L => Jordan.inside (UpperHalfPlane.coe '' L)) _ ⟨range l, hlF, Subset.rfl⟩
  have hJ := isJordanCurve_of_isCompact hp hc hm hQ hLQ
  set J := UpperHalfPlane.coe '' range m
  have himJ : ∀ w ∈ J, 0 < w.im := by
    rintro _ ⟨u, -, rfl⟩
    exact u.im_pos
  set R : Set ℍ := UpperHalfPlane.coe ⁻¹' Jordan.inside J
  have hRimg : UpperHalfPlane.coe '' R = Jordan.inside J := by
    rw [image_preimage_eq_inter_range, inter_eq_left]
    exact fun w hw => ⟨⟨w, cell_subset_upperHalfPlane hJ.isCompact himJ w (Or.inl hw)⟩, rfl⟩
  have hfree : ∀ u ∈ R, p u ∉ ⋃ i, range (c i) := by
    intro u hu hpu
    obtain ⟨k, q, hq, huq⟩ := exists_lift_of_mem hp hpu
    have hd : Disjoint (range m) (range q) := by
      refine disjoint_left.2 ?_
      rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
      rw [← range_eq_of_lift_eq hp hc hm hq ht.symm] at huq
      exact disjoint_left.1 (Jordan.disjoint_inside J) hu (mem_image_of_mem _ huq)
    have hq_in : UpperHalfPlane.coe '' range q ⊆ Jordan.inside J := by
      refine Jordan.subset_inside_of_isPreconnected
        ((isPreconnected_range q.continuous).image _
          UpperHalfPlane.continuous_coe.continuousOn) ?_ (mem_image_of_mem _ huq) hu
      rw [disjoint_image_iff UpperHalfPlane.isEmbedding_coe.injective]
      exact hd.symm
    have hqQ : range q ⊆ Q := fun w hw => Or.inl (hJsub (hq_in (mem_image_of_mem _ hw)))
    have hJ' := isJordanCurve_of_isCompact hp hc hq hQ hqQ
    set J' := UpperHalfPlane.coe '' range q
    have hout : Jordan.outside J ⊆ Jordan.outside J' := by
      have hd' : Disjoint (Jordan.outside J) J' := disjoint_left.2 fun w hw hw' =>
        disjoint_left.1 (Jordan.disjoint_inside_outside J) (hq_in hw') hw
      suffices h : (Jordan.outside J ∩ Jordan.outside J').Nonempty by
        obtain ⟨v, hv, hv'⟩ := h
        exact Jordan.subset_outside_of_isPreconnected hJ.isConnected_outside.isPreconnected hd'
          hv hv'
      by_contra hne
      refine Jordan.not_isBounded_outside hJ.isCompact
        ((Jordan.isBounded_inside hJ'.isCompact).subset fun w hw => ?_)
      rcases Jordan.mem_inside_or_mem_outside (K := J') (a := w)
        (fun hw' => disjoint_left.1 (Jordan.disjoint_inside_outside J) (hq_in hw') hw) with h | h
      · exact h
      · exact absurd ⟨w, hw, h⟩ hne
    have hin : Jordan.inside J' ⊆ Jordan.inside J := by
      intro w hw
      by_contra hw'
      have hcl : w ∈ closure (Jordan.outside J) := by
        rw [hJ.closure_outside]
        by_cases hwJ : w ∈ J
        · exact Or.inr hwJ
        · exact Or.inl ((Jordan.mem_inside_or_mem_outside hwJ).resolve_left hw')
      obtain ⟨v, hv, hv'⟩ := mem_closure_iff.1 hcl _ hJ'.isOpen_inside hw
      exact disjoint_left.1 (Jordan.disjoint_inside_outside J') hv (hout hv')
    have huJ := hmin ⟨⟨k, q, hq, rfl, hqQ⟩, hin.trans hJsub⟩ hin hu
    exact disjoint_left.1 (Jordan.disjoint_inside J') huJ (mem_image_of_mem _ huq)
  have hfr : ∀ u ∈ frontier R, p u ∈ ⋃ i, range (c i) := by
    intro u hu
    have h := UpperHalfPlane.continuous_coe.frontier_preimage_subset _ hu
    rw [mem_preimage, hJ.frontier_inside] at h
    obtain ⟨v, ⟨s, rfl⟩, hvu⟩ := h
    rw [← UpperHalfPlane.ext hvu, hm]
    exact mem_iUnion.2 ⟨j, _, rfl⟩
  have hRopen : IsOpen R := hJ.isOpen_inside.preimage UpperHalfPlane.continuous_coe
  have hsc : IsSimplyConnected R := by
    rw [← UpperHalfPlane.isEmbedding_coe.isSimplyConnected_image, hRimg]
    exact isSimplyConnected_inside hJ
  refine false_of_commutative_disc hp hc hRopen hsc hfree hfr fun γ hγ δ _ hγR _ w => ?_
  obtain ⟨u, hu, hγu⟩ := hγR
  have htriv := hp.smul_eq_of_mem_compact hγ hQ (z := u) fun n =>
    Or.inl (hJsub (smul_mem_of_mem hp hRopen hsc.isPathConnected.isConnected.isPreconnected hfree
      hfr hγ hu hγu n))
  rw [htriv, htriv]

end Teichmuller
