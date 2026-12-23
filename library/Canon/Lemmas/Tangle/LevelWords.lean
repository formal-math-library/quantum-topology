/-
Levels of a tangle diagram: finiteness of a level, the word of its strands, the nodes, and the
levels of a diagram in general position with respect to the height.
-/
import Canon.Lemmas.Tangle.MorseWordBasic
import Canon.Lemmas.Tangle.MorseWordInvariance

/-!
# The levels of a tangle diagram

A level of a tangle is the set of its points at one height. This file shows when a level has a
word in the sense of `Canon.Lemmas.Tangle.MorseWord`, for one tangle and with hypotheses on its
points and velocities only.

* `TangleB.finite_jets_height_eq`: a level is finite when at each of its points some derivative
  of positive order of the height along the tangle does not vanish.
* `TangleB.exists_isStrandWord_of_alone`: the strands of a finite level in a window have a word
  when its points in the window are regular for the height and alone over their points of the
  plane; `TangleB.exists_isStrandWord_left_right` is the case of the two windows on the two
  sides of a point of the plane.
* `TangleB.exists_isNode`: a point of the plane under a critical point of the height or under
  two points of the tangle is a node, when the diagram is in general position over it.
* `TangleB.exists_isLevelWord_or_isLayerAt`: a level all of whose nodes lie over one point of the
  plane is regular or carries one node.
* `TangleB.exists_isLevelWord_of_face`: the bottom level and the top level are regular when the
  arcs are transversal to the faces.
-/

open Set Filter Autonomous.WordCat
open scoped Topology ContDiff

namespace TangleB

variable {a c : ℕ}

/-! ### Isolated points of the levels of a function -/

/-- A differentiable function whose derivative does not vanish near `t`, except possibly at
`t`, does not take the value `c` near `t`, except possibly at `t`. -/
theorem eventually_ne_of_eventually_deriv_ne_zero {g : ℝ → ℝ} (hg : Differentiable ℝ g) {t : ℝ}
    (h : ∀ᶠ s in 𝓝[≠] t, deriv g s ≠ 0) (c : ℝ) : ∀ᶠ s in 𝓝[≠] t, g s ≠ c := by
  by_cases hc : g t = c
  · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 h
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds t hε] with s hs hne hgs
    rw [Metric.mem_ball, Real.dist_eq] at hs
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨r, hr, hr0⟩ := exists_deriv_eq_zero hlt hg.continuous.continuousOn
        (hgs.trans hc.symm)
      refine hball ⟨?_, ne_of_lt hr.2⟩ hr0
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      rw [abs_lt] at hs
      constructor <;> linarith [hr.1, hr.2]
    · obtain ⟨r, hr, hr0⟩ := exists_deriv_eq_zero hgt hg.continuous.continuousOn
        (hc.trans hgs.symm)
      refine hball ⟨?_, ne_of_gt hr.1⟩ hr0
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      rw [abs_lt] at hs
      constructor <;> linarith [hr.1, hr.2]
  · exact (hg.continuous.continuousAt.eventually_ne hc).filter_mono nhdsWithin_le_nhds

/-- A smooth function with a nonvanishing derivative of some positive order at `t` does not
take the value `c` near `t`, except possibly at `t`. -/
theorem eventually_ne_of_iteratedDeriv_ne_zero {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {t : ℝ} {n : ℕ}
    (h : iteratedDeriv (n + 1) g t ≠ 0) (c : ℝ) : ∀ᶠ s in 𝓝[≠] t, g s ≠ c := by
  induction n generalizing g c with
  | zero =>
    rw [zero_add, iteratedDeriv_one] at h
    exact (hg.differentiable (by simp) t).hasDerivAt.eventually_ne h
  | succ n ih =>
    rw [iteratedDeriv_succ'] at h
    exact eventually_ne_of_eventually_deriv_ne_zero (hg.differentiable (by simp))
      (ih ((contDiff_infty_iff_deriv.1 hg).2) h 0) c

/-- A level of a smooth function meets a compact interval in a finite set, when at each of its
points there some derivative of positive order of the function does not vanish. -/
theorem finite_level_of_iteratedDeriv_ne_zero {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {z a b : ℝ}
    (h : ∀ t ∈ Icc a b, g t = z → ∃ n, iteratedDeriv (n + 1) g t ≠ 0) :
    {t ∈ Icc a b | g t = z}.Finite := by
  have hclosed : IsClosed {t ∈ Icc a b | g t = z} :=
    isClosed_Icc.inter (isClosed_eq hg.continuous continuous_const)
  have hcompact : IsCompact {t ∈ Icc a b | g t = z} :=
    isCompact_Icc.of_isClosed_subset hclosed fun t ht => ht.1
  refine hcompact.finite (isDiscrete_iff_nhdsNE.2 fun t ht => ?_)
  obtain ⟨n, hn⟩ := h t ht.1 ht.2
  rw [Filter.inf_principal_eq_bot]
  filter_upwards [eventually_ne_of_iteratedDeriv_ne_zero hg hn z] with s hs hmem
  exact hs hmem.2

/-! ### The points of a level -/

/-- The points of a tangle at the height `z` are finitely many, when at each of them some
derivative of positive order of the height along the tangle does not vanish. -/
theorem finite_jets_height_eq (T : TangleB a c) {z : ℝ}
    (h : ∀ κ, ∀ t ∈ Icc (0 : ℝ) 1, (T.comp κ t).2.2 = z →
      ∃ n, iteratedDeriv (n + 1) (fun τ => (T.comp κ τ).2.2) t ≠ 0) :
    {j | j ∈ T.jets ∧ j.1.2.2 = z}.Finite := by
  refine (finite_iUnion fun κ => ((finite_level_of_iteratedDeriv_ne_zero
    (T.contDiff_comp_height κ) (h κ)).image fun t => (T.comp κ t, deriv (T.comp κ) t))).subset ?_
  rintro j ⟨hj, hz⟩
  obtain ⟨κ, t, ht, rfl⟩ := T.mem_jets_iff_comp.1 hj
  exact mem_iUnion.2 ⟨κ, t, ⟨ht, hz⟩, rfl⟩

/-- The points of a tangle at the height `z` are finitely many, when the critical points of
the height among them are nondegenerate. -/
theorem finite_jets_height_eq_of_nondegenerate (T : TangleB a c) {z : ℝ}
    (h : ∀ κ, ∀ t ∈ Icc (0 : ℝ) 1, (T.comp κ t).2.2 = z → (deriv (T.comp κ) t).2.2 = 0 →
      iteratedDeriv 2 (fun τ => (T.comp κ τ).2.2) t ≠ 0) :
    {j | j ∈ T.jets ∧ j.1.2.2 = z}.Finite := by
  refine T.finite_jets_height_eq fun κ t ht hz => ?_
  by_cases h0 : (deriv (T.comp κ) t).2.2 = 0
  · exact ⟨1, h κ t ht hz h0⟩
  · exact ⟨0, by rwa [zero_add, iteratedDeriv_one, T.deriv_comp_height]⟩

/-- The abscissa of a point of a tangle lies strictly between `0` and the width of the box. -/
theorem fst_mem_Ioo_of_mem_jets (T : TangleB a c) {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hj : j ∈ T.jets) : 0 < j.1.1 ∧ j.1.1 < T.width := by
  have hc : j.1 ∈ T.carrier := by
    rw [carrier_eq_image_jets]
    exact ⟨j, hj, rfl⟩
  rcases T.mem_openBox_or_eq_endPoint hc with hb | ⟨e, he⟩
  · exact ⟨hb.1, hb.2.1⟩
  · have := T.endPoint_mem_endLines e
    rw [← he] at this
    exact ⟨this.1, this.2.1⟩

/-- No point of a tangle lies over the two vertical sides of its box. -/
theorem isClearLevel_zero_width (T : TangleB a c) (z : ℝ) : T.IsClearLevel 0 T.width z :=
  fun _ hj _ => ⟨(T.fst_mem_Ioo_of_mem_jets hj).1.ne', (T.fst_mem_Ioo_of_mem_jets hj).2.ne⟩

/-! ### The word of the strands of a level -/

/-- The strands of a level in a window have a word, when the points of the level in the window
are finitely many, regular for the height, and lie over different points of the plane. -/
theorem exists_isStrandWord (T : TangleB a c) {x₀ x₁ z : ℝ}
    (hfin : (T.levelJets x₀ x₁ z).Finite) (hreg : ∀ j ∈ T.levelJets x₀ x₁ z, j.2.2.2 ≠ 0)
    (hinj : ∀ j ∈ T.levelJets x₀ x₁ z, ∀ j' ∈ T.levelJets x₀ x₁ z, j.1.1 = j'.1.1 → j = j') :
    ∃ l, T.IsStrandWord x₀ x₁ z l := by
  classical
  set js := hfin.toFinset.toList.mergeSort (fun j j' => decide (j.1.1 ≤ j'.1.1)) with hjs
  have hmem : ∀ j, j ∈ js ↔ j ∈ T.levelJets x₀ x₁ z := fun j => by
    rw [hjs, List.mem_mergeSort, Finset.mem_toList, Finite.mem_toFinset]
  have hsorted : js.Pairwise (fun j j' => j.1.1 ≤ j'.1.1) := by
    have := List.pairwise_mergeSort (le := fun j j' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
      decide (j.1.1 ≤ j'.1.1)) (fun _ _ _ h h' => by
        simp only [decide_eq_true_eq] at h h' ⊢
        exact h.trans h') (fun x y => by
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact le_total _ _) hfin.toFinset.toList
    simpa using this
  have hnodup : js.Nodup := (List.mergeSort_perm _ _).nodup_iff.2 (Finset.nodup_toList _)
  refine ⟨jetSigns js, js, hmem, ?_, fun j hj => hreg j ((hmem j).1 hj), rfl⟩
  refine (hsorted.and hnodup).imp_of_mem ?_
  rintro j j' hj hj' ⟨hle, hne⟩
  exact lt_of_le_of_ne hle fun h => hne (hinj j ((hmem j).1 hj) j' ((hmem j').1 hj') h)

/-- The strands of a level in a window have a word, when the points of the level are finitely
many and those in the window are regular for the height and alone over their points of the
plane. -/
theorem exists_isStrandWord_of_alone (T : TangleB a c) {x₀ x₁ z : ℝ}
    (hfin : {j | j ∈ T.jets ∧ j.1.2.2 = z}.Finite)
    (h : ∀ j ∈ T.levelJets x₀ x₁ z,
      j.2.2.2 ≠ 0 ∧ ∀ j' ∈ T.jets, proj j'.1 = proj j.1 → j'.1 = j.1) :
    ∃ l, T.IsStrandWord x₀ x₁ z l := by
  refine T.exists_isStrandWord (hfin.subset fun j hj => ⟨hj.1, hj.2.1⟩) (fun j hj => (h j hj).1)
    fun j hj j' hj' hx => ?_
  refine (T.jets_ext hj'.1 hj.1 ((h j hj).2 j' hj'.1 ?_)).symm
  exact Prod.ext hx.symm (hj'.2.1.trans hj.2.1.symm)

/-- The strands of a level on the two sides of a point `(x, z)` of the plane have words, when
the points of the level are finitely many and those that do not lie over `(x, z)` are regular
for the height and alone over their points of the plane. -/
theorem exists_isStrandWord_left_right (T : TangleB a c) {x z : ℝ}
    (hfin : {j | j ∈ T.jets ∧ j.1.2.2 = z}.Finite)
    (hoff : ∀ j ∈ T.jets, j.1.2.2 = z → j.1.1 ≠ x →
      j.2.2.2 ≠ 0 ∧ ∀ j' ∈ T.jets, proj j'.1 = proj j.1 → j'.1 = j.1) :
    ∃ L R, T.IsStrandWord 0 x z L ∧ T.IsStrandWord x T.width z R := by
  obtain ⟨L, hL⟩ := T.exists_isStrandWord_of_alone (x₀ := 0) (x₁ := x) hfin
    fun j hj => hoff j hj.1 hj.2.1 hj.2.2.2.ne
  obtain ⟨R, hR⟩ := T.exists_isStrandWord_of_alone (x₀ := x) (x₁ := T.width) hfin
    fun j hj => hoff j hj.1 hj.2.1 hj.2.2.1.ne'
  exact ⟨L, R, hL, hR⟩

/-! ### The nodes of a level -/

/-- A nondegenerate critical point of the height that is alone over its point of the plane and
at which the projected velocity does not vanish is a node of the diagram: a cup or a cap. -/
theorem exists_isNode_of_critical (T : TangleB a c) {κ : Fin a ⊕ Fin c} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (h0 : proj (deriv (T.comp κ) t) ≠ 0)
    (h1 : (deriv (T.comp κ) t).2.2 = 0)
    (h2 : iteratedDeriv 2 (fun τ => (T.comp κ τ).2.2) t ≠ 0)
    (halone : ∀ j ∈ T.jets, proj j.1 = proj (T.comp κ t) → j.1 = T.comp κ t) :
    ∃ g, T.IsNode (proj (T.comp κ t)) g := by
  have hx : (deriv (T.comp κ) t).1 ≠ 0 := fun hx => h0 (Prod.ext hx h1)
  have hdom : t ∈ familyDomain (a := a) (c := c) κ := by
    rcases κ with i | k
    · exact ht
    · exact mem_univ t
  rcases lt_or_gt_of_ne h2 with hneg | hpos
  · exact ⟨.cap (decide (0 < (deriv (T.comp κ) t).1)), κ, t, hdom, rfl, h1, by simpa using hneg,
      hx, by simp, halone⟩
  · exact ⟨.cup (decide (0 < (deriv (T.comp κ) t).1)), κ, t, hdom, rfl, h1, by simpa using hpos,
      hx, by simp, halone⟩

/-- A double point of the diagram over which exactly two points of the tangle lie, with
transversal branches neither of which is horizontal, is a node of the diagram: a crossing. -/
theorem exists_isNode_of_double (T : TangleB a c) {j j' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hj : j ∈ T.jets) (hj' : j' ∈ T.jets) (hne : j.1 ≠ j'.1) (hp : proj j.1 = proj j'.1)
    (h : j.2.2.2 ≠ 0) (h' : j'.2.2.2 ≠ 0) (hdet : det2 (proj j.2) (proj j'.2) ≠ 0)
    (htri : ∀ k ∈ T.jets, proj k.1 = proj j.1 → k.1 = j.1 ∨ k.1 = j'.1) :
    ∃ g, T.IsNode (proj j.1) g := by
  have hx : j.1.1 = j'.1.1 := (Prod.ext_iff.1 hp).1
  have hz : j.1.2.2 = j'.1.2.2 := (Prod.ext_iff.1 hp).2
  have hy : j.1.2.1 ≠ j'.1.2.1 := fun hy => hne (Prod.ext hx (Prod.ext hy hz))
  have hslope : j.2.1 / j.2.2.2 ≠ j'.2.1 / j'.2.2.2 := by
    intro hs
    rw [div_eq_div_iff h h'] at hs
    apply hdet
    simp only [det2, proj]
    linarith
  rcases lt_or_gt_of_ne hslope with hlt | hgt
  · exact ⟨.box (decide (j'.1.2.1 < j.1.2.1), decide (j'.2.2.2 < 0), decide (j.2.2.2 < 0)),
      j', hj', j, hj, hp.symm, rfl, hy.symm, fun k hk hkp => (htri k hk hkp).symm, h', h, hlt,
      by simp, by simp, by simp⟩
  · exact ⟨.box (decide (j.1.2.1 < j'.1.2.1), decide (j.2.2.2 < 0), decide (j'.2.2.2 < 0)),
      j, hj, j', hj', rfl, hp.symm, hy, htri, h, h', hgt, by simp, by simp, by simp⟩

/-- A point `q` of the plane under a critical point of the height or under two points of the
tangle is a node of the diagram, when the diagram is in general position over `q`, also with
respect to the height: the projected velocity does not vanish at the points over `q`, a
critical point of the height over `q` is nondegenerate, two points over `q` have transversal
branches neither of which is horizontal, and no three points lie over `q`. -/
theorem exists_isNode (T : TangleB a c) {q : ℝ × ℝ} {j₀ : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hj₀ : j₀ ∈ T.jets) (hq : proj j₀.1 = q)
    (hnode : j₀.2.2.2 = 0 ∨ ∃ j ∈ T.jets, j.1 ≠ j₀.1 ∧ proj j.1 = q)
    (hcusp : ∀ j ∈ T.jets, proj j.1 = q → proj j.2 ≠ 0)
    (hcrit : ∀ κ, ∀ t ∈ Icc (0 : ℝ) 1, proj (T.comp κ t) = q →
      (deriv (T.comp κ) t).2.2 = 0 → iteratedDeriv 2 (fun τ => (T.comp κ τ).2.2) t ≠ 0)
    (hcross : ∀ j ∈ T.jets, ∀ j' ∈ T.jets, proj j.1 = q → proj j'.1 = q → j.1 ≠ j'.1 →
      j.2.2.2 ≠ 0 ∧ det2 (proj j.2) (proj j'.2) ≠ 0)
    (htriple : ∀ j ∈ T.jets, ∀ j' ∈ T.jets, ∀ j'' ∈ T.jets, proj j.1 = q → proj j'.1 = q →
      proj j''.1 = q → j.1 = j'.1 ∨ j'.1 = j''.1 ∨ j.1 = j''.1) :
    ∃ g, T.IsNode q g := by
  by_cases hd : ∃ j ∈ T.jets, j.1 ≠ j₀.1 ∧ proj j.1 = q
  · obtain ⟨j, hj, hne, hjq⟩ := hd
    rw [← hq]
    refine T.exists_isNode_of_double hj₀ hj (Ne.symm hne) (hq.trans hjq.symm)
      (hcross j₀ hj₀ j hj hq hjq (Ne.symm hne)).1 (hcross j hj j₀ hj₀ hjq hq hne).1
      (hcross j₀ hj₀ j hj hq hjq (Ne.symm hne)).2 fun k hk hkq => ?_
    rcases htriple j₀ hj₀ k hk j hj hq (hkq.trans hq) hjq with h1 | h1 | h1
    · exact Or.inl h1.symm
    · exact Or.inr h1
    · exact absurd h1.symm hne
  · have h0 : j₀.2.2.2 = 0 := hnode.resolve_right hd
    obtain ⟨κ, t, ht, rfl⟩ := T.mem_jets_iff_comp.1 hj₀
    rw [← hq]
    refine T.exists_isNode_of_critical ht (hcusp _ hj₀ hq) h0 (hcrit κ t ht hq h0)
      fun j hj hp => ?_
    by_contra hne
    exact hd ⟨j, hj, hne, hp.trans hq⟩

/-! ### The levels of a diagram in general position with respect to the height -/

/-- A level all of whose nodes lie over one point `(x, z)` of the plane is regular or carries
one node. The points of the level are finitely many; those that do not lie over `(x, z)` are
regular for the height and alone over their points of the plane; and if a critical point of the
height or two points of the tangle lie over `(x, z)`, then `(x, z)` is a node of the
diagram. -/
theorem exists_isLevelWord_or_isLayerAt (T : TangleB a c) {x z : ℝ}
    (hfin : {j | j ∈ T.jets ∧ j.1.2.2 = z}.Finite)
    (hoff : ∀ j ∈ T.jets, j.1.2.2 = z → j.1.1 ≠ x →
      j.2.2.2 ≠ 0 ∧ ∀ j' ∈ T.jets, proj j'.1 = proj j.1 → j'.1 = j.1)
    (hnode : ∀ j₀ ∈ T.jets, proj j₀.1 = (x, z) →
      (j₀.2.2.2 = 0 ∨ ∃ j ∈ T.jets, j.1 ≠ j₀.1 ∧ proj j.1 = (x, z)) → ∃ g, T.IsNode (x, z) g) :
    (∃ l, T.IsLevelWord 0 T.width z l) ∨ ∃ s, T.IsLayerAt 0 T.width z s := by
  by_cases hall : ∀ j ∈ T.jets, j.1.2.2 = z →
      j.2.2.2 ≠ 0 ∧ ∀ j' ∈ T.jets, proj j'.1 = proj j.1 → j'.1 = j.1
  · left
    obtain ⟨l, hl⟩ := T.exists_isStrandWord_of_alone (x₀ := 0) (x₁ := T.width) hfin
      fun j hj => hall j hj.1 hj.2.1
    exact ⟨l, T.isClearLevel_zero_width z, hl⟩
  · right
    push Not at hall
    obtain ⟨j₀, hj₀, hz₀, hbad⟩ := hall
    have hx₀ : j₀.1.1 = x := by
      by_contra hx
      obtain ⟨h1, h2⟩ := hoff j₀ hj₀ hz₀ hx
      obtain ⟨j', hj', hp, hne⟩ := hbad h1
      exact hne (h2 j' hj' hp)
    have hq : proj j₀.1 = (x, z) := Prod.ext hx₀ hz₀
    obtain ⟨L, R, hL, hR⟩ := T.exists_isStrandWord_left_right hfin hoff
    obtain ⟨g, hg⟩ := hnode j₀ hj₀ hq (by
      by_cases h0 : j₀.2.2.2 = 0
      · exact Or.inl h0
      · obtain ⟨j', hj', hp, hne⟩ := hbad h0
        exact Or.inr ⟨j', hj', hne, hp.trans hq⟩)
    have hxw := T.fst_mem_Ioo_of_mem_jets hj₀
    rw [hx₀] at hxw
    exact ⟨⟨L, g, R⟩, T.isClearLevel_zero_width z, x, hxw.1, hxw.2, hg, hL, hR⟩

/-- The bottom level and the top level of a tangle are regular, when its arcs are transversal
to the two faces at their end points. -/
theorem exists_isLevelWord_of_face (T : TangleB a c)
    (hends : ∀ i, (deriv (T.arc i) 0).2.2 ≠ 0 ∧ (deriv (T.arc i) 1).2.2 ≠ 0) {z : ℝ}
    (hz : z = 0 ∨ z = T.height) : ∃ l, T.IsLevelWord 0 T.width z l := by
  have hend : ∀ j ∈ T.jets, j.1.2.2 = z →
      ∃ e : Fin a × Bool, j = (T.endPoint e, deriv (T.arc e.1) (if e.2 then 1 else 0)) := by
    intro j hj hjz
    have hc : j.1 ∈ T.carrier := by
      rw [carrier_eq_image_jets]
      exact ⟨j, hj, rfl⟩
    rcases T.mem_openBox_or_eq_endPoint hc with hb | ⟨e, he⟩
    · obtain ⟨-, -, -, -, h0, h1⟩ := hb
      rcases hz with hz | hz
      · exact absurd (hjz.trans hz) h0.ne'
      · exact absurd (hjz.trans hz) h1.ne
    · refine ⟨e, T.jets_ext hj (Or.inl ⟨e.1, _, ?_, rfl⟩) he⟩
      split_ifs <;> simp
  have hfin : {j | j ∈ T.jets ∧ j.1.2.2 = z}.Finite := by
    refine (finite_range fun e : Fin a × Bool =>
      (T.endPoint e, deriv (T.arc e.1) (if e.2 then 1 else 0))).subset ?_
    rintro j ⟨hj, hjz⟩
    obtain ⟨e, rfl⟩ := hend j hj hjz
    exact ⟨e, rfl⟩
  obtain ⟨l, hl⟩ := T.exists_isStrandWord_of_alone (x₀ := 0) (x₁ := T.width) hfin fun j hj => by
    obtain ⟨e, rfl⟩ := hend j hj.1 hj.2.1
    constructor
    · obtain ⟨i, b⟩ := e
      cases b
      · simpa using (hends i).1
      · simpa using (hends i).2
    · intro j' hj' hp
      obtain ⟨e', rfl⟩ := hend j' hj' ((congrArg Prod.snd hp).trans hj.2.1)
      have h1 := T.endPoint_mem_endLines e
      have h2 := T.endPoint_mem_endLines e'
      have hx : (T.endPoint e').1 = (T.endPoint e).1 := (Prod.ext_iff.1 hp).1
      have hz : (T.endPoint e').2.2 = (T.endPoint e).2.2 := (Prod.ext_iff.1 hp).2
      exact Prod.ext hx (Prod.ext (h2.2.2.1.trans h1.2.2.1.symm) hz)
  exact ⟨l, T.isClearLevel_zero_width z, hl⟩

end TangleB
