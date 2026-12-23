/-
Two crossing bands attached to a boundary circle of a surface of finite type: a handle.
-/
import Canon.Lemmas.Surface.CrossedBandsDisc
import Canon.Lemmas.Surface.UnionBand
import Canon.Lemmas.Surface.TypeUnion
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# Two crossing bands on one boundary circle

Let `A` be a marked piece with chain `c :: P₁ ++ d :: P₂ ++ c' :: P₃ ++ d' :: P₄`, and let two
disjoint bands be glued to `A`, one along `c` and `c'`, the other along `d` and `d'`: the bands
cross.  Then the union has genus one more and the same number of boundary circles; the marked
circle is replaced by the circle through all four parts of the chain and the four free sides.

* `Surface.IsMarked.of_subset`: a marked piece is marked by every closed chain inside its chain.
* `Surface.isMarked_range_square`: an embedded square is a marked disc, its chain the four
  sides `Surface.squareBottom`, `Surface.squareRight`, `Surface.squareTop`, `Surface.squareLeft`.
* `Surface.IsMarked.exists_collar`: a marked piece contains a collar of its marked circle, an
  embedded annulus whose removal, up to the outer circle, does not change the type.
* `Surface.collarSquare`, `Surface.collarWedge`: the collar cut into two squares, one over all
  arcs of the chain but the last, one over the last arc; they meet in their radial sides.
* `Surface.IsMarked.union_crossed_bands`: the square over all arcs but the last, with the two
  bands, is a torus with one boundary circle (`Surface.IsMarked.union_crossed_bands_disc`); the
  square over the last arc is a band on it (`Surface.IsMarked.union_band`); the result is glued
  to the rest of `A` along the outer circle of the collar
  (`Surface.IsOfType.union_of_inter_eq_range`).  The last arc of the chain lies in `P₄`, which
  is not empty because the bands are disjoint.

No orientation is needed: the two bands are attached to the same circle, and the direction of
its chain is what tells a handle from a Klein handle.
-/

open Set Function Metric Topology

noncomputable section

namespace Surface

variable {X : Type*} [TopologicalSpace X]

/-- A marked piece is also marked by any closed chain contained in its chain. -/
theorem IsMarked.of_subset {A : Set X} {l l' : List C(unitInterval, X)} {g n : ℕ}
    (h : IsMarked A l g n) (h' : IsClosedChain l')
    (hsub : (⋃ c ∈ l', range c) ⊆ ⋃ c ∈ l, range c) : IsMarked A l' g n where
  isOfType := h.isOfType
  isClosedChain := h'
  subset c hc := fun x hx => by
    obtain ⟨c₀, hc₀, hx₀⟩ := mem_iUnion₂.1 (hsub (mem_biUnion hc hx))
    exact h.subset c₀ hc₀ hx₀
  not_isPlanarAt a ha := h.not_isPlanarAt a (hsub ha)

/-- The bottom side of the unit square, from `(0, 0)` to `(1, 0)`. -/
def squareBottom : C(unitInterval, unitInterval × unitInterval) := ⟨fun t => (t, 0), by fun_prop⟩

/-- The right side of the unit square, from `(1, 0)` to `(1, 1)`. -/
def squareRight : C(unitInterval, unitInterval × unitInterval) := ⟨fun t => (1, t), by fun_prop⟩

/-- The top side of the unit square, from `(1, 1)` to `(0, 1)`. -/
def squareTop : C(unitInterval, unitInterval × unitInterval) :=
  ⟨fun t => (unitInterval.symm t, 1), by fun_prop⟩

/-- The left side of the unit square, from `(0, 1)` to `(0, 0)`. -/
def squareLeft : C(unitInterval, unitInterval × unitInterval) :=
  ⟨fun t => (0, unitInterval.symm t), by fun_prop⟩

/-- The images of the four sides of the unit square under an injective map form a closed
chain. -/
theorem isClosedChain_square (q : C(unitInterval × unitInterval, X)) (hq : Injective q) :
    IsClosedChain
      [q.comp squareBottom, q.comp squareRight, q.comp squareTop, q.comp squareLeft] where
  two_le := by simp
  injective := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact hq.comp fun s t h => (Prod.ext_iff.1 h).1
    · exact hq.comp fun s t h => (Prod.ext_iff.1 h).2
    · exact hq.comp fun s t h => unitInterval.symm_bijective.injective (Prod.ext_iff.1 h).1
    · exact hq.comp fun s t h => unitInterval.symm_bijective.injective (Prod.ext_iff.1 h).2
  next := by
    intro i hi
    simp only [List.length_cons, List.length_nil] at hi ⊢
    interval_cases i <;> simp [squareBottom, squareRight, squareTop, squareLeft]
  separated := by
    intro i j hi hj s t hij h
    simp only [List.length_cons, List.length_nil] at hi hj ⊢
    have key : ∀ u : unitInterval, unitInterval.symm u = 0 ↔ u = 1 := fun u => by
      rw [← unitInterval.symm_one]; exact unitInterval.symm_bijective.injective.eq_iff
    have key' : ∀ u : unitInterval, unitInterval.symm u = 1 ↔ u = 0 := fun u => by
      rw [← unitInterval.symm_zero]; exact unitInterval.symm_bijective.injective.eq_iff
    interval_cases i <;> interval_cases j
    all_goals first | exact absurd rfl hij | skip
    all_goals
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, ContinuousMap.comp_apply,
        squareBottom, squareRight, squareTop, squareLeft, ContinuousMap.coe_mk, hq.eq_iff,
        Prod.mk.injEq] at h
    all_goals
      obtain ⟨h1, h2⟩ := h
      have e01 : (0 : unitInterval) ≠ 1 := fun h => zero_ne_one (congrArg Subtype.val h)
      have e10 : (1 : unitInterval) ≠ 0 := fun h => one_ne_zero (congrArg Subtype.val h)
      first
        | exact absurd h1 e01
        | exact absurd h1 e10
        | exact absurd h2 e01
        | exact absurd h2 e10
        | (have h1' := h1.symm
           have h2' := h2.symm
           try simp only [key, key'] at h1 h2 h1' h2'
           subst_vars
           simp)

/-- **Embedded squares are marked discs.**  The image of the unit square under a continuous
injective map into a Hausdorff space is a marked disc whose chain consists of the four sides. -/
theorem isMarked_range_square [T2Space X] (q : C(unitInterval × unitInterval, X))
    (hq : Injective q) :
    IsMarked (range q)
      [q.comp squareBottom, q.comp squareRight, q.comp squareTop, q.comp squareLeft] 0 0 := by
  -- the square of the complex plane is carried onto the closed unit disc
  set S : Set ℂ := Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1 with hS
  have hSc : Convex ℝ S :=
    ((convex_Icc (0 : ℝ) 1).linear_preimage Complex.reLm).inter
      ((convex_Icc (0 : ℝ) 1).linear_preimage Complex.imLm)
  have hSi : (interior S).Nonempty := by
    refine ⟨⟨1 / 2, 1 / 2⟩, ?_⟩
    rw [hS, Complex.interior_reProdIm, interior_Icc, Complex.mem_reProdIm]
    constructor <;> constructor <;> norm_num
  have hSb : Bornology.IsBounded S := (isBounded_Icc 0 1).reProdIm (isBounded_Icc 0 1)
  obtain ⟨h, -, hcl, hfr⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hSc hSi hSb
  rw [(isClosed_Icc.reProdIm isClosed_Icc).closure_eq] at hcl
  have hmem : ∀ z : closedBall (0 : ℂ) 1, h.symm z ∈ S := fun z => by
    have hz : (z : ℂ) ∈ h '' S := by rw [hcl]; exact z.2
    obtain ⟨w, hw, hwz⟩ := hz
    rw [← hwz, h.symm_apply_apply]
    exact hw
  let φ : C(closedBall (0 : ℂ) 1, unitInterval × unitInterval) :=
    ⟨fun z => (⟨(h.symm z).re, (Complex.mem_reProdIm.1 (hmem z)).1⟩,
      ⟨(h.symm z).im, (Complex.mem_reProdIm.1 (hmem z)).2⟩),
      (Continuous.subtype_mk (Complex.continuous_re.comp
        (h.symm.continuous.comp continuous_subtype_val)) _).prodMk
      (Continuous.subtype_mk (Complex.continuous_im.comp
        (h.symm.continuous.comp continuous_subtype_val)) _)⟩
  have hφi : Injective φ := by
    intro z w hzw
    have h1 : (h.symm z).re = (h.symm w).re := congrArg (fun p => (p.1 : ℝ)) hzw
    have h2 : (h.symm z).im = (h.symm w).im := congrArg (fun p => (p.2 : ℝ)) hzw
    exact Subtype.ext (h.symm.injective (Complex.ext h1 h2))
  -- a point of the square comes from the disc, a point of its boundary from the circle
  have hφs : ∀ p : unitInterval × unitInterval, ∃ z : closedBall (0 : ℂ) 1, φ z = p ∧
      ((p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1) → ‖(z : ℂ)‖ = 1) := by
    intro p
    have hpS : (⟨p.1, p.2⟩ : ℂ) ∈ S := Complex.mem_reProdIm.2 ⟨p.1.2, p.2.2⟩
    have hz : h ⟨p.1, p.2⟩ ∈ closedBall (0 : ℂ) 1 := hcl ▸ mem_image_of_mem _ hpS
    refine ⟨⟨h ⟨p.1, p.2⟩, hz⟩, ?_, fun hp => ?_⟩
    · refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · show (h.symm (h ⟨p.1, p.2⟩)).re = p.1
        rw [h.symm_apply_apply]
      · show (h.symm (h ⟨p.1, p.2⟩)).im = p.2
        rw [h.symm_apply_apply]
    · have hfS : (⟨p.1, p.2⟩ : ℂ) ∈ frontier S := by
        rw [hS, Complex.frontier_reProdIm, closure_Icc, frontier_Icc zero_le_one]
        rcases hp with hp | hp | hp | hp
        · exact Or.inr (Complex.mem_reProdIm.2 ⟨Or.inl (congrArg Subtype.val hp), p.2.2⟩)
        · exact Or.inr (Complex.mem_reProdIm.2 ⟨Or.inr (congrArg Subtype.val hp), p.2.2⟩)
        · exact Or.inl (Complex.mem_reProdIm.2 ⟨p.1.2, Or.inl (congrArg Subtype.val hp)⟩)
        · exact Or.inl (Complex.mem_reProdIm.2 ⟨p.1.2, Or.inr (congrArg Subtype.val hp)⟩)
      have : h ⟨p.1, p.2⟩ ∈ sphere (0 : ℂ) 1 := hfr ▸ mem_image_of_mem _ hfS
      exact mem_sphere_zero_iff_norm.1 this
  have hEi : Injective (q.comp φ) := hq.comp hφi
  have hθ : ∀ a < 2, ((a : ℕ) : ℝ) * Real.pi < ((a + 1 : ℕ) : ℝ) * Real.pi := fun a _ => by
    push_cast
    linarith [Real.pi_pos]
  have hθr : ((2 : ℕ) : ℝ) * Real.pi = ((0 : ℕ) : ℝ) * Real.pi + 2 * Real.pi := by
    push_cast
    ring
  have hE := isMarked_range_closedBall (q.comp φ) hEi (r := 2) le_rfl
    (fun a => (a : ℝ) * Real.pi) hθ hθr
  have hrange : range (q.comp φ) = range q := by
    refine Subset.antisymm (range_comp_subset_range φ q) ?_
    rintro _ ⟨p, rfl⟩
    obtain ⟨z, hz, -⟩ := hφs p
    exact ⟨z, congrArg q hz⟩
  rw [hrange] at hE
  refine hE.of_subset (isClosedChain_square q hq) ?_
  -- the sides of the square lie on the image of the circle
  have hside : ∀ c ∈ [q.comp squareBottom, q.comp squareRight, q.comp squareTop,
      q.comp squareLeft], ∀ t : unitInterval, ∃ p : unitInterval × unitInterval,
      (p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1) ∧ q p = c t := by
    intro c hc t
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact ⟨(t, 0), Or.inr (Or.inr (Or.inl rfl)), rfl⟩
    · exact ⟨(1, t), Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨(unitInterval.symm t, 1), Or.inr (Or.inr (Or.inr rfl)), rfl⟩
    · exact ⟨(0, unitInterval.symm t), Or.inl rfl, rfl⟩
  intro x hx
  obtain ⟨c, hc, t, rfl⟩ := mem_iUnion₂.1 hx
  obtain ⟨p, hp, hpc⟩ := hside c hc t
  obtain ⟨z, hz, hzn⟩ := hφs p
  have hcirc := iUnion_range_angleArc (r := 2) (fun a => (a : ℝ) * Real.pi) hθ hθr
  have hζ : (⟨(z : ℂ), mem_sphere_zero_iff_norm.2 (hzn hp)⟩ : Circle) ∈
      ⋃ c ∈ List.ofFn (fun a : Fin 2 => angleArc ((a : ℕ) * Real.pi) ((a + 1 : ℕ) * Real.pi)),
        range c := hcirc ▸ mem_univ _
  obtain ⟨c', hc', s, hs⟩ := mem_iUnion₂.1 hζ
  obtain ⟨a, rfl⟩ := (List.mem_ofFn' _ _).1 hc'
  refine mem_iUnion₂.2 ⟨discArc (q.comp φ) ((a : ℕ) * Real.pi) ((a + 1 : ℕ) * Real.pi),
    (List.mem_ofFn' _ _).2 ⟨a, rfl⟩, s, ?_⟩
  rw [← hpc, ← hz]
  show q (φ _) = q (φ z)
  congr 2
  exact Subtype.ext (congrArg (fun ζ : Circle => (ζ : ℂ)) hs)

/-- **A collar of the marked circle.**  A marked piece `A` in a Hausdorff space contains an
embedded annulus `κ : [0, 1] × S¹ → A` whose inner circle `κ (0, ·)` runs through the chain, the
`i`-th arc while the angle runs from `2π i / r` to `2π (i + 1) / r`; what is left of `A` when the
annulus without its outer circle is removed has the type of `A`, and is not planar at the points
of the outer circle `κ (1, ·)`. -/
theorem IsMarked.exists_collar [T2Space X] {A : Set X} {l : List C(unitInterval, X)} {g n : ℕ}
    (hA : IsMarked A l g n) :
    ∃ κ : C(unitInterval × Circle, X), Injective κ ∧ range κ ⊆ A ∧
      (∀ (i : ℕ) (hi : i < l.length) (s : unitInterval),
        κ (0, Circle.exp (2 * Real.pi * ((i : ℝ) + s) / l.length)) = l[i] s) ∧
      IsOfType ↥(A \ κ '' {p | p.1 ≠ 1}) g (n + 1) 0 ∧
      ∀ x : ↥(A \ κ '' {p | p.1 ≠ 1}), (x : X) ∈ κ '' {p | p.1 = 1} → ¬ IsPlanarAt x := by
  classical
  obtain ⟨D, H, hD, hDd, hH⟩ := hA.exists_homeomorph_compl_discs
  -- the point of the standard surface at height `p.1` of the collar, in the direction `p.2`
  set P : unitInterval × Circle → standard g :=
    fun p => D 0 ((1 + (p.1 : ℝ)) • circlePlane p.2) with hP
  have hnorm : ∀ p : unitInterval × Circle,
      ‖(1 + (p.1 : ℝ)) • circlePlane p.2‖ = 1 + (p.1 : ℝ) := fun p => by
    rw [norm_smul, norm_circlePlane, mul_one, Real.norm_of_nonneg (by linarith [p.1.2.1])]
  have hPY : ∀ p, P p ∈ (⋃ j, D j '' ball 0 1)ᶜ := by
    intro p hmem
    obtain ⟨j, w, hw, hwp⟩ := mem_iUnion.1 hmem
    by_cases hj : j = 0
    · subst hj
      have hwe : w = (1 + (p.1 : ℝ)) • circlePlane p.2 := (hD 0).injective hwp
      rw [mem_ball_zero_iff, hwe, hnorm] at hw
      linarith [p.1.2.1]
    · refine disjoint_left.1 (hDd hj) (mem_image_of_mem _ (ball_subset_closedBall.trans
        (closedBall_subset_closedBall one_le_two) hw)) ?_
      rw [hwp]
      refine mem_image_of_mem _ ?_
      rw [mem_closedBall_zero_iff, hnorm]
      linarith [p.1.2.2]
  have hPc : Continuous P :=
    (hD 0).continuous.comp ((continuous_const.add
      (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_circlePlane.comp continuous_snd))
  have hPi : Injective P := by
    intro p p' hpp
    have h1 : (1 + (p.1 : ℝ)) • circlePlane p.2 = (1 + (p'.1 : ℝ)) • circlePlane p'.2 :=
      (hD 0).injective hpp
    have h2 : (p.1 : ℝ) = p'.1 := by
      have := congrArg norm h1
      rw [hnorm, hnorm] at this
      linarith
    rw [h2] at h1
    have h3 : circlePlane p.2 = circlePlane p'.2 :=
      smul_right_injective _ (by linarith [p'.1.2.1] : (1 + (p'.1 : ℝ)) ≠ 0) h1
    exact Prod.ext (Subtype.ext h2) (injective_circlePlane h3)
  let κ : C(unitInterval × Circle, X) :=
    ⟨fun p => ((H.symm ⟨P p, hPY p⟩ : ↥A) : X),
      continuous_subtype_val.comp (H.symm.continuous.comp (hPc.subtype_mk _))⟩
  have hκ : ∀ p, κ p = ((H.symm ⟨P p, hPY p⟩ : ↥A) : X) := fun p => rfl
  have hHκ : ∀ (p : unitInterval × Circle) (h : κ p ∈ A), (H ⟨κ p, h⟩ : standard g) = P p := by
    intro p h
    have : (⟨κ p, h⟩ : ↥A) = H.symm ⟨P p, hPY p⟩ := Subtype.ext rfl
    rw [this, H.apply_symm_apply]
  have hκi : Injective κ := by
    intro p p' hpp
    exact hPi (congrArg Subtype.val (H.symm.injective (Subtype.ext hpp)))
  have hκA : range κ ⊆ A := by
    rintro _ ⟨p, rfl⟩
    exact (H.symm _).2
  refine ⟨κ, hκi, hκA, ?_, ?_⟩
  · intro i hi s
    have hs : l[i] s ∈ A := hA.subset _ (List.getElem_mem hi) ⟨s, rfl⟩
    have h1 := hH i hi s hs
    rw [hκ]
    have h2 : (⟨P (0, Circle.exp (2 * Real.pi * ((i : ℝ) + s) / l.length)), hPY _⟩ :
        ↥(⋃ j, D j '' ball 0 1)ᶜ) = H ⟨l[i] s, hs⟩ := by
      refine Subtype.ext ?_
      rw [h1]
      show D 0 ((1 + ((0 : unitInterval) : ℝ)) • circlePlane _) = _
      simp
    rw [h2, H.symm_apply_apply]
  -- the discs of the type of what is left: the first one of twice the radius
  set D' : Fin (n + 1) → EuclideanSpace ℝ (Fin 2) → standard g :=
    fun j => if j = 0 then fun w => D 0 ((2 : ℝ) • w) else D j with hD'
  have hD'0 : D' 0 = fun w => D 0 ((2 : ℝ) • w) := by simp [hD']
  have hD'j : ∀ j, j ≠ 0 → D' j = D j := fun j hj => by simp [hD', hj]
  have hD'e : ∀ j, IsOpenEmbedding (D' j) := by
    intro j
    by_cases hj : j = 0
    · subst hj
      rw [hD'0]
      exact (hD 0).comp (Homeomorph.smulOfNeZero (2 : ℝ) two_ne_zero).isOpenEmbedding
    · rw [hD'j j hj]
      exact hD j
  have hD's : ∀ j, D' j '' closedBall 0 1 ⊆ D j '' closedBall 0 2 := by
    intro j
    by_cases hj : j = 0
    · subst hj
      rw [hD'0]
      rintro _ ⟨w, hw, rfl⟩
      refine ⟨(2 : ℝ) • w, ?_, rfl⟩
      rw [mem_closedBall_zero_iff] at hw ⊢
      rw [norm_smul, Real.norm_of_nonneg zero_le_two]
      linarith
    · rw [hD'j j hj]
      exact image_mono (closedBall_subset_closedBall one_le_two)
  have hD'd : Pairwise (fun i j => Disjoint (D' i '' closedBall 0 1) (D' j '' closedBall 0 1)) :=
    fun i j hij => (hDd hij).mono (hD's i) (hD's j)
  -- a point of `A` is left exactly when its image lies off the new discs
  have hsub : (⋃ j, D' j '' ball 0 1)ᶜ ⊆ (⋃ j, D j '' ball 0 1)ᶜ := by
    refine compl_subset_compl.2 (Set.iUnion_subset fun j => ?_)
    refine Subset.trans ?_ (subset_iUnion _ j)
    by_cases hj : j = 0
    · subst hj
      rw [hD'0]
      rintro _ ⟨w, hw, rfl⟩
      refine ⟨(2 : ℝ)⁻¹ • w, ?_, by simp⟩
      rw [mem_ball_zero_iff] at hw ⊢
      rw [norm_smul, norm_inv, Real.norm_of_nonneg zero_le_two]
      linarith
    · rw [hD'j j hj]
  have hout : ∀ p : unitInterval × Circle, p.1 ≠ 1 → P p ∈ ⋃ j, D' j '' ball 0 1 := by
    intro p hp
    refine mem_iUnion.2 ⟨0, ?_⟩
    rw [hD'0]
    refine ⟨(2 : ℝ)⁻¹ • (1 + (p.1 : ℝ)) • circlePlane p.2, ?_, by simp [hP]⟩
    rw [mem_ball_zero_iff, norm_smul, hnorm, norm_inv, Real.norm_of_nonneg zero_le_two]
    have : (p.1 : ℝ) < 1 := lt_of_le_of_ne p.1.2.2 fun h => hp (Subtype.ext h)
    linarith
  have hin : ∀ a : ↥A, (H a : standard g) ∈ ⋃ j, D' j '' ball 0 1 →
      (a : X) ∈ κ '' {p | p.1 ≠ 1} := by
    intro a ha
    obtain ⟨j, w, hw, hwa⟩ := mem_iUnion.1 ha
    have hj : j = 0 := by
      by_contra hj
      rw [hD'j j hj] at hwa
      exact (H a).2 (mem_iUnion.2 ⟨j, w, hw, hwa⟩)
    subst hj
    rw [hD'0] at hwa
    rw [mem_ball_zero_iff] at hw
    -- the point `u = 2 w` has norm in `[1, 2)`
    set u : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • w with hu
    have hu2 : ‖u‖ < 2 := by
      rw [hu, norm_smul, Real.norm_of_nonneg zero_le_two]
      linarith
    have hu1 : 1 ≤ ‖u‖ := by
      by_contra hlt
      exact (H a).2 (mem_iUnion.2 ⟨0, u, mem_ball_zero_iff.2 (not_le.1 hlt), hwa⟩)
    have hu0 : ‖u‖ ≠ 0 := by linarith
    have hdir : ‖u‖⁻¹ • u ∈ range circlePlane := by
      rw [range_circlePlane, mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hu0]
    obtain ⟨ζ, hζ⟩ := hdir
    let v : unitInterval := ⟨‖u‖ - 1, by constructor <;> linarith⟩
    have hPv : P (v, ζ) = H a := by
      rw [← hwa, hP]
      show D 0 ((1 + (‖u‖ - 1)) • circlePlane ζ) = D 0 u
      rw [hζ, smul_smul]
      congr 1
      rw [show 1 + (‖u‖ - 1) = ‖u‖ by ring, mul_inv_cancel₀ hu0, one_smul]
    refine ⟨(v, ζ), ?_, ?_⟩
    · show v ≠ 1
      intro hv
      have : ‖u‖ - 1 = 1 := congrArg Subtype.val hv
      linarith
    · rw [hκ]
      have : (⟨P (v, ζ), hPY _⟩ : ↥(⋃ j, D j '' ball 0 1)ᶜ) = H a := Subtype.ext hPv
      rw [this, H.symm_apply_apply]
  let Hr : ↥(A \ κ '' {p | p.1 ≠ 1}) ≃ₜ ↥(⋃ j, D' j '' ball 0 1)ᶜ :=
    { toFun := fun x => ⟨H ⟨x, x.2.1⟩, fun hx => x.2.2 (hin ⟨x, x.2.1⟩ hx)⟩
      invFun := fun y => ⟨H.symm ⟨y, hsub y.2⟩, (H.symm ⟨y, hsub y.2⟩).2, by
        rintro ⟨p, hp, hpy⟩
        have h1 : (H ⟨κ p, hκA ⟨p, rfl⟩⟩ : standard g) = P p := hHκ p _
        have h2 : (⟨κ p, hκA ⟨p, rfl⟩⟩ : ↥A) = H.symm ⟨y, hsub y.2⟩ := Subtype.ext hpy
        rw [h2, H.apply_symm_apply] at h1
        exact y.2 (h1 ▸ hout p hp)⟩
      left_inv := fun x => by
        apply Subtype.ext
        show ((H.symm ⟨(H ⟨x, x.2.1⟩ : standard g), _⟩ : ↥A) : X) = x
        have : (⟨(H ⟨x, x.2.1⟩ : standard g), hsub (fun hx => x.2.2 (hin ⟨x, x.2.1⟩ hx))⟩ :
            ↥(⋃ j, D j '' ball 0 1)ᶜ) = H ⟨x, x.2.1⟩ := rfl
        rw [this, H.symm_apply_apply]
      right_inv := fun y => by
        apply Subtype.ext
        show (H ⟨((H.symm ⟨y, hsub y.2⟩ : ↥A) : X), _⟩ : standard g) = y
        have : (⟨((H.symm ⟨y, hsub y.2⟩ : ↥A) : X), (H.symm ⟨y, hsub y.2⟩).2⟩ : ↥A) =
            H.symm ⟨y, hsub y.2⟩ := rfl
        rw [this, H.apply_symm_apply]
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_subtype_val.comp (H.continuous.comp ?_)) _
        exact Continuous.subtype_mk continuous_subtype_val _
      continuous_invFun := by
        refine Continuous.subtype_mk (continuous_subtype_val.comp (H.symm.continuous.comp ?_)) _
        exact Continuous.subtype_mk continuous_subtype_val _ }
  refine ⟨⟨D', ∅, hD'e, hD'd, fun j => by simp, rfl,
    ⟨Hr.trans (Homeomorph.setCongr (by simp))⟩⟩, ?_⟩
  rintro x ⟨p, hp, hpx⟩
  have hM : ∀ y : standard g, IsPlanarAt y := fun y => StandardModel.exists_chart g y
  have hx : ¬ IsPlanarAt (Hr x) := by
    refine (not_isPlanarAt_compl_iUnion_iff hM (fun j => (hD'e j).continuous) (Hr x)).2 ?_
    refine mem_iUnion.2 ⟨0, circlePlane p.2, ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_circlePlane]
    · rw [hD'0]
      have h1 : (Hr x : standard g) = H ⟨x, x.2.1⟩ := rfl
      have h2 : (⟨(x : X), x.2.1⟩ : ↥A) = ⟨κ p, hκA ⟨p, rfl⟩⟩ := Subtype.ext hpx.symm
      rw [h1, h2, hHκ, hP]
      have hp1 : (p.1 : ℝ) = 1 := congrArg Subtype.val (show p.1 = 1 from hp)
      show D 0 ((2 : ℝ) • circlePlane p.2) = D 0 ((1 + (p.1 : ℝ)) • circlePlane p.2)
      rw [hp1]
      norm_num
  exact fun h => hx ((isPlanarAt_homeomorph_iff Hr).2 h)


/-- The part of an annulus `κ : [0, 1] × S¹ → X` over the first `m` of `m + 1` equal arcs of
the circle, as a square: `(u, v) ↦ κ (v, exp (2π m u / (m + 1)))`. -/
def collarSquare (κ : C(unitInterval × Circle, X)) (m : ℕ) :
    C(unitInterval × unitInterval, X) :=
  κ.comp ⟨fun p => (p.2, Circle.exp (2 * Real.pi * (m * (p.1 : ℝ)) / (m + 1))), by fun_prop⟩

/-- The part of an annulus `κ : [0, 1] × S¹ → X` over the last of `m + 1` equal arcs of the
circle, as a square: `(u, v) ↦ κ (v, exp (2π (m + u) / (m + 1)))`. -/
def collarWedge (κ : C(unitInterval × Circle, X)) (m : ℕ) :
    C(unitInterval × unitInterval, X) :=
  κ.comp ⟨fun p => (p.2, Circle.exp (2 * Real.pi * (m + (p.1 : ℝ)) / (m + 1))), by fun_prop⟩

/-- The value of the square of the collar at a point. -/
theorem collarSquare_apply (κ : C(unitInterval × Circle, X)) (m : ℕ)
    (p : unitInterval × unitInterval) :
    collarSquare κ m p = κ (p.2, Circle.exp (2 * Real.pi * (m * (p.1 : ℝ)) / (m + 1))) := rfl

/-- The value of the wedge of the collar at a point. -/
theorem collarWedge_apply (κ : C(unitInterval × Circle, X)) (m : ℕ)
    (p : unitInterval × unitInterval) :
    collarWedge κ m p = κ (p.2, Circle.exp (2 * Real.pi * (m + (p.1 : ℝ)) / (m + 1))) := rfl

/-- Two angles of the form `2π a / (m + 1)`, `2π b / (m + 1)` give the same point of the circle
only if `a - b` is a multiple of `m + 1`. -/
theorem exists_int_of_exp_eq_exp {m : ℕ} {a b : ℝ}
    (h : Circle.exp (2 * Real.pi * a / (m + 1)) = Circle.exp (2 * Real.pi * b / (m + 1))) :
    ∃ k : ℤ, a - b = k * (m + 1) := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
  refine ⟨k, ?_⟩
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hpi := Real.pi_pos
  field_simp at hk
  nlinarith [hk]

/-- The square of the collar is embedded. -/
theorem injective_collarSquare {κ : C(unitInterval × Circle, X)} (hκ : Injective κ) {m : ℕ}
    (hm : 0 < m) : Injective (collarSquare κ m) := by
  intro p p' h
  rw [collarSquare_apply, collarSquare_apply] at h
  obtain ⟨h2, he⟩ := Prod.ext_iff.1 (hκ h)
  obtain ⟨k, hk⟩ := exists_int_of_exp_eq_exp he
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hu := p.1.2
  have hu' := p'.1.2
  have hk0 : k = 0 := by
    have h1 : (k : ℝ) < 1 := by
      by_contra hc
      rw [not_lt] at hc
      nlinarith [hu.1, hu.2, hu'.1, hu'.2]
    have h3 : (-1 : ℝ) < k := by
      by_contra hc
      rw [not_lt] at hc
      nlinarith [hu.1, hu.2, hu'.1, hu'.2]
    have h1' : k < 1 := by exact_mod_cast h1
    have h3' : -1 < k := by exact_mod_cast h3
    omega
  rw [hk0] at hk
  have h1 : (p.1 : ℝ) = p'.1 := by
    have : (m : ℝ) * ((p.1 : ℝ) - p'.1) = 0 := by push_cast at hk; linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · linarith
    · linarith
  exact Prod.ext (Subtype.ext h1) h2

/-- The wedge of the collar is embedded. -/
theorem injective_collarWedge {κ : C(unitInterval × Circle, X)} (hκ : Injective κ) {m : ℕ}
    (hm : 0 < m) : Injective (collarWedge κ m) := by
  intro p p' h
  rw [collarWedge_apply, collarWedge_apply] at h
  obtain ⟨h2, he⟩ := Prod.ext_iff.1 (hκ h)
  obtain ⟨k, hk⟩ := exists_int_of_exp_eq_exp he
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hu := p.1.2
  have hu' := p'.1.2
  have hk0 : k = 0 := by
    have h1 : (k : ℝ) < 1 := by
      by_contra hc
      rw [not_lt] at hc
      nlinarith [hu.1, hu.2, hu'.1, hu'.2]
    have h3 : (-1 : ℝ) < k := by
      by_contra hc
      rw [not_lt] at hc
      nlinarith [hu.1, hu.2, hu'.1, hu'.2]
    have h1' : k < 1 := by exact_mod_cast h1
    have h3' : -1 < k := by exact_mod_cast h3
    omega
  rw [hk0] at hk
  have h1 : (p.1 : ℝ) = p'.1 := by push_cast at hk; linarith
  exact Prod.ext (Subtype.ext h1) h2

/-- The right side of the wedge is the left side of the square, reversed. -/
theorem collarWedge_comp_squareRight (κ : C(unitInterval × Circle, X)) (m : ℕ) :
    (collarWedge κ m).comp squareRight = reverseArc ((collarSquare κ m).comp squareLeft) := by
  ext t
  rw [reverseArc_apply]
  show collarWedge κ m (1, t) = collarSquare κ m (0, unitInterval.symm (unitInterval.symm t))
  rw [collarWedge_apply, collarSquare_apply, unitInterval.symm_symm]
  have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
  have h1 : 2 * Real.pi * ((m : ℝ) + ((1 : unitInterval) : ℝ)) / (m + 1) = 2 * Real.pi := by
    rw [Set.Icc.coe_one]
    field_simp
  have h2 : 2 * Real.pi * ((m : ℝ) * ((0 : unitInterval) : ℝ)) / (m + 1) = 0 := by simp
  show κ (t, Circle.exp (2 * Real.pi * ((m : ℝ) + ((1 : unitInterval) : ℝ)) / (m + 1))) =
    κ (t, Circle.exp (2 * Real.pi * ((m : ℝ) * ((0 : unitInterval) : ℝ)) / (m + 1)))
  rw [h1, h2, Circle.exp_two_pi, Circle.exp_zero]

/-- The left side of the wedge is the right side of the square, reversed. -/
theorem collarWedge_comp_squareLeft (κ : C(unitInterval × Circle, X)) (m : ℕ) :
    (collarWedge κ m).comp squareLeft = reverseArc ((collarSquare κ m).comp squareRight) := by
  ext t
  rw [reverseArc_apply]
  show collarWedge κ m (0, unitInterval.symm t) = collarSquare κ m (1, unitInterval.symm t)
  rw [collarWedge_apply, collarSquare_apply]
  simp

/-- The square and the wedge of the collar meet in the two radial sides. -/
theorem range_collarSquare_inter_range_collarWedge {κ : C(unitInterval × Circle, X)}
    (hκ : Injective κ) {m : ℕ} (hm : 0 < m) :
    range (collarSquare κ m) ∩ range (collarWedge κ m) =
      range ((collarSquare κ m).comp squareLeft) ∪
        range ((collarSquare κ m).comp squareRight) := by
  apply Subset.antisymm
  · rintro _ ⟨⟨p, rfl⟩, ⟨p', hp'⟩⟩
    rw [collarWedge_apply, collarSquare_apply] at hp'
    obtain ⟨h2, he⟩ := Prod.ext_iff.1 (hκ hp')
    obtain ⟨k, hk⟩ := exists_int_of_exp_eq_exp he
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hu := p.1.2
    have hu' := p'.1.2
    have h1 : (k : ℝ) < 2 := by
      by_contra hc
      rw [not_lt] at hc
      nlinarith [hu.1, hu.2, hu'.1, hu'.2]
    have h3 : (-1 : ℝ) < k := by
      by_contra hc
      rw [not_lt] at hc
      nlinarith [hu.1, hu.2, hu'.1, hu'.2]
    have h1' : k < 2 := by exact_mod_cast h1
    have h3' : -1 < k := by exact_mod_cast h3
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl
    · -- the point lies on the right side of the square
      right
      have hp1 : p.1 = 1 := by
        apply Subtype.ext
        push_cast at hk
        show (p.1 : ℝ) = 1
        nlinarith [hu.1, hu.2, hu'.1, hu'.2]
      refine ⟨p.2, ?_⟩
      show collarSquare κ m (1, p.2) = collarSquare κ m p
      rw [← hp1]
    · -- the point lies on the left side of the square
      left
      have hp1 : p.1 = 0 := by
        apply Subtype.ext
        push_cast at hk
        show (p.1 : ℝ) = 0
        nlinarith [hu.1, hu.2, hu'.1, hu'.2]
      refine ⟨unitInterval.symm p.2, ?_⟩
      show collarSquare κ m (0, unitInterval.symm (unitInterval.symm p.2)) = collarSquare κ m p
      rw [unitInterval.symm_symm, ← hp1]
  · refine union_subset
      (subset_inter (range_comp_subset_range squareLeft (collarSquare κ m)) ?_)
      (subset_inter (range_comp_subset_range squareRight (collarSquare κ m)) ?_)
    · rw [← range_reverseArc, ← collarWedge_comp_squareRight]
      exact range_comp_subset_range squareRight (collarWedge κ m)
    · rw [← range_reverseArc, ← collarWedge_comp_squareLeft]
      exact range_comp_subset_range squareLeft (collarWedge κ m)

/-- The square and the wedge cover the collar: every point of the annulus at height `v` is a
point of the square or of the wedge at height `v`. -/
theorem exists_collarSquare_or_collarWedge (κ : C(unitInterval × Circle, X)) {m : ℕ}
    (hm : 0 < m) (v : unitInterval) (ζ : Circle) :
    (∃ u, κ (v, ζ) = collarSquare κ m (u, v)) ∨ ∃ u, κ (v, ζ) = collarWedge κ m (u, v) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hpi := Real.pi_pos
  obtain ⟨t, ⟨h0, h1⟩, rfl⟩ : ∃ t, (0 ≤ t ∧ t < 2 * Real.pi) ∧ Circle.exp t = ζ := by
    obtain ⟨t, ht, rfl⟩ := Circle.surjOn_exp_neg_pi_pi (mem_univ ζ)
    by_cases h : 0 ≤ t
    · exact ⟨t, ⟨h, by linarith [ht.2]⟩, rfl⟩
    · refine ⟨t + 2 * Real.pi, ⟨by linarith [ht.1], by linarith⟩, ?_⟩
      rw [Circle.exp_add, Circle.exp_two_pi, mul_one]
  set s : ℝ := t * (m + 1) / (2 * Real.pi) with hs
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s < m + 1 := by
    rw [hs, div_lt_iff₀ (by positivity)]
    nlinarith
  have hts : t = 2 * Real.pi * s / (m + 1) := by
    rw [hs]
    field_simp
  by_cases hsm : s ≤ m
  · left
    refine ⟨⟨s / m, div_nonneg hs0 (by positivity), (div_le_one (by positivity)).2 hsm⟩, ?_⟩
    rw [collarSquare_apply]
    show κ (v, Circle.exp t) = κ (v, Circle.exp (2 * Real.pi * (m * (s / m)) / (m + 1)))
    rw [hts]
    congr 3
    field_simp
  · right
    refine ⟨⟨s - m, by linarith, by linarith⟩, ?_⟩
    rw [collarWedge_apply]
    show κ (v, Circle.exp t) = κ (v, Circle.exp (2 * Real.pi * (m + (s - m)) / (m + 1)))
    rw [hts]
    congr 3
    ring

/-- The last arc of a closed chain ends where the first one begins. -/
theorem IsClosedChain.concat_one_eq {a b : C(unitInterval, X)} {l : List C(unitInterval, X)}
    (h : IsClosedChain (a :: l ++ [b])) : b 1 = a 0 := by
  have h1 := h.next (l.length + 1) (by simp)
  simpa using h1

/-- **Two crossing bands add a handle.**  Let `A` be a marked piece of type `(g, n + 1, 0)`
with chain `c :: P₁ ++ d :: P₂ ++ c' :: P₃ ++ d' :: P₄`, and let `B`, `B'` be disjoint marked
discs with chains `reverse c, k₁, reverse c', k₂` and `reverse d, m₁, reverse d', m₂`, meeting
`A` exactly in `c`, `c'` and in `d`, `d'`.  Then `A ∪ B ∪ B'` is a marked piece of type
`(g + 1, n + 1, 0)` with chain `P₁ ++ m₁ :: P₄ ++ k₁ :: P₃ ++ m₂ :: P₂ ++ [k₂]`. -/
theorem IsMarked.union_crossed_bands [T2Space X] {A B B' : Set X}
    {c d c' d' k₁ k₂ m₁ m₂ : C(unitInterval, X)} {P₁ P₂ P₃ P₄ : List C(unitInterval, X)}
    {g n : ℕ} (hA : IsMarked A (c :: P₁ ++ d :: P₂ ++ c' :: P₃ ++ d' :: P₄) g n)
    (hB : IsMarked B [reverseArc c, k₁, reverseArc c', k₂] 0 0)
    (hB' : IsMarked B' [reverseArc d, m₁, reverseArc d', m₂] 0 0)
    (hAB : A ∩ B = range c ∪ range c') (hAB' : A ∩ B' = range d ∪ range d')
    (hBB' : Disjoint B B') :
    IsMarked (A ∪ B ∪ B') (P₁ ++ m₁ :: P₄ ++ k₁ :: P₃ ++ m₂ :: P₂ ++ [k₂]) (g + 1) n := by
  classical
  -- the part `P₄` of the chain is not empty, since the bands are disjoint
  obtain ⟨Q, a, rfl⟩ : ∃ Q a, P₄ = Q ++ [a] := by
    rcases List.eq_nil_or_concat P₄ with rfl | ⟨Q, a, rfl⟩
    · exfalso
      have h1 : d' 1 = c 0 := by
        have h := hA.isClosedChain
        have e : c :: P₁ ++ d :: P₂ ++ c' :: P₃ ++ d' :: [] =
            c :: (P₁ ++ d :: P₂ ++ c' :: P₃) ++ [d'] := by simp
        rw [e] at h
        exact h.concat_one_eq
      have h2 : d' 1 ∈ A ∩ B' := hAB'.symm ▸ Or.inr ⟨1, rfl⟩
      have h3 : c 0 ∈ A ∩ B := hAB.symm ▸ Or.inl ⟨0, rfl⟩
      exact disjoint_left.1 hBB' h3.2 (h1 ▸ h2.2)
    · exact ⟨Q, a, by simp⟩
  -- the chain without its last arc
  set l₀ : List C(unitInterval, X) := c :: P₁ ++ d :: P₂ ++ c' :: P₃ ++ d' :: Q with hl₀
  have hl : c :: P₁ ++ d :: P₂ ++ c' :: P₃ ++ d' :: (Q ++ [a]) = l₀ ++ [a] := by simp [hl₀]
  rw [hl] at hA
  set m : ℕ := l₀.length with hm
  have hm0 : 0 < m := by simp [hm, hl₀]
  have hlen : (l₀ ++ [a]).length = m + 1 := by simp [hm]
  obtain ⟨κ, hκi, hκA, hκl, hA't, hA'n⟩ := hA.exists_collar
  set q₁ := collarSquare κ m with hq₁
  set q₂ := collarWedge κ m with hq₂
  have hq₁i : Injective q₁ := injective_collarSquare hκi hm0
  have hq₂i : Injective q₂ := injective_collarWedge hκi hm0
  set x := q₁.comp squareRight with hx
  set y := q₁.comp squareTop with hy
  set z := q₁.comp squareLeft with hz
  have hmR : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hm0R : (m : ℝ) ≠ 0 := by exact_mod_cast hm0.ne'
  -- the square is a marked disc whose chain begins with the chain of `A` without its last arc
  have hsub : subdivideArc m (q₁.comp squareBottom) = l₀ := by
    apply List.ext_getElem
    · rw [subdivideArc, List.length_ofFn]
    · intro i hi hi'
      have hi0 : i < (l₀ ++ [a]).length := by rw [hlen]; exact Nat.lt_succ_of_le hi'.le
      have h0 : (subdivideArc m (q₁.comp squareBottom))[i] =
          (q₁.comp squareBottom).comp (subInterval m i hi') := List.getElem_ofFn _
      rw [h0]
      ext s
      have h1 := hκl i hi0 s
      rw [List.getElem_append_left hi'] at h1
      rw [← h1]
      show q₁ (subInterval m i _ s, 0) = _
      rw [hq₁, collarSquare_apply]
      congr 3
      rw [hlen]
      show 2 * Real.pi * ((m : ℝ) * (((i : ℝ) + s) / m)) / (m + 1) =
        2 * Real.pi * ((i : ℝ) + s) / ((m + 1 : ℕ) : ℝ)
      push_cast
      field_simp
  have hN : IsMarked (range q₁) (l₀ ++ [x, y, z]) 0 0 := by
    have h := isMarked_range_square q₁ hq₁i
    have h' := (isMarked_subdivideArc_iff (A := range q₁) (l₁ := []) (l₂ := [x, y, z])
      (c := q₁.comp squareBottom) hm0 (by simp) (g := 0) (n := 0)).2 (by simpa using h)
    rw [hsub] at h'
    simpa using h'
  have hNA : range q₁ ⊆ A := (range_comp_subset_range _ κ).trans hκA
  have hWA : range q₂ ⊆ A := (range_comp_subset_range _ κ).trans hκA
  have hl₀N : ∀ e ∈ l₀, range e ⊆ range q₁ := fun e he =>
    hN.subset e (List.mem_append_left _ he)
  have hcB : range c ∪ range c' ⊆ range q₁ :=
    union_subset (hl₀N c (by simp [hl₀])) (hl₀N c' (by simp [hl₀]))
  have hdB : range d ∪ range d' ⊆ range q₁ :=
    union_subset (hl₀N d (by simp [hl₀])) (hl₀N d' (by simp [hl₀]))
  have hNB : range q₁ ∩ B = range c ∪ range c' := by
    apply Subset.antisymm
    · rw [← hAB]
      exact inter_subset_inter_left _ hNA
    · exact subset_inter hcB (hAB ▸ inter_subset_right)
  have hNB' : range q₁ ∩ B' = range d ∪ range d' := by
    apply Subset.antisymm
    · rw [← hAB']
      exact inter_subset_inter_left _ hNA
    · exact subset_inter hdB (hAB' ▸ inter_subset_right)
  -- the square with the two bands: a torus with one boundary circle
  have hN' : IsMarked (range q₁)
      (c :: P₁ ++ d :: P₂ ++ c' :: P₃ ++ d' :: (Q ++ [x, y, z])) 0 0 := by
    have e : c :: P₁ ++ d :: P₂ ++ c' :: P₃ ++ d' :: (Q ++ [x, y, z]) = l₀ ++ [x, y, z] := by
      simp [hl₀]
    rw [e]
    exact hN
  have hT := hN'.union_crossed_bands_disc hB hB' hNB hNB' hBB'
  set Q₁ : List C(unitInterval, X) := k₁ :: P₃ ++ m₂ :: P₂ ++ [k₂] ++ P₁ ++ m₁ :: Q with hQ₁
  have hT' : IsMarked (range q₁ ∪ B ∪ B') (z :: Q₁ ++ x :: [y]) 1 0 := by
    have e1 : P₁ ++ m₁ :: (Q ++ [x, y, z]) ++ k₁ :: P₃ ++ m₂ :: P₂ ++ [k₂] =
        (P₁ ++ m₁ :: Q ++ [x, y]) ++ (z :: k₁ :: P₃ ++ m₂ :: P₂ ++ [k₂]) := by simp
    have e2 : (z :: k₁ :: P₃ ++ m₂ :: P₂ ++ [k₂]) ++ (P₁ ++ m₁ :: Q ++ [x, y]) =
        z :: Q₁ ++ x :: [y] := by simp [hQ₁]
    have h := hT.rotate (P₁ ++ m₁ :: Q ++ [x, y]).length
    rw [e1, List.rotate_append_length_eq, e2] at h
    exact h
  -- the wedge is a band on it
  have hW : IsMarked (range q₂) [reverseArc z, q₂.comp squareTop, reverseArc x, a] 0 0 := by
    have h := isMarked_range_square q₂ hq₂i
    have ha : q₂.comp squareBottom = a := by
      ext s
      have h1 := hκl m (by rw [hlen]; exact Nat.lt_of_succ_le le_rfl) s
      rw [List.getElem_concat_length hm] at h1
      rw [← h1]
      show q₂ (s, 0) = _
      rw [hq₂, collarWedge_apply]
      congr 3
      rw [hlen]
      push_cast
      rfl
    rw [ha, hq₂, collarWedge_comp_squareRight, collarWedge_comp_squareLeft] at h
    exact h.rotate 1
  have hTW : (range q₁ ∪ B ∪ B') ∩ range q₂ = range z ∪ range x := by
    rw [← range_collarSquare_inter_range_collarWedge hκi hm0]
    apply Subset.antisymm
    · rintro w ⟨(hw | hw) | hw, hw2⟩
      · exact ⟨hw, hw2⟩
      · exact ⟨hcB (hAB ▸ ⟨hWA hw2, hw⟩), hw2⟩
      · exact ⟨hdB (hAB' ▸ ⟨hWA hw2, hw⟩), hw2⟩
    · exact inter_subset_inter_left _ (subset_union_left.trans subset_union_left)
  obtain ⟨hM1, hM2, hdisj⟩ := hT'.union_band hW hTW
  -- gluing back along the outer circle of the collar
  set M : Set X := range q₁ ∪ B ∪ B' ∪ range q₂ with hM
  set A' : Set X := A \ κ '' {p | p.1 ≠ 1} with hA'
  have hcover : ∀ p, κ p ∈ range q₁ ∪ range q₂ := by
    rintro ⟨v, ζ⟩
    rcases exists_collarSquare_or_collarWedge κ hm0 v ζ with ⟨u, hu⟩ | ⟨u, hu⟩
    · exact Or.inl ⟨(u, v), hu.symm⟩
    · exact Or.inr ⟨(u, v), hu.symm⟩
  have hqM : range q₁ ∪ range q₂ ⊆ M := by
    rintro w (hw | hw)
    · exact Or.inl (Or.inl (Or.inl hw))
    · exact Or.inr hw
  have hMsub : M ⊆ A ∪ B ∪ B' := by
    rintro w (((hw | hw) | hw) | hw)
    · exact Or.inl (Or.inl (hNA hw))
    · exact Or.inl (Or.inr hw)
    · exact Or.inr hw
    · exact Or.inl (Or.inl (hWA hw))
  let γ : Circle → X := fun ζ => κ (1, ζ)
  have hγc : Continuous γ := κ.continuous.comp (by fun_prop)
  have hγi : Injective γ := fun ζ ζ' h => (Prod.ext_iff.1 (hκi h)).2
  have hγyt : range γ ⊆ ⋃ e ∈ [y] ++ [q₂.comp squareTop], range e := by
    rintro _ ⟨ζ, rfl⟩
    rcases exists_collarSquare_or_collarWedge κ hm0 1 ζ with ⟨u, hu⟩ | ⟨u, hu⟩
    · refine mem_iUnion₂.2 ⟨y, by simp, unitInterval.symm u, ?_⟩
      show q₁ (unitInterval.symm (unitInterval.symm u), 1) = κ (1, ζ)
      rw [unitInterval.symm_symm, hu]
    · refine mem_iUnion₂.2 ⟨q₂.comp squareTop, by simp, unitInterval.symm u, ?_⟩
      show q₂ (unitInterval.symm (unitInterval.symm u), 1) = κ (1, ζ)
      rw [unitInterval.symm_symm, hu]
  have hA'M : A' ∩ M = range γ := by
    apply Subset.antisymm
    · rintro w ⟨⟨hwA, hwK⟩, hwM⟩
      have hwN : w ∈ range q₁ ∪ range q₂ := by
        rcases hwM with ((hw | hw) | hw) | hw
        · exact Or.inl hw
        · exact Or.inl (hcB (hAB ▸ ⟨hwA, hw⟩))
        · exact Or.inl (hdB (hAB' ▸ ⟨hwA, hw⟩))
        · exact Or.inr hw
      have hwκ : w ∈ range κ := by
        rcases hwN with hw | hw
        · exact range_comp_subset_range _ κ hw
        · exact range_comp_subset_range _ κ hw
      obtain ⟨p, rfl⟩ := hwκ
      have hp : p.1 = 1 := by
        by_contra hp
        exact hwK ⟨p, hp, rfl⟩
      exact ⟨p.2, by show κ (1, p.2) = κ p; rw [← hp]⟩
    · rintro _ ⟨ζ, rfl⟩
      refine ⟨⟨hκA ⟨_, rfl⟩, ?_⟩, hqM (hcover _)⟩
      rintro ⟨p, hp, hpe⟩
      exact hp (Prod.ext_iff.1 (hκi hpe)).1
  have hU := hA't.union_of_inter_eq_range hM1.isOfType hγc hγi hA'M
    (fun w hw => hA'n w (by obtain ⟨ζ, hζ⟩ := hw; exact ⟨(1, ζ), rfl, hζ⟩))
    (fun w hw => hM2.not_isPlanarAt w (hγyt hw))
  have hUeq : M ∪ A' = A ∪ B ∪ B' := by
    apply Subset.antisymm
    · exact union_subset hMsub (sdiff_subset.trans (subset_union_left.trans subset_union_left))
    · rintro w ((hw | hw) | hw)
      · by_cases hwK : w ∈ κ '' {p | p.1 ≠ 1}
        · obtain ⟨p, -, rfl⟩ := hwK
          exact Or.inl (hqM (hcover p))
        · exact Or.inr ⟨hw, hwK⟩
      · exact Or.inl (Or.inl (Or.inl (Or.inr hw)))
      · exact Or.inl (Or.inl (Or.inr hw))
  have hA'c : IsClosed A' := by
    have : CompactSpace ↥A' := hA't.compactSpace
    exact (isCompact_iff_compactSpace.2 this).isClosed
  -- the chain of the statement is the chain found, rotated
  have hL : (Q₁ ++ [a]).rotate (k₁ :: P₃ ++ m₂ :: P₂ ++ [k₂]).length =
      P₁ ++ m₁ :: (Q ++ [a]) ++ k₁ :: P₃ ++ m₂ :: P₂ ++ [k₂] := by
    have e : Q₁ ++ [a] = (k₁ :: P₃ ++ m₂ :: P₂ ++ [k₂]) ++ (P₁ ++ m₁ :: (Q ++ [a])) := by
      simp [hQ₁]
    rw [e, List.rotate_append_length_eq]
    simp
  rw [← hUeq, ← hL]
  have hmem : ∀ w, w ∈ ⋃ e ∈ (Q₁ ++ [a]).rotate (k₁ :: P₃ ++ m₂ :: P₂ ++ [k₂]).length,
      range e → w ∈ ⋃ e ∈ Q₁ ++ [a], range e := by
    intro w hw
    obtain ⟨e, he, hwe⟩ := mem_iUnion₂.1 hw
    exact mem_iUnion₂.2 ⟨e, List.mem_rotate.1 he, hwe⟩
  refine ⟨union_comm A' M ▸ hU, hM1.isClosedChain.rotate _, ?_, ?_⟩
  · intro e he
    exact (hM1.subset e (List.mem_rotate.1 he)).trans subset_union_left
  · intro w hw
    have hw' := hmem _ hw
    obtain ⟨e, he, hwe⟩ := mem_iUnion₂.1 hw'
    have hwM : (w : X) ∈ M := hM1.subset e he hwe
    have hwA' : (w : X) ∉ A' := fun h =>
      disjoint_left.1 hdisj hw' (hγyt (hA'M ▸ ⟨h, hwM⟩))
    exact fun hp => hM1.not_isPlanarAt ⟨w, hwM⟩ hw' ((isPlanarAt_union_iff hA'c hwM hwA').1 hp)

end Surface
