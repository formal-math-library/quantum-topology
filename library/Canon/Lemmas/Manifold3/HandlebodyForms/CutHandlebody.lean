/-
A handlebody cut by a disc into two handlebodies.
-/
import Canon.Lemmas.Manifold3.Handlebody
import Canon.Lemmas.Manifold3.HandlebodyForms.ConvexHoles

/-!
# A handlebody cut by a disc

A vertical plane between two holes cuts the standard handlebody of genus `g + h` into handlebodies
of genus `g` and `h`.  They meet in a rectangle.

## Main result

* `Manifold3.exists_cut_handlebody`
-/

noncomputable section

open Function Metric Set Topology
open scoped ComplexConjugate

namespace Manifold3

/-- The square of side one about the origin: the shape of the disc in which the two parts meet. -/
def plate : Set ℂ := Icc (-(1 / 2)) (1 / 2) ×ℂ Icc (-(1 / 2)) (1 / 2)

theorem isCompact_plate : IsCompact plate :=
  isCompact_Icc.reProdIm isCompact_Icc

theorem convex_plate : Convex ℝ plate :=
  ((convex_Icc _ _).linear_preimage Complex.reLm).inter
    ((convex_Icc _ _).linear_preimage Complex.imLm)

theorem interior_plate_nonempty : (interior plate).Nonempty := by
  refine ⟨0, ?_⟩
  rw [plate, Complex.interior_reProdIm, interior_Icc, Complex.mem_reProdIm]
  norm_num

theorem plate_subset_closedBall : plate ⊆ closedBall 0 1 := fun z hz => by
  rw [mem_closedBall_zero_iff]
  have := abs_le.2 hz.1
  have := abs_le.2 hz.2
  linarith [Complex.norm_le_abs_re_add_abs_im z]

theorem conj_mem_plate {z : ℂ} (hz : z ∈ plate) : conj z ∈ plate := by
  refine ⟨hz.1, ?_⟩
  rw [mem_preimage, Complex.conj_im, mem_Icc, neg_le_neg_iff, neg_le]
  exact hz.2.symm

/-- The square is a disc. -/
theorem nonempty_homeomorph_plate :
    Nonempty (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ plate) := by
  obtain ⟨e, -⟩ := Convex.exists_homeomorph_of_finrank_eq (E := EuclideanSpace ℝ (Fin 2))
    (finrank_euclideanSpace_fin.trans Complex.finrank_real_complex.symm) (convex_closedBall 0 1)
    (isCompact_closedBall _ _)
    (by rw [interior_closedBall _ one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩) convex_plate
    isCompact_plate interior_plate_nonempty
  exact ⟨e⟩

/-- The part of a disc with holes in a convex closed set is a disc with `k` holes, if `k` successive
holes are inside the set and the others outside. -/
theorem nonempty_homeomorph_discWithHoles_inter {n a k : ℕ} (hn : a + k ≤ n) {H : Set ℂ}
    (hH : Convex ℝ H) (hcl : IsClosed H) (hne : (ball 0 (n + 1) ∩ interior H).Nonempty)
    (hin : ∀ j < k, closedBall ((a + j : ℕ) : ℂ) (1 / 4) ⊆ interior H)
    (hout : ∀ j < n, j < a ∨ a + k ≤ j → Disjoint (ball (j : ℂ) (1 / 4)) H) :
    Nonempty (↥(discWithHoles n ∩ H) ≃ₜ discWithHoles k) := by
  have hint : ball 0 (n + 1) ∩ interior H ⊆ interior (closedBall 0 (n + 1) ∩ H) :=
    (inter_subset_inter_left _ ball_subset_interior_closedBall).trans interior_inter.superset
  obtain ⟨e⟩ := nonempty_homeomorph_discWithHoles (K := closedBall 0 (n + 1) ∩ H)
    (c := fun i : Fin k => ((a + i : ℕ) : ℂ)) ((convex_closedBall _ _).inter hH)
    ((isCompact_closedBall _ _).inter_right hcl) (hne.mono hint) (by norm_num)
    (fun i => (subset_inter (fun z hz => by
      have hi : ((a + i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : a + i + 1 ≤ n)
      have := norm_le_norm_add_norm_sub' z ((a + i : ℕ) : ℂ)
      rw [mem_closedBall_iff_norm] at hz
      rw [Complex.norm_natCast] at this
      rw [mem_ball_zero_iff]
      linarith) (hin i i.2)).trans hint) fun i j hij => by
      refine closedBall_disjoint_closedBall ?_
      have h1 : (1 : ℝ) ≤ |((i : ℕ) : ℝ) - (j : ℕ)| := by
        have : ((i : ℕ) : ℤ) - (j : ℕ) ≠ 0 :=
          sub_ne_zero.2 fun h => hij (Fin.ext (by exact_mod_cast h))
        exact_mod_cast Int.one_le_abs this
      rw [dist_eq_norm, Nat.cast_add, Nat.cast_add, add_sub_add_left_eq_sub,
        ← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
      linarith
  refine ⟨(Homeomorph.setCongr ?_).trans e⟩
  ext z
  simp only [discWithHoles, mem_inter_iff, mem_sdiff, mem_iUnion, not_exists, mem_ofPred_eq,
    mem_closedBall_zero_iff, mem_ball_iff_norm, not_lt, Fin.forall_iff]
  refine ⟨fun hz => ⟨⟨hz.1.1, hz.2⟩, fun i hi => hz.1.2 (a + i) (by omega)⟩,
    fun hz => ⟨⟨hz.1.1, fun j hj => ?_⟩, hz.1.2⟩⟩
  by_cases h : j < a ∨ a + k ≤ j
  · exact not_lt.1 fun hlt => (hout j hj h).notMem_of_mem_left (mem_ball_iff_norm.2 hlt) hz.1.2
  · have := hz.2 (j - a) (by omega)
    rwa [Nat.add_sub_cancel' (by omega)] at this

/-- The left part of the disc with `g + h` holes. -/
theorem nonempty_homeomorph_discWithHoles_left (g h : ℕ) :
    Nonempty (↥(discWithHoles (g + h) ∩ {z | z.re ≤ g - 1 / 2}) ≃ₜ discWithHoles g) := by
  have hg : (0 : ℝ) ≤ g := g.cast_nonneg
  have hh : (0 : ℝ) ≤ h := h.cast_nonneg
  refine nonempty_homeomorph_discWithHoles_inter (a := 0) (by omega) (convex_halfSpace_re_le _)
    (isClosed_le Complex.continuous_re continuous_const) ⟨((g - 3 / 4 : ℝ) : ℂ), ?_, ?_⟩
    (fun j hj z hz => ?_) fun j _ hj => disjoint_left.2 fun z hz => ?_
  · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt, Nat.cast_add]
    constructor <;> linarith
  · rw [Complex.interior_setOfPred_re_le, mem_ofPred_eq, Complex.ofReal_re]
    linarith
  · have hj' : (j : ℝ) + 1 ≤ g := by exact_mod_cast hj
    have := (Complex.re_le_norm _).trans (mem_closedBall_iff_norm.1 hz)
    rw [Complex.sub_re, Complex.natCast_re, Nat.zero_add] at this
    rw [Complex.interior_setOfPred_re_le, mem_ofPred_eq]
    linarith
  · have hj' : (g : ℝ) ≤ j := by exact_mod_cast (by omega : g ≤ j)
    have := (neg_le_abs _).trans_lt
      ((Complex.abs_re_le_norm _).trans_lt (mem_ball_iff_norm.1 hz))
    rw [Complex.sub_re, Complex.natCast_re] at this
    rw [mem_ofPred_eq, not_le]
    linarith

/-- The right part of the disc with `g + h` holes. -/
theorem nonempty_homeomorph_discWithHoles_right (g h : ℕ) :
    Nonempty (↥(discWithHoles (g + h) ∩ {z | g - 1 / 2 ≤ z.re}) ≃ₜ discWithHoles h) := by
  have hg : (0 : ℝ) ≤ g := g.cast_nonneg
  have hh : (0 : ℝ) ≤ h := h.cast_nonneg
  refine nonempty_homeomorph_discWithHoles_inter (a := g) le_rfl (convex_halfSpace_re_ge _)
    (isClosed_le continuous_const Complex.continuous_re) ⟨(g : ℂ), ?_, ?_⟩
    (fun j hj z hz => ?_) fun j hn hj => disjoint_left.2 fun z hz => ?_
  · rw [mem_ball_zero_iff, Complex.norm_natCast, Nat.cast_add]
    linarith
  · rw [Complex.interior_setOfPred_le_re, mem_ofPred_eq, Complex.natCast_re]
    linarith
  · have hj' : (0 : ℝ) ≤ j := j.cast_nonneg
    have := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (mem_closedBall_iff_norm.1 hz))
    rw [Complex.sub_re, Complex.natCast_re, Nat.cast_add] at this
    rw [Complex.interior_setOfPred_le_re, mem_ofPred_eq]
    linarith
  · have hj' : (j : ℝ) + 1 ≤ g := by exact_mod_cast (by omega : j + 1 ≤ g)
    have := (Complex.re_le_norm _).trans_lt (mem_ball_iff_norm.1 hz)
    rw [Complex.sub_re, Complex.natCast_re] at this
    rw [mem_ofPred_eq, not_le]
    linarith

/-- The points of the disc with `g + h` holes on the line between the two parts. -/
theorem mem_discWithHoles_iff_of_re_eq {g h : ℕ} {w : ℂ} (hw : w.re = g - 1 / 2) :
    w ∈ discWithHoles (g + h) ↔ w.im ^ 2 ≤ (g + h + 1 : ℝ) ^ 2 - (g - 1 / 2) ^ 2 := by
  have h1 := Complex.sq_norm_sub_sq_re w
  rw [hw] at h1
  rw [← h1, sub_le_sub_iff_right, sq_le_sq₀ (norm_nonneg w) (by positivity), ← Nat.cast_add]
  refine and_iff_left fun k _ => le_trans ?_ (Complex.abs_re_le_norm _)
  rw [Complex.sub_re, Complex.natCast_re, hw, le_abs]
  rcases le_or_gt g k with hk | hk
  · have : (g : ℝ) ≤ k := by exact_mod_cast hk
    exact .inr (by linarith)
  · have : (k : ℝ) + 1 ≤ g := by exact_mod_cast hk
    exact .inl (by linarith)

/-- **A handlebody cut by a disc.**  The standard handlebody of genus `g + h` is the union of two
closed sets which are handlebodies of genus `g` and `h` and meet in a disc in the frontier of both.
The reflection `σ` of the second part reflects this disc. -/
theorem exists_cut_handlebody (g h : ℕ) :
    ∃ (A B : Set (ℂ × ℝ)) (κ : ℂ → ℂ × ℝ) (σ : ℂ × ℝ ≃ₜ ℂ × ℝ), IsClosed A ∧ IsClosed B ∧
      A ∪ B = handlebody (g + h) ∧ Nonempty (A ≃ₜ handlebody g) ∧ Nonempty (B ≃ₜ handlebody h) ∧
      Continuous κ ∧ Injective κ ∧ κ '' plate = A ∩ B ∧ A ∩ B ⊆ frontier A ∩ frontier B ∧
      (∀ p, σ p ∈ B ↔ p ∈ B) ∧ ∀ z, σ (κ z) = κ (conj z) := by
  have hg : (0 : ℝ) ≤ g := g.cast_nonneg
  have hh : (0 : ℝ) ≤ h := h.cast_nonneg
  obtain ⟨e⟩ := nonempty_homeomorph_discWithHoles_left g h
  obtain ⟨f⟩ := nonempty_homeomorph_discWithHoles_right g h
  have hs : 0 < (g + h + 1 : ℝ) ^ 2 - (g - 1 / 2) ^ 2 := by nlinarith
  have hs0 := Real.sqrt_pos.2 hs
  have hs2 := Real.sq_sqrt hs.le
  set s := √((g + h + 1 : ℝ) ^ 2 - (g - 1 / 2) ^ 2)
  have hP : IsClosed (discWithHoles (g + h) ∩ {z | z.re ≤ g - 1 / 2}) :=
    (isClosed_discWithHoles _).inter (isClosed_le Complex.continuous_re continuous_const)
  have hQ : IsClosed (discWithHoles (g + h) ∩ {z | g - 1 / 2 ≤ z.re}) :=
    (isClosed_discWithHoles _).inter (isClosed_le continuous_const Complex.continuous_re)
  have hw : ∀ w : ℂ, w.re = g - 1 / 2 → (w ∈ discWithHoles (g + h) ↔ |w.im| ≤ s) := fun w hw => by
    rw [mem_discWithHoles_iff_of_re_eq hw, ← hs2, sq_le_sq, abs_of_pos hs0]
  refine ⟨(discWithHoles (g + h) ∩ {z | z.re ≤ g - 1 / 2}) ×ˢ Icc 0 1,
    (discWithHoles (g + h) ∩ {z | g - 1 / 2 ≤ z.re}) ×ˢ Icc 0 1,
    fun z => (⟨g - 1 / 2, 2 * s * z.re⟩, 1 / 2 + z.im),
    (Homeomorph.refl ℂ).prodCongr (Homeomorph.subLeft 1), hP.prod isClosed_Icc,
    hQ.prod isClosed_Icc, ?_,
    ⟨(Homeomorph.Set.prod _ _).trans
      ((e.prodCongr (Homeomorph.refl _)).trans (Homeomorph.Set.prod _ _).symm)⟩,
    ⟨(Homeomorph.Set.prod _ _).trans
      ((f.prodCongr (Homeomorph.refl _)).trans (Homeomorph.Set.prod _ _).symm)⟩, ?_, ?_, ?_, ?_,
    fun p => ?_, fun z => ?_⟩
  · rw [← union_prod, ← inter_union_distrib_left, handlebody]
    refine congrArg (· ×ˢ Icc 0 1) (inter_eq_left.2 fun z _ => ?_)
    rw [mem_union, mem_ofPred_eq, mem_ofPred_eq]
    exact le_total _ _
  · have : Continuous fun z : ℂ => ((g - 1 / 2 : ℝ) : ℂ) + (2 * s * z.re : ℝ) * Complex.I := by
      fun_prop
    refine (this.congr fun z => ?_).prodMk (by fun_prop)
    rw [← Complex.mk_eq_add_mul_I]
  · intro z w hzw
    rw [Prod.mk.injEq, Complex.mk.injEq] at hzw
    exact Complex.ext (mul_left_cancel₀ (by positivity) hzw.1.2) (add_left_cancel hzw.2)
  · ext ⟨w, t⟩
    have : (w, t) ∈ (discWithHoles (g + h) ∩ {z | z.re ≤ g - 1 / 2}) ×ˢ Icc 0 1 ∩
        (discWithHoles (g + h) ∩ {z | g - 1 / 2 ≤ z.re}) ×ˢ Icc 0 1 ↔
        w.re = g - 1 / 2 ∧ |w.im| ≤ s ∧ 0 ≤ t ∧ t ≤ 1 := by
      simp only [mem_inter_iff, mem_prod, mem_ofPred_eq, mem_Icc]
      constructor
      · exact fun h => have h' := h.1.1.2.antisymm h.2.1.2; ⟨h', (hw w h').1 h.1.1.1, h.1.2⟩
      · exact fun h => have h' := (hw w h.1).2 h.2.1; ⟨⟨⟨h', h.1.le⟩, h.2.2⟩, ⟨h', h.1.ge⟩, h.2.2⟩
    rw [this]
    simp only [mem_image, plate, Complex.mem_reProdIm, Prod.mk.injEq, Complex.ext_iff, mem_Icc]
    constructor
    · rintro ⟨z, hz, ⟨h1, h2⟩, h3⟩
      refine ⟨h1.symm, ?_, by linarith, by linarith⟩
      rw [← h2, abs_le]
      constructor <;> nlinarith
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨⟨w.im / (2 * s), t - 1 / 2⟩, ⟨?_, by constructor <;> linarith⟩,
        ⟨h1.symm, mul_div_cancel₀ _ (by positivity)⟩, by ring⟩
      rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
      rw [abs_le] at h2
      constructor <;> linarith
  · rw [(hP.prod isClosed_Icc).frontier_eq, (hQ.prod isClosed_Icc).frontier_eq, interior_prod_eq,
      interior_prod_eq]
    refine fun p hp => ⟨⟨hp.1, fun h => ?_⟩, hp.2, fun h => ?_⟩
    · have h1 := interior_mono inter_subset_right h.1
      rw [Complex.interior_setOfPred_re_le, mem_ofPred_eq] at h1
      exact h1.not_ge hp.2.1.2
    · have h1 := interior_mono inter_subset_right h.1
      rw [Complex.interior_setOfPred_le_re, mem_ofPred_eq] at h1
      exact h1.not_ge hp.1.1.2
  · refine and_congr Iff.rfl ?_
    show 1 - p.2 ∈ Icc 0 1 ↔ _
    rw [sub_mem_Icc_iff_right, sub_self, sub_zero]
  · refine Prod.ext ?_ ?_
    · show (⟨_, _⟩ : ℂ) = ⟨_, _⟩
      rw [Complex.conj_re]
    · show 1 - (1 / 2 + z.im) = 1 / 2 + (conj z).im
      rw [Complex.conj_im]
      ring

end Manifold3
