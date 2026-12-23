import Canon.Other.Proofs.Lemmas.Manifold.Bicollar.Sections
import Canon.Other.Proofs.Lemmas.Manifold.PatternDisc.Fold
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.Tetrahedra
import Canon.Other.Proofs.Manifold.ThreeManifold.EmbeddedSurface

/-!
# A bicollar of the surface of a pattern

Near a point of the surface of a pattern take a point of the pattern that the point uses, on an
edge `{a, b}`. In every tetrahedron at the point the forms of the disc there, divided by their
slopes, grow at unit speed along the unit vector of `a` less that of `b`, so translating along it is
a bicollar.

## Main results

* `Canon.Triangulation.isLocallyBicollared_discSpace`
-/

open Set Topology Metric

namespace Canon

variable {n : ℕ}

/-- The unit vector of `a` less that of `b`. -/
noncomputable def edgeVector (a b : Fin n) : Fin n → ℝ := unitVertex a - unitVertex b

/-- Its coordinates. -/
theorem edgeVector_apply (a b v : Fin n) :
    edgeVector a b v = (if v = a then 1 else 0) - if v = b then 1 else 0 := by
  simp [edgeVector, unitVertex_apply]

/-- It is no longer than one. -/
theorem norm_edgeVector_le (a b : Fin n) : ‖edgeVector a b‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun v ↦ ?_
  rw [edgeVector_apply, Real.norm_eq_abs]
  split_ifs <;> norm_num

/-- A form along a translate grows linearly. -/
theorem sum_mul_add_edgeVector {s : Finset (Fin n)} {a b : Fin n} (ha : a ∈ s) (hb : b ∈ s)
    (γ x : Fin n → ℝ) (τ : ℝ) :
    ∑ v ∈ s, γ v * (x + τ • edgeVector a b) v = ∑ v ∈ s, γ v * x v + τ * (γ a - γ b) := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, edgeVector_apply, mul_add,
    Finset.sum_add_distrib, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
  simp [ha, hb, mul_comm]

/-- A translate by less than both coordinates stays in the closed simplex. -/
theorem add_edgeVector_mem_closedSimplex {s : Finset (Fin n)} {a b : Fin n} (ha : a ∈ s)
    (hb : b ∈ s) {x : Fin n → ℝ} (hx : x ∈ closedSimplex s) {τ : ℝ} (ha' : |τ| ≤ x a)
    (hb' : |τ| ≤ x b) : x + τ • edgeVector a b ∈ closedSimplex s := by
  obtain ⟨⟨hpos, hsum⟩, hz⟩ := hx
  refine ⟨⟨fun v ↦ ?_, ?_⟩, fun v hv ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, edgeVector_apply]
    have := (neg_le_abs τ).trans ha'
    have := (le_abs_self τ).trans hb'
    split_ifs with h1 h2 h2 <;> subst_vars <;> nlinarith [hpos v]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, edgeVector_apply, Finset.sum_add_distrib,
      hsum, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, sub_self, add_zero]
  · have h1 : v ≠ a := fun e ↦ hv (e ▸ ha)
    have h2 : v ≠ b := fun e ↦ hv (e ▸ hb)
    simp [edgeVector_apply, hz v hv, h1, h2]

namespace Triangulation

open TetraComplex

variable {M : Type*} [TopologicalSpace M] {T : Triangulation M} {P : T.tetraComplex.Pattern}
  {s : Finset (Fin T.numVertices)} {C : Finset (Finset (Fin T.numVertices) × ℤ)}

/-- A weight on a tetrahedron is a point of its closed simplex. -/
theorem mem_closedSimplex_iff_isWeight {x : Fin T.numVertices → ℝ} :
    x ∈ closedSimplex s ↔ PLDisc.IsWeight s x := by
  refine ⟨fun ⟨⟨h0, h1⟩, hz⟩ ↦ ⟨h0, hz, ?_⟩, fun h ↦ ⟨⟨h.nonneg, ?_⟩, h.eq_zero⟩⟩
  · rw [← h1]
    exact Finset.sum_subset (Finset.subset_univ s) fun v _ hv ↦ hz v hv
  · rw [← h.sum_eq]
    exact (Finset.sum_subset (Finset.subset_univ s) fun v _ hv ↦ h.eq_zero v hv).symm

/-- The surface lies in the realisation. -/
theorem discSpace_subset_space (hR : P.IsReduced) : P.discSpace ⊆ T.geometricComplex.space := by
  intro z hz
  rw [Pattern.discSpace_eq] at hz
  simp only [mem_iUnion] at hz
  obtain ⟨s, hs, C, hC, hz⟩ := hz
  refine (T.space_geometricComplex).symm ▸ mem_biUnion (T.mem_tets.1 hs).1 ?_
  exact mem_closedSimplex_iff_isWeight.2 (hR.isWeight_of_mem_curveDisc hs hC hz)

/-- The largest of finitely many affine functions, each divided by its slope, grows at unit speed
and vanishes with the largest of the functions. -/
theorem exists_unitSpeed_fold {U : Finset (Fin T.numVertices)}
    {G : Finset (Fin T.numVertices → ℝ)} (hG : G.Nonempty)
    (hsign : ∀ γ ∈ G, (∀ v ∈ U, γ v < 0) ∧ ∀ v ∈ s, v ∉ U → 0 < γ v) {a b : Fin T.numVertices}
    (ha : a ∈ s) (hb : b ∈ s) (hab : ¬(a ∈ U ↔ b ∈ U)) :
    ∃ f : (Fin T.numVertices → ℝ) → ℝ, Continuous f ∧
      (∀ x : Fin T.numVertices → ℝ, ∀ τ : ℝ, f (x + τ • edgeVector a b) = f x + τ) ∧
      ∀ x, f x = 0 ↔ G.sup' hG (fun γ ↦ ∑ v ∈ s, γ v * x v) = 0 := by
  set k : (Fin T.numVertices → ℝ) → ℝ := fun γ ↦ γ a - γ b with hk
  have hk0 : ∀ γ ∈ G, k γ ≠ 0 ∧ (a ∈ U → k γ < 0) ∧ (a ∉ U → 0 < k γ) := fun γ hγ ↦ by
    by_cases haU : a ∈ U
    · have := sub_neg.2 (((hsign γ hγ).1 a haU).trans
        ((hsign γ hγ).2 b hb fun hbU ↦ hab (iff_of_true haU hbU)))
      exact ⟨this.ne, fun _ ↦ this, fun h ↦ absurd haU h⟩
    · have := sub_pos.2 (((hsign γ hγ).1 b (by_contra fun hbU ↦
        hab (iff_of_false haU hbU))).trans ((hsign γ hγ).2 a ha haU))
      exact ⟨this.ne', fun h ↦ absurd h haU, fun _ ↦ this⟩
  have zero : ∀ x : Fin T.numVertices → ℝ, G.sup' hG (fun γ ↦ (∑ v ∈ s, γ v * x v) / |k γ|) = 0 ↔
      G.sup' hG (fun γ ↦ ∑ v ∈ s, γ v * x v) = 0 := fun x ↦ by
    simp only [le_antisymm_iff, Finset.sup'_le_iff, Finset.le_sup'_iff]
    refine and_congr (forall₂_congr fun γ hγ ↦ ?_)
      (exists_congr fun γ ↦ and_congr_right fun hγ ↦ ?_)
    · rw [div_le_iff₀ (abs_pos.2 (hk0 γ hγ).1), zero_mul]
    · rw [le_div_iff₀ (abs_pos.2 (hk0 γ hγ).1), zero_mul]
  have shift : ∀ (f : (Fin T.numVertices → ℝ) → ℝ) (c : ℝ),
      G.sup' hG (fun γ ↦ f γ + c) = G.sup' hG f + c := fun f c ↦
    le_antisymm (Finset.sup'_le _ _ fun γ hγ ↦ add_le_add (Finset.le_sup' f hγ) le_rfl) (by
      obtain ⟨γ, hγ, e⟩ := Finset.exists_mem_eq_sup' hG f
      exact (add_le_add e.le le_rfl).trans (Finset.le_sup' (fun γ ↦ f γ + c) hγ))
  set σ : ℝ := if a ∈ U then -1 else 1 with hσ
  have hσσ : σ * σ = 1 := by simp only [hσ]; split_ifs <;> norm_num
  have hσ0 : σ ≠ 0 := fun h ↦ by simp [h] at hσσ
  refine ⟨fun x ↦ σ * G.sup' hG fun γ ↦ (∑ v ∈ s, γ v * x v) / |k γ|, ?_, fun x τ ↦ ?_,
    fun x ↦ by rw [mul_eq_zero, or_iff_right hσ0, zero]⟩
  · exact continuous_const.mul (Continuous.finset_sup'_apply hG fun γ _ ↦ by fun_prop)
  · rw [show σ * G.sup' hG _ + τ = σ * (G.sup' hG (fun γ ↦ (∑ v ∈ s, γ v * x v) / |k γ|) + σ * τ)
      by rw [mul_add, ← mul_assoc, hσσ, one_mul], ← shift]
    refine congrArg (σ * ·) (Finset.sup'_congr hG rfl fun γ hγ ↦ ?_)
    rw [sum_mul_add_edgeVector ha hb, add_div]
    congr 1
    obtain ⟨hne, hneg, hpos⟩ := hk0 γ hγ
    simp only [hσ]
    split_ifs with h
    · rw [abs_of_neg (hneg h), div_neg, hk, mul_div_assoc, div_self (by exact hne)]
      ring
    · rw [abs_of_pos (hpos h), hk, mul_div_assoc, div_self (by exact hne)]
      ring

/-- A point of the surface has an edge with positive coordinates at both ends which the curve of
every disc at the point separates. -/
theorem exists_separated_pair (hR : P.IsReduced) {z : Fin T.numVertices → ℝ}
    (hz : z ∈ P.discSpace) :
    ∃ a b, a ≠ b ∧ 0 < z a ∧ 0 < z b ∧ ∀ s ∈ T.tetraComplex.tets, ∀ C ∈ P.curvesIn s,
      z ∈ Pattern.curveDisc s C → ¬(a ∈ Pattern.curvePart s C ↔ b ∈ Pattern.curvePart s C) := by
  simp only [Pattern.discSpace, mem_iUnion] at hz
  obtain ⟨t, ht, hz⟩ := hz
  obtain ⟨w, hw, rfl⟩ := PLDisc.exists_weight_of_mem_convexHull hz
  obtain ⟨y, hy, hy0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hw.sum_eq ▸ one_ne_zero)
  have hwy : 0 < w y := (hw.nonneg y).lt_of_ne' hy0
  have hpts : y.1.card = 2 := by
    obtain ⟨s₀, hs₀, C₀, hC₀, ht₀⟩ := Pattern.mem_disc.1 ht
    exact P.card_fst ((hR.curve_edges hs₀ hC₀).1 y
      (((hR.isTriangulation_cells hs₀ hC₀).basic.1 t ht₀).1 hy)).1
  obtain ⟨a, b, hab, hyab⟩ := Finset.card_eq_two.1 hpts
  have pos : ∀ v ∈ y.1, 0 < (∑ x ∈ t, w x • place x) v := fun v hv ↦ by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_pos' (fun x _ ↦ mul_nonneg (hw.nonneg x) (place_nonneg x v))
      ⟨y, hy, mul_pos hwy (place_pos hv)⟩
  refine ⟨a, b, hab, pos a (by simp [hyab]), pos b (by simp [hyab]), fun s hs C hC hzC ↦ ?_⟩
  simp only [Pattern.curveDisc, mem_iUnion] at hzC
  obtain ⟨t', ht', hzC⟩ := hzC
  obtain ⟨w', hw', e⟩ := PLDisc.exists_weight_of_mem_convexHull hzC
  obtain rfl := hR.isEmbedded_disc_place.weight_eq ht (Pattern.mem_disc.2 ⟨s, hs, C, hC, ht'⟩)
    hw hw' e.symm
  have hyt : y ∈ t' := by_contra fun h ↦ hy0 (hw'.eq_zero y h)
  obtain ⟨hmem, -, -, hedge⟩ := hR.curve_edges hs hC
  have hyC := ((hR.isTriangulation_cells hs hC).basic.1 t' ht').1 hyt
  have hys := (hmem y hyC).2
  exact (hedge (hys (by simp [hyab])) (hys (by simp [hyab])) hab).1 ⟨y, hyC, hyab⟩

/-- The surface of a reduced pattern is locally bicollared in the realisation. -/
theorem isLocallyBicollared_discSpace (hX : IsPLManifoldSet 3 T.geometricComplex.space)
    (hR : P.IsReduced) :
    IsLocallyBicollared (Subtype.val ⁻¹' P.discSpace : Set T.geometricComplex.space) := by
  classical
  refine isLocallyBicollared_of_sections
    (A := fun s : T.tetraComplex.tets ↦ closedSimplex s.1) (fun s ↦ isClosed_closedSimplex _) ?_ ?_
  · refine Subset.antisymm (fun x hx ↦ ?_) (iUnion_subset fun s x hx ↦ ?_)
    · rw [T.space_geometricComplex] at hx
      simp only [geometricRealization, mem_iUnion] at hx
      obtain ⟨s, hs, hx⟩ := hx
      obtain ⟨t, ht, hst⟩ := exists_tet_superset hX hs
      exact mem_iUnion.2 ⟨⟨t, ht⟩, closedSimplex_mono hst hx⟩
    · rw [T.space_geometricComplex]
      exact mem_biUnion (T.mem_tets.1 s.2).1 hx
  rintro z ⟨hz, -⟩
  obtain ⟨a, b, -, hza, hzb, hsep⟩ := exists_separated_pair hR hz
  -- a ball meeting only the discs at the point
  set X := ⋃ q ∈ {q ∈ (↑(T.tetraComplex.tets.sigma fun s ↦ P.curvesIn s) :
      Set (Σ _ : Finset (Fin T.numVertices), Finset (Finset (Fin T.numVertices) × ℤ))) |
        z ∉ Pattern.curveDisc q.1 q.2}, Pattern.curveDisc q.1 q.2 with hXdef
  have hXc : IsClosed X :=
    ((Finset.finite_toSet _).subset fun q hq ↦ hq.1).isClosed_biUnion fun q _ ↦
      (Finset.finite_toSet _).isClosed_biUnion fun t _ ↦
        ((t.finite_toSet.image _).isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hzX : z ∉ X := by
    simp only [hXdef, mem_iUnion]
    exact fun ⟨q, hq, h⟩ ↦ hq.2 h
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1 hXc.isOpen_compl z hzX
  set r := min r₀ (min (z a) (z b)) / 3 with hrdef
  have hr : 0 < r := by positivity
  refine ⟨edgeVector a b, r, hr, ?_⟩
  rintro ⟨s, hs⟩ (hzs : z ∈ closedSimplex s)
  have hzD : z ∈ P.discSpace ∩ closedSimplex s := ⟨hz, hzs⟩
  rw [hR.discSpace_inter_closedSimplex hs] at hzD
  simp only [mem_iUnion] at hzD
  obtain ⟨C, hC, hzC⟩ := hzD
  have ha : a ∈ s := by_contra fun h ↦ hza.ne' (hzs.2 a h)
  have hb : b ∈ s := by_contra fun h ↦ hzb.ne' (hzs.2 b h)
  obtain ⟨G, hG, hsign, heq⟩ := hR.exists_fold hs hC
  obtain ⟨f, hfc, hstep, hzero⟩ := exists_unitSpeed_fold hG hsign ha hb (hsep s hs C hC hzC)
  refine ⟨f, hfc.continuousOn, fun y hy t ht ↦ ?_⟩
  obtain ⟨hys, hyr⟩ := hy
  have hys : y ∈ closedSimplex s := hys
  have hd := mem_ball.1 hyr
  have hya := abs_lt.1 ((Real.dist_eq (y a) (z a)) ▸ (dist_le_pi_dist y z a).trans_lt hd)
  have hyb := abs_lt.1 ((Real.dist_eq (y b) (z b)) ▸ (dist_le_pi_dist y z b).trans_lt hd)
  have h1 := min_le_left r₀ (min (z a) (z b))
  have h2 := (min_le_right r₀ (min (z a) (z b))).trans (min_le_left (z a) (z b))
  have h3 := (min_le_right r₀ (min (z a) (z b))).trans (min_le_right (z a) (z b))
  have hin : y + t • edgeVector a b ∈ closedSimplex s :=
    add_edgeVector_mem_closedSimplex ha hb hys (by linarith) (by linarith)
  refine ⟨hin, hstep y t, ?_⟩
  rw [← hstep y t, hzero]
  refine ⟨fun hD ↦ ?_, fun h0 ↦ ?_⟩
  · have hD' : y + t • edgeVector a b ∈ P.discSpace ∩ closedSimplex s := ⟨hD, hin⟩
    rw [hR.discSpace_inter_closedSimplex hs] at hD'
    simp only [mem_iUnion] at hD'
    obtain ⟨C', hC', hyC⟩ := hD'
    obtain rfl : C' = C := by
      refine by_contra fun hne ↦ hball (mem_ball.2 ?_) (mem_biUnion
        (x := (⟨s, C'⟩ : Σ _ : Finset (Fin T.numVertices), _))
        ⟨Finset.mem_sigma.2 ⟨hs, hC'⟩, fun h ↦
          Set.disjoint_left.1 (hR.disjoint_curveDisc hs hC' hC hne) h hzC⟩ hyC)
      refine (dist_triangle _ y z).trans_lt ?_
      rw [dist_self_add_left, norm_smul, Real.norm_eq_abs]
      nlinarith [norm_edgeVector_le a b, norm_nonneg (edgeVector a b), abs_nonneg t]
    exact (heq.subset hyC).2
  · rw [Pattern.discSpace_eq]
    exact mem_biUnion hs (mem_biUnion hC (heq.symm.subset
      ⟨mem_closedSimplex_iff_isWeight.1 hin, h0⟩))

end Triangulation

end Canon
