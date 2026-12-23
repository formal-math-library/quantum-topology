/-
Piecewise-linear maps and semilinear sets.
-/
import Canon.Lemmas.PiecewiseLinear.Semilinear
import Canon.Lemmas.StatementNotions.PLPolytope.Ball
import Canon.Lemmas.StatementNotions.PLPolytope.ClosedCell

/-!
# Piecewise-linear maps have semilinear graphs

A continuous map on a compact semilinear set is piecewise linear exactly when its graph is
semilinear.  So a continuous map that is described from piecewise-linear ones by a formula with
quantifiers is piecewise linear.

## Main results

* `PLBlob.exists_isPolytope_cover`: compact semilinear sets are finite unions of polytopes.
* `PLBlob.IsPL.isSemilinear_graph`, `PLBlob.isPL_of_isSemilinear_graph`: the graphs.
* `PLBlob.isSemilinear_of_isLocallyCube`: compact piecewise-linear manifolds are semilinear.
-/

open PiecewiseLinear Set Topology

namespace PLBlob

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {P : Set V} {L : Finset (V →ᵃ[ℝ] ℝ)} {x y z : V}

theorem IsPolyhedron.isSemilinear (hP : IsPolyhedron P) : IsSemilinear P := by
  obtain ⟨S, rfl⟩ := hP
  refine IsSemilinear.forall_finset S fun l _ => ?_
  simpa using (isSemilinear_pos (-l)).not

/-- Two points have the same closed cell if all functions have the same signs at them. -/
theorem closedCell_eq_iff :
    closedCell L x = closedCell L y ↔ ∀ l ∈ L, SignType.sign (l x) = SignType.sign (l y) := by
  refine ⟨fun h l hl => ?_, fun h => ?_⟩
  · have hx := (h ▸ self_mem_closedCell L x : x ∈ closedCell L y) l hl
    have hy := (h ▸ self_mem_closedCell L y : y ∈ closedCell L x) l hl
    rcases lt_trichotomy (l x) 0 with h0 | h0 | h0
    · rw [sign_neg h0, sign_neg]
      exact lt_of_not_ge fun h => h0.not_ge (hx.1 h)
    · rw [h0, le_antisymm (hy.2 h0.le) (hy.1 h0.ge)]
    · rw [sign_pos h0, sign_pos]
      exact lt_of_not_ge fun h => h0.not_ge (hx.2 h)
  · ext z
    refine forall₂_congr fun l hl => ?_
    have := h l hl
    rw [← sign_nonneg_iff (a := l x), ← sign_nonpos_iff (a := l x), this, sign_nonneg_iff,
      sign_nonpos_iff]

/-- Finitely many functions have finitely many closed cells. -/
theorem finite_range_closedCell (L : Finset (V →ᵃ[ℝ] ℝ)) : (range (closedCell L)).Finite := by
  obtain ⟨g, hg⟩ := (Function.factorsThrough_iff (f := fun x (l : L) => SignType.sign (l.1 x))
    (closedCell L)).1 fun x y h => closedCell_eq_iff.2 fun l hl => congrFun h ⟨l, hl⟩
  rw [hg]
  exact (finite_range g).subset (range_comp_subset_range _ _)

/-- The points between a point `y` and a point of its closed cell have the closed cell of `y`. -/
theorem closedCell_eq_of_mem_openSegment (hz : z ∈ closedCell L y) (hx : x ∈ openSegment ℝ z y) :
    closedCell L x = closedCell L y := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
  refine closedCell_eq_iff.2 fun l hl => ?_
  have h := hz l hl
  rw [Convex.combo_affine_apply hab, smul_eq_mul, smul_eq_mul]
  rcases lt_trichotomy (l y) 0 with hl | hl | hl
  · rw [sign_neg hl, sign_neg (by nlinarith [h.2 hl.le])]
  · rw [hl, le_antisymm (h.2 hl.le) (h.1 hl.ge), mul_zero, mul_zero, add_zero]
  · rw [sign_pos hl, sign_pos (by nlinarith [h.1 hl.le])]

variable [FiniteDimensional ℝ V]

/-- A compact semilinear set is a finite union of polytopes. -/
theorem exists_isPolytope_cover (hc : IsCompact P) (hP : IsSemilinear P) :
    ∃ T : Set (Set V), T.Finite ∧ (∀ D ∈ T, IsPolytope D) ∧ ⋃₀ T = P := by
  obtain ⟨L, hL⟩ := hP
  have h {y : V} (hy : y ∈ P) : closedCell L y ⊆ P := fun z hz => by
    refine hc.isClosed.closure_eq ▸ closure_mono (s := openSegment ℝ z y) (fun w hw => ?_)
      (segment_subset_closure_openSegment (left_mem_segment ℝ z y))
    exact hL y w (closedCell_eq_iff.1 (closedCell_eq_of_mem_openSegment hz hw).symm) hy
  refine ⟨closedCell L '' P, (finite_range_closedCell L).subset (image_subset_range _ P), ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    have hp := isPolyhedron_closedCell L y
    exact hp.isPolytope (hc.of_isClosed_subset hp.isClosed (h hy))
  · refine (sUnion_subset ?_).antisymm fun y hy =>
      ⟨_, mem_image_of_mem _ hy, self_mem_closedCell L y⟩
    rintro _ ⟨y, hy, rfl⟩
    exact h hy

/-- The graph of a piecewise-linear map on a compact semilinear set is semilinear. -/
theorem IsPL.isSemilinear_graph (hc : IsCompact P) (hP : IsSemilinear P) {ι : Type*} [Fintype ι]
    {Q : Set (ι → ℝ)} {f : P → Q} (hf : IsPL f) :
    IsSemilinear {z : V × (ι → ℝ) | ∃ h : z.1 ∈ P, (f ⟨z.1, h⟩ : ι → ℝ) = z.2} := by
  obtain ⟨T, hT, hTP, rfl⟩ := exists_isPolytope_cover hc hP
  have key (D) (hD : D ∈ T) : IsSemilinear {z : V × (ι → ℝ) |
      ∃ h : z.1 ∈ D, (f ⟨z.1, D, hD, h⟩ : ι → ℝ) = z.2} := by
    obtain ⟨L, hL⟩ := exists_forall_eq_affineMap (hTP D hD).convex (hTP D hD).isCompact
      (hf.comp (isPL_inclusion (subset_sUnion_of_mem hD)))
    have hfst {S : Set V} (hS : IsSemilinear S) : IsSemilinear {z : V × (ι → ℝ) | z.1 ∈ S} :=
      hS.preimage (LinearMap.fst ℝ V (ι → ℝ)).toAffineMap
    refine Eq.subst (Set.ext fun z => ?_) (IsSemilinear.exists_mem
      ((finite_range_closedCell L).subset (image_subset_range _ D)) (p := fun C z => z.1 ∈ C ∧
        ∃ h : z.1 ∈ D, (f ⟨z.1, D, hD, h⟩ : ι → ℝ) = z.2) ?_)
    · exact ⟨fun ⟨_, _, _, h⟩ => h, fun ⟨h, h'⟩ => ⟨_, mem_image_of_mem _ h,
        self_mem_closedCell L z.1, h, h'⟩⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨a, ha⟩ := hL y hy
      refine Eq.subst (Set.ext fun z => ?_) ((hfst (isPolyhedron_closedCell L y).isSemilinear).and
        ((hfst (hTP D hD).isPolyhedron.isSemilinear).and
          (isSemilinear_eq (a.comp (LinearMap.fst ℝ V (ι → ℝ)).toAffineMap)
            (LinearMap.snd ℝ V (ι → ℝ)).toAffineMap)))
      refine and_congr_right fun hz => ⟨fun ⟨h, h'⟩ => ⟨h, (ha ⟨z.1, h⟩ hz).trans h'⟩,
        fun ⟨h, h'⟩ => ⟨h, (ha ⟨z.1, h⟩ hz).symm.trans h'⟩⟩
  refine Eq.subst (Set.ext fun z => ?_) (IsSemilinear.exists_mem hT (p := fun D z =>
    ∃ (hD : D ∈ T) (h : z.1 ∈ D), (f ⟨z.1, D, hD, h⟩ : ι → ℝ) = z.2) fun D hD => ?_)
  · exact ⟨fun ⟨D, hD, _, h, h'⟩ => ⟨⟨D, hD, h⟩, h'⟩, fun ⟨⟨D, hD, h⟩, h'⟩ => ⟨D, hD, hD, h, h'⟩⟩
  · simpa only [exists_prop_of_true hD] using key D hD

omit [FiniteDimensional ℝ V] in
/-- A continuous map with a semilinear graph is piecewise linear. -/
theorem isPL_of_isSemilinear_graph {Q : Set W} {f : P → Q} (hf : Continuous f)
    (h : IsSemilinear {z : V × W | ∃ h : z.1 ∈ P, (f ⟨z.1, h⟩ : W) = z.2}) : IsPL f := by
  classical
  obtain ⟨L, hL⟩ := h
  have key (σ : L → SignType) : ∃ b : V →ᵃ[ℝ] W, ∀ x : P, (x.1, (f x : W)) ∈ signCell L σ →
      (f x : W) = b x := by
    by_cases hσ : ∃ x : P, (x.1, (f x : W)) ∈ signCell L σ
    · obtain ⟨x, hx⟩ := hσ
      have hG : ∀ z ∈ signCell L σ, ∃ h : z.1 ∈ P, (f ⟨z.1, h⟩ : W) = z.2 := fun z hz =>
        hL _ _ (fun l hl => (hx ⟨l, hl⟩).trans (hz ⟨l, hl⟩).symm) ⟨x.2, rfl⟩
      obtain ⟨b, hb⟩ := exists_affine_leftInverse (convex_signCell L σ)
        (LinearMap.fst ℝ V W).toAffineMap fun z hz z' hz' h => by
          obtain ⟨h1, h2⟩ := hG z hz
          obtain ⟨h1', h2'⟩ := hG z' hz'
          exact Prod.ext h (h2.symm.trans
            ((congrArg (fun x => (f x : W)) (Subtype.ext h)).trans h2'))
      exact ⟨(LinearMap.snd ℝ V W).toAffineMap.comp b,
        fun y hy => (congrArg Prod.snd (hb _ hy)).symm⟩
    · exact ⟨.const ℝ V 0, fun x hx => absurd ⟨x, hx⟩ hσ⟩
  choose b hb using key
  exact isPL_iff.2 ⟨hf, fun x => ⟨univ, Filter.univ_mem, Finset.univ.image b, fun y _ =>
    ⟨_, Finset.mem_image_of_mem b (Finset.mem_univ _), hb _ y (mem_signCell_self L _)⟩⟩⟩

/-- A compact set that is locally a cube is semilinear. -/
theorem isSemilinear_of_isLocallyCube {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)} (hc : IsCompact P)
    {k : ℕ} (h : ∀ x ∈ P, IsLocallyCube k P x) : IsSemilinear P := by
  choose! B hBP hB e using h
  have hBs {x} (hx : x ∈ P) : IsSemilinear (B x) := by
    obtain ⟨e⟩ := e x hx
    refine Eq.subst (Set.ext fun y => ?_) (e.symm.isPL.isSemilinear_graph isCompact_Icc
      (isPolytope_cube k).isPolyhedron.isSemilinear).exists_fst
    exact ⟨fun ⟨w, h, (hy : _ = y)⟩ => hy ▸ (e.symm ⟨w, h⟩).2,
      fun hy => ⟨e ⟨y, hy⟩, (e ⟨y, hy⟩).2, by simp⟩⟩
  obtain ⟨t, ht, htP⟩ := hc.elim_nhdsWithin_subcover B hB
  refine Eq.subst (Set.ext fun y => ?_) (IsSemilinear.exists_mem t.finite_toSet
    (p := fun x y => y ∈ B x) fun x hx => hBs (ht x hx))
  exact ⟨fun ⟨x, hx, hy⟩ => hBP x (ht x hx) hy, fun hy => by simpa using htP hy⟩

end PLBlob
