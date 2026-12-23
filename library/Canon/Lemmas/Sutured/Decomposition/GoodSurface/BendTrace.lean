/-
The trace of a bent surface on the annuli.
-/
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.Curves
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.FingerBend
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.Moved
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.Normal
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.Reaching
import Canon.Lemmas.Sutured.Decomposition.Move

/-!
# The trace of a bent surface

The boundary curves away from a window stay as they are under a bend of the window, with their
product neighbourhoods.  So a stable bend gives a decomposing surface as soon as the new curves
through the window cut the annuli in crossing arcs, and then it has fewer bad curves when these
new curves meet both `R₊` and `R₋`.

## Main results

* `Sutured.GoodSurface.isCrossingArc_image`: a path from edge to edge is a crossing arc.
* `Sutured.GoodSurface.Window.Bend.isDecomposingTube_move`: when a bend gives a surface.
* `Sutured.GoodSurface.Window.Bend.badCurves_move_ssubset`: it has fewer bad curves.
* `Sutured.GoodSurface.Window.Bend.hasReachingCurves_move`: the reaching curves still reach.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold Filter

noncomputable section

namespace Sutured.GoodSurface

/-- A component that lies in a subset is a component of the subset. -/
theorem connectedComponentIn_eq_of_subset {X : Type*} [TopologicalSpace X] {B T : Set X} {y : X}
    (hB : B ⊆ T) (hy : y ∈ T) (hK : connectedComponentIn T y ⊆ B) :
    connectedComponentIn B y = connectedComponentIn T y :=
  (connectedComponentIn_mono y hB).antisymm
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hy)
      hK)

/-- A preconnected closed piece apart from a closed rest is a component. -/
theorem connectedComponentIn_union_eq {X : Type*} [TopologicalSpace X] {K R : Set X} {y : X}
    (hK : IsClosed K) (hR : IsClosed R) (hd : Disjoint K R) (hc : IsPreconnected K) (hy : y ∈ K) :
    connectedComponentIn (K ∪ R) y = K := by
  refine subset_antisymm ?_ (hc.subset_connectedComponentIn hy subset_union_left)
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn K R hK
    hR (connectedComponentIn_subset _ _) (by rw [hd.inter_eq, inter_empty]) with h | h
  · exact h
  · exact absurd (h (mem_connectedComponentIn (Or.inl hy))) (disjoint_left.1 hd hy)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- An embedded path from one edge of an annulus to the other which meets the suture once is a
crossing arc. -/
theorem isCrossingArc_image {i : Fin γ.numAnnuli} {p : ℝ → M} {a b : ℝ} {z z' : Circle}
    (hp : ContinuousOn p (uIcc a b)) (hi : InjOn p (uIcc a b))
    (ha : p a = γ.collar i (z, -1)) (hb : p b = γ.collar i (z', 1))
    (hs : ∃! s, s ∈ uIcc a b ∧ ∃ w, γ.suture i w = p s) :
    IsCrossingArc γ i (p '' uIcc a b) := by
  have hne : a ≠ b := fun h => by
    have := (γ.collar_isEmbedding i).injective (ha.symm.trans ((congrArg p h).trans hb))
    norm_num at this
  have hmem : ∀ t : unitInterval, a + (t : ℝ) * (b - a) ∈ uIcc a b := fun t => by
    rcases le_total a b with h | h
    · rw [uIcc_of_le h]
      constructor <;> nlinarith [t.2.1, t.2.2]
    · rw [uIcc_of_ge h]
      constructor <;> nlinarith [t.2.1, t.2.2]
  let g : unitInterval → ↥(p '' uIcc a b) := fun t =>
    ⟨p (a + (t : ℝ) * (b - a)), mem_image_of_mem p (hmem t)⟩
  have hgc : Continuous g :=
    (hp.comp_continuous (by fun_prop) hmem).subtype_mk _
  have hgb : Bijective g := by
    refine ⟨fun s t h => Subtype.ext ?_, ?_⟩
    · have := hi (hmem s) (hmem t) (congrArg Subtype.val h)
      exact mul_right_cancel₀ (sub_ne_zero.2 hne.symm) (by linarith)
    · rintro ⟨_, r, hr, rfl⟩
      have hd : b - a ≠ 0 := sub_ne_zero.2 hne.symm
      have ht : (r - a) / (b - a) ∈ unitInterval := by
        rcases le_total a b with h | h
        · rw [uIcc_of_le h] at hr
          have hpos : 0 < b - a := lt_of_le_of_ne (by linarith) hd.symm
          exact ⟨div_nonneg (by linarith [hr.1]) hpos.le, (div_le_one hpos).2 (by linarith [hr.2])⟩
        · rw [uIcc_of_ge h] at hr
          have hneg : b - a < 0 := lt_of_le_of_ne (by linarith) hd
          exact ⟨div_nonneg_of_nonpos (by linarith [hr.2]) hneg.le,
            (div_le_one_of_neg hneg).2 (by linarith [hr.1])⟩
      refine ⟨⟨_, ht⟩, Subtype.ext ?_⟩
      show p (a + (r - a) / (b - a) * (b - a)) = p r
      rw [div_mul_cancel₀ _ hd, add_sub_cancel]
  refine ⟨⟨hgc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hgb), z, z', ?_, ?_⟩, ?_⟩
  · show p (a + ((0 : unitInterval) : ℝ) * (b - a)) = _
    simpa using ha
  · show p (a + ((1 : unitInterval) : ℝ) * (b - a)) = _
    simpa using hb
  obtain ⟨s, ⟨hsm, w, hw⟩, hsu⟩ := hs
  refine ⟨w, ⟨s, hsm, hw.symm⟩, ?_⟩
  rintro w' ⟨r, hr, hrw⟩
  have hrs : r = s := hsu r ⟨hr, w', hrw.symm⟩
  rw [hrs, ← hw] at hrw
  exact ((Prod.ext_iff.1 ((γ.collar_isEmbedding i).injective hrw)).1).symm

variable {S : DecomposingSurface γ}

namespace Window

variable (W : Window S)

/-- The point of the window on the boundary at position `u` and height `v`. -/
def boundaryPoint (u v : ℝ) : M :=
  W.chart (point 0 u v)

theorem continuous_boundaryPoint : Continuous fun p : ℝ × ℝ => W.boundaryPoint p.1 p.2 := by
  refine W.isOpenEmbedding.continuous.comp ((𝓡∂ 3).continuous_symm.comp
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)))
  fin_cases j <;> simp <;> fun_prop

theorem boundaryPoint_injective {u u' v v' : ℝ}
    (h : W.boundaryPoint u v = W.boundaryPoint u' v') : u = u' ∧ v = v' := by
  have h' := congrArg Subtype.val (W.isOpenEmbedding.injective h)
  exact ⟨by simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) h',
    by simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) h'⟩

theorem boundaryPoint_mem_rPlus_iff (u v : ℝ) : W.boundaryPoint u v ∈ γ.rPlus ↔ 1 ≤ v := by
  rw [boundaryPoint, W.mem_rPlus_iff]
  simp

theorem boundaryPoint_mem_rMinus_iff (u v : ℝ) : W.boundaryPoint u v ∈ γ.rMinus ↔ v ≤ -1 := by
  rw [boundaryPoint, W.mem_rMinus_iff]
  simp

theorem boundaryPoint_mem_annuli_iff (u v : ℝ) : W.boundaryPoint u v ∈ γ.annuli ↔ |v| ≤ 1 := by
  rw [boundaryPoint, W.mem_annuli_iff]
  simp

/-- The strip of the window lies in one annulus. -/
theorem exists_annulus : ∃ i : Fin γ.numAnnuli, ∀ u v, |v| ≤ 1 →
    W.boundaryPoint u v ∈ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1} := by
  set A : Fin γ.numAnnuli → Set M := fun i => γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1} with hA
  have hclosed : ∀ j, IsClosed (A j) := fun j => by
    have : {p : Circle × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} = univ ×ˢ Icc (-1 : ℝ) 1 := by ext; simp
    simp only [hA, this]
    exact ((isCompact_univ.prod isCompact_Icc).image (γ.collar j).contMDiff.continuous).isClosed
  set T : Set (ℝ × ℝ) := univ ×ˢ Icc (-1 : ℝ) 1
  set f : ℝ × ℝ → M := fun p => W.boundaryPoint p.1 p.2
  have hcover : ∀ p ∈ T, ∃ i, f p ∈ A i := fun p hp =>
    mem_iUnion.1 ((W.boundaryPoint_mem_annuli_iff p.1 p.2).2 (abs_le.2 hp.2))
  obtain ⟨i, hi⟩ := hcover (0, 0) ⟨trivial, by norm_num⟩
  refine ⟨i, fun u v hv => ?_⟩
  have hsub : f '' T ⊆ A i ∪ ⋃ j ∈ ({i}ᶜ : Set _), A j := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨j, hj⟩ := hcover p hp
    by_cases hji : j = i
    · exact Or.inl (hji ▸ hj)
    · exact Or.inr (mem_iUnion₂.2 ⟨j, hji, hj⟩)
  have hdisj : A i ∩ ⋃ j ∈ ({i}ᶜ : Set _), A j = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun q ⟨h1, h2⟩ => ?_
    obtain ⟨j, hji, hj⟩ := mem_iUnion₂.1 h2
    exact disjoint_left.1 (γ.collar_disjoint fun h => hji h.symm) (image_subset_range _ _ h1)
      (image_subset_range _ _ hj)
  rcases isPreconnected_iff_subset_of_disjoint_closed.1
    ((convex_univ.prod (convex_Icc (-1 : ℝ) 1)).isPreconnected.image f
      W.continuous_boundaryPoint.continuousOn) _ _ (hclosed i)
    ((Set.toFinite _).isClosed_biUnion fun j _ => hclosed j) hsub
    (by rw [hdisj, inter_empty]) with h | h
  · exact h ⟨(u, v), ⟨trivial, abs_le.1 hv⟩, rfl⟩
  · exact absurd (h ⟨(0, 0), ⟨trivial, by norm_num⟩, rfl⟩) fun h' =>
      eq_empty_iff_forall_notMem.1 hdisj _ ⟨hi, h'⟩

variable {W} in
/-- The walls of the strip are the suture and the edges of its annulus. -/
theorem boundaryPoint_walls {i : Fin γ.numAnnuli}
    (hi : ∀ u v, |v| ≤ 1 → W.boundaryPoint u v ∈ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) :
    (∀ u, ∃ z, W.boundaryPoint u 1 = γ.collar i (z, 1)) ∧
      (∀ u, ∃ z, W.boundaryPoint u (-1) = γ.collar i (z, -1)) ∧
      ∀ u v, |v| ≤ 1 → ((∃ w, γ.suture i w = W.boundaryPoint u v) ↔ v = 0) := by
  refine ⟨fun u => ?_, fun u => ?_, fun u v hv => ?_⟩
  · obtain ⟨⟨z, t⟩, ht, he⟩ := hi u 1 (by simp)
    have h1 : 1 ≤ t := (γ.mem_rPlus_iff i (z, t)).1
      (he.symm ▸ (W.boundaryPoint_mem_rPlus_iff u 1).2 le_rfl)
    exact ⟨z, he.symm.trans (by rw [show t = 1 from le_antisymm ht.2 h1])⟩
  · obtain ⟨⟨z, t⟩, ht, he⟩ := hi u (-1) (by simp)
    have h1 : t ≤ -1 := (γ.mem_rMinus_iff i (z, t)).1
      (he.symm ▸ (W.boundaryPoint_mem_rMinus_iff u (-1)).2 le_rfl)
    exact ⟨z, he.symm.trans (by rw [show t = -1 from le_antisymm h1 ht.1])⟩
  · constructor
    · rintro ⟨w, hw⟩
      simpa using ((W.mem_suture_iff (point 0 u v)).1 ⟨i, w, hw⟩).2
    · rintro rfl
      obtain ⟨j, w, hw⟩ := (W.mem_suture_iff (point 0 u 0)).2 (by simp)
      obtain ⟨q, -, hq⟩ := hi u 0 (by simp)
      obtain ⟨hij, -⟩ := γ.eq_of_collarToBoundary_eq
        (show γ.collarToBoundary j (w, 0) = γ.collarToBoundary i q from
          Subtype.ext (hw.trans hq.symm))
      exact ⟨w, hij ▸ hw⟩

variable {W}

/-- The points of a level on the boundary are points of the boundary curves. -/
theorem exists_curvePoint (hT : γ.tori = ∅) {c : ℝ} (hc : c ∈ W.levels) (u : ℝ) :
    ∃ x, curvePoint S x = W.boundaryPoint u c := by
  have h : W.boundaryPoint u c ∈ S.carrier ∩ (𝓡∂ 3).boundary M :=
    ⟨(W.mem_carrier_iff _).2 (by simpa using hc),
      (W.mem_boundary_chart_iff hT _).2 (by simp)⟩
  rwa [← range_curvePoint S] at h

/-- A boundary curve in the window is on one of the levels, on the boundary. -/
theorem eq_boundaryPoint (hT : γ.tori = ∅) {x : (𝓡∂ 2).boundary S.Surface}
    {y : EuclideanHalfSpace 3} (hy : W.chart y = curvePoint S x) :
    y.1 2 ∈ W.levels ∧ curvePoint S x = W.boundaryPoint (y.1 1) (y.1 2) := by
  have h0 : y.1 0 = 0 := (W.mem_boundary_chart_iff hT y).1 (hy ▸ tube_mem_boundary S x 0)
  refine ⟨(W.mem_carrier_iff y).1 (hy ▸ (curve_subset S x (mem_curve_self S x)).1), ?_⟩
  exact hy.symm.trans (congrArg W.chart ((point_coords y).symm.trans (by rw [h0])))

/-- The level of a boundary point lies in its curve. -/
theorem boundaryPoint_mem_curve (hT : γ.tori = ∅) {x : (𝓡∂ 2).boundary S.Surface}
    {y : EuclideanHalfSpace 3} (hy : W.chart y = curvePoint S x) (u : ℝ) :
    W.boundaryPoint u (y.1 2) ∈ curve S x := by
  obtain ⟨hl, he⟩ := eq_boundaryPoint hT hy
  refine subset_curve S (isPreconnected_range
    (f := fun u => W.boundaryPoint u (y.1 2))
    (W.continuous_boundaryPoint.comp (continuous_id.prodMk continuous_const))) ?_
    ⟨y.1 1, he.symm⟩ ⟨u, rfl⟩
  rintro _ ⟨u', rfl⟩
  obtain ⟨x', hx'⟩ := exists_curvePoint hT hl u'
  exact range_curvePoint S ▸ ⟨x', hx'⟩

namespace Bend

variable (B : W.Bend)

/-- The bend lifts the levels on the boundary by its height. -/
theorem move_boundaryPoint {c : ℝ} (hc : c ∈ W.levels) (u : ℝ) :
    B.move (W.boundaryPoint u c) = W.boundaryPoint u (c + B.height u) := by
  rw [boundaryPoint, B.move_chart_of_mem (by simpa using hc), shearMap]
  simp only [val_point, max_self, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [B.newHeight_eq_add (by simp) ((W.abs_level_le c hc).trans (by linarith [ten_le_reach]))]
  rfl

theorem move_of_notMem_range {q : M} (h : q ∉ range W.chart) : B.move q = q :=
  B.move_of_not_mem fun h' => h (image_subset_range _ _ h')

/-- Away from the window the fibres rest. -/
theorem move_tube {p : S.Surface} (hp : S.tube (p, 0) ∉ range W.chart) {t : ℝ}
    (ht : |t| < W.margin) : B.move (S.tube (p, t)) = S.tube (p, t) :=
  B.move_of_notMem_range fun h => hp ((W.tube_mem_iff p t ht).1 h)

/-- A curve away from the window rests. -/
theorem image_curve {x : (𝓡∂ 2).boundary S.Surface} (hd : Disjoint (curve S x) (range W.chart)) :
    B.move '' curve S x = curve S x :=
  (image_congr fun _ hq => B.move_of_notMem_range (disjoint_left.1 hd hq)).trans (image_id' _)

/-- A curve meets the window or rests. -/
theorem exists_chart_or_disjoint (x : (𝓡∂ 2).boundary S.Surface) :
    (∃ x' y, curve S x' = curve S x ∧ W.chart y = curvePoint S x') ∨
      Disjoint (curve S x) (range W.chart) := by
  refine or_iff_not_imp_right.2 fun h => ?_
  obtain ⟨_, ⟨x', hx', rfl⟩, y, hy⟩ := not_disjoint_iff.1 h
  exact ⟨x', y, curve_eq_of_mem S (mem_image_of_mem _ hx'), hy⟩

/-- **When a bend gives a decomposing surface.** -/
theorem isDecomposingTube_move (hT : γ.tori = ∅) (hw : W.width ≤ 1) (hB : B.IsStable)
    (harc : ∀ x y, W.chart y = curvePoint S x → ∀ i,
      ∀ q ∈ B.move '' curve S x ∩ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1},
        IsCrossingArc γ i (connectedComponentIn
          (B.move '' curve S x ∩ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) q)) :
    IsDecomposingTube γ (B.move ∘ S.tube) := by
  obtain ⟨Φ, hΦ⟩ := B.exists_diffeomorph_move
  obtain ⟨hs, he, hd, hb, -, hf, ha⟩ := S.isDecomposingTube
  rw [← hΦ]
  refine ⟨Φ.contMDiff.comp hs, Φ.toHomeomorph.isOpenEmbedding.comp he, fun p => ?_,
    fun p => Iff.trans (Set.ext_iff.1 (Φ.preimage_boundary (n := ∞) (by simp)) _) (hb p),
    fun y hy => absurd hy.2 (by simp [hT]), fun x hx t ht => ?_, fun i y hy => ?_⟩
  · rw [mfderiv_comp p (Φ.mdifferentiable (by simp) _) ((hs p).mdifferentiableAt (by simp))]
    exact ((Φ.isLocalDiffeomorph _).mfderivToContinuousLinearEquiv (by simp)).bijective.comp (hd p)
  · have ht' : |t| < W.margin := (abs_le.2 ht).trans_lt W.one_lt_margin
    simp only [comp_apply, hΦ]
    by_cases hr : S.tube (x, 0) ∈ range W.chart
    · obtain ⟨y, hy⟩ := hr
      obtain ⟨hl, he'⟩ := eq_boundaryPoint (x := ⟨x, hx⟩) hT hy
      have hy0 : y.1 0 = 0 := (W.mem_boundary_chart_iff hT y).1 (hy ▸ (hb (x, 0)).2 hx)
      set u := y.1 1
      set c := y.1 2 with hcdef
      set s := W.width * t
      have hs' : |s| ≤ W.width := by
        rw [abs_mul, abs_of_pos W.width_pos]
        exact mul_le_of_le_one_right W.width_pos.le (abs_le.2 ht)
      have h0 : B.move (S.tube (x, 0)) = W.boundaryPoint u (c + B.height u) :=
        (congrArg B.move he').trans (B.move_boundaryPoint hl u)
      have hreach : |c + s| ≤ reach := (abs_add_le _ _).trans
        (by linarith [W.abs_level_le c hl, ten_le_reach])
      have ht0 : B.move (S.tube (x, t)) =
          W.boundaryPoint (u - B.skew u * s) (c + s + B.height (u - B.skew u * s)) := by
        rw [W.tube_eq x y t ht' hy, move, comp_apply, B.skewing_chart, B.shear_chart, shearMap,
          skewMap, raise, boundaryPoint, ← hcdef]
        simp only [val_point, hy0, max_self, PiLp.toLp_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        rw [offset_eq_sub hl (by rwa [add_sub_cancel_left]), add_sub_cancel_left, mul_zero,
          cutoff_eq_one (by simp), one_mul, B.newHeight_eq_add (by simp) hreach]
      obtain ⟨h1, h2, h3⟩ := (hB c hl u s hs').iffs
      rw [h0, ht0, W.boundaryPoint_mem_rPlus_iff, W.boundaryPoint_mem_rPlus_iff,
        W.boundaryPoint_mem_rMinus_iff, W.boundaryPoint_mem_rMinus_iff,
        W.boundaryPoint_mem_annuli_iff, W.boundaryPoint_mem_annuli_iff]
      exact ⟨h1, h2, h3⟩
    · rw [B.move_tube hr ht', B.move_tube hr (by simpa using one_pos.trans W.one_lt_margin)]
      exact hf x hx t ht
  set A := γ.collar i '' {p : Circle × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} with hA
  obtain ⟨⟨⟨p, r⟩, (hr : r = 0), rfl⟩, hyA⟩ := id hy
  subst hr
  have hAb : A ⊆ (𝓡∂ 3).boundary M := (image_subset_range _ _).trans (γ.collar_subset i)
  have hbd : Φ (S.tube (p, 0)) ∈ (𝓡∂ 3).boundary M := hAb hyA
  let x : (𝓡∂ 2).boundary S.Surface :=
    ⟨p, (hb (p, 0)).1 ((Set.ext_iff.1 (Φ.preimage_boundary (n := ∞) (by simp)) _).1 hbd)⟩
  set T := (Φ ∘ S.tube) '' {q | q.2 = 0} ∩ A with hTr
  set y₀ := Φ (S.tube (p, 0)) with hy₀
  have hy₀T : y₀ ∈ T := hy
  set K := connectedComponentIn T y₀ with hK
  have hKsub : K ⊆ Φ '' curve S x := fun q hq => by
    refine ⟨Φ.symm q, subset_curve S (isPreconnected_connectedComponentIn.image _
      Φ.symm.continuous.continuousOn) ?_ ⟨y₀, mem_connectedComponentIn hy₀T, by
        simp [hy₀, curvePoint, x]⟩ ⟨q, hq, rfl⟩, Φ.apply_symm_apply q⟩
    rintro _ ⟨q', hq', rfl⟩
    obtain ⟨⟨v, hv, rfl⟩, hvA⟩ := connectedComponentIn_subset _ _ hq'
    rw [comp_apply, Φ.symm_apply_apply]
    exact ⟨mem_image_of_mem _ hv,
      (Set.ext_iff.1 (Φ.preimage_boundary (n := ∞) (by simp)) _).1 (hAb hvA)⟩
  have hsubT : Φ '' curve S x ∩ A ⊆ T := fun q ⟨⟨q', hq', hqe⟩, hqA⟩ => by
    obtain ⟨v, hv, rfl⟩ := (curve_subset S x hq').1
    exact ⟨⟨v, hv, hqe⟩, hqA⟩
  have hKeq : connectedComponentIn (Φ '' curve S x ∩ A) y₀ = K :=
    connectedComponentIn_eq_of_subset hsubT hy₀T
      (subset_inter hKsub ((connectedComponentIn_subset _ _).trans inter_subset_right))
  rw [show connectedComponentIn T ((Φ ∘ S.tube) (p, 0)) = _ from hKeq.symm]
  rcases exists_chart_or_disjoint (W := W) x with ⟨x', yc, hxx, hyc⟩ | hdis
  · rw [hΦ] at hy₀ ⊢
    rw [← hxx]
    exact Or.inl (harc x' yc hyc i _ ⟨⟨_, hxx ▸ mem_curve_self S x, hy₀.symm⟩, hyA⟩)
  have hfix : Φ '' curve S x = curve S x := by rw [hΦ]; exact B.image_curve hdis
  have hy₀' : y₀ = S.tube (p, 0) := by
    rw [hy₀, hΦ]
    exact B.move_of_notMem_range (disjoint_left.1 hdis (mem_curve_self S x))
  have hyS : S.tube (p, 0) ∈ S.tube '' {q | q.2 = 0} ∩ A := ⟨⟨(p, 0), rfl, rfl⟩, hy₀' ▸ hyA⟩
  have hKS : connectedComponentIn (curve S x ∩ A) (S.tube (p, 0)) =
      connectedComponentIn (S.tube '' {q | q.2 = 0} ∩ A) (S.tube (p, 0)) :=
    connectedComponentIn_eq_of_subset
      (inter_subset_inter_left _ fun q hq => (curve_subset S x hq).1)
      hyS (subset_inter (subset_curve S (x := x) isPreconnected_connectedComponentIn
        (fun q hq => ⟨(connectedComponentIn_subset _ _ hq).1,
          hAb (connectedComponentIn_subset _ _ hq).2⟩) (mem_connectedComponentIn hyS))
        ((connectedComponentIn_subset _ _).trans inter_subset_right))
  rw [hfix, hy₀', hKS]
  rcases ha i _ hyS with h | ⟨h1, h2, h3⟩
  · exact Or.inl h
  refine Or.inr ⟨h1, h2, fun q z hq => ?_⟩
  have hqC : (Φ ∘ S.tube) (q, 0) ∈ curve S x :=
    inter_subset_left (hKS.symm.subset.trans (connectedComponentIn_subset _ _) hq)
  have hqe : S.tube (q, 0) = (Φ ∘ S.tube) (q, 0) := Φ.injective
    ((congrFun hΦ _).trans (B.move_of_notMem_range (disjoint_left.1 hdis hqC))).symm
  rw [← hqe] at hq hqC
  obtain ⟨ε, hε, hεm⟩ := h3 q z hq
  refine ⟨min ε W.margin, lt_min hε (one_pos.trans W.one_lt_margin), fun t ht => ?_⟩
  rw [comp_apply, hΦ, B.move_tube (disjoint_left.1 hdis hqC)
    (by rw [abs_of_pos ht.1]; exact ht.2.trans_le (min_le_right _ _))]
  exact hεm t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩

variable (h : IsDecomposingTube γ (B.move ∘ S.tube))

theorem curve_withTube (x : (𝓡∂ 2).boundary S.Surface) :
    curve (S.withTube _ h) x = B.move '' curve S x :=
  image_comp B.move (curvePoint S) _

/-- The bad curves of the moved surface rest. -/
theorem badCurves_move_spec (hmeet : ∀ x y, W.chart y = curvePoint S x →
      (B.move '' curve S x ∩ γ.rPlus).Nonempty ∧ (B.move '' curve S x ∩ γ.rMinus).Nonempty)
    {C : Set M} (hC : C ∈ badCurves (S.withTube _ h)) :
    ∃ x, curve S x = C ∧ Disjoint C (range W.chart) ∧ C ∈ badCurves S := by
  obtain ⟨x, rfl, hbad⟩ := hC
  rw [B.curve_withTube h x] at hbad ⊢
  rcases exists_chart_or_disjoint (W := W) x with ⟨x', y, hxx, hy⟩ | hdis
  · exact absurd (hxx ▸ hmeet x' y hy) hbad
  · rw [B.image_curve hdis] at hbad ⊢
    exact ⟨x, rfl, hdis, x, rfl, hbad⟩

/-- A bend whose curves meet both parts leaves fewer bad curves. -/
theorem badCurves_move_ssubset (hT : γ.tori = ∅) (hne : W.levels.Nonempty)
    (hbad : ∀ x y, W.chart y = curvePoint S x → curve S x ∈ badCurves S)
    (hmeet : ∀ x y, W.chart y = curvePoint S x →
      (B.move '' curve S x ∩ γ.rPlus).Nonempty ∧ (B.move '' curve S x ∩ γ.rMinus).Nonempty) :
    badCurves (S.withTube _ h) ⊂ badCurves S := by
  refine ⟨fun C hC => ?_, fun hsub => ?_⟩
  · obtain ⟨-, -, -, h'⟩ := B.badCurves_move_spec h hmeet hC
    exact h'
  obtain ⟨c, hc⟩ := hne
  obtain ⟨x, hx⟩ := exists_curvePoint hT hc 0
  obtain ⟨-, -, hd, -⟩ := B.badCurves_move_spec h hmeet (hsub (hbad x (point 0 0 c) hx.symm))
  exact disjoint_left.1 hd (mem_curve_self S x) ⟨_, hx.symm⟩

/-- The reaching curves of the moved surface reach. -/
theorem hasReachingCurves_move (hmeet : ∀ x y, W.chart y = curvePoint S x →
      (B.move '' curve S x ∩ γ.rPlus).Nonempty ∧ (B.move '' curve S x ∩ γ.rMinus).Nonempty)
    (hR : HasReachingCurves S) : HasReachingCurves (S.withTube _ h) := by
  intro σ F hF hne
  obtain ⟨C, hCF, x, hxC, hev⟩ := hR σ F (fun C hC => by
    obtain ⟨-, -, -, h'⟩ := B.badCurves_move_spec h hmeet (hF hC).1
    exact ⟨h', (hF hC).2⟩) hne
  obtain ⟨-, -, hd, -⟩ := B.badCurves_move_spec h hmeet (hF hCF).1
  have hx : S.tube (x.1, 0) ∉ range W.chart := disjoint_left.1 hd hxC
  refine ⟨C, hCF, x, ?_, ?_⟩
  · show B.move (S.tube (x.1, 0)) ∈ C
    rw [B.move_tube hx (by simpa using one_pos.trans W.one_lt_margin)]
    exact hxC
  · filter_upwards [hev, Ioo_mem_nhdsGT (one_pos.trans W.one_lt_margin)] with t ht htm
    show ∃ e ∈ _, JoinedIn _ (B.move (S.tube (x.1, -((σ : ℤ) : ℝ) * t))) e
    rwa [B.move_tube hx (by
      rw [neg_mul, abs_neg, abs_mul, abs_units_cast, one_mul, abs_of_pos htm.1]
      exact htm.2)]

end Bend

end Window

end Sutured.GoodSurface
