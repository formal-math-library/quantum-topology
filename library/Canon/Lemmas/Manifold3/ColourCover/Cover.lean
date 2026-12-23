/-
The colour cover is a manifold.
-/
import Canon.Lemmas.Manifold3.ColourCover.Basic
import Canon.Lemmas.Manifold3.ColourCover.Model
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.Boundary

/-!
# The colour cover is a manifold

An octant chart of the manifold gives a half-space chart of the four copies over it.  So the colour
cover of a compact manifold is a compact manifold, and its boundary lies over the closure of what
the discs leave of the boundary.

## Main definitions

* `Manifold3.ColourPattern.base`: the folding map;
* `Manifold3.ColourPattern.rest`: the closure of what the discs leave of the boundary.

## Main results

* `Manifold3.ColourPattern.isTopologicalManifold_cover`;
* `Manifold3.ColourPattern.boundary_cover`.
-/

noncomputable section

open Set Topology TopManifold

namespace Manifold3.ColourPattern

variable {N : Type} [TopologicalSpace N] (P : ColourPattern N)

/-- A point is in the union of a colour exactly when it lies in a disc of that colour. -/
theorem mem_colourSet {b : Bool} {x : N} :
    x ∈ P.colourSet b ↔ ∃ f, P.colour f = b ∧ x ∈ P.face f := by
  simp [colourSet]

/-- The discs are closed. -/
theorem isClosed_face [T2Space N] (f : P.Face) : IsClosed (P.face f) := by
  obtain ⟨e, he, hef⟩ := P.exists_disc f
  exact hef ▸ (isCompact_range he.continuous).isClosed

/-- The union of a colour is closed. -/
theorem isClosed_colourSet [T2Space N] (b : Bool) : IsClosed (P.colourSet b) := by
  have := P.finite_face
  exact Set.Finite.isClosed_biUnion (Set.toFinite _) fun f _ => P.isClosed_face f

/-- The discs lie in the boundary. -/
theorem colourSet_subset (b : Bool) : P.colourSet b ⊆ boundary 3 N :=
  iUnion₂_subset fun f _ => P.face_subset f

/-- The folding map of the colour cover. -/
def base : P.Cover → N :=
  Quotient.lift Prod.fst fun (p q : N × (Bool → Bool))
    (h : p.1 = q.1 ∧ ∀ b, p.1 ∉ P.colourSet b → p.2 b = q.2 b) => h.1

/-- The folding map on a copy. -/
@[simp] theorem base_mk (x : N) (c : Bool → Bool) : P.base (Cover.mk P x c) = x := rfl

/-- Every point is in some copy. -/
theorem exists_mk (q : P.Cover) : ∃ x c, Cover.mk P x c = q := by
  obtain ⟨⟨x, c⟩, rfl⟩ := Quotient.mk_surjective q
  exact ⟨x, c, rfl⟩

/-- When two copies of points agree. -/
theorem mk_eq_mk_iff {x y : N} {c d : Bool → Bool} :
    Cover.mk P x c = Cover.mk P y d ↔ x = y ∧ ∀ b, x ∉ P.colourSet b → c b = d b :=
  Quotient.eq (r := P.glueSetoid) (x := (x, c)) (y := (y, d))

/-- Copying is continuous. -/
theorem continuous_mk : Continuous fun p : N × (Bool → Bool) => Cover.mk P p.1 p.2 :=
  continuous_quotient_mk' (s := P.glueSetoid)

/-- The folding map is continuous. -/
theorem continuous_base : Continuous P.base :=
  continuous_fst.quotient_lift fun (p q : N × (Bool → Bool))
    (h : p.1 = q.1 ∧ ∀ b, p.1 ∉ P.colourSet b → p.2 b = q.2 b) => h.1

/-- The four copies of a compact manifold are compact. -/
instance [CompactSpace N] : CompactSpace P.Cover :=
  inferInstanceAs (CompactSpace (Quotient P.glueSetoid))

/-- A chart to the octant with the two colours on the first two sides. -/
def IsColourChart (φ : OpenPartialHomeomorph N (EuclideanQuadrant 3)) : Prop :=
  ∀ y ∈ φ.source, ∀ b, y ∈ P.colourSet b ↔ (φ y).1 (sideCoord b) = 0

/-- Colour charts exist at every point. -/
theorem exists_isColourChart (x : N) :
    ∃ φ, P.IsColourChart φ ∧ x ∈ φ.source := by
  obtain ⟨φ, hx, hφ⟩ := P.exists_octantChart x
  refine ⟨φ, fun y hy b => ?_, hx⟩
  rw [mem_colourSet]
  cases b
  · exact (hφ y hy).2
  · exact (hφ y hy).1

variable {P} {φ : OpenPartialHomeomorph N (EuclideanQuadrant 3)}

open Classical in
/-- The chart of the colour cover over a colour chart, as a function. -/
def liftChartFun (hφ : P.IsColourChart φ) : P.Cover → EuclideanHalfSpace 3 :=
  Quotient.lift (fun p => if p.1 ∈ φ.source then mirror (φ p.1) p.2 else
      mirror 0 fun _ => false)
    fun p q h => by
      obtain ⟨x, c⟩ := p
      obtain ⟨y, d⟩ := q
      obtain ⟨rfl, hcd⟩ := (h : x = y ∧ _)
      by_cases hx : x ∈ φ.source
      · simp only [hx, if_true]
        apply Subtype.ext
        ext i
        have key : ∀ b, sgn (c b) * (φ x).1 (sideCoord b) = sgn (d b) * (φ x).1 (sideCoord b) :=
          fun b => by
            by_cases hb : x ∈ P.colourSet b
            · simp [(hφ x hx b).1 hb]
            · rw [show c b = d b from hcd b hb]
        fin_cases i
        · simp [mirror]
        · simpa [mirror, sideCoord] using key true
        · simpa [mirror, sideCoord] using key false
      · simp [hx]

/-- The chart on a copy. -/
theorem liftChartFun_mk (hφ : P.IsColourChart φ) {x : N} (hx : x ∈ φ.source) (c : Bool → Bool) :
    liftChartFun hφ (Cover.mk P x c) = mirror (φ x) c := by
  simp [liftChartFun, Cover.mk, hx]

/-- The inverse of a chart agrees with every choice of signs that agree with the point. -/
theorem mk_signs_eq (hφ : P.IsColourChart φ) {z : EuclideanHalfSpace 3} {c : Bool → Bool}
    (hz : fold z ∈ φ.target) (h : ∀ b, 0 ≤ sgn (c b) * z.1 (halfCoord b)) :
    Cover.mk P (φ.symm (fold z)) (signs z) = Cover.mk P (φ.symm (fold z)) c := by
  refine P.mk_eq_mk_iff.2 ⟨rfl, fun b hb => signs_eq_of_nonneg (h b) fun h0 => hb ?_⟩
  rw [hφ _ (φ.map_target hz) b, φ.right_inv hz, fold_sideCoord, h0, abs_zero]

/-- The chart of the colour cover over a colour chart. -/
def liftChart (hφ : P.IsColourChart φ) : OpenPartialHomeomorph P.Cover (EuclideanHalfSpace 3) where
  toFun := liftChartFun hφ
  invFun z := Cover.mk P (φ.symm (fold z)) (signs z)
  source := P.base ⁻¹' φ.source
  target := fold ⁻¹' φ.target
  map_source' q hq := by
    obtain ⟨x, c, rfl⟩ := P.exists_mk q
    rw [mem_preimage, base_mk] at hq
    rw [mem_preimage, liftChartFun_mk hφ hq, fold_mirror]
    exact φ.map_source hq
  map_target' z hz := by
    rw [mem_preimage, base_mk]
    exact φ.map_target hz
  left_inv' q hq := by
    obtain ⟨x, c, rfl⟩ := P.exists_mk q
    rw [mem_preimage, base_mk] at hq
    rw [liftChartFun_mk hφ hq]
    refine (mk_signs_eq hφ (c := c) ?_ fun b => ?_).trans ?_
    · rw [fold_mirror]
      exact φ.map_source hq
    · rw [mirror_halfCoord, ← mul_assoc, sgn_mul_self, one_mul]
      exact (φ x).2 _
    · rw [fold_mirror, φ.left_inv hq]
  right_inv' z hz := by
    rw [liftChartFun_mk hφ (φ.map_target hz), φ.right_inv hz,
      mirror_fold (sgn_signs_mul_nonneg z)]
  open_source := φ.open_source.preimage P.continuous_base
  open_target := φ.open_target.preimage continuous_fold
  continuousOn_toFun := by
    refine ((isQuotientMap_quot_mk (r := P.glueSetoid.r)).continuousOn_isOpen_iff
      (φ.open_source.preimage P.continuous_base)).2 ?_
    intro p hp
    have hp' : p.1 ∈ φ.source := hp
    refine ContinuousAt.continuousWithinAt ?_
    have h : (fun q : N × (Bool → Bool) => mirror (φ q.1) q.2) =ᶠ[𝓝 p]
        liftChartFun hφ ∘ Quot.mk P.glueSetoid.r := by
      filter_upwards [(φ.open_source.preimage continuous_fst).mem_nhds hp'] with q hq
      exact (liftChartFun_mk hφ (c := q.2) hq).symm
    refine ContinuousAt.congr ?_ h
    obtain ⟨x, c⟩ := p
    rw [ContinuousAt, nhds_prod_eq, nhds_discrete (Bool → Bool), Filter.prod_pure,
      Filter.tendsto_map'_iff]
    exact ((continuous_mirror c).continuousAt.comp (φ.continuousAt hp')).tendsto
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    let K : (Bool → Bool) → Set ↥(fold ⁻¹' φ.target) := fun c =>
      {z | ∀ b, 0 ≤ sgn (c b) * z.1.1 (halfCoord b)}
    refine (locallyFinite_of_finite K).continuous ?_ (fun c => ?_) fun c => ?_
    · exact eq_univ_of_forall fun z => mem_iUnion.2 ⟨signs z.1, sgn_signs_mul_nonneg z.1⟩
    · simp only [K, ofPred_forall]
      exact isClosed_iInter fun b => isClosed_le continuous_const (by fun_prop)
    · refine ContinuousOn.congr (f := fun z : ↥(fold ⁻¹' φ.target) =>
        Cover.mk P (φ.symm (fold z.1)) c) ?_ fun z hz => mk_signs_eq hφ z.2 hz
      refine (P.continuous_mk.comp (Continuous.prodMk ?_ continuous_const)).continuousOn
      exact φ.continuousOn_symm.comp_continuous
        (continuous_fold.comp continuous_subtype_val) fun z => z.2

/-- The source of a lifted chart. -/
theorem mem_liftChart_source (hφ : P.IsColourChart φ) {q : P.Cover} :
    q ∈ (liftChart hφ).source ↔ P.base q ∈ φ.source := Iff.rfl

/-- A lifted chart on a copy. -/
theorem liftChart_mk (hφ : P.IsColourChart φ) {x : N} (hx : x ∈ φ.source) (c : Bool → Bool) :
    liftChart hφ (Cover.mk P x c) = mirror (φ x) c :=
  liftChartFun_mk hφ hx c

variable (P)

/-- Every point of the colour cover has a half-space chart. -/
theorem exists_halfSpace_chart_cover (q : P.Cover) :
    ∃ Φ : OpenPartialHomeomorph P.Cover (EuclideanHalfSpace 3), q ∈ Φ.source := by
  obtain ⟨φ, hφ, hx⟩ := P.exists_isColourChart (P.base q)
  exact ⟨liftChart hφ, hx⟩

/-- The colour cover is Hausdorff. -/
instance [T2Space N] : T2Space P.Cover := by
  have : T2Space (EuclideanHalfSpace 3) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0})
  refine ⟨fun p q hpq => ?_⟩
  by_cases hb : P.base p = P.base q
  · obtain ⟨φ, hφ, hx⟩ := P.exists_isColourChart (P.base p)
    have hp : p ∈ (liftChart hφ).source := hx
    have hq : q ∈ (liftChart hφ).source := show P.base q ∈ φ.source from hb ▸ hx
    obtain ⟨U, V, hU, hV, hpU, hqV, hUV⟩ :=
      t2_separation fun e => hpq ((liftChart hφ).injOn hp hq e)
    exact ⟨_, _, (liftChart hφ).isOpen_inter_preimage hU, (liftChart hφ).isOpen_inter_preimage hV,
      ⟨hp, hpU⟩, ⟨hq, hqV⟩,
      (hUV.preimage _).mono inter_subset_right inter_subset_right⟩
  · exact separated_by_continuous P.continuous_base hb

/-- **The colour cover of a compact manifold is a compact manifold.** -/
theorem isTopologicalManifold_cover [CompactSpace N] [T2Space N] :
    IsTopologicalManifold 3 P.Cover :=
  isTopologicalManifold_of_compactSpace P.exists_halfSpace_chart_cover

/-- The closure of what the discs leave of the boundary. -/
def rest : Set N := closure (boundary 3 N \ (P.colourSet true ∪ P.colourSet false))

variable {P}

/-- In a colour chart a boundary point off the discs is on the third side only. -/
theorem coord_two_eq_zero (hφ : P.IsColourChart φ) {y : N}
    (hy : y ∈ φ.source) (hb : y ∈ boundary 3 N) (ht : y ∉ P.colourSet true)
    (hf : y ∉ P.colourSet false) : (φ y).1 2 = 0 := by
  by_contra h2
  obtain ⟨e, he⟩ := exists_chart_of_coord_ne_zero φ hy fun i => by
    fin_cases i
    · exact fun h => ht ((hφ y hy true).2 h)
    · exact fun h => hf ((hφ y hy false).2 h)
    · exact h2
  exact notMem_boundary_of_mem_source e he hb

/-- In a colour chart the rest is the third side. -/
theorem mem_rest_iff (hφ : P.IsColourChart φ) (hN : IsTopologicalManifold 3 N) {y : N}
    (hy : y ∈ φ.source) : y ∈ P.rest ↔ (φ y).1 2 = 0 := by
  constructor
  · intro h
    by_contra h2
    obtain ⟨z, ⟨hz, hz2⟩, hzb, hzc⟩ := mem_closure_iff.1 h
      (φ.source ∩ φ ⁻¹' {Q | Q.1 2 ≠ 0})
      (φ.isOpen_inter_preimage (isOpen_ne.preimage
        ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val))) ⟨hy, h2⟩
    exact hz2 (coord_two_eq_zero hφ hz hzb (fun h => hzc (.inl h)) fun h => hzc (.inr h))
  · intro h2
    -- move the point off the two sides inside the third
    let γ : ℝ → EuclideanQuadrant 3 := fun t =>
      ⟨!₂[(φ y).1 0 + |t|, (φ y).1 1 + |t|, (φ y).1 2], fun i => by
        fin_cases i
        · exact add_nonneg ((φ y).2 0) (abs_nonneg t)
        · exact add_nonneg ((φ y).2 1) (abs_nonneg t)
        · exact (φ y).2 2⟩
    have hγc : Continuous γ := by fun_prop
    have hγ0 : γ 0 = φ y := by
      apply EuclideanQuadrant.ext
      ext i
      fin_cases i <;> simp [γ]
    have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), γ t ∈ φ.target :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        ((hγc.tendsto 0).eventually_mem (φ.open_target.mem_nhds (hγ0 ▸ φ.map_source hy)))
    have hlim : Filter.Tendsto (fun t => φ.symm (γ t)) (𝓝[≠] (0 : ℝ)) (𝓝 y) := by
      have h := (φ.continuousAt_symm (φ.map_source hy)).tendsto
      rw [φ.left_inv hy, ← hγ0] at h
      exact h.comp (hγc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [hev, self_mem_nhdsWithin] with t ht htne
    have hpos : 0 < |t| := abs_pos.2 htne
    have hsrc := φ.map_target ht
    have hoff : ∀ b, φ.symm (γ t) ∉ P.colourSet b := fun b hb => by
      rw [hφ _ hsrc b, φ.right_inv ht] at hb
      cases b
      · have : (φ y).1 1 + |t| = 0 := by simpa [γ, sideCoord] using hb
        linarith [(φ y).2 1]
      · have : (φ y).1 0 + |t| = 0 := by simpa [γ, sideCoord] using hb
        linarith [(φ y).2 0]
    refine ⟨(hN.mem_boundary_iff _).2 fun ⟨e, he⟩ =>
      exists_coord_eq_zero_of_not_interior φ e hsrc he 2 ?_, fun h => h.elim (hoff _) (hoff _)⟩
    rw [φ.right_inv ht]
    simpa [γ] using h2

variable (P)

/-- **The boundary of the colour cover** lies over the rest. -/
theorem boundary_cover (hN : IsTopologicalManifold 3 N) :
    boundary 3 P.Cover = P.base ⁻¹' P.rest := by
  ext q
  obtain ⟨x, c, rfl⟩ := P.exists_mk q
  obtain ⟨φ, hφ, hx⟩ := P.exists_isColourChart x
  rw [mem_boundary_iff_of_mem_source (liftChart hφ) (show x ∈ φ.source from hx), liftChart_mk hφ hx,
    mem_preimage, base_mk, mem_rest_iff hφ hN hx]
  simp [mirror]

end Manifold3.ColourPattern

end
