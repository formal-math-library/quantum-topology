/-
The charts and pieces of a connected sum of oriented manifolds.
-/
import Canon.Lemmas.FiniteTypeFoundations.LocalDegree.Carries
import Canon.TopManifold.ConnectedSum
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The charts and pieces of a connected sum

`TopManifold.IsSumBy i₁ i₂ j₁ j₂` states the clauses of a connected sum for given charts `i₁`, `i₂`
of the summands and given maps `j₁`, `j₂` of the summands to the sum.

## Main results

* `TopManifold.IsSumBy.swap`: the clauses are symmetric.
* `TopManifold.IsSumBy.connectedSpace`: from dimension two on a sum of connected manifolds is
  connected.
* `TopManifold.IsSumBy.connectedSpace_left`: the summands of a connected manifold are connected.
-/

open FiniteTypeFoundations.LocalDegree Set Filter Topology Metric

universe u

namespace TopManifold

section Maps

variable {Q R S T : Type*} [TopologicalSpace Q] [TopologicalSpace R] [TopologicalSpace S]
  [TopologicalSpace T]

/-- An open embedding restricted to a smaller open set is one. -/
theorem isOpenEmbedding_domRestrict_mono {f : Q → R} {U V : Set Q} (hV : IsOpen V)
    (hf : IsOpenEmbedding (V.domRestrict f)) (hU : IsOpen U) (hUV : U ⊆ V) :
    IsOpenEmbedding (U.domRestrict f) :=
  hf.comp (.of_comp (inclusion hUV) hV.isOpenEmbedding_subtypeVal hU.isOpenEmbedding_subtypeVal)

/-- An injective map which is an open embedding read in two open embeddings is one on the union
of their images. -/
theorem isOpenEmbedding_domRestrict_of_cover {W : Set Q} (hW : IsOpen W) {u₁ : R → Q} {u₂ : S → Q}
    {U₁ : Set R} {U₂ : Set S} (h₁ : IsOpenEmbedding (U₁.domRestrict u₁))
    (h₂ : IsOpenEmbedding (U₂.domRestrict u₂)) (hcov : W ⊆ u₁ '' U₁ ∪ u₂ '' U₂) {f : Q → T}
    (hf₁ : IsOpenEmbedding (U₁.domRestrict (f ∘ u₁)))
    (hf₂ : IsOpenEmbedding (U₂.domRestrict (f ∘ u₂))) (hinj : InjOn f W) :
    IsOpenEmbedding (W.domRestrict f) := by
  refine .of_continuous_injective_isOpenMap ?_ hinj.injective fun O hO => ?_
  · refine continuousOn_iff_continuous_domRestrict.1 fun z hz => ContinuousAt.continuousWithinAt ?_
    rcases hcov hz with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · exact (h₁.continuousAt_iff (x := ⟨r, hr⟩)).1 hf₁.continuous.continuousAt
    · exact (h₂.continuousAt_iff (x := ⟨r, hr⟩)).1 hf₂.continuous.continuousAt
  · have hO' : IsOpen (Subtype.val '' O) := hW.isOpenMap_subtype_val _ hO
    have heq : W.domRestrict f '' O =
        U₁.domRestrict (f ∘ u₁) '' (U₁.domRestrict u₁ ⁻¹' (Subtype.val '' O)) ∪
          U₂.domRestrict (f ∘ u₂) '' (U₂.domRestrict u₂ ⁻¹' (Subtype.val '' O)) := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨p, hp, rfl⟩
        rcases hcov p.2 with ⟨r, hr, hrp⟩ | ⟨r, hr, hrp⟩
        exacts [.inl ⟨⟨r, hr⟩, ⟨p, hp, hrp.symm⟩, congrArg f hrp⟩,
          .inr ⟨⟨r, hr⟩, ⟨p, hp, hrp.symm⟩, congrArg f hrp⟩]
      · rintro _ (⟨r, ⟨p, hp, hpr⟩, rfl⟩ | ⟨r, ⟨p, hp, hpr⟩, rfl⟩)
        exacts [⟨p, hp, congrArg f hpr⟩, ⟨p, hp, congrArg f hpr⟩]
    rw [heq]
    exact (hf₁.isOpenMap _ (hO'.preimage h₁.continuous)).union
      (hf₂.isOpenMap _ (hO'.preimage h₂.continuous))

end Maps

section Inversion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The inversion of a nonzero vector is nonzero. -/
theorem inversion_zero_one_ne_zero {x : E} (hx : x ≠ 0) : EuclideanGeometry.inversion 0 1 x ≠ 0 :=
  fun h => hx ((EuclideanGeometry.inversion_eq_center one_ne_zero).1 h)

/-- The norm of an inverted vector. -/
theorem norm_inversion_zero_one (x : E) : ‖EuclideanGeometry.inversion 0 1 x‖ = ‖x‖⁻¹ := by
  have h := EuclideanGeometry.dist_inversion_center (0 : E) x 1
  simpa using h

/-- The inversion as a multiple of the vector. -/
theorem inversion_zero_one_eq_smul (x : E) :
    EuclideanGeometry.inversion 0 1 x = (‖x‖⁻¹) ^ 2 • x := by
  simp [EuclideanGeometry.inversion_def]

/-- The inversion in the unit sphere is an open embedding of the punctured space. -/
theorem isOpenEmbedding_inversion_zero_one :
    IsOpenEmbedding (({0}ᶜ : Set E).domRestrict (EuclideanGeometry.inversion 0 1)) := by
  let e : OpenPartialHomeomorph E E :=
    { toFun := EuclideanGeometry.inversion 0 1
      invFun := EuclideanGeometry.inversion 0 1
      source := {0}ᶜ
      target := {0}ᶜ
      map_source' := fun _ => inversion_zero_one_ne_zero
      map_target' := fun _ => inversion_zero_one_ne_zero
      left_inv' := fun x _ => EuclideanGeometry.inversion_inversion _ one_ne_zero x
      right_inv' := fun x _ => EuclideanGeometry.inversion_inversion _ one_ne_zero x
      open_source := isOpen_compl_singleton
      open_target := isOpen_compl_singleton
      continuousOn_toFun := continuousOn_const.inversion continuousOn_const continuousOn_id
        fun x hx => hx
      continuousOn_invFun := continuousOn_const.inversion continuousOn_const continuousOn_id
        fun x hx => hx }
  exact e.isOpenEmbedding_restrict

end Inversion

variable {n : ℕ}

/-- A chart of a manifold lies in the interior. -/
theorem mem_manifoldInterior_of_chart {M : Type*} [TopologicalSpace M]
    {κ : EuclideanSpace ℝ (Fin n) → M} (hκ : IsOpenEmbedding κ) (x : EuclideanSpace ℝ (Fin n)) :
    κ x ∈ manifoldInterior n M := fun {_} h =>
  notMem_boundary_of_mem_source (hκ.toOpenPartialHomeomorph κ).symm (by simp) h

/-- The clauses of a connected sum `A # B = P`, for given charts and maps. -/
structure IsSumBy {A B P : OrientedManifold.{u} n} (i₁ : EuclideanSpace ℝ (Fin n) → A.carrier)
    (i₂ : EuclideanSpace ℝ (Fin n) → B.carrier) (j₁ : A.carrier → P.carrier)
    (j₂ : B.carrier → P.carrier) : Prop where
  /-- The chart of the first summand. -/
  chart₁ : IsOpenEmbedding i₁
  /-- The chart of the second summand. -/
  chart₂ : IsOpenEmbedding i₂
  /-- The punctured first summand is embedded in the sum. -/
  piece₁ : IsOpenEmbedding (({i₁ 0}ᶜ : Set A.carrier).domRestrict j₁)
  /-- The punctured second summand is embedded in the sum. -/
  piece₂ : IsOpenEmbedding (({i₂ 0}ᶜ : Set B.carrier).domRestrict j₂)
  /-- The first summand keeps its orientation. -/
  preserves₁ : A.orientation.PreservesOn P.orientation j₁ {i₁ 0}ᶜ
  /-- The second summand keeps its orientation. -/
  preserves₂ : B.orientation.PreservesOn P.orientation j₂ {i₂ 0}ᶜ
  /-- The two pieces cover the sum. -/
  cover : j₁ '' {i₁ 0}ᶜ ∪ j₂ '' {i₂ 0}ᶜ = univ
  /-- The two pieces meet in the punctured chart. -/
  meet : j₁ '' {i₁ 0}ᶜ ∩ j₂ '' {i₂ 0}ᶜ = j₁ '' (i₁ '' {0}ᶜ)
  /-- The punctured charts are matched by the inversion. -/
  glue : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
    j₁ (i₁ x) = j₂ (i₂ (EuclideanGeometry.inversion 0 1 x))

variable {A B P : OrientedManifold.{u} n} {i₁ : EuclideanSpace ℝ (Fin n) → A.carrier}
  {i₂ : EuclideanSpace ℝ (Fin n) → B.carrier} {j₁ : A.carrier → P.carrier}
  {j₂ : B.carrier → P.carrier}

/-- A connected sum has charts and maps with the clauses. -/
theorem IsConnectedSum.exists_isSumBy (h : IsConnectedSum A B P) :
    ∃ (i₁ : EuclideanSpace ℝ (Fin n) → A.carrier) (i₂ : EuclideanSpace ℝ (Fin n) → B.carrier)
      (j₁ : A.carrier → P.carrier) (j₂ : B.carrier → P.carrier), IsSumBy i₁ i₂ j₁ j₂ :=
  let ⟨i₁, i₂, j₁, j₂, a, b, c, d, e, f, g, h, k⟩ := h
  ⟨i₁, i₂, j₁, j₂, ⟨a, b, c, d, e, f, g, h, k⟩⟩

/-- A connected sum has points. -/
theorem IsConnectedSum.nonempty (h : IsConnectedSum A B P) : Nonempty P.carrier :=
  let ⟨i₁, _, j₁, _, _⟩ := h
  ⟨j₁ (i₁ 0)⟩

namespace IsSumBy

/-- The clauses give a connected sum. -/
theorem isConnectedSum (h : IsSumBy i₁ i₂ j₁ j₂) : IsConnectedSum A B P :=
  ⟨i₁, i₂, j₁, j₂, h.chart₁, h.chart₂, h.piece₁, h.piece₂, h.preserves₁, h.preserves₂, h.cover,
    h.meet, h.glue⟩

/-- The clauses are symmetric. -/
theorem swap (h : IsSumBy i₁ i₂ j₁ j₂) : IsSumBy i₂ i₁ j₂ j₁ where
  chart₁ := h.chart₂
  chart₂ := h.chart₁
  piece₁ := h.piece₂
  piece₂ := h.piece₁
  preserves₁ := h.preserves₂
  preserves₂ := h.preserves₁
  cover := union_comm _ _ ▸ h.cover
  meet := by
    rw [inter_comm, h.meet]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, inversion_zero_one_ne_zero hx, rfl⟩, (h.glue x hx).symm⟩
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨_, ⟨_, inversion_zero_one_ne_zero hx, rfl⟩, ?_⟩
      rw [h.glue _ (inversion_zero_one_ne_zero hx),
        EuclideanGeometry.inversion_inversion _ one_ne_zero]
  glue x hx := by
    rw [h.glue _ (inversion_zero_one_ne_zero hx),
      EuclideanGeometry.inversion_inversion _ one_ne_zero]

/-- The first map is injective off the centre. -/
theorem injOn₁ (h : IsSumBy i₁ i₂ j₁ j₂) : InjOn j₁ {i₁ 0}ᶜ :=
  injOn_iff_injective.2 h.piece₁.injective

/-- The second map is injective off the centre. -/
theorem injOn₂ (h : IsSumBy i₁ i₂ j₁ j₂) : InjOn j₂ {i₂ 0}ᶜ :=
  h.swap.injOn₁

/-- Points of the two pieces which agree come from the overlap. -/
theorem exists_of_eq (h : IsSumBy i₁ i₂ j₁ j₂) {a : A.carrier} {b : B.carrier} (ha : a ≠ i₁ 0)
    (hb : b ≠ i₂ 0) (hab : j₁ a = j₂ b) :
    ∃ x : EuclideanSpace ℝ (Fin n), x ≠ 0 ∧ a = i₁ x ∧
      b = i₂ (EuclideanGeometry.inversion 0 1 x) := by
  obtain ⟨_, ⟨x, hx, rfl⟩, hxa⟩ := h.meet.subset
    ⟨mem_image_of_mem j₁ ha, hab ▸ mem_image_of_mem j₂ hb⟩
  refine ⟨x, hx, (h.injOn₁ (fun e => hx (h.chart₁.injective e)) ha hxa).symm,
    h.injOn₂ hb (fun e => inversion_zero_one_ne_zero hx (h.chart₂.injective e)) ?_⟩
  rw [← h.glue x hx, hxa, hab]

section Carries

variable [NeZero n]

/-- The preservation of orientations, point by point. -/
theorem carries₁ (h : IsSumBy i₁ i₂ j₁ j₂) {a : A.carrier} (ha : a ≠ i₁ 0)
    (hai : a ∈ manifoldInterior n A.carrier) :
    Carries (localClass A.orientation) (localClass P.orientation) j₁ a :=
  have := A.isTopologicalManifold.t2Space
  (preservesOn_iff A.isTopologicalManifold P.isTopologicalManifold isOpen_compl_singleton
    h.piece₁).1 h.preserves₁ a ha hai

/-- The preservation of orientations by the second map, point by point. -/
theorem carries₂ (h : IsSumBy i₁ i₂ j₁ j₂) {b : B.carrier} (hb : b ≠ i₂ 0)
    (hbi : b ∈ manifoldInterior n B.carrier) :
    Carries (localClass B.orientation) (localClass P.orientation) j₂ b :=
  h.swap.carries₁ hb hbi

end Carries

end IsSumBy

section Connected

/-- From dimension two on, a chart keeps the complement of its centre connected. -/
theorem isPreconnected_compl_centre (hn : 1 < n) {X : Type*} [TopologicalSpace X] [T1Space X]
    [PreconnectedSpace X] {i : EuclideanSpace ℝ (Fin n) → X} (hi : IsOpenEmbedding i) :
    IsPreconnected ({i 0}ᶜ : Set X) := by
  have hP : IsPreconnected (i '' {0}ᶜ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; exact_mod_cast hn)
        0).isPreconnected.image _ hi.continuous.continuousOn
  have hsub : i '' {0}ᶜ ⊆ ({i 0}ᶜ : Set X) := fun _ ⟨x, hx, hxe⟩ h =>
    hx (hi.injective (hxe.trans h))
  have hO : IsOpen ({i 0}ᶜ : Set X) := isOpen_compl_singleton
  refine isPreconnected_iff_subset_of_disjoint.2 fun u v hu hv huv hd => ?_
  -- the part of the cover which contains the punctured chart
  have main : ∀ u v : Set X, IsOpen u → IsOpen v → {i 0}ᶜ ⊆ u ∪ v → {i 0}ᶜ ∩ (u ∩ v) = ∅ →
      i '' {0}ᶜ ⊆ u → {i 0}ᶜ ⊆ u := by
    intro u v hu hv huv hd hPu
    have hd' : Disjoint ((u ∩ {i 0}ᶜ) ∪ range i) (v ∩ {i 0}ᶜ) := by
      refine disjoint_left.2 ?_
      rintro y (⟨hyu, hy⟩ | ⟨x, rfl⟩) ⟨hyv, hy'⟩
      · exact (eq_empty_iff_forall_notMem.1 hd) y ⟨hy, hyu, hyv⟩
      · exact (eq_empty_iff_forall_notMem.1 hd) (i x)
          ⟨hy', hPu ⟨x, fun e => hy' (by rw [show x = 0 from e]; rfl), rfl⟩, hyv⟩
    have hall : univ ⊆ ((u ∩ {i 0}ᶜ) ∪ range i) ∪ (v ∩ {i 0}ᶜ) := fun y _ => by
      by_cases hy : y = i 0
      · exact .inl (.inr ⟨0, hy.symm⟩)
      · rcases huv hy with h | h
        exacts [.inl (.inl ⟨h, hy⟩), .inr ⟨h, hy⟩]
    rcases isPreconnected_univ.subset_or_subset ((hu.inter hO).union hi.isOpen_range)
      (hv.inter hO) hd' hall with h | h
    · intro y hy
      rcases h (mem_univ y) with h' | ⟨x, rfl⟩
      · exact h'.1
      · exact hPu ⟨x, fun e => hy (by rw [show x = 0 from e]; rfl), rfl⟩
    · exact absurd (h (mem_univ (i 0))).2 fun e => e rfl
  rcases isPreconnected_iff_subset_of_disjoint.1 hP u v hu hv (hsub.trans huv)
    (subset_eq_empty (inter_subset_inter_left _ hsub) hd) with h | h
  · exact .inl (main u v hu hv huv hd h)
  · exact .inr (main v u hv hu (union_comm u v ▸ huv) (inter_comm u v ▸ hd) h)

/-- **From dimension two on, a sum of connected manifolds is connected.** -/
theorem IsSumBy.connectedSpace (hn : 1 < n) (h : IsSumBy i₁ i₂ j₁ j₂) [ConnectedSpace A.carrier]
    [ConnectedSpace B.carrier] : ConnectedSpace P.carrier := by
  have := A.isTopologicalManifold.t2Space
  have := B.isTopologicalManifold.t2Space
  have : NeZero n := ⟨by omega⟩
  have hx : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin n)) ≠ 0 := by simp
  have h₁ : IsPreconnected (j₁ '' {i₁ 0}ᶜ) := (isPreconnected_compl_centre hn h.chart₁).image _
    (continuousOn_iff_continuous_domRestrict.2 h.piece₁.continuous)
  have h₂ : IsPreconnected (j₂ '' {i₂ 0}ᶜ) := (isPreconnected_compl_centre hn h.chart₂).image _
    (continuousOn_iff_continuous_domRestrict.2 h.piece₂.continuous)
  have hm := h.meet.symm.subset ⟨_, ⟨_, hx, rfl⟩, rfl⟩
  exact { toPreconnectedSpace := ⟨h.cover ▸ h₁.union _ hm.1 hm.2 h₂⟩, toNonempty := ⟨j₁ (i₁ 0)⟩ }

end Connected

end TopManifold
