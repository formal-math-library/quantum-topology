/-
The sphere is neutral for connected sums.
-/
import Canon.Lemmas.Checks.TopManifold.BallGluing
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold3.IrreduciblePrime
import Canon.Lemmas.Schoenflies.SphereBall
import Canon.Lemmas.TopManifold.ConnectedSum.Iterated
import Canon.Lemmas.TopManifold.DomainImage
import Canon.Lemmas.Topology.BallGluing

/-!
# The sphere is neutral for connected sums

By the generalized Schoenflies theorem the complement of an open tame ball in a sphere of dimension
at least two is a closed ball.  So a connected sum of a sphere and an oriented manifold `B` is
obtained from `B` by taking out an open ball and putting a closed ball back, and is `B` again.

## Main results

* `TopManifold.exists_closedBall_eq_compl`: complements of balls in spheres.
* `TopManifold.IsConnectedSum.homeomorphic_of_sphere`: a connected sum of a sphere and `B` is `B`.
* `TopManifold.isIteratedConnectedSum_append_iff`: the brackets of iterated sums, for empty lists
  too.
-/

open FiniteTypeFoundations.LocalDegree Set Filter Topology Metric Function Manifold

noncomputable section

universe u

namespace TopManifold

variable {n : ℕ}

/-- **Complements of balls in spheres.**  In a sphere of dimension at least two the complement of
an open tame ball is a closed ball with the same boundary sphere. -/
theorem exists_closedBall_eq_compl (hn : 1 < n) {X : Type*} [TopologicalSpace X]
    (e : X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) {i : EuclideanSpace ℝ (Fin n) → X}
    (hi : IsOpenEmbedding i) :
    ∃ φ : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → X, IsEmbedding φ ∧
      range φ = (i '' ball 0 1)ᶜ ∧
      ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, ‖x.1‖ = 1 → φ x = i x := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast hn
  have : T2Space X := e.symm.t2Space
  have : PreconnectedSpace X := by
    have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
      isConnected_iff_connectedSpace.1 (isConnected_sphere (by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
        exact_mod_cast (by omega : 1 < n + 1)) 0 zero_le_one)
    exact (e.symm.surjective.connectedSpace e.symm.continuous).toPreconnectedSpace
  -- the sphere of the chart with its radial collar
  obtain ⟨r, hr, hrt, -⟩ :=
    Manifold3.RoundSphere.exists_isOpenEmbedding_radial (EuclideanSpace ℝ (Fin n))
  have hc : IsOpenEmbedding (e ∘ i ∘ r) := e.isOpenEmbedding.comp (hi.comp hr)
  have hr0 : ∀ s : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (e ∘ i ∘ r) (s, 0) = e (i s) :=
    fun s => by simp [hrt]
  obtain ⟨f, hf, hfS, hfK⟩ := Schoenflies.exists_ball_sphere_disjoint hn hc
    (K := e '' (i '' ball 0 1)) (((convex_ball _ _).isPreconnected.image _
      hi.continuous.continuousOn).image _ e.continuous.continuousOn)
    (((nonempty_ball.2 one_pos).image i).image e) (by
      refine disjoint_left.2 ?_
      rintro _ ⟨s, rfl⟩ ⟨_, ⟨x, hx, rfl⟩, hxs⟩
      rw [hi.injective (e.injective (hxs.trans (hr0 s)))] at hx
      exact (mem_ball_zero_iff.1 hx).ne (mem_sphere_zero_iff_norm.1 s.2))
  let φ : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → X := e.symm ∘ f
  have hφ : IsEmbedding φ := e.symm.isEmbedding.comp hf
  have hφS : φ '' {x | ‖x.1‖ = 1} = i '' sphere 0 1 := by
    rw [image_comp, hfS, ← range_comp]
    ext x
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨s, s.2, by rw [comp_apply, hr0, e.symm_apply_apply]⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨⟨s, hs⟩, by rw [comp_apply, hr0, e.symm_apply_apply]⟩
  have hφB : ∀ x, φ x ∉ i '' ball 0 1 := fun x hx => disjoint_left.1 hfK (mem_range_self x)
    ⟨_, hx, e.apply_symm_apply _⟩
  have hφn : ∀ x, φ x ∈ i '' sphere 0 1 → ‖x.1‖ = 1 := fun x hx => by
    obtain ⟨y, hy, hyx⟩ := hφS.ge hx
    rwa [← hφ.injective hyx]
  have hφo : IsOpen (φ '' {x | ‖x.1‖ < 1}) := by
    let g : ball (0 : EuclideanSpace ℝ (Fin n)) 1 → X := fun x => φ ⟨x, ball_subset_closedBall x.2⟩
    have hg : IsOpenMap (e ∘ g) := by
      refine isOpenMap_of_injective_of_euclidean_charts (n := n) (fun x => ?_)
        (fun y => ⟨chartAt _ y, mem_chart_source _ y⟩)
        (e.continuous.comp (hφ.continuous.comp (continuous_subtype_val.subtype_mk _)))
        (e.injective.comp (hφ.injective.comp fun a b h => Subtype.ext (Subtype.mk_eq_mk.1 h)))
      have : Nonempty (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := ⟨x⟩
      exact ⟨isOpen_ball.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _, mem_univ x⟩
    have hr : φ '' {x | ‖x.1‖ < 1} = range g := by
      ext y
      exact ⟨fun ⟨x, hx, hy⟩ => ⟨⟨x, mem_ball_zero_iff.2 hx⟩, hy⟩,
        fun ⟨x, hy⟩ => ⟨⟨x, _⟩, mem_ball_zero_iff.1 x.2, hy⟩⟩
    rw [hr, ← e.isOpen_image, ← range_comp]
    exact hg.isOpen_range
  have hφr : range φ = (i '' ball 0 1)ᶜ := by
    refine Subset.antisymm (range_subset_iff.2 hφB) fun y hy => ?_
    by_cases hyS : y ∈ i '' sphere 0 1
    · exact image_subset_range _ _ (hφS.ge hyS)
    have hyV : y ∈ (i '' closedBall 0 1)ᶜ := by
      rintro ⟨x, hx, rfl⟩
      rcases (mem_closedBall_zero_iff.1 hx).lt_or_eq with h | h
      exacts [hy ⟨x, mem_ball_zero_iff.2 h, rfl⟩, hyS ⟨x, mem_sphere_zero_iff_norm.2 h, rfl⟩]
    have hcl : IsClosed (range φ) := (isCompact_range hφ.continuous).isClosed
    have hsub := (Manifold3.isPreconnected_compl_image_closedBall hrank hi).subset_or_subset
      hφo hcl.isOpen_compl (disjoint_compl_right.mono_left (image_subset_range _ _)) fun z hz => by
        by_cases h : z ∈ range φ
        · obtain ⟨x, rfl⟩ := h
          refine .inl ⟨x, lt_of_le_of_ne (mem_closedBall_zero_iff.1 x.2) fun hx => ?_, rfl⟩
          obtain ⟨s, hs, hsx⟩ := hφS.le ⟨x, hx, rfl⟩
          exact hz ⟨s, sphere_subset_closedBall hs, hsx⟩
        · exact .inr h
    refine image_subset_range _ _ (hsub.resolve_right (fun h => ?_) hyV)
    refine h (a := φ ⟨0, by simp⟩) ?_ (mem_range_self _)
    rintro ⟨x, hx, hx0⟩
    rcases (mem_closedBall_zero_iff.1 hx).lt_or_eq with h | h
    · exact hφB _ ⟨x, mem_ball_zero_iff.2 h, hx0⟩
    · have := hφn _ ⟨x, mem_sphere_zero_iff_norm.2 h, hx0⟩
      simp at this
  -- the two parametrisations of the boundary sphere
  have hψ : IsEmbedding fun x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 => i x :=
    hi.isEmbedding.comp IsEmbedding.subtypeVal
  have h₁ : ∀ x : range fun x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 => i x,
      (x : X) ∈ range φ ↔ ‖(hψ.toHomeomorph.symm x).1‖ = 1 := by
    rintro ⟨_, x, rfl⟩
    rw [hψ.toHomeomorph_symm_apply, hφr]
    refine ⟨fun h => (mem_closedBall_zero_iff.1 x.2).antisymm (not_lt.1 fun hx =>
      h ⟨x, mem_ball_zero_iff.2 hx, rfl⟩), ?_⟩
    rintro hx ⟨y, hy, hyx⟩
    rw [hi.injective hyx] at hy
    exact (mem_ball_zero_iff.1 hy).ne hx
  have h₂ : ∀ x : range φ, (x : X) ∈ (range fun x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 =>
      i x) ↔ ‖(hφ.toHomeomorph.symm x).1‖ = 1 := by
    rintro ⟨_, x, rfl⟩
    rw [hφ.toHomeomorph_symm_apply]
    constructor
    · rintro ⟨y, hy⟩
      refine hφn x ⟨y, ?_, hy⟩
      refine mem_sphere_zero_iff_norm.2 ((mem_closedBall_zero_iff.1 y.2).antisymm
        (not_lt.1 fun h => hφB x ⟨y, mem_ball_zero_iff.2 h, hy⟩))
    · intro hx
      obtain ⟨y, hy, hyx⟩ := hφS.le ⟨x, hx, rfl⟩
      exact ⟨⟨y, sphere_subset_closedBall hy⟩, hyx⟩
  obtain ⟨τ, hτ⟩ := exists_homeomorph_sphere_transition _ h₁ _ h₂
  refine ⟨φ ∘ Homeomorph.radialExtensionClosedBall τ, hφ.comp (Homeomorph.isEmbedding _), ?_,
    fun x hx => ?_⟩
  · rw [(Homeomorph.surjective _).range_comp, hφr]
  · let u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := ⟨x, mem_sphere_zero_iff_norm.2 hx⟩
    have hx₁ : i x ∈ range fun x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 => i x := ⟨x, rfl⟩
    have hx₂ : i x ∈ range φ := (h₁ ⟨i x, hx₁⟩).2 (by rwa [hψ.toHomeomorph_symm_apply])
    have h := hτ (i x) hx₁ hx₂ u (by rw [hψ.toHomeomorph_symm_apply])
    have hT : Homeomorph.radialExtensionClosedBall τ x = hφ.toHomeomorph.symm ⟨i x, hx₂⟩ :=
      Subtype.ext ((Homeomorph.radialExtension_of_mem_sphere τ u).trans h)
    rw [comp_apply, hT]
    exact congrArg Subtype.val (hφ.toHomeomorph.apply_symm_apply ⟨i x, hx₂⟩)

variable {A B P : OrientedManifold.{u} n} {i₁ : EuclideanSpace ℝ (Fin n) → A.carrier}
  {i₂ : EuclideanSpace ℝ (Fin n) → B.carrier} {j₁ : A.carrier → P.carrier}
  {j₂ : B.carrier → P.carrier}

/-- The maps of a connected sum match the pieces. -/
theorem IsSumBy.isMatched (h : IsSumBy i₁ i₂ j₁ j₂) : Checks.BallGluing.IsMatched i₁ i₂ j₁ j₂ :=
  ⟨h.chart₁, h.chart₂, h.piece₁, h.piece₂, h.cover, h.meet, h.glue⟩

/-- **The sphere is neutral.**  From dimension two on, a connected sum of a sphere and `B` is
homeomorphic to `B`, as an oriented manifold. -/
theorem IsConnectedSum.homeomorphic_of_sphere (hn : 1 < n)
    (e : A.carrier ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (h : IsConnectedSum A B P) :
    B.Homeomorphic P := by
  have : NeZero n := ⟨by omega⟩
  have hB := B.isTopologicalManifold
  have hP := P.isTopologicalManifold
  have := A.isTopologicalManifold.t2Space
  have := hB.t2Space
  obtain ⟨i₁, i₂, j₁, j₂, h⟩ := h.exists_isSumBy
  have hm := h.isMatched
  obtain ⟨φ, hφ, hφr, hφS⟩ := exists_closedBall_eq_compl hn e h.chart₁
  have hφm : ∀ x, φ x ∈ (i₁ '' ball 0 1)ᶜ := fun x => hφr ▸ mem_range_self x
  have hglue : ∀ x, ‖x‖ = 1 → j₁ (i₁ x) = j₂ (i₂ x) := fun x hx => by
    rw [h.glue x (norm_pos_iff.1 (hx ▸ one_pos)),
      EuclideanGeometry.inversion_of_mem_sphere (mem_sphere_zero_iff_norm.2 hx)]
  -- the closed ball of the chart and its image
  have hψ : IsEmbedding fun x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 => i₂ x :=
    h.chart₂.isEmbedding.comp IsEmbedding.subtypeVal
  have hχ : IsEmbedding (j₁ ∘ φ) :=
    hm.isClosedEmbedding.isEmbedding.comp (hφ.codRestrict _ hφm)
  have hκ := hm.symm.isClosedEmbedding
  have hκr : range (((i₂ '' ball 0 1)ᶜ : Set B.carrier).domRestrict j₂) =
      j₂ '' (i₂ '' ball 0 1)ᶜ := range_domRestrict _ _
  obtain ⟨F, hF₁, hF₂⟩ := exists_homeomorph_of_closedCover
    (A₁ := range fun x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 => i₂ x)
    (A₂ := (i₂ '' ball 0 1)ᶜ) (B₁ := range (j₁ ∘ φ))
    (B₂ := range (((i₂ '' ball 0 1)ᶜ : Set B.carrier).domRestrict j₂))
    (isCompact_range hψ.continuous).isClosed
    (h.chart₂.isOpenMap _ isOpen_ball).isClosed_compl
    (eq_univ_of_forall fun b => by
      by_cases hb : b ∈ i₂ '' ball 0 1
      · obtain ⟨x, hx, rfl⟩ := hb
        exact .inl ⟨⟨x, ball_subset_closedBall hx⟩, rfl⟩
      · exact .inr hb)
    (by
      rw [range_comp, hφr, ← range_domRestrict]
      exact hm.isClosedEmbedding.isClosed_range)
    hκ.isClosed_range
    (eq_univ_of_forall fun p => by
      rw [range_comp, hφr, hκr]
      by_cases hp : p ∈ j₁ '' (i₁ '' ball 0 1)ᶜ
      · exact .inl hp
      · exact .inr (image_mono (compl_subset_compl.2 (image_mono ball_subset_closedBall))
          (hm.compl_image.subset hp)))
    (hψ.toHomeomorph.symm.trans hχ.toHomeomorph) hκ.isEmbedding.toHomeomorph
    (by
      rintro ⟨_, x, rfl⟩
      rw [Homeomorph.trans_apply, hψ.toHomeomorph_symm_apply, hκr]
      constructor
      · intro hx
        have hx1 : ‖x.1‖ = 1 := (mem_closedBall_zero_iff.1 x.2).antisymm (not_lt.1 fun hx1 =>
          hx ⟨x, mem_ball_zero_iff.2 hx1, rfl⟩)
        exact ⟨i₂ x, hx, by
          rw [← hglue x hx1, ← hφS x hx1]
          rfl⟩
      · rintro ⟨b, hb, hbx⟩ ⟨y, hy, hyx⟩
        obtain ⟨u, hu, hua, -⟩ := hm.exists_sphere (hφm x) hb hbx.symm
        have hxu := hφ.injective
          ((hφS ⟨u, sphere_subset_closedBall hu⟩ (mem_sphere_zero_iff_norm.1 hu)).trans hua)
        rw [h.chart₂.injective hyx, ← hxu] at hy
        exact (mem_ball_zero_iff.1 hy).ne (mem_sphere_zero_iff_norm.1 hu))
    (by
      rintro _ ⟨x, rfl⟩ hx
      rw [Homeomorph.trans_apply, hψ.toHomeomorph_symm_apply]
      have hx1 : ‖x.1‖ = 1 := (mem_closedBall_zero_iff.1 x.2).antisymm (not_lt.1 fun hx1 =>
        hx ⟨x, mem_ball_zero_iff.2 hx1, rfl⟩)
      exact (congrArg j₁ (hφS x hx1)).trans (hglue x hx1))
  -- off the closed ball the homeomorphism is the map of the second summand
  have hcl : IsClosed (i₂ '' closedBall 0 1) :=
    ((isCompact_closedBall _ _).image h.chart₂.continuous).isClosed
  have hemb : IsOpenEmbedding ((univ : Set B.carrier).domRestrict F) :=
    F.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal
  have hout : ∀ b ∉ i₂ '' closedBall 0 1, b ∈ manifoldInterior n B.carrier →
      Carries (localClass B.orientation) (localClass P.orientation) F b := fun b hb hbi =>
    (h.carries₂ (fun e => hb ⟨0, mem_closedBall_self zero_le_one, e.symm⟩) hbi).congr (by
      filter_upwards [hcl.isOpen_compl.mem_nhds hb] with z hz
      exact (hF₂ ⟨z, fun hz' => hz (image_mono ball_subset_closedBall hz')⟩).symm)
  refine ⟨F, (preservesOn_iff hB hP isOpen_univ hemb).2 fun b _ hbi => ?_⟩
  by_cases hb : b ∈ i₂ '' closedBall 0 1
  · obtain ⟨x, -, rfl⟩ := hb
    exact carries_chart_of_forall_notMem hB hP h.chart₂ (isCompact_closedBall 0 1)
      (F.isOpenEmbedding.comp h.chart₂.isOpen_range.isOpenEmbedding_subtypeVal)
      (fun z hz => hout _ (fun ⟨q, hq, hqz⟩ => hz (h.chart₂.injective hqz ▸ hq))
        (mem_manifoldInterior_of_chart h.chart₂ z)) x
  · exact hout b hb hbi

/-- The unit sphere is an oriented manifold. -/
theorem exists_oriented_sphere (n : ℕ) : ∃ S : OrientedManifold.{0} n,
    Nonempty (S.carrier ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have h := (Manifold.isOrientableB_iff_nonempty_orientation (I := 𝓡 n)
    (M := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)).1 (Manifold.isOrientable_sphere n)
  rw [finrank_euclideanSpace_fin] at h
  obtain ⟨o⟩ := h
  exact ⟨⟨_, .of_chartedSpace_euclideanSpace, o⟩, ⟨.refl _⟩⟩

/-- **The sums with a sphere** are the manifolds homeomorphic to the other summand. -/
theorem isConnectedSum_sphere_iff (hn : 1 < n) {S B P : OrientedManifold.{0} n}
    [Nonempty B.carrier] (e : S.carrier ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    IsConnectedSum S B P ↔ B.Homeomorphic P := by
  have : NeZero n := ⟨by omega⟩
  have : Nonempty S.carrier := ⟨e.symm ⟨EuclideanSpace.single 0 1, by simp⟩⟩
  refine ⟨fun h => h.homeomorphic_of_sphere hn e, fun h => ?_⟩
  obtain ⟨Q, hQ⟩ := exists_isConnectedSum S B
  exact hQ.congr_sum ((hQ.homeomorphic_of_sphere hn e).symm.trans h)

/-- The iterated sum of a list `N :: L` is a connected sum of `N` and a sum of `L`, for the empty
list `L` too. -/
theorem isIteratedConnectedSum_cons_iff (hn : 1 < n) {N P : OrientedManifold.{0} n}
    [Nonempty N.carrier] {L : List (OrientedManifold.{0} n)} :
    IsIteratedConnectedSum (N :: L) P ↔
      ∃ K, IsIteratedConnectedSum L K ∧ IsConnectedSum N K P := by
  by_cases hL : L = []
  · subst hL
    constructor
    · intro h
      obtain ⟨S, ⟨e⟩⟩ := exists_oriented_sphere n
      exact ⟨S, ⟨e⟩, ((isConnectedSum_sphere_iff hn e).2 h).symm⟩
    · rintro ⟨K, ⟨e⟩, h⟩
      exact (isConnectedSum_sphere_iff hn e).1 h.symm
  · exact isIteratedConnectedSum_cons hL

/-- **Brackets.**  The sum of a list `L ++ L'` of connected manifolds is a connected sum of a sum of
`L` and a sum of `L'`, for empty lists too. -/
theorem isIteratedConnectedSum_append_iff (hn : 1 < n) {L L' : List (OrientedManifold.{0} n)}
    (hc : ∀ N ∈ L ++ L', ConnectedSpace N.carrier) {P : OrientedManifold.{0} n} :
    IsIteratedConnectedSum (L ++ L') P ↔
      ∃ A B, IsIteratedConnectedSum L A ∧ IsIteratedConnectedSum L' B ∧ IsConnectedSum A B P := by
  have : NeZero n := ⟨by omega⟩
  have key : ∀ {L : List (OrientedManifold.{0} n)}, (∀ N ∈ L, ConnectedSpace N.carrier) →
      ∀ {P : OrientedManifold.{0} n}, IsIteratedConnectedSum L P ↔
        ∃ A B, IsIteratedConnectedSum [] A ∧ IsIteratedConnectedSum L B ∧ IsConnectedSum A B P := by
    intro L hL P
    constructor
    · intro h
      have := h.connectedSpace hn hL
      obtain ⟨S, ⟨e⟩⟩ := exists_oriented_sphere n
      exact ⟨S, P, ⟨e⟩, h, (isConnectedSum_sphere_iff hn e).2 (.refl P)⟩
    · rintro ⟨S, B, ⟨e⟩, hB, h⟩
      exact hB.congr (h.homeomorphic_of_sphere hn e)
  rcases eq_or_ne L [] with rfl | hL
  · exact key hc
  rcases eq_or_ne L' [] with rfl | hL'
  · rw [List.append_nil] at hc ⊢
    refine (key hc).trans ⟨?_, ?_⟩ <;>
    · rintro ⟨A, B, hA, hB, h⟩
      exact ⟨B, A, hB, hA, h.symm⟩
  · exact isIteratedConnectedSum_append hn hL hL' hc

end TopManifold
