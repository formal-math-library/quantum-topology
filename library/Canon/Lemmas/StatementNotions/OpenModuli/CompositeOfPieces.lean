/-
Families of surfaces on a surface that is covered by two others.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.ClosedEnds
import Canon.Lemmas.StatementNotions.OpenModuli.ComplexDescent
import Canon.Lemmas.StatementNotions.OpenModuli.Composites

/-!
# Gluing families of surfaces from pieces

A surface that is covered by the members of two families of surfaces, which overlap exactly in the
collars that are to be glued, carries the family glued from them.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.exists_isComposite_of_pieces`
-/

open Set Filter Topology Function Manifold TopologicalSpace
open scoped Manifold ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli

/-- A function on the boundary of a surface is constant near the image of a point if its pullback
is. -/
theorem eventually_label_eq {M W L : Type*} [TopologicalSpace M] [TopologicalSpace W] {f : M → W}
    (hf : IsOpenEmbedding f) {A : Set M} {B : Set W} (hAB : ∀ x, f x ∈ B → x ∈ A) {g : A → L}
    (hg : IsLocallyConstant g) {l : B → L} (h : ∀ (x : A) (w : B), f x = w → l w = g x) {x : M}
    (hx : f x ∈ B) : ∀ᶠ w in 𝓝 (⟨f x, hx⟩ : B), l w = l ⟨f x, hx⟩ := by
  obtain ⟨U, hU, hxU, hgU⟩ := hg.exists_open ⟨x, hAB x hx⟩
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
  filter_upwards [((hf.isOpenMap V hV).preimage continuous_subtype_val).mem_nhds
    (x := (⟨f x, hx⟩ : B)) (mem_image_of_mem f hxU)] with w ⟨x', hx', e⟩
  have hx'A : x' ∈ A := hAB x' (e ▸ w.2)
  rw [h ⟨x', hx'A⟩ w e, h ⟨x, hAB x hx⟩ ⟨f x, hx⟩ rfl]
  exact hgU ⟨x', hx'A⟩ hx'

/-- What runs out of a piece of a space runs out of the space, if it stays in a closed part. -/
theorem tendsto_cocompact_of_pieces {A B W Q : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace W] {f : A → W} {g : B → W} (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
    (hfg : ∀ w, w ∈ range f ∨ w ∈ range g) {C : Set A} (hC : IsClosed C)
    (hC' : IsClosed (g ⁻¹' (f '' C))) {l : Filter Q} {c : Q → A} (hc : Tendsto c l (cocompact A))
    (hcC : ∀ᶠ z in l, c z ∈ C) : Tendsto (fun z => f (c z)) l (cocompact W) := by
  have hcl : IsClosed (f '' C) := by
    have h : (f '' C)ᶜ = f '' Cᶜ ∪ g '' (g ⁻¹' (f '' C))ᶜ := by
      ext w
      constructor
      · intro hw
        rcases hfg w with ⟨a, rfl⟩ | ⟨b, rfl⟩
        · exact .inl ⟨a, fun ha => hw ⟨a, ha, rfl⟩, rfl⟩
        · exact .inr ⟨b, hw, rfl⟩
      · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
        · rintro ⟨a', ha', e⟩
          exact ha (hf.injective e ▸ ha')
        · exact hb
    rw [← isOpen_compl_iff, h]
    exact (hf.isOpenMap _ hC.isOpen_compl).union (hg.isOpenMap _ hC'.isOpen_compl)
  refine (hasBasis_cocompact.tendsto_right_iff).2 fun K hK => ?_
  have h1 : IsCompact (f ⁻¹' (K ∩ f '' C)) :=
    (hf.isInducing.isCompact_preimage_iff (inter_subset_right.trans (image_subset_range _ _))).2
      (hK.inter_right hcl)
  filter_upwards [hc.eventually h1.compl_mem_cocompact, hcC] with z hz hz' hK
  exact hz ⟨hK, mem_image_of_mem f hz'⟩

namespace SurfaceFamily

variable {L : Type u} {α β γ : OpenClosedBoundary L} {n : ℕ} {X : SurfaceFamily α β n}
  {Y : SurfaceFamily β γ n} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace 2) W] [IsManifold (𝓡∂ 2) ∞ W] [T2Space W]
  {i : ExtendedSimplex n → X.carrier → W} {j : ExtendedSimplex n → Y.carrier → W}

omit [T2Space W] in
/-- A surface covered by the members of two families that overlap in their collars carries the
complex structures of both. -/
theorem exists_isComplexFamily_of_pieces (hi : IsEmbeddingFamily i) (hj : IsEmbeddingFamily j)
    (hij : ∀ b w, w ∈ range (i b) ∨ w ∈ range (j b))
    (h : ∀ b x y, i b x = j b y ↔ ∃ k z, X.outgoing k b z = x ∧ Y.incoming k b z = y) :
    ∃ T : ExtendedSimplex n → ∀ x : W, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x,
      IsComplexFamily T ∧
      (∀ b x v, mfderiv (𝓡∂ 2) (𝓡∂ 2) (i b) x (X.J b x v) =
        T b (i b x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) (i b) x v)) ∧
      ∀ b y v, mfderiv (𝓡∂ 2) (𝓡∂ 2) (j b) y (Y.J b y v) =
        T b (j b y) (mfderiv (𝓡∂ 2) (𝓡∂ 2) (j b) y v) := by
  refine X.isComplexFamily.exists_desc hi hj hij Y.isComplexFamily fun b x y hxy v w hvw => ?_
  obtain ⟨k, z, rfl, rfl⟩ := (h b x y).1 hxy
  have hc := X.isCollar_outgoing k
  have hd := Y.isCollar_incoming k
  have hcd : i b ∘ X.outgoing k b = j b ∘ Y.incoming k b :=
    funext fun z => (h b _ _).2 ⟨k, z, rfl, rfl⟩
  have h1 := mfderiv_comp z (hi.mdifferentiableAt b _) (hc.isEmbeddingFamily.mdifferentiableAt b z)
  have h2 := mfderiv_comp z (hj.mdifferentiableAt b _) (hd.isEmbeddingFamily.mdifferentiableAt b z)
  have h3 : ∀ u : Plane, (mfderiv (𝓡∂ 2) (𝓡∂ 2) (i b) (X.outgoing k b z)
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) (X.outgoing k b) z u) : Plane) =
      mfderiv (𝓡∂ 2) (𝓡∂ 2) (j b) (Y.incoming k b z)
        (mfderiv (𝓡∂ 2) (𝓡∂ 2) (Y.incoming k b) z u) := fun u => by
    have h4 : (mfderiv (𝓡∂ 2) (𝓡∂ 2) (i b ∘ X.outgoing k b) z u : Plane) =
        mfderiv (𝓡∂ 2) (𝓡∂ 2) (j b ∘ Y.incoming k b) z u := by rw [hcd]
    exact ((DFunLike.congr_fun h1 u).symm.trans h4).trans (DFunLike.congr_fun h2 u)
  obtain ⟨u, rfl⟩ := hc.isEmbeddingFamily.surjective_mfderiv b z v
  obtain rfl := (hj.isInvertible_mfderiv b _).injective (hvw.symm.trans (h3 u))
  exact ((congrArg (mfderiv (𝓡∂ 2) (𝓡∂ 2) (i b) (X.outgoing k b z))
    (hc.holomorphic b z u)).symm.trans (h3 (planeI u))).trans
      (congrArg (mfderiv (𝓡∂ 2) (𝓡∂ 2) (j b) (Y.incoming k b z)) (hd.holomorphic b z u))

omit [IsManifold (𝓡∂ 2) ∞ W] [T2Space W] in
/-- A surface covered by the members of two families that overlap in their collars carries the
labels of both. -/
theorem exists_label_of_pieces (hi : IsEmbeddingFamily i) (hj : IsEmbeddingFamily j)
    (hij : ∀ b w, w ∈ range (i b) ∨ w ∈ range (j b))
    (h : ∀ b x y, i b x = j b y ↔ ∃ k z, X.outgoing k b z = x ∧ Y.incoming k b z = y) :
    ∃ l : (𝓡∂ 2).boundary W → L, IsLocallyConstant l ∧
      (∀ b (x : (𝓡∂ 2).boundary X.carrier) (w : (𝓡∂ 2).boundary W), i b x = w →
        l w = X.label x) ∧
      ∀ b (y : (𝓡∂ 2).boundary Y.carrier) (w : (𝓡∂ 2).boundary W), j b y = w →
        l w = Y.label y := by
  have b₀ : ExtendedSimplex n := Classical.arbitrary _
  have key : ∀ w : (𝓡∂ 2).boundary W, ∃ l : L,
      (∀ x : (𝓡∂ 2).boundary X.carrier, i b₀ x = w → X.label x = l) ∧
      ∀ y : (𝓡∂ 2).boundary Y.carrier, j b₀ y = w → Y.label y = l := by
    have h1 : ∀ (x : (𝓡∂ 2).boundary X.carrier) (y : (𝓡∂ 2).boundary Y.carrier),
        i b₀ x = j b₀ y → X.label x = Y.label y := fun x y hxy => by
      obtain ⟨k, z, hx, hy⟩ := (h b₀ x y).1 hxy
      rw [X.label_outgoing k b₀ z x hx.symm, Y.label_incoming k b₀ z y hy.symm]
    rintro ⟨w, hw⟩
    rcases hij b₀ w with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨X.label ⟨x, (hi.mem_boundary_iff b₀).1 hw⟩,
        fun x' hx => congrArg X.label (Subtype.ext (hi.injective b₀ hx)),
        fun y hy => (h1 ⟨x, _⟩ y hy.symm).symm⟩
    · exact ⟨Y.label ⟨y, (hj.mem_boundary_iff b₀).1 hw⟩, fun x hx => h1 x ⟨y, _⟩ hx,
        fun y' hy => congrArg Y.label (Subtype.ext (hj.injective b₀ hy))⟩
  choose l hli hlj using key
  have hi' : ∀ b x, i b x ∈ (𝓡∂ 2).boundary W → x ∈ (𝓡∂ 2).boundary X.carrier := fun b x =>
    (hi.mem_boundary_iff b).1
  have hj' : ∀ b x, j b x ∈ (𝓡∂ 2).boundary W → x ∈ (𝓡∂ 2).boundary Y.carrier := fun b x =>
    (hj.mem_boundary_iff b).1
  have hl : IsLocallyConstant l := by
    refine IsLocallyConstant.iff_eventually_eq _ |>.2 ?_
    rintro ⟨w, hw⟩
    rcases hij b₀ w with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact eventually_label_eq (hi.isOpenEmbedding b₀) (hi' b₀) X.isLocallyConstant_label
        (fun x w h => (hli w x h).symm) hw
    · exact eventually_label_eq (hj.isOpenEmbedding b₀) (hj' b₀) Y.isLocallyConstant_label
        (fun x w h => (hlj w x h).symm) hw
  refine ⟨l, hl, fun b x w hw => ?_, fun b y w hw => ?_⟩
  · have hb : ∀ b, i b x ∈ (𝓡∂ 2).boundary W := fun b => (hi.mem_boundary_iff b).2 x.2
    have hc : Continuous fun b => (⟨i b x, hb b⟩ : (𝓡∂ 2).boundary W) :=
      (hi.contMDiff_uncurry.continuous.comp (Continuous.prodMk_left x.1)).subtype_mk hb
    exact (congrArg l (Subtype.ext hw.symm)).trans
      (((hl.comp_continuous hc).apply_eq_of_preconnectedSpace b b₀).trans
        (hli ⟨i b₀ x, hb b₀⟩ x rfl).symm)
  · have hb : ∀ b, j b y ∈ (𝓡∂ 2).boundary W := fun b => (hj.mem_boundary_iff b).2 y.2
    have hc : Continuous fun b => (⟨j b y, hb b⟩ : (𝓡∂ 2).boundary W) :=
      (hj.contMDiff_uncurry.continuous.comp (Continuous.prodMk_left y.1)).subtype_mk hb
    exact (congrArg l (Subtype.ext hw.symm)).trans
      (((hl.comp_continuous hc).apply_eq_of_preconnectedSpace b b₀).trans
        (hlj ⟨j b₀ y, hb b₀⟩ y rfl).symm)

omit [IsManifold (𝓡∂ 2) ∞ W] [T2Space W] in
/-- The incoming collars of the first piece run out of the surface. -/
theorem tendsto_incoming_of_pieces (hi : IsEmbeddingFamily i) (hj : IsEmbeddingFamily j)
    (hij : ∀ b w, w ∈ range (i b) ∨ w ∈ range (j b))
    (h : ∀ b x y, i b x = j b y ↔ ∃ k z, X.outgoing k b z = x ∧ Y.incoming k b z = y)
    (k : Fin α.numOpen) (b : ExtendedSimplex n) :
    Tendsto (fun z => i b (X.incoming k b z)) (comap radius (𝓝[>] 1)) (cocompact W) := by
  have ho : ∀ m, IsOpenEmbedding (X.outgoing m b) := fun m =>
    (X.isCollar_outgoing m).isEmbeddingFamily.isOpenEmbedding b
  refine tendsto_cocompact_of_pieces (hi.isOpenEmbedding b) (hj.isOpenEmbedding b) (hij b)
    (C := (⋃ m, X.outgoing m b '' {z | 2 < radius z})ᶜ) ?_ ?_ (X.tendsto_incoming k b) ?_
  · exact (isOpen_iUnion fun m => (ho m).isOpenMap _
      (isOpen_lt continuous_const continuous_radius)).isClosed_compl
  · have hcl : IsClosed (⋃ m, {y | ∃ z ∈ {z | radius z ≤ 2}, Y.incoming m b z = y}) :=
      isClosed_iUnion_of_finite fun m => (Y.isClosed_incoming m (by norm_num)).preimage
        (Continuous.prodMk_right b)
    convert hcl using 1
    ext y
    simp only [mem_preimage, mem_image, mem_compl_iff, mem_iUnion, not_exists, not_and]
    constructor
    · rintro ⟨x, hx, e⟩
      obtain ⟨m, z, rfl, rfl⟩ := (h b x y).1 e
      exact ⟨m, z, show radius z ≤ 2 from not_lt.1 fun hz => hx m z hz rfl, rfl⟩
    · rintro ⟨m, z, hz, rfl⟩
      refine ⟨X.outgoing m b z, fun m' z' hz' e => ?_, (h b _ _).2 ⟨m, z, rfl, rfl⟩⟩
      obtain rfl : m' = m := by_contra fun hm => X.outgoing_ne m' m hm b _ _ e
      obtain rfl := (ho m').injective e
      exact (show radius z' ≤ 2 from hz).not_gt hz'
  · refine ⟨_, Ioo_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num), fun z hz hx => ?_⟩
    obtain ⟨m, u, hu, e⟩ := mem_iUnion.1 hx
    exact absurd (X.radius_le_radius k m b z u e.symm) (not_le.2 (hz.2.trans hu))

omit [IsManifold (𝓡∂ 2) ∞ W] [T2Space W] in
/-- The outgoing collars of the second piece run out of the surface. -/
theorem tendsto_outgoing_of_pieces (hi : IsEmbeddingFamily i) (hj : IsEmbeddingFamily j)
    (hij : ∀ b w, w ∈ range (i b) ∨ w ∈ range (j b))
    (h : ∀ b x y, i b x = j b y ↔ ∃ k z, X.outgoing k b z = x ∧ Y.incoming k b z = y)
    (k : Fin γ.numOpen) (b : ExtendedSimplex n) :
    Tendsto (fun z => j b (Y.outgoing k b z)) (comap radius (𝓝[<] 8)) (cocompact W) := by
  have ho : ∀ m, IsOpenEmbedding (Y.incoming m b) := fun m =>
    (Y.isCollar_incoming m).isEmbeddingFamily.isOpenEmbedding b
  refine tendsto_cocompact_of_pieces (hj.isOpenEmbedding b) (hi.isOpenEmbedding b)
    (fun w => (hij b w).symm) (C := (⋃ m, Y.incoming m b '' {z | radius z < 4})ᶜ) ?_ ?_
    (Y.tendsto_outgoing k b) ?_
  · exact (isOpen_iUnion fun m => (ho m).isOpenMap _
      (isOpen_lt continuous_radius continuous_const)).isClosed_compl
  · have hcl : IsClosed (⋃ m, {x | ∃ z ∈ {z | 4 ≤ radius z}, X.outgoing m b z = x}) :=
      isClosed_iUnion_of_finite fun m => (X.isClosed_outgoing m (by norm_num)).preimage
        (Continuous.prodMk_right b)
    convert hcl using 1
    ext x
    simp only [mem_preimage, mem_image, mem_compl_iff, mem_iUnion, not_exists, not_and]
    constructor
    · rintro ⟨y, hy, e⟩
      obtain ⟨m, z, rfl, rfl⟩ := (h b x y).1 e.symm
      exact ⟨m, z, show 4 ≤ radius z from not_lt.1 fun hz => hy m z hz rfl, rfl⟩
    · rintro ⟨m, z, hz, rfl⟩
      refine ⟨Y.incoming m b z, fun m' z' hz' e => ?_, ((h b _ _).2 ⟨m, z, rfl, rfl⟩).symm⟩
      obtain rfl : m' = m := by_contra fun hm => Y.incoming_ne m' m hm b _ _ e
      obtain rfl := (ho m').injective e
      exact (show 4 ≤ radius z' from hz).not_gt hz'
  · refine ⟨_, Ioo_mem_nhdsLT (show (4 : ℝ) < 8 by norm_num), fun z hz hx => ?_⟩
    obtain ⟨m, u, hu, e⟩ := mem_iUnion.1 hx
    exact absurd (Y.radius_le_radius m k b u z e) (not_le.2 (hu.trans hz.1))

omit [IsManifold (𝓡∂ 2) ∞ W] [T2Space W] in
/-- The surface is compact apart from the free ends of its collars. -/
theorem isCompact_core_of_pieces (hi : IsEmbeddingFamily i) (hj : IsEmbeddingFamily j)
    (hij : ∀ b w, w ∈ range (i b) ∨ w ∈ range (j b))
    (h : ∀ b x y, i b x = j b y ↔ ∃ k z, X.outgoing k b z = x ∧ Y.incoming k b z = y)
    (b : ExtendedSimplex n) :
    IsCompact ((⋃ k, (fun z => i b (X.incoming k b z)) '' {z | radius z < 2}) ∪
      ⋃ k, (fun z => j b (Y.outgoing k b z)) '' {z | 4 < radius z})ᶜ := by
  refine (((X.isCompact_core b).image (hi.isOpenEmbedding b).continuous).union
    ((Y.isCompact_core b).image (hj.isOpenEmbedding b).continuous)).of_isClosed_subset ?_ ?_
  · refine ((isOpen_iUnion fun k => ?_).union (isOpen_iUnion fun k => ?_)).isClosed_compl
    · exact ((hi.isOpenEmbedding b).comp ((X.isCollar_incoming k).isEmbeddingFamily.isOpenEmbedding
        b)).isOpenMap _ (isOpen_lt continuous_radius continuous_const)
    · exact ((hj.isOpenEmbedding b).comp ((Y.isCollar_outgoing k).isEmbeddingFamily.isOpenEmbedding
        b)).isOpenMap _ (isOpen_lt continuous_const continuous_radius)
  · have hX : ∀ x, (∀ k z, radius z < 2 → X.incoming k b z ≠ x) →
        (∀ k z, 4 < radius z → X.outgoing k b z ≠ x) →
        i b x ∈ i b '' ((⋃ k, X.incoming k b '' {z | radius z < 2}) ∪
          ⋃ k, X.outgoing k b '' {z | 4 < radius z})ᶜ := fun x h1 h2 => by
      refine mem_image_of_mem _ ?_
      simp only [mem_compl_iff, mem_union, mem_iUnion, mem_image, not_or, not_exists, not_and]
      exact ⟨h1, h2⟩
    have hY : ∀ y, (∀ k z, radius z < 2 → Y.incoming k b z ≠ y) →
        (∀ k z, 4 < radius z → Y.outgoing k b z ≠ y) →
        j b y ∈ j b '' ((⋃ k, Y.incoming k b '' {z | radius z < 2}) ∪
          ⋃ k, Y.outgoing k b '' {z | 4 < radius z})ᶜ := fun x h1 h2 => by
      refine mem_image_of_mem _ ?_
      simp only [mem_compl_iff, mem_union, mem_iUnion, mem_image, not_or, not_exists, not_and]
      exact ⟨h1, h2⟩
    intro w hw
    simp only [mem_compl_iff, mem_union, mem_iUnion, mem_image, not_or, not_exists, not_and] at hw
    rcases hij b w with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · have h1 : ∀ k z, radius z < 2 → X.incoming k b z ≠ x := fun k z hz e => hw.1 k z hz (e ▸ rfl)
      by_cases h2 : ∀ k z, 4 < radius z → X.outgoing k b z ≠ x
      · exact .inl (hX x h1 h2)
      · push Not at h2
        obtain ⟨k, z, hz, rfl⟩ := h2
        have e := (h b _ _).2 ⟨k, z, rfl, rfl⟩
        rw [e] at hw ⊢
        refine .inr (hY _ (fun m u hu e' => ?_) fun m u hu e' => hw.2 m u hu (e' ▸ rfl))
        obtain rfl : m = k := by_contra fun hm => Y.incoming_ne m k hm b _ _ e'
        obtain rfl := (Y.isCollar_incoming m).isEmbeddingFamily.injective b e'
        linarith
    · have h1 : ∀ k z, 4 < radius z → Y.outgoing k b z ≠ y := fun k z hz e => hw.2 k z hz (e ▸ rfl)
      by_cases h2 : ∀ k z, radius z < 2 → Y.incoming k b z ≠ y
      · exact .inr (hY y h2 h1)
      · push Not at h2
        obtain ⟨k, z, hz, rfl⟩ := h2
        have e := (h b _ _).2 ⟨k, z, rfl, rfl⟩
        rw [← e] at hw ⊢
        refine .inl (hX _ (fun m u hu e' => hw.1 m u hu (e' ▸ rfl)) fun m u hu e' => ?_)
        obtain rfl : m = k := by_contra fun hm => X.outgoing_ne m k hm b _ _ e'
        obtain rfl := (X.isCollar_outgoing m).isEmbeddingFamily.injective b e'
        linarith

/-- A surface covered by the members of two families that overlap in their collars is glued from
them, if the remaining collars are fixed where they run out of the surface. -/
theorem exists_isComposite_of_pieces (hi : IsEmbeddingFamily i) (hj : IsEmbeddingFamily j)
    (hij : ∀ b w, w ∈ range (i b) ∨ w ∈ range (j b))
    (h : ∀ b x y, i b x = j b y ↔ ∃ k z, X.outgoing k b z = x ∧ Y.incoming k b z = y)
    (hin : ∀ k b b' z, radius z < 2 → i b (X.incoming k b z) = i b' (X.incoming k b' z))
    (hout : ∀ k b b' z, 4 < radius z → j b (Y.outgoing k b z) = j b' (Y.outgoing k b' z)) :
    ∃ Z : SurfaceFamily α γ n, Z.carrier = W ∧ ∃ f : W → Z.carrier,
      IsComposite X Y Z (fun b => f ∘ i b) fun b => f ∘ j b := by
  obtain ⟨J, hJ, hJi, hJj⟩ := exists_isComplexFamily_of_pieces hi hj hij h
  obtain ⟨l, hl, hli, hlj⟩ := exists_label_of_pieces hi hj hij h
  let Z : SurfaceFamily α γ n :=
    { numClosed_in := X.numClosed_in
      numClosed_out := Y.numClosed_out
      carrier := W
      J := J
      isComplexFamily := hJ
      incoming := fun k b z => i b (X.incoming k b z)
      isCollar_incoming := fun k => (X.isCollar_incoming k).map hi hJi (hin k)
      tendsto_incoming := tendsto_incoming_of_pieces hi hj hij h
      incoming_ne := fun k k' hk b z z' e => X.incoming_ne k k' hk b z z' (hi.injective b e)
      outgoing := fun k b z => j b (Y.outgoing k b z)
      isCollar_outgoing := fun k => (Y.isCollar_outgoing k).map hj hJj (hout k)
      tendsto_outgoing := tendsto_outgoing_of_pieces hi hj hij h
      outgoing_ne := fun k k' hk b z z' e => Y.outgoing_ne k k' hk b z z' (hj.injective b e)
      radius_le_radius := fun k k' b z w e => by
        obtain ⟨m, u, h1, h2⟩ := (h b _ _).1 e
        exact (Y.radius_le_radius m k' b u w h2).trans (X.radius_le_radius k m b z u h1.symm)
      isCompact_core := isCompact_core_of_pieces hi hj hij h
      nonempty_freeBoundary := fun w => by
        have b : ExtendedSimplex n := Classical.arbitrary _
        rcases hij b w with ⟨x, rfl⟩ | ⟨y, rfl⟩
        · obtain ⟨x', hx, hx'⟩ := X.nonempty_freeBoundary x
          exact ⟨i b x', (hi.isOpenEmbedding b).continuous.image_connectedComponent_subset x
            (mem_image_of_mem _ hx), (hi.mem_boundary_iff b).2 hx'⟩
        · obtain ⟨y', hy, hy'⟩ := Y.nonempty_freeBoundary y
          exact ⟨j b y', (hj.isOpenEmbedding b).continuous.image_connectedComponent_subset y
            (mem_image_of_mem _ hy), (hj.mem_boundary_iff b).2 hy'⟩
      label := l
      isLocallyConstant_label := hl
      label_incoming := fun k b z w hw => by
        have hz := (hi.mem_boundary_iff b).1 (hw ▸ w.2)
        rw [hli b ⟨_, hz⟩ w hw.symm, X.label_incoming k b z ⟨_, hz⟩ rfl]
      label_outgoing := fun k b z w hw => by
        have hz := (hj.mem_boundary_iff b).1 (hw ▸ w.2)
        rw [hlj b ⟨_, hz⟩ w hw.symm, Y.label_outgoing k b z ⟨_, hz⟩ rfl] }
  refine ⟨Z, rfl, id, ⟨⟨⟨hi, fun b x v => ⟨0, 1, one_pos, ?_⟩, fun b x w hw => hli b x w hw⟩,
    fun b x v => hJi b x v⟩, ⟨⟨hj, fun b y v => ⟨0, 1, one_pos, ?_⟩, fun b y w hw => hlj b y w hw⟩,
    fun b y v => hJj b y v⟩, hij, h, fun _ _ _ => rfl, fun _ _ _ => rfl⟩⟩
  · rw [zero_smul, one_smul, zero_add]
    exact hJi b x v
  · rw [zero_smul, one_smul, zero_add]
    exact hJj b y v

end SurfaceFamily

end StatementNotions.OpenModuli

end
