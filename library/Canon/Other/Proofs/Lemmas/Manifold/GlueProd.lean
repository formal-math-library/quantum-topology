import Canon.Other.Proofs.Lemmas.Manifold.Collar.Shrink
import Canon.Other.Proofs.Lemmas.Manifold.GlueOrientation

/-!
# Gluing collared faces

Two manifolds with corners `M` and `N` are glued along collars of a face `Y`; two further faces
`A` of `M` and `B` of `N` meet the glued face along `Y₀ ⊆ ∂Y`, where the collars agree after
exchanging the two coordinates. Then `A` glued to `B` is a collared face of `M` glued to `N`: its
collar is the two given collars, shrunk.
-/

open scoped Manifold Topology ContDiff
open Function Set Filter TopologicalSpace Topology Module

noncomputable section

namespace Canon.Manifold

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {J₀ : ModelWithCorners ℝ E₀ H₀}
  {Y₀ : Type*} [TopologicalSpace Y₀] [ChartedSpace H₀ Y₀] [IsManifold J₀ ∞ Y₀]
  {A B : Type*} [TopologicalSpace A] [ChartedSpace (ModelProd H₀ (EuclideanHalfSpace 1)) A]
  [IsManifold (J₀.prod (𝓡∂ 1)) ∞ A] [TopologicalSpace B]
  [ChartedSpace (ModelProd H₀ (EuclideanHalfSpace 1)) B] [IsManifold (J₀.prod (𝓡∂ 1)) ∞ B]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace (ModelProd H₀ (EuclideanHalfSpace 1)) Y]
  [IsManifold (J₀.prod (𝓡∂ 1)) ∞ Y]
  {M N : Type*} [TopologicalSpace M]
  [ChartedSpace (ModelProd (ModelProd H₀ (EuclideanHalfSpace 1)) (EuclideanHalfSpace 1)) M]
  [IsManifold ((J₀.prod (𝓡∂ 1)).prod (𝓡∂ 1)) ∞ M] [TopologicalSpace N]
  [ChartedSpace (ModelProd (ModelProd H₀ (EuclideanHalfSpace 1)) (EuclideanHalfSpace 1)) N]
  [IsManifold ((J₀.prod (𝓡∂ 1)).prod (𝓡∂ 1)) ∞ N]

namespace CollarGluing

/-- Auxiliary data for gluing: collared faces `A` and `B` of two manifolds `M` and `N` glued along
a face `Y`, which meet that face exactly along a collared piece `Y₀ × [0, ∞)` of its boundary: a
collar of the common edge in `Y` and collars of the two faces such that near the corner the collar
of each face and the collar of `Y` are the two orders of the same pair of coordinates. The faces
come with their own gluing along `Y₀`, so that the glued face is `A` glued to `B`. -/
def FaceData (G₀ : CollarGluing J₀ Y₀ A B) (G : CollarGluing (J₀.prod (𝓡∂ 1)) Y M N) :=
  {D : (Y₀ × EuclideanHalfSpace 1 → Y) × (A × EuclideanHalfSpace 1 → M) ×
      (B × EuclideanHalfSpace 1 → N) //
    Injective D.1 ∧ IsLocalDiffeomorph (J₀.prod (𝓡∂ 1)) (J₀.prod (𝓡∂ 1)) ∞ D.1 ∧
    Injective D.2.1 ∧ Injective D.2.2 ∧
    IsLocalDiffeomorph ((J₀.prod (𝓡∂ 1)).prod (𝓡∂ 1))
      ((J₀.prod (𝓡∂ 1)).prod (𝓡∂ 1)) ∞ D.2.1 ∧
    IsLocalDiffeomorph ((J₀.prod (𝓡∂ 1)).prod (𝓡∂ 1))
      ((J₀.prod (𝓡∂ 1)).prod (𝓡∂ 1)) ∞ D.2.2 ∧
    (∀ y, ∀ᶠ q : (Y₀ × EuclideanHalfSpace 1) × EuclideanHalfSpace 1 in 𝓝 ((y, 0), 0),
      D.2.1 (G₀.collar₁ q.1, q.2) =
        G.collar₁ (D.1 (q.1.1, q.2), q.1.2)) ∧
    (∀ y, ∀ᶠ q : (Y₀ × EuclideanHalfSpace 1) × EuclideanHalfSpace 1 in 𝓝 ((y, 0), 0),
      D.2.2 (G₀.collar₂ q.1, q.2) =
        G.collar₂ (D.1 (q.1.1, q.2), q.1.2)) ∧
    (∀ a ∈ G₀.away₁, D.2.1 (a, 0) ∈ G.away₁) ∧ ∀ b ∈ G₀.away₂, D.2.2 (b, 0) ∈ G.away₂}

namespace FaceData

variable {G₀ : CollarGluing J₀ Y₀ A B} {G : CollarGluing (J₀.prod (𝓡∂ 1)) Y M N}
  (D : FaceData G₀ G)

/-- The collar of the common edge in the glued face. -/
def edge : Y₀ × EuclideanHalfSpace 1 → Y :=
  D.1.1

/-- The collar of the face of the first manifold. -/
def face₁ : A × EuclideanHalfSpace 1 → M :=
  D.1.2.1

/-- The collar of the face of the second manifold. -/
def face₂ : B × EuclideanHalfSpace 1 → N :=
  D.1.2.2

theorem injective_edge : Injective D.edge :=
  D.2.1

theorem isLocalDiffeomorph_edge : IsLocalDiffeomorph (J₀.prod (𝓡∂ 1)) (J₀.prod (𝓡∂ 1)) ∞ D.edge :=
  D.2.2.1

theorem injective_face₁ : Injective D.face₁ :=
  D.2.2.2.1

theorem injective_face₂ : Injective D.face₂ :=
  D.2.2.2.2.1

theorem isLocalDiffeomorph_face₁ : IsLocalDiffeomorph ((J₀.prod (𝓡∂ 1)).prod (𝓡∂ 1))
      ((J₀.prod (𝓡∂ 1)).prod (𝓡∂ 1)) ∞ D.face₁ :=
  D.2.2.2.2.2.1

theorem isLocalDiffeomorph_face₂ : IsLocalDiffeomorph ((J₀.prod (𝓡∂ 1)).prod (𝓡∂ 1))
      ((J₀.prod (𝓡∂ 1)).prod (𝓡∂ 1)) ∞ D.face₂ :=
  D.2.2.2.2.2.2.1

theorem corner₁ : ∀ y, ∀ᶠ q : (Y₀ × EuclideanHalfSpace 1) × EuclideanHalfSpace 1 in 𝓝 ((y, 0), 0),
      D.face₁ (G₀.collar₁ q.1, q.2) = G.collar₁ (D.edge (q.1.1, q.2), q.1.2) :=
  D.2.2.2.2.2.2.2.1

theorem corner₂ : ∀ y, ∀ᶠ q : (Y₀ × EuclideanHalfSpace 1) × EuclideanHalfSpace 1 in 𝓝 ((y, 0), 0),
      D.face₂ (G₀.collar₂ q.1, q.2) = G.collar₂ (D.edge (q.1.1, q.2), q.1.2) :=
  D.2.2.2.2.2.2.2.2.1

theorem away₁ : ∀ a ∈ G₀.away₁, D.face₁ (a, 0) ∈ G.away₁ :=
  D.2.2.2.2.2.2.2.2.2.1

theorem away₂ : ∀ a ∈ G₀.away₂, D.face₂ (a, 0) ∈ G.away₂ :=
  D.2.2.2.2.2.2.2.2.2.2

/-- Face data from its collars and their properties. -/
@[reducible]
def of (edge : Y₀ × EuclideanHalfSpace 1 → Y) (face₁ : A × EuclideanHalfSpace 1 → M)
    (face₂ : B × EuclideanHalfSpace 1 → N)
    (injective_edge : Injective edge)
    (isLocalDiffeomorph_edge : IsLocalDiffeomorph (J₀.prod (𝓡∂ 1)) (J₀.prod (𝓡∂ 1)) ∞ edge)
    (injective_face₁ : Injective face₁)
    (injective_face₂ : Injective face₂)
    (isLocalDiffeomorph_face₁ : IsLocalDiffeomorph ((J₀.prod (𝓡∂ 1)).prod (𝓡∂ 1))
      ((J₀.prod (𝓡∂ 1)).prod (𝓡∂ 1)) ∞ face₁)
    (isLocalDiffeomorph_face₂ : IsLocalDiffeomorph ((J₀.prod (𝓡∂ 1)).prod (𝓡∂ 1))
      ((J₀.prod (𝓡∂ 1)).prod (𝓡∂ 1)) ∞ face₂)
    (corner₁ : ∀ y, ∀ᶠ q : (Y₀ × EuclideanHalfSpace 1) × EuclideanHalfSpace 1 in 𝓝 ((y, 0), 0),
      face₁ (G₀.collar₁ q.1, q.2) = G.collar₁ (edge (q.1.1, q.2), q.1.2))
    (corner₂ : ∀ y, ∀ᶠ q : (Y₀ × EuclideanHalfSpace 1) × EuclideanHalfSpace 1 in 𝓝 ((y, 0), 0),
      face₂ (G₀.collar₂ q.1, q.2) = G.collar₂ (edge (q.1.1, q.2), q.1.2))
    (away₁ : ∀ a ∈ G₀.away₁, face₁ (a, 0) ∈ G.away₁)
    (away₂ : ∀ a ∈ G₀.away₂, face₂ (a, 0) ∈ G.away₂)
    : FaceData G₀ G :=
  ⟨(edge, face₁, face₂), injective_edge, isLocalDiffeomorph_edge, injective_face₁, injective_face₂,
    isLocalDiffeomorph_face₁, isLocalDiffeomorph_face₂, corner₁, corner₂, away₁, away₂⟩

/-- A width of the collar below which the two faces fit together. -/
def IsWidth (δ : ℝ) : Prop :=
  (∀ y r s, halfLineCoord r < δ → halfLineCoord s < δ →
      D.face₁ (G₀.collar₁ (y, r), s) = G.collar₁ (D.edge (y, s), r) ∧
      D.face₂ (G₀.collar₂ (y, r), s) = G.collar₂ (D.edge (y, s), r)) ∧
    ∀ s, halfLineCoord s < δ →
      (∀ a ∈ G₀.away₁, D.face₁ (a, s) ∈ G.away₁) ∧
      ∀ b ∈ G₀.away₂, D.face₂ (b, s) ∈ G.away₂

end FaceData

/-- A point `p` near the zero section and a height below the width stay in an open set. -/
theorem exists_width_of_eventually {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {Q : P → EuclideanHalfSpace 1 → EuclideanHalfSpace 1 → Prop}
    (h : ∀ p, ∀ᶠ q : (P × EuclideanHalfSpace 1) × EuclideanHalfSpace 1 in 𝓝 ((p, 0), 0),
      Q q.1.1 q.1.2 q.2) :
    ∃ δ > 0, ∀ p r s, halfLineCoord r < δ → halfLineCoord s < δ → Q p r s := by
  obtain ⟨δ, hδ, hQ⟩ : ∃ δ > 0, ∀ z : EuclideanHalfSpace 1 × EuclideanHalfSpace 1,
      halfLineCoord z.1 < δ → halfLineCoord z.2 < δ → ∀ p ∈ (univ : Set P), Q p z.1 z.2 := by
    have ev : ∀ᶠ z : EuclideanHalfSpace 1 × EuclideanHalfSpace 1 in 𝓝 (0, 0),
        ∀ p ∈ (univ : Set P), Q p z.1 z.2 := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun p _ ↦ ?_
      have hc : Continuous fun w : (EuclideanHalfSpace 1 × EuclideanHalfSpace 1) × P ↦
          ((w.2, w.1.1), w.1.2) := by fun_prop
      have := (hc.tendsto ((0, 0), p)).eventually (h p)
      exact this
    rw [nhds_prod_eq] at ev
    obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.1 ev
    have key : ∀ U : Set (EuclideanHalfSpace 1), U ∈ 𝓝 (0 : EuclideanHalfSpace 1) →
        ∃ δ > 0, ∀ z, halfLineCoord z < δ → z ∈ U := fun U hU ↦ by
      have : halfLineMk ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
        continuous_halfLineMk.continuousAt.preimage_mem_nhds
          (by rwa [halfLineMk_of_nonpos le_rfl])
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 this
      refine ⟨δ, hδ, fun z hz ↦ ?_⟩
      have := hball (show halfLineCoord z ∈ Metric.ball (0 : ℝ) δ by
        rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (halfLineCoord_nonneg z)])
      simpa using this
    obtain ⟨δ₁, hδ₁, h₁⟩ := key U hU
    obtain ⟨δ₂, hδ₂, h₂⟩ := key V hV
    exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz₁ hz₂ ↦ hUV ⟨h₁ _ (hz₁.trans_le (min_le_left _ _)),
      h₂ _ (hz₂.trans_le (min_le_right _ _))⟩⟩
  exact ⟨δ, hδ, fun p r s hr hs ↦ hQ (r, s) hr hs p (mem_univ p)⟩

omit [TopologicalSpace Y] in
/-- Away from the zero section of a collar a short collar of a face misses the glued face. -/
theorem exists_width_away [CompactSpace A] {c : Y₀ × EuclideanHalfSpace 1 → A}
    (hc : IsOpenMap c) {c' : Y × EuclideanHalfSpace 1 → M} (hc' : Injective c')
    (hclosed : IsClosed (range fun y ↦ c' (y, 0)))
    {f : A × EuclideanHalfSpace 1 → M} (hf : Continuous f)
    {e : Y₀ × EuclideanHalfSpace 1 → Y} {δ : ℝ} (hδ : 0 < δ)
    (hfe : ∀ y r s, halfLineCoord r < δ → halfLineCoord s < δ →
      f (c (y, r), s) = c' (e (y, s), r))
    (haway : ∀ a, (∀ y, c (y, 0) ≠ a) → f (a, 0) ∉ range fun y ↦ c' (y, 0)) :
    ∃ ε > 0, ∀ s, halfLineCoord s < ε →
      ∀ a, (∀ y, c (y, 0) ≠ a) → f (a, s) ∉ range fun y ↦ c' (y, 0) := by
  have hU : IsOpen (c '' {p | halfLineCoord p.2 < δ}) :=
    hc _ (isOpen_lt (continuous_halfLineCoord.comp continuous_snd) continuous_const)
  have ev : ∀ᶠ s in 𝓝 (0 : EuclideanHalfSpace 1), ∀ a ∈ (c '' {p | halfLineCoord p.2 < δ})ᶜ,
      f (a, s) ∉ range fun y ↦ c' (y, 0) := by
    refine hU.isClosed_compl.isCompact.eventually_forall_of_forall_eventually fun a ha ↦ ?_
    have ha' : ∀ y, c (y, 0) ≠ a := fun y hy ↦ ha ⟨(y, 0), by simpa [halfLineCoord_zero] using hδ,
      hy⟩
    have hc2 : Continuous fun z : EuclideanHalfSpace 1 × A ↦ f (z.2, z.1) :=
      hf.comp (continuous_snd.prodMk continuous_fst)
    exact (hc2.continuousAt (x := (0, a))).preimage_mem_nhds (hclosed.isOpen_compl.mem_nhds (haway a ha'))
  have hmk : halfLineMk ⁻¹' {s | ∀ a ∈ (c '' {p | halfLineCoord p.2 < δ})ᶜ,
      f (a, s) ∉ range fun y ↦ c' (y, 0)} ∈ 𝓝 (0 : ℝ) :=
    continuous_halfLineMk.continuousAt.preimage_mem_nhds
      (by rw [halfLineMk_of_nonpos le_rfl]; exact ev)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hmk
  refine ⟨min ε δ, lt_min hε hδ, fun s hs a ha ↦ ?_⟩
  have hs' : halfLineCoord s ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (halfLineCoord_nonneg s)]
    exact hs.trans_le (min_le_left _ _)
  have hball' := hball hs'
  simp only [mem_preimage, halfLineMk_coord] at hball'
  by_cases hin : a ∈ c '' {p | halfLineCoord p.2 < δ}
  · obtain ⟨⟨y, r⟩, hr, rfl⟩ := hin
    rintro ⟨y', hy'⟩
    rw [hfe y r s hr (hs.trans_le (min_le_right _ _))] at hy'
    obtain ⟨-, rfl⟩ := Prod.ext_iff.1 (hc' hy')
    exact ha y rfl
  · exact hball' a hin

namespace FaceData

variable {G₀ : CollarGluing J₀ Y₀ A B} {G : CollarGluing (J₀.prod (𝓡∂ 1)) Y M N}
  (D : FaceData G₀ G) [CompactSpace Y₀] [CompactSpace A] [CompactSpace B]

theorem exists_isWidth : ∃ δ > 0, D.IsWidth δ := by
  obtain ⟨δ, hδ, hδe⟩ := exists_width_of_eventually
    (Q := fun y r s ↦ D.face₁ (G₀.collar₁ (y, r), s) = G.collar₁ (D.edge (y, s), r) ∧
      D.face₂ (G₀.collar₂ (y, r), s) = G.collar₂ (D.edge (y, s), r))
    fun y ↦ (D.corner₁ y).and (D.corner₂ y)
  obtain ⟨ε₁, hε₁, h₁⟩ := exists_width_away G₀.isLocalDiffeomorph₁.isLocalHomeomorph.isOpenMap
    G.injective₁ G.isClosed₁ D.isLocalDiffeomorph_face₁.contMDiff.continuous hδ
    (fun y r s hr hs ↦ (hδe y r s hr hs).1) fun a ha ↦ D.away₁ a fun ⟨y, hy⟩ ↦ ha y hy
  obtain ⟨ε₂, hε₂, h₂⟩ := exists_width_away G₀.isLocalDiffeomorph₂.isLocalHomeomorph.isOpenMap
    G.injective₂ G.isClosed₂ D.isLocalDiffeomorph_face₂.contMDiff.continuous hδ
    (fun y r s hr hs ↦ (hδe y r s hr hs).2) fun b hb ↦ D.away₂ b fun ⟨y, hy⟩ ↦ hb y hy
  refine ⟨min δ (min ε₁ ε₂), lt_min hδ (lt_min hε₁ hε₂), fun y r s hr hs ↦ ?_, fun s hs ↦ ⟨?_, ?_⟩⟩
  · exact hδe y r s (hr.trans_le (min_le_left _ _)) (hs.trans_le (min_le_left _ _))
  · exact fun a ha ↦ h₁ s (hs.trans_le ((min_le_right _ _).trans (min_le_left _ _))) a
      fun y hy ↦ ha ⟨y, hy⟩
  · exact fun b hb ↦ h₂ s (hs.trans_le ((min_le_right _ _).trans (min_le_right _ _))) b
      fun y hy ↦ hb ⟨y, hy⟩

/-- A width of the shrunk collar. -/
def width : ℝ :=
  D.exists_isWidth.choose

theorem width_pos : 0 < D.width :=
  D.exists_isWidth.choose_spec.1

theorem isWidth_width : D.IsWidth D.width :=
  D.exists_isWidth.choose_spec.2

theorem face₁_collar {y : Y₀} {r s : EuclideanHalfSpace 1} (hr : halfLineCoord r < D.width)
    (hs : halfLineCoord s < D.width) :
    D.face₁ (G₀.collar₁ (y, r), s) = G.collar₁ (D.edge (y, s), r) :=
  (D.isWidth_width.1 y r s hr hs).1

theorem face₂_collar {y : Y₀} {r s : EuclideanHalfSpace 1} (hr : halfLineCoord r < D.width)
    (hs : halfLineCoord s < D.width) :
    D.face₂ (G₀.collar₂ (y, r), s) = G.collar₂ (D.edge (y, s), r) :=
  (D.isWidth_width.1 y r s hr hs).2

theorem face₁_mem_away {a : A} (ha : a ∈ G₀.away₁) (s : EuclideanHalfSpace 1) :
    D.face₁ (a, shrinkCoord D.width s) ∈ G.away₁ :=
  (D.isWidth_width.2 _ (halfLineCoord_shrinkCoord_lt D.width_pos s)).1 a ha

theorem face₂_mem_away {b : B} (hb : b ∈ G₀.away₂) (s : EuclideanHalfSpace 1) :
    D.face₂ (b, shrinkCoord D.width s) ∈ G.away₂ :=
  (D.isWidth_width.2 _ (halfLineCoord_shrinkCoord_lt D.width_pos s)).2 b hb

/-- The collar of the glued face `A ∪ B` in the glued manifold: on each piece the collar of that
face, squeezed into a strip narrow enough that the two agree along the seam. Squeezing is the
identity close to the face, so the germ of each collar is kept; the width of the strip is chosen
once. -/
def collar (p : G₀.Space × EuclideanHalfSpace 1) : G.Space :=
  G₀.desc (fun a ↦ G.inl (D.face₁ (a, shrinkCoord D.width p.2)))
    (fun b ↦ G.inr (D.face₂ (b, shrinkCoord D.width p.2))) (fun y ↦ by
      have h0 : halfLineCoord (0 : EuclideanHalfSpace 1) < D.width := by
        simpa [halfLineCoord_zero] using D.width_pos
      rw [D.face₁_collar h0 (halfLineCoord_shrinkCoord_lt D.width_pos _),
        D.face₂_collar h0 (halfLineCoord_shrinkCoord_lt D.width_pos _), G.inl_collar_zero]) p.1

@[simp]
theorem collar_inl (a : A) (s : EuclideanHalfSpace 1) :
    D.collar (G₀.inl a, s) = G.inl (D.face₁ (a, shrinkCoord D.width s)) :=
  rfl

@[simp]
theorem collar_inr (b : B) (s : EuclideanHalfSpace 1) :
    D.collar (G₀.inr b, s) = G.inr (D.face₂ (b, shrinkCoord D.width s)) :=
  rfl

/-- Near zero the collar of the glued face is not shrunk. -/
theorem collar_inl_of_le {a : A} {s : EuclideanHalfSpace 1}
    (hs : halfLineCoord s ≤ D.width / 8) :
    D.collar (G₀.inl a, s) = G.inl (D.face₁ (a, s)) := by
  rw [collar_inl, shrinkCoord_of_le D.width_pos hs]

/-- Near zero the collar of the glued face is not shrunk. -/
theorem collar_inr_of_le {b : B} {s : EuclideanHalfSpace 1}
    (hs : halfLineCoord s ≤ D.width / 8) :
    D.collar (G₀.inr b, s) = G.inr (D.face₂ (b, s)) := by
  rw [collar_inr, shrinkCoord_of_le D.width_pos hs]

/-- Along the seam the collar of the glued face is the seam of the glued manifold. -/
theorem collar_seam {q : Y₀ × ℝ} (s : EuclideanHalfSpace 1) (hq : |q.2| < D.width) :
    D.collar (G₀.seam q, s) = G.seam (D.edge (q.1, shrinkCoord D.width s), q.2) := by
  have hs := halfLineCoord_shrinkCoord_lt D.width_pos s
  rcases le_total q.2 0 with h | h
  · have hr : halfLineCoord (halfLineMk (-q.2)) < D.width := by
      rw [halfLineCoord_mk]; exact max_lt (by rwa [← abs_of_nonpos h]) D.width_pos
    rw [G₀.seam_of_nonpos h, collar_inl, D.face₁_collar hr hs, G.seam_of_nonpos (p := (_, q.2)) h]
  · have hr : halfLineCoord (halfLineMk q.2) < D.width := by
      rw [halfLineCoord_mk]; exact max_lt (by rwa [← abs_of_nonneg h]) D.width_pos
    rw [G₀.seam_of_nonneg h, collar_inr, D.face₂_collar hr hs, G.seam_of_nonneg (p := (_, q.2)) h]

theorem collar_injective : Injective D.collar := by
  have h0 : halfLineCoord (0 : EuclideanHalfSpace 1) < D.width := by
    simpa [halfLineCoord_zero] using D.width_pos
  have hκ : ∀ {s t : EuclideanHalfSpace 1}, shrinkCoord D.width s = shrinkCoord D.width t → s = t :=
    fun h ↦ shrinkCoord_injective D.width_pos h
  have key : ∀ a b s t, D.collar (G₀.inl a, s) = D.collar (G₀.inr b, t) →
      (G₀.inl a, s) = (G₀.inr b, t) := fun a b s t h ↦ by
    by_cases ha : a ∈ G₀.away₁
    · exact absurd h (G.inl_ne_inr (D.face₁_mem_away ha s))
    by_cases hb : b ∈ G₀.away₂
    · exact absurd h.symm (G.inr_ne_inl (D.face₂_mem_away hb t))
    obtain ⟨y, rfl⟩ := not_not.1 ha
    obtain ⟨z, rfl⟩ := not_not.1 hb
    rw [collar_inl, collar_inr, D.face₁_collar h0 (halfLineCoord_shrinkCoord_lt D.width_pos _),
      D.face₂_collar h0 (halfLineCoord_shrinkCoord_lt D.width_pos _), G.inl_eq_inr_iff] at h
    obtain ⟨w, hw₁, hw₂⟩ := h
    have := D.injective_edge
      ((congrArg Prod.fst (G.injective₁ hw₁)).trans (congrArg Prod.fst (G.injective₂ hw₂)).symm)
    obtain ⟨rfl, hst⟩ := Prod.ext_iff.1 this
    obtain rfl := hκ hst
    rw [G₀.inl_collar_zero]
  rintro ⟨p, s⟩ ⟨q, t⟩ h
  rcases G₀.exists_inl_or_inr p with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases G₀.exists_inl_or_inr q with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · obtain ⟨rfl, hst⟩ := Prod.ext_iff.1 (D.injective_face₁ (G.inl_injective h))
    obtain rfl := hκ hst
    rfl
  · exact key a b s t h
  · exact (key b a t s h.symm).symm
  · obtain ⟨rfl, hst⟩ := Prod.ext_iff.1 (D.injective_face₂ (G.inr_injective h))
    obtain rfl := hκ hst
    rfl

theorem isLocalDiffeomorph_collar :
    IsLocalDiffeomorph ((J₀.prod (𝓡∂ 1)).prod (𝓡∂ 1)) ((J₀.prod (𝓡∂ 1)).prod (𝓡∂ 1)) ∞
      D.collar := by
  have hκ := isLocalDiffeomorph_shrinkCoord D.width_pos
  rintro ⟨p, s⟩
  rcases G₀.exists_away_or_zero p with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩ | ⟨y, rfl⟩
  · exact IsLocalDiffeomorphAt.of_comp_right (h := D.collar) (x := (a, s))
      (f := Prod.map G₀.inl id) ((G₀.isLocalDiffeomorphAt_inl ha).prodMap
        ((Diffeomorph.refl (𝓡∂ 1) _ ∞).isLocalDiffeomorph s))
      (IsLocalDiffeomorphAt.comp (K := (J₀.prod (𝓡∂ 1)).prod (𝓡∂ 1)) (P := G.Space)
        (IsLocalDiffeomorphAt.comp (K := (J₀.prod (𝓡∂ 1)).prod (𝓡∂ 1)) (P := M)
          (((Diffeomorph.refl (J₀.prod (𝓡∂ 1)) A ∞).isLocalDiffeomorph a).prodMap (hκ s))
          (D.isLocalDiffeomorph_face₁ _))
        (G.isLocalDiffeomorphAt_inl (D.face₁_mem_away ha s)))
  · exact IsLocalDiffeomorphAt.of_comp_right (h := D.collar) (x := (b, s))
      (f := Prod.map G₀.inr id) ((G₀.isLocalDiffeomorphAt_inr hb).prodMap
        ((Diffeomorph.refl (𝓡∂ 1) _ ∞).isLocalDiffeomorph s))
      (IsLocalDiffeomorphAt.comp (K := (J₀.prod (𝓡∂ 1)).prod (𝓡∂ 1)) (P := G.Space)
        (IsLocalDiffeomorphAt.comp (K := (J₀.prod (𝓡∂ 1)).prod (𝓡∂ 1)) (P := N)
          (((Diffeomorph.refl (J₀.prod (𝓡∂ 1)) B ∞).isLocalDiffeomorph b).prodMap (hκ s))
          (D.isLocalDiffeomorph_face₂ _))
        (G.isLocalDiffeomorphAt_inr (D.face₂_mem_away hb s)))
  · let S : ((Y₀ × ℝ) × EuclideanHalfSpace 1) ≃ₘ^∞⟮(J₀.prod 𝓘(ℝ)).prod (𝓡∂ 1),
        (J₀.prod (𝓡∂ 1)).prod 𝓘(ℝ)⟯ ((Y₀ × EuclideanHalfSpace 1) × ℝ) :=
      { toFun := fun q ↦ ((q.1.1, q.2), q.1.2)
        invFun := fun q ↦ ((q.1.1, q.2), q.1.2)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        contMDiff_toFun := ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd).prodMk
          (contMDiff_snd.comp contMDiff_fst)
        contMDiff_invFun := ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd).prodMk
          (contMDiff_snd.comp contMDiff_fst) }
    have h₁ := IsLocalDiffeomorphAt.comp (K := (J₀.prod (𝓡∂ 1)).prod 𝓘(ℝ))
      (P := (Y₀ × EuclideanHalfSpace 1) × ℝ) (S.isLocalDiffeomorph ((y, 0), s))
      ((((Diffeomorph.refl J₀ Y₀ ∞).isLocalDiffeomorph y).prodMap (hκ s)).prodMap
        ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph 0))
    have h₂ := IsLocalDiffeomorphAt.comp (K := (J₀.prod (𝓡∂ 1)).prod (𝓡∂ 1)) (P := G.Space)
      (IsLocalDiffeomorphAt.comp (K := (J₀.prod (𝓡∂ 1)).prod 𝓘(ℝ)) (P := Y × ℝ) h₁
        ((D.isLocalDiffeomorph_edge _).prodMap
          ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph 0)))
      (G.isLocalDiffeomorph_seam _)
    refine IsLocalDiffeomorphAt.of_comp_right (h := D.collar) (x := ((y, (0 : ℝ)), s))
      (f := Prod.map G₀.seam id) ((G₀.isLocalDiffeomorph_seam (y, 0)).prodMap
        ((Diffeomorph.refl (𝓡∂ 1) _ ∞).isLocalDiffeomorph s)) (h₂.congr_of_eventuallyEq ?_)
    have hopen : IsOpen {q : (Y₀ × ℝ) × EuclideanHalfSpace 1 | |q.1.2| < D.width} :=
      isOpen_lt (continuous_abs.comp (continuous_snd.comp continuous_fst)) continuous_const
    filter_upwards [hopen.mem_nhds (show |((y, (0 : ℝ)), s).1.2| < D.width by
      simpa using D.width_pos)] with q hq
    exact D.collar_seam q.2 hq

/-- The glued face is collared by an open embedding. -/
theorem isOpenEmbedding_collar : IsOpenEmbedding D.collar :=
  D.isLocalDiffeomorph_collar.isOpenEmbedding D.collar_injective

end FaceData

end CollarGluing

end Canon.Manifold
