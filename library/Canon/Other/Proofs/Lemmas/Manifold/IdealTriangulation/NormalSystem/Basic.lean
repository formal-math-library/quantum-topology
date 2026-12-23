import Canon.Other.Proofs.Lemmas.Manifold.EdgeCollar.EdgeChartCoord

/-!
# Normal curve systems

A compact set of the punctured surface is a normal curve system for a triangulation when across
each edge it runs in finitely many smooth curves and in each open face it consists of disjoint
immersed arcs, each between two different sides. Diffeomorphisms that keep every edge, face and
sector carry crossing arcs to crossing arcs.

## Main declarations

* `Canon.IdealTriangulation.IsCrossingArc`
* `Canon.IdealTriangulation.IsNormalSystem`
* `Canon.IdealTriangulation.PreservesCells`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.IdealTriangulation

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- An immersed arc through the open face `f` from the sector along one of its sides to the sector
along another. -/
structure IsCrossingArc (f : Fin T.numFaces) (γ : ℝ → S.punctured) : Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ γ (Icc 0 1)
  velocity_ne : ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ) (𝓡∂ 2) γ (Icc 0 1) t (1 : ℝ) ≠ 0
  mapsTo : ∀ t ∈ Ioo (0 : ℝ) 1, (γ t : S.carrier) ∈ T.openFace f
  injOn : InjOn γ (Ioo 0 1)
  exists_sides : ∃ k l, k ≠ l ∧ (γ 0 : S.carrier) ∈ (T.edge (T.side f k)).inner ∧
    (γ 1 : S.carrier) ∈ (T.edge (T.side f l)).inner ∧
    (∀ᶠ t in 𝓝[>] (0 : ℝ), (γ t : S.carrier) ∈ T.face f '' stdTriangleSector k) ∧
    ∀ᶠ t in 𝓝[<] (1 : ℝ), (γ t : S.carrier) ∈ T.face f '' stdTriangleSector l

/-- A compact set that runs smoothly across each edge finitely often and meets each open face in
disjoint arcs between different sides. -/
structure IsNormalSystem (X : Set S.punctured) : Prop where
  isCompact : IsCompact X
  finite_inter : ∀ e, (Subtype.val '' X ∩ (T.edge e).inner).Finite
  exists_graph : ∀ e (E : T.EdgeChart e) (x : ℝ), E.toFun (x, 0) ∈ X →
    ∃ (g : ℝ → ℝ) (W : Set ℝ), IsOpen W ∧ (0 : ℝ) ∈ W ∧ ContDiffOn ℝ ∞ g W ∧ g 0 = x ∧
      ∀ᶠ z in 𝓝[univ ×ˢ E.heights] (x, 0), (E.toFun z ∈ X ↔ z.1 = g z.2)
  exists_arcs : ∀ f, ∃ (n : ℕ) (γ : Fin n → ℝ → S.punctured), (∀ i, T.IsCrossingArc f (γ i)) ∧
    Pairwise (Disjoint on fun i => γ i '' Ioo 0 1) ∧
    ⋃ i, γ i '' Ioo 0 1 = X ∩ {x : S.punctured | (x : S.carrier) ∈ T.openFace f}

/-- A map of the punctured surface keeps every edge, open face and sector. -/
structure PreservesCells (φ : S.punctured → S.punctured) : Prop where
  inner : ∀ (x : S.punctured) e, (x : S.carrier) ∈ (T.edge e).inner →
    (φ x : S.carrier) ∈ (T.edge e).inner
  openFace : ∀ (x : S.punctured) f, (x : S.carrier) ∈ T.openFace f →
    (φ x : S.carrier) ∈ T.openFace f
  sector : ∀ (x : S.punctured) (q : Fin T.numFaces × Fin 3),
    (x : S.carrier) ∈ T.face q.1 '' stdTriangleSector q.2 →
    (φ x : S.carrier) ∈ T.face q.1 '' stdTriangleSector q.2

variable {T}

/-- A point of the punctured surface is on an edge or in an open face. -/
lemma exists_inner_or_openFace (x : S.punctured) :
    (∃ e, (x : S.carrier) ∈ (T.edge e).inner) ∨ ∃ f, (x : S.carrier) ∈ T.openFace f :=
  (T.cover x).resolve_left x.2

namespace PreservesCells

variable {φ ψ : S.punctured → S.punctured}

/-- One such map after another is one. -/
lemma comp (hψ : T.PreservesCells ψ) (hφ : T.PreservesCells φ) : T.PreservesCells (ψ ∘ φ) :=
  ⟨fun x e h => hψ.inner _ e (hφ.inner x e h), fun x f h => hψ.openFace _ f (hφ.openFace x f h),
    fun x q h => hψ.sector _ q (hφ.sector x q h)⟩

/-- Only the points of an edge go to it. -/
lemma mem_inner_iff (hφ : T.PreservesCells φ) {x : S.punctured} {e : Fin T.numEdges} :
    (φ x : S.carrier) ∈ (T.edge e).inner ↔ (x : S.carrier) ∈ (T.edge e).inner := by
  refine ⟨fun h => ?_, hφ.inner x e⟩
  rcases exists_inner_or_openFace (T := T) x with ⟨i, hi⟩ | ⟨f, hf⟩
  · rwa [show e = i from by_contra fun hne =>
      disjoint_left.1 (T.edge_disjoint hne) h (hφ.inner x i hi)]
  · exact absurd (hφ.openFace x f hf) (disjoint_left.1 (T.edge_face_disjoint e f) h)

/-- Only the points of an open face go to it. -/
lemma mem_openFace_iff (hφ : T.PreservesCells φ) {x : S.punctured} {f : Fin T.numFaces} :
    (φ x : S.carrier) ∈ T.openFace f ↔ (x : S.carrier) ∈ T.openFace f := by
  refine ⟨fun h => ?_, hφ.openFace x f⟩
  rcases exists_inner_or_openFace (T := T) x with ⟨i, hi⟩ | ⟨g, hg⟩
  · exact absurd h (disjoint_left.1 (T.edge_face_disjoint i f) (hφ.inner x i hi))
  · rwa [show f = g from by_contra fun hne =>
      disjoint_left.1 (T.face_disjoint hne) h (hφ.openFace x g hg)]

/-- A diffeomorphism that keeps the cells carries a crossing arc to one. -/
lemma isCrossingArc {φ : S.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured} (hφ : T.PreservesCells φ)
    {f : Fin T.numFaces} {γ : ℝ → S.punctured} (hγ : T.IsCrossingArc f γ) :
    T.IsCrossingArc f (φ ∘ γ) := by
  refine ⟨φ.contMDiff.comp_contMDiffOn hγ.contMDiffOn, fun t ht h0 => hγ.velocity_ne t ht ?_,
    fun t ht => hφ.openFace _ f (hγ.mapsTo t ht), φ.injective.comp_injOn hγ.injOn, ?_⟩
  · have hu : UniqueMDiffWithinAt 𝓘(ℝ) (Icc (0 : ℝ) 1) t :=
      uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc zero_lt_one t ht)
    rw [mfderiv_comp_mfderivWithin t (φ.contMDiff.mdifferentiableAt (by simp))
      ((hγ.contMDiffOn t ht).mdifferentiableWithinAt (by simp)) hu] at h0
    exact (φ.mfderivToContinuousLinearEquiv (by simp) (γ t)).injective
      (h0.trans (map_zero _).symm)
  · obtain ⟨k, l, hkl, hk, hl, hks, hls⟩ := hγ.exists_sides
    exact ⟨k, l, hkl, hφ.inner _ _ hk, hφ.inner _ _ hl, hks.mono fun t => hφ.sector _ (f, k),
      hls.mono fun t => hφ.sector _ (f, l)⟩

end PreservesCells

end Canon.IdealTriangulation

end
