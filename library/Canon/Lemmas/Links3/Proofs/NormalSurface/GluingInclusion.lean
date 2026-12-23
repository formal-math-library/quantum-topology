import Canon.Lemmas.NormalSurfaces.Decide.Components
import Canon.Lemmas.NormalSurfaces.Tube.Parallel
import Canon.Published3.NormalSurface.Crushing

/-!
# Surfaces in a part of a triangulation

A part of a triangulation by tetrahedra consists of tetrahedra that are glued only to each other.
Its non-trivial normal spheres and its almost normal surfaces are those of the whole triangulation
that lie in it. This is used for the components of a triangulation, and for a triangulation whose
tetrahedra are numbered in another way.

## Main definitions and results

* `IsInclusion`: the inclusion of a part.
* `IsInclusion.isNontrivialNormalSphere_image_iff`: non-trivial normal spheres.
* `IsInclusion.isAlmostNormalSurface_image_iff`, `IsInclusion.hasParallelTube_image_iff`: almost
  normal surfaces.
-/

open Metric NormalSurface NormalSurfaces Set TetrahedralGluing Topology

namespace Published3.Links.GluingInclusion

variable {σ τ : Type*} {h : TetrahedralGluing σ} {g : TetrahedralGluing τ}

/-- The triangulation `h` is a part of the triangulation `g`: its tetrahedra are the tetrahedra
`φ i` of `g`, which are glued only to each other, and `ι` is the inclusion of its space. -/
structure IsInclusion (h : TetrahedralGluing σ) (g : TetrahedralGluing τ) (φ : σ → τ)
    (ι : h.space → g.space) : Prop where
  /-- Different tetrahedra go to different ones. -/
  injective : Function.Injective φ
  /-- The inclusion is an embedding. -/
  isEmbedding : IsEmbedding ι
  /-- The inclusion is the identity on each tetrahedron. -/
  apply_mk : ∀ i x, ι (Quot.mk _ ⟨i, x⟩) = Quot.mk _ ⟨φ i, x⟩
  /-- The other tetrahedra do not meet the part. -/
  mem_range : ∀ t x, Quot.mk _ ⟨t, x⟩ ∈ range ι → t ∈ range φ

/-- A tubed piece is not empty. -/
theorem nonempty_of_isTubedPiece {A : Set (stdSimplex ℝ (Fin 4))} (hA : IsTubedPiece A) :
    A.Nonempty := by
  obtain ⟨a, b, -, h⟩ := hA.exists_edge_twice
  exact (not_subsingleton_iff.1 h).nonempty.mono inter_subset_left

namespace IsInclusion

variable {φ : σ → τ} {ι : h.space → g.space} (hι : IsInclusion h g φ ι)
include hι

/-- The intersection of a subset of the part with a tetrahedron of the part. -/
theorem tetrahedronPart_image (i : σ) (S : Set h.space) :
    g.tetrahedronPart (φ i) (ι '' S) = h.tetrahedronPart i S := by
  ext x
  rw [tetrahedronPart, mem_ofPred_eq, ← hι.apply_mk, hι.isEmbedding.injective.mem_set_image]
  rfl

/-- A tetrahedron that meets a subset of the part belongs to the part. -/
theorem exists_eq {t : τ} {S : Set h.space} (ht : (g.tetrahedronPart t (ι '' S)).Nonempty) :
    ∃ i, φ i = t :=
  hι.mem_range t _ (image_subset_range ι S ht.some_mem)

/-- A subset of the part meets a tetrahedron in normal discs if it does so in the part. -/
theorem isNormalPieces_tetrahedronPart_image {t : τ} {S : Set h.space}
    (hS : ∀ i, φ i = t → IsNormalPieces (h.tetrahedronPart i S)) :
    IsNormalPieces (g.tetrahedronPart t (ι '' S)) := by
  by_cases ht : (g.tetrahedronPart t (ι '' S)).Nonempty
  · obtain ⟨i, rfl⟩ := hι.exists_eq ht
    exact hι.tetrahedronPart_image i S ▸ hS i rfl
  · rw [not_nonempty_iff_eq_empty.1 ht]
    exact ⟨∅, finite_empty, pairwiseDisjoint_empty, fun _ h => h.elim, sUnion_empty⟩

/-- **Normal surfaces** in the part. -/
theorem isNormalSurface_image_iff {S : Set h.space} :
    g.IsNormalSurface (ι '' S) ↔ h.IsNormalSurface S :=
  ⟨fun hS i => hι.tetrahedronPart_image i S ▸ hS (φ i),
    fun hS _ => hι.isNormalPieces_tetrahedronPart_image fun i _ => hS i⟩

/-- The inclusion is a homeomorphism on every subset of the part. -/
theorem nonempty_homeomorph_image_iff {S : Set h.space} {X : Type*} [TopologicalSpace X] :
    Nonempty (ι '' S ≃ₜ X) ↔ Nonempty (S ≃ₜ X) :=
  ⟨fun ⟨e⟩ => ⟨(hι.isEmbedding.homeomorphImage S).trans e⟩,
    fun ⟨e⟩ => ⟨(hι.isEmbedding.homeomorphImage S).symm.trans e⟩⟩

/-- **Non-trivial normal spheres** in the part. -/
theorem isNontrivialNormalSphere_image_iff {S : Set h.space} :
    IsNontrivialNormalSphere g (ι '' S) ↔ IsNontrivialNormalSphere h S := by
  refine and_congr hι.isNormalSurface_image_iff (and_congr hι.nonempty_homeomorph_image_iff ?_)
  constructor
  · rintro ⟨t, k, D, A, hD, hA, hDA, ht⟩
    have hne : D.Nonempty := (hD.isNormalDisc (Finset.insert_nonempty _ _)
      ((by decide : ∀ k : Fin 3, {0, k.succ} ≠ Finset.univ) k)).nonempty
    obtain ⟨i, rfl⟩ := hι.exists_eq (ht ▸ hne.inl)
    exact ⟨i, k, D, A, hD, hA, hDA, (hι.tetrahedronPart_image i S).symm.trans ht⟩
  · rintro ⟨i, k, D, A, hD, hA, hDA, ht⟩
    exact ⟨φ i, k, D, A, hD, hA, hDA, (hι.tetrahedronPart_image i S).trans ht⟩

/-- The coordinates of a surface when the part is the whole triangulation, with other names for the
tetrahedra. -/
theorem hasPieceCoordinates_image_iff (hφ : Function.Surjective φ) {S : Set h.space}
    {x : τ × Fin 10 → ℕ} :
    g.HasPieceCoordinates (ι '' S) x ↔ h.HasPieceCoordinates S fun p => x (φ p.1, p.2) := by
  refine hφ.forall.trans (forall_congr' fun i => ?_)
  rw [hι.tetrahedronPart_image]

/-- **Almost normal surfaces** in the part. -/
theorem isAlmostNormalSurface_image_iff {S : Set h.space} :
    g.IsAlmostNormalSurface (ι '' S) ↔ h.IsAlmostNormalSurface S := by
  constructor
  · rintro ⟨t, A, B, hA, hB, hAB, ht, hS⟩
    have hne : A.Nonempty := hA.elim
      (fun h => (h.inter_edgeOf_nonempty zero_ne_one).mono inter_subset_left)
      nonempty_of_isTubedPiece
    obtain ⟨i, rfl⟩ := hι.exists_eq (ht ▸ hne.inl)
    exact ⟨i, A, B, hA, hB, hAB, (hι.tetrahedronPart_image i S).symm.trans ht,
      fun j hj => hι.tetrahedronPart_image j S ▸ hS _ (hι.injective.ne hj)⟩
  · rintro ⟨i, A, B, hA, hB, hAB, hi, hS⟩
    refine ⟨φ i, A, B, hA, hB, hAB, (hι.tetrahedronPart_image i S).trans hi, fun t ht =>
      hι.isNormalPieces_tetrahedronPart_image fun j hj => hS j ?_⟩
    rintro rfl
    exact ht hj.symm

/-- **Tubes between parallel discs** in the part. -/
theorem hasParallelTube_image_iff {S : Set h.space} :
    g.HasParallelTube (ι '' S) ↔ h.HasParallelTube S := by
  constructor
  · rintro ⟨t, A, hA, hsub, hcl⟩
    have hne : A.Nonempty := by
      obtain ⟨φ, π, c, d, r, h1, h2, -, h3⟩ := hA
      exact nonempty_of_isTubedPiece ⟨φ, π, c, d, r, h1, h2, h3⟩
    obtain ⟨i, rfl⟩ := hι.exists_eq (hne.mono hsub)
    rw [hι.tetrahedronPart_image] at hsub hcl
    exact ⟨i, A, hA, hsub, hcl⟩
  · rintro ⟨i, A, hA, hsub, hcl⟩
    rw [← hι.tetrahedronPart_image] at hsub hcl
    exact ⟨φ i, A, hA, hsub, hcl⟩

/-- A part of a part is a part. -/
theorem comp {ρ : Type*} {f : TetrahedralGluing ρ} {ψ : ρ → σ} {κ : f.space → h.space}
    (hκ : IsInclusion f h ψ κ) : IsInclusion f g (φ ∘ ψ) (ι ∘ κ) where
  injective := hι.injective.comp hκ.injective
  isEmbedding := hι.isEmbedding.comp hκ.isEmbedding
  apply_mk i x := (congrArg ι (hκ.apply_mk i x)).trans (hι.apply_mk (ψ i) x)
  mem_range := by
    rintro t x ⟨y, hy⟩
    obtain ⟨i, rfl⟩ := hι.mem_range t x ⟨κ y, hy⟩
    obtain ⟨j, rfl⟩ := hκ.mem_range i x
      ⟨y, hι.isEmbedding.injective (hy.trans (hι.apply_mk i x).symm)⟩
    exact ⟨j, rfl⟩

end IsInclusion

/-- The component of a tetrahedron is a part of the triangulation. -/
theorem isInclusion_componentMap {n : ℕ} (g : TetrahedralGluing (Fin n)) (r : Fin n) :
    IsInclusion (componentGluing g r) g (componentEmb g r) (componentMap g r) where
  injective := componentEmb_injective g r
  isEmbedding := (isOpenEmbedding_componentMap g r).isEmbedding
  apply_mk _ _ := rfl
  mem_range := by
    rintro t x ⟨⟨p⟩, hp⟩
    exact exists_componentEmb_eq g
      ((eqvGen_componentIncl g (Quot.eqvGen_exact hp)).1.1 (inComponent_componentEmb g r p.1))

/-- A triangulation with other names for the tetrahedra is the same triangulation. -/
theorem exists_isInclusion_reindex (g : TetrahedralGluing τ) (e : τ ≃ σ) :
    ∃ ι : g.space ≃ₜ (g.reindex e).space,
      IsInclusion g (g.reindex e) e ι ∧ IsInclusion (g.reindex e) g e.symm ι.symm := by
  obtain ⟨ι, hι, -⟩ := exists_homeomorph_of_relabel (K := g) (L := g.reindex e) (e := e)
    (π := fun _ => 1) fun f => by simp [TetrahedralGluing.reindex]
  refine ⟨ι, ⟨e.injective, ι.isEmbedding, fun i x => hι ⟨i, x⟩, fun t _ _ => e.surjective t⟩,
    e.symm.injective, ι.symm.isEmbedding, fun i x => ?_, fun t _ _ => e.symm.surjective t⟩
  rw [Homeomorph.symm_apply_eq, hι, e.apply_symm_apply]
  rfl

end Published3.Links.GluingInclusion
