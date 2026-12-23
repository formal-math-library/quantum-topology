import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Basic
import Canon.Lemmas.SimplicialComplex.OnFinsuppMap

/-!
# The boundary of the standard simplex is a combinatorial manifold

* `Geometry.SimplicialComplex.nonempty_plEquiv_onFinsupp_map`: an injective map of finite vertex
  types induces a piecewise linear homeomorphism between the standard realisations of a complex
  and of its image.
* `Geometry.SimplicialComplex.stdSimplexBoundary.link_single`: in the boundary `∂Δⁿ⁺²` of the
  standard `(n + 2)`-simplex the link of the vertex `eₖ` is the copy of `∂Δⁿ⁺¹` on the other
  vertices.
* `Geometry.SimplicialComplex.stdSimplexBoundary.isCombinatorialManifold`: the boundary `∂Δⁿ⁺²`
  is a combinatorial `(n + 1)`-manifold.

The file does not use the abstract link of a complex, so that it can be read next to either of
the two definitions of it in the library.
-/

open Set

namespace Geometry.SimplicialComplex

section Relabel

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- An injective map `f` of finite vertex types induces a piecewise linear homeomorphism from
the standard realisation of the image complex `P.map f` to that of `P`: it is the inverse of
the restriction of the linear map that sends the basis vector of `i` to that of `f i`. -/
theorem nonempty_plEquiv_onFinsupp_map [Finite ι] [Finite κ] (P : PreAbstractSimplicialComplex ι)
    {f : ι → κ} (hf : Function.Injective f) :
    Nonempty (PLEquiv (onFinsupp (𝕜 := ℝ) (P.map f)) (onFinsupp (𝕜 := ℝ) P)) := by
  have hinj : Function.Injective (Finsupp.lmapDomain ℝ ℝ f) := Finsupp.mapDomain_injective hf
  obtain ⟨Ψ, hΨ⟩ := (Finsupp.lmapDomain ℝ ℝ f).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hinj)
  have hbij : BijOn (Finsupp.lmapDomain ℝ ℝ f) (onFinsupp (𝕜 := ℝ) P).space
      (onFinsupp (𝕜 := ℝ) (P.map f)).space :=
    ⟨fun x hx => image_lmapDomain_space_onFinsupp P f ▸ mem_image_of_mem _ hx, hinj.injOn,
      (image_lmapDomain_space_onFinsupp P f).ge⟩
  refine ⟨⟨(hbij.equiv _).symm, ⟨finite_faces_onFinsupp _, onFinsupp (𝕜 := ℝ) (P.map f),
    finite_faces_onFinsupp _, rfl, fun s _ => ⟨Ψ.toAffineMap, fun y _ => ?_⟩⟩,
    ⟨finite_faces_onFinsupp P, onFinsupp (𝕜 := ℝ) P, finite_faces_onFinsupp P, rfl,
      fun s _ => ⟨(Finsupp.lmapDomain ℝ ℝ f).toAffineMap, fun x _ => rfl⟩⟩⟩⟩
  have hy : Finsupp.lmapDomain ℝ ℝ f ((hbij.equiv _).symm y : ι →₀ ℝ) = y :=
    congrArg Subtype.val ((hbij.equiv _).apply_symm_apply y)
  show ((hbij.equiv _).symm y : ι →₀ ℝ) = Ψ y
  rw [← hy]
  exact (LinearMap.congr_fun hΨ _).symm

end Relabel

namespace stdSimplexBoundary

/-- In the boundary `∂Δⁿ⁺²` of the standard `(n + 2)`-simplex the link of the vertex `eₖ` is the
copy of `∂Δⁿ⁺¹` on the other vertices: the standard realisation of the image of the complex of
the nonempty proper subsets of `Fin (n + 2)` under `k.succAbove`. -/
theorem link_single (n : ℕ) (k : Fin (n + 3)) :
    (stdSimplexBoundary (n + 2)).link {Finsupp.single k 1} =
      onFinsupp ((properFaces (n + 1)).map k.succAbove) := by
  refine SimplicialComplex.ext (Set.ext fun t => ⟨?_, fun ht => ?_⟩)
  · rintro ⟨ht, hd, hu⟩
    obtain ⟨u, hu', rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp ht
    have hk : k ∉ u := fun hk =>
      Finset.disjoint_singleton_left.1 hd (Finset.mem_image_of_mem _ hk)
    have hunion : ({Finsupp.single k 1} : Finset (Fin (n + 3) →₀ ℝ)) ∪
        u.image (fun i => Finsupp.single i (1 : ℝ)) =
          (u ∪ {k}).image fun i => Finsupp.single i (1 : ℝ) := by
      rw [Finset.image_union, Finset.image_singleton, Finset.union_comm]
    rw [hunion] at hu
    have hmem : u ∈ (fun v : Finset (Fin (n + 2)) => v.image k.succAbove) ''
        (properFaces (n + 1)).faces := by
      rw [image_succAbove_faces_properFaces]
      exact ⟨hu'.1, Finset.disjoint_singleton_right.2 hk,
        (image_single_mem_faces_onFinsupp (properFaces (n + 2)) _).1 hu⟩
    exact (image_single_mem_faces_onFinsupp _ u).2 hmem
  · obtain ⟨u, hu, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp ht
    have hmem : u ∈ {t : Finset (Fin (n + 3)) |
        t.Nonempty ∧ Disjoint t {k} ∧ t ∪ {k} ∈ (properFaces (n + 2)).faces} := by
      rw [← image_succAbove_faces_properFaces]
      exact hu
    obtain ⟨hne, hd, hface⟩ := hmem
    refine ⟨(image_single_mem_faces_onFinsupp (properFaces (n + 2)) u).2
      (((properFaces (n + 2)).isRelLowerSet_faces hface).2 Finset.subset_union_left hne), ?_, ?_⟩
    · rw [← Finset.image_singleton (fun i : Fin (n + 3) => Finsupp.single i (1 : ℝ)) k,
        Finset.disjoint_image single_one_injective]
      exact hd.symm
    · rw [← Finset.image_singleton (fun i : Fin (n + 3) => Finsupp.single i (1 : ℝ)) k,
        ← Finset.image_union, Finset.union_comm]
      exact (image_single_mem_faces_onFinsupp (properFaces (n + 2)) _).2 hface

/-- The boundary `∂Δⁿ⁺²` of the standard `(n + 2)`-simplex is a combinatorial
`(n + 1)`-manifold: the link of each vertex is a copy of `∂Δⁿ⁺¹`. -/
theorem isCombinatorialManifold (n : ℕ) :
    (stdSimplexBoundary (n + 2)).IsCombinatorialManifold (n + 1) := by
  refine ⟨finite_faces_onFinsupp _, fun v hv => ?_⟩
  obtain ⟨k, -, rfl⟩ := exists_single_eq_of_mem_vertices_onFinsupp hv
  rw [link_single]
  exact nonempty_plEquiv_onFinsupp_map (properFaces (n + 1))
    (Fin.succAbove_right_injective (p := k))

end stdSimplexBoundary

end Geometry.SimplicialComplex
