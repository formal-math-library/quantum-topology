/-
Finitely many links and charts of the 3-sphere moved to Euclidean 3-space.
-/
import Canon.Lemmas.Knot.SphereLinkProjection
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold3.SolidTorusOrientation

/-!
# Links and charts of the 3-sphere moved to Euclidean 3-space

Finitely many links of the 3-sphere and compact parts of finitely many charts with disjoint
images miss a point of the sphere.  So one map of the sphere to `ℝ³` carries each link to a
link of `ℝ³` isotopic to it in the sphere, and it is injective on an open set around all of
them, in which the charts become orientation preserving embeddings in `ℝ³` near their compact
parts.

## Main results

* `SkeinStructure.NullType.exists_projection_charts`: the map.
-/

open Set Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace SkeinStructure.NullType

variable {ι J : Type*} {n : J → ℕ}
  (L : ∀ j, Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n j))
  {D C : ι → Set (ℝ × ℂ)} {χ : ι → ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- Finitely many links and compact parts of disjoint charts do not cover the sphere. -/
theorem exists_notMem_carrier_charts [Finite ι] [Finite J] (hD : ∀ i, IsOpen (D i))
    (hDne : ∀ i, (D i).Nonempty) (hC : ∀ i, IsCompact (C i)) (hCD : ∀ i, C i ⊆ D i)
    (hcont : ∀ i, ContinuousOn (χ i) (D i)) (hinj : ∀ i, InjOn (χ i) (D i))
    (hdisj : Pairwise fun i i' => Disjoint (χ i '' D i) (χ i' '' D i')) :
    ∃ p, (∀ j, p ∉ (L j).carrier) ∧ ∀ i, p ∉ χ i '' C i := by
  set W : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := (⋃ i, χ i '' C i)ᶜ
  have hWo : IsOpen W :=
    (isCompact_iUnion fun i => (hC i).image_of_continuousOn ((hcont i).mono (hCD i))
      ).isClosed.isOpen_compl
  have hWne : W.Nonempty := by
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
    · refine ⟨⟨EuclideanSpace.single 0 1, by simp⟩, ?_⟩
      simp [W]
    · obtain ⟨q, hq, hqC⟩ : (D i \ C i).Nonempty := by
        by_contra h
        have hsub : D i ⊆ C i := sdiff_eq_empty.1 (not_nonempty_iff_eq_empty.1 h)
        have heq : D i = univ := IsClopen.eq_univ
          ⟨by rw [hsub.antisymm (hCD i)]; exact (hC i).isClosed, hD i⟩ (hDne i)
        have hcpt : IsCompact (univ : Set (ℝ × ℂ)) := by
          have h1 : C i = univ := univ_subset_iff.1 (heq ▸ hsub)
          rw [← h1]
          exact hC i
        exact noncompact_univ (ℝ × ℂ) hcpt
      refine ⟨χ i q, fun hmem => ?_⟩
      obtain ⟨i', q', hq', he⟩ := mem_iUnion.1 hmem
      by_cases hii : i' = i
      · subst hii
        exact hqC (hinj i' (hCD i' hq') hq he ▸ hq')
      · exact (hdisj hii).ne_of_mem (mem_image_of_mem _ (hCD i' hq')) (mem_image_of_mem _ hq) he
  have hfin : ∀ s : Finset J, interior (⋃ j ∈ s, (L j).carrier) = ∅ := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s _ ih =>
      rw [Finset.set_biUnion_insert,
        interior_union_isClosed_of_interior_empty (L j).isClosed_carrier ih,
        (L j).interior_carrier_sphere]
  cases nonempty_fintype J
  obtain ⟨p, hpW, hp⟩ : ∃ p ∈ W, p ∉ ⋃ j ∈ (Finset.univ : Finset J), (L j).carrier := by
    refine not_subset.1 fun h => ?_
    have h0 := hfin Finset.univ
    rw [eq_empty_iff_forall_notMem] at h0
    exact h0 _ ((hWo.subset_interior_iff.2 h) hWne.some_mem)
  refine ⟨p, fun j hj => hp (mem_iUnion₂.2 ⟨j, Finset.mem_univ j, hj⟩), fun i hi => ?_⟩
  exact hpW (mem_iUnion.2 ⟨i, hi⟩)

/-- **Links and charts moved to `ℝ³`**: one map of the sphere to `ℝ³`, injective on an open set
`V`, carries every link to a link of `ℝ³` isotopic to it in the sphere, and near the compact
part of every chart the composed chart is smooth, injective and orientation preserving. -/
theorem exists_projection_charts [Finite ι] [Finite J] (hD : ∀ i, IsOpen (D i))
    (hDne : ∀ i, (D i).Nonempty) (hC : ∀ i, IsCompact (C i)) (hCD : ∀ i, C i ⊆ D i)
    (hsm : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (χ i) (D i))
    (hinj : ∀ i, InjOn (χ i) (D i))
    (hdisj : Pairwise fun i i' => Disjoint (χ i '' D i) (χ i' '' D i'))
    (hor : ∀ i, ∀ p ∈ D i, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt (Manifold.sphereOrientation 3) (χ i) p) :
    ∃ (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 3))
      (V : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (R : ∀ j, Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n j)) (U : ι → Set (ℝ × ℂ)),
      ContMDiff (𝓡 3) (𝓡 3) ∞ g ∧ IsOpen V ∧ InjOn g V ∧
      (∀ j, (L j).carrier ⊆ V) ∧ (∀ j c t, R j c t = g (L j c t)) ∧
      (∀ j, (L j).IsotopicB (R j).toSphere) ∧
      ∀ i, IsOpen (U i) ∧ C i ⊆ U i ∧ U i ⊆ D i ∧ χ i '' U i ⊆ V ∧
        ContDiffOn ℝ ∞ (g ∘ χ i) (U i) ∧ InjOn (g ∘ χ i) (U i) ∧
        ∀ p ∈ U i, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
          Manifold3.stdOrientationRealComplex).PreservesAt (Manifold.Orientation.euclidean 3)
            (g ∘ χ i) p := by
  obtain ⟨p, hpL, hpC⟩ := exists_notMem_carrier_charts L hD hDne hC hCD
    (fun i => (hsm i).continuousOn) hinj hdisj
  set K := (⋃ j, (L j).carrier) ∪ ⋃ i, χ i '' C i
  have hK : IsCompact K := (isCompact_iUnion fun j => (L j).isCompact_carrier).union
    (isCompact_iUnion fun i => (hC i).image_of_continuousOn ((hsm i).continuousOn.mono (hCD i)))
  have hKne : K ≠ univ := fun h => by
    rcases h ▸ mem_univ p with h' | h'
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h'
      exact hpL j hj
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h'
      exact hpC i hi
  obtain ⟨g, V, hg, hVo, hKV, hgV, hgo, hlink⟩ := Knot.Link.exists_projection_sphere hK hKne
  have hLV : ∀ j, (L j).carrier ⊆ V := fun j x hx => hKV (Or.inl (mem_iUnion.2 ⟨j, hx⟩))
  choose R hR hiso using fun j => hlink (n j) (L j) (hLV j)
  have hopen : ∀ i, IsOpen (D i ∩ χ i ⁻¹' V) := fun i =>
    (hsm i).continuousOn.isOpen_inter_preimage (hD i) hVo
  refine ⟨g, V, R, fun i => D i ∩ χ i ⁻¹' V, hg, hVo, hgV, hLV, hR, hiso, fun i =>
    ⟨hopen i, fun q hq => ⟨hCD i hq, hKV (Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ hq⟩))⟩,
      inter_subset_left, image_subset_iff.2 inter_subset_right,
      contMDiffOn_iff_contDiffOn.1 (hg.comp_contMDiffOn ((hsm i).mono inter_subset_left)),
      hgV.comp ((hinj i).mono inter_subset_left) fun q hq => hq.2, fun q hq => ?_⟩⟩
  exact (hgo _ hq.2).comp (hor i q hq.1) (hg.mdifferentiable (by simp) _)
    (((hsm i).contMDiffAt ((hD i).mem_nhds hq.1)).mdifferentiableAt (by simp))

end SkeinStructure.NullType
