import Canon.Other.Proofs.Knot.Sphere.KnotGroup
import Canon.Other.Proofs.Lemmas.Knot.ComplementConnected
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.PointAtInfinity
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CutTailHalves
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SimplicialCells
import Canon.Other.Proofs.Lemmas.Manifold.Triangulation.BarycentricCells
import Canon.Other.Proofs.Lemmas.Manifold.Triangulation.CellsInSimplex
import Canon.Other.Proofs.Lemmas.Manifold.Triangulation.FullSubcomplexRetraction

/-!
# The arcs of a cut in space

When the complement of the subcomplex of the circles is a copy of that of a link in the sphere,
a cut along the circles has its arcs to the cells off them from one point of space, in any
path-connected region of space that holds the centres. Their signed sum is then, less the halves
of the edges at the tails, an Euler chain of the structure of the spider.

## Main results

* `Canon.SmoothTriangulation.exists_circleCut_space_arcs`
-/

noncomputable section

open Set Topology Function
open scoped Manifold

namespace Canon

/-- The complement of a link in space is a copy of a part of that in the sphere. -/
theorem Link.isEmbedding_complementMap (L : Link) : IsEmbedding L.complementMap :=
  .of_comp L.complementMap.continuous continuous_subtype_val
    (isOpenEmbedding_toSphereThree.isEmbedding.comp IsEmbedding.subtypeVal)

namespace SmoothTriangulation

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] [CWComplex (univ : Set M)]
  [RelCWComplex.Finite (univ : Set M)] {T : SmoothTriangulation 3 M}
  (cell : (Σ n, Cell M n) ≃ {s // s ∈ T.complex.faces})
  (hcell : ∀ a, (cell a).1.card = a.1 + 1 ∧
    RelCWComplex.openCell a.1 a.2 = T.openSimplexImage (cell a).1)
  {C : Finset (Fin T.numVertices)} {L : Link}

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] [RelCWComplex.Finite (univ : Set M)] in
include hcell in
/-- A cell lies off the circles when its simplex is no part of their subcomplex. -/
theorem offCircles_iff {m : ℕ} {δ : Fin m → C(Circle, M)}
    {Q : Fin m → Finset (Fin T.numVertices)} (hQ : ∀ i, range (δ i) = T.simplex (Q i))
    (hC : ∀ t ∈ T.complex.faces, t ⊆ C ↔ ∃ i, t ⊆ Q i) (b : Σ n, Cell M n) :
    EulerSpider.CircleCut.OffCircles δ b ↔ ¬(cell b).1 ⊆ C := by
  refine ⟨fun hb hbC => ?_, fun hb k hk => ?_⟩
  · obtain ⟨i, hi⟩ := (hC _ (cell b).2).1 hbC
    refine hb i ?_
    rw [hQ, (hcell b).2]
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, closedSimplex_mono hi hz.1, rfl⟩
  · rw [hQ] at hk
    have hc := (Triangulation.mem_simplex_iff_weights _).1 (hk (cellCenter_mem_openCell b))
    obtain ⟨z, hz, hzb⟩ := (hcell b).2.subset (cellCenter_mem_openCell b)
    refine hb ((hC _ (cell b).2).2 ⟨k, fun v hv => ?_⟩)
    by_contra hvQ
    have h0 := hc.2 v hvQ
    rw [← hzb] at h0
    simp only [Triangulation.weights, Homeomorph.symm_apply_apply] at h0
    exact (hz.2 v hv).ne' h0

include hcell in
/-- **The arcs of a cut in space.** -/
theorem exists_circleCut_space_arcs (e : ↥(L.sphereImage)ᶜ ≃ₜ ↥(T.simplex C)ᶜ)
    (pt : {s // s ∈ T.complex.faces} → ↥(T.simplex C)ᶜ)
    (hpt : ∀ b : Σ n, Cell M n, ¬(cell b).1 ⊆ C → (pt (cell b) : M) = cellCenter b.1 b.2)
    {m : ℕ} (δ : Fin m → C(Circle, M)) (hδ : ∀ k, Injective (δ k))
    (hdisj : Pairwise fun k l => Disjoint (range (δ k)) (range (δ l)))
    {Q : Fin m → Finset (Fin T.numVertices)} (hQ : ∀ i, range (δ i) = T.simplex (Q i))
    (hC : ∀ t ∈ T.complex.faces, t ⊆ C ↔ ∃ i, t ⊆ Q i)
    {U : Set ↥L.complement} (hU : IsPathConnected U) {y₀ : ↥L.complement} (hy₀ : y₀ ∈ U)
    (hcen : ∀ b : Σ n, Cell M n, ¬(cell b).1 ⊆ C →
      ∃ z ∈ U, e (L.complementMap z) = pt (cell b))
    (s₀ : EulerSpider M (e (L.complementMap y₀) : M)) :
    ∃ s : EulerSpider M (e (L.complementMap y₀) : M), Nonempty (s.CircleCut δ) ∧
      ∃ (e₀ : {b : Σ n, Cell M n // ¬(cell b).1 ⊆ C} → ↥L.complement)
        (hend : ∀ b, e (L.complementMap (e₀ b)) = pt (cell b.1)) (r : ∀ b, Path y₀ (e₀ b)),
        (∀ b, s.arc b.1 = Path.Homotopic.Quotient.mk (((r b).map
          (continuous_subtype_val.comp (e.continuous.comp L.complementMap.continuous))).cast
            rfl ((hpt b.1 b.2).symm.trans (congrArg Subtype.val (hend b).symm)))) ∧
        ∀ b t, r b t ∈ U := by
  let g : ↥L.complement → M := fun z => (e (L.complementMap z) : M)
  have hg : IsEmbedding g :=
    IsEmbedding.subtypeVal.comp (e.isEmbedding.comp L.isEmbedding_complementMap)
  have hoff : ∀ b : Σ n, Cell M n, EulerSpider.CircleCut.OffCircles δ b → ¬(cell b).1 ⊆ C :=
    fun b => (offCircles_iff cell hcell hQ hC b).1
  obtain ⟨s, hcut, harc⟩ := EulerSpider.CircleCut.exists_circleCut_arc_mem
    (fun n hn => isEmpty_cell_of_three_lt hn) hδ hdisj
    (fun k a ha => hQ k ▸ openCell_subset_simplex ⟨cell, hcell⟩ (Q k) (hQ k ▸ ha)) s₀
    (hU.image (hg.continuous)) (mem_image_of_mem g hy₀) fun a ha => by
      obtain ⟨z, hz, hze⟩ := hcen a (hoff a ha)
      exact ⟨z, hz, (congrArg Subtype.val hze).trans (hpt a (hoff a ha))⟩
  have hlift : ∀ b : {b : Σ n, Cell M n // ¬(cell b).1 ⊆ C}, ∃ (z : ↥L.complement)
      (hz : e (L.complementMap z) = pt (cell b.1)) (r : Path y₀ z),
      s.arc b.1 = Path.Homotopic.Quotient.mk ((r.map
        (continuous_subtype_val.comp (e.continuous.comp L.complementMap.continuous))).cast
          rfl ((hpt b.1 b.2).symm.trans (congrArg Subtype.val hz.symm))) ∧ ∀ t, r t ∈ U := by
    intro b
    obtain ⟨γ, hγ, hγU⟩ := harc b.1 ((offCircles_iff cell hcell hQ hC b.1).2 b.2)
    choose r hrU hr using hγU
    have hrc : Continuous r := hg.continuous_iff.2
      ((show g ∘ r = γ from funext hr) ▸ γ.continuous)
    refine ⟨r 1, Subtype.ext (((hr 1).trans γ.target).trans (hpt b.1 b.2).symm),
      { toFun := r, continuous_toFun := hrc,
        source' := hg.injective ((hr 0).trans γ.source), target' := rfl },
      hγ.symm.trans (congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => (hr t).symm))),
      hrU⟩
  choose e₀ hend r harc hrU using hlift
  exact ⟨s, hcut, e₀, hend, r, harc, hrU⟩

end SmoothTriangulation

end Canon

end
