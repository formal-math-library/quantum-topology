/-
The figure of the graph of a drawing: empty figures, and the ribbon under a meridian.
-/
import Canon.RibbonGraph.Meridian
import Canon.Lemmas.RibbonGraph.Carries
import Canon.Lemmas.RibbonGraph.Edge
import Canon.Lemmas.RibbonGraph.InManifold
import Canon.Lemmas.RibbonGraph.InManifoldMap

/-!
# The figure of the graph of a drawing

* `RibbonGraphB.Figure.image_empty`: the image in a manifold of the empty figure is empty.
* `RibbonGraphB.Figure.image_diffeomorph_comp`: the image of a figure of space under a map
  followed by a diffeomorphism is the image under the diffeomorphism of its image under the map,
  whatever the map.
* `RibbonGraphB.InManifold.mapDiffeomorph_figure_eq_image`: the image under a diffeomorphism of
  a ribbon graph whose figure is the image of a figure of space.
* `RibbonGraphB.InManifold.Carries.figure_eq_image`: the same for any ribbon graph onto which a
  diffeomorphism carries the given one.
* `RibbonGraphB.InManifold.IsMeridian.of_carries`: an orientation-preserving diffeomorphism that
  carries a ribbon graph onto another one takes the meridians of an edge of the first to
  meridians of the image of the edge.
* `RibbonGraphB.InManifold.strands_eq_empty_of_support_eq_empty`,
  `RibbonGraphB.InManifold.not_isMeridian_of_strands_eq_empty`: a ribbon graph without points has
  no ribbon, and a ribbon graph without ribbons has no meridian.
* `RibbonGraphB.InManifold.Drawing.exists_strand_of_mem_strands`: a coloured point of the graph
  of a drawing is the image of a point of a ribbon of the diagram, with its colour.
* `RibbonGraphB.InManifold.Drawing.exists_ribbon_of_isMeridian`: a meridian of the graph of a
  drawing is a meridian of the edge of a ribbon of the diagram, of the same colour.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Manifold

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

omit [MonoidalCategory C] [RightRigidCategory C] [IsManifold I ∞ M] in
/-- The image in a manifold of the figure without ribbons and coupons has no ribbon and no
coupon. -/
theorem Figure.image_empty (ψ : ℝ × ℝ × ℝ → M) :
    Figure.image I ψ ((∅, ∅) : Figure C) = (∅, ∅) := by
  refine Prod.ext (Set.image_empty _) (eq_empty_of_forall_notMem ?_)
  rintro w ⟨w₀, hw₀, -⟩
  exact hw₀

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace H' M'] [IsManifold I' ∞ M'] {o' : Manifold.Orientation I' M'}

omit [MonoidalCategory C] [RightRigidCategory C] [IsManifold I ∞ M] [IsManifold I' ∞ M'] in
/-- **The image of a figure under a map followed by a diffeomorphism.**  The image in `M'` of a
figure of space under `ψ ∘ f`, for a diffeomorphism `ψ : M → M'`, is the image under `ψ` of its
image in `M` under `f`: points are moved by `ψ`, vectors by its differential, and squares by
composition with `ψ`.  Nothing is asked of `f`: where `f` is not differentiable, neither is
`ψ ∘ f`, and both differentials vanish. -/
theorem Figure.image_diffeomorph_comp (f : ℝ × ℝ × ℝ → M) (ψ : M ≃ₘ^∞⟮I, I'⟯ M')
    (F : Figure C) :
    Figure.image I' (ψ ∘ f) F =
      ((fun z => ⟨ψ z.1, mfderiv I I' ψ z.1 z.2.1, mfderiv I I' ψ z.1 z.2.2.1, z.2.2.2⟩) ''
          (Figure.image I f F).1,
        (fun w => (ψ ∘ w.1, w.2)) '' (Figure.image I f F).2) := by
  refine Prod.ext ?_ ?_
  · show _ '' F.1 = _ '' (_ '' F.1)
    rw [image_image]
    refine image_congr fun z _ => ?_
    by_cases hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) I f z.1
    · rw [mfderiv_comp z.1 (ψ.mdifferentiable (by simp) _) hf]
      rfl
    · have hψf : ¬ MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) I' (ψ ∘ f) z.1 := by
        intro h
        refine hf ?_
        have h1 := (ψ.symm.mdifferentiable (by simp) (ψ (f z.1))).comp z.1 h
        have h2 : ψ.symm ∘ (ψ ∘ f) = f := funext fun q => ψ.symm_apply_apply (f q)
        rwa [h2] at h1
      rw [mfderiv_zero_of_not_mdifferentiableAt hψf]
      refine sigma_tangent_ext rfl ?_
      show ((0 : E'), (0 : E'), z.2.2.2) = _
      rw [mfderiv_zero_of_not_mdifferentiableAt hf]
      exact Prod.ext (map_zero _).symm (Prod.ext (map_zero _).symm rfl)
  · ext w
    simp only [Figure.image, mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨w₀, hw₀, hcol, ρ, hρ, hb, hm⟩
      refine ⟨((f ∘ w₀.1) ∘ ρ, w.2), ⟨w₀, hw₀, hcol, ρ, fun q => rfl, hb, hm⟩, ?_⟩
      exact Prod.ext (funext fun q => (hρ q).symm) rfl
    · rintro ⟨w', ⟨w₀, hw₀, hcol, hs⟩, rfl⟩
      exact ⟨w₀, hw₀, hcol, hs.comp_left ψ⟩

namespace InManifold

/-- The image under an orientation-preserving diffeomorphism `ψ` of a ribbon graph whose figure
is the image of a figure of space under a map `f` has, as its figure, the image of that figure
under `ψ ∘ f`. -/
theorem mapDiffeomorph_figure_eq_image {T : InManifold C o} {f : ℝ × ℝ × ℝ → M} {F : Figure C}
    (h : T.figure = Figure.image I f F) (ψ : M ≃ₘ^∞⟮I, I'⟯ M') (hψ : o.Preserves o' ψ) :
    (T.mapDiffeomorph ψ hψ).figure = Figure.image I' (ψ ∘ f) F := by
  rw [Figure.image_diffeomorph_comp, ← h]
  rfl

/-- If a diffeomorphism `ψ` carries the ribbon graph `T`, whose figure is the image of a figure
of space under a map `f`, onto the ribbon graph `T'`, then the figure of `T'` is the image of
that figure under `ψ ∘ f`. -/
theorem Carries.figure_eq_image {T : InManifold C o} {T' : InManifold C o'}
    {ψ : M ≃ₘ^∞⟮I, I'⟯ M'} (hC : T.Carries ψ T') {f : ℝ × ℝ × ℝ → M} {F : Figure C}
    (h : T.figure = Figure.image I f F) : T'.figure = Figure.image I' (ψ ∘ f) F := by
  rw [Figure.image_diffeomorph_comp, ← h]
  exact Prod.ext (carries_iff.1 hC).1 (carries_iff.1 hC).2

/-- **Meridians go to meridians.**  If an orientation-preserving diffeomorphism `ψ` carries the
ribbon graph `T` onto the ribbon graph `T'`, the image under `ψ` of a meridian of an edge `e`
of `T` is a meridian of the edge `ψ '' e` of `T'`: the image of the disc is a disc that meets
`T'` once, and the edge crosses it in the same direction. -/
theorem IsMeridian.of_carries {T : InManifold C o} {T' : InManifold C o'}
    {ψ : M ≃ₘ^∞⟮I, I'⟯ M'} (hψ : o.Preserves o' ψ) (hC : T.Carries ψ T') {e : Set M}
    {μ : C(Circle, ↥(T.support)ᶜ)} (h : T.IsMeridian e μ) (μ' : C(Circle, ↥(T'.support)ᶜ))
    (hμ' : ∀ z, (μ' z : M') = ψ (μ z)) : T'.IsMeridian (ψ '' e) μ' := by
  obtain ⟨N, β, hN, hdisc, hβ, hinj, ho, hmeet, ⟨X, a, ν, he, hxe, ha, hmem⟩, hμ⟩ := h
  have h0 : (0 : ℝ × ℝ × ℝ) ∈ N := hdisc 0 (by simp)
  have hd : ∀ p ∈ N, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) I β p := fun p hp =>
    (hβ.contMDiffAt (hN.mem_nhds hp)).mdifferentiableAt (by simp)
  refine ⟨N, ψ ∘ β, hN, hdisc, ψ.contMDiff.comp_contMDiffOn hβ, ψ.injective.comp_injOn hinj,
    fun p hp => (hψ _).comp (ho p hp) (ψ.mdifferentiable (by simp) _) (hd p hp), ?_, ?_, ?_⟩
  · intro w hw hmem'
    rw [← hC.image_support] at hmem'
    obtain ⟨q, hq, hqe⟩ := hmem'
    exact hmeet w hw (ψ.injective hqe ▸ hq)
  · refine ⟨X, a, mfderiv I I' ψ (β 0) ν, he.image hψ hC, ⟨β 0, hxe, rfl⟩, ha, ?_⟩
    rw [hC.1]
    refine ⟨⟨β 0, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I β 0 a, ν, X⟩, hmem, ?_⟩
    refine sigma_tangent_ext rfl (Prod.ext ?_ rfl)
    show mfderiv I I' ψ (β 0) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I β 0 a) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I' (ψ ∘ β) 0 a
    rw [mfderiv_comp 0 (ψ.mdifferentiable (by simp) _) (hd 0 h0)]
    rfl
  · intro z
    rw [hμ' z, hμ z]
    rfl

/-- A ribbon graph without points has no ribbon. -/
theorem strands_eq_empty_of_support_eq_empty (T : InManifold C o) (h : T.support = ∅) :
    T.strands = ∅ := by
  have h1 := T.support_eq_figure
  rw [h] at h1
  exact image_eq_empty.1 (union_empty_iff.1 h1.symm).1

/-- A ribbon graph without ribbons has no meridian. -/
theorem not_isMeridian_of_strands_eq_empty {T : InManifold C o} (h : T.strands = ∅) (e : Set M)
    (μ : C(Circle, ↥(T.support)ᶜ)) : ¬ T.IsMeridian e μ := by
  rintro ⟨N, β, -, -, -, -, -, -, ⟨X, a, ν, -, -, -, hmem⟩, -⟩
  rw [h] at hmem
  exact hmem

/-- A coloured point of the graph of a drawing is the image of a point of a ribbon of the
diagram, and its colour is the colour of that ribbon. -/
theorem Drawing.exists_strand_of_mem_strands (P : Drawing C o)
    {z : Σ x : M, TangentSpace I x × TangentSpace I x × C} (hz : z ∈ P.graph.strands) :
    ∃ (ρ : Fin P.diagram.graph.ribbons) (s : ℝ), s ∈ Icc (0 : ℝ) 1 ∧
      z.1 = P.chart (P.diagram.strand ρ s) ∧ z.2.2.2 = P.diagram.colouring.ribbon ρ := by
  obtain ⟨z₀, ⟨ρ, s, hs, a, -, b, -, c, rfl⟩, rfl⟩ := hz
  exact ⟨ρ, s, hs, rfl, rfl⟩

/-- A meridian of an edge of the graph of a drawing is a meridian of the edge that a ribbon of
the diagram draws, and the colour of that ribbon is the colour of the edge. -/
theorem Drawing.exists_ribbon_of_isMeridian (P : Drawing C o) {e : Set M} {X : C}
    (he : P.graph.IsEdge e X) {μ : C(Circle, ↥(P.graph.support)ᶜ)}
    (h : P.graph.IsMeridian e μ) :
    ∃ ρ, P.diagram.colouring.ribbon ρ = X ∧ P.graph.IsMeridian (P.edge ρ) μ := by
  obtain ⟨N, β, hN, hdisc, hβ, hinj, ho, hmeet, ⟨X', a, ν, he', hxe, ha, hmem⟩, hμ⟩ := h
  obtain rfl := he'.colour_eq he
  obtain ⟨ρ, hρ, hc⟩ := P.exists_mem_edge_of_mem_strands hmem
  exact ⟨ρ, hc.symm, N, β, hN, hdisc, hβ, hinj, ho, hmeet,
    ⟨X', a, ν, (show P.diagram.colouring.ribbon ρ = X' from hc.symm) ▸ P.isEdge ρ, hρ, ha,
      hmem⟩, hμ⟩

end InManifold

end RibbonGraphB
