/-
Deformations of the piece of a ribbon graph in a cube extend to isotopies of the graph.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Box.Deformation
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Box.Relation
import Canon.Lemmas.Skein.RibbonSkein.Proofs.ChartCube
import Canon.Lemmas.Skein.RibbonSkein.Proofs.CubeCut

/-!
# Isotopies of a ribbon graph in a cube

When the piece of a ribbon graph in an oriented coordinate cube is a diagram, a deformation of the
diagram gives an isotopy of the graph that is constant outside the cube. Here the graph and the
cube lie in one chart of space.

## Main results

* `RibbonSkein.exists_isotopic_of_isSpaceChart`: the isotopic graph.
-/

open CategoryTheory MonoidalCategory Set Filter Function RibbonGraphB
open LatticeConjectures.Skein
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace RibbonSkein

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {n : ℕ} {δ : ℝ} {r : ℝ → ℝ} {m : Bool → ℝ → ℝ}
  {τ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {P : Fin n → Diagram A B} {i₀ : Fin n} {S S' : Shape C}

/-- The change of heights keeps the distance `2 * δ` from the faces. -/
theorem IsCutHeights.near_iff (h : IsCutHeights δ r m) (hP : HasMargin δ P) (top : Bool) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : |r t - level top| ≤ 2 * δ ↔ |t - level top| ≤ 2 * δ := by
  have hδ := hP.pos
  have hδ8 := hP.le
  have hr := strictMono_of_deriv_pos h.deriv_pos
  have h1 := h.mem t
  cases top
  · have h2 := hr.le_iff_le (a := t) (b := 2 * δ)
    rw [h.eq_self _ ⟨le_rfl, by linarith⟩] at h2
    simpa [level, abs_of_pos h1.1, abs_of_nonneg ht.1] using h2
  · have h2 := hr.le_iff_le (a := 1 - 2 * δ) (b := t)
    rw [h.eq_self _ ⟨by linarith, le_rfl⟩] at h2
    simp only [level, if_true, abs_sub_comm _ (1 : ℝ), abs_of_pos (sub_pos.2 h1.2),
      abs_of_nonneg (sub_nonneg.2 ht.2)]
    constructor <;> intro h3
    · linarith [h2.1 (by linarith)]
    · linarith [h2.2 (by linarith)]

/-- A height of the cube is near a face or the change of heights is the identity near it. -/
theorem IsCutHeights.near_or (h : IsCutHeights δ r m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (∃ top, |t - level top| ≤ 2 * δ) ∨ r t = t ∧ deriv r t = 1 := by
  rcases le_or_gt t (2 * δ) with h1 | h1
  · exact .inl ⟨false, by simpa [level, abs_of_nonneg ht.1] using h1⟩
  rcases le_or_gt (1 - 2 * δ) t with h2 | h2
  · refine .inl ⟨true, ?_⟩
    rw [abs_sub_comm, level, if_pos rfl, abs_of_nonneg (sub_nonneg.2 ht.2)]
    linarith
  · have h3 : r =ᶠ[𝓝 t] id := by
      filter_upwards [Icc_mem_nhds h1 h2] with s hs using h.eq_self s hs
    exact .inr ⟨h3.self_of_nhds, by rw [h3.deriv_eq, deriv_id]⟩

variable (hS : IsCubeContent τ (P i₀) S) (hP : HasMargin δ P) (h : IsCutHeights δ r m)
  (hS' : shapeFigure S' = ({z ∈ (shapeFigure S).1 | z.1 ∉ cutCube τ r},
    {w ∈ (shapeFigure S).2 | ∀ q, w.1 q ∉ cutCube τ r}))

include hS hP h hS'

/-- **The data between the two heights and the cube meet in points of every diagram.** -/
theorem IsCubeContent.mem_map_of_mem (i : Fin n)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ (shapeFigure S').1)
    (hzτ : z.1 ∈ τ '' Icc 0 1) : z ∈ ((P i).figure.map τ).1 := by
  rw [hS'] at hz
  obtain ⟨w, hw, rfl⟩ := (hS.mem_iff z hzτ).1 hz.1
  have hδ := hP.pos
  have hδ8 := hP.le
  obtain ⟨h1, h2, h3⟩ := hP.mem i₀ w hw
  obtain ⟨hlow, hupp⟩ := h.lt hP
  have h4 : w.1.2.2 ∉ Ioo (r 0) (r 1) := fun h4 => hz.2 (hS.mem_cutCube.2
    ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩, h4⟩)
  have h5 : ∃ top, |w.1.2.2 - level top| ≤ 2 * δ := by
    refine (h.near_or h3).resolve_right fun ⟨h5, _⟩ => h4 ?_
    have hr := strictMono_of_deriv_pos h.deriv_pos
    rw [← h5]
    have h6 := h.mem w.1.2.2
    rw [h5] at h6
    exact ⟨hr h6.1, hr h6.2⟩
  obtain ⟨top, h5⟩ := h5
  exact ⟨w, (hP.mem_iff i top w h5 h3).2 ((hP.mem_iff i₀ top w h5 h3).1 hw), rfl⟩

/-- **Diagrams between the two heights fill the cube.** -/
theorem IsCubeContent.sup_map_heightMap (i : Fin n) :
    shapeFigure S' ⊔ (P i).figure.map (fun x => τ (heightMap r x)) =
      shapeFigure S' ⊔ (P i).figure.map τ := by
  have hδ := hP.pos
  have hδ8 := hP.le
  have hr := strictMono_of_deriv_pos h.deriv_pos
  have hrd : Differentiable ℝ r := h.contDiff.differentiable (by simp)
  have hmap : (P i).figure.map (fun x => τ (heightMap r x)) =
      ((P i).figure.map (heightMap r)).map τ :=
    (Figure.map_map (fun y => (hasFDerivAt_heightMap (hrd _)).differentiableAt)
      (hS.contDiff.differentiable (by simp)) _).symm
  rw [hmap]
  refine Prod.ext (Set.Subset.antisymm (union_subset subset_union_left ?_)
    (union_subset subset_union_left ?_)) (congrArg ((shapeFigure S').2 ∪ ·) ?_)
  · refine subset_union_of_subset_right (image_mono ?_) _
    rw [Figure.map_heightMap_fst _ hrd]
    rintro _ ⟨w, hw, rfl⟩
    have h3 := (hP.mem i w hw).2.2
    rcases h.near_or h3 with ⟨top, h5⟩ | ⟨h5, h6⟩
    · exact (hP.mem_iff i top (relevel _ _ w) ((h.near_iff hP top h3).2 h5)
        (Ioo_subset_Icc_self (h.mem _))).2 ((Boundary.relevel_mem_column _ (h.deriv_pos _) w).2
          ((hP.mem_iff i top w h5 h3).1 hw))
    · beta_reduce
      rwa [relevel_eq_self w h5 h6]
  · rintro _ ⟨w, hw, rfl⟩
    have h3 := (hP.mem i w hw).2.2
    rw [Prod.fst_sup, Figure.map, Figure.map_heightMap_fst _ hrd]
    rcases h.near_or h3 with ⟨top, h5⟩ | ⟨h5, h6⟩
    · have hcol := (hP.mem_iff i top w h5 h3).1 hw
      by_cases h7 : w.1.2.2 ∈ Icc (r 0) (r 1)
      · obtain ⟨t, ht, htw⟩ :=
          intermediate_value_Icc zero_le_one h.contDiff.continuous.continuousOn h7
        refine .inr ⟨w, ⟨relevel t (deriv r t)⁻¹ w, ?_, ?_⟩, rfl⟩
        · refine (hP.mem_iff i top _ ((h.near_iff hP top ht).1 (htw ▸ h5)) ht).2
            ((Boundary.relevel_mem_column _ (inv_pos.2 (h.deriv_pos _)) w).2 hcol)
        · beta_reduce
          rw [relevel_height, relevel_relevel]
          exact relevel_eq_self w htw (mul_inv_cancel₀ (h.deriv_pos t).ne')
      · left
        rw [hS']
        refine ⟨(hS.mem_iff _ ⟨w.1, (P i).figure_subset_cube.1 w hw, rfl⟩).2
          ⟨w, (hP.mem_iff i₀ top w h5 h3).2 hcol, rfl⟩, fun h8 => h7 ?_⟩
        exact Ioo_subset_Icc_self (hS.mem_cutCube.1 h8).2.2
    · exact .inr ⟨w, ⟨w, hw, relevel_eq_self w h5 h6⟩, rfl⟩
  · refine congrArg (image _) ((image_congr (g := id) ?_).trans (image_id _))
    rintro _ ⟨c, rfl⟩
    refine Prod.ext (funext fun q => ?_) rfl
    have h1 := (hP.square i c q q.2).2.2
    exact Prod.ext rfl (Prod.ext rfl (h.eq_self _ (Ioo_subset_Icc_self h1)))

omit hS hP h hS'

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M}
  {ψ β : ℝ × ℝ × ℝ → M} {N : Set (ℝ × ℝ × ℝ)}

omit [MonoidalCategory C] [RightRigidCategory C] [CompleteSpace E] [IsManifold I ∞ M] in
/-- Figures with the same part in a set and outside it are equal. -/
theorem eq_of_part_eq {F F' : ManifoldFigure C I M} {K : Set M} (h : F.part K = F'.part K)
    (h' : F.part Kᶜ = F'.part Kᶜ) : F = F' := by
  have key : ∀ {F F' : ManifoldFigure C I M}, F.part K = F'.part K → F.part Kᶜ = F'.part Kᶜ →
      F.1 ⊆ F'.1 ∧ F.2 ⊆ F'.2 := fun {F F'} h h' => by
    refine ⟨fun z hz => ?_, fun w hw => ?_⟩
    · by_cases hK : z.1 ∈ K
      · exact ((congrArg Prod.fst h).subset ⟨hz, hK⟩).1
      · exact ((congrArg Prod.fst h').subset ⟨hz, hK⟩).1
    · have hm := mem_range_self (f := w.1) ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
      by_cases hK : w.1 ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩ ∈ K
      · exact ((congrArg Prod.snd h).subset ⟨hw, _, hm, hK⟩).1
      · exact ((congrArg Prod.snd h').subset ⟨hw, _, hm, hK⟩).1
  exact Prod.ext ((key h h').1.antisymm (key h.symm h'.symm).1)
    ((key h h').2.antisymm (key h.symm h'.symm).2)

omit [MonoidalCategory C] [RightRigidCategory C] [CompleteSpace E] in
/-- The image of a figure under a chart determines the coloured points of the figure. -/
theorem mem_of_image_mem (hψ : IsSpaceChart o ψ N) {F : Figure C} (hF : ∀ z ∈ F.1, z.1 ∈ N)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z.1 ∈ N)
    (h : (⟨ψ z.1, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ z.1 z.2.1, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ z.1 z.2.2.1,
      z.2.2.2⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × C) ∈ (Figure.image I ψ F).1) :
    z ∈ F.1 := by
  obtain ⟨⟨p, v, ν, c⟩, hw, he⟩ := h
  obtain ⟨p', v', ν', c'⟩ := z
  obtain rfl : p = p' := hψ.injOn (hF _ hw) hz (congrArg Sigma.fst he)
  have hinj := (hψ.bijective_mfderiv hz).1
  obtain ⟨h4, h5⟩ := Prod.mk.inj (eq_of_heq (Sigma.mk.inj he).2)
  obtain ⟨h5, h6⟩ := Prod.mk.inj h5
  obtain rfl : v = v' := hinj h4
  obtain rfl : ν = ν' := hinj h5
  obtain rfl : c = c' := h6
  exact hw

omit [MonoidalCategory C] [RightRigidCategory C] [CompleteSpace E] in
/-- The image of a figure in a cube of a chart is the image under the chart of the figure carried
to the chart. -/
theorem image_eq_image_map_of_mem (hψ : IsSpaceChart o ψ N) (hτ : ContDiff ℝ ∞ τ)
    (hτN : ∀ x, τ x ∈ N) (hτβ : ∀ᶠ x in 𝓝ˢ (Icc 0 1), ψ (τ x) = β x) {F : Figure C}
    (hF : ∀ z ∈ F.1, z.1 ∈ Icc (0 : ℝ × ℝ × ℝ) 1)
    (hF' : ∀ w ∈ F.2, ∀ q, w.1 q ∈ Icc (0 : ℝ × ℝ × ℝ) 1) :
    Figure.image I β F = Figure.image I ψ (F.map τ) := by
  rw [image_map_of_mdifferentiableAt _ (fun z _ => hψ.mdifferentiableAt (hτN _))
    fun z _ => hτ.differentiable (by simp) _]
  refine (image_eq_of_eventuallyEq fun p hp => ?_).symm
  refine hτβ.filter_mono (nhds_le_nhdsSet ?_)
  rcases hp with ⟨z, hz, rfl⟩ | hp
  · exact hF z hz
  · obtain ⟨w, hw, q, rfl⟩ := mem_iUnion₂.1 hp
    exact hF' w hw q

omit [CompleteSpace E] in
/-- The image of a diagram in a cube of a chart is the image under the chart of the diagram
carried to the chart. -/
theorem image_eq_image_map (hψ : IsSpaceChart o ψ N) (hτ : ContDiff ℝ ∞ τ) (hτN : ∀ x, τ x ∈ N)
    (hτβ : ∀ᶠ x in 𝓝ˢ (Icc 0 1), ψ (τ x) = β x) (Q : Diagram A B) :
    Figure.image I β Q.figure = Figure.image I ψ (Q.figure.map τ) :=
  image_eq_image_map_of_mem hψ hτ hτN hτβ Q.figure_subset_cube.1 fun w hw q =>
    interior_subset (openCube_subset_interior_cube (Q.figure_subset_cube.2 w hw q))

omit [CompleteSpace E] in
/-- **A graph that shows a diagram in a cube of a chart** consists of this diagram there. -/
theorem isCubeContent_of_part_eq (hψ : IsSpaceChart o ψ N) (hτ : ContDiff ℝ ∞ τ)
    (hinj : Function.Injective τ) (hdet : ∀ x, 0 < det3 (fderiv ℝ τ x (1, 0, 0))
      (fderiv ℝ τ x (0, 1, 0)) (fderiv ℝ τ x (0, 0, 1))) (hτN : ∀ x, τ x ∈ N)
    (hτβ : ∀ᶠ x in 𝓝ˢ (Icc 0 1), ψ (τ x) = β x) (hS : S.IsLoose) (hSN : shapePoints S ⊆ N)
    {Q : Diagram A B}
    (hQ : ManifoldFigure.part (Figure.image I ψ (shapeFigure S)) (β '' Icc 0 1) =
      Figure.image I β Q.figure) : IsCubeContent τ Q S := by
  rw [image_eq_image_map hψ hτ hτN hτβ] at hQ
  have hβ : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, ψ (τ x) ∈ β '' Icc 0 1 := fun x hx =>
    ⟨x, hx, (hτβ.self_of_nhdsSet x hx).symm⟩
  have hQN : ∀ z ∈ (Q.figure.map τ).1, z.1 ∈ N := by
    rintro _ ⟨w, -, rfl⟩
    exact hτN _
  refine ⟨hτ, hinj, hdet, hS, fun z hz => ⟨fun h => ?_, fun h => ?_⟩, fun c ⟨q, hq, hqc⟩ => ?_⟩
  · have hzN := hSN (fst_mem_shapePoints h)
    obtain ⟨x, hx, hxz⟩ := hz
    exact mem_of_image_mem hψ hQN hzN ((congrArg Prod.fst hQ).subset
      ⟨mem_image_of_mem _ h, mem_of_eq_of_mem (congrArg ψ hxz.symm) (hβ x hx)⟩)
  · exact mem_of_image_mem hψ (fun z hz => hSN (fst_mem_shapePoints hz)) (hQN z h)
      ((congrArg Prod.fst hQ).superset (mem_image_of_mem _ h)).1
  · obtain ⟨x, hx, hxq⟩ := hqc
    obtain ⟨_, ⟨_, ⟨d, rfl⟩, rfl⟩, -, hs⟩ := (Set.ext_iff.1 (congrArg Prod.snd hQ)
      (ψ ∘ unitSquare.domRestrict (S.plaque c), Arrow.mk (S.colouring.coupon c))).1
      ⟨⟨_, ⟨c, rfl⟩, rfl, IsSameCoupon.refl _⟩, ψ (S.plaque c q), ⟨⟨q, hq⟩, rfl⟩, hxq ▸ hβ x hx⟩
    refine ⟨d, fun q hq => ?_⟩
    obtain ⟨q', hq'⟩ := hs.range_eq.subset (mem_range_self ⟨q, hq⟩)
    exact ⟨q', q'.2, hψ.injOn (hSN (plaque_mem_shapePoints c hq)) (hτN _) hq'.symm⟩

/-- **Isotopies in a cube of a chart.** The piece of the graph `T` in the cube `β` is the diagram
`Q`, and `T` and the cube lie in one chart of space. When `Q` is deformable to `Q'`, the graph is
isotopic to a graph with the piece `Q'` in the cube and the same part outside. -/
theorem exists_isotopic_of_isSpaceChart [T2Space M] (hψ : IsSpaceChart o ψ N)
    (hβ : IsOrientedCube o β) (hβN : β '' Icc 0 1 ⊆ ψ '' N) {T : InManifold C o}
    (hT : T.support ⊆ ψ '' N) {Q Q' : Diagram A B} (hdef : Q.IsDeformableTo Q')
    (hQ : ManifoldFigure.part T.figure (β '' Icc 0 1) = Figure.image I β Q.figure) :
    ∃ T' : InManifold C o, EmbeddedRibbonGraph.Isotopic T T' ∧
      ManifoldFigure.part T'.figure (β '' Icc 0 1) = Figure.image I β Q'.figure ∧
      ManifoldFigure.part T'.figure (β '' Icc 0 1)ᶜ =
        ManifoldFigure.part T.figure (β '' Icc 0 1)ᶜ := by
  obtain ⟨τ, hτ, hinj, hdet, hτN, hτβ⟩ := exists_chartCube hψ hβ hβN
  obtain ⟨S, hSl, hSN, hTS⟩ := exists_shape_of_support_subset hψ hT
  obtain ⟨δ, hP⟩ := exists_hasMargin ![Q, Q']
  obtain ⟨r, m, h⟩ := exists_isCutHeights hP.pos hP.le
  have hS : IsCubeContent τ (![Q, Q'] 0) S :=
    isCubeContent_of_part_eq hψ hτ hinj hdet hτN hτβ hSl hSN (hTS ▸ hQ)
  obtain ⟨S', hO, hS'⟩ := hS.exists_outer hP h
  have hσ : IsBoxes fun _ : Unit => fun x => τ (heightMap r x) :=
    ⟨fun _ => hτ.comp (contDiff_heightMap h.contDiff), fun _ => det3_comp_heightMap_pos
      (hτ.differentiable (by simp)) hdet (h.contDiff.differentiable (by simp)) h.deriv_pos,
      fun _ => (hinj.comp (injective_heightMap h.deriv_pos)).injOn, fun _ _ hne => absurd rfl hne⟩
  have hσN : ∀ _ : Unit, range (fun x => τ (heightMap r x)) ⊆ N := fun _ =>
    range_subset_iff.2 fun _ => hτN _
  have hsub : shapePoints S' ⊆ N := by
    refine Set.Subset.trans ?_ hSN
    rw [shapePoints_eq_figure, shapePoints_eq_figure, hS']
    exact union_subset_union (image_mono fun z hz => hz.1)
      (biUnion_subset_biUnion_left fun w hw => hw.1)
  have hfig : ∀ i, shapeFigure S' ⊔
      ⨆ _ : Unit, (![Q, Q'] i).figure.map (fun x => τ (heightMap r x)) =
        shapeFigure S' ⊔ (![Q, Q'] i).figure.map τ := fun i => by
    rw [iSup_const, hS.sup_map_heightMap hP h hS']
  have hcube : (ψ ∘ τ) '' Icc 0 1 = β '' Icc 0 1 :=
    image_congr fun x hx => hτβ.self_of_nhdsSet x hx
  -- the parts of the graphs
  have hpart : ∀ i {F : ManifoldFigure C I M},
      F = Figure.image I ψ (shapeFigure S' ⊔ (![Q, Q'] i).figure.map τ) →
      ManifoldFigure.part F (β '' Icc 0 1) = Figure.image I β (![Q, Q'] i).figure ∧
        ManifoldFigure.part F (β '' Icc 0 1)ᶜ =
          ManifoldFigure.part (Figure.image I ψ (shapeFigure S')) (β '' Icc 0 1)ᶜ := by
    intro i F hF
    have h1 := hψ.part_of_figure_eq hτ (range_subset_iff.2 hτN) (G := shapeFigure S')
      (fun z hz => hsub (fst_mem_shapePoints hz)) ?_ (Λ := ![Q, Q'] i)
      (fun z hz hzτ => hS.mem_map_of_mem hP h hS' i hz hzτ) ?_ hF
    · rw [hcube] at h1
      refine ⟨h1.1.trans ?_, h1.2⟩
      rw [image_eq_image_map hψ hτ hτN hτβ, image_map_of_mdifferentiableAt _
        (fun z _ => hψ.mdifferentiableAt (hτN _)) fun z _ => hτ.differentiable (by simp) _]
    · rintro _ ⟨c, rfl⟩ _ ⟨q, rfl⟩
      exact hsub (plaque_mem_shapePoints c q.2)
    · intro w hw
      rw [hS'] at hw
      refine disjoint_left.2 ?_
      rintro _ ⟨q, rfl⟩ hq
      exact hw.2 q (hS.square_mem_cutCube hP h hw.1 ⟨q, hq⟩ q)
  have hmem : ∀ p ∈ cutCube τ r, ψ p ∈ β '' Icc 0 1 := fun p hp => by
    obtain ⟨x, hx, rfl⟩ := h.cutCube_subset hp
    exact hcube ▸ mem_image_of_mem (ψ ∘ τ) hx
  have hout : ManifoldFigure.part T.figure (β '' Icc 0 1)ᶜ =
      ManifoldFigure.part (Figure.image I ψ (shapeFigure S')) (β '' Icc 0 1)ᶜ := by
    rw [hTS, hS']
    refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun w => ⟨?_, ?_⟩)
    · rintro ⟨⟨z, hz, rfl⟩, hzK⟩
      exact ⟨⟨z, ⟨hz, fun hzc => hzK (hmem _ hzc)⟩, rfl⟩, hzK⟩
    · rintro ⟨⟨z, hz, rfl⟩, hzK⟩
      exact ⟨⟨z, hz.1, rfl⟩, hzK⟩
    · rintro ⟨⟨w₀, hw₀, hc, hs⟩, x, hx, hxK⟩
      refine ⟨⟨w₀, ⟨hw₀, fun q hq => hxK ?_⟩, hc, hs⟩, x, hx, hxK⟩
      obtain ⟨q', rfl⟩ := hs.range_eq.subset hx
      exact hmem _ (hS.square_mem_cutCube hP h hw₀ ⟨q, h.cutCube_subset hq⟩ q')
    · rintro ⟨⟨w₀, hw₀, hw⟩, hwK⟩
      exact ⟨⟨w₀, hw₀.1, hw⟩, hwK⟩
  have hTF : T.figure = Figure.image I ψ (shapeFigure S' ⊔ (![Q, Q'] 0).figure.map τ) := by
    obtain ⟨h1, h2⟩ := hpart 0 rfl
    exact eq_of_part_eq (hQ.trans h1.symm) (hout.trans h2.symm)
  obtain ⟨R, hR, hRfig⟩ := exists_isLoose_boxes hσ hO fun _ => Q'
  obtain ⟨T', hT'⟩ := exists_looseGraph hψ hR (shapePoints_subset_of_figure_eq hRfig hsub fun j =>
    (image_subset_range _ _).trans (hσN j))
  rw [hRfig] at hT'
  obtain ⟨h1, h2⟩ := hpart 1 (hT'.trans (congrArg _ (hfig 1)))
  exact ⟨T', (isLooseIsotopic_boxes hψ hσ hσN hO hsub (subset_univ _) (fun _ => subset_univ _)
    (fun _ => hdef) (hTF.trans (congrArg _ (hfig 0).symm)) hT').isotopic, h1, h2.trans hout.symm⟩

end RibbonSkein

end
