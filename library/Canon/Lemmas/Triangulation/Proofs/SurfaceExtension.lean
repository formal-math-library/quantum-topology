/-
A triangulation of the boundary of a surface extends over the surface.
-/
import Canon.Bridge.Proofs.MarkedSkein.SmoothModel.Atlas
import Canon.Bridge.Proofs.MarkedSkein.SmoothModel.Compatible
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.Proofs.Extension
import Canon.Lemmas.Triangulation.CurveVertex

/-!
# Extending a triangulation of the boundary of a surface

A triangulation of the boundary of a compact topological surface extends to one of the surface, with
the order of its vertices kept, the boundary a full subcomplex and every point kept.

Route: the surface is pushed out into its collar extension; there the coordinates along the edges of
the boundary and the height are a smooth family of charts, which extends over the surface.  In this
smooth structure the edges are smooth, and Whitehead's triangulation relative to the boundary
applies.

## Main results

* `TriangulationB.exists_surface_extension`
-/

open Set Filter Topology Function AbstractSimplicialComplex Canon Canon.OpenCollarExtension
open ShortProofs.TuraevViroExtended
open scoped Manifold ContDiff

noncomputable section

namespace TriangulationB

/-- The coordinates along the edges at two vertices of a triangulated curve differ by a translation
or a reflection. -/
private theorem exists_affine_change {ι : Type*} [Fintype ι] {K : AbstractSimplicialComplex ι}
    {a b : ι → ι} (hav : ∀ v, a v ≠ v) (hbv : ∀ v, b v ≠ v) (hab : ∀ v, a v ≠ b v)
    (hs : ∀ v, ∀ s ∈ K.faces, v ∈ s → (∀ i ∈ s, i = v ∨ i = a v) ∨ ∀ i ∈ s, i = v ∨ i = b v)
    (v w : ι) : ∃ σ τ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ x ∈ K.openStarB v, x ∈ K.openStarB w →
      (x : ι → ℝ) (b w) - (x : ι → ℝ) (a w) = σ * ((x : ι → ℝ) (b v) - (x : ι → ℝ) (a v)) + τ := by
  classical
  by_cases hvw : v = w
  · subst hvw
    exact ⟨1, 0, Or.inl rfl, fun x _ _ => by ring⟩
  -- the coordinate at `v` of a point of the edge from `v` to `w`
  have key : ∀ v w, v ≠ w → ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ x ∈ K.openStarB v, x ∈ K.openStarB w →
      (x : ι → ℝ) (b v) - (x : ι → ℝ) (a v) = ε * (x : ι → ℝ) w := by
    intro v w hvw
    refine ⟨if w = b v then 1 else -1, by split_ifs <;> simp, fun x hx hx' => ?_⟩
    obtain ⟨s, hsf, hxs⟩ := mem_iUnion₂.1 x.2
    have hv : v ∈ s := mem_of_mem_closedFace_of_ne_zero hxs (ne_of_gt hx)
    have hw : w ∈ s := mem_of_mem_closedFace_of_ne_zero hxs (ne_of_gt hx')
    rcases hs v s hsf hv with h | h
    · have hwa : w = a v := (h w hw).resolve_left (Ne.symm hvw)
      have hb0 : (x : ι → ℝ) (b v) = 0 := hxs.2 _ fun hb => (h _ hb).elim (hbv v) (hab v).symm
      rw [hb0, if_neg (by rw [hwa]; exact hab v), hwa]
      ring
    · have hwb : w = b v := (h w hw).resolve_left (Ne.symm hvw)
      have ha0 : (x : ι → ℝ) (a v) = 0 := hxs.2 _ fun ha => (h _ ha).elim (hav v) (hab v)
      rw [ha0, if_pos hwb, hwb]
      ring
  obtain ⟨ε, hε, h1⟩ := key v w hvw
  obtain ⟨ε', hε', h2⟩ := key w v (Ne.symm hvw)
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  refine ⟨-(ε' * ε), ε', ?_, fun x hx hx' => ?_⟩
  · rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> norm_num
  · obtain ⟨s, hsf, hxs⟩ := mem_iUnion₂.1 x.2
    have hv : v ∈ s := mem_of_mem_closedFace_of_ne_zero hxs (ne_of_gt hx)
    have hw : w ∈ s := mem_of_mem_closedFace_of_ne_zero hxs (ne_of_gt hx')
    have hsum : (x : ι → ℝ) v + (x : ι → ℝ) w = 1 := by
      rw [← hxs.1.2, ← Finset.sum_pair hvw]
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hxs.2 i fun his => hi ?_
      rcases hs v s hsf hv with h | h
      · have hwa := (h w hw).resolve_left (Ne.symm hvw)
        simpa [hwa] using h i his
      · have hwa := (h w hw).resolve_left (Ne.symm hvw)
        simpa [hwa] using h i his
    rw [h2 x hx' hx, h1 x hx hx', show (x : ι → ℝ) v = 1 - (x : ι → ℝ) w by linarith]
    linear_combination (ε' * (x : ι → ℝ) w) * hε2

variable {X : Type} [TopologicalSpace X]

/-- The chart of the pushed collar by a coordinate of the boundary and one less the height. -/
private def rimChart (Ψ : OpenCollarExtension 2 X ≃ₜ OpenCollarExtension 2 X)
    (d : OpenPartialHomeomorph (manifoldBoundary 2 X) ℝ) (b₀ : manifoldBoundary 2 X) :
    OpenPartialHomeomorph (OpenCollarExtension 2 X) ℂ :=
  (Ψ.toOpenPartialHomeomorph.trans ((collarLevel b₀).trans
    (d.prod (OpenPartialHomeomorph.refl ℝ)))).transHomeomorph
      Complex.equivRealProdCLM.symm.toHomeomorph

private theorem rimChart_source_apply {Ψ : OpenCollarExtension 2 X ≃ₜ OpenCollarExtension 2 X}
    {d : OpenPartialHomeomorph (manifoldBoundary 2 X) ℝ} {b₀ : manifoldBoundary 2 X}
    {p : OpenCollarExtension 2 X} (hp : p ∈ (rimChart Ψ d b₀).source) :
    ∃ hb : (Ψ p).1.1 ∈ manifoldBoundary 2 X, (⟨_, hb⟩ : manifoldBoundary 2 X) ∈ d.source ∧
      (rimChart Ψ d b₀ p).re = d ⟨_, hb⟩ ∧ (rimChart Ψ d b₀ p).im = 1 - (Ψ p).1.2 := by
  obtain ⟨-, h1, h2, -⟩ := hp
  have h1' : (Ψ p).1.2 ∈ Ioo (0 : ℝ) 2 := h1
  have hb : (Ψ p).1.1 ∈ manifoldBoundary 2 X := (Ψ p).2.elim (fun h => absurd h h1'.1.ne') And.left
  have h3 : (collarLevel b₀ (Ψ p)).1 = ⟨_, hb⟩ := dif_pos hb
  exact ⟨hb, h3 ▸ h2, congrArg d h3, rfl⟩

/-- **Extending a triangulation of the boundary of a surface.** A triangulation of the boundary of a
compact topological surface extends to one of the surface, with the order of the vertices kept, full
and pointwise. -/
theorem exists_surface_extension [CompactSpace X] {Y : Type} [TopologicalSpace Y]
    (hX : TopManifold.IsTopologicalManifold 2 X) (TY : TriangulationB Y) {j : Y → X}
    (hj : IsEmbedding j) (hjb : range j = TopManifold.boundary 2 X) :
    ∃ (T : TriangulationB X) (e : Fin TY.numVertices ↪ Fin T.numVertices),
      (∀ a b, a < b → e a < e b) ∧ (∀ t, t.map e ∈ T.faces ↔ t ∈ TY.faces) ∧
        ∀ (y : TY.complex.stdRealization) (y' : T.complex.stdRealization),
          (∀ v, (y' : Fin T.numVertices → ℝ) (e v) = (y : Fin TY.numVertices → ℝ) v) →
            T.toHomeomorph y' = j (TY.toHomeomorph y) := by
  have := hX.t2Space
  have h := hX.toOther
  set K := TY.complex
  let e₁ : K.stdRealization ≃ₜ manifoldBoundary 2 X := TY.toHomeomorph.trans
    (hj.toHomeomorph.trans (Homeomorph.setCongr (hjb.trans hX.boundary_eq_other)))
  have hK : ∀ x : K.stdRealization, ∃ e : OpenPartialHomeomorph K.stdRealization ℝ,
      x ∈ e.source := by
    intro x
    let e₀ : K.stdRealization ≃ₜ TopManifold.boundary 2 X :=
      TY.toHomeomorph.trans (hj.toHomeomorph.trans (Homeomorph.setCongr hjb))
    obtain ⟨c, hc⟩ := TopManifold.exists_chart_boundary (n := 1) (e₀ x)
    exact ⟨(e₀.toOpenPartialHomeomorph.trans c).transHomeomorph
      ((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ)),
      ⟨trivial, hc⟩⟩
  choose a b hav hbv hab hs c hcs hcv using exists_edgeChart hK
  obtain ⟨Ψ, hΨb, hΨr⟩ := exists_push_one h
  let d : Fin TY.numVertices → OpenPartialHomeomorph (manifoldBoundary 2 X) ℝ := fun v =>
    e₁.symm.toOpenPartialHomeomorph.trans (c v)
  let 𝒜₀ : Set (OpenPartialHomeomorph (OpenCollarExtension 2 X) ℂ) :=
    {χ | ∃ v b₀, χ = rimChart Ψ (d v) b₀}
  have h𝒜₀ : IsSmoothFamily 𝒜₀ := by
    refine isSmoothFamily_of_agreesAffinely ?_
    rintro _ ⟨v, b₀, rfl⟩ _ ⟨w, b₁, rfl⟩ p hp hp'
    obtain ⟨σ, τ, hσ, hστ⟩ := exists_affine_change hav hbv hab hs v w
    obtain ⟨A, hA⟩ : ∃ A : ℂ ≃L[ℝ] ℂ, ∀ z, A z = ⟨σ * z.re, z.im⟩ := by
      rcases hσ with rfl | rfl
      · exact ⟨.refl ℝ ℂ, fun z => Complex.ext (one_mul _).symm rfl⟩
      · exact ⟨Complex.conjCLE.trans (.neg ℝ), fun z => Complex.ext (by simp) (by simp)⟩
    refine ⟨A, τ, ?_⟩
    filter_upwards [(rimChart Ψ (d v) b₀).open_source.mem_nhds hp,
      (rimChart Ψ (d w) b₁).open_source.mem_nhds hp'] with q hq hq'
    obtain ⟨hb, ⟨-, hqv⟩, hre, him⟩ := rimChart_source_apply hq
    obtain ⟨hb', ⟨-, hqw⟩, hre', him'⟩ := rimChart_source_apply hq'
    have hqv' : e₁.symm ⟨_, hb⟩ ∈ (c v).source := hqv
    have hqw' : e₁.symm ⟨_, hb⟩ ∈ (c w).source := hqw
    rw [hcs] at hqv' hqw'
    refine Complex.ext ?_ ?_
    · rw [hre', hA, Complex.add_re, Complex.ofReal_re, hre]
      exact (hcv w _).trans ((hστ _ hqv' hqw').trans (by rw [← hcv v]; rfl))
    · rw [him', hA, Complex.add_im, Complex.ofReal_im, him, add_zero]
  have hrim : ∀ p ∈ incl 2 X '' manifoldBoundary 2 X, ∃ χ ∈ 𝒜₀, p ∈ χ.source := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨v, hv⟩ := K.exists_mem_openStar (e₁.symm ⟨x, hx⟩)
    have h1 := hΨb x hx
    have h2 : (collarLevel ⟨x, hx⟩ (Ψ (incl 2 X x))).1 = ⟨x, hx⟩ := by
      refine Subtype.ext ((congrArg Subtype.val (dif_pos ?_)).trans (congrArg Prod.fst h1))
      rw [h1]
      exact hx
    refine ⟨_, ⟨v, ⟨x, hx⟩, rfl⟩, trivial, ?_, ?_, trivial⟩
    · show (Ψ (incl 2 X x)).1.2 ∈ Ioo (0 : ℝ) 2
      rw [h1]
      norm_num
    · show (collarLevel ⟨x, hx⟩ (Ψ (incl 2 X x))).1 ∈ (d v).source
      rw [h2]
      exact ⟨trivial, (hcs v).symm ▸ hv⟩
  have hhalf : ∀ χ ∈ 𝒜₀, ∀ p ∈ χ.source, p ∈ range (incl 2 X) ↔ 0 ≤ (χ p).im := by
    rintro _ ⟨v, b₀, rfl⟩ p hp
    obtain ⟨-, -, -, him⟩ := rimChart_source_apply hp
    rw [← Ψ.injective.mem_set_image, hΨr, him, sub_nonneg]
    rfl
  obtain ⟨cs, hcs', hchart, -⟩ := exists_halfPlaneAtlas h (Homeomorph.refl X) h𝒜₀
    ((isClosed_manifoldBoundary (n := 2) (M := X)).isCompact.image (incl 2 X).continuous) hrim
    subset_rfl fun x _ χ hχ hx => mem_of_superset (χ.open_source.mem_nhds hx) (hhalf χ hχ)
  have hb : manifoldBoundary 2 X = (𝓡∂ 2).boundary X := manifoldBoundary_eq_boundary
  obtain ⟨T, e, -, he, hfull, hpts⟩ := exists_triangulation_of_smoothSimplices (n := 1)
    (TY := ofHomeomorph K (e₁.trans (Homeomorph.setCongr hb))) fun s hsf y hy => by
      obtain ⟨_, ⟨v, b₀, rfl⟩, hχ⟩ := hchart (e₁ y) (e₁ y).2
      -- the chart reads the boundary by the coordinate at `v`
      have hread : ∀ y' : K.stdRealization,
          (e₁ y' : X) ∈ (chartAt (EuclideanHalfSpace 2) (e₁ y : X)).source →
          y' ∈ K.openStarB v ∧ extChartAt (𝓡∂ 2) (e₁ y : X) (e₁ y' : X) =
            imFirstCoord (((y' : Fin TY.numVertices → ℝ) (b v) -
              (y' : Fin TY.numVertices → ℝ) (a v) : ℝ) : ℂ) := by
        intro y' hy'
        obtain ⟨h1, h2⟩ := hχ _ hy'
        obtain ⟨hb', ⟨-, hv⟩, hre, him⟩ := rimChart_source_apply h1
        have h3 : (Ψ (incl 2 X (e₁ y' : X))).1 = ((e₁ y' : X), 1) := hΨb _ (e₁ y').2
        have h4 : (⟨(Ψ (incl 2 X (e₁ y' : X))).1.1, hb'⟩ : manifoldBoundary 2 X) = e₁ y' :=
          Subtype.ext (congrArg Prod.fst h3)
        have h5 : e₁.symm ⟨(Ψ (incl 2 X (e₁ y' : X))).1.1, hb'⟩ = y' := by
          rw [h4, e₁.symm_apply_apply]
        refine ⟨by rw [← hcs, ← h5]; exact hv, h2.trans (congrArg imFirstCoord ?_)⟩
        refine Complex.ext (hre.trans ?_) (him.trans ?_)
        · exact (congrArg (c v) h5).trans (hcv v y')
        · show 1 - (Ψ (incl 2 X (e₁ y' : X))).1.2 = _
          rw [h3]
          simp
      let L : (Fin TY.numVertices → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        (imFirstCoord : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp (Complex.ofRealCLM.comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin TY.numVertices => ℝ) (b v) -
            ContinuousLinearMap.proj (a v)))
      have hyv := (hread y (mem_chart_source _ _)).1
      refine ⟨L, L.contDiff.contDiffAt, fun u hu hu1 h0 => ?_, ?_⟩
      · have h1 : u (b v) = u (a v) := by
          rw [L.fderiv] at h0
          have h2 : ((u (b v) - u (a v) : ℝ) : ℂ) = 0 := imFirstCoord.map_eq_zero_iff.1 h0
          exact sub_eq_zero.1 (Complex.ofReal_eq_zero.1 h2)
        have hvs : v ∈ s := mem_of_mem_closedFace_of_ne_zero hy (ne_of_gt hyv)
        have h2 : u (a v) = 0 ∧ u (b v) = 0 := by
          rcases hs v s hsf hvs with h | h
          · have : u (b v) = 0 := hu _ fun hb => (h _ hb).elim (hbv v) (hab v).symm
            exact ⟨h1 ▸ this, this⟩
          · have : u (a v) = 0 := hu _ fun ha => (h _ ha).elim (hav v) (hab v)
            exact ⟨this, h1.trans this⟩
        have h3 : ∀ i, i ≠ v → u i = 0 := fun i hi => by
          by_cases his : i ∈ s
          · rcases hs v s hsf hvs with h | h
            · rw [(h i his).resolve_left hi]; exact h2.1
            · rw [(h i his).resolve_left hi]; exact h2.2
          · exact hu i his
        funext i
        by_cases hi : i = v
        · rw [hi]
          exact (Finset.sum_eq_single v (fun i _ hi => h3 i hi) (by simp)).symm.trans hu1
        · exact h3 i hi
      · have hc : Continuous fun y' : K.stdRealization => (e₁ y' : X) :=
          continuous_subtype_val.comp e₁.continuous
        filter_upwards [hc.continuousAt.preimage_mem_nhds
          ((chartAt (EuclideanHalfSpace 2) (e₁ y : X)).open_source.mem_nhds
            (mem_chart_source _ _))] with y' hy' _
        exact (hread y' hy').2
  exact ⟨T, e, he, hfull, fun y y' h => hpts y y' h⟩

end TriangulationB
