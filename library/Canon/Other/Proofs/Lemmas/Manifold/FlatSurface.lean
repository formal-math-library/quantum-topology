import Canon.Other.Proofs.Lemmas.Manifold.Bicollar.Boundary
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Surfaces that are flat in charts

A closed subset of a 3-manifold that in half-space charts `H² × ℝ` is the middle level is a
properly embedded surface, and charts to half-space take it to the plane `x₂ = 0`.

## Main results

* `Canon.exists_halfProdChart`
* `Canon.isProperlyEmbeddedSurface_of_charts`
* `Canon.exists_halfSpaceChart_of_charts`
-/

noncomputable section

open Set Topology

namespace Canon

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X]

/-- A chart of a space in which a subset `A` is the half `0 ≤ a` and `S` the middle level gives a
chart of `A` to a half-space times the line in which `S` is the middle level. -/
theorem exists_halfProdChart {A S : Set X} (e : OpenPartialHomeomorph X ((ℝ × ℝ) × ℝ))
    (hA : ∀ x ∈ e.source, x ∈ A ↔ 0 ≤ (e x).1.1) (hS : ∀ x ∈ e.source, x ∈ S ↔ (e x).2 = 0)
    (p : A) (hp : (p : X) ∈ e.source) :
    ∃ c : OpenPartialHomeomorph A (EuclideanHalfSpace 2 × ℝ),
      p ∈ c.source ∧ ∀ x ∈ c.source, (x : X) ∈ S ↔ (c x).2 = 0 := by
  classical
  let down : ((ℝ × ℝ) × ℝ) → EuclideanHalfSpace 2 × ℝ := fun y =>
    (⟨!₂[max y.1.1 0, y.1.2], by simp⟩, y.2)
  let up : EuclideanHalfSpace 2 × ℝ → (ℝ × ℝ) × ℝ := fun y => ((y.1.1 0, y.1.1 1), y.2)
  have hdown : Continuous down := by
    refine (Continuous.subtype_mk ?_ _).prodMk continuous_snd
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  have hud : ∀ y, 0 ≤ y.1.1 → up (down y) = y := fun y hy => by simp [up, down, max_eq_left hy]
  have hdu : ∀ y, down (up y) = y := fun y => by
    refine Prod.ext (Subtype.ext ?_) rfl
    ext i
    fin_cases i <;> simp [up, down, max_eq_left y.1.2]
  have hup : Continuous up := by fun_prop
  let inv : EuclideanHalfSpace 2 × ℝ → A := fun y =>
    if h : up y ∈ e.target then ⟨e.symm (up y), (hA _ (e.map_target h)).2 (by
      rw [e.right_inv h]
      exact y.1.2)⟩ else p
  refine ⟨{
    toFun := fun x => down (e x)
    invFun := inv
    source := Subtype.val ⁻¹' e.source
    target := up ⁻¹' e.target
    map_source' := fun x hx => by
      show up (down (e x)) ∈ e.target
      rw [hud _ ((hA _ hx).1 x.2)]
      exact e.map_source hx
    map_target' := fun y (hy : up y ∈ e.target) => by
      show ((inv y : A) : X) ∈ e.source
      simpa [inv, dif_pos hy] using e.map_target hy
    left_inv' := fun x hx => by
      have h1 : up (down (e x)) = e x := hud _ ((hA _ hx).1 x.2)
      refine Subtype.ext ?_
      simp only [inv, h1, dif_pos (e.map_source hx)]
      exact e.left_inv hx
    right_inv' := fun y (hy : up y ∈ e.target) => by
      show down (e (inv y : A)) = y
      simp only [inv, dif_pos hy]
      rw [e.right_inv hy, hdu]
    open_source := e.open_source.preimage continuous_subtype_val
    open_target := e.open_target.preimage hup
    continuousOn_toFun := hdown.comp_continuousOn
      (e.continuousOn.comp continuous_subtype_val.continuousOn fun _ h => h)
    continuousOn_invFun := by
      rw [IsEmbedding.subtypeVal.isInducing.continuousOn_iff]
      refine (e.continuousOn_symm.comp hup.continuousOn fun _ h => h).congr fun y hy => ?_
      simp [inv, dif_pos (show up y ∈ e.target from hy)] }, hp, fun x hx => hS _ hx⟩

variable {S : Set M}

/-- A chart in which `S` is the middle level gives a chart of `S`, and a bicollar over it. -/
private theorem exists_surfaceChart (c : OpenPartialHomeomorph M (EuclideanHalfSpace 2 × ℝ))
    (hS : ∀ x ∈ c.source, x ∈ S ↔ (c x).2 = 0) (p : S) (hp : (p : M) ∈ c.source) :
    ∃ σ : OpenPartialHomeomorph S (EuclideanHalfSpace 2), p ∈ σ.source ∧
      ∀ x ∈ σ.source, (x : M) ∈ c.source ∧ c x = (σ x, 0) := by
  classical
  let inv : EuclideanHalfSpace 2 → S := fun y =>
    if h : (y, (0 : ℝ)) ∈ c.target then ⟨c.symm (y, 0), (hS _ (c.map_target h)).2 (by
      rw [c.right_inv h])⟩ else p
  have hc : ∀ x : S, (x : M) ∈ c.source → ((c x).1, (0 : ℝ)) = c x := fun x hx =>
    Prod.ext rfl ((hS _ hx).1 x.2).symm
  refine ⟨{
    toFun := fun x => (c x).1
    invFun := inv
    source := Subtype.val ⁻¹' c.source
    target := (fun y => (y, (0 : ℝ))) ⁻¹' c.target
    map_source' := fun x hx => by
      show ((c x).1, (0 : ℝ)) ∈ c.target
      rw [hc x hx]
      exact c.map_source hx
    map_target' := fun y (hy : (y, (0 : ℝ)) ∈ c.target) => by
      show ((inv y : S) : M) ∈ c.source
      simpa [inv, dif_pos hy] using c.map_target hy
    left_inv' := fun x hx => by
      refine Subtype.ext ?_
      simp only [inv, hc x hx, dif_pos (c.map_source hx)]
      exact c.left_inv hx
    right_inv' := fun y (hy : (y, (0 : ℝ)) ∈ c.target) => by
      show (c (inv y : S)).1 = y
      simp only [inv, dif_pos hy]
      rw [c.right_inv hy]
    open_source := c.open_source.preimage continuous_subtype_val
    open_target := c.open_target.preimage (by fun_prop)
    continuousOn_toFun := continuous_fst.comp_continuousOn
      (c.continuousOn.comp continuous_subtype_val.continuousOn fun _ h => h)
    continuousOn_invFun := by
      rw [IsEmbedding.subtypeVal.isInducing.continuousOn_iff]
      refine (c.continuousOn_symm.comp (f := fun y => (y, (0 : ℝ)))
        (by fun_prop) fun _ h => h).congr fun y hy => ?_
      simp [inv, dif_pos (show (y, (0 : ℝ)) ∈ c.target from hy)] }, hp,
    fun x hx => ⟨hx, (hc x hx).symm⟩⟩

/-- A closed subset that is the middle level of charts to `H² × ℝ` is a properly embedded
surface. -/
theorem isProperlyEmbeddedSurface_of_charts [T2Space M] [SecondCountableTopology M]
    (hS : IsClosed S)
    (h : ∀ p ∈ S, ∃ c : OpenPartialHomeomorph M (EuclideanHalfSpace 2 × ℝ),
      p ∈ c.source ∧ ∀ x ∈ c.source, x ∈ S ↔ (c x).2 = 0) :
    IsProperlyEmbeddedSurface S := by
  have hsurf : IsTopologicalManifoldWithBoundary 2 S :=
    ⟨inferInstance, inferInstance, fun p => by
      obtain ⟨c, hp, hc⟩ := h p p.2
      obtain ⟨σ, hσ, -⟩ := exists_surfaceChart c hc p hp
      exact ⟨σ, hσ⟩⟩
  have hbi : IsLocallyBicollared S := fun p => by
    obtain ⟨c, hp, hc⟩ := h p p.2
    obtain ⟨σ, hσ, hσc⟩ := exists_surfaceChart c hc p hp
    obtain ⟨U, V, hU, hV, hpU, hV0, hUV⟩ := isOpen_prod_iff.1 c.open_target (σ p) 0
      (by rw [← (hσc p hσ).2]; exact c.map_source hp)
    obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hV 0 hV0
    let W : Set S := σ.source ∩ σ ⁻¹' U
    have hW : IsOpen W := σ.isOpen_inter_preimage hU
    let Φ : W × Ioo (-1 : ℝ) 1 → c.target := fun y => ⟨(σ y.1.1, ε * (y.2 : ℝ)),
      hUV ⟨y.1.2.2, hεV (by
        have ht : |(y.2 : ℝ)| < 1 := abs_lt.2 y.2.2
        rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_mul, abs_of_pos hε]
        nlinarith)⟩⟩
    have hκ : IsOpenEmbedding fun y : W => σ y.1 :=
      σ.isOpenEmbedding_restrict.comp
        ((σ.open_source.isOpenEmbedding_subtypeVal.of_comp_iff (g := Subtype.val)
          (inclusion inter_subset_left)).1 hW.isOpenEmbedding_subtypeVal)
    have hι : IsOpenEmbedding fun t : Ioo (-1 : ℝ) 1 => ε * (t : ℝ) :=
      (Homeomorph.mulLeft₀ ε hε.ne').isOpenEmbedding.comp isOpen_Ioo.isOpenEmbedding_subtypeVal
    have hΦ : IsOpenEmbedding Φ :=
      (c.open_target.isOpenEmbedding_subtypeVal.of_comp_iff Φ).1 (hκ.prodMap hι)
    refine ⟨W, hW, ⟨hσ, hpU⟩, fun y => c.symm (Φ y),
      c.symm.isOpenEmbedding_restrict.comp hΦ, fun x => ?_⟩
    show c.symm (σ x.1, ε * 0) = _
    rw [mul_zero, ← (hσc _ x.2.1).2]
    exact c.left_inv (hσc _ x.2.1).1
  exact ⟨hS, hsurf, hbi.image_manifoldBoundary_eq hsurf, hbi⟩

/-- The middle level of a chart to `H² × ℝ` is the plane `x₂ = 0` of a chart to the half-space. -/
theorem exists_halfSpaceChart_of_charts {p : M}
    (h : ∃ c : OpenPartialHomeomorph M (EuclideanHalfSpace 2 × ℝ),
      p ∈ c.source ∧ ∀ x ∈ c.source, x ∈ S ↔ (c x).2 = 0) :
    ∃ e : OpenPartialHomeomorph M (EuclideanHalfSpace 3),
      p ∈ e.source ∧ ∀ x ∈ e.source, x ∈ S ↔ (e x).1 2 = 0 := by
  obtain ⟨c, hp, hc⟩ := h
  refine ⟨c.transHomeomorph halfSpaceProdLine, hp, fun x hx => ?_⟩
  rw [hc x hx, show ((c.transHomeomorph halfSpaceProdLine) x).1 2 = (c x).2 from
    Fin.snoc_last (α := fun _ : Fin 3 => ℝ) (c x).2 (WithLp.ofLp (c x).1.1)]

end Canon

end
