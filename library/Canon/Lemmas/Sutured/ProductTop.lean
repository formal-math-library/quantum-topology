/-
The top of a product sutured manifold.
-/
import Canon.Lemmas.TopManifold.Basic
import Canon.Sutured.Basic

/-!
# The top of a product sutured manifold

Let `(M, γ)` be a sutured manifold without toral components and let `R₊ × [-1, 1]` be homeomorphic
to `M` so that the bottom goes to `R₋` and the side, over the points of `R₊` on the annuli, to the
annuli. By invariance of domain the interior points of `R₊` at the top then go to the boundary of
`M`, so they go to `R₊`: the top needs no condition of its own.

## Main results

* `Sutured.SuturedManifold.exists_chart_rPlus`: `R₊` less the annuli is locally a plane.
* `Sutured.SuturedManifold.image_top_eq`: the top goes onto `R₊`.
-/

open scoped Manifold ContDiff
open Set Topology

noncomputable section

namespace Sutured.SuturedManifold

universe u

variable {X : Type u} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
  [IsManifold (𝓡∂ 3) ∞ X] [CompactSpace X] [T2Space X] {o : Manifold.Orientation (𝓡∂ 3) X}
  (γ : SuturedManifold o)

/-- The union of the annuli is closed. -/
private theorem isClosed_annuli : IsClosed γ.annuli := isClosed_iUnion_of_finite fun i => by
  have hI : {p : Circle × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} = univ ×ˢ Icc (-1 : ℝ) 1 := by ext p; simp
  rw [hI]
  exact ((isCompact_univ.prod isCompact_Icc).image (γ.collar i).contMDiff.continuous).isClosed

/-- The boundary is made of `R₊`, `R₋`, the tori and the annuli. -/
theorem boundary_subset : (𝓡∂ 3).boundary X ⊆ γ.rPlus ∪ γ.rMinus ∪ γ.tori ∪ γ.annuli := by
  rw [γ.boundary_eq]
  exact union_subset_union_right _ (iUnion_mono fun i => image_mono fun _ hp =>
    Ioo_subset_Icc_self hp)

/-- `R₊` lies in the boundary. -/
theorem subset_boundary_rPlus : γ.rPlus ⊆ (𝓡∂ 3).boundary X := by
  rw [γ.boundary_eq]
  exact fun x hx => Or.inl (Or.inl (Or.inl hx))

/-- `R₋` lies in the boundary. -/
theorem subset_boundary_rMinus : γ.rMinus ⊆ (𝓡∂ 3).boundary X := by
  rw [γ.boundary_eq]
  exact fun x hx => Or.inl (Or.inl (Or.inr hx))

/-- A point of `R₊` off the annuli has a neighbourhood in `R₊` homeomorphic to an open subset of the
plane. -/
theorem exists_chart_rPlus (x : γ.rPlus) (hx : (x : X) ∉ γ.annuli) :
    ∃ φ : OpenPartialHomeomorph ↥γ.rPlus (EuclideanSpace ℝ (Fin 2)), x ∈ φ.source := by
  have hb : (x : X) ∈ TopManifold.boundary (2 + 1) X := by
    rw [TopManifold.boundary_eq_modelBoundary]
    exact γ.subset_boundary_rPlus x.2
  obtain ⟨Ψ, hΨ⟩ := TopManifold.exists_chart_boundary (n := 2) (X := X) ⟨x, hb⟩
  let V : Set ↥(TopManifold.boundary (2 + 1) X) := {y | (y : X) ∉ γ.rMinus ∪ γ.tori ∪ γ.annuli}
  have hV : IsOpen V :=
    (((γ.isClosed_rMinus.union γ.isClosed_tori).union γ.isClosed_annuli).preimage
      continuous_subtype_val).isOpen_compl
  let U : Set ↥γ.rPlus := {y | (y : X) ∉ γ.annuli}
  have hU : IsOpen U := (γ.isClosed_annuli.preimage continuous_subtype_val).isOpen_compl
  have hVp : ∀ y : V, (y.1 : X) ∈ γ.rPlus := fun y => by
    have hy : (y.1 : X) ∈ (𝓡∂ 3).boundary X :=
      (TopManifold.boundary_eq_modelBoundary (n := 3) (X := X)).subset y.1.2
    have h := γ.boundary_subset hy
    have h' := y.2
    simp only [V, mem_ofPred_eq, mem_union, not_or] at h'
    rcases h with ((h | h) | h) | h
    exacts [h, (h'.1.1 h).elim, (h'.1.2 h).elim, (h'.2 h).elim]
  have hUb : ∀ y : U, (y.1 : X) ∈ TopManifold.boundary (2 + 1) X := fun y => by
    rw [TopManifold.boundary_eq_modelBoundary]
    exact γ.subset_boundary_rPlus y.1.2
  have hUV : ∀ y : U, (⟨y.1, hUb y⟩ : ↥(TopManifold.boundary (2 + 1) X)) ∈ V := fun y => by
    simp only [V, mem_ofPred_eq, mem_union, not_or]
    exact ⟨⟨disjoint_left.1 γ.disjoint_rPlus_rMinus y.1.2,
      fun h => disjoint_left.1 γ.disjoint_tori h (Or.inl y.1.2)⟩, y.2⟩
  have hval {Y : Type u} [TopologicalSpace Y] {S : Set Y} {T : Set ↥S} :
      Continuous fun y : T => (y.1 : Y) :=
    continuous_subtype_val.comp continuous_subtype_val
  let e : U ≃ₜ V :=
    { toFun := fun y => ⟨⟨y.1, hUb y⟩, hUV y⟩
      invFun := fun y => ⟨⟨y.1, hVp y⟩, fun h => y.2 (Or.inr h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (hval.subtype_mk _).subtype_mk _
      continuous_invFun := (hval.subtype_mk _).subtype_mk _ }
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  have : Nonempty V := ⟨e ⟨x, hx⟩⟩
  refine ⟨(hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val).symm.trans
    ((hV.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding).toOpenPartialHomeomorph
      (Subtype.val ∘ e) |>.trans Ψ), ?_⟩
  have h1 := hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_left_inv (x := ⟨x, hx⟩)
  simp only [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage]
  refine ⟨by simp [U, hx], by simp, ?_⟩
  erw [h1]
  exact hΨ

/-- A homeomorphism of `R₊ × [-1, 1]` with `M` takes the points over a point of `R₊` off the annuli
into the boundary exactly at the two ends. -/
theorem apply_mem_boundary_iff (h : ↥γ.rPlus × Icc (-1 : ℝ) 1 ≃ₜ X) {x : γ.rPlus}
    (hx : (x : X) ∉ γ.annuli) (t : Icc (-1 : ℝ) 1) :
    h (x, t) ∈ (𝓡∂ 3).boundary X ↔ (t : ℝ) = -1 ∨ (t : ℝ) = 1 := by
  have : Fact ((-1 : ℝ) < 1) := ⟨by norm_num⟩
  rw [← TopManifold.boundary_eq_modelBoundary,
    TopManifold.mem_boundary_iff_of_isOpenEmbedding h.isOpenEmbedding]
  refine (TopManifold.mem_boundary_prod_iff' (k := 1) (m := 2) (γ.exists_chart_rPlus x hx)
    ⟨chartAt _ t, mem_chart_source _ t⟩).trans ?_
  rw [TopManifold.boundary_eq_modelBoundary, boundary_Icc]
  simp [Subtype.ext_iff]

/-- Points of `R₊` on the annuli are limits of points of `R₊` off them. -/
theorem rPlus_subset_closure : γ.rPlus ⊆ closure (γ.rPlus \ γ.annuli) := by
  intro x hx
  by_cases hA : x ∈ γ.annuli
  · obtain ⟨i, ⟨z, s⟩, hs, rfl⟩ := mem_iUnion.1 hA
    obtain rfl : s = 1 := le_antisymm hs.2 ((γ.mem_rPlus_iff i _).1 hx)
    have hc : Filter.Tendsto (fun r : ℝ => γ.collar i (z, r)) (𝓝[>] 1) (𝓝 (γ.collar i (z, 1))) :=
      (((γ.collar i).contMDiff.continuous.comp (continuous_const.prodMk continuous_id)).tendsto
        1).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hc (Filter.eventually_of_mem self_mem_nhdsWithin fun r hr => ?_)
    refine ⟨(γ.mem_rPlus_iff i _).2 (le_of_lt hr), fun h => ?_⟩
    obtain ⟨j, ⟨w, s⟩, hs, he⟩ := mem_iUnion.1 h
    obtain rfl : j = i := by
      by_contra hij
      exact disjoint_left.1 (γ.collar_disjoint hij) ⟨_, rfl⟩ ⟨_, he.symm⟩
    obtain rfl := congrArg Prod.snd ((γ.collar_isEmbedding j).injective he)
    exact absurd hs.2 (not_le.2 hr)
  · exact subset_closure ⟨hx, hA⟩

/-- If `R₊ × [-1, 1]` is homeomorphic to `M` with the bottom as `R₋` and the side as the annuli, the
top is `R₊`. -/
theorem image_top_eq (ht : γ.tori = ∅) (h : ↥γ.rPlus × Icc (-1 : ℝ) 1 ≃ₜ X)
    (hb : h '' {p | (p.2 : ℝ) = -1} = γ.rMinus)
    (ha : h '' {p | (p.1 : X) ∈ γ.annuli} = γ.annuli) :
    h '' {p | (p.2 : ℝ) = 1} = γ.rPlus := by
  let one : Icc (-1 : ℝ) 1 := ⟨1, by norm_num⟩
  have hA : ∀ p : ↥γ.rPlus × Icc (-1 : ℝ) 1, h p ∈ γ.annuli ↔ (p.1 : X) ∈ γ.annuli := fun p => by
    conv_lhs => rw [← ha]
    exact h.injective.mem_set_image
  have hB : ∀ p : ↥γ.rPlus × Icc (-1 : ℝ) 1, h p ∈ γ.rMinus ↔ (p.2 : ℝ) = -1 := fun p => by
    rw [← hb]
    exact h.injective.mem_set_image
  have hclosed : IsClosed (h '' {p | (p.2 : ℝ) = 1}) :=
    h.isClosedMap _ (isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const)
  refine subset_antisymm ?_ (γ.rPlus_subset_closure.trans (closure_minimal ?_ hclosed))
  · rintro _ ⟨⟨x, t⟩, h1, rfl⟩
    obtain rfl : t = one := Subtype.ext h1
    have key : ∀ y : γ.rPlus, (y : X) ∉ γ.annuli → h (y, one) ∈ γ.rPlus := fun y hy => by
      have hbd := γ.boundary_subset ((γ.apply_mem_boundary_iff h hy one).2 (Or.inr rfl))
      rw [ht] at hbd
      rcases hbd with ((h' | h') | h') | h'
      · exact h'
      · have := (hB _).1 h'
        norm_num [one] at this
      · exact h'.elim
      · exact (hy ((hA _).1 h')).elim
    have hd : Dense {y : γ.rPlus | (y : X) ∉ γ.annuli} := by
      rw [Subtype.dense_iff]
      convert γ.rPlus_subset_closure using 2
      ext y
      simp [and_comm]
    have hc : IsClosed {y : γ.rPlus | h (y, one) ∈ γ.rPlus} :=
      γ.isClosed_rPlus.preimage (h.continuous.comp (continuous_id.prodMk continuous_const))
    exact (hc.closure_subset_iff.2 fun y hy => key y hy) (hd x)
  · rintro y ⟨hy, hyA⟩
    obtain ⟨⟨x, t⟩, rfl⟩ := h.surjective y
    have hx : (x : X) ∉ γ.annuli := fun hx => hyA ((hA _).2 hx)
    rcases (γ.apply_mem_boundary_iff h hx t).1 (γ.subset_boundary_rPlus hy) with h1 | h1
    · exact (disjoint_left.1 γ.disjoint_rPlus_rMinus hy ((hB _).2 h1)).elim
    · exact ⟨_, h1, rfl⟩

end Sutured.SuturedManifold
