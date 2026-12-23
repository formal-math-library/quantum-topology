/-
The interior of a surface with boundary as a gate surface with one sheet.
-/
import Canon.Lemmas.StableMappingClass.EarleEells.SurfaceModel.Cover
import Canon.Lemmas.StableMappingClass.EarleEells.SurfaceModel.InjectiveOpen
import Canon.Lemmas.StableMappingClass.EarleEells.SurfaceModel.Orientation
import Canon.Lemmas.Surface.InteriorType
import Canon.Lemmas.Surface.PlaneCylinderType
import Canon.Lemmas.Surface.PuncturedClassification
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.Orientation.Opens
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Gate models of surfaces

The gate surface of the disc with `2 g` crossed bands and `n` lone bands is homeomorphic to the
interior of that model, so it has type `(g, 0, n + 1)`.  By the smooth classification of
punctured surfaces it is diffeomorphic to the interior of every oriented compact surface of type
`(g, n + 1, 0)`.

## Main results

* `StableMappingClass.EarleEells.isOfType_rose`.
* `StableMappingClass.EarleEells.exists_gateData_of_isOfType`.
-/

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.EarleEells

open Surface.BandModel GateData

/-- The gate surface without gates is a plane. -/
theorem isOfType_rose_zero : Surface.IsOfType (rose 0 0).Point 0 0 1 := by
  set D := rose 0 0
  have : IsEmpty D.Gate := inferInstanceAs (IsEmpty (RoseBand 0 0 × Bool))
  have hs : (D.chart (Sum.inl ())).source = univ := by
    refine eq_univ_of_forall fun p => ?_
    rcases D.exists_rep p with ⟨j, z, hz, rfl⟩ | ⟨q, -⟩
    · rw [Subsingleton.elim j ()]
      exact ⟨z, hz, rfl⟩
    · exact isEmptyElim q
  let h : D.dom (Sum.inl ()) ≃ₜ ℂ :=
    { toFun := fun z => ⟨(z : ℂ).re, Real.log (z : ℂ).im⟩
      invFun := fun w => ⟨⟨w.re, Real.exp w.im⟩, Real.exp_pos w.im⟩
      left_inv := fun z => Subtype.ext (Complex.ext rfl (Real.exp_log z.2))
      right_inv := fun w => Complex.ext rfl (Real.log_exp w.im)
      continuous_toFun := Complex.equivRealProdCLM.symm.continuous.comp
        ((Complex.continuous_re.comp continuous_subtype_val).prodMk
          ((Complex.continuous_im.comp continuous_subtype_val).log fun z =>
            (z.2 : (0 : ℝ) < _).ne'))
      continuous_invFun := (Complex.equivRealProdCLM.symm.continuous.comp
        (Complex.continuous_re.prodMk
          (Real.continuous_exp.comp Complex.continuous_im))).subtype_mk _ }
  exact Surface.isOfType_plane.of_homeomorph
    ((((Homeomorph.Set.univ D.Point).symm.trans (Homeomorph.setCongr hs.symm)).trans
      (D.chart (Sum.inl ())).toHomeomorphSourceTarget).trans
        (h.trans Complex.orthonormalBasisOneI.repr.toHomeomorph)).symm

/-- **The type of the gate surface of the band model.** -/
theorem isOfType_rose (g n : ℕ) : Surface.IsOfType (rose g n).Point g 0 (n + 1) := by
  rcases Nat.eq_zero_or_pos (g + n) with h | hG
  · obtain ⟨rfl, rfl⟩ : g = 0 ∧ n = 0 := by omega
    exact isOfType_rose_zero
  have hC : Surface.IsOfType (loneCarrier g n) g (n + 1) 0 :=
    (isMarked_loneCarrier_outerChain hG).isOfType
  have htype := hC.setOf_isPlanarAt
  rw [Nat.add_zero] at htype
  obtain ⟨Dd, P, -, -, -, -, ⟨e⟩⟩ := hC
  set f : (rose g n).Point → loneCarrier g n := fun p => ⟨roseMap p, roseMap_mem p⟩
  obtain ⟨hemb, hplanar⟩ := isOpenEmbedding_of_injective_into
    (Surface.StandardModel.exists_chart g) e
    ((continuous_roseMap hG).subtype_mk fun p => roseMap_mem p : Continuous f)
    fun p q h => injective_roseMap hG (congrArg Subtype.val h)
  have hrange : range f = {x | Surface.IsPlanarAt x} := by
    refine Subset.antisymm (range_subset_iff.2 hplanar) fun x hx => ?_
    rcases mem_range_roseMap_or_onRim hG x.2 with ⟨p, hp⟩ | hrim
    · exact ⟨p, Subtype.ext hp⟩
    · exact absurd hx (hrim.not_isPlanarAt hG)
  exact htype.of_homeomorph (hemb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)).symm

/-- **The interior of a surface as a gate surface.**  The interior of an oriented compact surface
of genus `g` with `r ≥ 1` boundary circles is the diffeomorphic image of a gate surface with one
sheet and finitely many gates with disjoint closures. -/
theorem exists_gateData_of_isOfType {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S) {g r : ℕ} (hr : 1 ≤ r)
    (hS : Surface.IsOfType S g r 0) :
    ∃ (D : GateData) (ι : D.Point → S), Nonempty (Unique D.Sheet) ∧ Finite D.Gate ∧
      D.IsSeparated ∧
      Injective ι ∧ IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ ι ∧
      range ι = ((𝓡∂ 2).boundary S)ᶜ := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  set U : Opens S := ⟨(𝓡∂ 2).interior S, (𝓡∂ 2).isOpen_interior (n := ∞) (by simp)⟩
  have hU : Surface.IsOfType U g 0 (n + 1) := by
    have h := hS.interior (𝓡∂ 2) finrank_euclideanSpace_fin
    rwa [Nat.add_zero] at h
  obtain ⟨oD⟩ := (rose g n).nonempty_orientation
  obtain ⟨e, -⟩ :=
    Surface.exists_diffeomorph_of_isOfType_punctured oD (o.restrictOpens U) (isOfType_rose g n) hU
  refine ⟨rose g n, fun p => (e p : S), ⟨inferInstanceAs (Unique Unit)⟩, inferInstance,
    isSeparated_rose g n, Subtype.val_injective.comp e.injective, ?_, ?_⟩
  · exact fun p => IsLocalDiffeomorphAt.comp (𝓡∂ 2) S (e.isLocalDiffeomorph p)
      (Manifold.isLocalDiffeomorph_subtype_val U (e p))
  · rw [ModelWithCorners.compl_boundary, show (fun p => (e p : S)) = Subtype.val ∘ e from rfl,
      range_comp, EquivLike.range_eq_univ, image_univ, Subtype.range_coe]
    rfl

end StableMappingClass.EarleEells
