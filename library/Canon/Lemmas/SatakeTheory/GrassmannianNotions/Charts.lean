import Canon.Lemmas.AlgebraicGeometry.Grassmannian.AffineChart
import Canon.Lemmas.AlgebraicGeometry.RepresentableLocal.AffineSpaceSmooth
import Canon.Lemmas.Topology.KrullDimensionCover
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial

/-!
# The dimension of the Plücker scheme

The projective spectrum of the Plücker coordinate ring of `d × n` matrices is smooth of relative
dimension `d (n - d)`, over any commutative ring, and over a field it has this dimension: its charts
are affine spaces in the entries of a `d × n` matrix off `d` columns.

## Main results

* `SatakeTheory.smoothOfRelativeDimension_toBase`
* `SatakeTheory.topologicalKrullDim_scheme`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Grassmannian TopologicalSpace

universe u

namespace SatakeTheory

variable {k : Type u} [CommRing k] {ι : Type u} {d : ℕ}

/-- A Plücker coordinate with a repeated column is zero. -/
theorem coordinate_eq_zero {J : Fin d → ι} (hJ : ¬ Function.Injective J) :
    coordinate (k := k) J = 0 := by
  obtain ⟨a, b, hab, ne⟩ := Function.not_injective_iff.1 hJ
  refine Subtype.ext ?_
  rw [coe_coordinate, minorInAmbient,
    Matrix.det_zero_of_column_eq ne (fun i => by simp [hab]), map_zero]
  rfl

variable (k ι d) in
/-- The charts of the lists of different columns cover the Grassmannian. -/
theorem iSup_basicOpen_injective :
    ⨆ J : {J : Fin d → ι // Function.Injective J},
      Proj.basicOpen (grading k ι d) (coordinate J.1) = ⊤ := by
  refine top_le_iff.1 fun x _ => ?_
  obtain ⟨J, hJ⟩ := Opens.mem_iSup.1 ((iSup_basicOpen_coordinate k ι d).ge (Opens.mem_top x))
  refine Opens.mem_iSup.2 ⟨⟨J, by_contra fun h => ?_⟩, hJ⟩
  rw [coordinate_eq_zero h, Proj.basicOpen_zero] at hJ
  exact hJ

/-- The number of entries of a `d × n` matrix off `d` columns. -/
theorem card_chartVariables [Fintype ι] {J : Fin d → ι} (hJ : Function.Injective J) :
    Nat.card (ChartVariables J) = d * (Fintype.card ι - d) := by
  classical
  rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl]
  congr 2
  exact (Set.card_range_of_injective hJ).trans (Fintype.card_fin _)

/-- Smoothness of a relative dimension is local at the source. -/
theorem isZariskiLocalAtSource_smoothOfRelativeDimension (n : ℕ) :
    IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} n) :=
  @HasRingHomProperty.instIsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} n)
    (RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n)) inferInstance

variable (k ι d) in
/-- The Grassmannian is smooth of relative dimension `d (n - d)`. -/
theorem smoothOfRelativeDimension_toBase [Fintype ι] :
    SmoothOfRelativeDimension (d * (Fintype.card ι - d)) (toBase k ι d) := by
  have := isZariskiLocalAtSource_smoothOfRelativeDimension.{u} (d * (Fintype.card ι - d))
  refine (IsZariskiLocalAtSource.iff_of_iSup_eq_top
    (P := @SmoothOfRelativeDimension (d * (Fintype.card ι - d))) _
    (iSup_basicOpen_injective k ι d)).2 fun ⟨J, hJ⟩ => ?_
  let R := HomogeneousLocalization.Away (grading k ι d) (coordinate (k := k) J)
  have hR : Algebra.IsStandardSmoothOfRelativeDimension (d * (Fintype.card ι - d)) k R := by
    rw [← card_chartVariables hJ]
    have := Algebra.isStandardSmoothOfRelativeDimension_mvPolynomial k (ChartVariables J)
    exact .of_algEquiv _ (chartEquiv k hJ)
  have h : SmoothOfRelativeDimension (d * (Fintype.card ι - d))
      (Spec.map (CommRingCat.ofHom (algebraMap k R))) := by
    rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension _), CommRingCat.hom_ofHom]
    exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
      ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap _).2 hR)
  rw [show (Proj.basicOpen (grading k ι d) (coordinate J)).ι =
      (Proj.basicOpenIsoSpec (grading k ι d) _ (coordinate_mem_grading J) one_pos).hom ≫
        Proj.awayι (grading k ι d) _ (coordinate_mem_grading J) one_pos from
    (Iso.hom_inv_id_assoc _ _).symm, Category.assoc, toBase, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp]
  have hs := smoothOfRelativeDimension_isStableUnderBaseChange.{u} (d * (Fintype.card ι - d))
  have := @MorphismProperty.IsStableUnderBaseChange.respectsIso _ _ _ hs
  exact (MorphismProperty.cancel_left_of_respectsIso
    (@SmoothOfRelativeDimension.{u} (d * (Fintype.card ι - d))) _ _).2 h

variable (ι d) in
/-- Over a field the Plücker scheme of `d × n` matrices has dimension `d (n - d)`. -/
theorem topologicalKrullDim_scheme (K : Type u) [Field K] [Fintype ι]
    (h : d ≤ Fintype.card ι) :
    topologicalKrullDim (scheme K ι d) = (d * (Fintype.card ι - d) : ℕ) := by
  have hdim : ∀ J : {J : Fin d → ι // Function.Injective J},
      topologicalKrullDim (Spec (CommRingCat.of
        (HomogeneousLocalization.Away (grading K ι d) (coordinate (k := K) J.1)))) =
        (d * (Fintype.card ι - d) : ℕ) := fun J => by
    refine (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans ?_
    rw [← ringKrullDim_eq_of_ringEquiv (chartEquiv K J.2).toRingEquiv, ← card_chartVariables J.2]
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_field, zero_add]
  have hemb : ∀ J : {J : Fin d → ι // Function.Injective J}, Topology.IsOpenEmbedding
      (Proj.awayι (grading K ι d) _ (coordinate_mem_grading (k := K) J.1) one_pos) := fun J =>
    Scheme.Hom.isOpenEmbedding _
  refine le_antisymm (topologicalKrullDim_le_of_isOpenEmbedding_cover _ hemb (fun x => ?_)
    fun J => (hdim J).le) ?_
  · obtain ⟨J, hJ⟩ := Opens.mem_iSup.1 ((iSup_basicOpen_injective K ι d).ge (Opens.mem_top x))
    exact ⟨J, (Proj.opensRange_awayι _ _ _ _).ge hJ⟩
  · obtain ⟨J⟩ : Nonempty (Fin d ↪ ι) := by
      rw [← Fintype.card_fin d] at h
      exact Function.Embedding.nonempty_of_card_le h
    exact (hdim ⟨J, J.injective⟩).ge.trans (hemb ⟨J, J.injective⟩).isInducing.topologicalKrullDim_le

end SatakeTheory

end
