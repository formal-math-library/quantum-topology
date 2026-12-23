import Canon.Bridge.Proofs.FactorizationHomology.Conical.DiskSlimCocone
import Canon.ChainFactorization.DefectTriple.Proofs.Centre.ArrowSlices
import Canon.Lemmas.ComparisonTheorems.RelativeTensor.Proofs.ColimitObjects
import Canon.Lemmas.InfinityCat.CofinalIso
import Canon.Lemmas.Links3.Proofs.InfinityCat.ExtendedFromPart
import Canon.Lemmas.Links3.Proofs.InfinityCat.SliceParts
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Assembly.EmbeddingSpace

/-!
# Factorization homology over the disks in a manifold

The factorization homology of a `B`-manifold `M` is a colimit over the disks over `M`, the fibre
product of the disks and the slice over `M`.  The slice may be taken in its usual form, of the
simplices that end at `M`.  Likewise a functor on `B`-manifolds is left Kan extended from disks in
the usual sense for the functor that it gives between the underlying ∞-categories.

## Main results

* `BManifold.isDiskColimit_iff_pullback`
* `BManifold.isLeftKanExtendedFromDisks_iff_pointwise`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Limits SSet Topology InfinityCat
open CartesianMonoidalCategory (fst)
open InfinityCat.altSliceOver (mapOn ofSlim mapOn_fromPreimage)

noncomputable section

namespace BManifold

section Slice

variable {K L R E V : SSet.{u}} [Quasicategory E]

/-- A colimit of a diagram given after an inclusion may be formed along a cofinal map. -/
theorem exists_isColimitCocone_of_isCofinal {g : K ⟶ L}
    (hg : InfinityCat.IsCofinal g) {a : L ⟶ R} {b : K ⟶ R} (hb : g ≫ a = b) {i : E ⟶ V} {A : R ⟶ V}
    {x : E _⦋0⦌} (h : ∃ h : L ⊗ Δ[1] ⟶ E, ι₀ ≫ h ≫ i = a ≫ A ∧ IsColimitCocone h x) :
    ∃ h : K ⊗ Δ[1] ⟶ E, ι₀ ≫ h ≫ i = b ≫ A ∧ IsColimitCocone h x := by
  obtain ⟨h, h₀, hc⟩ := h
  obtain ⟨k, k₀, hk⟩ := (ComparisonTheorems.RelativeTensor.hasColimitAt_comp_iff hg (ι₀ ≫ h)).2
    ⟨h, rfl, hc⟩
  exact ⟨k, by rw [← Category.assoc, k₀, Category.assoc, Category.assoc, h₀, ← hb, Category.assoc],
    hk⟩

/-- The part of a slice over a simplicial subset as a fibre product. -/
theorem isPullback_slice {W : SSet.{u}} (S : R.Subcomplex) (j : W ⟶ R) (x : W _⦋0⦌) :
    IsPullback (S.fromPreimage (overVertex.forget x ≫ j))
      ((S.preimage (overVertex.forget x ≫ j)).ι ≫ (Export.SliceOverVertexBridge.iso x).inv) S.ι
      (Export.sliceOverVertexForget x ≫ j) :=
  (InfinityCat.LeftLocalization.isPullback_fromPreimage (overVertex.forget x ≫ j) S).flip.of_iso
    (Iso.refl _) (Iso.refl _) (Export.SliceOverVertexBridge.iso x).symm (Iso.refl _) (by simp)
    (by simp) (by simp) (by simp [InfinityCat.sliceOverVertexForget_eq])

/-- Colimits over a part of the slice may be formed with either form of the slice. -/
theorem exists_isColimitCocone_slice_iff {W : SSet.{u}} [Quasicategory W] (S : R.Subcomplex)
    (j : W ⟶ R) [Quasicategory (S.preimage j : SSet.{u})] (x : W _⦋0⦌) (i : E ⟶ V)
    (A : (S : SSet.{u}) ⟶ V) (z : E _⦋0⦌) :
    (∃ h : (S.preimage (altSliceOver.forget (yonedaEquiv.symm x) ≫ j) : SSet.{u}) ⊗ Δ[1] ⟶ E,
        ι₀ ≫ h ≫ i = S.fromPreimage _ ≫ A ∧ IsColimitCocone h z) ↔
      ∃ h : pullback S.ι (Export.sliceOverVertexForget x ≫ j) ⊗ Δ[1] ⟶ E,
        ι₀ ≫ h ≫ i = pullback.fst _ _ ≫ A ∧ IsColimitCocone h z := by
  have hp := isPullback_slice S j x
  obtain ⟨ψ, hψ, h₁, h₂⟩ := Published3.Links.SliceParts.exists_isEquivalence_ofSlim (S.preimage j) x
  have hc : ∀ {X Y : SSet.{u}} {f : X ⟶ Y}, IsEquivalence f → InfinityCat.IsCofinal f :=
    fun hf ↦ (Export.isCofinal_iff_o _).2 (FieldTheoryResults.DefectTriple.isCofinal_of_isEquivalence hf)
  constructor
  · refine exists_isColimitCocone_of_isCofinal (g := hp.isoPullback.symm.hom ≫
      mapOn (S.preimage j) (ofSlim x) (altSliceOver.ofSlim_forget x))
        ((isCofinal_iso_comp_iff _ _).2 (hc h₂)) ?_
    exact (Category.assoc _ _ _).trans ((congrArg (hp.isoPullback.inv ≫ ·) (congrArg
      (· ≫ S.fromPreimage j) (mapOn_fromPreimage (S.preimage j) (ofSlim x)
        (altSliceOver.ofSlim_forget x)))).trans hp.isoPullback_inv_fst)
  · refine exists_isColimitCocone_of_isCofinal (g := mapOn (S.preimage j) ψ hψ ≫
      hp.isoPullback.hom) ((hc h₁).comp_iso hp.isoPullback) ?_
    exact (Category.assoc _ _ _).trans ((congrArg (mapOn (S.preimage j) ψ hψ ≫ ·)
      hp.isoPullback_hom_fst).trans (congrArg (· ≫ S.fromPreimage j)
        (mapOn_fromPreimage (S.preimage j) ψ hψ)))

end Slice

variable {B : CategoryOfBasics} {P : ∀ (X : Type) [TopologicalSpace X], Prop} [IsManifoldProperty P]
  {V : SSet.{1}} (q : V ⟶ NFin.{1}) [IsSymmetricMonoidal q]

attribute [local instance] quasicategory_underlying

local instance : Quasicategory (underlying q : SSet.{1}) := quasicategory_fibre q _

local instance : Quasicategory (disksUnder B P : SSet.{1}) := by
  rw [disksUnder_eq]
  infer_instance

/-- **Factorization homology as a colimit**: `x` is the factorization homology of the `B`-manifold
`M` with coefficients in `A` exactly when it is a colimit of `A` over the disks over `M`, the fibre
product of `Disk(B)` and the slice of the `∞`-category of `B`-manifolds over `M`. -/
theorem isDiskColimit_iff_pullback (M : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌)
    (A : (Disk B P : SSet.{1}) ⟶ V) (x : (underlying q : SSet.{1}) _⦋0⦌) :
    IsDiskColimit M q A x ↔
      ∃ h : pullback (Disk B P).ι (Export.sliceOverVertexForget M ≫ (underlying _).ι) ⊗ Δ[1] ⟶
          (underlying q : SSet.{1}),
        ι₀ ≫ h ≫ (underlying q).ι = pullback.fst _ _ ≫ A ∧ IsColimitCocone h x :=
  exists_isColimitCocone_slice_iff (Disk B P) (underlying (mfldTensor.proj B P)).ι M
    (underlying q).ι A x

/-- **Left Kan extension from disks**: a functor `F` on `B`-manifolds is left Kan extended from
disks exactly when the functor that it gives between the underlying `∞`-categories is the pointwise
left Kan extension of its restriction to the disks. -/
theorem isLeftKanExtendedFromDisks_iff_pointwise (F : mfldTensor B P ⟶ V)
    (hF : F ≫ q = mfldTensor.proj B P) :
    IsLeftKanExtendedFromDisks B q F ↔ InfinityFoundations.IsPointwiseLeftKanExtension
      (disksUnder B P).ι ((disksUnder B P).ι ≫ underlyingMap F hF) (underlyingMap F hF)
      (fst _ _ ≫ (disksUnder B P).ι ≫ underlyingMap F hF) := by
  rw [Published3.Links.PointwiseExtension.isPointwiseLeftKanExtension_restrict_iff]
  refine (and_iff_right hF).trans (forall_congr' fun x ↦ ?_)
  exact (HomologyTheories.isLeftKanExtendedAt_iff_isColimitCylinder_slimCocone _ F hF x).trans
    (Published3.Links.ExtendedFromPart.isColimitCocone_slice_iff _ x _ _).symm

end BManifold

end
