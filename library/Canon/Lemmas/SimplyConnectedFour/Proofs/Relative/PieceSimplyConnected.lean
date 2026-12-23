/-
Pieces of a simply connected gluing along a simply connected seam.
-/
import Canon.Lemmas.FundamentalGroup.VanKampenFree
import Canon.Lemmas.SimplyConnectedFour.Proofs.Boundary.Double
import Canon.Lemmas.SimplyConnectedFour.Proofs.Relative.GlueHomology

/-!
# Pieces of a simply connected gluing

If a gluing of two connected bordisms along a simply connected manifold is simply connected, then
so is the first piece: by van Kampen its group is a free factor of that of the whole.

## Main results

* `SimplyConnectedFour.simplyConnectedSpace_left_of_glue`
-/

open Set Function Topology
open BordismB (glue glueInl glueInr)
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

variable {A L C : BordismB.ClosedOrientedManifold 3}

/-- **A piece of a simply connected gluing** along a simply connected seam is simply connected. -/
theorem simplyConnectedSpace_left_of_glue (X : BordismB A L) (Y : BordismB L C)
    [SimplyConnectedSpace L.carrier] [ConnectedSpace X.carrier] [ConnectedSpace Y.carrier]
    [SimplyConnectedSpace (glue X Y).carrier] : SimplyConnectedSpace X.carrier := by
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 4) X.carrier
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 4) Y.carrier
  set e₁ := inlMap X Y
  set e₂ := inrMap X Y
  have he₁ : IsClosedEmbedding e₁ :=
    e₁.continuous.isClosedEmbedding (BordismB.injective_glueInl X Y)
  have he₂ : IsClosedEmbedding e₂ :=
    e₂.continuous.isClosedEmbedding (BordismB.injective_glueInr X Y)
  have hcov : range e₁ ∪ range e₂ = univ := BordismB.range_glueInl_union_range_glueInr X Y
  have hmeet : ∀ x y, e₁ x = e₂ y → ∃ p, X.outEnd p = x ∧ Y.inEnd p = y := fun x y h => by
    obtain ⟨p, hx, hy⟩ := (BordismB.glueInl_eq_glueInr_iff X Y x y).1 h
    exact ⟨p, hx.symm, hy.symm⟩
  have hseam : ∀ p, e₁ (X.outEnd p) = e₂ (Y.inEnd p) := fun p =>
    (BordismB.glueInl_eq_glueInr_iff X Y _ _).2 ⟨p, rfl, rfl⟩
  set Q₁ := range X.outCollar
  set Q₂ := range Y.inCollar
  have hd₁ : Q₁.DeformsInto (range X.outEnd) := by
    rw [show Q₁ = X.outCollar '' univ from image_univ.symm, show range X.outEnd =
      X.outCollar '' range fun y => (Manifold.halfLineMk 0, y) from range_comp X.outCollar _]
    exact (deformsInto_halfLine_zero L.carrier).image X.isOpenEmbedding_outCollar.isEmbedding
  have hd₂ : Q₂.DeformsInto (range Y.inEnd) := by
    rw [show Q₂ = Y.inCollar '' univ from image_univ.symm, show range Y.inEnd =
      Y.inCollar '' range fun y => (Manifold.halfLineMk 0, y) from range_comp Y.inCollar _]
    exact (deformsInto_halfLine_zero L.carrier).image Y.isOpenEmbedding_inCollar.isEmbedding
  have hs₁ : range X.outEnd ⊆ Q₁ := range_subset_iff.2 fun y => ⟨(_, y), rfl⟩
  have hs₂ : range Y.inEnd ⊆ Q₂ := range_subset_iff.2 fun y => ⟨(_, y), rfl⟩
  set S : Set (glue X Y).carrier := range (e₁ ∘ X.outEnd)
  have hr₁ : e₁ '' range X.outEnd = S := (range_comp e₁ X.outEnd).symm
  have hr₂ : e₂ '' range Y.inEnd = S := by
    rw [← range_comp]
    exact congrArg range (funext fun p => (hseam p).symm)
  have hcap : range e₁ ∩ range e₂ ⊆ S := by
    rintro _ ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
    obtain ⟨p, rfl, -⟩ := hmeet x y hy.symm
    exact ⟨p, rfl⟩
  set U : Set (glue X Y).carrier := range e₁ ∪ e₂ '' Q₂
  set V : Set (glue X Y).carrier := range e₂ ∪ e₁ '' Q₁
  have hU : IsOpen U := by
    refine isOpen_union_image he₂ hcov Y.isOpenEmbedding_inCollar.isOpen_range ?_
    rintro y ⟨x, hx⟩
    obtain ⟨p, -, rfl⟩ := hmeet x y hx
    exact hs₂ (mem_range_self p)
  have hV : IsOpen V := by
    refine isOpen_union_image he₁ ((union_comm _ _).trans hcov)
      X.isOpenEmbedding_outCollar.isOpen_range ?_
    rintro x ⟨y, hy⟩
    obtain ⟨p, rfl, -⟩ := hmeet x y hy.symm
    exact hs₁ (mem_range_self p)
  have hUV : U ∪ V = univ :=
    eq_univ_of_subset (union_subset_union subset_union_left subset_union_left) hcov
  have hS₁ : S ⊆ range e₁ := hr₁.symm.subset.trans (image_subset_range _ _)
  have hS₂ : S ⊆ range e₂ := hr₂.symm.subset.trans (image_subset_range _ _)
  have hinter : U ∩ V = e₁ '' Q₁ ∪ e₂ '' Q₂ := by
    ext z
    constructor
    · rintro ⟨h | h, h' | h'⟩
      · exact Or.inl (image_mono hs₁ (hr₁.symm ▸ hcap ⟨h, h'⟩))
      · exact Or.inl h'
      · exact Or.inr h
      · exact Or.inl h'
    · rintro (h | h)
      · exact ⟨Or.inl (image_subset_range _ _ h), Or.inr h⟩
      · exact ⟨Or.inr h, Or.inl (image_subset_range _ _ h)⟩
  have hR₁ := he₁.isClosed_range
  have hR₂ := he₂.isClosed_range
  have hdU : U.DeformsInto (range e₁) := by
    have h := (deformsInto_of_subset (subset_refl (range e₁))).union (A := range e₁)
      (B := range e₂) hR₁ hR₂ (subset_refl _) (image_subset_range _ _) (subset_refl _)
      (image_mono hs₂) (fun z hz => ⟨hS₁ (hcap ⟨hz.1.1, hz.1.2⟩), hr₂.symm ▸ hcap hz.1⟩)
      (hd₂.image he₂.isEmbedding)
    rwa [hr₂, union_eq_left.2 hS₁] at h
  have hdV : V.DeformsInto (range e₂) := by
    have h := (deformsInto_of_subset (subset_refl (range e₂))).union (A := range e₂)
      (B := range e₁) hR₂ hR₁ (subset_refl _) (image_subset_range _ _) (subset_refl _)
      (image_mono hs₁) (fun z hz => ⟨hz.1.1, hr₁.symm ▸ hcap ⟨hz.1.2, hz.1.1⟩⟩)
      (hd₁.image he₁.isEmbedding)
    rwa [hr₁, union_eq_left.2 hS₂] at h
  have hdI : (e₁ '' Q₁ ∪ e₂ '' Q₂).DeformsInto S := by
    have h := (hd₁.image he₁.isEmbedding).union (A := range e₁) (B := range e₂) hR₁ hR₂
      (image_subset_range _ _) (image_subset_range _ _) (image_mono hs₁) (image_mono hs₂)
      (fun z hz => ⟨hr₁.symm ▸ hcap hz.1, hr₂.symm ▸ hcap hz.1⟩) (hd₂.image he₂.isEmbedding)
    rwa [hr₁, hr₂, union_self] at h
  have hUc : IsPathConnected U := SingularHomology.isPathConnected_of_deformsInto hdU
    subset_union_left (isPathConnected_range e₁.continuous)
  have hVc : IsPathConnected V := SingularHomology.isPathConnected_of_deformsInto hdV
    subset_union_left (isPathConnected_range e₂.continuous)
  have hUVs : IsSimplyConnected (U ∩ V) := hinter ▸ hdI.isSimplyConnected
    ((hr₁.symm.subset.trans (image_mono hs₁)).trans subset_union_left)
    (((he₁.comp X.isClosedEmbedding_outCollar_zero).isEmbedding.toHomeomorph.symm
      ).toHomotopyEquiv.simplyConnectedSpace)
  obtain ⟨x₀, hx₀U, hx₀V⟩ := hUVs.nonempty
  have : SimplyConnectedSpace ↥(U ∩ V) := hUVs
  obtain ⟨e, -, -⟩ := FundamentalGroup.exists_coprod_mulEquiv_of_isOpen_union hU hV hUV hUc hVc
    hUVs.isPathConnected hx₀U hx₀V inferInstance
  have hπ : Subsingleton (FundamentalGroup U ⟨x₀, hx₀U⟩) :=
    ((e.injective.comp Monoid.Coprod.inl_injective).subsingleton :)
  have := isPathConnected_iff_pathConnectedSpace.1 hUc
  have : SimplyConnectedSpace U := simply_connected_iff_loops_nullhomotopic.2
    ⟨inferInstance, fun x γ => by
      have : Subsingleton (FundamentalGroup U x) :=
        (FundamentalGroup.fundamentalGroupMulEquivOfPath
          (PathConnectedSpace.somePath x (⟨x₀, hx₀U⟩ : U))).toEquiv.subsingleton
      exact Quotient.exact (this.elim
        (Path.Homotopic.Quotient.mk γ) (Path.Homotopic.Quotient.mk (Path.refl x)))⟩
  obtain ⟨f, -⟩ := hdU.exists_homotopyEquiv subset_union_left
  have : SimplyConnectedSpace (range e₁) := f.simplyConnectedSpace
  exact (he₁.isEmbedding.toHomeomorph).toHomotopyEquiv.simplyConnectedSpace

end SimplyConnectedFour

end
