import Canon.Lemmas.DerivedGeometry.EtaleLift.EtaleInvariance
import Canon.Lemmas.InfinityCat.StronglyInitialFullSubcomplex
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Proofs.ArrowsDescent

/-!
# Restriction to the points over nonzero algebras

Maps into a prestack that keeps finite products are determined by their restriction to the points
over nonzero algebras: over a zero algebra such a prestack has one point.

## Main results

* `SatakeTheory.restricts_of_ends`: descent from the arrows out of the points.
* `SatakeTheory.restricts_nonzeroPart`: restriction to the points over nonzero algebras.
-/

universe u

open CategoryTheory Opposite Limits Simplicial MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry InfinityCat.LeftLocalization

noncomputable section

namespace SatakeTheory

/-- Restriction of maps over `S` to a simplicial subset of a quasicategory `K` over `S` is a trivial
fibration when it is one on the arrows out of every point of `K`. -/
theorem restricts_of_ends {S K : SSet.{u}} [SSet.Quasicategory K] (a : K ⟶ S) (R : K.Subcomplex)
    {W : Over S} (hW : SSet.leftFibrations W.hom)
    (h : ∀ x : K _⦋0⦌, Restricts (subι (sliceEnd x ≫ a) (R.preimage (sliceEnd x))) W) :
    Restricts (subι a R) W := by
  have key := restricts_ι_of_points (W := Over.mk (pullback.snd W.hom a)) R
    (MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.rlp) _ _ hW) fun x ↦ by
      refine (restricts_subInclusion_top_iff (sliceEnd x) (R.preimage (sliceEnd x))).2 ?_
      rw [restricts_over_pullback_iff]
      exact Restricts.of_arrowIso (Arrow.isoMk (Over.isoMk (Iso.refl _))
        (Over.isoMk (Iso.refl _))) (h x)
  rw [restricts_over_pullback_iff] at key
  exact Restricts.of_arrowIso (Arrow.isoMk (Iso.refl _)
    (Over.isoMk (Iso.refl _) (by simp)) (by ext1; simp)) key

/-- Maps over `S` with the same restriction, where restriction is a trivial fibration, are homotopic
over `S`, by a homotopy with constant restriction. -/
theorem exists_homotopy_of_restricts {S : SSet.{u}} {A K W : Over S} {j : A ⟶ K}
    (h : Restricts j W) {f g : K ⟶ W} (hfg : j ≫ f = j ≫ g) :
    ∃ H : K.left ⊗ Δ[1] ⟶ W.left, SSet.ι₀ ≫ H = f.left ∧ SSet.ι₁ ≫ H = g.left ∧
      H ≫ W.hom = fst _ _ ≫ K.hom ∧ j.left ▷ Δ[1] ≫ H = fst _ _ ≫ j.left ≫ f.left := by
  let D := (β_ _ _).hom ≫ HigherCat.boundaryOneTensorDesc f.left g.left
  have hD : D ≫ W.hom = fst _ _ ≫ K.hom := by
    ext n x
    have hf := ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w f) n) x.1
    have hg := ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w g) n) x.1
    change W.hom.app n (if _ then f.left.app n x.1 else g.left.app n x.1) = K.hom.app n x.1
    split_ifs
    exacts [hf, hg]
  have hjD : (j.left ▷ _) ≫ D =
      (A.left ◁ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι) ≫ fst _ _ ≫ j.left ≫ f.left := by
    ext n x
    have h' := ConcreteCategory.congr_hom
      (NatTrans.congr_app (congrArg CommaMorphism.left hfg) n) x.1
    change (if _ then f.left.app n (j.left.app n x.1) else g.left.app n (j.left.app n x.1)) =
      f.left.app n (j.left.app n x.1)
    split_ifs
    exacts [rfl, h'.symm]
  obtain ⟨w, hw, hwD, hwj⟩ := exists_extension
    (h (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι (MorphismProperty.monomorphisms.infer_property _))
    D (fst _ _ ≫ j.left ≫ f.left) hD
    (by rw [Category.assoc, Category.assoc, Over.w f, Over.w j]) hjD
  obtain ⟨h₀, h₁⟩ := HigherCat.incl_comp_eq_of_boundary_ι_whiskerRight_comp_eq
    (L := (β_ _ _).hom ≫ w) (b₀ := f.left) (b₁ := g.left) (by
      rw [BraidedCategory.braiding_naturality_left_assoc, hwD, SymmetricCategory.symmetry_assoc])
  exact ⟨w, h₀, h₁, hw, hwj⟩

variable {k : Type u} [CommRing k]

/-- The points over algebras with nonzero ring of components. -/
def nonzeroPart {K : SSet.{u + 1}} (a : K ⟶ animatedAlgebras k) : K.Subcomplex :=
  fullSubcomplex K {x | Nontrivial (pointRing (animatedAlgebras.piZero k) a x)}

variable [Algebra ℚ k] {W : Over (animatedAlgebras k)}

/-- **Restriction to the points over nonzero algebras** is a trivial fibration on maps into a
prestack that keeps finite products. -/
theorem restricts_nonzeroPart (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hW : SSet.leftFibrations W.hom) (hP : PreservesFiniteProductsOfPoints W) {K : SSet.{u + 1}}
    [SSet.Quasicategory K] (a : K ⟶ animatedAlgebras k) :
    Restricts (subι a (nonzeroPart a)) W := by
  refine restricts_of_ends a _ hW fun z => ?_
  by_cases hz : Nontrivial (pointRing (animatedAlgebras.piZero k) a z)
  · obtain ⟨c, hcz, hc, hci⟩ := exists_isStronglyInitial_slice (a ≫ animatedAlgebras.piZero k) z
    have hedge : (sliceEdge ((sliceMap a z).app _ c)).edge = (SSet.Edge.id (a.app _ z)).edge :=
      (map_sliceEdge_edge a z c).symm.trans ((congrArg (a.app _) hc).trans
        (NatTrans.naturality_apply a _ z))
    refine restricts_of_arrows hT hW hP a z (n := 1) (e := fun _ => 1)
      (CompleteOrthogonalIdempotents.unique_iff.2 rfl) _
      (fun ζ _ => ⟨⟨0⟩, by simp only [map_one, isUnit_one], fun _ _ => Subsingleton.elim _ _⟩)
      fun i => ⟨c, (mem_unitArrows_comp a _ _ c).2 ?_, ?_, ⟨?_, ?_⟩, hci.fullSubcomplex _⟩
    · simp only [map_one, isUnit_one]
    · exact (congrArg (fun x => Nontrivial (pointRing (animatedAlgebras.piZero k) a x)) hcz).mpr hz
    · exact hedge ▸
        animatedAlgebras.isEtale_of_isInvertibleEdge _ (InfinityCat.isInvertibleEdge_id _)
    · have hid : edgeMap (animatedAlgebras.piZero k) (SSet.Edge.id (a.app _ z)) = 𝟙 _ :=
        (congrArg nerve.homEquiv (SSet.Edge.map_id _ (𝟙 _ ≫ animatedAlgebras.piZero k))).trans
          (nerve.homEquiv_id _)
      refine (splitsOff_edgeMap_congr _ _ hedge _).2 ?_
      rw [hid]
      exact ⟨fun y => ⟨y, rfl⟩, rfl, fun x hx => (one_mul x).trans hx⟩
  · have := not_nontrivial_iff_subsingleton.1 hz
    refine restricts_of_arrows hT hW hP a z (n := 0) (e := fun i => isEmptyElim i.down)
      .of_subsingleton _ (fun ζ h => ?_) fun i => isEmptyElim i.down
    have : Nontrivial (pointRing (animatedAlgebras.piZero k) a _) := h
    have h01 : (0 : pointRing (animatedAlgebras.piZero k) a z) = 1 := Subsingleton.elim _ _
    have := congrArg (pointMap (animatedAlgebras.piZero k) a ζ).hom h01
    rw [map_zero, map_one] at this
    exact absurd this zero_ne_one

end SatakeTheory
