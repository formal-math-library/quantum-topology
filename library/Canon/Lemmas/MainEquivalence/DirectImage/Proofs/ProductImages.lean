import Canon.Lemmas.MainEquivalence.Families.Proofs.SliceSheaves
import Canon.Lemmas.MainEquivalence.DirectImage.Proofs.ClassicalImages
import Canon.Lemmas.MainEquivalence.Slice.DiscreteClasses

/-!
# Direct images from the slices of points of a product with an affine

A point of `S × Y` that comes from a classical point of `Y` gives an affine prestack over `S × Y`.
The direct image of its structure sheaf to `Y` is that from the affine prestack of the classical
point.  Functions on the affine `S` act on it through their values at the point.

## Main results

* `SatakeTheory.MainEquivalence.exists_image_iso_of_edge`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftPullback
  isTriangulated_pullbackColourMap linearColours monoidalLinearColours linear_pullbackColourMap

/-- **The direct image from the slice of a point of a product with an affine** is that from the
slice of its second component.  Functions on the affine act through their values. -/
theorem exists_image_iso_of_edge {S Y : Prestack k} {s : DiscretePoint S.proj}
    (hs : IsStronglyInitial s.pt) {P : ClassicalPrestack k} (η : P.animatedPoints ⟶ Y.obj)
    {A : P.obj} {v : (Prestack.prod S Y).points _⦋0⦌}
    (hv : (Hom.points (prod.snd S Y)).app _ v = imagePoint η A) {r : s.R ⟶ P.p.obj A}
    {a : Edge s.pt ((Hom.points (prod.fst S Y)).app _ v)}
    (ha : S.proj.app _ a.edge = (discreteEdge r).edge)
    {G : ColoursQCoh hm (pointSlice _ v) ⥤ ColoursQCoh hm (Prestack.prod S Y)}
    (adjG : pullbackColourMap hm (pointSlice.toBase _ v) ⊣ G)
    {F : ColoursQCoh hm (Prestack.prod S Y) ⥤ ColoursQCoh hm Y}
    (adjF : pullbackColourMap hm (Prestack.prod.snd S Y) ⊣ F)
    {Q : StableHomotopy (isStableCategory_qcoh (pointSlice Y (imagePoint η A))) ⥤
      StableHomotopy (isStableCategory_qcoh Y)}
    (adjQ : hoPull (pointSlice.toBase Y (imagePoint η A)) ⊣ Q)
    {R : Type u} [CommRing R] [Algebra k R] (ρ : R →ₐ[k] End (𝟙_ (ColoursQCoh hm S))) :
    ∃ κ : (toColours hm Y).inv.obj (F.obj (G.obj (𝟙_ _))) ≅ Q.obj (unitObject _), ∀ c,
      (toColours hm Y).inv.map (F.map ((fstAction ρ Y c).app (G.obj (𝟙_ _)))) ≫ κ.hom =
        κ.hom ≫ Q.map ((functionValues (initialPoint η A) (isStronglyInitial_initialPoint η A)).symm
          (r.hom ((functionsAt hm s hs).symm (ρ c)))) := by
  obtain ⟨j, κ, χ, -, hjv, hχ⟩ := exists_image_iso hv adjG adjF adjQ ρ
  refine ⟨κ, fun c => (hχ c).2.trans (congrArg (fun f => κ.hom ≫ Q.map f) ?_)⟩
  have hv₀ := pointSlice.toBase_identityPoint _ v
  have hv' : (Prestack.prod S Y).proj.app _ v = discreteVertex (P.p.obj A) :=
    (congrArg (fun q : (Prestack.prod S Y).points ⟶ _ => q.app _ v)
      (Hom.points_proj (prod.snd S Y))).symm.trans
        ((congrArg (Y.proj.app _) hv).trans (hom_app_imagePoint η A))
  let z : DiscretePoint (pointSlice _ v).proj := ⟨pointSlice.identityPoint _ v, P.p.obj A,
    (congrArg ((Prestack.prod S Y).proj.app _) hv₀).trans hv'⟩
  have hz : IsStronglyInitial z.pt := HomInitial.isStronglyInitial_identity v
  let φ := functionValues (initialPoint η A) (isStronglyInitial_initialPoint η A)
  have h₁ : mapUnit (pullbackColourMap hm j) (colourFunction hm _ (χ c)) =
      functionsAt hm z hz (φ (χ c)) :=
    (congrArg (mapUnit _) (functionsAt_functionValues hm (initialPoint η A)
      (isStronglyInitial_initialPoint η A) (χ c)).symm).trans
        (mapUnit_functionsAt_of_edge hm j (isStronglyInitial_initialPoint η A) hz
          (x := initialPoint η A) (x' := z) (ε := (Edge.id _).ofEq rfl hjv.symm)
          (φ := 𝟙 (P.p.obj A))
          (_root_.MainEquivalence.id_edge_over (initialPoint η A)) (φ (χ c)))
  have h₂ : mapUnit (pullbackColourMap hm (pointSlice.toBase _ v ≫ prod.fst S Y)) (ρ c) =
      functionsAt hm z hz (r.hom ((functionsAt hm s hs).symm (ρ c))) :=
    (congrArg (mapUnit _) ((functionsAt hm s hs).apply_symm_apply (ρ c)).symm).trans
      (mapUnit_functionsAt_of_edge hm (pointSlice.toBase _ v ≫ prod.fst S Y) hs hz (x := s)
        (x' := z) (ε := a.ofEq rfl (congrArg ((Hom.points (prod.fst S Y)).app _) hv₀).symm) (φ := r)
        ha ((functionsAt hm s hs).symm (ρ c)))
  exact (φ.symm_apply_apply (χ c)).symm.trans (congrArg φ.symm
    ((functionsAt hm z hz).injective (h₁.symm.trans ((hχ c).1.trans h₂))))

end SatakeTheory.MainEquivalence
