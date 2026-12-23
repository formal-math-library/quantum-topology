import Canon.Lemmas.MainEquivalence.DirectImage.Proofs.FixedFunctions
import Canon.Lemmas.MainEquivalence.DirectImage.Proofs.AffineFixed
import Canon.Lemmas.MainEquivalence.DirectImage.Proofs.FunctionBaseChange
import Canon.Lemmas.MainEquivalence.DirectImage.Proofs.Homotopies

/-!
# Direct images of fixed functions

Let `h` be an endomorphism of an affine prestack `U` over a smooth Artin stack `V`. If over the
smooth affines over `V` the functions on `U` that `h` does not change are finite, and these and the
differences `h^* z - z` span the functions, then the cone of `h^* - 1` on the direct image of the
structure sheaf has a dual.

Main result: `SatakeTheory.MainEquivalence.exists_exactPairing_of_fixedFunctions`.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat MonoidalCategory DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
  Pretriangulated

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftPullback isTriangulated_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- **The direct image of the fixed functions** is perfect if they are finite. -/
theorem exists_exactPairing_of_fixedFunctions {U V : Prestack k} (hV : IsArtinStack V)
    (hs : IsSmoothStack V) (f : U ⟶ V) {x : U.points _⦋0⦌} (hx : IsStronglyInitial x) {h : U ⟶ U}
    {w : h ≫ f = f} (hf : ∀ x : DiscretePoint V.proj, IsSmoothPoint V x.pt →
      HasFiniteFixedFunctions h w x)
    {G : ColoursQCoh hm U ⥤ ColoursQCoh hm V} (adj : pullbackColourMap hm f ⊣ G)
    {N : ColoursQCoh hm V} {p : G.obj (𝟙_ _) ⟶ N} {d : N ⟶ (G.obj (𝟙_ _))⟦(1 : ℤ)⟧}
    (hN : Triangle.mk (directImageMap adj adj h w - 𝟙 _) p d ∈ distTriang _) :
    ∃ P, Nonempty (ExactPairing N P) := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory U.obj.left := quasicategory_of_leftFibrations U.property
  have : Quasicategory V.obj.left := quasicategory_of_leftFibrations V.property
  have : Quasicategory (pathFibreProduct (𝟙 V.obj) f.hom).left :=
    quasicategory_of_leftFibrations (pathReplacement f).property
  let π := pathReplacement.proj f
  let ι := pathReplacement.incl f
  let h' := pathReplacementMap h w
  have hh' : h' ≫ π = π := pathReplacementMap_proj h w
  have hπ : leftFibrations (Hom.points π) := pathReplacement.leftFibrations_points f
  have hι : InfinityCat.IsEquivalence (Hom.points ι) := isEquivalence_section_of_rlp
    (InfinityCat.pathFibreProduct.trivialFibrations_snd_id f.hom V.property)
    (congrArg Hom.points (pathReplacement.incl_snd f))
  have ha : IsAffineMorphism (Hom.points π) := isAffineMorphism_points_of_dgPointsMap _
    (isAffineMorphism_dgPointsMap_of_isStronglyInitial (isEquivalence_toAnimated k) hV.2.1 π
      (leftFibrations_dgPointsMap π hπ) ⟨_, hι.isStronglyInitial_app hx⟩)
  obtain ⟨S, adjS, -⟩ := exists_affineProjection hm π hπ ha
  have eι : ι ≫ π = f := pathReplacement.incl_proj f
  have : IsIso (directImageMap adjS adj ι eι) := isIso_directImageMap _ _ _ _ hι
  let i := (asIso (directImageMap adjS adj ι eι)).symm
  have hi : (directImageMap adj adj h w - 𝟙 _) ≫ i.hom =
      i.hom ≫ (directImageMap adjS adjS h' hh' - 𝟙 _) := by
    have h₁ := directImageMap_comp adjS adjS adj h' hh' ι eι ((Category.assoc _ _ _).trans
      ((congrArg (ι ≫ ·) hh').trans eι))
    have h₂ := directImageMap_comp adjS adj adj ι eι h w ((Category.assoc _ _ _).trans
      ((congrArg (h ≫ ·) eι).trans w))
    have h₃ := h₁.symm.trans
      ((directImageMap_congr adjS adj (incl_pathReplacementMap h w) _ _).trans h₂)
    rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id]
    exact congrArg (· - i.hom) ((Iso.comp_inv_eq _).2 ((Category.assoc _ _ _).trans
      ((Iso.eq_inv_comp _).2 h₃.symm).symm).symm)
  refine exists_exactPairing_of_smoothPoints hV hs fun v hv => ?_
  obtain ⟨q, e, a, hq, θ, φ, hθ, he, hφ, hspan⟩ := hf v hv
  let t := Prestack.pointSlice.toBase V v.pt
  let g := strictPullback.fst t π hπ
  let b := strictPullback.snd t π hπ
  have hsq := (strictPullback.isPullback_points t π hπ).flip
  have hg : leftFibrations (Hom.points g) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp) hsq hπ
  have hga : IsAffineMorphism (Hom.points g) := ha.of_isPullback_over hπ V.property
    (by rw [Hom.points_proj t]; exact (Prestack.pointSlice V v.pt).property) hsq
  obtain ⟨Γ, adjΓ, -⟩ := exists_affineProjection hm g hg hga
  let h'' : strictPullback t π hπ ⟶ strictPullback t π hπ :=
    ObjectProperty.homMk (chartBaseChangeMap v h w)
  have hh'' : h'' ≫ g = g := ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    ((Limits.pullback.lift_fst _ _ _).trans (Category.comp_id _)))
  have hb : h'' ≫ b = b ≫ h' := ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    (Limits.pullback.lift_snd _ _ _))
  obtain ⟨j, hj⟩ := exists_directImage_iso hπ ha adjS (strictPullback.condition t π hπ).symm hsq
    adjΓ hh' hh'' hb
  have hj' : (pullbackColourMap hm t).map (directImageMap adjS adjS h' hh' - 𝟙 _) ≫ j.hom =
      j.hom ≫ (directImageMap adjΓ adjΓ h'' hh'' - 𝟙 _) := by
    rw [Functor.map_sub, Preadditive.sub_comp, Preadditive.comp_sub, hj,
      CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  have : Algebra.Smooth k (DiscretePoint.identity v).R := DiscretePoint.algebra_smooth hs v hv
  let x₀ : DiscretePoint (Prestack.pointSlice V v.pt).proj := DiscretePoint.identity v
  let q₀ : DiscretePoint (strictPullback t π hπ).proj := q
  have hT := (pullbackColourMap hm t).map_distinguished _ (distinguished_of_conj i hi hN)
  have hT' := distinguished_of_conj (N := (pullbackColourMap hm t).obj N) j hj' hT
  exact exists_exactPairing_of_fixedFunctions_hom (x := x₀)
    (HomInitial.isStronglyInitial_identity v.pt) (q := q₀) hq hh'' e a hθ he hφ hspan adjΓ hT'

end SatakeTheory.MainEquivalence

end
