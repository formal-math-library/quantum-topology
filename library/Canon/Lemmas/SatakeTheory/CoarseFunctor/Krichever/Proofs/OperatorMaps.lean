import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.ExteriorImages
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.FramedMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.FrameVectors

/-!
# Maps from the powers of the crystals of operators

Let `x` be a point of a proper curve and `M` the sections over frames at `x` of a framed sheaf `N`.
The maps to a direct image of `M` from a power of the crystal of operators with poles at `x` are the
maps to `N` from a power of the colour with poles at `x`.  The values at products of coefficients
and vectors of a representation are those at products of coefficients of the colour.

## Main results

* `SatakeTheory.CoarseFunctor.framedPolar_coef`: the coefficients of the colours.
* `SatakeTheory.CoarseFunctor.exists_operatorEquiv`: the maps and their values.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits DerivedGeometry LanglandsSpectral LanglandsStatement
  SatakeTheory.Tori Opposite MonoidalCategory BraidRep InfinityCat LanglandsSpectral.RankOne
  SatakeTheory.CoarseFunctor.FramedFamily
open DerivedGeometry.Prestack (isStableCategory_qcoh pullbackColourMap algebraPoints sheafPullback)
open LanglandsTheory.RanTuples (Labels)
open LanglandsTheory.CrystalPoint (schemePrestack)

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] uniqueLabels

attribute [local instance] preadditiveColours monoidalPreadditiveColours hasShiftColours
  hasZeroObjectColours additiveShiftColours pretriangulatedColours commShiftPullback
  isTriangulated_pullbackColourMap linearColours monoidalLinearColours linear_pullbackColourMap
  Hom.monoid Hom.commMonoid

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}

section Vectors

theorem pointVector_trans {Z : Prestack k} {z : Prestack.point k ⟶ Z}
    {A : StableHomotopy (isStableCategory_qcoh Z)} {C C' : ColoursQCoh hm Z}
    (i : (toColours hm Z).obj A ≅ C) (j : C' ≅ C)
    (u : 𝟙_ _ ⟶ (pullbackColourMap hm z).obj C') : pointVector hm (i ≪≫ j.symm) u =
      pointVector hm i (u ≫ (pullbackColourMap hm z).map j.hom) := by
  refine congrArg (toColours hm (Prestack.point k)).preimage (congrArg (_ ≫ ·) ?_)
  refine (congrArg (fun f => u ≫ f ≫ _) ((pullbackColourMap hm z).map_comp j.hom i.inv)).trans ?_
  simp only [Category.assoc]

variable {X : Over (Spec (CommRingCat.of k))} {W E : Prestack k} {e : E ⟶ W} {H : Type u}
  [CommRing H] [HopfAlgebra k H] (R : RepresentationVectors (pullbackColourMap hm e) k H)
  {x₁ : Prestack.point k ⟶ (schemePrestack X).deRham} (D : PoleVectors (pullbackColourMap hm x₁))

theorem frameVector_eq (v₀ : Prestack.point k ⟶ E) {V : FDComod.{u, u} k H}
    (ξ : Module.Dual k V) : frameVector R v₀ ξ =
      mapVector (pullbackColourMap hm v₀) (R.vector V ξ) ≫
        ((colourPullbacks hm).comp rfl).hom.app (R.obj V) :=
  (Category.assoc _ _ _).symm

/-- Products of the coefficients, from an isomorphic exterior power. -/
theorem operatorVector_eq {b n : ℕ} {y : Prestack.point k ⟶ tuplesDeRham X (Labels.{u} b)}
    (hx : ∀ a : Fin (b + 1), y ≫ tupleEntry a = x₁)
    {C' : ColoursQCoh hm (tuplesDeRham X (Labels.{u} b))} (ι : C' ≅ exteriorPower
      (colourPullbacks hm) (tupleEntry (X := X) (b := b)) (D.obj n) (List.finRange (b + 1)))
    {m : Fin (b + 1) → ℕ} {v : 𝟙_ _ ⟶ (pullbackColourMap hm y).obj C'}
    (hv : v ≫ (pullbackColourMap hm y).map ι.hom =
      exteriorPowerVector (colourPullbacks hm) hx fun a => D.coef n (m a - n)) :
    pointVector hm ((toColours hm _).objObjPreimageIso _ ≪≫ ι.symm) v = operatorVector D n hx m :=
  (pointVector_trans _ _ _).trans (congrArg (pointVector hm _) hv)

end Vectors

variable {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {x : (algebraPoints X).sections}
  {W E : Prestack k} {e : E ⟶ W} {he : SSet.leftFibrations (Prestack.Hom.points e)} {H : Type u}
  [CommRing H] [HopfAlgebra k H] (R : RepresentationVectors (pullbackColourMap hm e) k H)
  {x₁ : Prestack.point k ⟶ (schemePrestack X).deRham} (D : PoleVectors (pullbackColourMap hm x₁))
  (hx₁ : constantPoint (Labels.{u} 0) x ≫ tupleEntry 0 = x₁)

/-- The coefficients of the colours with poles. -/
theorem framedPolar_coef {V : FDComod.{u, u} k H} (n : ℕ) (m : ℤ) (ξ : Module.Dual k V) :
    letI := convolution (framedPullbacks hm e he)
      (toColours hm ((framedSpreads x e he).obj (all x)))
    (framedPolar e he hx₁ default R D).coef V n m ξ =
      (hasPush_tuples e he (Labels.{u} 0) hm _).coeff (constantTuple_comp_toAll x (Labels.{u} 0))
        (vectorMul ((framedPullbacks hm e he).map (constantTuple x (Labels.{u} 0)))
          (pullVector (framePoint_comp_eq e he default) (R.vector V ξ))
          (pullVector (toPoint_comp_eq e he hx₁) (D.coef n m))) :=
  rfl

/-- **Maps from the powers of the crystals of operators** to the sections of a framed sheaf, with
their values at a framed bundle `u`. -/
theorem exists_operatorEquiv {u : Prestack.point k ⟶ (framedSpreads x e he).obj (𝟙_ _)} {b : ℕ}
    {z : Prestack.point k ⟶ spreadPrestack X W (Labels.{u} b)}
    (hz : u ≫ constantSpread (Labels.{u} b) e he = z)
    {y : Prestack.point k ⟶ tuplesDeRham X (Labels.{u} b)} (hy : z ≫ spreadProj X W _ = y)
    {v₀ : Prestack.point k ⟶ E} (hv₀ : u ≫ framePoint e he = v₀)
    (hg : ∀ j, z ≫ entryValue X W j = v₀ ≫ e) (hx : ∀ a : Fin (b + 1), y ≫ tupleEntry a = x₁)
    {u' : Prestack.point k ⟶ (framedSpreads x e he).obj (all x)}
    (hu' : u ≫ (framedSpreads x e he).map (toAll _) = u') (V : FDComod.{u, u} k H) (n : ℕ)
    {Φ : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X (Labels.{u} b))) ⥤
      StableHomotopy (isStableCategory_qcoh (spreadPrestack X W (Labels.{u} b)))}
    (θ : Φ ⋙ toColours hm _ ≅ (hoPull (spreadProj X W _) ⋙ toColours hm _) ⋙
      tensorLeft (exteriorPower (colourPullbacks hm) (entryValue X W) (R.obj V)
        ((List.finRange (b + 1)).map ULift.up)))
    {A : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X (Labels.{u} b)))}
    {M : StableHomotopy (isStableCategory_qcoh (ranSpread X W))}
    {N : StableHomotopy (isStableCategory_qcoh ((framedSpreads x e he).obj (all x)))}
    (a : Φ.obj A ⟶ (hoPull (spreadRange X W _)).obj M)
    (ha : ∀ B, Function.Bijective fun φ : B ⟶ A => Φ.map φ ≫ a)
    {ε : (sheafPullback (forgetPoint x e he (.ofKind ⊤) ≫ (allSpreadIso X W).hom)).obj M ⟶
      (sheafPullback ((framedSpreads x e he).map (toAll _))).obj N}
    (hε : ∀ Z, Function.Bijective fun φ : Z ⟶ M =>
      (sheafPullback (forgetPoint x e he (.ofKind ⊤) ≫ (allSpreadIso X W).hom)).map φ ≫ ε)
    {r : (hoPull z).obj ((hoPull (spreadRange X W _)).obj M) ⟶ (hoPull u').obj N}
    (hr : Arrow.mk r = Arrow.mk ((hoPull (u ≫ (framedSpreads x e he).map (pointSubset x))).map ε)) :
    letI := convolution (framedPullbacks hm e he)
      (toColours hm ((framedSpreads x e he).obj (all x)))
    ∃ β : (operatorPower D n b ⟶ A) ≃ (tensorPow ((framedPolar e he hx₁ default R D).obj V n)
        ((List.finRange (b + 1)).map ULift.up.{u}).length ⟶ N),
      ∀ φ (ξ : Fin (b + 1) → Module.Dual k V) (m : Fin (b + 1) → ℕ),
        operatorVector D n hx m ≫ (hoPull y).map φ ≫
          (tensorVector (hoPullComp hy) (toColoursPull hm z) θ
            (exteriorPowerVector (colourPullbacks hm) hg fun j =>
              frameVector R v₀ (ξ j.down))).app A ≫ (hoPull z).map a ≫ r =
          unitMapValue hu' (nonempty_toColours_unitObject_iso hm (Prestack.point k)).some
            ((toColoursPull hm u').inv.app N) ((unitPow _ fun j =>
              (framedPolar e he hx₁ default R D).coef V n
                (m (((List.finRange (b + 1)).map ULift.up.{u}).get j).down - n)
                  (ξ (((List.finRange (b + 1)).map ULift.up.{u}).get j).down)) ≫ β φ) := by
  obtain ⟨ι, hι⟩ := exists_exteriorProduct_map_iso
    (F := fun j : Labels.{u} b => (colourPullbacks hm).map (tupleEntry (X := X) j.down))
    (pullbackColourMap hm y) (fun _ => D.obj n) ULift.up (List.finRange (b + 1))
  obtain ⟨β, hβ⟩ := exists_framedEquiv hz hy hv₀ rfl hg (fun j => tuplesDiagonal_tupleEntry _ 0)
    hx₁ (fun j => hx j.down) hu' (hasPush_tuples e he (Labels.{u} 0) hm _)
    ((List.nodup_finRange _).map ULift.up_injective)
    (fun j => List.mem_map.2 ⟨j.down, List.mem_finRange _, rfl⟩) θ
    ((toColours hm _).objObjPreimageIso _ ≪≫ ι.symm) a ha hε hr
  refine ⟨β, fun φ ξ m => ?_⟩
  have H := hβ φ (fun j => R.vector V (ξ j.down)) fun j => D.coef n (m j.down - n)
  have h₁ : pointVector hm ((toColours hm _).objObjPreimageIso _ ≪≫ ι.symm)
      (exteriorPowerVector (colourPullbacks hm) (fun j : Labels.{u} b => hx j.down)
        fun j => D.coef n (m j.down - n)) = operatorVector D n hx m :=
    operatorVector_eq D hx ι (hι _)
  have h₂ : (fun j => (framedPolar e he hx₁ default R D).coef V n
      (m (((List.finRange (b + 1)).map ULift.up.{u}).get j).down - n)
        (ξ (((List.finRange (b + 1)).map ULift.up.{u}).get j).down)) = _ :=
    funext fun j => framedPolar_coef R D hx₁ n _ _
  rw [h₂]
  refine Eq.trans ?_ H
  refine congrArg₂ (fun p q => p ≫ (hoPull y).map φ ≫
    (tensorVector (hoPullComp hy) (toColoursPull hm z) θ q).app A ≫ (hoPull z).map a ≫ r) h₁.symm ?_
  exact congrArg (exteriorPowerVector (colourPullbacks hm) hg)
    (funext fun j => frameVector_eq R v₀ _)

end SatakeTheory.CoarseFunctor

end
