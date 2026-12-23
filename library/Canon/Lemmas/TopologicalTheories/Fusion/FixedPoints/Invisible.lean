/-
Central 2-morphisms through a point have no monodromy.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.FixedPoints.ImageSquares
import Canon.Lemmas.TopologicalTheories.Fusion.FixedPoints.Monodromy

/-!
# Central 2-morphisms through a point

The image of a monodromy commutes with the transport of a compatible 2-morphism. So when the
image of `φ` followed by a point `r` is compatible, the target is a compatible 1-morphism and the
transports of `r` are injective, the monodromy fixes `φ`; if `φ` has a retraction its source is
compatible.

## Main results

* `FarTopology.Fusion.Transported.map₂_monodromy`: monodromy against transports.
* `FarTopology.Fusion.monodromy_comp_of_central_point`: the monodromy fixes `φ`.
* `FarTopology.Fusion.isCompatible_of_central_point`: the compatibility.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {M : Type u₂} [Bicategory.{w₂, v₂} M]
  {MZ : MonoidalBicategory Z} {C : MonoidalBicategory M}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}
  {K : CentralHomomorphism Br C} {a b : SyllepticCentre Br}

/-- The image of the square of the double braiding with an object is natural in a 2-morphism which
is compatible with the cells at this object. -/
theorem Transported.legsComm_doubleBraiding {c d y : Z} {f f' : c ⟶ d}
    {η : K.map f ⟶ K.map f'}
    (hη : LegsComm (K.cell f (K.obj y)) (K.cell f' (K.obj y)) (rightMap₂ η (K.obj y))
      (leftMap₂ (K.obj y) η))
    {ζ : K.map (MZ.tensorHom f (𝟙 y)) ⟶ K.map (MZ.tensorHom f' (𝟙 y))}
    (hR : Transported K η (𝟙 (K.map (𝟙 y))) ζ) :
    LegsComm (K.mapSquare ((doubleBraiding Br.braiding).naturality (f ×ₘ 𝟙 y)))
      (K.mapSquare ((doubleBraiding Br.braiding).naturality (f' ×ₘ 𝟙 y))) ζ ζ := by
  obtain ⟨ζ', hL⟩ := exists_transported (K := K) (𝟙 (K.map (𝟙 y))) η
  exact LegsComm.congr_ends (K.mapComp (Br.braiding.bApp c y) (Br.braiding.bApp y c)).symm
    (K.mapComp (Br.braiding.bApp d y) (Br.braiding.bApp y d)).symm
    (squareComm_mapSquare_pasteNat K.toPseudofunctor (Br.braiding.bNat f (𝟙 y))
      (Br.braiding.bNat (𝟙 y) f))
    (squareComm_mapSquare_pasteNat K.toPseudofunctor (Br.braiding.bNat f' (𝟙 y))
      (Br.braiding.bNat (𝟙 y) f'))
    ((Transported.bNat_left hη hR hL).pasteNat (Transported.bNat_right hR hL))

/-- **The image of the monodromy commutes with the transport of a compatible 2-morphism.** -/
theorem Transported.map₂_monodromy {y : Z} {f f' : a.obj ⟶ b.obj} {η : K.map f ⟶ K.map f'}
    (hη : CellCompatible (K.cell f) (K.cell f') η)
    {ζ : K.map (MZ.tensorHom f (𝟙 y)) ⟶ K.map (MZ.tensorHom f' (𝟙 y))}
    (hR : Transported K η (𝟙 (K.map (𝟙 y))) ζ) :
    ζ ≫ K.map₂ (monodromy a b f' y).hom = K.map₂ (monodromy a b f y).hom ≫ ζ := by
  exact ((congrArg (ζ ≫ ·) (map₂_collapse K.toPseudofunctor _ _ _)).trans
    (collapse_natural (hR.legsComm_doubleBraiding (hη (K.obj y))) _ _)).trans
    (congrArg (· ≫ ζ) (map₂_collapse K.toPseudofunctor _ _ _).symm)

/-- **The monodromy fixes a morphism that becomes compatible at a point.** -/
theorem monodromy_comp_of_central_point {y : Z} {f p g : a.obj ⟶ b.obj}
    (hg : SyllepticCentre.IsCompatible a b g) {r : K.map p ⟶ K.map g} (φ : f ⟶ p)
    (hφ : CellCompatible (K.cell f) (K.cell g) (K.map₂ φ ≫ r))
    (hinj : ∀ ζ, Transported K r (𝟙 (K.map (𝟙 y))) ζ →
      Function.Injective fun ψ : MZ.tensorHom f (𝟙 y) ⟶ MZ.tensorHom p (𝟙 y) => K.map₂ ψ ≫ ζ) :
    (monodromy a b f y).hom ≫ MZ.tensor.map₂ (φ ×ₘ 𝟙 (𝟙 y)) =
      MZ.tensor.map₂ (φ ×ₘ 𝟙 (𝟙 y)) := by
  obtain ⟨ζ, hr⟩ := exists_transported (K := K) r (𝟙 (K.map (𝟙 y)))
  have hi := (Transported.image (K := K) φ (𝟙 (𝟙 y))).comp (by rw [← K.map₂_id] at hr; exact hr)
  rw [K.map₂_id, Category.id_comp] at hi
  have h := hi.map₂_monodromy hφ
  rw [(isCompatible_iff_monodromy a b g).1 hg y, K.map₂_id, Category.comp_id,
    ← Category.assoc, ← K.map₂_comp] at h
  exact (hinj ζ hr h).symm

/-- **A 1-morphism that becomes compatible at a point, split, is compatible.** -/
theorem isCompatible_of_central_point {f p g : a.obj ⟶ b.obj}
    (hg : SyllepticCentre.IsCompatible a b g) {r : K.map p ⟶ K.map g} (φ : f ⟶ p) {q : p ⟶ f}
    (hq : φ ≫ q = 𝟙 f) (hφ : CellCompatible (K.cell f) (K.cell g) (K.map₂ φ ≫ r))
    (hinj : ∀ y ζ, Transported K r (𝟙 (K.map (𝟙 y))) ζ →
      Function.Injective fun ψ : MZ.tensorHom f (𝟙 y) ⟶ MZ.tensorHom p (𝟙 y) => K.map₂ ψ ≫ ζ) :
    SyllepticCentre.IsCompatible a b f := by
  refine (isCompatible_iff_monodromy a b f).2 fun y => ?_
  have h := congrArg (· ≫ MZ.tensor.map₂ (q ×ₘ 𝟙 (𝟙 y)))
    (monodromy_comp_of_central_point hg φ hφ (hinj y))
  let φ' : (f ×ₘ 𝟙 y : (a.obj, y) ⟶ (b.obj, y)) ⟶ (p ×ₘ 𝟙 y) := φ ×ₘ 𝟙 (𝟙 y)
  let q' : (p ×ₘ 𝟙 y : (a.obj, y) ⟶ (b.obj, y)) ⟶ (f ×ₘ 𝟙 y) := q ×ₘ 𝟙 (𝟙 y)
  have e : MZ.tensor.map₂ φ' ≫ MZ.tensor.map₂ q' = 𝟙 _ := by
    rw [← PrelaxFunctor.map₂_comp]
    refine Eq.trans (congrArg _ ?_) (MZ.tensor.map₂_id _)
    exact Prod.ext hq (Category.id_comp _)
  refine (Category.comp_id _).symm.trans ((congrArg ((monodromy a b f y).hom ≫ ·) e).symm.trans
    ((Category.assoc _ _ _).symm.trans (h.trans e)))

end FarTopology.Fusion

end
