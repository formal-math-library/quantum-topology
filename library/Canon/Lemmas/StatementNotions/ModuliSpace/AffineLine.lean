import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.CategoryTheory.Limits.IsLimit

/-!
# The affine line and its rational points

## Main definitions

* `StatementNotions.singleFamily X`: the scheme `X` as the only family, over itself.
* `StatementNotions.affineLine k`: the affine line.
* `StatementNotions.affinePoint c`: the point of the affine line with coordinate `c`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

noncomputable section

namespace StatementNotions

variable {k : Type u} [Field k]

/-- The scheme `X` as the only family, over itself, with the identity as map to `X`. -/
def singleFamily (X : Over (Spec (CommRingCat.of k))) : Cocone (Functor.fromPUnit X) where
  pt := X
  ι := { app := fun _ => 𝟙 X }

variable (k) in
/-- The affine line. -/
abbrev affineLine : Over (Spec (CommRingCat.of k)) :=
  Over.mk (𝔸(PUnit; Spec (CommRingCat.of k)) ↘ Spec (CommRingCat.of k))

/-- The point of the affine line with coordinate `c`. -/
def affinePoint (c : Γ(Spec (CommRingCat.of k), ⊤)) : Over.mk (𝟙 _) ⟶ affineLine k :=
  Over.homMk (AffineSpace.homOfVector (𝟙 _) fun _ => c) (AffineSpace.homOfVector_over _ _)

/-- Points with different coordinates are different. -/
theorem affinePoint_left_injective :
    Function.Injective fun c : Γ(Spec (CommRingCat.of k), ⊤) => (affinePoint c).left := fun c d h =>
  (AffineSpace.homOfVector_appTop_coord (𝟙 _) (fun _ : PUnit => c) ⟨⟩).symm.trans
    ((congrArg (fun f : Spec (CommRingCat.of k) ⟶ 𝔸(PUnit; Spec (CommRingCat.of k)) =>
      f.appTop (AffineSpace.coord _ ⟨⟩)) h).trans
        (AffineSpace.homOfVector_appTop_coord (𝟙 _) (fun _ : PUnit => d) ⟨⟩))

/-- The affine line is not the spectrum of a field: its coordinate is neither zero nor invertible. -/
theorem isEmpty_affineLine_iso {K : Type u} [Field K]
    (b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k)) : IsEmpty (affineLine k ≅ Over.mk b) :=
  ⟨fun e => by
    let f : 𝔸(PUnit; Spec (CommRingCat.of k)) ≅ Spec (CommRingCat.of K) :=
      (Over.forget _).mapIso e
    let φ : Γ(𝔸(PUnit; Spec (CommRingCat.of k)), ⊤) ≅ CommRingCat.of K :=
      Scheme.Γ.mapIso f.symm.op ≪≫ Scheme.ΓSpecIso _
    let t := AffineSpace.coord (Spec (CommRingCat.of k)) PUnit.unit
    have ht (c : Γ(Spec (CommRingCat.of k), ⊤)) : (affinePoint c).left.appTop t = c :=
      AffineSpace.homOfVector_appTop_coord (𝟙 _) (fun _ : PUnit => c) ⟨⟩
    have h₁ : φ.hom t ≠ 0 := fun h => by
      have h' : t = 0 := φ.commRingCatIsoToRingEquiv.injective (h.trans (map_zero _).symm)
      exact (one_ne_zero : (1 : Γ(Spec (CommRingCat.of k), ⊤)) ≠ 0)
        ((ht 1).symm.trans ((congrArg _ h').trans (map_zero _)))
    have h₂ : IsUnit t := (isUnit_map_iff φ.commRingCatIsoToRingEquiv t).1 (IsUnit.mk0 _ h₁)
    have h₃ : IsUnit (0 : Γ(Spec (CommRingCat.of k), ⊤)) :=
      ht 0 ▸ h₂.map (affinePoint 0).left.appTop.hom
    exact not_isUnit_zero h₃⟩

end StatementNotions
