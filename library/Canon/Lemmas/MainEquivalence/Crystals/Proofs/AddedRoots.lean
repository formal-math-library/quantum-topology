import Canon.Lemmas.MainEquivalence.Crystals.Proofs.AffineFibres
import Canon.Lemmas.SatakeTheory.HeckeKernel.FirstRoots
import Canon.Lemmas.SatakeTheory.HeckeKernel.ImageRoots

/-!
# Half-twisted crystals and contractible groups of automorphisms

Let a functor of groups act trivially on the points of a prestack in groupoids and on a line there.
The gerbe of square roots of the line is that of its restriction to the points, with the same
automorphisms added.  So if the groups contract to the identity along the affine line, crystals on
the gerbe do not see them.

## Main definitions and results

* `SatakeTheory.MainEquivalence.withAutomorphismsRoots`: the gerbe of square roots.
* `SatakeTheory.MainEquivalence.isEquivalence_pullbackCrystals_squareRoot`: crystals.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsStatement

namespace SatakeTheory.MainEquivalence

section Roots

variable {k : Type u} [CommRing k] {M : ClassicalPrestack k} {N : M.obj ⥤ GrpCat.{u}}
  {K : StackLine (withAutomorphisms N)}

/-- The automorphisms of the points, on the square roots of the restriction of a line. -/
abbrev rootAutomorphisms (N : M.obj ⥤ GrpCat.{u}) (K : StackLine (withAutomorphisms N)) :
    (squareRootGerbe (K.pullback (toWithAutomorphisms N))).obj ⥤ GrpCat.{u} :=
  (squareRootGerbeProj (K.pullback (toWithAutomorphisms N))).toFunctor ⋙ N

variable (hK : ∀ (b : M.obj) (n : N.obj b) (s : K.module ⟨b⟩),
  K.map (⟨𝟙 b, n⟩ : (⟨b⟩ : AddedPoint N) ⟶ ⟨b⟩) s = s)

include hK in
/-- Added automorphisms that act trivially on a line do not change its maps. -/
theorem map_addedPoint {a b : M.obj} (f : a ⟶ b) (n : N.obj b) (s : K.module ⟨a⟩) :
    K.map (⟨f, n⟩ : (⟨a⟩ : AddedPoint N) ⟶ ⟨b⟩) s = K.map ((toWithAutomorphisms N).map f) s := by
  have h : (⟨f, n⟩ : (⟨a⟩ : AddedPoint N) ⟶ ⟨b⟩) =
      (toWithAutomorphisms N).map f ≫ (⟨𝟙 b, n⟩ : (⟨b⟩ : AddedPoint N) ⟶ ⟨b⟩) :=
    AddedPoint.Hom.ext (Category.comp_id f).symm
      ((mul_one n).symm.trans (congrArg (n * ·) (map_one (N.map (𝟙 b)).hom).symm))
  rw [h]
  exact (K.map_comp _ _ _).trans (hK _ _ _)

/-- **Square roots of a line with added automorphisms** that act trivially on the line. -/
def withAutomorphismsRoots :
    (withAutomorphisms (rootAutomorphisms N K)).toBasedCategory ⥤ᵇ
      (squareRootGerbe K).toBasedCategory where
  obj P := SquareRootPoint.image (toWithAutomorphisms N) (.refl _) P.point
  map m := { SquareRootPoint.imageMap (toWithAutomorphisms N) (.refl _) m.point with
    point := ⟨SquareRootPoint.Hom.point m.point, m.elem⟩
    map_square := fun x y => (map_addedPoint hK _ _ _).trans
      ((SquareRootPoint.imageMap (toWithAutomorphisms N) (.refl _) m.point).map_square x y) }
  map_id _ := rfl
  map_comp _ _ := rfl
  w := rfl

instance : (withAutomorphismsRoots hK).toFunctor.Faithful where
  map_injective {P Q} m m' h := by
    have h₁ : (⟨SquareRootPoint.Hom.point m.point, m.elem⟩ : AddedPoint.Hom (N := N)
        ⟨P.point.point⟩ ⟨Q.point.point⟩) = ⟨SquareRootPoint.Hom.point m'.point, m'.elem⟩ :=
      congrArg SquareRootPoint.Hom.point h
    have h₂ : SquareRootPoint.Hom.root m.point = SquareRootPoint.Hom.root m'.point :=
      (congrArg SquareRootPoint.Hom.root h :)
    exact AddedPoint.Hom.ext (SquareRootPoint.Hom.ext (congrArg AddedPoint.Hom.point h₁) h₂)
      (congrArg AddedPoint.Hom.elem h₁ :)

instance : (withAutomorphismsRoots hK).toFunctor.Full where
  map_surjective {P Q} h := by
    let f : AddedPoint.Hom (N := N) ⟨P.point.point⟩ ⟨Q.point.point⟩ := SquareRootPoint.Hom.point h
    let h' : SquareRootPoint.Hom ((withAutomorphismsRoots hK).obj P)
        ((withAutomorphismsRoots hK).obj Q) := { h with
      point := (toWithAutomorphisms N).map f.point
      map_square := fun x y => (map_addedPoint hK _ _ _).symm.trans
        (SquareRootPoint.Hom.map_square h x y) }
    obtain ⟨m, hm, hm'⟩ :=
      HeckeKernel.exists_imageMap (toWithAutomorphisms N) (.refl _) f.point h' rfl
    have h₁ : SquareRootPoint.Hom.root m = SquareRootPoint.Hom.root h :=
      congrArg SquareRootPoint.Hom.root hm'
    exact ⟨⟨m, f.elem⟩, SquareRootPoint.Hom.ext (AddedPoint.Hom.ext hm rfl) h₁⟩

instance : (withAutomorphismsRoots hK).toFunctor.EssSurj where
  mem_essImage (P : SquareRootPoint K) := by
    obtain ⟨Q, h, m, hm⟩ := HeckeKernel.exists_hom_image (toWithAutomorphisms N) (.refl _) P
      P.point.point (𝟙 P.point)
    let p : P.point ⟶ (toWithAutomorphisms N).obj Q.point := SquareRootPoint.Hom.point m
    have hp : p ≫ (toWithAutomorphisms N).map (eqToHom h) = 𝟙 _ := hm
    have : IsIso (p ≫ (toWithAutomorphisms N).map (eqToHom h)) := by
      rw [hp]
      exact IsIso.id (C := (withAutomorphisms N).obj) _
    have : IsIso m.point := IsIso.of_isIso_comp_right p ((toWithAutomorphisms N).map (eqToHom h))
    have := HeckeKernel.isIso_of_isIso_point m
    exact ⟨⟨Q⟩, ⟨(asIso m).symm⟩⟩

end Roots

variable {k : Type u} [Field k] [CharZero k] {M : ClassicalPrestack k}

/-- **Crystals on gerbes of square roots do not see a contractible group of automorphisms** that
acts trivially on the line. -/
theorem isEquivalence_pullbackCrystals_squareRoot {N : M.obj ⥤ GrpCat.{u}}
    (c : ∀ b, M.p.obj b → N.obj b →* N.obj b)
    (hc : ∀ {a b : M.obj} (f : a ⟶ b) (t : M.p.obj a) (n : N.obj a),
      N.map f (c a t n) = c b ((M.p.map f).hom t) (N.map f n))
    (h₀ : ∀ b n, c b 0 n = 1) (h₁ : ∀ b n, c b 1 n = n) {K : StackLine (withAutomorphisms N)}
    (hK : ∀ (b : M.obj) (n : N.obj b) (s : K.module ⟨b⟩),
      K.map (⟨𝟙 b, n⟩ : (⟨b⟩ : AddedPoint N) ⟶ ⟨b⟩) s = s) :
    (pullbackCrystals (squareRootGerbeMap (toWithAutomorphisms N)
      (.refl (K.pullback (toWithAutomorphisms N))))).IsEquivalence := by
  have : (withAutomorphismsRoots hK).toFunctor.IsEquivalence := {}
  have := isEquivalence_pullbackCrystals (withAutomorphismsRoots hK)
  have := isEquivalence_pullbackCrystals_toWithAutomorphisms (N := rootAutomorphisms N K)
    (fun P => c (SquareRootPoint.point P)) (fun f => hc (SquareRootPoint.Hom.point f))
    (fun P => h₀ P.point) (fun P => h₁ P.point)
  rw [← pullbackCrystals_comp (F := toWithAutomorphisms (rootAutomorphisms N K))
    (G := withAutomorphismsRoots hK)
    (K := squareRootGerbeMap (toWithAutomorphisms N) (.refl _)) rfl]
  infer_instance

end SatakeTheory.MainEquivalence

end
