import Canon.Other.Proofs.Lemmas.Category.GammaCategory.Coherence
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.ImageSum

/-!
# Sums of images of parts of a point

The comparison of a pair with its fold, at the pair of two parts of a point at `⟨m⟩` supported on
disjoint labels, is the comparison of the sum of the two parts at the image of the point.

## Main results

* `Canon.GammaSpace.imageSumIso_reindex`, `Canon.GammaSpace.adds_iff_imageSumIso`.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory

namespace Canon.GammaSpace

-- tensor products are those of the monoidal category, rather than of its bare operations
attribute [local instance high] MonoidalCategory.toMonoidalCategoryStruct

open SegalGamma GammaCategory

variable {A B : GammaSpace.{0} 1} {hB : B.IsSymmetricMonoidalNFoldSegalSpace} (f : A ⟶ B) {m : ℕ}
  (u : ((A.segalSpaces.obj (SegalGamma.mk m)) _⦋0⦌) _⦋0⦌)

/-- The image of a point at `⟨m⟩`, as an object of `h₁` of that level. -/
abbrev imageObject : (B.homotopyGammaCategory hB).Level m :=
  ⟨(((segalSpacesMap f).app (SegalGamma.mk m)).app (op ⦋0⦌)).app (op ⦋0⦌) u⟩

/-- A part of the reindexed point has the image of the composite part. -/
theorem imagePart_reindex {h : SegalGamma.mk m ⟶ SegalGamma.mk 2}
    {p : SegalGamma.mk 2 ⟶ SegalGamma.mk 1} {q : SegalGamma.mk m ⟶ SegalGamma.mk 1}
    (e : h ≫ p = q) :
    imagePart (hB := hB) f p (((A.segalSpaces.map h).app (op ⦋0⦌)).app (op ⦋0⦌) u) =
      ((B.homotopyGammaCategory hB).pr q).obj (imageObject f u) := by
  subst e
  refine congrArg SimplicialSpace.HomotopyCategory.mk (Eq.trans ?_ (ConcreteCategory.congr_hom
    (NatTrans.congr_app (NatTrans.congr_app ((segalSpacesMap f).naturality (h ≫ p)) (op ⦋0⦌))
      (op ⦋0⦌)) u))
  rw [Functor.map_comp]
  rfl

/-- The comparison of the pair of two parts with its fold is that of the sum of the parts. -/
theorem imageSumIso_reindex {a b c : SegalGamma.mk m ⟶ SegalGamma.mk 1} (e : IsSum a b c) :
    (imageSumIso (hB := hB) f
      (((A.segalSpaces.map (pair a b)).app (op ⦋0⦌)).app (op ⦋0⦌) u)).hom =
      (eqToHom (imagePart_reindex f u e.pair_proj_zero) ⊗ₘ
          eqToHom (imagePart_reindex f u e.pair_proj_one)) ≫
        (sumIso e (imageObject (hB := hB) f u)).hom ≫
          eqToHom (imagePart_reindex f u e.pair_fold).symm := by
  let P := B.homotopyGammaCategory hB
  let v := ((A.segalSpaces.map (pair a b)).app (op ⦋0⦌)).app (op ⦋0⦌) u
  have hV : imageLevel (hB := hB) f v = (P.levelFunctor (pair a b)).obj (imageObject f u) :=
    congrArg SimplicialSpace.HomotopyCategory.mk (ConcreteCategory.congr_hom (NatTrans.congr_app
      (NatTrans.congr_app ((segalSpacesMap f).naturality (pair a b)) (op ⦋0⦌)) (op ⦋0⦌)) u)
  have key : ∀ {Q : GammaCategory} (W : Q.Level m) (V : Q.Level 2)
      (_ : V = (Q.levelFunctor (pair a b)).obj W) {x y z : Q.Underlying}
      (hx : x = (Q.pr (proj 2 0)).obj V) (hy : y = (Q.pr (proj 2 1)).obj V)
      (hz : z = (Q.pr (sumMap 2)).obj V) (hx' : x = (Q.pr a).obj W) (hy' : y = (Q.pr b).obj W)
      (hz' : z = (Q.pr c).obj W),
      (MonoidalCategory.tensorIso (eqToIso hx) (eqToIso hy) ≪≫ sumIso isSum_two V ≪≫
          eqToIso hz.symm).hom =
        (eqToHom hx' ⊗ₘ eqToHom hy') ≫ (sumIso e W).hom ≫ eqToHom hz'.symm := by
    rintro Q W _ rfl x y z rfl rfl rfl hx' hy' hz'
    have h := sumIso_levelFunctor isSum_two (pair a b) e.pair_proj_zero e.pair_proj_one e.pair_fold
      e W
    simp only [cmp_hom_app] at h
    change (eqToHom hx' ⊗ₘ eqToHom hy') ≫ _ = _ at h
    rw [reassoc_of% h, eqToHom_trans, eqToHom_refl]
    simp
  exact key _ _ hV (imagePart_eq f _ v) (imagePart_eq f _ v) (imagePart_eq f _ v)
    (imagePart_reindex f u e.pair_proj_zero) (imagePart_reindex f u e.pair_proj_one)
    (imagePart_reindex f u e.pair_fold)

/-- A comparison is that of the sum of two parts exactly when it is that of their pair. -/
theorem adds_iff_imageSumIso {E : Type*} [Category E] [MonoidalCategory E]
    (G : E ⥤ B.HomotopyCategory hB) (μ : ∀ X Y, G.obj X ⊗ G.obj Y ≅ G.obj (X ⊗ Y))
    {a b c : SegalGamma.mk m ⟶ SegalGamma.mk 1} (e : IsSum a b c) {X Y : E}
    (α : ((B.homotopyGammaCategory hB).pr a).obj (imageObject f u) ≅ G.obj X)
    (β : ((B.homotopyGammaCategory hB).pr b).obj (imageObject f u) ≅ G.obj Y)
    (γ : ((B.homotopyGammaCategory hB).pr c).obj (imageObject f u) ≅ G.obj (X ⊗ Y)) :
    Adds G μ e (imageObject f u) α β γ ↔
      ((eqToHom (imagePart_reindex f u e.pair_proj_zero) ≫ α.hom) ⊗ₘ
          (eqToHom (imagePart_reindex f u e.pair_proj_one) ≫ β.hom)) ≫ (μ X Y).hom =
        (imageSumIso (hB := hB) f
            (((A.segalSpaces.map (pair a b)).app (op ⦋0⦌)).app (op ⦋0⦌) u)).hom ≫
          eqToHom (imagePart_reindex f u e.pair_fold) ≫ γ.hom := by
  have key : ∀ {x y z x' y' z' gx gy gz : B.HomotopyCategory hB} (px : x = x') (py : y = y')
      (pz : z = z') (S : x' ⊗ y' ⟶ z') (α : x' ⟶ gx) (β : y' ⟶ gy) (γ : z' ⟶ gz)
      (M : gx ⊗ gy ⟶ gz), (α ⊗ₘ β) ≫ M = S ≫ γ ↔
        ((eqToHom px ≫ α) ⊗ₘ (eqToHom py ≫ β)) ≫ M =
          ((eqToHom px ⊗ₘ eqToHom py) ≫ S ≫ eqToHom pz.symm) ≫ eqToHom pz ≫ γ := by
    rintro x y z _ _ _ gx gy gz rfl rfl rfl S α β γ M
    simp
  rw [imageSumIso_reindex f u e]
  exact key _ _ _ _ _ _ _ _

end Canon.GammaSpace
