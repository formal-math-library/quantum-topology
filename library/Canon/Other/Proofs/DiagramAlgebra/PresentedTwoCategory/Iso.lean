import Canon.Other.Proofs.DiagramAlgebra.PresentedTwoCategory.Horizontal

/-!
# Isomorphisms of presented graded linear 2-categories

An isomorphism that fixes objects and generating 1-arrows is a family of linear bijections of the
spaces of 2-arrows that respects identities and both compositions; formal sums and shifts follow.
-/

noncomputable section

namespace Canon

universe w w'

variable {k L X Γ : Type*} [CommRing k] [AddCommGroup X] [AddCommGroup Γ]

/-- An isomorphism of presented graded linear 2-categories that fixes objects and 1-arrows: both
have the same paths between the same objects, and linear bijections between their spaces of
2-arrows of each degree preserve identities, vertical and horizontal composition.


-/
structure TwoPresentation.Iso (S : TwoPresentation.{w} k L X Γ)
    (T : TwoPresentation.{w'} k L X Γ) where
  /-- The paths join the same objects in both. -/
  pathWeight_eq : ∀ x, S.quiver.pathWeight x = T.quiver.pathWeight x
  /-- The bijection of 2-arrows of degree `n` from `x` to `y` with `lam` to the right. -/
  hom : ∀ (lam : X) (x y : List L) (n : Γ), S.TwoHom lam x y n ≃ₗ[k] T.TwoHom lam x y n
  /-- Identities go to identities. -/
  map_id : ∀ lam x, hom lam x x 0 (S.idHom lam x) = T.idHom lam x
  /-- Vertical composition is preserved. -/
  map_vertical : ∀ (lam : X) (x y z : List L) (m n p : Γ) (h : m + n = p)
    (f : S.TwoHom lam x y m) (g : S.TwoHom lam y z n),
      hom lam x z p (TwoPresentation.vertical h f g) =
        TwoPresentation.vertical h (hom lam x y m f) (hom lam y z n g)
  /-- Horizontal composition is preserved. -/
  map_horizontal : ∀ (lam mu : X) (x x' y y' : List L) (m n p : Γ)
    (hy : lam + S.quiver.pathWeight y = mu) (h : m + n = p)
    (f : S.TwoHom mu x x' m) (g : S.TwoHom lam y y' n),
      hom lam (x ++ y) (x' ++ y') p (TwoPresentation.horizontal hy h f g) =
        TwoPresentation.horizontal (S := T) ((congrArg (lam + ·) (pathWeight_eq y)).symm.trans hy) h
          (hom mu x x' m f) (hom lam y y' n g)

end Canon

end
