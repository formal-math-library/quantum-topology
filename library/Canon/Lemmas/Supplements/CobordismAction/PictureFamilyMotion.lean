import Canon.Lemmas.Supplements.CobordismAction.PictureMotion
import Canon.Lemmas.Supplements.CobordismAction.RestrictedPictures

/-!
# Motions from paths of pictures

A picture to a cell whose operator on the parameters factors through another operator is a picture
to the cell restricted along that operator.  So a path of pictures from a standard cell to itself,
that is, a picture from the constant family over the interval, moves the framed bordisms with
pictures to this cell.

## Main definitions

* `Supplements.PictureTuple.restrictParam`: bordisms with pictures to the restricted cell.
* `Supplements.standardPath n`: the constant family of standard cells over the interval.
* `Supplements.pathMotion`: the motion that a path of pictures gives.
-/

open HigherBord HigherFusion

noncomputable section

namespace Supplements

variable {d l l' m m' : ℕ} {k k' : Fin 3 → ℕ} {J : Cell} {α : Fin (d + 1) →o Fin (J.dim + 1)}

/-- The simplex of bordisms with pictures, as one with pictures to the restricted cell. -/
def PictureTuple.restrictParam (q : PictureTuple J m k l) {θ : Fin (l + 1) →o Fin (d + 1)}
    (h : q.1.1 = α.comp θ) : PictureTuple (J.restrictParam α) m k l :=
  ⟨(θ, q.1.2), fun β => isPicture_restrictParam_iff.2 (h ▸ q.2 β)⟩

variable {n : Fin 3 → ℕ}

variable (n) in
/-- The constant family of standard cells over the interval. -/
abbrev standardPath : Cell :=
  (Cell.standard n).restrictParam (OrderHom.const (Fin 2) 0)

namespace PictureTuple

/-- The simplex of bordisms with pictures to a standard cell, with a simplex of the interval. -/
def withTime (q : PictureTuple (Cell.standard n) m k l) (θ : Fin (l + 1) →o Fin 2) :
    PictureTuple (standardPath n) m k l :=
  q.restrictParam (θ := θ) (OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))

end PictureTuple

/-- **A path of pictures from a standard cell to itself moves the bordisms with pictures.** -/
def pathMotion (κ : Picture (standardPath n) (Cell.standard n)) :
    PictureMotion (Cell.standard n) where
  move θ q := (q.withTime θ).push κ
  spatial f θ q := PictureTuple.push_spatial κ f (q.withTime θ)
  reindex g θ q := PictureTuple.push_reindex κ g (q.withTime θ)
  gamma f θ q := PictureTuple.push_gamma κ f (q.withTime θ)

end Supplements
