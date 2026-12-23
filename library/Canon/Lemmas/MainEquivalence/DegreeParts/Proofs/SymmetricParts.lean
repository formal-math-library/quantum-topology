import Canon.Lemmas.MainEquivalence.DegreeParts.CouniversalActions
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.SymmetricSheaves
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.SpreadParts

/-!
# Parts of the functions near tuples of points are symmetric

The permutations of the labels of a tuple act on the arrows from sheaves on `W_{X^ι}` to the
functions on `W'_{X^ι}`.  A part of these functions, for a line bundle on which they act, is
couniversal for the sheaves of its degree, so they act on it, in one way that keeps the functions.

See more: Gaitsgory, *Contractibility of the space of rational maps*, Section 1.5.

## Main definitions

* `MainEquivalence.SymmetricSpreadSheaf`: symmetric sheaves near tuples of points.
* `MainEquivalence.spreadFunctionsAction`: the action on arrows to the functions.
* `MainEquivalence.symmetricPart`: the action on a part of the functions.

## Main results

* `MainEquivalence.pullFunctions_pullFunctions`: pullbacks of arrows to the functions compose.
* `MainEquivalence.IsDegreePart.bijective`: arrows from all sheaves of the degree.
* `MainEquivalence.map_symmetricPart_move`: the action keeps the functions.
-/

universe u

open CategoryTheory Opposite DerivedGeometry DerivedGeometry.Prestack SatakeTheory SatakeTheory.Tori
  SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence LanglandsStatement LanglandsSpectral
  AlgebraicGeometry

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

section Squares

variable {Y' Y Y₀' Y₀ Y₁' Y₁ : Prestack k} {f : Y' ⟶ Y}
  {t' : Y₀' ⟶ Y'} {f₀ : Y₀' ⟶ Y₀} {t : Y₀ ⟶ Y} {t₁' : Y₁' ⟶ Y₀'} {f₁ : Y₁' ⟶ Y₁} {t₁ : Y₁ ⟶ Y₀}
  {c : qcohHo.obj (op Y)}

/-- Pullbacks of arrows to the functions as images in a square of functors. -/
theorem pullFunctions_eq (sq : t' ≫ f = f₀ ≫ t) (w : (sheafPullback f).obj c ⟶ Tori.unitSheaf Y') :
    pullFunctions sq w = squareArrow (sheafPullback_square sq) (sheafPullback_unitSheaf t') w :=
  (squareArrow_eq (sheafPullback_square sq) (sheafPullback_unitSheaf t') w).symm

/-- **Pullbacks of arrows to the functions compose.** -/
theorem pullFunctions_pullFunctions (sq : t' ≫ f = f₀ ≫ t) (sq₁ : t₁' ≫ f₀ = f₁ ≫ t₁)
    {t₂' : Y₁' ⟶ Y'} {t₂ : Y₁ ⟶ Y} (h : t₁ ≫ t = t₂) (h' : t₁' ≫ t' = t₂')
    (sq₂ : t₂' ≫ f = f₁ ≫ t₂) (w : (sheafPullback f).obj c ⟶ Tori.unitSheaf Y') :
    pullFunctions sq₁ (pullFunctions sq w) = (sheafPullback f₁).map (eqToHom (Functor.congr_obj
      (sheafPullback_of_comp h) c)) ≫ pullFunctions sq₂ w := by
  rw [pullFunctions_eq, pullFunctions_eq, pullFunctions_eq]
  exact squareArrow_squareArrow (sheafPullback_square sq) (sheafPullback_unitSheaf t')
    (sheafPullback_square sq₁) (sheafPullback_unitSheaf t₁') (sheafPullback_of_comp h)
      (sheafPullback_of_comp h') (sheafPullback_square sq₂) (sheafPullback_unitSheaf t₂') w

/-- The pullback along an identity. -/
theorem pullFunctions_id {t : Y ⟶ Y} {t' : Y' ⟶ Y'} (ht : t = 𝟙 Y) (ht' : t' = 𝟙 Y')
    (sq : t' ≫ f = f ≫ t) (w : (sheafPullback f).obj c ⟶ Tori.unitSheaf Y') :
    pullFunctions sq w = (sheafPullback f).map (eqToHom (Functor.congr_obj
      ((congrArg sheafPullback ht).trans (sheafPullback_id Y)) c)) ≫ w := by
  rw [pullFunctions_eq]
  exact squareArrow_id ((congrArg sheafPullback ht).trans (sheafPullback_id Y))
    ((congrArg sheafPullback ht').trans (sheafPullback_id Y')) (sheafPullback_square sq)
      (sheafPullback_unitSheaf t') w

end Squares

variable (X : Over (Spec (CommRingCat.of k))) (W : Prestack k) {ι : Type u}

omit [CharZero k] in
/-- Permutations of the labels compose. -/
theorem spreadDiagonal_mul (σ τ : Equiv.Perm ι) :
    spreadDiagonal X W σ ≫ spreadDiagonal X W τ = spreadDiagonal X W (σ * τ) :=
  (spreadDiagonal_comp X W τ σ).symm

omit [CharZero k] in
/-- The trivial permutation of the labels. -/
theorem spreadDiagonal_one : spreadDiagonal X W (1 : Equiv.Perm ι) = 𝟙 _ :=
  spreadDiagonal_id X W

/-- Pullback along the trivial permutation of the labels. -/
theorem sheafPullback_spreadDiagonal_one :
    sheafPullback (spreadDiagonal X W (1 : Equiv.Perm ι)) = 𝟭 _ :=
  (congrArg sheafPullback (spreadDiagonal_one X W)).trans (sheafPullback_id _)

variable (ι) in
/-- A sheaf near tuples of points on which the permutations of the labels act. -/
abbrev SymmetricSpreadSheaf :=
  ActedObject (fun σ : Equiv.Perm ι => sheafPullback (spreadDiagonal X W σ))
    fun σ τ => sheafPullback_of_comp (spreadDiagonal_mul X W σ τ)

variable {W} {W' : Prestack k} (f : W' ⟶ W)

variable (ι) in
/-- The permutations of the labels act on the arrows to the functions near tuples of points. -/
def spreadFunctionsAction :
    CoarrowAction (fun σ : Equiv.Perm ι => sheafPullback (spreadDiagonal X W σ))
      (fun σ τ => sheafPullback_of_comp (spreadDiagonal_mul X W σ τ))
      (sheafPullback_spreadDiagonal_one X W)
      (sheafPullback (spreadMap X f ι)) (Tori.unitSheaf (spreadPrestack X W' ι)) :=
  .ofSquares (P' := fun σ : Equiv.Perm ι => sheafPullback (spreadDiagonal X W' σ))
    (fun σ τ => sheafPullback_of_comp (spreadDiagonal_mul X W' σ τ))
    (sheafPullback_spreadDiagonal_one X W')
    (fun σ => sheafPullback_square (spreadDiagonal_spreadMap X f σ))
    fun σ => sheafPullback_unitSheaf (spreadDiagonal X W' σ)

/-- Arrows to the part of a degree from all sheaves of this degree. -/
theorem IsDegreePart.bijective {Y' Y D : Prestack k} {f : Y' ⟶ Y} {p : Y ⟶ D}
    [(sheafPullback p).Full] [(sheafPullback p).Faithful] {ℓ : (SheafClasses Y)ˣ}
    {c c' : qcohHo.obj (op Y)} {w : (sheafPullback f).obj c ⟶ Tori.unitSheaf Y'}
    (hw : IsDegreePart f p (ℓ : SheafClasses Y) w)
    (hc' : (sheafPullback p ⋙ tensorClass (ℓ : SheafClasses Y)).essImage c') :
    Function.Bijective fun x : c' ⟶ c => (sheafPullback f).map x ≫ w := by
  obtain ⟨M, i, hi⟩ := hw
  have := isEquivalence_tensorClass ℓ
  exact bijective_of_essImage i hi hc'

/-- The sheaves of a degree are kept by pullbacks that keep the degree. -/
theorem essImage_sheafPullback {Y Y₀ D D₀ : Prestack k} {p : Y ⟶ D} {p₀ : Y₀ ⟶ D₀} {t : Y₀ ⟶ Y}
    {s : D₀ ⟶ D} (sq : t ≫ p = p₀ ≫ s) (ℓ : SheafClasses Y) {c : qcohHo.obj (op Y)}
    (hc : (sheafPullback p ⋙ tensorClass ℓ).essImage c) :
    (sheafPullback p₀ ⋙ tensorClass (pullbackClass t ℓ)).essImage ((sheafPullback t).obj c) := by
  obtain ⟨M, ⟨i⟩⟩ := hc
  obtain ⟨κ⟩ := nonempty_tensorClass_comp_sheafPullback_iso t ℓ
  exact ⟨(sheafPullback s).obj M, ⟨(tensorClass (pullbackClass t ℓ)).mapIso
    (eqToIso (Functor.congr_obj (sheafPullback_square sq) M)).symm ≪≫
      (κ.app _).symm ≪≫ (sheafPullback t).mapIso i⟩⟩

/-- The class of a family with the same entries is symmetric. -/
theorem pullbackClass_spreadDiagonal_const [Fintype ι] (l : SheafClasses W) (σ : Equiv.Perm ι) :
    pullbackClass (spreadDiagonal X W σ) (spreadClass X fun _ => l) = spreadClass X fun _ => l := by
  classical
  rw [pullbackClass_spreadDiagonal_spreadClass]
  refine congrArg (spreadClass X) (funext fun c => ?_)
  rw [Finset.prod_const, (Finset.card_eq_one (s := {i | σ i = c})).2 ⟨σ.symm c, ?_⟩, pow_one]
  ext i
  simp [Equiv.eq_symm_apply]

section Parts

variable {V T : Prestack k} {f : W' ⟶ prod V T}
  [(sheafPullback (spreadMap X (prod.fst V T) ι)).Full]
  [(sheafPullback (spreadMap X (prod.fst V T) ι)).Faithful]
  {ℓ : (SheafClasses (spreadPrestack X (prod V T) ι))ˣ}
  (hℓ : ∀ σ : Equiv.Perm ι, pullbackClass (spreadDiagonal X (prod V T) σ)
    (ℓ : SheafClasses (spreadPrestack X (prod V T) ι)) = ℓ)
  {c : qcohHo.obj (op (spreadPrestack X (prod V T) ι))}
  {w : (sheafPullback (spreadMap X f ι)).obj c ⟶ Tori.unitSheaf (spreadPrestack X W' ι)}
  (hw : IsDegreePart (spreadMap X f ι) (spreadMap X (prod.fst V T) ι)
    (ℓ : SheafClasses (spreadPrestack X (prod V T) ι)) w)

include hℓ hw in
/-- Parts are couniversal for their images under permutations of the labels. -/
theorem bijective_spreadDiagonal (σ : Equiv.Perm ι) : Function.Bijective
    fun x : (sheafPullback (spreadDiagonal X (prod V T) σ)).obj c ⟶ c =>
      (sheafPullback (spreadMap X f ι)).map x ≫ w := by
  refine hw.bijective ?_
  obtain ⟨M, i, -⟩ := hw
  have h := essImage_sheafPullback (spreadDiagonal_spreadMap X (prod.fst V T) σ) _ ⟨M, ⟨i⟩⟩
  rwa [hℓ] at h

/-- **The permutations of the labels act on the parts of the functions** near tuples of points. -/
def symmetricPart : SymmetricSpreadSheaf X (prod V T) ι :=
  (spreadFunctionsAction X ι f).actedObject (w := w) (bijective_spreadDiagonal X hℓ hw)

/-- **The action on a part keeps the functions.** -/
theorem map_symmetricPart_move (σ : Equiv.Perm ι) :
    (sheafPullback (spreadMap X f ι)).map ((spreadFunctionsAction X ι f).move
      (bijective_spreadDiagonal X hℓ hw) σ).hom ≫ pullFunctions (spreadDiagonal_spreadMap X f σ) w =
        w := by
  rw [pullFunctions_eq]
  exact (spreadFunctionsAction X ι f).map_move_comp (bijective_spreadDiagonal X hℓ hw) σ

end Parts

end MainEquivalence
