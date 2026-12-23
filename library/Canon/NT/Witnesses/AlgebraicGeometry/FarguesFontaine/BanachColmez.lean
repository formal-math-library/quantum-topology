import Canon.AlgebraicGeometry.FarguesFontaine.BanachColmez
import Canon.AlgebraicGeometry.FarguesFontaine.BanachColmez.Sanity

open CategoryTheory Opposite WittVector FarguesFontaine
open scoped Isocrystal

noncomputable section

namespace NT.Witnesses.AlgebraicGeometry.FarguesFontaine.BanachColmez

/-- The base field `L = K(2, 𝔽_2)`. -/
abbrev L : Type := K(2, ZMod 2)

/-- `2` is invertible in `L`. -/
instance : Invertible (2 : L) := invertibleOfNonzero (by exact_mod_cast FractionRing.p_nonzero 2 _)

/-- `2` is invertible in every `L`-algebra. -/
instance (A : CommAlgCat.{0} L) : Invertible (algebraMap L A 2) := Invertible.map _ _

/-- `A ↦ A[X]` on `L`-algebras, with base change `mapAlgHom`. -/
def polyAlgFunctor : CommAlgCat.{0} L ⥤ CommAlgCat.{0} L where
  obj A := CommAlgCat.of L (Polynomial A)
  map f := CommAlgCat.ofHom (Polynomial.mapAlgHom f.hom)
  map_id A := by ext1; exact Polynomial.mapAlgHom_id
  map_comp f g := by ext1; exact (Polynomial.mapAlgHom_comp _ _ _).symm

/-- The Frobenius `X ↦ 2X` on `A[X]`, the identity on `A`. -/
def frobX (A : CommAlgCat.{0} L) : Polynomial A ≃+* Polynomial A :=
  (Polynomial.algEquivCMulXAddC (algebraMap L A 2) 0).toRingEquiv

theorem frobX_C (A : CommAlgCat.{0} L) (a : A) : frobX A (Polynomial.C a) = Polynomial.C a :=
  (Polynomial.algEquivCMulXAddC (algebraMap L A 2) 0).commutes a

theorem frobX_X (A : CommAlgCat.{0} L) :
    frobX A Polynomial.X = Polynomial.C (algebraMap L A 2) * Polynomial.X + Polynomial.C 0 := by
  simp [frobX, Polynomial.algEquivCMulXAddC_apply]

/-- The relative family `Spec A ↦ A[X]`, `φ(X) = 2X`, over the category of affine
`L`-schemes `(CommAlgCat L)ᵒᵖ`: a nondegenerate stand-in for `S ↦ O(Y_S)` (a nonzero
`L`-algebra at each nonzero `A`, Frobenius of slope `1` on `X`, genuine base change).
Catalogue: nt-not-absolute-banach-colmez-space. -/
def affinePolyFamily : YRingFamily.{1, 0, 0} 2 (ZMod 2) (CommAlgCat.{0} L)ᵒᵖ where
  ring := unopUnop _ ⋙ polyAlgFunctor
  σ S := frobX S.unop.unop
  σ_algebraMap S a := by
    change frobX _ (Polynomial.C (algebraMap L _ a)) = Polynomial.C (algebraMap L _ _)
    rw [frobX_C, FarguesFontaineBanachColmezSanity.frobenius_zmod_eq 2 a]
  σ_natural {S S'} f x := by
    change Polynomial.mapAlgHom f.unop.unop.hom (frobX _ x) =
      frobX _ (Polynomial.mapAlgHom f.unop.unop.hom x)
    have h : (Polynomial.mapAlgHom f.unop.unop.hom).toRingHom.comp (frobX _).toRingHom =
        (frobX _).toRingHom.comp (Polynomial.mapAlgHom f.unop.unop.hom).toRingHom := by
      refine Polynomial.ringHom_ext (fun a => ?_) ?_
      · simp [frobX_C]
      · simp [frobX_X]
    exact RingHom.congr_fun h x

end NT.Witnesses.AlgebraicGeometry.FarguesFontaine.BanachColmez
