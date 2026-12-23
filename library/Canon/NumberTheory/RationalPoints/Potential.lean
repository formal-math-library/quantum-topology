import Canon.NumberTheory.GlobalField.Arithmetic
import Canon.AlgebraicGeometry.Variety.RationalMap
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.RingTheory.RegularLocalRing.Defs

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

namespace Scheme

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- The `L`-rational points `X(L)` of a `k`-scheme `f : X ⟶ Spec k`, as a subset of the base change
`X_L = X ×_k Spec L`: the points lying in the image of some section `s : Spec L ⟶ X_L` of the
second projection `X_L ⟶ Spec L`, i.e. the points of `X_L` with residue field `L`.
Original citation: Poonen (2017), Rational points on varieties, §2.6.4.4.
See more: Hassett, Tschinkel, Abelian fibrations and rational points on symmetric products,
arXiv:math/9909074, §1.
Catalogue: nt-def-potential-density-of-rational-points. -/
def baseChangeRationalPoints (f : X ⟶ Spec (.of k)) (L : Type u) [Field L] [Algebra k L] :
    Set ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L))) : Scheme.{u}) :=
  {x | ∃ s : Spec (.of L) ⟶ pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L))),
    s ≫ pullback.snd _ _ = 𝟙 _ ∧ x ∈ Set.range s}

/-- `HasPotentiallyDenseRationalPoints f` holds for the `k`-scheme `f : X ⟶ Spec k` if there is
a finite field extension `L / k` such that `X(L)` is Zariski dense in the base change
`X_L = X ×_k Spec L`.
Original citation: Poonen (2017), Rational points on varieties, §2.6.4.4.
See more: Hassett, Tschinkel, Abelian fibrations and rational points on symmetric products,
arXiv:math/9909074, §1.
Catalogue: nt-def-potential-density-of-rational-points. -/
def HasPotentiallyDenseRationalPoints (f : X ⟶ Spec (.of k)) : Prop :=
  ∃ (L : Type u) (_ : Field L) (_ : Algebra k L),
    FiniteDimensional k L ∧ Dense (baseChangeRationalPoints f L)

end Scheme

variable (R : Type u) [CommRing R] (K : Type u) [Field K] [Algebra R K] {X : Scheme.{u}}
  (f : X ⟶ Spec (.of K))

/-- A **regular proper model** of the `K`-scheme `f : X ⟶ Spec K` over `R`: an `R`-scheme
`𝒳 ⟶ Spec R`, proper and flat, all of whose local rings are regular, with an isomorphism of its
generic fibre `𝒳_K = 𝒳 ×_R Spec K` onto `X` over `Spec K`.
Original citation: Poonen (2017), Rational points on varieties, §3.5.15.
See more: Stacks Project, Tag 0C2R, Tag 0C2V, Tag 0C9Z; Gasbarri, On some differences between number
fields and function fields, arXiv:1606.06517.
Catalogue: nt-def-minimal-regular-model. -/
structure RegularProperModel where
  /-- The total space `𝒳`. -/
  scheme : Scheme.{u}
  /-- The structure morphism `𝒳 ⟶ Spec R`. -/
  toBase : scheme ⟶ Spec (.of R)
  /-- `𝒳` is proper over `R`. -/
  isProper : IsProper toBase
  /-- `𝒳` is flat over `R`. -/
  flat : Flat toBase
  /-- Every local ring `𝒪_{𝒳,x}` is a regular local ring. -/
  isRegularLocalRing_stalk (x : scheme) : IsRegularLocalRing (scheme.presheaf.stalk x)
  /-- The identification `𝒳_K ≅ X` of the generic fibre. -/
  genericFiberIso : pullback toBase (Spec.map (CommRingCat.ofHom (algebraMap R K))) ≅ X
  /-- The identification `𝒳_K ≅ X` is a morphism over `Spec K`. -/
  genericFiberIso_hom_comp : genericFiberIso.hom ≫ f = pullback.snd _ _

namespace RegularProperModel

variable {R K f}

/-- A **morphism of models** `𝒳 ⟶ 𝒴` of regular proper models of `X`: an `R`-morphism of the total
spaces whose base change to `K` commutes with the identifications of both generic fibres with `X`
(hence a birational morphism).
Original citation: Poonen (2017), Rational points on varieties, §3.5.15.
See more: Stacks Project, Tag 0C2R, Tag 0C2V, Tag 0C9Z; Gasbarri, On some differences between number
fields and function fields, arXiv:1606.06517.
Catalogue: nt-def-minimal-regular-model. -/
structure Hom (𝒳 𝒴 : RegularProperModel R K f) where
  /-- The morphism of total spaces. -/
  hom : 𝒳.scheme ⟶ 𝒴.scheme
  /-- It is a morphism over `Spec R`. -/
  hom_comp_toBase : hom ≫ 𝒴.toBase = 𝒳.toBase
  /-- Its base change to `K` commutes with the identifications `𝒳_K ≅ X ≅ 𝒴_K`. -/
  genericFiber_comm :
    pullback.map _ _ _ _ hom (𝟙 _) (𝟙 _) (by simp only [Category.comp_id, hom_comp_toBase])
      (by simp only [Category.comp_id, Category.id_comp]) ≫
      𝒴.genericFiberIso.hom = 𝒳.genericFiberIso.hom

/-- The **minimal regular proper model**: a regular proper model `𝒳` of `X` such that every
regular proper model of `X` admits a morphism of models to `𝒳`. For a nice curve of genus `≥ 1`
it exists and is unique, under the hypotheses on the base stated in the source.
Original citation: Poonen (2017), Rational points on varieties, §3.5.15.
See more: Stacks Project, Tag 0C2R, Tag 0C2V, Tag 0C9Z; Gasbarri, On some differences between number
fields and function fields, arXiv:1606.06517.
Catalogue: nt-def-minimal-regular-model. -/
def IsMinimal (𝒳 : RegularProperModel R K f) : Prop :=
  ∀ 𝒴 : RegularProperModel R K f, Nonempty (Hom 𝒴 𝒳)

end RegularProperModel

end AlgebraicGeometry
