import Canon.DerivedGeometry.AffineLinePrestack
import Canon.Lemmas.ClassicalLanglands.Convolution.Orbit.Translation
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Loops
import Canon.Lemmas.MainEquivalence.CasselmanShalika.LoopFamily
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.SheafKernels
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.SupportedProducts
import Canon.MainEquivalence.OrbitLoop

/-!
# Whittaker crystals on the affine Grassmannian

The root points `x_β (r)` with `r` in `t ^ (-m β) R⟦t⟧` for positive `β` and in `t ^ (1 - m β) R⟦t⟧`
for negative `β` generate a group `J` of loops with a character, the sum of the coefficients of
`t ^ (-m α)` at the simple roots `α`.  A crystal on the affine Grassmannian is equivariant against
the exponential of this character when translation by these root points multiplies it so.

## Main definitions

* `SatakeTheory.MainEquivalence.IsCharacterSheaf`: sheaves on the line like the exponential.
* `SatakeTheory.MainEquivalence.IsEquivariantCrystal`: equivariance.
* `SatakeTheory.MainEquivalence.orbitPoint`, `SatakeTheory.MainEquivalence.orbitOver`: the orbit of
  `t ^ ν`, over the ground field and over an algebra.
* `SatakeTheory.MainEquivalence.IsWhittakerCrystal`: the exponential of the character on one orbit.
* `SatakeTheory.MainEquivalence.loopValue`: the value of a crystal at a loop over `k`.
-/

noncomputable section

universe u v

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry DerivedGeometry LanglandsSpectral
  HopfAlgebra LanglandsTheory SatakeTheory.OneLabel
open DerivedGeometry.ClassicalPrestack (affineLine deRhamMap ofFunctor ofFunctorMap fiberProductFst
  fiberProductSnd)
open Multiplicative (ofAdd)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ι : Type u} {X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y) (b : D.P.Base) (m : ι → ℤ)

/-- The root points `x_i (c t ^ n)`, for `c` on the affine line. -/
def rootLine (i : ι) (n : ℤ) : LoopFamily H (affineLine k) where
  loop z := D.x i (HahnSeries.single n (affineLine.coord k z))
  loops_loop {z z'} f := by
    have h : ((affineLine k).p.map f).hom (affineLine.coord k z) = affineLine.coord k z' := f.2
    have hs : (HahnSeries.single n (affineLine.coord k z)).map ((affineLine k).p.map f).hom =
        HahnSeries.single n (affineLine.coord k z') := by
      rw [← h]
      exact HahnSeries.map_single (ZeroHomClass.toZeroHom ((affineLine k).p.map f).hom)
    exact (DiscChange.loops_ofUnit_one _ _).trans ((D.map_x _ i _).trans (congrArg (D.x i) hs))

/-- A function on an affine scheme as a map to the affine line. -/
def functionMap {A : CommAlgCat.{u} k} (a : A) :
    (ofFunctor (coyoneda.obj (op A))).toBasedCategory ⥤ᵇ (affineLine k).toBasedCategory :=
  ofFunctorMap (coyonedaEquiv.symm a)

/-- The affine space of an orbit. -/
@[reducible] def orbitSpace (ν : Y) : ClassicalPrestack k :=
  ofFunctor (coyoneda.obj (op (CommAlgCat.of k (MvPolynomial (D.OrbitIndex b m ν) k))))

/-- **The orbit of `t ^ ν`** on the affine Grassmannian. -/
def orbitPoint (ν : Y) : (orbitSpace D b m ν).toBasedCategory ⥤ᵇ
    (framedChains k H 1).toBasedCategory :=
  (LoopFamily.ofLoop (D.orbitLoop b m ν k * constantLoop k H (.of k _) (D.tpow (ofAdd ν)))).point

/-- **The orbit over an algebra**: its universal point over the polynomials with coefficients in the
algebra, as a point of the affine Grassmannian times the spectrum of the algebra. -/
def orbitOver (ν : Y) (S : CommAlgCat.{u} k) :
    ((framedChains k H 1).prod (ofFunctor (coyoneda.obj (op S)))).obj :=
  (ClassicalPrestack.prodLift
    (LoopFamily.ofLoop (D.orbitLoop b m ν S * constantLoop k H (.of k _) (D.tpow (ofAdd ν)))).point
    (ofFunctorMap (coyoneda.map
      (CommAlgCat.ofHom (IsScalarTower.toAlgHom k S (MvPolynomial _ S))).op))).obj ⟨_, 𝟙 _⟩

variable [CharZero k]

/-- A sheaf of crystals on the affine line that is additive, like the exponential, and has no
cohomology. -/
structure IsCharacterSheaf (e : sheafColours (affineLine k).deRham) : Prop where
  zero (A : CommAlgCat.{u} k) :
    Nonempty ((colourPullback (deRhamMap (functionMap (0 : A)))).obj e ≅ 𝟙_ _)
  add {A : CommAlgCat.{u} k} (a a' : A) :
    Nonempty ((colourPullback (deRhamMap (functionMap (a + a')))).obj e ≅
      (colourPullback (deRhamMap (functionMap a))).obj e ⊗
        (colourPullback (deRhamMap (functionMap a'))).obj e)
  subsingleton (N : sheafColours (ClassicalPrestack.base k).deRham) :
    Subsingleton (e ⟶ (colourPullback (deRhamMap (ClassicalPrestack.toFinal _))).obj N)

/-- **Equivariance against the character of `J`**: translation by `c t ^ n` along the root `i`
multiplies a crystal by the exponential of `c` if `i` is simple and `n = - m i`, and keeps it for
the other root points of `J`. -/
def IsEquivariantCrystal (e : sheafColours (affineLine k).deRham)
    (W : sheafColours (framedChains k H 1).deRham) : Prop :=
  ∀ i n, 0 < n + m i ∨ 0 = n + m i ∧ b.IsPos i →
    Nonempty ((colourPullback (deRhamMap ((rootLine D i n).translate 1))).obj W ≅
      (colourPullback (deRhamMap (fiberProductFst _ _))).obj
          (open Classical in if i ∈ b.support ∧ 0 = n + m i then e else 𝟙_ _) ⊗
        (colourPullback (deRhamMap (fiberProductSnd _ _))).obj W)

/-- **The exponential of the character on the orbit of `t ^ ν`**, extended by zero. -/
structure IsWhittakerCrystal (e : sheafColours (affineLine k).deRham) (ν : Y)
    (W : sheafColours (framedChains k H 1).deRham) : Prop where
  nonempty_iso : Nonempty ((colourPullback (deRhamMap (orbitPoint D b m ν))).obj W ≅
    (colourPullback (deRhamMap (functionMap (D.orbitCharacter b m ν k)))).obj e)
  zeroColours : zeroColours (Kashiwara.avoiding _
    {P | ∃ z, Nonempty ((orbitPoint D b m ν).obj z ⟶ P)}) W

/-- The value of a crystal on the affine Grassmannian at a loop over `k`. -/
def loopValue (W : sheafColours (framedChains k H 1).deRham)
    (g : LoopGroup k H (CommAlgCat.of k k)) : sheafColours (ClassicalPrestack.base k).deRham :=
  (colourPullback (deRhamMap (LoopFamily.ofGround g).point)).obj W

end SatakeTheory.MainEquivalence

end
