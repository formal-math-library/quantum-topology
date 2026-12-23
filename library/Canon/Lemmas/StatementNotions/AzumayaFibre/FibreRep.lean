/-
The simple modules of the moduli algebra over the points of the character variety.
-/
import Canon.ChainFactorization.ClassicalCharacterVariety
import Canon.ChainFactorization.ClassicalFunctions
import Canon.ChainFactorization.HamiltonianReduction
import Canon.Lemmas.StatementNotions.SmallHopf.Basic
import Canon.RingTheory.HopfAlgebra.PointDerivation

/-!
# The moduli algebra over a point

At a root of unity the functions on `G ^ (2 g)` are central in the moduli algebra.  Over a
representation `χ` of the closed surface its fibre acts on one simple module `W`, and the small
quantum group acts on `W` by the moment map.  The quantised character variety acts on the vectors
of `W` that the small quantum group fixes.

* `StatementNotions.AzumayaFibre.IsMomentMap`: the action of the small quantum group through `B`.
* `StatementNotions.AzumayaFibre.IsFibreRep`: the module `W`.
* `StatementNotions.AzumayaFibre.invariantVectors`: the vectors that a Hopf algebra fixes.
* `StatementNotions.AzumayaFibre.HasCentralStabilizer`: points that only the centre of the Lie
  algebra fixes.
-/

open TensorProduct QuantumGroup ChainFactorization ClassicalCharacterVariety
open HopfAlgebra (PointDerivation)

noncomputable section

namespace StatementNotions.AzumayaFibre

/-- The vectors on which a Hopf algebra acts through its counit. -/
def invariantVectors {k H W : Type*} [Field k] [Ring H] [HopfAlgebra k H] [AddCommGroup W]
    [Module k W] (φ : H →ₐ[k] Module.End k W) : Submodule k W :=
  ⨅ h, LinearMap.ker (φ h - algebraMap k _ (Coalgebra.counit h))

theorem mem_invariantVectors {k H W : Type*} [Field k] [Ring H] [HopfAlgebra k H] [AddCommGroup W]
    [Module k W] {φ : H →ₐ[k] Module.End k W} {w : W} :
    w ∈ invariantVectors φ ↔ ∀ h, φ h w = Coalgebra.counit (R := k) h • w := by
  simp [invariantVectors, Submodule.mem_iInf, sub_eq_zero, Module.algebraMap_end_apply]

/-- The points `x i` of an affine group are fixed by no more of its Lie algebra than by the
centre. -/
def HasCentralStabilizer {H : Type*} [CommRing H] [HopfAlgebra ℂ H] {J : Type*}
    (x : J → H →ₐ[ℂ] ℂ) : Prop :=
  ∀ ξ : PointDerivation ℂ H, (∀ i, PointDerivation.adjoint (x i) ξ = ξ) →
    ∀ η : PointDerivation ℂ H, ⁅ξ, η⁆ = 0

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q}
  [hq : Fact (G.IsFrobeniusOrder q)] {g : ℕ}

/-- The matrices of the loops commute with the small quantum group, which acts on the algebra `B`
through `φ`. -/
def IsMomentMap {B : Type*} [Ring B] [Algebra ℂ B] (π : moduliAlgebra D g →ₐ[ℂ] B)
    (φ : SmallHopf G q →ₐ[ℂ] B) : Prop :=
  ∀ (l : SurfaceLoop g) (V : FreeLusztigRep G ℂ q) (h : SmallHopf G q),
    Commute (Algebra.TensorProduct.map (AlgHom.id ℂ _) π (loopMatrix D g l V))
      (Algebra.TensorProduct.map (SmallHopf.rep V) φ (Coalgebra.comul h))

/-- The moduli algebra acts on the simple module `W` over the point `χ` of `G ^ (2 g)` by `π`, with
small moment map `φ`. -/
structure IsFibreRep (Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g)
    (χ : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] ℂ) {W : Type*} [AddCommGroup W] [Module ℂ W]
    (π : moduliAlgebra D g →ₐ[ℂ] Module.End ℂ W) (φ : SmallHopf G q →ₐ[ℂ] Module.End ℂ W) :
    Prop where
  surjective : Function.Surjective π
  map_frobenius : ∀ f, π (Fr f) = algebraMap ℂ _ (χ f)
  mem_span : ∀ a, π a = 0 → a ∈ Ideal.span (Fr '' {f | χ f = 0})
  isMomentMap : IsMomentMap π φ
  map_momentIdeal : (momentIdeal D g).map π =
    Ideal.span (φ '' {h | Coalgebra.counit (R := ℂ) h = 0})

end StatementNotions.AzumayaFibre

end
