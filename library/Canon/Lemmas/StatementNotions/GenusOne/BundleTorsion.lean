/-
Torsion in the twisted cocentre of the endomorphisms of a vector bundle.
-/
import Canon.Lemmas.RingTheory.EssSmooth
import Canon.Lemmas.StatementNotions.GenusOne.BundleDimension
import Canon.Lemmas.StatementNotions.GenusOne.TorusCoordinates
import Canon.Lemmas.StatementNotions.GenusOne.TwistedTorsion
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# The twisted cocentre of the endomorphisms of a vector bundle

Let the charts of a projective scheme over `R` be smooth over a torus, and let `B` be the ring of
the endomorphisms of a vector bundle. The coordinates of the torus make the length of `B` as a
bimodule smaller. So the twisted cocentre of an automorphism of `S ⊗[R] B` that fixes them has no
torsion.

## Main result

* `StatementNotions.GenusOne.IsBundle.mem_twistedCommutators_of_smul_mem`
-/

universe u

open CategoryTheory Module
open scoped TensorProduct

attribute [local instance] TensorProduct.Algebra.module

namespace StatementNotions.GenusOne

/-- **No torsion in the twisted cocentre** of the endomorphisms of a vector bundle: `d` bounds the
projective dimension of `B` as a bimodule over the field, and the fixed points of `ψ` have
codimension at least `d` less the rank of the torus. -/
theorem IsBundle.mem_twistedCommutators_of_smul_mem {R K : Type u} [CommRing R] [IsDomain R]
    [IsRegularRing R] [Field K] [Algebra R K] [FaithfulSMul R K] [Algebra.IsAlgebraic R K]
    {ι : Type} [Fintype ι] [LinearOrder ι] [Nonempty ι] {x : ι → K} {W : Type u} [AddCommGroup W]
    [Module R W] [Module K W] [IsScalarTower R K W] {C : ∀ i, Submodule (chartRing R x i) W}
    (hC : IsBundle x C) (hsmall : HasSmallFibres R x) (hO : ∀ i, IsRegularRing (chartRing R x i))
    (hO' : ∀ i, IsIntegrallyClosedIn (chartRing R x i) K)
    -- the torus
    {k : Type u} [Field k] [Algebra k R] [Algebra.EssFiniteType k R] [Algebra k K]
    [IsScalarTower k R K] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    [Algebra (AddMonoidAlgebra k Λ) K] [IsScalarTower k (AddMonoidAlgebra k Λ) K]
    (hΛ : ∀ i, ∃ (_ : Algebra (AddMonoidAlgebra k Λ) (chartRing R x i))
      (_ : IsScalarTower (AddMonoidAlgebra k Λ) (chartRing R x i) K),
      Algebra.FormallySmooth (AddMonoidAlgebra k Λ) (chartRing R x i))
    -- the endomorphisms
    {B : Type u} [Ring B] [Algebra k B] [Algebra (AddMonoidAlgebra k Λ) B]
    [IsScalarTower k (AddMonoidAlgebra k Λ) B] [Algebra R B] [Module.Finite R B] [Projective R B]
    [Module B W] [SMulCommClass K B W] [FaithfulSMul B W] [IsScalarTower R B W]
    (hBΛ : ∀ (t : AddMonoidAlgebra k Λ) (w : W), algebraMap _ B t • w = algebraMap _ K t • w)
    (hBC : ∀ (b : B) i, ∀ w ∈ C i, b • w ∈ C i)
    (hBW : ∀ g : End K W, (∀ i, ∀ w ∈ C i, g w ∈ C i) → ∃ b : B, ∀ w, g w = b • w) {m d n : ℕ}
    (hB : ∀ M : ModuleCat.{u} (B ⊗[k] Bᵐᵒᵖ), HasProjectiveDimensionLT M (m + 1))
    (hd : HasProjectiveDimensionLT (ModuleCat.of (B ⊗[k] Bᵐᵒᵖ) B) (d + 1))
    (hdn : d ≤ n + finrank ℤ Λ)
    -- the automorphism
    {S : Type u} [CommRing S] [IsNoetherianRing S] [Algebra R S]
    (hS : ∀ q : Ideal S, ∀ [q.IsPrime], IsRegularLocalRing (Localization.AtPrime q))
    (ψ : S →+* S) (η : S ⊗[R] B →+* S ⊗[R] B) (hη : ∀ s, η (s ⊗ₜ 1) = ψ s ⊗ₜ 1)
    (hηΛ : ∀ t : AddMonoidAlgebra k Λ, η (1 ⊗ₜ algebraMap _ B t) = 1 ⊗ₜ algebraMap _ B t)
    (hψ : ∀ s, ψ s - s ∈ Ideal.span (Set.range fun r => ψ (algebraMap R S r) - algebraMap R S r))
    {f : S} (hf : ∀ q : Ideal S, q.IsPrime → (∀ r, ψ (algebraMap R S r) - algebraMap R S r ∈ q) →
      n ≤ q.height ∧ (f ∈ q → (n + 1 : ℕ) ≤ q.height)) {w : S ⊗[R] B}
    (hw : f • w ∈ twistedCommutators S η) : w ∈ twistedCommutators S η := by
  let σ := Fin (finrank ℤ Λ)
  let A := MvPolynomial σ k
  let T := AddMonoidAlgebra k Λ
  let z : A →ₐ[k] T := MvPolynomial.aeval fun i => .single (finBasis ℤ Λ i) 1
  let : Algebra A T := z.toRingHom.toAlgebra
  have : IsScalarTower k A T := .of_algebraMap_eq fun c => (z.commutes c).symm
  have : Algebra.FormallySmooth A T :=
    formallySmooth_addMonoidAlgebra (finBasis ℤ Λ) fun i => MvPolynomial.aeval_X _ i
  let : Algebra A K := ((algebraMap T K).comp (algebraMap A T)).toAlgebra
  choose iT hT₁ hT₂ using hΛ
  let : ∀ i, Algebra A (chartRing R x i) := fun i =>
    ((algebraMap T (chartRing R x i)).comp (algebraMap A T)).toAlgebra
  have : ∀ i, IsScalarTower A T (chartRing R x i) := fun i => .of_algebraMap_eq fun _ => rfl
  have : ∀ i, IsScalarTower A (chartRing R x i) K := fun i => .of_algebraMap_eq fun c =>
    IsScalarTower.algebraMap_apply T (chartRing R x i) K (algebraMap A T c)
  have : ∀ i, Algebra.FormallySmooth A (chartRing R x i) := fun i => .comp A T (chartRing R x i)
  have : ∀ i, Module.Flat A (chartRing R x i) := fun i => by
    have : IsScalarTower k A (chartRing R x i) := .of_algebraMap_eq fun c => Subtype.ext <| by
      change algebraMap (chartRing R x i) K (algebraMap k _ c) = algebraMap (chartRing R x i) K
        (algebraMap T _ (algebraMap A T (algebraMap k A c)))
      rw [← IsScalarTower.algebraMap_apply k, ← IsScalarTower.algebraMap_apply T,
        ← IsScalarTower.algebraMap_apply k, ← IsScalarTower.algebraMap_apply k]
    have : Algebra.FiniteType R (chartRing R x i) := by
      classical
      exact (chartRing R x i).fg_iff_finiteType.1
        ⟨Finset.univ.image fun j => x j / x i, by simp [chartRing]⟩
    have : Algebra.EssFiniteType k (chartRing R x i) := .comp k R _
    have : Algebra.EssFiniteType A (chartRing R x i) := .of_comp k A _
    exact Algebra.FormallySmooth.flat_of_essFiniteType _ _
  let : Algebra A B := ((algebraMap T B).comp (algebraMap A T)).toAlgebra' fun c b =>
    Algebra.commutes (algebraMap A T c) b
  have : IsScalarTower k A B := .of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k T B, IsScalarTower.algebraMap_apply k A T]
    rfl
  let : Module A W := Module.compHom W (algebraMap A K)
  have : IsScalarTower A K W := ⟨fun a c w => by
    rw [Algebra.smul_def, mul_smul]
    rfl⟩
  have : IsScalarTower A B W := ⟨fun a c w => by
    rw [Algebra.smul_def, mul_smul]
    exact hBΛ _ _⟩
  have hB' := hC.hasProjectiveDimensionLT_diagonal hsmall hO hO' (σ := σ) hBC hBW hB (n := n)
    (hasProjectiveDimensionLT_of_ge _ (d + 1) _ (by rw [Fintype.card_fin]; omega))
  exact StatementNotions.GenusOne.mem_twistedCommutators_of_smul_mem hS hB' ψ η hη
    (fun a => hηΛ (algebraMap A T a)) hψ hf hw

end StatementNotions.GenusOne
