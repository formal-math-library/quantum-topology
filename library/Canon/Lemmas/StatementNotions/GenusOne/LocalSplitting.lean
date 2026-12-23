/-
The moduli algebra near the representations of a closed surface.
-/
import Canon.Lemmas.RingTheory.MatrixLift
import Canon.Lemmas.StatementNotions.GenusOne.LocalTorsion
import Canon.Lemmas.StatementNotions.Thickening.Flat

/-!
# The moduli algebra splits near the representations of a closed surface

The fibre of the moduli algebra at a representation of the closed surface is a matrix algebra.  So
the moduli algebra becomes the algebra of endomorphisms of a free module over every complete local
ring near the representation, and the torsion modulo the moment ideal is seen on the dual of this
module.

## Main results

* `StatementNotions.exists_isBaseChange_of_fibre`: algebras with a matrix algebra as fibre at a point.
* `StatementNotions.GenusOne.exists_isBaseChange_moduliAlgebra`: the moduli algebra.
* `StatementNotions.GenusOne.exists_mul_mem_momentIdeal_of_dualSpan`: torsion near a representation.
-/

open IsLocalRing Module TensorProduct
open QuantumGroup ChainFactorization ClassicalCharacterVariety ShortProofs

noncomputable section

namespace StatementNotions

/-- The isomorphism `K ⊗[S] (S ⊗[R] A) ≃ K ⊗[R] A` for an algebra `A` that need not be
commutative. -/
private def cancelBaseChange (R S K A : Type*) [CommRing R] [CommRing S] [CommRing K] [Algebra R S]
    [Algebra S K] [Algebra R K] [IsScalarTower R S K] [Ring A] [Algebra R A] :
    K ⊗[S] (S ⊗[R] A) ≃ₐ[K] K ⊗[R] A :=
  AlgEquiv.symm <| AlgEquiv.ofLinearEquiv
    (AlgebraTensorModule.cancelBaseChange R S K K A).symm
    (by simp [Algebra.TensorProduct.one_def]) <|
      LinearMap.map_mul_of_map_mul_tmul fun _ _ _ _ => by simp

/-- **An algebra whose fibre at a point is a matrix algebra** becomes one over every complete local
ring near the point. -/
theorem exists_isBaseChange_of_fibre {k R A S : Type*} [Field k] [CommRing R] [Algebra k R] [Ring A]
    [Algebra k A] [Algebra R A] [IsScalarTower k R A] [Module.Finite R A]
    (hinj : Function.Injective (algebraMap R A)) {n : ℕ} {θ : A →ₐ[k] Matrix (Fin n) (Fin n) k}
    (hθ : Function.Surjective θ) {χ : R →ₐ[k] k}
    (hχ : ∀ s, θ (algebraMap R A s) = algebraMap k _ (χ s))
    (hker : ∀ r, θ r = 0 → r ∈ Ideal.map (algebraMap R A) (RingHom.ker χ)) [CommRing S]
    [IsLocalRing S] [IsNoetherianRing S] [IsAdicComplete (maximalIdeal S) S] [Algebra R S]
    [Module.Flat R S] (hS : RingHom.ker χ ≤ (maximalIdeal S).comap (algebraMap R S)) :
    ∃ e : A →ₐ[R] Module.End S (Fin n → S), IsBaseChange S e.toLinearMap := by
  let m := RingHom.ker (χ : R →+* k)
  let K := ResidueField S
  obtain ⟨e₀⟩ := nonempty_algEquiv_matrix_of_fibre θ hθ χ hχ hker
  let _ : Algebra (R ⧸ m) K := (Ideal.Quotient.lift m (algebraMap R K) fun r hr =>
    (IsScalarTower.algebraMap_apply R S K r).trans ((residue_eq_zero_iff _).2 (hS hr))).toAlgebra
  have : IsScalarTower R (R ⧸ m) K := .of_algebraMap_eq fun r => rfl
  obtain ⟨e₁⟩ := Algebra.TensorProduct.nonempty_algEquiv_matrix_of_algEquiv (R ⧸ m) K _ (Fin n) e₀
  obtain ⟨e⟩ := exists_algEquiv_matrix_of_isAdicComplete (S := S) (B := S ⊗[R] A)
    (Algebra.TensorProduct.includeLeft_injective (S := S) hinj)
    ((cancelBaseChange R S K A).trans ((cancelBaseChange R (R ⧸ m) K A).symm.trans e₁))
  let f : S ⊗[R] A ≃ₐ[S] Module.End S (Fin n → S) := e.trans Matrix.toLinAlgEquiv'
  exact ⟨(f.toAlgHom.restrictScalars R).comp Algebra.TensorProduct.includeRight,
    .of_equiv f.toLinearEquiv fun a => rfl⟩

namespace GenusOne

open SmallHopf AzumayaFibre

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ}
  {Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g}
  {χ : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] ℂ} {S : Type*} [CommRing S]
  [Algebra (FramedRing (ClassicalFunctions G) g) S] [IsLocalRing S]
  [Module.Flat (FramedRing (ClassicalFunctions G) g) S]

/-- **The moduli algebra splits** over complete local rings near the representations of the closed
surface. -/
theorem exists_isBaseChange_moduliAlgebra [hq : Fact (G.IsFrobeniusOrder q)]
    (hD : IsFactorisableBraiding D) (hFr : IsFrobeniusMap D g Fr)
    (hc : ∀ f a, Fr.toRingHom f * a = a * Fr.toRingHom f)
    (hχ : ∀ f ∈ relationIdeal (ClassicalFunctions G) g, χ f = 0) [IsNoetherianRing S]
    [IsAdicComplete (maximalIdeal S) S]
    (hS : RingHom.ker χ ≤ (maximalIdeal S).comap (algebraMap _ S)) :
    letI := Fr.toRingHom.toAlgebra' hc
    ∃ (n : ℕ) (e : moduliAlgebra D g →ₐ[FramedRing (ClassicalFunctions G) g]
      Module.End S (Fin n → S)), 0 < n ∧ IsBaseChange S e.toLinearMap := by
  obtain ⟨W, _, _, _, _, π, φ, h⟩ := exists_isFibreRep hD hFr χ hχ
  let _ := Fr.toRingHom.toAlgebra' hc
  have : IsScalarTower ℂ (FramedRing (ClassicalFunctions G) g) (moduliAlgebra D g) :=
    .of_algebraMap_eq fun c => (Fr.commutes c).symm
  have := Thickening.moduleFinite_moduliAlgebra hD hFr hc
  let b := Module.finBasis ℂ W
  obtain ⟨e, he⟩ := exists_isBaseChange_of_fibre
    (CharacterVariety.Model.injective_of_isFrobeniusMap hFr)
    (θ := (algEquivMatrix b).toAlgHom.comp π) ((algEquivMatrix b).surjective.comp h.surjective)
    (fun s => (congrArg _ (h.map_frobenius s)).trans ((algEquivMatrix b).commutes _))
    (fun r hr => h.mem_span r ((algEquivMatrix b).injective (hr.trans (map_zero _).symm))) hS
  exact ⟨_, e, Module.finrank_pos, he⟩

/-- **No torsion near a representation**: a function that is no zero divisor on the functionals
modulo the moment ideal kills nothing near the representation. -/
theorem exists_mul_mem_momentIdeal_of_dualSpan
    (hc : ∀ f a, Fr.toRingHom f * a = a * Fr.toRingHom f)
    (hS : RingHom.ker χ ≤ (maximalIdeal S).comap (algebraMap _ S)) {P : Type*} [AddCommGroup P]
    [Module S P] [Module (FramedRing (ClassicalFunctions G) g) P]
    [IsScalarTower (FramedRing (ClassicalFunctions G) g) S P] [Module.Free S P]
    [Module.Finite S P] :
    letI := Fr.toRingHom.toAlgebra' hc
    ∀ {e : moduliAlgebra D g →ₐ[FramedRing (ClassicalFunctions G) g] Module.End S P},
      IsBaseChange S e.toLinearMap → ∀ {f : FramedRing (ClassicalFunctions G) g},
      (∀ φ : Dual S P, algebraMap _ S f • φ ∈ dualSpan e (momentIdeal D g) →
        φ ∈ dualSpan e (momentIdeal D g)) → ∀ {x : moduliAlgebra D g}, Fr f * x ∈ momentIdeal D g →
      ∃ s, χ s ≠ 0 ∧ Fr s * x ∈ momentIdeal D g := by
  intro e he f hf x hx
  let _ := Fr.toRingHom.toAlgebra' hc
  exact exists_notMem_smul_mem (𝔭 := RingHom.ker χ) (x := x) (ne_top_of_le_ne_top
    (maximalIdeal.isMaximal S).ne_top (Ideal.map_le_iff_le_comap.2 hS)) he hf hx

end GenusOne

end StatementNotions
