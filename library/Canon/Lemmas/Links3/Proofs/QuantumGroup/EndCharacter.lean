/-
The formal character of an endomorphism of an integral representation.
-/
import Canon.Bridge.Proofs.QuantumGroup.RepQ.Functor
import Canon.Other.Proofs.Lemmas.QuantumGroup.Reductive.Character
import Canon.Published3.QuantumGroup.EndCharacter

/-!
# Formal characters of endomorphisms, twice

The proofs use the formal character of an endomorphism of an integral representation over
`ℤ[T, T⁻¹]` at `q = T ^ d`, with the traces of the endomorphism composed with the projections on the
weight spaces.  For the root datum of a connected reductive group `G` and `d > 0` the functor
`FreeLusztigRep.toRepQFd` is an equivalence from the official category `Rep_q(G)` to these
representations, and it keeps the formal characters.

## Main results

* `Published3.Links.EndCharacter.trace_restrict_baseChange`: the trace on a direct summand.
* `Published3.Links.EndCharacter.character_map_eq_endCharacter`: the formal characters agree.
-/

open CategoryTheory QuantumGroup
open scoped LaurentPolynomial TensorProduct

noncomputable section

namespace Published3.Links.EndCharacter

/-- The trace of an endomorphism on a direct summand `N` of a free module is that of the
endomorphism followed by the projection on `N`. -/
theorem trace_restrict_baseChange {S : Type*} [CommRing S] (K : Type*) [Field K] [Algebra S K]
    {V : Type*} [AddCommGroup V] [Module S V] [Module.Free S V] [Module.Finite S V]
    {N : Submodule S V} (p : V →ₗ[S] N) (hp : ∀ v : N, p v = v) (f : V →ₗ[S] V)
    (h : ∀ v ∈ N, f v ∈ N) : LinearMap.trace K (K ⊗[S] N) ((f.restrict h).baseChange K) =
      algebraMap S K (LinearMap.trace S V (N.subtype ∘ₗ p ∘ₗ f)) := by
  have : Module.Finite S N := Module.Finite.of_surjective p fun v => ⟨v, hp v⟩
  rw [← LinearMap.trace_baseChange, LinearMap.baseChange_comp, LinearMap.trace_comp_comm',
    ← LinearMap.baseChange_comp]
  congr 2
  exact LinearMap.ext fun v => (hp ⟨f v, h v v.2⟩).symm

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {J X : Type} [AddCommGroup X] (eI : J ≃ I)
  (eX : X ≃+ Λ) {d : ℕ}
  (hq : Units.map (RingHom.id ℤ[T;T⁻¹] : ℤ[T;T⁻¹] →* ℤ[T;T⁻¹]) (Canon.rootVariable ^ d) =
    Canon.rootVariable ^ d)
  {V : FreeLusztigRep G ℤ[T;T⁻¹] (Canon.rootVariable ^ d)} (f : V ⟶ V)

/-- The trace on a weight space. -/
theorem trace_weight (ν : X) :
    LinearMap.trace (FractionRing ℤ[T;T⁻¹]) (FractionRing ℤ[T;T⁻¹] ⊗[ℤ[T;T⁻¹]] V.obj.weight (eX ν))
      ((f.hom.1.restrict (f.hom.2.2 (eX ν))).baseChange (FractionRing ℤ[T;T⁻¹])) =
      (Canon.RepQFd.character ((FreeLusztigRep.toRepQFd hq eI eX).map f)).coeff ν := by
  rw [Canon.RepQFd.coeff_character]
  let τ : V.obj.V ≃ₗ[ℤ[T;T⁻¹]] Twisted (RingHom.id ℤ[T;T⁻¹]) V.obj.V := toTwisted _ V.obj.V
  let W := V.toWeightRepresentation hq eI eX
  let p : V.obj.V →ₗ[ℤ[T;T⁻¹]] V.obj.weight (eX ν) :=
    (τ.symm.toLinearMap ∘ₗ W.weightProj ν ∘ₗ τ.toLinearMap).codRestrict _ fun v => by
      obtain ⟨w, hw, h⟩ := W.weightProj_mem ν (τ v)
      have h' : τ.symm (W.weightProj ν (τ v)) = w := (congrArg τ.symm h).symm
      exact h'.symm ▸ hw
  rw [trace_restrict_baseChange _ p fun v => Subtype.ext
    (congrArg τ.symm (W.weightProj_self (v := τ v) ⟨v, v.2, rfl⟩))]
  exact congrArg _ ((LinearMap.trace_conj' _ τ).symm.trans
    (congrArg _ (LinearMap.ext fun _ => rfl)))

/-- **The formal characters agree**: an endomorphism of an object of `Rep_q(G)` has the formal
character of its image among the integral representations. -/
theorem character_map_eq_endCharacter :
    AddMonoidAlgebra.mapDomain eX
        (Canon.RepQFd.character ((FreeLusztigRep.toRepQFd hq eI eX).map f)) =
      QuantumGroup.endCharacter (FractionRing ℤ[T;T⁻¹]) f := by
  let c := (Canon.RepQFd.character ((FreeLusztigRep.toRepQFd hq eI eX).map f)).coeff
  have h : QuantumGroup.endCharacter (FractionRing ℤ[T;T⁻¹]) f =
      ∑ᶠ ν, AddMonoidAlgebra.single (eX ν) (c ν) :=
    (finsum_comp_equiv eX.toEquiv).symm.trans
      (finsum_congr fun ν => congrArg (AddMonoidAlgebra.single (eX ν)) (trace_weight eI eX hq f ν))
  rw [h, finsum_eq_sum_of_support_subset (s := c.support)]
  · refine AddMonoidAlgebra.ext ?_
    rw [AddMonoidAlgebra.coeff_sum]
    rfl
  · exact fun ν hν => Finsupp.mem_support_iff.2 fun h0 => hν
      ((congrArg (AddMonoidAlgebra.single (eX ν)) h0).trans (AddMonoidAlgebra.single_zero _))

end Published3.Links.EndCharacter
