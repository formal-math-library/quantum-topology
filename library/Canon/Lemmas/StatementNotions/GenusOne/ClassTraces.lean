/-
The class functions of a loop family.
-/
import Canon.Lemmas.FurtherTheory.CharacterVariety.LoopSubalgebra
import Canon.Lemmas.StatementNotions.GenusOne.AdditiveFunctions
import Canon.Lemmas.StatementNotions.SmallHopf.QuantumTrace

/-!
# Class functions of loops

The quantum traces of the matrices of a loop are the values of an algebra map on the invariant
functions on the torus: the trace on an object is the value on its character.

* `StatementNotions.GenusOne.isAdditive_quantumTrace`: quantum traces are additive.
* `StatementNotions.GenusOne.exists_classTrace`: the algebra map.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization
open FurtherTheory.CharacterVariety FurtherNotions.QuantumGroup.ReductiveDatum
open ShortProofs.CharacterVariety.Model
open StatementNotions.SmallHopf

noncomputable section

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q}
  {B : Type*} [Ring B] [Algebra ℂ B]
  {X : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] B}

/-- The quantum traces of a natural family of matrices are additive. -/
theorem isAdditive_quantumTrace
    (hX : ∀ {V W : FreeLusztigRep G ℂ q} (f : V ⟶ W), EndIntertwines f.hom.1 (X V) (X W))
    (μ : Λ →+ ℤ) : IsAdditive fun V => entriesOf (X V) (quantumTrace μ V) := by
  intro U V W f g hf hg h
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => ?_)
  obtain ⟨z, hz, hφ⟩ := exists_endomorphisms_of_functional hX φ
  rw [map_sub, map_add, ← hφ, ← hφ, ← hφ, sub_eq_zero]
  have key {V W : FreeLusztigRep G ℂ q} (f : V ⟶ W) : f.hom.1 ∘ₗ (rep V (K G q (-μ)) * z V) =
      (rep W (K G q (-μ)) * z W) ∘ₗ f.hom.1 := by
    have h1 : f.hom.1 ∘ₗ rep V (K G q (-μ)) = rep W (K G q (-μ)) ∘ₗ f.hom.1 := f.hom.2.1 _
    rw [Module.End.mul_eq_comp, ← LinearMap.comp_assoc, h1, LinearMap.comp_assoc, hz f,
      Module.End.mul_eq_comp, LinearMap.comp_assoc]
  exact LinearMap.trace_eq_add_of_exact hf hg h (key f).symm (key g)

variable [hq : Fact (G.IsFrobeniusOrder q)] [DecidableEq I]

/-- **The class functions of a loop family.** -/
theorem exists_classTrace (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)
    {μ : Λ →+ ℤ} (hμ : ∀ h : SmallHopf G q,
      HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ h) = K G q μ * h * K G q (-μ))
    (hX : IsLoopFamily (rFamily D) X) :
    ∃ c : torusInvariants ℂ (Subgroup.closure (Set.range (rootDatum G).reflection)) →ₐ[ℂ] B,
      ∀ V, c ⟨repCharacter V, repCharacter_mem_torusInvariants V⟩ =
        entriesOf (X V) (quantumTrace μ V) := by
  obtain ⟨T, hT⟩ := (isAdditive_quantumTrace hX.natural μ).exists_linearMap
  let l : SurfaceLoop 1 := .a 0
  have hl : l ∈ ModuliGenerators.positiveLoops 1 := ⟨0, .inl rfl⟩
  obtain ⟨φ, hφ⟩ := exists_algHom_of_isLoopFamily hl hX
  have hmul (V W : FreeLusztigRep G ℂ q) : T (repCharacter V * repCharacter W) =
      T (repCharacter V) * T (repCharacter W) := by
    rw [← repCharacter_tensor, hT, hT, hT, ← hφ, ← hφ, ← hφ, ← map_mul]
    exact congrArg φ (Subtype.ext (entriesOf_quantumTrace_mul hD hμ hl V W).symm)
  refine ⟨AlgHom.ofLinearMap (T ∘ₗ (Subalgebra.val _).toLinearMap) ?_ fun f g => ?_, hT⟩
  · change T 1 = 1
    have h : quantumTrace μ (𝟙_ (FreeLusztigRep G ℂ q)) 1 = 1 := by
      change LinearMap.trace ℂ ℂ (RestrictedUq.trivialRep G.latticeDatum ℂ q
        (RestrictedUq.K G.latticeDatum ℂ q (-μ)) * 1) = 1
      rw [RestrictedUq.trivialRep_K, one_mul, LinearMap.trace_one, Module.finrank_self,
        Nat.cast_one]
    rw [← repCharacter_unit (G := G) (q := q), hT, hX.unit, Algebra.TensorProduct.one_def,
      entriesOf_tmul, h, one_smul]
  · change T (f.1 * g.1) = T f.1 * T g.1
    have hf := mem_span_repCharacter q (mem_torusInvariants_iff.1 f.2)
    have hg := mem_span_repCharacter q (mem_torusInvariants_iff.1 g.2)
    generalize f.1 = f at hf
    generalize g.1 = g at hg
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨V, rfl⟩ := hf
      induction hg using Submodule.span_induction with
      | mem g hg =>
        obtain ⟨W, rfl⟩ := hg
        exact hmul V W
      | zero => simp
      | add g h _ _ hg hh => rw [mul_add, map_add, hg, hh, map_add, mul_add]
      | smul r g _ hg => rw [mul_smul_comm, map_smul, hg, map_smul, mul_smul_comm]
    | zero => simp
    | add g h _ _ hg hh => rw [add_mul, map_add, hg, hh, map_add, add_mul]
    | smul r g _ hg => rw [smul_mul_assoc, map_smul, hg, map_smul, smul_mul_assoc]

end StatementNotions.GenusOne

end
