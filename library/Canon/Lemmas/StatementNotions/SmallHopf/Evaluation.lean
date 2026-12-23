/-
Natural matrices that do not see the pull-backs come from one element of the small quantum group.
-/
import Canon.Lemmas.StatementNotions.SmallHopf.Basic
import Canon.Lemmas.StatementNotions.SmallHopf.DoubleCentraliser

/-!
# Natural families of matrices and the small quantum group

A map between objects of `Rep_q(G)` that commutes with the small quantum group is the value at a
vector of a morphism from the product with a pull-back.  So a natural family of matrices that is
constant in pull-backs consists of the values of one element of the small quantum group.

## Main results

* `StatementNotions.SmallHopf.exists_hom_apply`: the maps as values of morphisms.
* `StatementNotions.SmallHopf.exists_forall_map_rep_eq`: the element of a natural family.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization
open ShortProofs.CharacterVariety.Model

noncomputable section

namespace StatementNotions.SmallHopf

section Linear

variable {k : Type*} [Field k] {B : Type*} [Ring B] [Algebra k B]

/-- A map with values `M (u ⊗ p) = f p` that intertwines a matrix on the second factor intertwines
it through `f`. -/
theorem endIntertwines_of_rightFactor {U P V : Type*} [AddCommGroup U] [Module k U] [AddCommGroup P]
    [Module k P] [AddCommGroup V] [Module k V] {M : U ⊗[k] P →ₗ[k] V}
    {f : P →ₗ[k] V} {u : U} (hu : ∀ p, M (u ⊗ₜ[k] p) = f p) {Y : Module.End k P ⊗[k] B}
    {Z : Module.End k V ⊗[k] B} (h : EndIntertwines M (rightFactor U Y) Z) :
    EndIntertwines f Y Z := by
  have hf : f = M ∘ₗ TensorProduct.mk k U P u := LinearMap.ext fun p => (hu p).symm
  have hY : afterMap B f Y = (LinearMap.lcomp k V (TensorProduct.mk k U P u)).rTensor B
      (afterMap B M (rightFactor U Y)) := by
    rw [hf]
    clear h
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | tmul e b => rfl
    | add s t hs ht => simp only [map_add, hs, ht]
  have hZ : beforeMap B f Z = (LinearMap.lcomp k V (TensorProduct.mk k U P u)).rTensor B
      (beforeMap B M Z) := by
    rw [hf]
    clear h
    induction Z using TensorProduct.induction_on with
    | zero => simp
    | tmul e b => rfl
    | add s t hs ht => simp only [map_add, hs, ht]
  exact hY.trans ((congrArg _ h).trans hZ.symm)

end Linear

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- A map that commutes with the small quantum group is the value at a vector of a morphism from
the product with a pull-back. -/
theorem exists_hom_apply (hq : G.IsFrobeniusOrder q) {V W : FreeLusztigRep G ℂ q}
    (f : V.obj.V →ₗ[ℂ] W.obj.V) (hf : ∀ a, f ∘ₗ rep V a = rep W a ∘ₗ f) :
    ∃ (F : ClassicalRep G ℂ) (_ : Module.Finite ℂ F.V)
      (m : ModuliGenerators.tensorObj (IsFrobeniusMap.pullFree hq F) V ⟶ W) (u : F.V),
      ∀ v, m.hom.1 (u ⊗ₜ[ℂ] v) = f v := by
  obtain ⟨F, hF, m, hm⟩ := SmallImage.exists_hom_of_commute hq V W
  obtain ⟨u, hu⟩ := hm f fun a ha => hf (Ideal.Quotient.mk _ ⟨a, ha⟩)
  exact ⟨F, hF, m, u, hu⟩

variable [hq : Fact (G.IsFrobeniusOrder q)]

/-- **Natural matrices that do not see the pull-backs** come from one element of the small quantum
group. -/
theorem exists_forall_map_rep_eq {B : Type*} [Ring B] [Algebra ℂ B]
    (X : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] B)
    (hX : ∀ {V W : FreeLusztigRep G ℂ q} (f : V ⟶ W), EndIntertwines f.hom.1 (X V) (X W))
    (h : ∀ (F : ClassicalRep G ℂ) [Module.Finite ℂ F.V] (V : FreeLusztigRep G ℂ q),
      tensorValue X (IsFrobeniusMap.pullFree hq.1 F) V =
        rightFactor (IsFrobeniusMap.pullFree hq.1 F).obj.V (X V)) :
    ∃ m : SmallHopf G q ⊗[ℂ] B, ∀ V : FreeLusztigRep G ℂ q,
      Algebra.TensorProduct.map (rep V) (AlgHom.id ℂ B) m = X V := by
  obtain ⟨P, hP⟩ := exists_injective_rep hq.1
  obtain ⟨m, hm⟩ := exists_forall_map_eq (rep P) hP (X P)
  refine ⟨m, fun V => hm V.obj.V (rep V) (X V) fun f hf => ?_⟩
  obtain ⟨F, _, M, u, hu⟩ := exists_hom_apply hq.1 f hf
  exact endIntertwines_of_rightFactor hu
    ((congrArg (afterMap B M.hom.1) (h F P).symm).trans (hX M))

end StatementNotions.SmallHopf

end
