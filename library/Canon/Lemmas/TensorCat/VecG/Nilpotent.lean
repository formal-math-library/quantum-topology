/-
Nilpotency and cyclic nilpotency of graded vector spaces with twisted associator.
-/
import Canon.Lemmas.FurtherNotions.UpperCentral.Nilpotent
import Canon.Lemmas.TensorCat.NilpotentExtension
import Canon.Lemmas.TensorCat.VecG.Fibre
import Canon.Lemmas.TensorCat.VecG.Tensor
import Canon.TensorCat.Nilpotent

/-!
# `Vec_G^ω` is nilpotent, and cyclically nilpotent exactly when `G` is solvable

For a group `G`, a field `k` and a 3-cocycle `ω`:

* `TensorCat.VecG.isNilpotent`: the category `Vec_G^ω` is nilpotent, being graded by `G`
  with the vector spaces as component of degree `1`; the group may be infinite. It is semisimple
  (`TensorCat.VecG.instIsSemisimple`).
* `TensorCat.VecG.isCyclicallyNilpotent_of_isCyclic`: it is cyclically nilpotent when `G` is
  cyclic, finite or not.
* `TensorCat.VecG.isCyclicallyNilpotent_of_isSolvable`: it is cyclically nilpotent when `G`
  is finite and solvable.
* `TensorCat.VecG.isSolvable_of_isCyclicallyNilpotent`: conversely `G` is solvable when
  `Vec_G^ω` is cyclically nilpotent; here `G` need not be finite.
* `TensorCat.VecG.isCyclicallyNilpotent_iff`: the two for a finite group.
* `TensorCat.VecG.not_isCyclicallyNilpotent_perm_fin_five`: `Vec` of the symmetric group on
  five letters is nilpotent and not cyclically nilpotent.
-/

universe u v u₁ v₁

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

namespace VecG

open groupCohomology

variable {k : Type u} [Field k]

/-- Every object of `Vec_G^ω` is a finite direct sum of simple objects. -/
instance instIsSemisimple {G : Type v} [Group G] (ω : mulCocycles₃ G kˣ) :
    IsSemisimple (VecG k ω) :=
  SemisimpleAbelian.isSemisimple_of_family (single k ω)
    (fun _ _ f => or_iff_not_imp_left.2 fun hf => isIso_of_ne_zero_single f hf)
    exists_bicone_single

/-- For a group `G`, finite or not, the category `Vec_G^ω` is nilpotent: it is graded by
`G`, and the component of degree `1` is the category of finite dimensional vector spaces. -/
theorem isNilpotent {G : Type v} [Group G] (ω : mulCocycles₃ G kˣ) :
    IsNilpotent k (VecG k ω) :=
  have := isTensor (k := k) (ω := ω)
  .of_grading (gradingOfHom (MonoidHom.id G)) (IsTensorEquivalent.refl k _)
    (.vec (isTensorEquivalent_component_one_fgModuleCat ω (MonoidHom.id G) Function.injective_id))

/-- For a cyclic group `G`, finite or not, the category `Vec_G^ω` is cyclically nilpotent. -/
theorem isCyclicallyNilpotent_of_isCyclic {G : Type v} [Group G] [IsCyclic G]
    (ω : mulCocycles₃ G kˣ) : IsCyclicallyNilpotent k (VecG k ω) :=
  IsCyclicallyNilpotent.of_grading (gradingOfHom (MonoidHom.id G))
    ((gradingOfHom_isFaithful_iff _).2 Function.surjective_id) (IsTensorEquivalent.refl k _)
    (IsCyclicallyNilpotent.vec _
      (isTensorEquivalent_component_one_fgModuleCat ω (MonoidHom.id G) Function.injective_id))

/-- For a finite solvable group `G`, the category `Vec_G^ω` is cyclically nilpotent. -/
theorem isCyclicallyNilpotent_of_isSolvable {G : Type v} [Group G] [Finite G]
    (ω : mulCocycles₃ G kˣ) (hG : Group.IsSolvable G) :
    IsCyclicallyNilpotent k (VecG k ω) := by
  suffices H : ∀ (m : ℕ) (G : Type v) [Group G] [Finite G] (ω : mulCocycles₃ G kˣ),
      Nat.card G = m → Group.IsSolvable G → IsCyclicallyNilpotent k (VecG k ω) from
    H _ G ω rfl hG
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro G _ _ ω hm hG
    rcases subsingleton_or_nontrivial G with hs | hn
    · exact IsCyclicallyNilpotent.vec _ (isTensorEquivalent_fgModuleCat_of_subsingleton ω)
    · obtain ⟨n, _, ψ, hlt, hγ, hK⟩ := exists_grading_zmod_of_isSolvable (k := k) ω hG
      exact IsCyclicallyNilpotent.of_grading (gradingOfHom ψ) hγ hK
        (ih _ (hm ▸ hlt) ↥ψ.ker _ rfl inferInstance)

/-- If a cyclically nilpotent category is tensor equivalent to `Vec_G^ω`, then the group `G`
is solvable. -/
theorem isSolvable_of_isCyclicallyNilpotent_of_isTensorEquivalent
    {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    (h : IsCyclicallyNilpotent k C) :
    ∀ (G : Type v) [Group G] (ω : mulCocycles₃ G kˣ),
      IsTensorEquivalent k C (VecG k ω) → Group.IsSolvable G := by
  induction h with
  | vec C hC =>
    intro G _ ω e
    have := subsingleton_of_isTensorEquivalent_fgModuleCat ω (e.symm.trans_vec hC)
    infer_instance
  | extension C D Z γ hγ hD _ ih =>
    intro G _ ω e
    exact isSolvable_of_grading ω γ (Group.isSolvable_of_comm IsCyclic.commGroup.mul_comm)
      hD ih e

/-- If `Vec_G^ω` is cyclically nilpotent, then the group `G` is solvable. -/
theorem isSolvable_of_isCyclicallyNilpotent {G : Type v} [Group G] (ω : mulCocycles₃ G kˣ)
    (h : IsCyclicallyNilpotent k (VecG k ω)) : Group.IsSolvable G :=
  isSolvable_of_isCyclicallyNilpotent_of_isTensorEquivalent h G ω (IsTensorEquivalent.refl k _)

/-- For a finite group `G`, the category `Vec_G^ω` is cyclically nilpotent exactly when `G`
is solvable. -/
theorem isCyclicallyNilpotent_iff {G : Type v} [Group G] [Finite G] (ω : mulCocycles₃ G kˣ) :
    IsCyclicallyNilpotent k (VecG k ω) ↔ Group.IsSolvable G :=
  ⟨isSolvable_of_isCyclicallyNilpotent ω, isCyclicallyNilpotent_of_isSolvable ω⟩

/-- The category `Vec` of the symmetric group on five letters, which is nilpotent, is not
cyclically nilpotent. -/
theorem not_isCyclicallyNilpotent_perm_fin_five (ω : mulCocycles₃ (Equiv.Perm (Fin 5)) kˣ) :
    ¬ IsCyclicallyNilpotent k (VecG k ω) :=
  fun h => Equiv.Perm.not_isSolvable_fin_5 (isSolvable_of_isCyclicallyNilpotent ω h)

end VecG

end TensorCat
