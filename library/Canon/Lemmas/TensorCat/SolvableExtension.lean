/-
Extensions of solvable fusion categories by finite solvable groups are solvable.
-/
import Canon.TensorCat.FaithfulExtension
import Canon.Lemmas.Bimod.SolvableAlgebra
import Canon.Lemmas.Ostrik.Bridge
import Canon.Lemmas.TensorCat.GradingSupport
import Canon.Lemmas.TensorCat.MoritaRestrict
import Canon.Lemmas.TensorCat.SubcategoryGrading
import Canon.Lemmas.TensorCat.VecG.Comap

/-!
# Extensions of solvable fusion categories

Over an algebraically closed field `k` of characteristic zero, a fusion category with a grading
by a finite solvable group whose component of degree `1` is solvable is solvable.

* `TensorCat.IsSolvable.of_isTensorEquivalent_left`: solvability passes to tensor equivalent
  categories of the same universes.
* `TensorCat.IsSolvable.of_grading_of_isCyclic`: the case of a faithful grading by a finite
  cyclic group. A solvable algebra of a model of the component of degree `1` is a solvable
  algebra of a model of the category (`TensorCat.HasSolvableAlgebra.of_grading`).
* `TensorCat.IsSolvable.of_grading`: the general case, by induction on the number of elements
  of the group. The grading may be taken faithful, by the subgroup of the degrees of the
  non-zero homogeneous objects; a non-trivial finite solvable group has a homomorphism onto a
  non-trivial cyclic group, the category is faithfully graded by the cyclic group, and the
  component of degree `1` of that grading is faithfully graded by the kernel, with the same
  component of degree `1`.
* `TensorCat.IsSolvable.of_isFaithfulExtension`: an extension of a solvable fusion category by
  a finite solvable group is solvable.
-/

universe x w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

variable (k : Type w) [Field k]

variable {k}

/-- A linear monoidal category that is tensor equivalent to a solvable category of the same
universes is solvable: the module category of the definition restricts along the
equivalence, with the same dual category. -/
theorem IsSolvable.of_isTensorEquivalent_left {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] {C' : Type u} [Category.{v} C'] [Preadditive C']
    [Linear k C'] [MonoidalCategory C'] (h : IsSolvable k C) (e : IsTensorEquivalent k C' C) :
    IsSolvable k C' := by
  obtain ⟨hC, D, _, _, _, _, hD, hN, -, hD', M, _, _, _, _, _, hDE⟩ := h
  have hC' : IsFusion k C' := e.symm.isFusion
  exact ⟨hC', D, inferInstance, inferInstance, inferInstance, inferInstance, hD, hN,
    ⟨inferInstance, inferInstance⟩, hD', exists_isExactModuleCategory_of_isTensorEquivalent e hDE⟩

variable (k) [IsAlgClosed k] [CharZero k]

/-- A fusion category with a faithful grading by a finite cyclic group whose component of
degree `1` is solvable is solvable. -/
theorem IsSolvable.of_grading_of_isCyclic {Q : Type} [Group Q] [Finite Q] [IsCyclic Q]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [IsFusion k C] (γ : Grading Q C) (hγ : γ.IsFaithful)
    (h : IsSolvable k (γ.component 1).FullSubcategory) : IsSolvable k C := by
  obtain ⟨C', _, _, _, _, hC', e⟩ :=
    exists_small_isFusion_isTensorEquivalent.{w, v, max u v} k C
  obtain ⟨F, hM, hF, hE⟩ := e.symm
  have := hF.additive
  have := hF.linear
  have hγ' : (γ.map F).IsFaithful := (γ.map_isFaithful_iff F).2 hγ
  have : IsFusion k (γ.component 1).FullSubcategory := h.1
  have : IsFusion k ((γ.map F).component 1).FullSubcategory :=
    IsThickMonoidal.isFusion_fullSubcategory k _
  exact isSolvable_of_hasSolvableAlgebra k C C' e.symm
    (HasSolvableAlgebra.of_grading k (γ.map F) hγ'
      (hasSolvableAlgebra_of_isSolvable k _ _ (γ.isTensorEquivalent_component_one_map F) h))

/-- A fusion category with a faithful grading by a finite solvable group with `n` elements
whose component of degree `1` is solvable is solvable, by induction on `n`. -/
theorem IsSolvable.of_grading_of_card (n : ℕ) :
    ∀ (G : Type x) [Group G] [Finite G] (C : Type u) [Category.{v} C] [Preadditive C]
      [Linear k C] [MonoidalCategory C] [IsFusion k C] (γ : Grading G C),
      Nat.card G = n → Group.IsSolvable G → γ.IsFaithful →
      IsSolvable k (γ.component 1).FullSubcategory → IsSolvable k C := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G _ _ C _ _ _ _ _ γ hn hG hγ h
    rcases subsingleton_or_nontrivial G with hs | hnt
    · exact h.of_isTensorEquivalent_left γ.isTensorEquivalent_component_one_of_subsingleton.symm
    · classical
      have : Fintype G := Fintype.ofFinite G
      have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB (k := k)
      obtain ⟨m, φ, hm, hφ⟩ := VecG.exists_surjective_zmod_of_isSolvable G
      have : NeZero m := ⟨by omega⟩
      have : Fact (1 < m) := ⟨hm⟩
      have : IsFusion k ((γ.coarsen φ).component 1).FullSubcategory :=
        IsThickMonoidal.isFusion_fullSubcategory k _
      have hker : IsSolvable k ((γ.coarsen φ).component 1).FullSubcategory :=
        ih (Nat.card φ.ker) (hn ▸ VecG.card_ker_lt φ hφ) φ.ker _ (γ.kernelGrading φ) rfl
          inferInstance (γ.kernelGrading_isFaithful φ hγ)
          (h.of_isTensorEquivalent_left (γ.isTensorEquivalent_component_one_kernelGrading φ).symm)
      exact IsSolvable.of_grading_of_isCyclic k (γ.coarsen φ) (γ.coarsen_isFaithful φ hγ hφ) hker

/-- A fusion category with a grading by a finite solvable group whose component of degree `1`
is solvable is solvable. The grading need not be faithful. -/
theorem IsSolvable.of_grading {G : Type x} [Group G] [Finite G] (hG : Group.IsSolvable G)
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [IsFusion k C] (γ : Grading G C) (h : IsSolvable k (γ.component 1).FullSubcategory) :
    IsSolvable k C :=
  IsSolvable.of_grading_of_card k _ (γ.degreeSubgroup k) C (γ.toDegreeSubgroup k) rfl
    inferInstance (γ.toDegreeSubgroup_isFaithful k) h

/-- An extension of a solvable fusion category by a finite solvable group is solvable. The
faithfulness of the grading of the extension is not used. -/
theorem IsSolvable.of_isFaithfulExtension {G : Type x} [Group G] [Finite G]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [IsFusion k C] {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
    [MonoidalCategory D] (hG : Group.IsSolvable G) {γ : Grading G C}
    (hE : IsFaithfulExtension k γ D) (hD : IsSolvable k D) : IsSolvable k C := by
  obtain ⟨-, e⟩ := hE
  exact IsSolvable.of_grading k hG γ (hD.of_isTensorEquivalent_left e.symm)

end TensorCat
