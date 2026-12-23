import Canon.Lemmas.Tilting.LowRank.IntegerWeight
import Canon.Lemmas.Tilting.LowRank.SelfDual

/-!
# Duals of the simple objects with integer weights

The objects with integer weights of the category of a quantum group form a full monoidal
subcategory.  For any choice of right duals in this subcategory, the right dual of the class of
the indecomposable tilting module of highest weight `x` is the class of the one of highest
weight `-w₀ x`: the inclusion carries a right dual to a right dual, and right duals are unique.

* `Tilting.quantumGroupCategory.integerWeight.nonempty_iso_rightDual_iff`: an object of the
  subcategory that is the class of the indecomposable tilting module of a weight `x` of the
  alcove is isomorphic to its right dual if and only if `-w x = x`.
* `Tilting.quantumGroupCategory.integerWeight.nonempty_iso_rightDual_typeA_one_levelRMatrixRoot`:
  every simple object with integer weights of the category of type `A₁` at a level `k` is
  isomorphic to its right dual.
* `Tilting.quantumGroupCategory.integerWeight.exists_simple_isEmpty_iso_rightDual_typeA_two_four`:
  the objects with integer weights of the category of type `A₂` at the level `4` have a simple
  object that is not isomorphic to its right dual.
-/

universe v u

namespace Tilting

open QuantumGroup CartanDatum CategoryTheory MonoidalCategory TensorCat

section Simple

variable {I : Type v} [Fintype I] [DecidableEq I] (C : CartanDatum I) (s : ℂˣ)

/-- **Self-dual objects with integer weights.**  Let `C` be the Cartan datum of a simple Lie
algebra, `q = s ^ D` a root of unity as in `Tilting.quantumGroupCategory.isFusion`, and `w` a
word in the simple reflections that sends every simple root to the opposite of a simple root.
Let `x` be a weight of the Weyl alcove such that `-w x` lies in the alcove as well, and `X` an
object with integer weights that is isomorphic, in the category of the quantum group, to the
class of an indecomposable tilting module of highest weight `x`.  Then, for any choice of right
duals in the subcategory of integer weights, `X` is isomorphic to its right dual if and only if
`-w x = x`. -/
theorem quantumGroupCategory.integerWeight.nonempty_iso_rightDual_iff (hC : C.IsSimple)
    (h1 : ¬ C.lacingNumber ∣ orderOf ((s ^ C.index) ^ 2) →
      C.coxeterNumber ≤ orderOf ((s ^ C.index) ^ 2))
    (h2 : C.lacingNumber ∣ orderOf ((s ^ C.index) ^ 2) →
      C.dualCoxeterNumber ≤ orderOf ((s ^ C.index) ^ 2) / C.lacingNumber)
    [RightRigidCategory (quantumGroupCategory.integerWeight C (s ^ C.index)).FullSubcategory]
    {w : List I} (hw : ∀ i, ∃ j, C.weightWord w (C.simpleRoot i) = -C.simpleRoot j)
    {x : I → ℤ} (hx : x ∈ C.alcove (orderOf ((s ^ C.index) ^ 2)))
    (hx' : -C.weightWord w x ∈ C.alcove (orderOf ((s ^ C.index) ^ 2)))
    (X : (quantumGroupCategory.integerWeight C (s ^ C.index)).FullSubcategory)
    (T : (quantumGroupCategory.tilting C (s ^ C.index)).FullSubcategory)
    (hT : IsIndecomposableTilting C (s ^ C.index) x T.obj)
    (e : X.obj ≅ (quantumGroupCategory.functor C (s ^ C.index)).obj T) :
    Nonempty (X ≅ Xᘁ) ↔ -C.weightWord w x = x := by
  obtain ⟨-, -, hI, -⟩ := quantumGroupCategory.isFusion C (s ^ C.index) hC h1 h2
  have hT' := hT.dual_of_weightWord C s hC.1 hw
  have hmem : quantumGroupCategory.tilting C (s ^ C.index) (Hopf.FDRep.dual T.obj) :=
    (congrFun (quantumGroupCategory.tilting_eq_isTilting_of_isFiniteType C _ hC.1) _).mpr hT'.1
  -- the dual of `X` in the subcategory is a dual of the class of `T` in the whole category
  have p₀ : ExactPairing ((quantumGroupCategory.integerWeight C (s ^ C.index)).ι.obj X)
      ((quantumGroupCategory.integerWeight C (s ^ C.index)).ι.obj Xᘁ) :=
    Functor.Monoidal.mapExactPairing (quantumGroupCategory.integerWeight C (s ^ C.index)).ι X Xᘁ
  have p₁ : ExactPairing ((quantumGroupCategory.functor C (s ^ C.index)).obj T) (Xᘁ).obj :=
    @exactPairingCongr _ _ _ _ _ _ _ p₀ e.symm (Iso.refl _)
  obtain ⟨e'⟩ := quantumGroupCategory.nonempty_iso_of_exactPairing C (s ^ C.index) T ⟨_, hmem⟩
    (Iso.refl _) (Xᘁ).obj
  constructor
  · rintro ⟨i⟩
    exact (hI x hx _ hx' T ⟨_, hmem⟩ hT hT'
      ⟨e.symm ≪≫ (quantumGroupCategory.integerWeight C (s ^ C.index)).ι.mapIso i ≪≫ e'⟩).symm
  · intro h
    rw [h] at hT'
    obtain ⟨e''⟩ := nonempty_iso_of_isIndecomposableTilting_of_isFiniteType C (s ^ C.index) hC.1
      hT hT'
    exact ⟨(quantumGroupCategory.integerWeight C (s ^ C.index)).isoMk
      (e ≪≫ (quantumGroupCategory.functor C (s ^ C.index)).mapIso
        ((quantumGroupCategory.tilting C (s ^ C.index)).isoMk e'') ≪≫ e'.symm)⟩

/-- If `-w x = x` for every weight `x` of the Weyl alcove that lies in the root lattice, then
every simple object of the subcategory of integer weights is isomorphic to its right dual, for
any choice of right duals in the subcategory. -/
theorem quantumGroupCategory.integerWeight.nonempty_iso_rightDual_of_forall (hC : C.IsSimple)
    (h1 : ¬ C.lacingNumber ∣ orderOf ((s ^ C.index) ^ 2) →
      C.coxeterNumber ≤ orderOf ((s ^ C.index) ^ 2))
    (h2 : C.lacingNumber ∣ orderOf ((s ^ C.index) ^ 2) →
      C.dualCoxeterNumber ≤ orderOf ((s ^ C.index) ^ 2) / C.lacingNumber)
    [RightRigidCategory (quantumGroupCategory.integerWeight C (s ^ C.index)).FullSubcategory]
    {w : List I} (hw : ∀ i, ∃ j, C.weightWord w (C.simpleRoot i) = -C.simpleRoot j)
    (hfix : ∀ x ∈ C.alcove (orderOf ((s ^ C.index) ^ 2)),
      x ∈ AddSubgroup.closure (Set.range C.simpleRoot) → -C.weightWord w x = x)
    (X : (quantumGroupCategory.integerWeight C (s ^ C.index)).FullSubcategory) (hX : Simple X) :
    Nonempty (X ≅ Xᘁ) := by
  obtain ⟨-, hS, -, -⟩ := quantumGroupCategory.isFusion C (s ^ C.index) hC h1 h2
  obtain ⟨φ, hφ⟩ := quantumGroupCategory.exists_equiv_simpleClass_integerWeight C (s ^ C.index)
    hC h1 h2
  obtain ⟨T, hT⟩ := (hS _ (φ (SimpleClass.mk X)).2.1).1
  obtain ⟨e⟩ := hφ (SimpleClass.mk X) T hT
  obtain ⟨i⟩ := SimpleClass.nonempty_out_mk_iso X
  have hfx := hfix _ (φ (SimpleClass.mk X)).2.1 (φ (SimpleClass.mk X)).2.2
  exact (quantumGroupCategory.integerWeight.nonempty_iso_rightDual_iff C s hC h1 h2 hw
    (φ (SimpleClass.mk X)).2.1 (by rw [hfx]; exact (φ (SimpleClass.mk X)).2.1) X T hT
    ((quantumGroupCategory.integerWeight C (s ^ C.index)).ι.mapIso i.symm ≪≫ e)).2 hfx

/-- If a weight `x` of the Weyl alcove lies in the root lattice and has `-w x` in the alcove and
different from `x`, then the subcategory of integer weights has a simple object that is not
isomorphic to its right dual, for any choice of right duals in the subcategory: the class of
the indecomposable tilting module of highest weight `x`. -/
theorem quantumGroupCategory.integerWeight.exists_simple_isEmpty_iso_rightDual
    (hC : C.IsSimple)
    (h1 : ¬ C.lacingNumber ∣ orderOf ((s ^ C.index) ^ 2) →
      C.coxeterNumber ≤ orderOf ((s ^ C.index) ^ 2))
    (h2 : C.lacingNumber ∣ orderOf ((s ^ C.index) ^ 2) →
      C.dualCoxeterNumber ≤ orderOf ((s ^ C.index) ^ 2) / C.lacingNumber)
    [RightRigidCategory (quantumGroupCategory.integerWeight C (s ^ C.index)).FullSubcategory]
    {w : List I} (hw : ∀ i, ∃ j, C.weightWord w (C.simpleRoot i) = -C.simpleRoot j)
    {x : I → ℤ} (hx : x ∈ C.alcove (orderOf ((s ^ C.index) ^ 2)))
    (hxQ : x ∈ AddSubgroup.closure (Set.range C.simpleRoot))
    (hx' : -C.weightWord w x ∈ C.alcove (orderOf ((s ^ C.index) ^ 2)))
    (hne : -C.weightWord w x ≠ x) :
    ∃ X : (quantumGroupCategory.integerWeight C (s ^ C.index)).FullSubcategory,
      Simple X ∧ IsEmpty (X ≅ Xᘁ) := by
  obtain ⟨-, hS, -, -⟩ := quantumGroupCategory.isFusion C (s ^ C.index) hC h1 h2
  obtain ⟨φ, hφ⟩ := quantumGroupCategory.exists_equiv_simpleClass_integerWeight C (s ^ C.index)
    hC h1 h2
  obtain ⟨T, hT⟩ := (hS x hx).1
  have hφx : (φ (φ.symm ⟨x, hx, hxQ⟩)).1 = x := by rw [Equiv.apply_symm_apply]
  obtain ⟨e⟩ := hφ (φ.symm ⟨x, hx, hxQ⟩) T (by rw [hφx]; exact hT)
  exact ⟨(φ.symm ⟨x, hx, hxQ⟩).out, inferInstance, ⟨fun i => hne
    ((quantumGroupCategory.integerWeight.nonempty_iso_rightDual_iff C s hC h1 h2 hw hx hx' _ T
      hT e).1 ⟨i⟩)⟩⟩

end Simple

/-- Every simple object with integer weights of the category of the quantum group of type `A₁`
at a level `k` is isomorphic to its right dual, for any choice of right duals in the
subcategory of integer weights. -/
theorem quantumGroupCategory.integerWeight.nonempty_iso_rightDual_typeA_one_levelRMatrixRoot
    (k : ℕ)
    [RightRigidCategory (quantumGroupCategory.integerWeight (typeA 1)
      ((typeA 1).levelRMatrixRoot k ^ (typeA 1).index)).FullSubcategory]
    (X : (quantumGroupCategory.integerWeight (typeA 1)
      ((typeA 1).levelRMatrixRoot k ^ (typeA 1).index)).FullSubcategory)
    (hX : Simple X) : Nonempty (X ≅ Xᘁ) := by
  have hl := typeA_lacingNumber (n := 1) le_rfl
  have ho := (isSimple_typeA (n := 1) le_rfl).orderOf_levelRMatrixRoot_zpow_index_sq k
  rw [hl, typeA_dualCoxeterNumber, one_mul] at ho
  exact quantumGroupCategory.integerWeight.nonempty_iso_rightDual_of_forall (typeA 1) _
    (isSimple_typeA le_rfl) (fun hn => absurd (by rw [hl]; exact one_dvd _) hn)
    (fun _ => by rw [hl, Nat.div_one, typeA_dualCoxeterNumber, ho]; omega) (w := [0])
    (by decide) (fun x _ _ => neg_weightWord_typeA_one x) X hX

/-- The objects with integer weights of the category of the quantum group of type `A₂` at the
level `4` have a simple object that is not isomorphic to its right dual, for any choice of right
duals in the subcategory of integer weights: the class of the tilting module of the weight
`3ϖ₁ = 2α₁ + α₂`, whose dual has the weight `3ϖ₂`. -/
theorem quantumGroupCategory.integerWeight.exists_simple_isEmpty_iso_rightDual_typeA_two_four
    [RightRigidCategory (quantumGroupCategory.integerWeight (typeA 2)
      ((typeA 2).levelRMatrixRoot 4 ^ (typeA 2).index)).FullSubcategory] :
    ∃ X : (quantumGroupCategory.integerWeight (typeA 2)
        ((typeA 2).levelRMatrixRoot 4 ^ (typeA 2).index)).FullSubcategory,
      Simple X ∧ IsEmpty (X ≅ Xᘁ) := by
  have hn : 1 ≤ 2 := by omega
  have hl := typeA_lacingNumber hn
  have ho := (isSimple_typeA hn).orderOf_levelRMatrixRoot_zpow_index_sq 4
  rw [hl, typeA_dualCoxeterNumber, one_mul] at ho
  have hw : -(typeA 2).weightWord [0, 1, 0] ![3, 0] = ![0, 3] := by decide
  have hQ : (![3, 0] : Fin 2 → ℤ) =
      (typeA 2).simpleRoot 0 + (typeA 2).simpleRoot 0 + (typeA 2).simpleRoot 1 := by decide
  refine quantumGroupCategory.integerWeight.exists_simple_isEmpty_iso_rightDual (typeA 2) _
    (isSimple_typeA hn) (fun hn => absurd (by rw [hl]; exact one_dvd _) hn)
    (fun _ => by rw [hl, Nat.div_one, typeA_dualCoxeterNumber, ho]; omega)
    (w := [0, 1, 0]) (by decide) (x := ![3, 0]) ?_ ?_ ?_ ?_
  · rw [ho, mem_alcove_typeA hn]
    decide
  · rw [hQ]
    exact add_mem (add_mem (AddSubgroup.subset_closure ⟨0, rfl⟩)
      (AddSubgroup.subset_closure ⟨0, rfl⟩)) (AddSubgroup.subset_closure ⟨1, rfl⟩)
  · rw [hw, ho, mem_alcove_typeA hn]
    decide
  · rw [hw]
    decide

end Tilting
