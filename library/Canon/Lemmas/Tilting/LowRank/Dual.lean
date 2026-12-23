import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.TensorCat.FullSubcategory
import Canon.Lemmas.Tilting.E8.HighestRootTilting
import Canon.Lemmas.Tilting.Modular.WordWeight
import Canon.Lemmas.Tilting.QuantumGroupFusion

/-!
# Duals of the simple objects of the category of a quantum group

The dual of the indecomposable tilting module of highest weight `x` is the indecomposable
tilting module of highest weight `-w₀ x`, where `w₀` is the longest element of the Weyl group.
Here `w₀` enters through a word `w` in the simple reflections that sends every simple root to
the opposite of a simple root; no other property of the word is used.

* `Tilting.IsIndecomposableTilting.dual_of_weightWord`: the dual of an indecomposable tilting
  module of highest weight `x` is an indecomposable tilting module of highest weight `-w x`.
* `Tilting.quantumGroupCategory.nonempty_iso_of_exactPairing`,
  `Tilting.quantumGroupCategory.nonempty_rightDual_iso`: in the category of the quantum group,
  every right dual of the class of a tilting module is isomorphic to the class of the dual
  module.
* `Tilting.quantumGroupCategory.nonempty_iso_rightDual_iff`: the class of the indecomposable
  tilting module of a weight `x` of the alcove is isomorphic to its right dual if and only if
  `-w x = x`.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} (C : CartanDatum I)

/-- The action of a word on the weight lattice fixes `0`. -/
theorem weightWord_zero (w : List I) : C.weightWord w 0 = 0 := by
  have h := C.weightWord_sub w 0 0
  rwa [sub_self, sub_self] at h

/-- A word that sends every simple root to the opposite of a simple root sends every
nonnegative combination of simple roots to the opposite of such a combination. -/
theorem neg_weightWord_mem_closure {w : List I}
    (hw : ∀ i, ∃ j, C.weightWord w (C.simpleRoot i) = -C.simpleRoot j) {v : I → ℤ}
    (hv : v ∈ AddSubmonoid.closure (Set.range C.simpleRoot)) :
    -C.weightWord w v ∈ AddSubmonoid.closure (Set.range C.simpleRoot) := by
  induction hv using AddSubmonoid.closure_induction with
  | mem v hv =>
    obtain ⟨i, rfl⟩ := hv
    obtain ⟨j, hj⟩ := hw i
    rw [hj, neg_neg]
    exact AddSubmonoid.subset_closure ⟨j, rfl⟩
  | zero =>
    rw [weightWord_zero, neg_zero]
    exact zero_mem _
  | add a b _ _ ha hb =>
    rw [weightWord_add, neg_add]
    exact add_mem ha hb

end CartanDatum

end QuantumGroup

namespace Tilting

open QuantumGroup

section Module

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  [Algebra ℚ k] (s : kˣ)

/-- **The dual of an indecomposable tilting module.**  Let `C` be a Cartan datum of finite type
and `w` a word in the simple reflections that sends every simple root to the opposite of a
simple root, as the words of the longest element of the Weyl group do.  Then the dual of an
indecomposable tilting module of highest weight `x` is an indecomposable tilting module of
highest weight `-w x`. -/
theorem IsIndecomposableTilting.dual_of_weightWord (hC : C.IsFiniteType) {x : I → ℤ}
    {T : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))}
    (hT : IsIndecomposableTilting C (s ^ C.index) x T) {w : List I}
    (hw : ∀ i, ∃ j, C.weightWord w (C.simpleRoot i) = -C.simpleRoot j) :
    IsIndecomposableTilting C (s ^ C.index) (-C.weightWord w x) (Hopf.FDRep.dual T) := by
  have hρ : RestrictedUq.IsTypeOne T.ρ := hT.1.1
  refine hT.dual_of_lowestWeight C (s ^ C.index) hC ?_ fun y hy => ?_
  · rw [neg_neg]
    exact RestrictedUq.weightSpace_weightWord_ne_bot hC hρ w hT.2.2.1
  · have hy' := RestrictedUq.weightSpace_weightWord_ne_bot hC hρ w.reverse hy
    have h := C.neg_weightWord_mem_closure hw (hT.2.2.2 _ hy')
    rwa [C.weightWord_sub, C.weightWord_weightWord_reverse, neg_sub, sub_eq_neg_add] at h

end Module

end Tilting

namespace Tilting

open QuantumGroup

section Quotient

variable {I : Type v} [Fintype I] (C : CartanDatum I) (ζ : ℂˣ)

/-- In the category of a quantum group, every right dual `Z` of the class of a tensor product
`X` of tilting modules is isomorphic to the class of every such module `Y` that is isomorphic to
the dual module of `X`. -/
theorem quantumGroupCategory.nonempty_iso_of_exactPairing
    (X Y : (quantumGroupCategory.tilting C ζ).FullSubcategory) (e : Y.obj ≅ (X.obj)ᘁ)
    (Z : quantumGroupCategory C ζ)
    [p₁ : ExactPairing ((quantumGroupCategory.functor C ζ).obj X) Z] :
    Nonempty (Z ≅ (quantumGroupCategory.functor C ζ).obj Y) := by
  have : ExactPairing X.obj Y.obj := exactPairingCongr (Iso.refl _) e
  have : ExactPairing X Y := (quantumGroupCategory.tilting C ζ).exactPairingFullSubcategory X Y
  have p₂ : ExactPairing ((quantumGroupCategory.functor C ζ).obj X)
      ((quantumGroupCategory.functor C ζ).obj Y) :=
    Functor.Monoidal.mapExactPairing (quantumGroupCategory.negligible C ζ).quotientFunctor X Y
  exact ⟨rightDualIso p₁ p₂⟩

/-- In the category of a quantum group, for any choice of right duals, the right dual of the
class of a tensor product `X` of tilting modules is isomorphic to the class of every such
module `Y` that is isomorphic to the dual module of `X`. -/
theorem quantumGroupCategory.nonempty_rightDual_iso
    [RightRigidCategory (quantumGroupCategory C ζ)]
    (X Y : (quantumGroupCategory.tilting C ζ).FullSubcategory) (e : Y.obj ≅ (X.obj)ᘁ) :
    Nonempty (((quantumGroupCategory.functor C ζ).obj X)ᘁ ≅
      (quantumGroupCategory.functor C ζ).obj Y) :=
  quantumGroupCategory.nonempty_iso_of_exactPairing C ζ X Y e _

/-- In a monoidal category with right duals, isomorphic objects have isomorphic right duals. -/
theorem nonempty_rightDual_iso_of_iso {D : Type*} [Category D] [MonoidalCategory D]
    [RightRigidCategory D] {X Y : D} (e : X ≅ Y) : Nonempty (Xᘁ ≅ Yᘁ) := by
  have p₁ : ExactPairing X Xᘁ := inferInstance
  have p₂ : ExactPairing X Yᘁ := exactPairingCongr e (Iso.refl _)
  exact ⟨rightDualIso p₁ p₂⟩

end Quotient

section Simple

variable {I : Type v} [Fintype I] [DecidableEq I] (C : CartanDatum I) (s : ℂˣ)

/-- **Self-dual simple objects of the category of a quantum group.**  Let `C` be the Cartan
datum of a simple Lie algebra, `q = s ^ D` a root of unity as in
`Tilting.quantumGroupCategory.isFusion`, and `w` a word in the simple reflections that sends
every simple root to the opposite of a simple root.  Let `x` be a weight of the Weyl alcove such
that `-w x` lies in the alcove as well, and `T` an indecomposable tilting module of highest
weight `x`.  Then, for any choice of right duals in the category of the quantum group, the class
of `T` is isomorphic to its right dual if and only if `-w x = x`. -/
theorem quantumGroupCategory.nonempty_iso_rightDual_iff (hC : C.IsSimple)
    (h1 : ¬ C.lacingNumber ∣ orderOf ((s ^ C.index) ^ 2) →
      C.coxeterNumber ≤ orderOf ((s ^ C.index) ^ 2))
    (h2 : C.lacingNumber ∣ orderOf ((s ^ C.index) ^ 2) →
      C.dualCoxeterNumber ≤ orderOf ((s ^ C.index) ^ 2) / C.lacingNumber)
    [RightRigidCategory (quantumGroupCategory C (s ^ C.index))] {w : List I}
    (hw : ∀ i, ∃ j, C.weightWord w (C.simpleRoot i) = -C.simpleRoot j) {x : I → ℤ}
    (hx : x ∈ C.alcove (orderOf ((s ^ C.index) ^ 2)))
    (hx' : -C.weightWord w x ∈ C.alcove (orderOf ((s ^ C.index) ^ 2)))
    (T : (quantumGroupCategory.tilting C (s ^ C.index)).FullSubcategory)
    (hT : IsIndecomposableTilting C (s ^ C.index) x T.obj) :
    Nonempty ((quantumGroupCategory.functor C (s ^ C.index)).obj T ≅
        ((quantumGroupCategory.functor C (s ^ C.index)).obj T)ᘁ) ↔
      -C.weightWord w x = x := by
  obtain ⟨-, -, hI, -⟩ := quantumGroupCategory.isFusion C (s ^ C.index) hC h1 h2
  have hT' := hT.dual_of_weightWord C s hC.1 hw
  have hmem : quantumGroupCategory.tilting C (s ^ C.index) (Hopf.FDRep.dual T.obj) :=
    (congrFun (quantumGroupCategory.tilting_eq_isTilting_of_isFiniteType C _ hC.1) _).mpr hT'.1
  obtain ⟨e⟩ := quantumGroupCategory.nonempty_rightDual_iso C (s ^ C.index) T ⟨_, hmem⟩
    (Iso.refl _)
  constructor
  · rintro ⟨i⟩
    exact (hI x hx _ hx' T ⟨_, hmem⟩ hT hT' ⟨i ≪≫ e⟩).symm
  · intro h
    rw [h] at hT'
    obtain ⟨e'⟩ := nonempty_iso_of_isIndecomposableTilting_of_isFiniteType C (s ^ C.index) hC.1
      hT hT'
    exact ⟨(quantumGroupCategory.functor C (s ^ C.index)).mapIso
      ((quantumGroupCategory.tilting C (s ^ C.index)).isoMk e') ≪≫ e.symm⟩

/-- If `-w x = x` for every weight `x` of the Weyl alcove, then every simple object of the
category of the quantum group is isomorphic to its right dual, for any choice of right duals. -/
theorem quantumGroupCategory.nonempty_iso_rightDual_of_forall (hC : C.IsSimple)
    (h1 : ¬ C.lacingNumber ∣ orderOf ((s ^ C.index) ^ 2) →
      C.coxeterNumber ≤ orderOf ((s ^ C.index) ^ 2))
    (h2 : C.lacingNumber ∣ orderOf ((s ^ C.index) ^ 2) →
      C.dualCoxeterNumber ≤ orderOf ((s ^ C.index) ^ 2) / C.lacingNumber)
    [RightRigidCategory (quantumGroupCategory C (s ^ C.index))] {w : List I}
    (hw : ∀ i, ∃ j, C.weightWord w (C.simpleRoot i) = -C.simpleRoot j)
    (hfix : ∀ x ∈ C.alcove (orderOf ((s ^ C.index) ^ 2)), -C.weightWord w x = x)
    (X : quantumGroupCategory C (s ^ C.index)) (hX : Simple X) : Nonempty (X ≅ Xᘁ) := by
  obtain ⟨-, -, -, hE⟩ := quantumGroupCategory.isFusion C (s ^ C.index) hC h1 h2
  obtain ⟨x, hx, T, hT, ⟨e⟩⟩ := hE X hX
  obtain ⟨i⟩ := (quantumGroupCategory.nonempty_iso_rightDual_iff C s hC h1 h2 hw hx
    (by rw [hfix x hx]; exact hx) T hT).2 (hfix x hx)
  obtain ⟨e'⟩ := nonempty_rightDual_iso_of_iso e
  exact ⟨e ≪≫ i ≪≫ e'.symm⟩

/-- If a weight `x` of the Weyl alcove has `-w x` in the alcove and different from `x`, then the
category of the quantum group has a simple object that is not isomorphic to its right dual, for
any choice of right duals: the class of the indecomposable tilting module of highest weight
`x`. -/
theorem quantumGroupCategory.exists_simple_isEmpty_iso_rightDual (hC : C.IsSimple)
    (h1 : ¬ C.lacingNumber ∣ orderOf ((s ^ C.index) ^ 2) →
      C.coxeterNumber ≤ orderOf ((s ^ C.index) ^ 2))
    (h2 : C.lacingNumber ∣ orderOf ((s ^ C.index) ^ 2) →
      C.dualCoxeterNumber ≤ orderOf ((s ^ C.index) ^ 2) / C.lacingNumber)
    [RightRigidCategory (quantumGroupCategory C (s ^ C.index))] {w : List I}
    (hw : ∀ i, ∃ j, C.weightWord w (C.simpleRoot i) = -C.simpleRoot j) {x : I → ℤ}
    (hx : x ∈ C.alcove (orderOf ((s ^ C.index) ^ 2)))
    (hx' : -C.weightWord w x ∈ C.alcove (orderOf ((s ^ C.index) ^ 2)))
    (hne : -C.weightWord w x ≠ x) :
    ∃ X : quantumGroupCategory C (s ^ C.index), Simple X ∧ IsEmpty (X ≅ Xᘁ) := by
  obtain ⟨-, hS, -, -⟩ := quantumGroupCategory.isFusion C (s ^ C.index) hC h1 h2
  obtain ⟨⟨T, hT⟩, hsimple⟩ := hS x hx
  exact ⟨_, hsimple T hT, ⟨fun i => hne
    ((quantumGroupCategory.nonempty_iso_rightDual_iff C s hC h1 h2 hw hx hx' T hT).1 ⟨i⟩)⟩⟩

end Simple

end Tilting
