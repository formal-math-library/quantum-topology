/-
A finite tensor category with a zigzag equivalence whose evaluation and coevaluation have
adjoints with adjoinable units is semisimple.
-/
import Canon.Lemmas.TensorCat.Dual.DeligneRetract
import Canon.Lemmas.TensorCat.Dual.InducedAdjoint
import Canon.Lemmas.TensorCat.Dual.ModuleRetractAdjunction
import Canon.Lemmas.TensorCat.Dual.ModuleRetractComposite
import Canon.Lemmas.TensorCat.Dual.ModuleRetractExternal
import Canon.Lemmas.TensorCat.Dual.ZigzagProjective
import Canon.Lemmas.TensorCat.FiniteModules.Basic
import Canon.Lemmas.TensorCat.VecGModule.Transitive

/-!
# Semisimplicity from a zigzag and two adjoinable units

Let `C` and `D` be finite tensor categories over a perfect field `k`, with products
`E = C ⊠ D` and `E' = D ⊠ C`, a bimodule category `ev` from `E` to `Vect` and a bimodule
category `coev` from `Vect` to `E'`, such that the composite `Z` of `C ⊠ coev` and `ev ⊠ C`
over `W = C ⊠ D ⊠ C` is equivalent to the identity bimodule category of `C`: the first
zigzag equation of a duality. Suppose that `ev` has a left adjoint 1-morphism and `coev` a
right adjoint 1-morphism, and that the units of the two adjunctions are part of infinite
chains of adjunctions. Then the category `C` is semisimple
(`TensorCat.FinTensorCat.isSemisimple_of_zigzag`). The hypotheses are stated on the
components, so that the result applies to every way of bundling a duality and its adjoints.
Of the two chains the proof uses only that the units take the unit object of `Vect` to
projective objects (`TensorCat.FinTensorCat.isSemisimple_of_zigzag_of_projective`).

Only two adjoints of 2-morphisms are used: right adjoints of the units of the adjunctions
`evᴸ ⊣ ev` and `coev ⊣ coevᴿ`. The proof:

* The unit of `evᴸ ⊣ ev`, a functor from `Vect` to the composite of `evᴸ` and `ev`, has a
  right adjoint, which is right exact; so it takes the unit object `k` of `Vect`, which is
  projective, to a projective object `ω`
  (`TensorCat.FinBimodCat.Adjunction.projective_unit_obj`). Hence every object of `ev` is
  projective and `ev` is semisimple; in the same way `coev` is semisimple.
* As `ω` is projective, the zigzag of the adjunction presents `ev` as a retract of the
  acting category `C ⊠ D` (`TensorCat.LeftModuleRetract`), and then `ev ⊠ C` as a retract of
  the triple product `W = (C ⊠ D) ⊠ C` that acts on it.
* The zigzag identifies `C` with the composite `Z` of `C ⊠ coev` and `ev ⊠ C` over `W`. By
  the retraction every object of `Z` is a retract of an object `i ⊠ j₀` for one object `j₀`
  of `ev ⊠ C`, and, `coev` being semisimple and `k` perfect, of an object `(a ⊠ u) ⊠ j₀`
  with `a` in `C` and `u` in `coev`.
* Such an object is projective, since `ev` is semisimple and `C` is rigid. So every object
  of `Z` is projective, and `Z`, hence `C`, is semisimple.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w

section SemisimpleProjective

variable (k : Type w) [Field k] (A : Type (w + 1)) [Category.{w} A] [Preadditive A]
  [Linear k A] [IsFiniteAbelian k A]

include k in
/-- A finite linear abelian category all of whose objects are projective is semisimple. -/
theorem IsFiniteAbelian.isSemisimple_of_forall_projective (h : ∀ X : A, Projective X) :
    IsSemisimple A := by
  have hL : ∀ X : A, HasFiniteLength X := IsLocallyFinite.hasFiniteLength (k := k)
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := A)
  subst ha
  exact VecGModule.isSemisimple_of_forall_projective h hL

end SemisimpleProjective

variable {k : Type w} [Field k]

namespace FinBimodCat

/-- A 2-morphism of finite bimodule categories that has a right adjoint takes projective
objects to projective objects: the right adjoint is right exact. -/
theorem projective_obj_of_adjunction {C D : FinTensorCat.{w, w, w + 1} k}
    {P Q : FinBimodCat k C D} {f : P ⟶ Q} {g : Q ⟶ P} (adj : Bicategory.Adjunction f g)
    {m : P.carrier} (hm : Projective m) : Projective (f.toFunctor.obj m) := by
  have hg : PreservesFiniteColimits g.toFunctor := g.isRightExactLinear.2.2
  let a : f.toFunctor ⊣ g.toFunctor :=
    Adjunction.mkOfUnitCounit
      { unit := adj.unit.1
        counit := adj.counit.1
        left_triangle := by
          ext x
          have h := adjunction_left_triangle_app adj x
          simp only [NatTrans.comp_app, Functor.associator_hom_app, Category.id_comp,
            NatTrans.id_app']
          exact h
        right_triangle := by
          ext x
          have h := adjunction_right_triangle_app adj x
          simp only [NatTrans.comp_app, Functor.associator_inv_app, Category.id_comp,
            NatTrans.id_app']
          exact h }
  exact a.map_projective _ hm

/-- Let `L ⊣ M` be an adjunction between a 1-morphism `L` from `A` to `E` and a 1-morphism
`M` from `E` to `A`, where the unit object of `A` is projective, as in `Vect`. If the unit
of the adjunction is part of an infinite chain of adjunctions, its value at the unit object
of `A` is a projective object of the composite of `L` and `M`: the unit has a right adjoint
that is right exact. -/
theorem Adjunction.projective_unit_obj {A E : FinTensorCat.{w, w, w + 1} k}
    {L : FinBimodCat k A E} {M : FinBimodCat k E A} (adj : Adjunction L M)
    (hA : Projective (𝟙_ A.carrier)) (h : HasAdjointChain adj.unit) :
    Projective (adj.unit.toFunctor.obj (𝟙_ A.carrier)) := by
  obtain ⟨F, G, hF, hFG⟩ := h
  obtain ⟨a⟩ := (hFG 0).1
  rw [hF] at a
  exact projective_obj_of_adjunction a hA

/-- In an infinite chain of adjunctions through a 1-morphism `F`, the member before `F` is a
left adjoint of `F`; if the unit of that adjunction of the chain is part of an infinite
chain of adjunctions, so is the unit of the adjunction with `F`. -/
theorem AdjunctionChain.exists_leftAdjoint {A B : FinTensorCat.{w, w, w + 1} k}
    {F : FinBimodCat k A B} (e : AdjunctionChain F)
    (he : HasAdjointChain (e.adjunction' (-1)).unit) :
    ∃ (L : FinBimodCat k B A) (adj : Adjunction L F), HasAdjointChain adj.unit := by
  obtain ⟨fwd, bwd, rfl, adj, adj'⟩ := e
  exact ⟨bwd (-1), adj' (-1), he⟩

/-- In an infinite chain of adjunctions through a 1-morphism `F`, the member after `F` is a
right adjoint of `F`; if the unit of that adjunction of the chain is part of an infinite
chain of adjunctions, so is the unit of the adjunction with `F`. -/
theorem AdjunctionChain.exists_rightAdjoint {A B : FinTensorCat.{w, w, w + 1} k}
    {F : FinBimodCat k A B} (c : AdjunctionChain F)
    (hc : HasAdjointChain (c.adjunction 0).unit) :
    ∃ (R : FinBimodCat k B A) (adj : Adjunction F R), HasAdjointChain adj.unit := by
  obtain ⟨fwd, bwd, rfl, adj, adj'⟩ := c
  exact ⟨bwd 0, adj 0, hc⟩

end FinBimodCat

namespace FinTensorCat

open FinBimodCat

/-- The unit object of `Vect`, the field `k`, is projective. -/
theorem projective_tensorUnit_vect (k : Type w) [Field k] :
    Projective (𝟙_ (vect k).carrier) :=
  FiniteModules.projective_of_module_projective (R := k) (𝟙_ (FGModuleCat.{w} k))

/-- Let `C` and `D` be finite tensor categories over a perfect field with products
`E = C ⊠ D` and `E' = D ⊠ C`, and let `ev`, from `E` to `Vect`, and `coev`, from `Vect` to
`E'`, satisfy the first zigzag equation: the composite of `C ⊠ coev` and `ev ⊠ C` is
equivalent to the identity bimodule category of `C`. If `ev` has a left adjoint and `coev` a
right adjoint, and the units of the two adjunctions take the unit object of `Vect` to
projective objects, then `C` is semisimple. -/
theorem isSemisimple_of_zigzag_of_projective [PerfectField k]
    {C D E E' : FinTensorCat.{w, w, w + 1} k}
    {P : Product C D E} {P' : Product D C E'} {ev : FinBimodCat k E (vect k)}
    {coev : FinBimodCat k (vect k) E'} {L : FinBimodCat k (vect k) E} (adj : Adjunction L ev)
    (hω : Projective (adj.unit.toFunctor.obj (𝟙_ (vect k).carrier)))
    {Rc : FinBimodCat k E' (vect k)} (adjc : Adjunction coev Rc)
    (hωc : Projective (adjc.unit.toFunctor.obj (𝟙_ (vect k).carrier)))
    (hz : ∃ (W : FinTensorCat.{w, w, w + 1} k) (T : Product C E' W) (T' : Product E C W)
      (U : Product C (vect k) C) (U' : Product (vect k) C C)
      (I : FinBimodCat k C W) (J : FinBimodCat k W C) (Z : FinBimodCat k C C),
      Product.IsAssociative P P' T T' ∧ U.IsRightUnit ∧ U'.IsLeftUnit ∧
        Nonempty (ExternalProduct (regular C) coev U T I) ∧
          Nonempty (ExternalProduct ev (regular C) T' U' J) ∧
            Nonempty (Composite I J Z) ∧ Nonempty (Bicategory.Equivalence Z (regular C))) :
    IsSemisimple C.carrier := by
  have hev : IsSemisimple ev.carrier :=
    IsFiniteAbelian.isSemisimple_of_forall_projective k _ (adj.projective_right hω)
  have hcoev : IsSemisimple coev.carrier :=
    IsFiniteAbelian.isSemisimple_of_forall_projective k _ (adjc.projective_left hωc)
  obtain ⟨R, hR⟩ := adj.exists_leftModuleRetract hω
  obtain ⟨W, T, T', U, U', I, J, Z, hT, hU, hU', ⟨eI⟩, ⟨eJ⟩, ⟨cZ⟩, ⟨Φ⟩⟩ := hz
  obtain ⟨R', hR', ⟨iR⟩⟩ := eJ.exists_leftModuleRetract R hR
  have hproj : ∀ ζ : Z.carrier, Projective ζ := by
    intro ζ
    obtain ⟨i, s, r, hsr⟩ := cZ.exists_retract_of_leftModuleRetract R' hR' ζ
    obtain ⟨a, u, s', r', hsr'⟩ :=
      eI.isDeligneTensorProduct.exists_retract_of_isSemisimple (k := k) i
    have hP := projective_zigzag_obj hT hU eI eJ cZ Φ a u R.point
    let F₁ := cZ.functor.functor.flip.obj R'.point
    let F₂ := cZ.functor.functor.obj ((eI.functor.obj a).obj u)
    have hP' : Projective (F₁.obj ((eI.functor.obj a).obj u)) :=
      Projective.of_iso (F₂.mapIso iR.symm) hP
    exact Retract.projective
      { i := s ≫ F₁.map s'
        r := F₁.map r' ≫ r
        retract := by
          rw [Category.assoc, ← F₁.map_comp_assoc, hsr', F₁.map_id, Category.id_comp, hsr] }
  have hZ : IsSemisimple Z.carrier :=
    IsFiniteAbelian.isSemisimple_of_forall_projective k _ hproj
  have hΦ : Φ.hom.toFunctor.IsEquivalence := isEquivalence_of_equivalence Φ
  have h : IsSemisimple (regular C).carrier := IsSemisimple.of_isEquivalence Φ.hom.toFunctor
  exact h

/-- Let `C` and `D` be finite tensor categories over a perfect field with products
`E = C ⊠ D` and `E' = D ⊠ C`, and let `ev`, from `E` to `Vect`, and `coev`, from `Vect` to
`E'`, satisfy the first zigzag equation: the composite of `C ⊠ coev` and `ev ⊠ C` is
equivalent to the identity bimodule category of `C`. If `ev` has a left adjoint and `coev` a
right adjoint, and the units of the two adjunctions are part of infinite chains of
adjunctions, then `C` is semisimple. -/
theorem isSemisimple_of_zigzag [PerfectField k] {C D E E' : FinTensorCat.{w, w, w + 1} k}
    {P : Product C D E} {P' : Product D C E'} {ev : FinBimodCat k E (vect k)}
    {coev : FinBimodCat k (vect k) E'} {L : FinBimodCat k (vect k) E} (adj : Adjunction L ev)
    (hadj : HasAdjointChain adj.unit) {Rc : FinBimodCat k E' (vect k)}
    (adjc : Adjunction coev Rc) (hadjc : HasAdjointChain adjc.unit)
    (hz : ∃ (W : FinTensorCat.{w, w, w + 1} k) (T : Product C E' W) (T' : Product E C W)
      (U : Product C (vect k) C) (U' : Product (vect k) C C)
      (I : FinBimodCat k C W) (J : FinBimodCat k W C) (Z : FinBimodCat k C C),
      Product.IsAssociative P P' T T' ∧ U.IsRightUnit ∧ U'.IsLeftUnit ∧
        Nonempty (ExternalProduct (regular C) coev U T I) ∧
          Nonempty (ExternalProduct ev (regular C) T' U' J) ∧
            Nonempty (Composite I J Z) ∧ Nonempty (Bicategory.Equivalence Z (regular C))) :
    IsSemisimple C.carrier :=
  isSemisimple_of_zigzag_of_projective adj
    (adj.projective_unit_obj (projective_tensorUnit_vect k) hadj) adjc
    (adjc.projective_unit_obj (projective_tensorUnit_vect k) hadjc) hz

end FinTensorCat

end TensorCat
