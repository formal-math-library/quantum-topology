import Canon.CategoryTheory.Monoidal.FibreFunctor
import Canon.LanglandsStatement.Satake.PinnedEquivalence
import Canon.Lemmas.CategoryTheory.FibreFunctor.InfinitesimalAutomorphism
import Canon.Lemmas.CategoryTheory.FibreFunctor.Representations
import Canon.Lemmas.SatakeTheory.PrincipalCentralizer

/-!
# Derivations of a fibre functor as vectors of the dual Lie algebra

Let `(S, β)` identify a category with representations of `Spec B`, compatibly with the fibre
functors.  A natural derivation of the fibre functor is then the action of exactly one vector of
`Lie B`, and one that commutes with the endomorphism corresponding to a vector `e` gives a vector
that commutes with `e`.  For the Satake category these are the classes of the affine Grassmannian
and the centraliser of the principal nilpotent (Zhu, 5.3.23).

## Main results

* `SatakeTheory.existsUnique_pointDerivation`: the vector of a derivation.
* `SatakeTheory.lie_eq_zero_of_commute`: vectors of commuting endomorphisms commute.
* `SatakeTheory.existsUnique_mem_principalCentralizer`: the case of a pinned group.
-/

noncomputable section

universe w v u

open CategoryTheory MonoidalCategory CategoryTheory.FibreFunctor HopfAlgebra
open scoped TensorProduct

namespace SatakeTheory

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] LieAlgebra.toModule

variable {k : Type w} [Field k] {B : Type w} [CommRing B] [HopfAlgebra k B]
  {C : Type u} [Category.{v} C] (F : C ⥤ ModuleCat.{w} k) {S : FDComod k B ⥤ C}
  (β : S ⋙ F ≅ FDComod.forgetModule)

/-- Two vectors with the same actions on all representations are equal. -/
theorem eq_of_differential_eq {ξ η : PointDerivation k B}
    (h : ∀ V : FDComod k B, PointDerivation.differential V ξ = PointDerivation.differential V η) :
    ξ = η :=
  PointDerivation.ext fun a => LinearMap.congr_fun (FDComod.act_injective fun V => h V) a

/-- Vectors whose endomorphisms of the fibre functor commute commute in the Lie algebra. -/
theorem lie_eq_zero_of_commute {ξ η : PointDerivation k B} (N M : F ⟶ F)
    (hξ : ∀ (V : FDComod k B) (x : F.obj (S.obj V)), overEquiv F β V ((N.app (S.obj V)).hom x) =
      PointDerivation.differential V ξ (overEquiv F β V x))
    (hη : ∀ (V : FDComod k B) (x : F.obj (S.obj V)), overEquiv F β V ((M.app (S.obj V)).hom x) =
      PointDerivation.differential V η (overEquiv F β V x))
    (h : N ≫ M = M ≫ N) : ⁅η, ξ⁆ = 0 := by
  refine eq_of_differential_eq fun V => LinearMap.ext fun y => ?_
  obtain ⟨x, rfl⟩ := (overEquiv F β V).surjective y
  rw [LieHom.map_lie, Ring.lie_def, map_zero, LinearMap.zero_apply, LinearMap.sub_apply,
    Module.End.mul_apply, Module.End.mul_apply, ← hξ, ← hη, ← hη, ← hξ, sub_eq_zero]
  exact congrArg (overEquiv F β V)
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (NatTrans.congr_app h (S.obj V))) x)

variable [∀ Y, Module.Finite k (F.obj Y)] [MonoidalCategory C] [BraidedCategory C] [F.Braided]
  [S.Monoidal] [β.hom.IsMonoidal]

/-- **A natural derivation of the fibre functor is the action of exactly one vector.** -/
theorem existsUnique_pointDerivation (N : F ⟶ F) (hN : F.IsMonoidalDerivation N) :
    ∃! ξ : PointDerivation k B, ∀ (V : FDComod k B) (x : F.obj (S.obj V)),
      overEquiv F β V ((N.app (S.obj V)).hom x) =
        PointDerivation.differential V ξ (overEquiv F β V x) := by
  obtain ⟨D, hD, hDN⟩ := exists_lieAlgebra_act_eq F (fun Y => (N.app Y).hom)
    (fun Y Z f v => (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (N.naturality f)) v).symm)
    (fun Y Z v v' => hN.app_μ Y Z v v')
  obtain ⟨f, hf⟩ := exists_bialgHom_act_eq F β
  have hcounit : ∀ a, Coalgebra.counit (R := k) (f a) = Coalgebra.counit (R := k) a :=
    fun a => CoalgHomClass.counit_comp_apply f a
  refine ⟨PointDerivation.mk (WithConv.ofConv D ∘ₗ f.toCoalgHom.toLinearMap) fun a b => ?_,
    fun V x => ((congrArg (overEquiv F β V) (hDN (S.obj V) x)).symm.trans (hf V _ x)),
    fun η hη => eq_of_differential_eq fun V => LinearMap.ext fun y => ?_⟩
  · change D (f (a * b)) = _ * D (f b) + D (f a) * _
    rw [map_mul, hD, hcounit, hcounit]
  · obtain ⟨x, rfl⟩ := (overEquiv F β V).surjective y
    exact (hη V x).symm.trans ((congrArg (overEquiv F β V) (hDN (S.obj V) x)).symm.trans (hf V _ x))

omit k B C F S β in
/-- **A derivation that commutes with the class of the pinning is the action of exactly one vector
of the centraliser of the principal nilpotent.** -/
theorem existsUnique_mem_principalCentralizer {k : Type w} [Field k] [CharZero k] [IsAlgClosed k]
    {B : Type w} [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
    [ConnectedSpace (PrimeSpectrum B)] {X : Type w} [AddCommGroup X] [Module.Free ℤ X]
    [Module.Finite ℤ X] (P : Pinning k B X) {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [Preadditive C] [Linear k C] (F : C ⥤ ModuleCat.{w} k) [F.Braided]
    [∀ Y, Module.Finite k (F.obj Y)] (W : ∀ Y : C, X → Submodule k (F.obj Y)) (c : F ⟶ F)
    {S : FDComod k B ⥤ C} [S.Braided] (β : S ⋙ F ≅ FDComod.forgetModule)
    (hS : LanglandsStatement.IsPinnedEquivalence F W c P.torus P.principalNilpotent S β)
    (N : F ⟶ F) (hN : F.IsMonoidalDerivation N) (hcomm : N ≫ c = c ≫ N) :
    ∃! ξ : PointDerivation k B, ξ ∈ principalCentralizer P ∧
      ∀ (V : FDComod k B) (x : F.obj (S.obj V)), overEquiv F β V ((N.app (S.obj V)).hom x) =
        PointDerivation.differential V ξ (overEquiv F β V x) := by
  have := hS.isMonoidal
  obtain ⟨ξ, hξ, huniq⟩ := existsUnique_pointDerivation F β N hN
  refine ⟨ξ, ⟨LinearMap.mem_ker.2 ?_, hξ⟩, fun η hη => huniq η hη.2⟩
  exact lie_eq_zero_of_commute F β N c hξ
    (fun V x => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hS.map_endomorphism V)) x) hcomm

end SatakeTheory
