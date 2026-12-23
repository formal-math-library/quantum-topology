import Canon.Lemmas.SatakeTheory.Existence.Assembly.Proofs.KernelAdditive
import Canon.Lemmas.SatakeTheory.Existence.CoendExchange
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.MiddleSums
import Canon.Lemmas.SatakeTheory.Existence.Pairs.StableFiber
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.LabelledStrata
import Canon.Lemmas.TensorCat.SplitSimple

/-!
# The algebra of the kernel over one label

The coend of the kernel of two monoidal functors on a semisimple category is the sum of its values
at the simple objects.  It is an algebra over one label, which is commutative when the functors
are.

## Main results

* `SatakeTheory.exists_kernelAlgebra`: the algebra.
-/

universe u v₁ u₁

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands LanglandsStatement SSet LanglandsSpectral LanglandsTheory TensorCat
open LanglandsTheory.UnitAssociative (steps)
open scoped CategoryTheory.Prod

noncomputable section

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) (W : Prestack k) (τ : PointwiseTensor (moduleFamilyProj k))
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [IsLocallyFinite k C]
  [IsSemisimple C] [MonoidalCategory C] [MonoidalPreadditive C] [SymmetricCategory C]
  [RightRigidCategory C] [Small.{u} (SimpleClass C)]
  (S : OneLabelFunctor C (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))))
  (r : OneLabelFunctor C (indexFunctor (spaceSheaves.proj (spectralSpace X W))))
  [PreservesFiniteCoproducts S.toFiber] [PreservesFiniteCoproducts r.toFiber]

/-- **The algebra of the kernel over one label**, the sum of the values at the simple objects. -/
theorem exists_kernelAlgebra (hS : S.IsExchanged) (hr : r.IsExchanged)
    (hlin : ∀ (a : SimpleClass C) (c : k),
      (kernelFunctor hH W S τ r).toFunctor.map ((c • 𝟙 a.out).op ×ₘ 𝟙 a.out) =
        (kernelFunctor hH W S τ r).toFunctor.map (𝟙 (op a.out) ×ₘ (c • 𝟙 a.out))) :
    ∃ (A : StepAlgebra (indexFunctor (middleSheaves.proj k H (spectralSpace X W))))
      (ι : ∀ U, (kernelFunctor hH W S τ r).toFunctor.obj (op U, U) ⟶ A.obj),
      (kernelFunctor hH W S τ r).IsCoendAlgebra (fun a : SimpleClass C => a.out) A ι ∧
        Nonempty (StepAlgebra.Exchange A) := by
  have := quasicategory_middleSheaves (X := X) hH W
  have : InnerFibration (middleSheaves.proj k H (spectralSpace X W)) :=
    (isCoCartesianFibration_middleSheaves (X := X) hH W).1
  have hfin := IsLocallyFinite.finite_hom (k := k) (C := C)
  obtain ⟨ab, hab⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst hab
  have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  have hP := hasTuples_middleSheaves (X := X) hH W
  let P := indexFunctor (middleSheaves.proj k H (spectralSpace X W))
  let E := kernelFunctor hH W S τ r
  obtain ⟨hadd⟩ : Nonempty (Preadditive (P.Fiber (steps 1))) :=
    nonempty_preadditive_fiber (isStableCategory_fibreQCat _ _ (steps 1))
  have hE : IsBiadditive E.toFiber := isBiadditive_kernelFunctor hH W S τ r
  obtain ⟨K, κ, hκ⟩ := exists_isFiberSum (p := middleSheaves.proj k H (spectralSpace X W))
    (s := nerveEquiv.symm (steps 1)) (isCocomplete_fibre_sheafFamily
      (leftFibrations_middleSpace W (leftFibrations_chains hH).1) _)
    fun a : SimpleClass C => E.toFiber.obj (op a.out, a.out)
  have hV : ∀ U : C, ∃ (n : ℕ) (s : Fin n → SimpleClass C) (j : ∀ i, (s i).out ⟶ U)
      (q : ∀ i, U ⟶ (s i).out), ∑ i, q i ≫ j i = 𝟙 U := fun U => by
    obtain ⟨d⟩ := nonempty_decomposition_out k U
    exact ⟨d.n, d.idx, d.ι, d.π, d.total⟩
  have hκ' : ∀ {l m : SimpleClass C} (c : m.out ⟶ l.out),
      E.toFunctor.map (c.op ×ₘ 𝟙 m.out) ≫ (κ m).1 =
        E.toFunctor.map (𝟙 (op l.out) ×ₘ c) ≫ (κ l).1 := fun {l m} c => by
    by_cases h : l = m
    · subst h
      obtain ⟨a, rfl⟩ := endomorphism_simple_eq_smul_id k c
      exact congrArg (· ≫ (κ l).1) (hlin l a)
    · obtain rfl := SimpleClass.homOrthogonal_out.eq_zero (Ne.symm h) c
      have h₁ := hE.map_add_left m.out (0 : m.out ⟶ l.out) 0
      have h₂ := hE.map_add_right (op l.out) (0 : m.out ⟶ l.out) 0
      rw [add_zero, left_eq_add] at h₁ h₂
      refine congrArg Subtype.val (a₁ := E.toFiber.map ((0 : m.out ⟶ l.out).op ×ₘ 𝟙 m.out) ≫ κ m)
        (a₂ := E.toFiber.map (𝟙 (op l.out) ×ₘ (0 : m.out ⟶ l.out)) ≫ κ l) ?_
      rw [h₁, h₂]
      exact zero_comp.trans zero_comp.symm
  obtain ⟨A, ι, hA⟩ := E.exists_isCoendAlgebra hP hE hV K.2 (fun l => (κ l).1) (fun l => (κ l).2)
    hκ' (keepsSums_middleSheaves hH W (fun l => (κ l).2) hκ)
  exact ⟨A, ι, hA, hA.nonempty_exchange hP (fun l m => β_ l.out m.out)
    fun l m => isExchangedBy_kernelFunctor hH W τ hS hr l.out m.out⟩

end SatakeTheory

end
