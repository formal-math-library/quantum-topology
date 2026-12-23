import Canon.HigherFusion.GappedBoundary.CatCPresentation
import Canon.Lemmas.DeligneProduct.PureTensorIso
import Canon.Lemmas.HigherFusion.GappedBoundary.DeligneKellyGenerators
import Canon.Lemmas.HigherFusion.GappedBoundary.SemisimpleKelly
import Canon.Lemmas.FurtherTheorems.CentreMonoidality.DeligneSemisimple
import Canon.Lemmas.TensorCat.Equivalence.Basic
import Canon.Lemmas.TensorCat.FiniteModules.Semisimple
import Canon.Lemmas.TensorCat.SimpleClass

/-!
# Finite semisimple categories in `Cat_ℂ`

* `Supplements.CatC.finiteSemisimple`: a finite semisimple `ℂ`-linear category is an object of
  `Cat_ℂ`.
* `Supplements.CatC.isSemisimple_of_equivalence`, `Supplements.CatC.dualNumberModules`:
  semisimplicity depends on the class of an object only, and an object need not have it.
* `Supplements.CatC.isFiniteAbelian_and_isSemisimple`: over an algebraically closed field a
  Deligne–Kelly product of finite semisimple categories is finite semisimple.
* `Supplements.CatC.simple_iff`, `Supplements.CatC.nonempty_iso_iff`: the simple objects of a
  Deligne–Kelly product of semisimple categories are the products of simple objects, one for every
  pair of classes.
-/

noncomputable section

namespace Supplements.CatC

open CategoryTheory CategoryTheory.Limits HigherFusion TensorProduct
open TensorCat hiding SimpleClass

universe w v u

section Object

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]

include k in
/-- A finite semisimple linear category is essentially small: its objects are the direct sums of
members of a finite list. -/
theorem essentiallySmall [IsFiniteAbelian k C] [IsSemisimple C] : EssentiallySmall.{v} C := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  obtain ⟨n, S, -, hS⟩ := IsFiniteAbelian.finite_simples (k := k) (C := C)
  have h : ∀ X : C, ∃ p : Σ m : ℕ, Fin m → Fin n, Nonempty (X ≅ ⨁ fun i => S (p.2 i)) := fun X => by
    obtain ⟨m, R, b, hR, ⟨hb⟩, ⟨e⟩⟩ := IsSemisimple.isSemisimpleObject X
    choose c hc using fun i => hS (R i) (hR i)
    exact ⟨⟨m, c⟩, ⟨e ≪≫ biproduct.uniqueUpToIso R hb ≪≫ biproduct.mapIso fun i => (hc i).some⟩⟩
  choose f hf using h
  refine (essentiallySmall_iff C).2 ⟨?_, inferInstance⟩
  refine small_of_injective (f := fun X : Skeleton C => f ((fromSkeleton C).obj X)) fun X Y hXY => ?_
  have e := (hf ((fromSkeleton C).obj X)).some
  have e' := (hf ((fromSkeleton C).obj Y)).some
  rw [← show f ((fromSkeleton C).obj X) = f ((fromSkeleton C).obj Y) from hXY] at e'
  exact skeleton_skeletal C ⟨(fromSkeleton C).preimageIso (e ≪≫ e'.symm)⟩

end Object

/-- A finite semisimple `ℂ`-linear category, as an object of `Cat_ℂ`. -/
def finiteSemisimple (A : Type 1) [Category.{0} A] [Preadditive A] [Linear ℂ A]
    [IsFiniteAbelian ℂ A] [IsSemisimple A] : CatCObj where
  carrier := A
  hasFiniteColimits := by
    obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := ℂ) (C := A)
    subst ha
    infer_instance
  essentiallySmall := essentiallySmall ℂ A

/-- An object of `Cat_ℂ` that is equivalent to a semisimple one is semisimple. -/
theorem isSemisimple_of_equivalence {A B : CatCObj} (e : Bicategory.Equivalence A B)
    [IsSemisimple A] : IsSemisimple B := by
  have : e.hom.functor.IsEquivalence :=
    (CategoryTheory.Equivalence.mk e.hom.functor e.inv.functor
      ⟨e.unit.hom, e.unit.inv, e.unit.hom_inv_id, e.unit.inv_hom_id⟩
      ⟨e.counit.hom, e.counit.inv, e.counit.hom_inv_id,
        e.counit.inv_hom_id⟩).isEquivalence_functor
  exact IsSemisimple.of_isEquivalence e.hom.functor

/-- The finitely generated modules over the dual numbers, as an object of `Cat_ℂ`. -/
def dualNumberModules : CatCObj where
  carrier := FGModuleCat.{0} (DualNumber ℂ)

/-- Finitely generated modules over the dual numbers are not all semisimple. -/
theorem not_isSemisimple_dualNumberModules : ¬ IsSemisimple dualNumberModules :=
  FiniteModules.not_isSemisimple_dualNumber ℂ

section Product

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P] {T : C ⥤ D ⥤ P}

omit [IsAlgClosed k] in
/-- Two Deligne–Kelly products of the same categories differ by an equivalence. -/
theorem exists_equivalence {P' : Type u} [Category.{v} P'] [Preadditive P'] [Linear k P']
    {T' : C ⥤ D ⥤ P'} (h : IsDeligneKellyProduct k T) (h' : IsDeligneKellyProduct k T') :
    ∃ e : P ≌ P', rexFunctors k P P' e.functor ∧
      Nonempty (T ⋙ (Functor.whiskeringRight D P P').obj e.functor ≅ T') := by
  have := h.hasFiniteColimits
  have := h'.hasFiniteColimits
  obtain ⟨G, hG, ⟨i⟩⟩ := exists_factorization_of_isDeligneKellyProduct h T' h'.rexBifunctor
  obtain ⟨G', hG', ⟨i'⟩⟩ := exists_factorization_of_isDeligneKellyProduct h' T h.rexBifunctor
  obtain ⟨θ, -, -⟩ := exists_natIso_of_isDeligneKellyProduct h (rexFunctors_comp k P hG hG')
    (G := 𝟭 P) ⟨inferInstance, inferInstance, inferInstance⟩
    (Functor.isoWhiskerRight i ((Functor.whiskeringRight D P' P).obj G') ≪≫ i')
  obtain ⟨θ', -, -⟩ := exists_natIso_of_isDeligneKellyProduct h' (rexFunctors_comp k P' hG' hG)
    (G := 𝟭 P') ⟨inferInstance, inferInstance, inferInstance⟩
    (Functor.isoWhiskerRight i' ((Functor.whiskeringRight D P P').obj G) ≪≫ i)
  exact ⟨CategoryTheory.Equivalence.mk G G' θ.symm θ', hG, ⟨i⟩⟩

section Semisimple

variable [IsLocallyFinite k C] [IsSemisimple C] [IsLocallyFinite k D] [IsSemisimple D]

/-- A Deligne–Kelly product of semisimple categories is their completion under direct sums. -/
theorem isDeligneProduct (hT : IsDeligneKellyProduct k T) :
    IsDeligneProduct k (Functor.uncurry.obj T) := by
  have h0 := DeligneSum.isDeligneProduct_box k C D
  obtain ⟨_, _⟩ := FurtherTheorems.CentreMonoidality.isLocallyFinite_and_isSemisimple h0
  obtain ⟨e, he, ⟨φ⟩⟩ := exists_equivalence (isDeligneKellyProduct_of_isDeligneProduct h0) hT
  have := he.1
  have := he.2.1
  have φ' : Functor.curry.obj (DeligneSum.box k C D ⋙ e.functor) ≅ T := φ
  exact (h0.comp_isEquivalence e.functor).of_natIso
    ((Functor.currying.counitIso.app (DeligneSum.box k C D ⋙ e.functor)).symm ≪≫
      Functor.uncurry.mapIso φ')

/-- In a Deligne–Kelly product of semisimple categories the product of two simple objects is
simple. -/
theorem simple_obj (hT : IsDeligneKellyProduct k T) {x : C} {y : D} (hx : Simple x)
    (hy : Simple y) : Simple ((T.obj x).obj y) := by
  have h := isDeligneProduct hT
  obtain ⟨a, ⟨ea⟩⟩ := TensorCat.SimpleClass.exists_nonempty_iso_out x hx
  obtain ⟨b, ⟨eb⟩⟩ := TensorCat.SimpleClass.exists_nonempty_iso_out y hy
  have := IsLocallyFinite.hasKernels k C
  have := IsLocallyFinite.hasKernels k D
  have hC : ∀ (a : TensorCat.SimpleClass C) (f : a.out ⟶ a.out), ∃ c : k, f = c • 𝟙 a.out :=
    fun a f => IsLocallyFinite.exists_eq_smul_id_of_simple k a.out inferInstance f
  have hD : ∀ (a : TensorCat.SimpleClass D) (f : a.out ⟶ a.out), ∃ c : k, f = c • 𝟙 a.out :=
    fun a f => IsLocallyFinite.exists_eq_smul_id_of_simple k a.out inferInstance f
  have := Semisimple.simple_of_forall_decomposition
    (h.homOrthogonal TensorCat.SimpleClass.homOrthogonal_out
      TensorCat.SimpleClass.homOrthogonal_out)
    (fun p => h.exists_eq_smul_id (hC p.1) (hD p.2))
    (fun Z => h.nonempty_decomposition TensorCat.SimpleClass.homOrthogonal_out
      TensorCat.SimpleClass.homOrthogonal_out hC hD (nonempty_decomposition_out k)
      (nonempty_decomposition_out k) Z)
    (a, b) (h.id_ne_zero (id_nonzero _) (id_nonzero _))
  exact Simple.of_iso ((Functor.uncurry.obj T).mapIso (ea.prod eb))

/-- The simple objects of a Deligne–Kelly product of semisimple categories are, up to isomorphism,
the products of simple objects of the two factors. -/
theorem simple_iff (hT : IsDeligneKellyProduct k T) (z : P) :
    Simple z ↔ ∃ (x : C) (y : D), Simple x ∧ Simple y ∧ Nonempty (z ≅ (T.obj x).obj y) := by
  refine ⟨fun hz => ?_, fun ⟨x, y, hx, hy, ⟨e⟩⟩ => ?_⟩
  · have h := isDeligneProduct hT
    have := IsLocallyFinite.hasKernels k C
    have := IsLocallyFinite.hasKernels k D
    obtain ⟨Z⟩ := h.nonempty_decomposition TensorCat.SimpleClass.homOrthogonal_out
      TensorCat.SimpleClass.homOrthogonal_out
      (fun a f => IsLocallyFinite.exists_eq_smul_id_of_simple k a.out inferInstance f)
      (fun a f => IsLocallyFinite.exists_eq_smul_id_of_simple k a.out inferInstance f)
      (nonempty_decomposition_out k) (nonempty_decomposition_out k) z
    obtain ⟨j, hj⟩ : ∃ j, Z.π j ≫ Z.ι j ≠ 0 := by
      by_contra! hcon
      exact id_nonzero z (by rw [← Z.total]; exact Finset.sum_eq_zero fun j _ => hcon j)
    have : Simple ((Functor.uncurry.obj T).obj ((Z.idx j).1.out, (Z.idx j).2.out)) :=
      simple_obj hT inferInstance inferInstance
    have hι : Z.ι j ≠ 0 := fun h0 => hj (by rw [h0, comp_zero])
    have := (FurtherTheorems.CentreMonoidality.isLocallyFinite_and_isSemisimple h).1
    have := IsLocallyFinite.hasKernels k P
    have := isIso_of_hom_simple hι
    exact ⟨_, _, inferInstance, inferInstance, ⟨(asIso (Z.ι j)).symm⟩⟩
  · have := simple_obj hT hx hy
    exact Simple.of_iso e

/-- Products of simple objects are isomorphic only when the factors are. -/
theorem nonempty_iso_iff (hT : IsDeligneKellyProduct k T) {x x' : C} {y y' : D} (hx : Simple x)
    (hx' : Simple x') (hy : Simple y) (hy' : Simple y') :
    Nonempty ((T.obj x).obj y ≅ (T.obj x').obj y') ↔ Nonempty (x ≅ x') ∧ Nonempty (y ≅ y') := by
  refine ⟨fun ⟨e⟩ => ?_, fun ⟨⟨e⟩, ⟨e'⟩⟩ => ⟨(Functor.uncurry.obj T).mapIso (e.prod e')⟩⟩
  obtain ⟨ε, -⟩ := (isDeligneProduct hT).exists_homEquiv x x' y y'
  have := simple_obj hT hx hy
  have hn : ¬ Subsingleton ((x ⟶ x') ⊗[k] (y ⟶ y')) := fun hs =>
    id_nonzero ((T.obj x).obj y) (by
      rw [← e.hom_inv_id, show e.hom = 0 from ε.symm.injective (Subsingleton.elim _ _), zero_comp])
  have hC : ∃ f : x ⟶ x', f ≠ 0 := by
    by_contra! hcon
    exact hn (subsingleton_tensorProduct_of_subsingleton (.inl (subsingleton_of_forall_eq 0 hcon)))
  have hD : ∃ g : y ⟶ y', g ≠ 0 := by
    by_contra! hcon
    exact hn (subsingleton_tensorProduct_of_subsingleton (.inr (subsingleton_of_forall_eq 0 hcon)))
  obtain ⟨f, hf⟩ := hC
  obtain ⟨g, hg⟩ := hD
  have := IsLocallyFinite.hasKernels k C
  have := IsLocallyFinite.hasKernels k D
  have := isIso_of_hom_simple hf
  have := isIso_of_hom_simple hg
  exact ⟨⟨asIso f⟩, ⟨asIso g⟩⟩

end Semisimple

/-- A Deligne–Kelly product of finite semisimple categories is finite semisimple. -/
theorem isFiniteAbelian_and_isSemisimple [IsFiniteAbelian k C] [IsSemisimple C]
    [IsFiniteAbelian k D] [IsSemisimple D] (hT : IsDeligneKellyProduct k T) :
    IsFiniteAbelian k P ∧ IsSemisimple P :=
  ⟨FurtherTheorems.CentreMonoidality.isFiniteAbelian_of_isDeligneProduct (isDeligneProduct hT),
    (FurtherTheorems.CentreMonoidality.isLocallyFinite_and_isSemisimple (isDeligneProduct hT)).2⟩

end Product

end Supplements.CatC
