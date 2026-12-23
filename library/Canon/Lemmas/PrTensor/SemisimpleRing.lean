/-
Modules over a semisimple ring as coproducts of simple modules.
-/
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.SimpleModule.Basic
import Canon.Lemmas.PrTensor.CompactProjective

/-!
# Modules over a semisimple ring

Over a semisimple ring every module is a coproduct of simple modules, and finitely many simple
modules contain an isomorphic copy of each simple module; conversely a ring that is a coproduct
of simple modules over itself is semisimple. A commutative ring is a simple module over itself
exactly when it is a field. The product of two fields is semisimple and not a field; the dual
numbers over a field are not semisimple.
-/

universe u

namespace PrTensorLemmas

open CategoryTheory CategoryTheory.Limits

/-- Over a semisimple ring every module is a coproduct of a small family of simple modules. -/
theorem exists_cofan_simple_of_isSemisimpleRing (R : Type u) [Ring R] [IsSemisimpleRing R]
    (M : ModuleCat.{u} R) :
    ∃ (ι : Type u) (S : ι → ModuleCat.{u} R) (c : Cofan S),
      (∀ i, Simple (S i)) ∧ Nonempty (IsColimit c) ∧ Nonempty (M ≅ c.pt) := by
  classical
  obtain ⟨s, e, -, hs⟩ := IsSemisimpleModule.exists_linearEquiv_dfinsupp R M
  refine ⟨s, fun m => ModuleCat.of R m.1, ModuleCat.coproductCocone _, fun m => ?_,
    ⟨ModuleCat.coproductCoconeIsColimit _⟩, ⟨e.toModuleIso⟩⟩
  have := hs m
  exact simple_of_isSimpleModule

/-- A semisimple ring has finitely many simple modules up to isomorphism. -/
theorem exists_fin_simple_of_isSemisimpleRing (R : Type u) [Ring R] [IsSemisimpleRing R] :
    ∃ (n : ℕ) (S : Fin n → ModuleCat.{u} R),
      (∀ i, Simple (S i)) ∧ ∀ X : ModuleCat.{u} R, Simple X → ∃ i, Nonempty (X ≅ S i) := by
  classical
  obtain ⟨n, S, e, hS⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp R R
  refine ⟨n, fun i => ModuleCat.of R (S i), fun i => ?_, fun X hX => ?_⟩
  · have := hS i
    exact simple_of_isSimpleModule
  have : IsSimpleModule R X := simple_iff_isSimpleModule.1 hX
  have : Nontrivial X := IsSimpleModule.nontrivial R X
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  let g : (Π₀ i : Fin n, S i) →ₗ[R] X := LinearMap.toSpanSingleton R X x ∘ₗ e.symm.toLinearMap
  have hg : g ≠ 0 := by
    intro h
    apply hx
    have := congrArg (fun f => f (e 1)) h
    simpa [g] using this
  by_contra hcon
  push Not at hcon
  apply hg
  refine DFinsupp.lhom_ext' (fun i => ?_)
  by_contra hne
  have := hS i
  exact (hcon i).false (LinearEquiv.ofBijective _ (LinearMap.bijective_of_ne_zero hne)).symm.toModuleIso

/-- A ring that, as a module over itself, is a coproduct of simple modules is semisimple. -/
theorem isSemisimpleRing_of_exists_cofan_simple (R : Type u) [Ring R]
    (h : ∃ (ι : Type u) (S : ι → ModuleCat.{u} R) (c : Cofan S),
      (∀ i, Simple (S i)) ∧ Nonempty (IsColimit c) ∧ Nonempty (ModuleCat.of R R ≅ c.pt)) :
    IsSemisimpleRing R := by
  obtain ⟨ι, S, c, hS, ⟨hc⟩, ⟨e⟩⟩ := h
  have h1 : IsSemisimpleModule R c.pt := by
    refine isSemisimpleModule_of_isSemisimpleModule_submodule'
      (p := fun j : Discrete ι => LinearMap.range (c.ι.app j).hom) (fun j => ?_)
      (iSup_range_ι_eq_top c hc)
    have : IsSimpleModule R ((Discrete.functor S).obj j) :=
      simple_iff_isSimpleModule.1 (hS j.as)
    exact IsSemisimpleModule.range _
  exact IsSemisimpleModule.congr e.toLinearEquiv

/-- A commutative ring is a simple module over itself exactly when it is a field. -/
theorem simple_regular_iff_isField (R : Type u) [CommRing R] :
    Simple (ModuleCat.of R R) ↔ IsField R := by
  rw [simple_iff_isSimpleModule', isSimpleModule_self_iff_isUnit]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨exists_pair_ne R, mul_comm, fun ha => (h2 _ ha).exists_right_inv⟩
  · intro h
    refine ⟨⟨h.exists_pair_ne⟩, fun x hx => ?_⟩
    obtain ⟨b, hb⟩ := h.mul_inv_cancel hx
    exact IsUnit.of_mul_eq_one b hb

/-- The product of two fields is a semisimple ring. -/
theorem isSemisimpleRing_prod (k : Type u) [Field k] : IsSemisimpleRing (k × k) := inferInstance

/-- The product of two fields is not a field. -/
theorem not_isField_prod (k : Type u) [Field k] : ¬ IsField (k × k) := by
  intro h
  obtain ⟨b, hb⟩ := h.mul_inv_cancel (a := ((1 : k), (0 : k))) (by simp)
  have := congrArg Prod.snd hb
  simp at this

/-- The dual numbers over a field are not a semisimple ring. -/
theorem not_isSemisimpleRing_dualNumber (k : Type u) [Field k] :
    ¬ IsSemisimpleRing (DualNumber k) := by
  intro h
  have hrad := IsSemisimpleModule.annihilator_isRadical (M := DualNumber k) (DualNumber k)
  have hbot : Module.annihilator (DualNumber k) (DualNumber k) = ⊥ := by
    ext a
    simp only [Module.mem_annihilator, Ideal.mem_bot]
    exact ⟨fun h => by simpa using h 1, fun h => by simp [h]⟩
  rw [hbot] at hrad
  have h0 : (DualNumber.eps : DualNumber k) = 0 := by
    have : (DualNumber.eps : DualNumber k) ∈ (⊥ : Ideal (DualNumber k)) :=
      hrad ⟨2, by simp [pow_two]⟩
    simpa using this
  have h1 := congrArg TrivSqZeroExt.snd h0
  simp at h1

end PrTensorLemmas
