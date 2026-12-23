import Canon.BraidRep.Basic
import Canon.Lemmas.Semisimple.GenusCount
import Canon.Lemmas.TensorCat.ClassFusion
import Canon.Lemmas.TensorCat.FusionRules
import Canon.Lemmas.TensorCat.FusionSystem
import Canon.Lemmas.TensorCat.HasFusionRules

/-!
# The dimensions of the state spaces, from the fusion rules

Let `C` be a fusion category over a field `k` and let the objects `L i` realise the fusion rules
`N` in `C`, with scalar endomorphisms. The state space of genus `g` is the space of morphisms
from the unit object to the `g`-th tensor power of `H = ⨁ V ⊗ V*`, the sum running over the
classes of simple objects. Its dimension is a number computed by the rules alone: the
multiplicity of the label `0` in the `g`-th power of the class `∑ i, i * dual i`, where `dual i`
is a label whose product with `i` contains the label `0`
(`ReshetikhinTuraev.finrank_unit_hom_tensorPow_eq_classPowLeft`).

The proof carries the count of `Canon.Lemmas.Semisimple.GenusCount`, made on the classes of
simple objects, to the labels (`ModularData.classPowLeft_comp_equiv`).

This file is a lemma library. It lies beneath
`Canon.ReshetikhinTuraev.StateSpace`: the object `H` and the space of
morphisms are written out here, as that module defines them.
-/

universe w v u t

namespace ModularData

variable {I : Type*} {J : Type*} [Fintype I] [Fintype J] (σ : I ≃ J) {N : I → I → I → ℕ}
  {N' : J → J → J → ℕ}

/-- The product of multiplicity functions is carried along a bijection of the labels that
respects the structure constants. -/
theorem classMul_comp_equiv (hN : ∀ x y z, N' (σ x) (σ y) (σ z) = N x y z) (m m' : J → ℕ) :
    classMul N' m m' ∘ σ = classMul N (m ∘ σ) (m' ∘ σ) := by
  funext z
  simp only [Function.comp_apply, classMul]
  rw [← σ.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← σ.sum_comp]
  exact Finset.sum_congr rfl fun y _ => by rw [hN]

/-- The class `∑ i, i * dual i` is carried along a bijection of the labels that respects the
structure constants and the dualities. -/
theorem handleClass_comp_equiv (hN : ∀ x y z, N' (σ x) (σ y) (σ z) = N x y z) {dual : I → I}
    {dual' : J → J} (hdual : ∀ x, dual' (σ x) = σ (dual x)) :
    handleClass N' dual' ∘ σ = handleClass N dual := by
  funext z
  simp only [Function.comp_apply, handleClass]
  rw [← σ.sum_comp]
  exact Finset.sum_congr rfl fun x _ => by rw [hdual, hN]

/-- The powers of a multiplicity function are carried along a bijection of the labels that
respects the structure constants. -/
theorem classPowLeft_comp_equiv [DecidableEq I] [DecidableEq J]
    (hN : ∀ x y z, N' (σ x) (σ y) (σ z) = N x y z) (one : I) (h : J → ℕ) (g : ℕ) :
    classPowLeft N' (σ one) h g ∘ σ = classPowLeft N one (h ∘ σ) g := by
  induction g with
  | zero =>
    funext z
    simp only [Function.comp_apply, classPowLeft, Pi.single_apply, σ.apply_eq_iff_eq]
  | succ g ih => rw [classPowLeft, classPowLeft, classMul_comp_equiv σ hN, ih]

end ModularData

namespace ReshetikhinTuraev

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat Module

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [HasFiniteBiproducts C] [Finite (SimpleClass C)]
  [IsFusion k C] {ι : Type t} [Fintype ι] [DecidableEq ι] [Zero ι] {N : ι → ι → ι → ℕ}
  {L : ι → C}

/-- The dimensions of the state spaces are computed by the fusion rules. Let the objects `L i`
realise the fusion rules `N` in a fusion category, let their endomorphisms be scalars, and let
`dual` be a map of the labels such that the label `0` occurs in the product of `i` and
`dual i`. Then the dimension of the space of morphisms from the unit object to the `g`-th tensor
power of `H = ⨁ V ⊗ V*`, the state space of genus `g`, is the multiplicity of the label `0` in
the `g`-th power of the class `∑ i, i * dual i`. -/
theorem finrank_unit_hom_tensorPow_eq_classPowLeft (h : RealisesFusionRules k N L)
    (hsplit : ∀ i (f : L i ⟶ L i), ∃ c : k, f = c • 𝟙 (L i)) (dual : ι → ι)
    (hdual : ∀ i, N i (dual i) 0 ≠ 0) (g : ℕ) :
    finrank k (𝟙_ C ⟶ BraidRep.tensorPow (⨁ fun a : SimpleClass C => a.out ⊗ (a.out)ᘁ) g) =
      ModularData.classPowLeft N 0 (ModularData.handleClass N dual) g 0 := by
  classical
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  have := Fintype.ofFinite (SimpleClass C)
  let _ : ∀ a : SimpleClass C, HasLeftDual a.out := fun a =>
    { leftDual := (IsMultitensor.exists_leftDual k a.out).choose
      exact := (IsMultitensor.exists_leftDual k a.out).choose_spec.some }
  have hs : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X := fun X _ f => by
    obtain ⟨i, ⟨e⟩⟩ := h.exists_iso X
    obtain ⟨c, hc⟩ := hsplit i (e.inv ≫ f ≫ e.hom)
    refine ⟨c, ?_⟩
    have h1 : f = e.hom ≫ (e.inv ≫ f ≫ e.hom) ≫ e.inv := by simp
    rw [h1, hc, Linear.smul_comp, Linear.comp_smul, Category.id_comp, e.hom_inv_id]
  have h0 : h.simpleClassEquiv 0 = SimpleClass.unit k C := h.toSimpleClass_zero
  obtain ⟨e1⟩ : Nonempty ((h.simpleClassEquiv 0).out ≅ 𝟙_ C) :=
    h0 ▸ SimpleClass.nonempty_unit_out_iso (C := C) k
  have hN : ∀ x y z, Semisimple.fusionRank k (fun a : SimpleClass C => a.out)
      (h.simpleClassEquiv x) (h.simpleClassEquiv y) (h.simpleClassEquiv z) = N x y z :=
    fun x y z => h.fusionCoeff_out_toSimpleClass x y z
  have hd : ∀ x, SimpleClass.dual k (h.simpleClassEquiv x) = h.simpleClassEquiv (dual x) :=
    fun x => by
      by_contra hne
      have h2 := SimpleClass.fusionCoeff_unit_of_split k hs (h.simpleClassEquiv x)
        (h.simpleClassEquiv (dual x))
      rw [if_neg (Ne.symm hne), ← h0] at h2
      exact hdual x ((h.fusionCoeff_out_toSimpleClass x (dual x) 0).symm.trans h2)
  have key := congrFun (Semisimple.finrank_hom_pow_eq_classPowLeft (k := k)
    (V := fun a : SimpleClass C => a.out) (finrank_hom_eq_sum_simpleClass k hs)
    (SimpleClass.finrank_hom_out k hs) e1.symm
    (H := ⨁ fun a : SimpleClass C => a.out ⊗ (a.out)ᘁ)
    (P := BraidRep.tensorPow (⨁ fun a : SimpleClass C => a.out ⊗ (a.out)ᘁ)) (Iso.refl _)
    (fun g => Iso.refl _) g)
    (h.simpleClassEquiv 0)
  have hH := Semisimple.finrank_hom_handle_eq_handleClass (k := k)
    (V := fun a : SimpleClass C => a.out) (dual := SimpleClass.dual k)
    (W := fun a : SimpleClass C => (a.outᘁ : C))
    fun b => (SimpleClass.nonempty_dual_out_iso k b (b.outᘁ : C)).some.symm
  rw [show (fun j : SimpleClass C =>
    finrank k (j.out ⟶ ⨁ fun a : SimpleClass C => a.out ⊗ (a.out)ᘁ)) = _ from hH] at key
  have h3 := congrFun (ModularData.classPowLeft_comp_equiv h.simpleClassEquiv hN 0
    (ModularData.handleClass (Semisimple.fusionRank k fun a : SimpleClass C => a.out)
      (SimpleClass.dual k)) g) 0
  rw [ModularData.handleClass_comp_equiv h.simpleClassEquiv hN hd] at h3
  exact ((Linear.homCongr k e1 (Iso.refl _)).finrank_eq.symm.trans key).trans h3

end ReshetikhinTuraev
