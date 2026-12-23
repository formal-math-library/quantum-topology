/-
Finitely presentable objects of module categories, and modules as filtered colimits of
their finitely generated submodules.
-/
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.CategoryTheory.Presentable.Limits
import Mathlib.CategoryTheory.Presentable.Retracts
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Jacobson.Semiprimary

/-!
# Compact objects of module categories

Facts in Mathlib's terms only, over an arbitrary ring, used by the tests of
`Canon.PrTensor.IndCompletion`.

* `isFinitelyPresentable_of_finitePresentation`: a finitely presented module is a finitely
  presentable (compact) object of the category of modules.
* `isColimitFGSubCocone`: a module is the colimit of the filtered diagram of its finitely
  generated submodules.
* `moduleFinite_of_isFinitelyPresentable`: a compact object of the category of modules is a
  finitely generated module.
* `isFinitelyPresentable_iff_finite`: over a Noetherian ring the compact objects are exactly
  the finitely generated modules.
* `isSemisimpleRing_of_regular`, `exists_mul_mul_eq_of_regular`: an Artinian ring whose
  regular module has only von Neumann regular endomorphisms is semisimple.
* `moduleCat_smul_hom_apply`: the scalars of a field act on morphisms of modules over an
  algebra through the algebra.
-/

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace PrTensorLemmas

attribute [local instance] Cardinal.fact_isRegular_aleph0

section Presentable

variable (R : Type u) [Ring R]

/-- Morphisms out of the ring, as a module over itself, are the elements of the target. -/
noncomputable def coyonedaRegularIso :
    coyoneda.obj (op (ModuleCat.of R R)) ≅ forget (ModuleCat.{u} R) :=
  NatIso.ofComponents
    (fun M => Equiv.toIso
      { toFun := fun f => f.hom (1 : R)
        invFun := fun m => ModuleCat.ofHom (LinearMap.toSpanSingleton R M m)
        left_inv := fun f => by
          apply ModuleCat.hom_ext
          apply LinearMap.ext_ring
          simp
        right_inv := fun m => by simp })
    (fun f => by
      ext g
      rfl)

/-- The ring, as a module over itself, is a finitely presentable object. -/
theorem isFinitelyPresentable_regular : IsFinitelyPresentable.{u} (ModuleCat.of R R) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimits]
  constructor
  intro J _ _
  exact preservesColimitsOfShape_of_natIso (coyonedaRegularIso R).symm

/-- A free module of finite rank is a finitely presentable object. -/
theorem isFinitelyPresentable_pi (n : ℕ) :
    IsFinitelyPresentable.{u} (ModuleCat.of R (Fin n → R)) := by
  have h : IsFinitelyPresentable.{u} (⨁ fun _ : Fin n => ModuleCat.of R R) := by
    have hk (j : Discrete (Fin n)) : IsCardinalPresentable
        ((Discrete.functor fun _ : Fin n => ModuleCat.of R R).obj j) Cardinal.aleph0.{u} :=
      isFinitelyPresentable_regular R
    exact isCardinalPresentable_of_isColimit _
      (biproduct.isColimit fun _ : Fin n => ModuleCat.of R R) Cardinal.aleph0.{u}
      ((hasCardinalLT_aleph0_iff _).2 inferInstance)
  exact isCardinalPresentable_of_iso (ModuleCat.biproductIsoPi fun _ : Fin n => ModuleCat.of R R)
    Cardinal.aleph0.{u}

/-- A finitely presented module is a finitely presentable object of the category of
modules: it is the cokernel of a morphism between free modules of finite rank. -/
theorem isFinitelyPresentable_of_finitePresentation (V : ModuleCat.{u} R)
    [Module.FinitePresentation R V] : IsFinitelyPresentable.{u} V := by
  obtain ⟨n, K, e, hK⟩ := Module.FinitePresentation.exists_fin R V
  obtain ⟨m, g, hg⟩ := K.fg_iff_exists_fin_linearMap.mp hK
  let f : ModuleCat.of R (Fin m → R) ⟶ ModuleCat.of R (Fin n → R) := ModuleCat.ofHom g
  have hobj (j : WalkingParallelPair) :
      IsCardinalPresentable ((parallelPair f 0).obj j) Cardinal.aleph0.{u} := by
    cases j
    · exact isFinitelyPresentable_pi R m
    · exact isFinitelyPresentable_pi R n
  have hpt : IsFinitelyPresentable.{u}
      (ModuleCat.of R ((Fin n → R) ⧸ LinearMap.range f.hom)) :=
    isCardinalPresentable_of_isColimit _ (ModuleCat.cokernelIsColimit f) Cardinal.aleph0.{u}
      ((hasCardinalLT_aleph0_iff _).2 inferInstance)
  have hrange : LinearMap.range f.hom = K := hg
  exact isCardinalPresentable_of_iso
    ((Submodule.quotEquivOfEq _ _ hrange).trans e.symm).toModuleIso Cardinal.aleph0.{u}

end Presentable

section FGSub

variable {R : Type u} [Ring R] (V : ModuleCat.{u} R)

/-- The finitely generated submodules of a module, ordered by inclusion. -/
abbrev FGSub : Type u := {W : Submodule R V // W.FG}

instance : Nonempty (FGSub V) := ⟨⟨⊥, Submodule.fg_bot⟩⟩

instance : IsDirected (FGSub V) (· ≤ ·) :=
  ⟨fun W₁ W₂ => ⟨⟨W₁.1 ⊔ W₂.1, W₁.2.sup W₂.2⟩, le_sup_left (a := W₁.1),
    le_sup_right (b := W₂.1)⟩⟩

instance (W : FGSub V) : Module.Finite R W.1 := Module.Finite.iff_fg.2 W.2

/-- The diagram of the finitely generated submodules of a module and their inclusions. -/
noncomputable def fgSubFunctor : FGSub V ⥤ FGModuleCat.{u} R where
  obj W := FGModuleCat.of R W.1
  map f := FGModuleCat.ofHom (Submodule.inclusion (leOfHom f))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The cocone under the diagram of finitely generated submodules, with vertex the module
and with the inclusions as legs. -/
noncomputable def fgSubCocone :
    Cocone (fgSubFunctor V ⋙ forget₂ (FGModuleCat.{u} R) (ModuleCat.{u} R)) where
  pt := V
  ι := { app := fun W => ModuleCat.ofHom W.1.subtype
         naturality := fun _ _ _ => rfl }

/-- The span of one element, as a finitely generated submodule. -/
def fgSpan (v : V) : FGSub V := ⟨Submodule.span R {v}, Submodule.fg_span_singleton v⟩

/-- A leg of a cocone under the diagram of finitely generated submodules, as a linear
map. -/
noncomputable def coconeLeg
    (s : Cocone (fgSubFunctor V ⋙ forget₂ (FGModuleCat.{u} R) (ModuleCat.{u} R)))
    (W : FGSub V) : W.1 →ₗ[R] s.pt :=
  (s.ι.app W).hom

/-- The value of a cocone leg at an element does not depend on the finitely generated
submodule that contains the element. -/
theorem coconeLeg_fgSpan
    (s : Cocone (fgSubFunctor V ⋙ forget₂ (FGModuleCat.{u} R) (ModuleCat.{u} R)))
    (W : FGSub V) (w : V) (hw : w ∈ W.1) :
    coconeLeg V s (fgSpan V w) ⟨w, Submodule.mem_span_singleton_self w⟩ =
      coconeLeg V s W ⟨w, hw⟩ := by
  have hle : fgSpan V w ≤ W := (Submodule.span_singleton_le_iff_mem w W.1).2 hw
  have h := s.w (homOfLE hle)
  unfold coconeLeg
  rw [← h]
  rfl

/-- A module is the colimit of the filtered diagram of its finitely generated
submodules. -/
noncomputable def isColimitFGSubCocone : IsColimit (fgSubCocone V) where
  desc s := ModuleCat.ofHom
    { toFun := fun v => coconeLeg V s (fgSpan V v) ⟨v, Submodule.mem_span_singleton_self v⟩
      map_add' := fun v w => by
        let W : FGSub V := ⟨Submodule.span R {v, w}, Submodule.fg_span (Set.toFinite _)⟩
        have hv : v ∈ W.1 := Submodule.subset_span (by simp)
        have hw : w ∈ W.1 := Submodule.subset_span (by simp)
        rw [coconeLeg_fgSpan V s W (v + w) (W.1.add_mem hv hw), coconeLeg_fgSpan V s W v hv,
          coconeLeg_fgSpan V s W w hw]
        exact (coconeLeg V s W).map_add ⟨v, hv⟩ ⟨w, hw⟩
      map_smul' := fun r v => by
        have hv : v ∈ (fgSpan V v).1 := Submodule.mem_span_singleton_self v
        rw [coconeLeg_fgSpan V s (fgSpan V v) (r • v) ((fgSpan V v).1.smul_mem r hv)]
        exact (coconeLeg V s (fgSpan V v)).map_smul r ⟨v, hv⟩ }
  fac s W := by
    apply ModuleCat.hom_ext
    ext ⟨w, hw⟩
    exact coconeLeg_fgSpan V s W w hw
  uniq s m hm := by
    apply ModuleCat.hom_ext
    ext v
    have h := congrArg (fun f => f.hom ⟨v, Submodule.mem_span_singleton_self v⟩)
      (hm (fgSpan V v))
    exact h

/-- A finitely presentable object of the category of modules is a finitely generated
module: its identity factors through a finitely generated submodule. -/
theorem moduleFinite_of_isFinitelyPresentable (h : IsFinitelyPresentable.{u} V) :
    Module.Finite R V := by
  obtain ⟨W, p, hp⟩ := IsFinitelyPresentable.exists_hom_of_isColimit
    (isColimitFGSubCocone V) (𝟙 V)
  have hsurj : Function.Surjective W.1.subtype := fun v =>
    ⟨p.hom v, congrArg (fun f => f.hom v) hp⟩
  exact Module.Finite.of_surjective W.1.subtype hsurj

/-- Over a Noetherian ring the finitely presentable objects of the category of modules are
exactly the finitely generated modules. -/
theorem isFinitelyPresentable_iff_finite [IsNoetherianRing R] :
    IsFinitelyPresentable.{u} V ↔ Module.Finite R V :=
  ⟨moduleFinite_of_isFinitelyPresentable V, fun _ =>
    have := Module.finitePresentation_of_finite R V
    isFinitelyPresentable_of_finitePresentation R V⟩

end FGSub

section Regular

/-- An Artinian ring in which every element `a` has some `b` with `a * b * a = a` (a von
Neumann regular ring) is semisimple: its Jacobson radical is nilpotent, and an element
`x = x * b * x` of the radical equals `x * (b * x) ^ n` for every `n`. -/
theorem isSemisimpleRing_of_regular (A : Type u) [Ring A] [IsArtinianRing A]
    (h : ∀ a : A, ∃ b : A, a * b * a = a) : IsSemisimpleRing A := by
  rw [IsArtinianRing.isSemisimpleRing_iff_jacobson]
  obtain ⟨n, hn⟩ := IsSemiprimaryRing.isNilpotent (R := A)
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  obtain ⟨b, hb⟩ := h x
  have hpow : ∀ m : ℕ, x * (b * x) ^ m = x := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← mul_assoc, ih, ← mul_assoc, hb]
  have hmem : (b * x) ^ n ∈ Ring.jacobson A ^ n :=
    Ideal.pow_mem_pow (Ideal.mul_mem_left _ b hx) n
  rw [hn] at hmem
  have h0 : (b * x) ^ n = 0 := hmem
  rw [← hpow n, h0, mul_zero]

/-- Right multiplication by an element, as an endomorphism of the ring as a left module over
itself. -/
noncomputable def regularRightMul (A : Type u) [Ring A] (a : A) :
    ModuleCat.of A A ⟶ ModuleCat.of A A :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton A A a)

/-- If every endomorphism `f` of the ring as a module over itself has some `g` with
`f ≫ g ≫ f = f`, then every element `a` has some `b` with `a * b * a = a`. -/
theorem exists_mul_mul_eq_of_regular (A : Type u) [Ring A]
    (h : ∀ f : ModuleCat.of A A ⟶ ModuleCat.of A A, ∃ g : ModuleCat.of A A ⟶ ModuleCat.of A A,
      f ≫ g ≫ f = f) (a : A) : ∃ b : A, a * b * a = a := by
  obtain ⟨g, hg⟩ := h (regularRightMul A a)
  refine ⟨g.hom (1 : A), ?_⟩
  have h1 := congrArg (fun f => f.hom (1 : A)) hg
  simp only [regularRightMul, ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
    LinearMap.toSpanSingleton_apply, one_smul] at h1
  have h2 : g.hom a = a * g.hom (1 : A) := by
    have := g.hom.map_smul a (1 : A)
    rwa [smul_eq_mul, mul_one, smul_eq_mul] at this
  rw [h2, smul_eq_mul] at h1
  exact h1

/-- On morphisms of modules over an algebra `A` over a field `k`, the scalars of `k` act
through the algebra. -/
theorem moduleCat_smul_hom_apply (k : Type u) [Field k] (A : Type u) [Ring A] [Algebra k A]
    {M N : ModuleCat.{u} A} (c : k) (f : M ⟶ N) (x : M) :
    (c • f).hom x = algebraMap k A c • f.hom x := by
  have h := @algebraMap_smul k _ A _ _ N _ _ (ModuleCat.moduleOfAlgebraModule N)
    (ModuleCat.isScalarTower_of_algebra_moduleCat N) c (f.hom x)
  rw [h]
  rfl

end Regular

end PrTensorLemmas
