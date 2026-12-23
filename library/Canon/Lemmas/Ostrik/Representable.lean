import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.TensorCat.InternalHom
import Canon.TensorCat.ModuleCategory
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Representable functors on a finite semisimple category, and internal Homs

Let `k` be an algebraically closed field and `C` a finite semisimple `k`-linear abelian
category. For an additive `k`-linear functor `F` from `C` to a `k`-linear category `M` with
finite-dimensional spaces of morphisms and an object `n` of `M`, the functor `X ↦ Hom(F X, n)`
is representable: a representing object is the direct sum, over the classes `a` of simple
objects of `C`, of `dim Hom(F a, n)` copies of the representative of `a`. For the functor
`X ↦ X ⊙ₗ m` of an action of a multifusion category this gives the internal Homs.

* `TensorCat.exists_simpleClass_decomposition`: every object of a semisimple locally finite
  category is a direct sum of finitely many representatives of classes of simple objects, stated
  with injections and projections.
* `TensorCat.exists_bijective_of_isSemisimple`: the representing object of `X ↦ Hom(F X, n)`.
* `TensorCat.nonempty_internalHom`: a locally finite category with a bilinear action of a
  multifusion category has all internal Homs.
-/

universe w v u v' u'

open CategoryTheory CategoryTheory.Limits

namespace TensorCat

section Decomposition

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Every object of a semisimple locally finite category is a direct sum of finitely many
chosen representatives of classes of simple objects: there are injections and projections whose
composites sum to the identity. -/
theorem exists_simpleClass_decomposition (k : Type w) [Field k] [Linear k C]
    [IsLocallyFinite k C] [IsSemisimple C] (X : C) :
    ∃ (m : ℕ) (a : Fin m → SimpleClass C) (ι : ∀ i, (a i).out ⟶ X) (π : ∀ i, X ⟶ (a i).out),
      ∑ i, π i ≫ ι i = 𝟙 X := by
  obtain ⟨m, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k X
  choose a ha using fun i => SimpleClass.exists_nonempty_iso_out (S i) (hS i)
  let φ : ∀ i, S i ≅ (a i).out := fun i => (ha i).some
  refine ⟨m, a, fun i => (φ i).inv ≫ b.ι i ≫ e.inv, fun i => e.hom ≫ b.π i ≫ (φ i).hom, ?_⟩
  have h : ∀ i, (e.hom ≫ b.π i ≫ (φ i).hom) ≫ (φ i).inv ≫ b.ι i ≫ e.inv =
      e.hom ≫ (b.π i ≫ b.ι i) ≫ e.inv := by
    intro i
    simp
  simp only [h]
  rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, IsBilimit.total hb]
  simp

end Decomposition

section Representable

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [IsFiniteAbelian k C] [IsSemisimple C]
  {M : Type u'} [Category.{v'} M] [Preadditive M] [Linear k M]
  [∀ x y : M, Module.Finite k (x ⟶ y)]
  (F : C ⥤ M) [F.Additive] [F.Linear k]

include k

/-- The functor `X ↦ Hom(F X, n)` on a finite semisimple linear category is representable:
there are an object `R` and bijections from `Hom(X, R)` to `Hom(F X, n)`, natural in `X`. -/
theorem exists_bijective_of_isSemisimple (n : M) :
    ∃ (R : C) (ψ : ∀ X : C, (X ⟶ R) → (F.obj X ⟶ n)),
      (∀ X, Function.Bijective (ψ X)) ∧
        ∀ (X' X : C) (f : X' ⟶ X) (g : X ⟶ R), ψ X' (f ≫ g) = F.map f ≫ ψ X g := by
  classical
  have : HasFiniteBiproducts C := IsLocallyFinite.hasFiniteBiproducts k C
  have : HasKernels C := IsLocallyFinite.hasKernels k C
  have : ∀ X Y : C, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  let d : SimpleClass C → ℕ := fun a => Module.finrank k (F.obj a.out ⟶ n)
  let b : ∀ a : SimpleClass C, Module.Basis (Fin (d a)) k (F.obj a.out ⟶ n) :=
    fun a => Module.finBasis k _
  let J : Type u := Σ a : SimpleClass C, Fin (d a)
  let _ : Fintype J := inferInstanceAs (Fintype (Σ a : SimpleClass C, Fin (d a)))
  let S : J → C := fun j => j.1.out
  let ψ : ∀ X : C, (X ⟶ ⨁ S) →ₗ[k] (F.obj X ⟶ n) := fun X =>
    { toFun := fun g => ∑ j : J, F.map (g ≫ biproduct.π S j) ≫ b j.1 j.2
      map_add' := fun g g' => by
        simp only [Preadditive.add_comp, F.map_add, Finset.sum_add_distrib]
      map_smul' := fun r g => by
        simp only [Linear.smul_comp, F.map_smul, RingHom.id_apply, Finset.smul_sum] }
  have hnat : ∀ (X' X : C) (f : X' ⟶ X) (g : X ⟶ ⨁ S), ψ X' (f ≫ g) = F.map f ≫ ψ X g := by
    intro X' X f g
    simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, Category.assoc, F.map_comp,
      Preadditive.comp_sum]
  -- the value on an injection of the direct sum
  have hι : ∀ j₀ : J, ψ (S j₀) (biproduct.ι S j₀) = b j₀.1 j₀.2 := by
    intro j₀
    simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single j₀]
    · rw [biproduct.ι_π_self, F.map_id, Category.id_comp]
    · intro j _ hj
      rw [biproduct.ι_π_ne S (Ne.symm hj), F.map_zero, zero_comp]
    · intro h
      exact absurd (Finset.mem_univ _) h
  -- a morphism from a representative is a combination of injections
  have hrep : ∀ (a : SimpleClass C) (g : a.out ⟶ ⨁ S),
      ∃ c : Fin (d a) → k, g = ∑ i, c i • biproduct.ι S ⟨a, i⟩ := by
    intro a g
    have hc : ∀ i : Fin (d a), ∃ c : k, c • 𝟙 a.out = g ≫ biproduct.π S ⟨a, i⟩ :=
      fun i => endomorphism_simple_eq_smul_id k (g ≫ biproduct.π S ⟨a, i⟩ : a.out ⟶ a.out)
    choose c hc using hc
    refine ⟨c, ?_⟩
    have h0 : ∀ j : J, j.1 ≠ a → g ≫ biproduct.π S j = 0 := by
      intro j hj
      by_contra h
      have : IsIso (g ≫ biproduct.π S j) := isIso_of_hom_simple h
      exact hj (SimpleClass.eq_of_nonempty_out_iso ⟨(asIso (g ≫ biproduct.π S j)).symm⟩)
    have htot : ∑ j : J, biproduct.π S j ≫ biproduct.ι S j = 𝟙 (⨁ S) := by
      refine biproduct.hom_ext _ _ fun j' => ?_
      rw [Preadditive.sum_comp, Category.id_comp, Finset.sum_eq_single j']
      · rw [Category.assoc, biproduct.ι_π_self, Category.comp_id]
      · intro j _ hj
        rw [Category.assoc, biproduct.ι_π_ne S hj, comp_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    calc g = g ≫ ∑ j : J, biproduct.π S j ≫ biproduct.ι S j := by
          rw [htot, Category.comp_id]
      _ = ∑ j : J, (g ≫ biproduct.π S j) ≫ biproduct.ι S j := by
          rw [Preadditive.comp_sum]
          simp only [Category.assoc]
      _ = ∑ a' : SimpleClass C, ∑ i : Fin (d a'),
            (g ≫ biproduct.π S ⟨a', i⟩) ≫ biproduct.ι S ⟨a', i⟩ :=
          Fintype.sum_sigma _
      _ = ∑ i : Fin (d a), (g ≫ biproduct.π S ⟨a, i⟩) ≫ biproduct.ι S ⟨a, i⟩ := by
          rw [Finset.sum_eq_single a]
          · intro a' _ ha'
            refine Finset.sum_eq_zero fun i _ => ?_
            rw [h0 ⟨a', i⟩ ha', zero_comp]
          · intro h
            exact absurd (Finset.mem_univ _) h
      _ = ∑ i, c i • biproduct.ι S ⟨a, i⟩ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← hc i, Linear.smul_comp]
          exact congrArg _ (Category.id_comp _)
  -- bijectivity on the representatives
  have hbij : ∀ a : SimpleClass C, Function.Bijective (ψ a.out) := by
    intro a
    have hval : ∀ c : Fin (d a) → k,
        ψ a.out (∑ i, c i • biproduct.ι S ⟨a, i⟩) = ∑ i, c i • b a i := by
      intro c
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
      exact congrArg _ (hι ⟨a, i⟩)
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro g hg
      obtain ⟨c, rfl⟩ := hrep a g
      rw [hval] at hg
      have hc := Fintype.linearIndependent_iff.1 (b a).linearIndependent c hg
      simp [hc]
    · intro h
      refine ⟨∑ i, (b a).repr h i • biproduct.ι S ⟨a, i⟩, ?_⟩
      rw [hval]
      exact (b a).sum_repr h
  refine ⟨⨁ S, fun X => ψ X, fun X => ?_, hnat⟩
  change Function.Bijective (ψ X)
  obtain ⟨m, a, ι, π, hsum⟩ := exists_simpleClass_decomposition k X
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro g hg
    have h1 : ∀ i, ι i ≫ g = 0 := by
      intro i
      apply (hbij (a i)).1
      rw [hnat, hg, comp_zero, map_zero]
    calc g = (∑ i, π i ≫ ι i) ≫ g := by rw [hsum, Category.id_comp]
      _ = 0 := by
          rw [Preadditive.sum_comp]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [Category.assoc, h1 i, comp_zero]
  · intro h
    choose g hg using fun i => (hbij (a i)).2 (F.map (ι i) ≫ h)
    refine ⟨∑ i, π i ≫ g i, ?_⟩
    rw [map_sum]
    calc ∑ i, ψ X (π i ≫ g i) = ∑ i, F.map (π i ≫ ι i) ≫ h := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hnat, hg i, F.map_comp, Category.assoc]
      _ = h := by
          rw [← Preadditive.sum_comp, ← F.map_sum, hsum, F.map_id, Category.id_comp]

end Representable

section InternalHom

open MonoidalCategory MonoidalLeftAction

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsMultifusion k C]
  {M : Type u'} [Category.{v'} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [ActionLinear k C M] [IsLocallyFinite k M]

include k in
/-- A locally finite `k`-linear category on which a multifusion category over an algebraically
closed field `k` acts bilinearly has an internal Hom from `m` to `n` for all objects `m` and
`n`. Of local finiteness only the finite dimension of the spaces of morphisms is used. -/
theorem nonempty_internalHom (m n : M) : Nonempty (InternalHom C m n) := by
  have : ∀ x y : M, Module.Finite k (x ⟶ y) := IsLocallyFinite.finite_hom
  have : (actionRight C m).Additive := ⟨fun {_ _ f g} => by
    change (f + g) ⊵ₗ m = f ⊵ₗ m + g ⊵ₗ m
    exact ActionLinear.add_actionHomLeft (k := k) f g m⟩
  have : (actionRight C m).Linear k := ⟨fun {_ _} f r => by
    change (r • f) ⊵ₗ m = r • f ⊵ₗ m
    exact ActionLinear.smul_actionHomLeft r f m⟩
  obtain ⟨R, ψ, hψ, hnat⟩ := exists_bijective_of_isSemisimple k (actionRight C m) n
  let ψ' : ∀ Z : C, (Z ⟶ R) → (Z ⊙ₗ m ⟶ n) := ψ
  have hψ' : ∀ Z : C, Function.Bijective (ψ' Z) := hψ
  have hnat' : ∀ (Z Z' : C) (f : Z ⟶ Z') (g : Z' ⟶ R), ψ' Z (f ≫ g) = f ⊵ₗ m ≫ ψ' Z' g := hnat
  refine ⟨⟨R, fun Z => (Equiv.ofBijective (ψ' Z) (hψ' Z)).symm, fun {Z Z'} f g => ?_⟩⟩
  apply (Equiv.ofBijective (ψ' Z) (hψ' Z)).injective
  rw [Equiv.apply_symm_apply, Equiv.ofBijective_apply, hnat']
  exact congrArg _ ((Equiv.ofBijective (ψ' Z') (hψ' Z')).apply_symm_apply g).symm

end InternalHom

end TensorCat
