/-
Finitely many braidings on a fusion category.
-/
import Canon.Lemmas.DrinfeldCenter.FPdimCatSq

/-!
# A fusion category has finitely many braidings

Let `C` be a fusion category over an algebraically closed field `k` of characteristic zero.

* `TensorCat.braidedCategory_eq_of_braiding_eq`: a braiding of a monoidal category is determined
  by its isomorphisms `X ⊗ Y ≅ Y ⊗ X`.
* `TensorCat.DrinfeldCenter.ofBraiding`: the object `(X, c_{X,-})` of the Drinfeld centre given
  by an object `X` and a braiding `c`.
* `TensorCat.braiding_eq_of_ofBraiding_iso`: if `X` is a non-zero object with scalar
  endomorphisms and the objects `(X, c_{X,-})` and `(X, c'_{X,-})` of the centre are isomorphic,
  then `c_{X,U} = c'_{X,U}` for every `U`.
* `TensorCat.braiding_eq_of_decomposition`: two braidings that agree on the pairs `(S, U)`, `S`
  in a family of objects, agree on `(X, U)` for every finite direct sum `X` of members of the
  family.
* `TensorCat.DrinfeldCenter.simple_of_simple_forget`: an object of the centre over a simple
  object is simple.
* `TensorCat.DrinfeldCenter.natCard_simpleClass_le`: the centre has at most `FPdim(C)²` classes
  of simple objects.
* `TensorCat.finite_braidedCategory_and_card_le`: `C` has at most `⌊FPdim(C)²⌋ ^ rank C`
  braidings: a braiding `c` is determined by the function that sends a class `a` of simple
  objects of `C` to the class of `(a.out, c_{a.out,-})` in the centre.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple

universe w v u

namespace TensorCat

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Two braidings of a monoidal category with the same isomorphisms `X ⊗ Y ≅ Y ⊗ X` are
equal. -/
theorem braidedCategory_eq_of_braiding_eq {b₁ b₂ : BraidedCategory C}
    (h : ∀ X Y : C, b₁.braiding X Y = b₂.braiding X Y) : b₁ = b₂ := by
  cases b₁
  cases b₂
  congr
  funext X Y
  exact h X Y

/-- The object of the Drinfeld centre given by an object `X` and a braiding `b` of the
category: `X` with the half-braiding `b_{X,-}`.  It is Mathlib's `Center.ofBraidedObj X` for
the braiding `b`. -/
def DrinfeldCenter.ofBraiding (b : BraidedCategory C) (X : C) : DrinfeldCenter C :=
  DrinfeldCenter.mk X (@Center.ofBraidedObj C _ _ b X).2

end Monoidal

section Linear

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Let `X` be a non-zero object whose endomorphisms are scalars.  If two braidings give
isomorphic objects of the Drinfeld centre over `X`, they agree on the pairs `(X, U)`: an
isomorphism between them is a non-zero multiple of the identity of `X`, and it intertwines the
two half-braidings. -/
theorem braiding_eq_of_ofBraiding_iso {b₁ b₂ : BraidedCategory C} {X : C} (hX : 𝟙 X ≠ 0)
    (hsc : ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X)
    (e : DrinfeldCenter.ofBraiding b₁ X ≅ DrinfeldCenter.ofBraiding b₂ X) (U : C) :
    b₁.braiding X U = b₂.braiding X U := by
  let f : X ⟶ X := (DrinfeldCenter.forget C).map e.hom
  let g : X ⟶ X := (DrinfeldCenter.forget C).map e.inv
  have hfg : f ≫ g = 𝟙 X := by
    change (DrinfeldCenter.forget C).map e.hom ≫ (DrinfeldCenter.forget C).map e.inv = _
    rw [← Functor.map_comp, e.hom_inv_id]
    rfl
  obtain ⟨c, hc⟩ := hsc f
  have hc0 : c ≠ 0 := by
    rintro rfl
    apply hX
    rw [← hfg, hc, zero_smul, zero_comp]
  have h : f ▷ U ≫ (b₂.braiding X U).hom = (b₁.braiding X U).hom ≫ U ◁ f :=
    DrinfeldCenter.halfBraiding_comm e.hom U
  rw [hc, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id] at h
  ext
  exact (smul_right_injective _ hc0 h).symm

/-- Let `X` be a finite direct sum of members of a family `S` of objects.  Two braidings that
agree on the pairs `(S i, U)` agree on the pairs `(X, U)`: the braiding is natural in its first
argument, and the identity of `X` is a sum of morphisms that factor through members of the
family. -/
theorem braiding_eq_of_decomposition {b₁ b₂ : BraidedCategory C} {ι : Type*} {S : ι → C}
    {X : C} (D : Decomposition S X)
    (h : ∀ (i : ι) (U : C), b₁.braiding (S i) U = b₂.braiding (S i) U) (U : C) :
    b₁.braiding X U = b₂.braiding X U := by
  have key : ∀ b : BraidedCategory C, (b.braiding X U).hom =
      ∑ j, D.π j ▷ U ≫ (b.braiding (S (D.idx j)) U).hom ≫ U ◁ D.ι j := by
    intro b
    have h1 : ∀ j, D.π j ▷ U ≫ (b.braiding (S (D.idx j)) U).hom ≫ U ◁ D.ι j =
        (D.π j ≫ D.ι j) ▷ U ≫ (b.braiding X U).hom := fun j => by
      rw [← b.braiding_naturality_left (D.ι j) U, comp_whiskerRight, Category.assoc]
    simp_rw [h1]
    rw [← Preadditive.sum_comp]
    have h2 : ∑ j, (D.π j ≫ D.ι j) ▷ U = (∑ j, D.π j ≫ D.ι j) ▷ U :=
      (map_sum ((tensoringRight C).obj U).mapAddHom _ _).symm
    rw [h2, D.total, id_whiskerRight, Category.id_comp]
  ext
  rw [key b₁, key b₂]
  exact Finset.sum_congr rfl fun j _ => by rw [h]

end Linear

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsFusion k C]

include k in
/-- An object of the Drinfeld centre of a fusion category, over an algebraically closed field
of characteristic zero, that lies over a simple object is simple: the forgetful functor is
exact, faithful and reflects isomorphisms. -/
theorem DrinfeldCenter.simple_of_simple_forget (Z : DrinfeldCenter C)
    (hZ : Simple ((DrinfeldCenter.forget C).obj Z)) : Simple Z := by
  have hfus : IsFusion k (DrinfeldCenter C) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  let _ := IsLocallyFinite.toAbelian k C
  have := preservesFiniteLimits_of_isSemisimple k (DrinfeldCenter.forget C)
  refine ⟨fun {Y} f hf => ?_⟩
  have hm : Mono ((DrinfeldCenter.forget C).map f) := (DrinfeldCenter.forget C).map_mono f
  have key := Simple.mono_isIso_iff_nonzero ((DrinfeldCenter.forget C).map f)
  constructor
  · intro hiso h0
    have : IsIso ((DrinfeldCenter.forget C).map f) := (DrinfeldCenter.forget C).map_isIso f
    exact key.mp this (by rw [h0, Functor.map_zero])
  · intro hne
    have : IsIso ((DrinfeldCenter.forget C).map f) := key.mpr fun h0 =>
      hne (DrinfeldCenter.hom_ext (h0.trans (Functor.map_zero _ _ _).symm))
    exact isIso_of_reflects_iso f (DrinfeldCenter.forget C)

/-- The Drinfeld centre of a fusion category `C`, over an algebraically closed field of
characteristic zero, has at most `FPdim(C)²` classes of simple objects: every simple object has
Frobenius–Perron dimension at least `1`, and the Frobenius–Perron dimension of the centre is
`FPdim(C)²`. -/
theorem DrinfeldCenter.natCard_simpleClass_le :
    Nat.card (SimpleClass (DrinfeldCenter C)) ≤ ⌊FPdimCat k C ^ 2⌋₊ := by
  have hfus : IsFusion k (DrinfeldCenter C) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  refine Nat.le_floor ?_
  rw [← DrinfeldCenter.FPdimCat_eq_sq k]
  exact GrothendieckRing.natCard_simpleClass_le_finsum_sq k

end Fusion

section Main

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] (C : Type u) [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C]

/-- **A fusion category has finitely many braidings.**  Let `C` be a fusion category over an
algebraically closed field of characteristic zero.  The monoidal category `C` has finitely
many braidings, at most `⌊FPdim(C)²⌋ ^ rank C` of them: a braiding `c` is determined by the
classes in the Drinfeld centre of the objects `(X, c_{X,-})`, `X` running through
representatives of the simple objects of `C`, and the centre has at most `FPdim(C)²` classes of
simple objects. -/
theorem finite_braidedCategory_and_card_le :
    Finite (BraidedCategory C) ∧
      Nat.card (BraidedCategory C) ≤ ⌊FPdimCat k C ^ 2⌋₊ ^ rank C := by
  have hmp : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
  have hml : MonoidalLinear k C := IsMultitensor.monoidalLinear
  have hfus : IsFusion k (DrinfeldCenter C) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  have hfinC : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have hfinZ : Finite (SimpleClass (DrinfeldCenter C)) :=
    SimpleClass.finite_of_isFiniteAbelian k _
  have hsimple : ∀ (b : BraidedCategory C) (a : SimpleClass C),
      Simple (DrinfeldCenter.ofBraiding b a.out) := fun b a =>
    DrinfeldCenter.simple_of_simple_forget k _ (inferInstanceAs (Simple a.out))
  let Φ : BraidedCategory C → SimpleClass C → SimpleClass (DrinfeldCenter C) := fun b a =>
    @SimpleClass.mk _ _ _ (DrinfeldCenter.ofBraiding b a.out) (hsimple b a)
  have hΦ : Function.Injective Φ := by
    intro b₁ b₂ h
    have hiso : ∀ a : SimpleClass C, Nonempty
        (DrinfeldCenter.ofBraiding b₁ a.out ≅ DrinfeldCenter.ofBraiding b₂ a.out) := fun a =>
      (@SimpleClass.mk_eq_mk_iff _ _ _ _ _ (hsimple b₁ a) (hsimple b₂ a)).mp (congrFun h a)
    refine braidedCategory_eq_of_braiding_eq fun X Y => ?_
    obtain ⟨D⟩ := nonempty_decomposition_out k X
    refine braiding_eq_of_decomposition D (fun a U => ?_) Y
    obtain ⟨e⟩ := hiso a
    exact braiding_eq_of_ofBraiding_iso k (SimpleClass.id_out_ne_zero a)
      (fun f => exists_eq_smul_id_of_surjective_algebraMap
        (IsLocallyFinite.bijective_algebraMap_end k a.out).2 f) e U
  have hfin : Finite (BraidedCategory C) := Finite.of_injective Φ hΦ
  refine ⟨hfin, ?_⟩
  calc Nat.card (BraidedCategory C)
      ≤ Nat.card (SimpleClass C → SimpleClass (DrinfeldCenter C)) :=
        Nat.card_le_card_of_injective Φ hΦ
    _ = Nat.card (SimpleClass (DrinfeldCenter C)) ^ Nat.card (SimpleClass C) := Nat.card_fun
    _ ≤ ⌊FPdimCat k C ^ 2⌋₊ ^ rank C :=
        Nat.pow_le_pow_left (DrinfeldCenter.natCard_simpleClass_le k) _

end Main

end TensorCat
