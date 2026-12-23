/-
Families of pairwise non-isomorphic simple generators of linear categories.
-/
import Canon.Lemmas.DelignePseudomonoid.Extension
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Simple generators

A simple family generates a linear category, has no nonzero morphisms between two different
members and only the scalars on each member.  Then the morphisms into the value `F a` of a linear
functor are the sum over the members `G i` of the tensor products of the morphisms `G i ⟶ a` and
the morphisms into `F (G i)`: the colours of a word in a linear category may be summed when two
pieces are glued.

## Main definitions

* `ShortProofs.TuraevViroExtended.Pieces.IsSimpleFamily`: the families.

## Main results

* `IsSimpleFamily.bijective_toModule`: the decomposition of the morphisms into a value.
* `IsSimpleFamily.pure`: pure tensors of two simple families form one.
-/

open CategoryTheory
open scoped TensorProduct DirectSum CategoryTheory.Prod

universe w v v' u u' t t'

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

section Linear

variable (k : Type w) [Field k] {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E]
  {J : Type t}

/-- The family generates, different members have no nonzero morphisms between them, and the
endomorphisms of each member are the scalars. -/
structure IsSimpleFamily (G : J → E) : Prop where
  generates : GeneratesSummands G
  eq_zero : ∀ {i j : J}, i ≠ j → ∀ f : G i ⟶ G j, f = 0
  bijective_smul : ∀ i, Function.Bijective fun r : k => r • 𝟙 (G i)

variable {k} {G : J → E} {E' : Type u'} [Category.{v'} E'] [Preadditive E'] [Linear k E']

namespace IsSimpleFamily

/-- An endomorphism of a member is a scalar. -/
theorem exists_eq_smul (hG : IsSimpleFamily k G) {i : J} (f : G i ⟶ G i) :
    ∃ r : k, f = r • 𝟙 (G i) :=
  ((hG.bijective_smul i).2 f).imp fun _ h => h.symm

/-- **Decomposition.**  A rule that tensors morphisms out of a member with morphisms into its
value, and composes, identifies the sum over the members with the morphisms into the value. -/
theorem bijective_toModule [DecidableEq J] (hG : IsSimpleFamily k G) (F : E ⥤ E') [F.Additive]
    [F.Linear k] {W : E'} {a : E}
    (B : ∀ i, (G i ⟶ a) →ₗ[k] (W ⟶ F.obj (G i)) →ₗ[k] (W ⟶ F.obj a))
    (hB : ∀ i v w, B i v w = w ≫ F.map v) :
    Function.Bijective (DirectSum.toModule k J (W ⟶ F.obj a) fun i =>
      TensorProduct.lift (B i)) := by
  obtain ⟨n, j, p, s, hps⟩ := hG.generates a
  set R := DirectSum.toModule k J (W ⟶ F.obj a) fun i => TensorProduct.lift (B i) with hR
  let ι := fun i => DirectSum.lof k J (fun i => (G i ⟶ a) ⊗[k] (W ⟶ F.obj (G i))) i
  let L : (W ⟶ F.obj a) →ₗ[k] ⨁ i, (G i ⟶ a) ⊗[k] (W ⟶ F.obj (G i)) :=
    ∑ l, ι (j l) ∘ₗ TensorProduct.mk k _ _ (s l) ∘ₗ Linear.rightComp k W (F.map (p l))
  have key : ∀ {i i' : J} (φ : G i ⟶ G i') (u : G i' ⟶ a) (w : W ⟶ F.obj (G i)),
      ι i' (u ⊗ₜ[k] (w ≫ F.map φ)) = ι i ((φ ≫ u) ⊗ₜ[k] w) := by
    intro i i' φ u w
    by_cases h : i = i'
    · subst h
      obtain ⟨r, rfl⟩ := hG.exists_eq_smul φ
      rw [F.map_smul, F.map_id, Linear.comp_smul, Category.comp_id, Linear.smul_comp,
        Category.id_comp, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    · simp [hG.eq_zero h φ]
  have h₁ : L ∘ₗ R = LinearMap.id := by
    refine DirectSum.linearMap_ext k fun i => TensorProduct.ext' fun v w => ?_
    simp only [hR, LinearMap.comp_apply, DirectSum.toModule_lof, TensorProduct.lift.tmul, hB,
      LinearMap.id_apply, L, LinearMap.sum_apply, Linear.rightComp_apply, TensorProduct.mk_apply,
      Category.assoc, ← F.map_comp, key, ← map_sum]
    rw [← TensorProduct.sum_tmul]
    simp only [← Preadditive.comp_sum, hps, Category.comp_id, ι]
  have h₂ : R ∘ₗ L = LinearMap.id := by
    refine LinearMap.ext fun y => ?_
    simp only [hR, L, ι, LinearMap.comp_apply, LinearMap.sum_apply, map_sum,
      DirectSum.toModule_lof, TensorProduct.mk_apply, TensorProduct.lift.tmul, hB,
      Linear.rightComp_apply, LinearMap.id_apply, Category.assoc, ← F.map_comp]
    rw [← Preadditive.comp_sum, ← F.map_sum, hps, F.map_id, Category.comp_id]
  exact Function.bijective_iff_has_inverse.2
    ⟨L, fun x => LinearMap.congr_fun h₁ x, fun y => LinearMap.congr_fun h₂ y⟩

end IsSimpleFamily

end Linear

section Deligne

variable {k : Type w} [Field k] (V : FinSemisimpleLinCat.DeligneSymMonBicat.{w, v, u} k)

/-- The generator of the unit category is a simple family. -/
theorem isSimpleFamily_unitObj : IsSimpleFamily k fun _ : PUnit.{t + 1} => V.unitObj where
  generates Z := by
    obtain ⟨n, _, p, s, h⟩ := V.generates_unitObj Z
    exact ⟨n, fun _ => PUnit.unit, p, s, h⟩
  eq_zero h := absurd rfl h
  bijective_smul _ := V.unitObj_scalar

variable {V} {C D : FinSemisimpleLinCat.{w, v, u} k} {J : Type t} {J' : Type t'} {G : J → C}
  {H : J' → D}

/-- The pure tensors of two simple families form a simple family. -/
theorem IsSimpleFamily.pure (hG : IsSimpleFamily k G) (hH : IsSimpleFamily k H) :
    IsSimpleFamily k fun p : J × J' => V.box.pure (G p.1) (H p.2) where
  generates := V.box.generates_pure_of hG.generates hH.generates
  eq_zero {p q} hpq f := by
    obtain ⟨e, he⟩ := (V.box.isDeligneProduct C D).exists_homEquiv (G p.1) (G q.1) (H p.2) (H q.2)
    obtain ⟨t, rfl⟩ := e.surjective f
    induction t using TensorProduct.induction_on with
    | zero => exact map_zero e
    | tmul f g =>
      by_cases h : p.1 = q.1
      · rw [hH.eq_zero (fun h' => hpq (Prod.ext h h')) g, TensorProduct.tmul_zero, map_zero]
      · rw [hG.eq_zero h f, TensorProduct.zero_tmul, map_zero]
    | add s t hs ht => rw [map_add, hs, ht, add_zero]
  bijective_smul p := by
    obtain ⟨e, he⟩ := (V.box.isDeligneProduct C D).exists_homEquiv (G p.1) (G p.1) (H p.2) (H p.2)
    let e₁ := LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ (𝟙 (G p.1)))
      (hG.bijective_smul p.1)
    let e₂ := LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ (𝟙 (H p.2)))
      (hH.bijective_smul p.2)
    let f := (TensorProduct.lid k k).symm ≪≫ₗ TensorProduct.congr e₁ e₂ ≪≫ₗ e
    refine (congrArg Function.Bijective (funext fun r => ?_)).mp f.bijective
    simp only [f, LinearEquiv.trans_apply, TensorProduct.lid_symm_apply, TensorProduct.congr_tmul]
    change e (((1 : k) • 𝟙 (G p.1)) ⊗ₜ[k] (r • 𝟙 (H p.2))) = _
    rw [one_smul, TensorProduct.tmul_smul, map_smul, he]
    exact congrArg (r • ·) (V.box.pureHom_id _ _)

end Deligne

end ShortProofs.TuraevViroExtended.Pieces

end
