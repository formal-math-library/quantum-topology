/-
The open Hopf link and traces on ideals: the symmetry that determines the modified dimensions,
the left partial trace as a right partial trace, and a criterion for ambidextrous objects.
-/
import Canon.Lemmas.ModifiedTrace.Ideal
import Canon.Lemmas.ModifiedTrace.TwistedDuality

/-!
# The open Hopf link, left partial traces and ambidextrous objects

For objects `V`, `W` of a ribbon category the open Hopf link is the endomorphism of `V` obtained
from the double braiding of `V ⊗ W` by closing the factor `W`: the right partial trace
`tr_r^W (c_{W,V} ∘ c_{V,W})`.

A trace on an ideal takes the same value on the two open Hopf links of two objects of the ideal
(`ModifiedTrace.IsRightTrace.apply_rightPartialTrace_monodromy_comm`), so that the modified
dimensions `d(V) = t_V (id_V)` satisfy `S'(W, V) d(V) = S'(V, W) d(W)` when the open Hopf links
are the scalars `S'` (`ModifiedTrace.IsRightTrace.mul_apply_id_eq`).

The left partial trace of `f : W ⊗ V ⟶ W ⊗ V'` is the right partial trace of the conjugate of
`f` by the braiding.  Hence an object `J` such that the braiding of `J` with itself commutes with
every endomorphism of `J ⊗ J` is ambidextrous.

* `ModifiedTrace.rightPartialTrace_braiding_conj`: `tr_r^W (β ≫ f ≫ β⁻¹) = tr_l^W (f)`.
* `ModifiedTrace.isAmbidextrous_of_braiding_comm`: a simple `J` is ambidextrous when `c_{J,J}`
  is central in the endomorphisms of `J ⊗ J`.
-/

universe w v u

namespace ModifiedTrace

open CategoryTheory MonoidalCategory

section HopfLink

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- A trace on an ideal takes the same value on the two open Hopf links of two objects `V`, `W`
of the ideal: `t_V (tr_r^W (c_{W,V} ∘ c_{V,W})) = t_W (tr_r^V (c_{V,W} ∘ c_{W,V}))`. -/
theorem IsRightTrace.apply_rightPartialTrace_monodromy_comm {θ : 𝟭 C ≅ 𝟭 C} {I : ObjectProperty C}
    {t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} (ht : IsRightTrace θ I t)
    (V W : I.FullSubcategory) :
    t V (rightPartialTrace θ W.obj ((β_ V.obj W.obj).hom ≫ (β_ W.obj V.obj).hom)) =
      t W (rightPartialTrace θ V.obj ((β_ W.obj V.obj).hom ≫ (β_ V.obj W.obj).hom)) := by
  have h₁ : I (V.obj ⊗ W.obj) := (ht.2.1.2 V.obj W.obj V.property).1
  have h₂ : I (W.obj ⊗ V.obj) := (ht.2.1.2 W.obj V.obj W.property).1
  rw [← ht.2.2.2 V W.obj h₁, ← ht.2.2.2 W V.obj h₂]
  exact ht.2.2.1 ⟨_, h₁⟩ ⟨_, h₂⟩ (β_ V.obj W.obj).hom (β_ W.obj V.obj).hom

/-- The modified dimensions of two objects of an ideal with a trace whose open Hopf links are
scalars `a` (the link of `W` around `V`) and `b` (the link of `V` around `W`) satisfy
`a d(V) = b d(W)`. -/
theorem IsRightTrace.mul_apply_id_eq {θ : 𝟭 C ≅ 𝟭 C} {I : ObjectProperty C}
    {t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} (ht : IsRightTrace θ I t)
    (V W : I.FullSubcategory) {a b : k}
    (ha : rightPartialTrace θ W.obj ((β_ V.obj W.obj).hom ≫ (β_ W.obj V.obj).hom) =
      a • 𝟙 V.obj)
    (hb : rightPartialTrace θ V.obj ((β_ W.obj V.obj).hom ≫ (β_ V.obj W.obj).hom) =
      b • 𝟙 W.obj) :
    a * t V (𝟙 V.obj) = b * t W (𝟙 W.obj) := by
  have h := ht.apply_rightPartialTrace_monodromy_comm V W
  rw [ha, hb, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
  exact h

end HopfLink

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- The right partial trace of the conjugate of `f : W ⊗ V ⟶ W ⊗ V'` by the braiding is the
left partial trace of `f`. -/
theorem rightPartialTrace_braiding_conj (θ : 𝟭 C ≅ 𝟭 C) (W : C) {V V' : C}
    (f : W ⊗ V ⟶ W ⊗ V') :
    rightPartialTrace θ W ((β_ V W).hom ≫ f ≫ (β_ V' W).inv) = leftPartialTrace θ W f :=
  (Pivotal.leftClosure_eq_rightPartialTrace_braiding W Wᘁ (θ.app W) f).symm

/-- A simple object `J` of a ribbon category such that the braiding of `J` with itself commutes
with every endomorphism of `J ⊗ J` is ambidextrous. -/
theorem isAmbidextrous_of_braiding_comm {k : Type w} [CommRing k] [Preadditive C] [Linear k C]
    (θ : 𝟭 C ≅ 𝟭 C) (hθ : TensorCat.IsRibbon θ) (J : C) (hJ : IsSimple k J)
    (h : ∀ f : J ⊗ J ⟶ J ⊗ J, (β_ J J).hom ≫ f = f ≫ (β_ J J).hom) : IsAmbidextrous k θ J := by
  refine ⟨hθ, hJ, fun f => ?_⟩
  rw [← rightPartialTrace_braiding_conj, ← Category.assoc, h f, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

end Braided

end ModifiedTrace
