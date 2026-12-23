import Canon.Lemmas.Published5.StringNet.StackLaws
import Canon.Lemmas.TensorCat.LocallyFinite

/-!
# String nets on the annulus as single graphs

With direct sums of colours every string net on the annulus is the class of one graph, with one
strand around the annulus and one vertex.

## Main results

* `Published5.StringNet.exists_tube_mk`: the cut nets.
* `Published5.StringNet.surjective_mk`: the string nets on the annulus.
-/

open CategoryTheory MonoidalCategory Limits Set TensorCat
open BordismPresentation.StringNets FurtherTheorems.AnnularNets

universe w v u

namespace Published5.StringNet

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- Every morphism of the tube category is the class of one cut net. -/
theorem exists_tube_mk [HasBinaryBiproducts C] {V W : C} (x : Tube.Hom k V W) :
    ∃ (X : C) (f : X ⊗ V ⟶ W ⊗ X), Tube.mk k X f = x := by
  induction x using Tube.Hom.induction_on with
  | zero => exact ⟨𝟙_ C, 0, map_zero _⟩
  | mk X f => exact ⟨X, f, rfl⟩
  | add x y hx hy =>
    obtain ⟨X, f, rfl⟩ := hx
    obtain ⟨Y, g, rfl⟩ := hy
    refine ⟨X ⊞ Y, biprod.fst ▷ V ≫ f ≫ W ◁ biprod.inl + biprod.snd ▷ V ≫ g ≫ W ◁ biprod.inr, ?_⟩
    rw [map_add, Tube.mk_slide, Tube.mk_slide, Category.assoc, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, biprod.inl_fst,
      biprod.inr_snd, MonoidalCategory.whiskerLeft_id, MonoidalCategory.whiskerLeft_id,
      Category.comp_id, Category.comp_id]

variable [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]

/-- **Every string net on the annulus is the class of one graph.** -/
theorem surjective_mk [IsFusion k C] (V W : CircleValue C) :
    Function.Surjective (SpaceWithLegs.mk k : AnnulusGraph V W → AnnulusSpace k V W) := fun x => by
  have := IsLocallyFinite.hasFiniteBiproducts (k := k) (C := C)
  have := hasBinaryBiproducts_of_finite_biproducts C
  have hC := isUnitCentral_of_isFusion k C
  obtain ⟨δ, -, hV, hW, -⟩ := exists_common_angle V W V V
  obtain ⟨X, f, hf⟩ := exists_tube_mk k (toTube k hC (annulusEquiv k hV hW x))
  obtain ⟨β, hβ⟩ := exists_isBase (V := V.shift δ hV) (W := W.shift δ hW)
  obtain ⟨N, H, -⟩ := exists_isCut_isCut k hC (a₁ := β / 5) (b₁ := β / 5 * 2) (a₂ := β / 5 * 3)
    (b₂ := β / 5 * 4) (by linarith [hβ.pos]) (by linarith [hβ.pos]) (by linarith [hβ.pos])
    (by linarith [hβ.pos]) (by linarith [hβ.pos]) hβ ((cutHom k X X _ _).symm f)
  have hN := H.toTube_eq k hC (by linarith [hβ.pos]) (by linarith [hβ.pos, hβ.lt_one])
    (hβ.of_lt (by linarith [hβ.pos]) (by linarith [hβ.pos]))
  rw [LinearEquiv.apply_symm_apply, hf] at hN
  refine ⟨(netEquiv δ hV hW).symm N, (annulusEquiv k hV hW).injective ?_⟩
  rw [annulusEquiv_mk, Equiv.apply_symm_apply]
  exact (toTube_bijective k hC).1 hN

end Published5.StringNet
