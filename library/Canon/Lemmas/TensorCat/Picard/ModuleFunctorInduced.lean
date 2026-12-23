/-
The functor that module functors induce on products is a module functor.
-/
import Canon.Lemmas.TensorCat.Picard.ModuleFunctors
import Canon.Lemmas.TensorCat.Picard.ProductTransport

/-!
# Induced functors are module functors

* `TensorCat.SemisimpleModuleCat.isModuleFunctor_of_isInduced`: the functor that module functors
  induce on products of module categories is a module functor.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

namespace SemisimpleModuleCat

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier]
  {M N P M' N' P' : SemisimpleModuleCat k C}
  {c : FinBimodCat.Composite M.toBimod N.toBimod P.toBimod}
  {c' : FinBimodCat.Composite M'.toBimod N'.toBimod P'.toBimod}
  {F : M.toBimod ⟶ M'.toBimod} {G : N.toBimod ⟶ N'.toBimod} {H : P.toBimod ⟶ P'.toBimod}

/-- `m ⊠ -` is right linear for an object `m` of the module category. -/
local instance (c : FinBimodCat.Composite M.toBimod N.toBimod P.toBimod) (m : M.carrier) :
    (c.functor.functor.obj m).RightLinear C.carrier :=
  c.rightLinear m

/-- In a product the right lineator is the inverse balancing, then the left one. -/
theorem δᵣ_product (hc : IsModuleComposite c) (m : M.carrier) (x : C.carrier) (n : N.carrier) :
    δᵣ (c.functor.functor.obj m) (n : N.toBimod.carrier) x =
      (balIso c.pre m x n).inv ≫ (linIso c.pre x m n).hom :=
  hc m x n

/-- A morphism that fits the comparison as a right lineator is the left lineator. -/
theorem eq_δₗ_of_comparison (m : M.carrier) (n : N.carrier) (x : C.carrier)
    (r : (underlying H).obj (x ⊙ₗ ((pureFunctor c.pre).obj m).obj n) ⟶
      x ⊙ₗ (underlying H).obj (((pureFunctor c.pre).obj m).obj n))
    (eR : (underlying H).obj (((pureFunctor c.pre).obj m).obj (x ⊙ₗ n)) ≅
      ((pureFunctor c'.pre).obj ((underlying F).obj m)).obj ((underlying G).obj (x ⊙ₗ n)))
    (eL : (underlying H).obj (((pureFunctor c.pre).obj (x ⊙ₗ m)).obj n) ≅
      ((pureFunctor c'.pre).obj ((underlying F).obj (x ⊙ₗ m))).obj ((underlying G).obj n))
    (e : (underlying H).obj (((pureFunctor c.pre).obj m).obj n) ≅
      ((pureFunctor c'.pre).obj ((underlying F).obj m)).obj ((underlying G).obj n))
    (h₄ : (underlying H).map ((balIso c.pre m x n).inv ≫ (linIso c.pre x m n).hom) ≫ r ≫ x ⊴ₗ e.hom =
      eR.hom ≫ ((pureFunctor c'.pre).obj ((underlying F).obj m)).map (δₗ (underlying G) x n) ≫
        (balIso c'.pre ((underlying F).obj m) x ((underlying G).obj n)).inv ≫
          (linIso c'.pre x ((underlying F).obj m) ((underlying G).obj n)).hom)
    (h₂ : (underlying H).map (balIso c.pre m x n).hom ≫ eR.hom ≫
        ((pureFunctor c'.pre).obj ((underlying F).obj m)).map (δₗ (underlying G) x n) =
      eL.hom ≫ ((pureFunctor c'.pre).map (δₗ (underlying F) x m)).app ((underlying G).obj n) ≫
        (balIso c'.pre ((underlying F).obj m) x ((underlying G).obj n)).hom)
    (h₃ : (underlying H).map (linIso c.pre x m n).hom ≫
        δₗ (underlying H) x (((pureFunctor c.pre).obj m).obj n) ≫ x ⊴ₗ e.hom =
      eL.hom ≫ ((pureFunctor c'.pre).map (δₗ (underlying F) x m)).app ((underlying G).obj n) ≫
        (linIso c'.pre x ((underlying F).obj m) ((underlying G).obj n)).hom) :
    r = δₗ (underlying H) x (((pureFunctor c.pre).obj m).obj n) := by
  rw [← cancel_epi ((underlying H).map (linIso c.pre x m n).hom), ← cancel_mono (x ⊴ₗ e.hom),
    ← cancel_epi ((underlying H).map (balIso c.pre m x n).inv)]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, h₄, ← cancel_epi ((underlying H).map (balIso c.pre m x n).hom),
    reassoc_of% h₂, Iso.hom_inv_id_assoc, ← h₃, ← Functor.map_comp_assoc, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

/-- **The functor that module functors induce on products is a module functor.** -/
theorem isModuleFunctor_of_isInduced (hc : IsModuleComposite c) (hc' : IsModuleComposite c')
    (hF : IsModuleFunctor F) (hG : IsModuleFunctor G) (h : c.IsInduced c' F G H) :
    IsModuleFunctor H := by
  intro p x
  let A := MonoidalLeftAction.actionLeft P.carrier x
  let A' := MonoidalLeftAction.actionLeft P'.carrier x
  have hA : IsRightExactLinear k (A ⋙ underlying H) :=
    (isRightExactLinear_actionLeft P x).comp H.isRightExactLinear
  have hA' : IsRightExactLinear k (underlying H ⋙ A') :=
    H.isRightExactLinear.comp (isRightExactLinear_actionLeft P' x)
  let γ : A ⋙ underlying H ⟶ underlying H ⋙ A' :=
    { app := fun q => δᵣ H.toFunctor (q : P.toBimod.carrier) x
      naturality := fun _ _ f => δᵣ_naturality_left H.toFunctor f x }
  let γ' : A ⋙ underlying H ⟶ underlying H ⋙ A' :=
    { app := fun q => δₗ (underlying H) x q
      naturality := fun _ _ f => δₗ_naturality_right (underlying H) x f }
  refine congrArg (fun s => s.app p) (c.isRelativeDeligneProduct.natTrans_ext
    (L := P'.carrier) P'.isFiniteAbelian.abelian hA hA' (γ := γ) (γ' := γ') fun m n => ?_)
  obtain ⟨e, h₁, h₂, h₃, h₄⟩ := h
  have h₄' := h₄ m n x
  rw [δᵣ_product hc m x n, δᵣ_product hc' (F.toFunctor.obj m) x (G.toFunctor.obj n),
    hG n x] at h₄'
  have h₂' := h₂ m x n
  rw [hF m x] at h₂'
  change (underlying H).map ((balIso c.pre m x n).inv ≫ (linIso c.pre x m n).hom) ≫
      δᵣ H.toFunctor ((c.functor.functor.obj m).obj n) x ≫ x ⊴ₗ (e m n).hom =
    (e m (x ⊙ₗ n)).hom ≫
      ((pureFunctor c'.pre).obj ((underlying F).obj m)).map (δₗ (underlying G) x n) ≫
        (balIso c'.pre ((underlying F).obj m) x ((underlying G).obj n)).inv ≫
          (linIso c'.pre x ((underlying F).obj m) ((underlying G).obj n)).hom at h₄'
  change (underlying H).map (balIso c.pre m x n).hom ≫ (e m (x ⊙ₗ n)).hom ≫
      ((pureFunctor c'.pre).obj ((underlying F).obj m)).map (δₗ (underlying G) x n) =
    (e (x ⊙ₗ m) n).hom ≫
      ((pureFunctor c'.pre).map (δₗ (underlying F) x m)).app ((underlying G).obj n) ≫
        (balIso c'.pre ((underlying F).obj m) x ((underlying G).obj n)).hom at h₂'
  exact eq_δₗ_of_comparison m n x _ (e m (x ⊙ₗ n)) (e (x ⊙ₗ m) n) (e m n) h₄' h₂' (h₃ x m n)

end SemisimpleModuleCat

end TensorCat

end
