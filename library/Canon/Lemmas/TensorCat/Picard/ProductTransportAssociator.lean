/-
Associators of products of module categories and the transports they carry.
-/
import Canon.Lemmas.TensorCat.Picard.HomTransport
import Canon.Lemmas.TensorCat.Picard.ModuleFunctorAssociator
import Canon.Lemmas.TensorCat.Picard.ProductTransport

/-!
# Associators and transports

* `TensorCat.SemisimpleModuleCat.TransportIso.carries_of_isAssociator`: an
  associator of products carries the identity components between the two bracketings of three composed transports.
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
  {M N K P Q X Y : SemisimpleModuleCat k C}
  {cP : FinBimodCat.Composite M.toBimod N.toBimod P.toBimod}
  {cX : FinBimodCat.Composite P.toBimod K.toBimod X.toBimod}
  {cQ : FinBimodCat.Composite N.toBimod K.toBimod Q.toBimod}
  {cY : FinBimodCat.Composite M.toBimod Q.toBimod Y.toBimod} {a : X.toBimod ⟶ Y.toBimod}

namespace TransportIso

variable {L₁ L₂ L₃ : C.carrier ⥤ C.carrier} [L₁.LaxMonoidal] [L₂.LaxMonoidal] [L₃.LaxMonoidal]
  {eM : M.TransportIso L₁} {eN : N.TransportIso L₂} {eK : K.TransportIso L₃}
  {eP : P.TransportIso (productFunctor L₁ L₂)} {eQ : Q.TransportIso (productFunctor L₂ L₃)}
  {eX : X.TransportIso (productFunctor (productFunctor L₁ L₂) L₃)}
  {eY : Y.TransportIso (productFunctor L₁ (productFunctor L₂ L₃))}

/-- The transports of three factors, seen through an associator on `(m ⊠ n) ⊠ o`. -/
theorem pureθ_associator (e : AssociatorComparison cP cX cQ cY a) (x : C.carrier)
    (m : M.carrier) (n : N.carrier) (o : K.carrier)
    (t₂ : x ⊙ₗ ((pureFunctor cQ.pre).obj n).obj o ⟶
      L₂.obj (L₃.obj x) ⊙ₗ ((pureFunctor cQ.pre).obj n).obj o)
    (hQ : (linIso cQ.pre x n o).hom ≫ t₂ =
      (pureθ cQ.pre eN eK x n o).hom ≫ (linIso cQ.pre (L₂.obj (L₃.obj x)) n o).hom) :
    (underlying a).map (((pureFunctor cX.pre).map (linIso cP.pre x m n).hom).app o ≫
          (balIso cX.pre (((pureFunctor cP.pre).obj m).obj n) x o).hom ≫
            ((pureFunctor cX.pre).obj (((pureFunctor cP.pre).obj m).obj n)).map (eK.θ x o).hom ≫
              (balIso cX.pre (((pureFunctor cP.pre).obj m).obj n) (L₃.obj x) o).inv ≫
                ((pureFunctor cX.pre).map ((linIso cP.pre (L₃.obj x) m n).inv ≫
                  (pureθ cP.pre eM eN (L₃.obj x) m n).hom)).app o) ≫
        (e.iso (L₁.obj (L₂.obj (L₃.obj x)) ⊙ₗ m) n o).hom =
      (e.iso (x ⊙ₗ m) n o).hom ≫ (balIso cY.pre m x (((pureFunctor cQ.pre).obj n).obj o)).hom ≫
        ((pureFunctor cY.pre).obj m).map t₂ ≫
          (balIso cY.pre m (L₂.obj (L₃.obj x)) (((pureFunctor cQ.pre).obj n).obj o)).inv ≫
            ((pureFunctor cY.pre).map (eM.θ (L₂.obj (L₃.obj x)) m).hom).app
              (((pureFunctor cQ.pre).obj n).obj o) := by
  have ht : t₂ = (linIso cQ.pre x n o).inv ≫ (pureθ cQ.pre eN eK x n o).hom ≫
      (linIso cQ.pre (L₂.obj (L₃.obj x)) n o).hom := by
    rw [← hQ, Iso.inv_hom_id_assoc]
  have hA (y : C.carrier) :
      (underlying a).map (((pureFunctor cX.pre).map (balIso cP.pre m y n).hom).app o) ≫
          (e.iso m (y ⊙ₗ n) o).hom =
        (e.iso (y ⊙ₗ m) n o).hom ≫ (balIso cY.pre m y (((pureFunctor cQ.pre).obj n).obj o)).hom ≫
          ((pureFunctor cY.pre).obj m).map (linIso cQ.pre y n o).inv := by
    rw [← cancel_mono (((pureFunctor cY.pre).obj m).map (linIso cQ.pre y n o).hom)]
    simp only [Category.assoc]
    rw [e.balancing, ← Functor.map_comp, Iso.inv_hom_id]
    simp
  have hA' (y : C.carrier) :
      (underlying a).map (((pureFunctor cX.pre).map (balIso cP.pre m y n).inv).app o) ≫
          (e.iso (y ⊙ₗ m) n o).hom =
        (e.iso m (y ⊙ₗ n) o).hom ≫ ((pureFunctor cY.pre).obj m).map (linIso cQ.pre y n o).hom ≫
          (balIso cY.pre m y (((pureFunctor cQ.pre).obj n).obj o)).inv := by
    rw [← cancel_epi ((underlying a).map (((pureFunctor cX.pre).map (balIso cP.pre m y n).hom).app o)),
      reassoc_of% hA, ← Functor.map_comp_assoc, ← NatTrans.comp_app, ← Functor.map_comp,
      Iso.hom_inv_id, ← Functor.map_comp_assoc, Iso.inv_hom_id]
    simp
  have hG (y : C.carrier) :
      (underlying a).map (((pureFunctor cX.pre).map (linIso cP.pre y m n).hom).app o ≫
          (balIso cX.pre (((pureFunctor cP.pre).obj m).obj n) y o).hom) ≫ (e.iso m n (y ⊙ₗ o)).hom =
        (e.iso (y ⊙ₗ m) n o).hom ≫ (balIso cY.pre m y (((pureFunctor cQ.pre).obj n).obj o)).hom ≫
          ((pureFunctor cY.pre).obj m).map ((linIso cQ.pre y n o).inv ≫ (balIso cQ.pre n y o).hom) := by
    rw [Functor.map_comp ((pureFunctor cY.pre).obj m), ← reassoc_of% hA, ← e.balancing_right,
      ← Functor.map_comp_assoc, ← NatTrans.comp_app_assoc, ← Functor.map_comp,
      Iso.hom_inv_id_assoc]
  have hG' (y : C.carrier) :
      (underlying a).map ((balIso cX.pre (((pureFunctor cP.pre).obj m).obj n) y o).inv ≫
          ((pureFunctor cX.pre).map (linIso cP.pre y m n).inv).app o) ≫ (e.iso (y ⊙ₗ m) n o).hom =
        (e.iso m n (y ⊙ₗ o)).hom ≫
          ((pureFunctor cY.pre).obj m).map ((balIso cQ.pre n y o).inv ≫ (linIso cQ.pre y n o).hom) ≫
            (balIso cY.pre m y (((pureFunctor cQ.pre).obj n).obj o)).inv := by
    rw [← cancel_epi ((underlying a).map (((pureFunctor cX.pre).map (linIso cP.pre y m n).hom).app o ≫
      (balIso cX.pre (((pureFunctor cP.pre).obj m).obj n) y o).hom)), reassoc_of% hG,
      ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
    simp [← NatTrans.comp_app, ← Functor.map_comp]
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc, pureθ_hom]
  rw [e.naturality_left, reassoc_of% hA', reassoc_of% e.naturality_middle, reassoc_of% hA]
  simp only [Functor.map_comp, Category.assoc] at hG hG'
  rw [reassoc_of% hG', Iso.inv_hom_id_assoc, reassoc_of% e.naturality_right, reassoc_of% hG, ht]
  simp only [Functor.map_comp, Category.assoc, pureθ_hom]
  rw [← Functor.map_comp_assoc ((pureFunctor cY.pre).obj m) (linIso cQ.pre (L₃.obj x) n o).hom,
    Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]

/-- Families of morphisms that extend the transports of three factors, seen through an associator
on `(m ⊠ n) ⊠ o`. -/
theorem carries_pureLeft (e : AssociatorComparison cP cX cQ cY a) (x : C.carrier)
    (m : M.carrier) (n : N.carrier) (o : K.carrier)
    (tP : L₃.obj x ⊙ₗ ((pureFunctor cP.pre).obj m).obj n ⟶
      L₁.obj (L₂.obj (L₃.obj x)) ⊙ₗ ((pureFunctor cP.pre).obj m).obj n)
    (t₂ : x ⊙ₗ ((pureFunctor cQ.pre).obj n).obj o ⟶
      L₂.obj (L₃.obj x) ⊙ₗ ((pureFunctor cQ.pre).obj n).obj o)
    (tX : x ⊙ₗ pureLeft cP cX m n o ⟶ L₁.obj (L₂.obj (L₃.obj x)) ⊙ₗ pureLeft cP cX m n o)
    (tY : ∀ q : Y.carrier, x ⊙ₗ q ⟶ L₁.obj (L₂.obj (L₃.obj x)) ⊙ₗ q)
    (htY : ∀ {q r : Y.carrier} (f : q ⟶ r),
      x ⊴ₗ f ≫ tY r = tY q ≫ L₁.obj (L₂.obj (L₃.obj x)) ⊴ₗ f)
    (hP : (linIso cP.pre (L₃.obj x) m n).hom ≫ tP = (pureθ cP.pre eM eN (L₃.obj x) m n).hom ≫
      (linIso cP.pre (L₁.obj (L₂.obj (L₃.obj x))) m n).hom)
    (hQ : (linIso cQ.pre x n o).hom ≫ t₂ =
      (pureθ cQ.pre eN eK x n o).hom ≫ (linIso cQ.pre (L₂.obj (L₃.obj x)) n o).hom)
    (hX : (linIso cX.pre x (((pureFunctor cP.pre).obj m).obj n) o).hom ≫ tX =
      ((balIso cX.pre (((pureFunctor cP.pre).obj m).obj n) x o).hom ≫
        ((pureFunctor cX.pre).obj (((pureFunctor cP.pre).obj m).obj n)).map (eK.θ x o).hom ≫
          (balIso cX.pre (((pureFunctor cP.pre).obj m).obj n) (L₃.obj x) o).inv ≫
            ((pureFunctor cX.pre).map tP).app o) ≫
        (linIso cX.pre (L₁.obj (L₂.obj (L₃.obj x))) (((pureFunctor cP.pre).obj m).obj n) o).hom)
    (hY : (linIso cY.pre x m (((pureFunctor cQ.pre).obj n).obj o)).hom ≫
        tY (((pureFunctor cY.pre).obj m).obj (((pureFunctor cQ.pre).obj n).obj o)) =
      ((balIso cY.pre m x (((pureFunctor cQ.pre).obj n).obj o)).hom ≫
        ((pureFunctor cY.pre).obj m).map t₂ ≫
          (balIso cY.pre m (L₂.obj (L₃.obj x)) (((pureFunctor cQ.pre).obj n).obj o)).inv ≫
            ((pureFunctor cY.pre).map (eM.θ (L₂.obj (L₃.obj x)) m).hom).app
              (((pureFunctor cQ.pre).obj n).obj o)) ≫
        (linIso cY.pre (L₁.obj (L₂.obj (L₃.obj x))) m (((pureFunctor cQ.pre).obj n).obj o)).hom) :
    δₗ (underlying a) x (pureLeft cP cX m n o) ≫ tY ((underlying a).obj (pureLeft cP cX m n o)) =
      (underlying a).map tX ≫
        δₗ (underlying a) (L₁.obj (L₂.obj (L₃.obj x))) (pureLeft cP cX m n o) := by
  have ht : tP = (linIso cP.pre (L₃.obj x) m n).inv ≫ (pureθ cP.pre eM eN (L₃.obj x) m n).hom ≫
      (linIso cP.pre (L₁.obj (L₂.obj (L₃.obj x))) m n).hom := by
    rw [← hP, Iso.inv_hom_id_assoc]
  rw [← cancel_epi ((underlying a).map (((pureFunctor cX.pre).map (linIso cP.pre x m n).hom).app o ≫
      (linIso cX.pre x (((pureFunctor cP.pre).obj m).obj n) o).hom)),
    ← cancel_mono (L₁.obj (L₂.obj (L₃.obj x)) ⊴ₗ (e.iso m n o).hom), Category.assoc,
    Category.assoc, ← htY, reassoc_of% e.lineator, hY, ← Functor.map_comp_assoc]
  simp only [Category.assoc]
  rw [hX, ht]
  simp only [Category.assoc]
  rw [← reassoc_of% pureθ_associator (eM := eM) (eN := eN) (eK := eK) e x m n o t₂ hQ,
    ← e.lineator]
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]

/-- **An associator of products carries the associativity of composition**: a transformation
with identity components. -/
theorem carries_of_isAssociator (hcP : IsModuleComposite cP)
    (h : FinBimodCat.Composite.IsAssociator cP cX cQ cY a) (hP : IsProduct cP eM eN eP)
    (hQ : IsProduct cQ eN eK eQ) (hX : IsProduct cX eP eK eX) (hY : IsProduct cY eM eQ eY)
    {σ : productFunctor (productFunctor L₁ L₂) L₃ ⟶ productFunctor L₁ (productFunctor L₂ L₃)}
    (hσ : ∀ x, σ.app x = 𝟙 (L₁.obj (L₂.obj (L₃.obj x)))) :
    Carries (underlying a) eX eY σ := by
  obtain ⟨e⟩ := exists_associatorComparison hcP h
  intro x q
  let W := (productFunctor L₁ (productFunctor L₂ L₃)).obj x
  let V := (productFunctor (productFunctor L₁ L₂) L₃).obj x
  let γ : MonoidalLeftAction.actionLeft X.carrier x ⋙ underlying a ⟶
      underlying a ⋙ MonoidalLeftAction.actionLeft Y.carrier W :=
    { app := fun r => δₗ (underlying a) x r ≫ (eY.θ x ((underlying a).obj r)).hom
      naturality := fun r r' f => by
        change (underlying a).map (x ⊴ₗ f) ≫ δₗ (underlying a) x r' ≫
            (eY.θ x ((underlying a).obj r')).hom =
          (δₗ (underlying a) x r ≫ (eY.θ x ((underlying a).obj r)).hom) ≫
            (productFunctor L₁ (productFunctor L₂ L₃)).obj x ⊴ₗ (underlying a).map f
        rw [δₗ_naturality_right_assoc, Category.assoc, eY.θ_naturality_right] }
  let γ' : MonoidalLeftAction.actionLeft X.carrier x ⋙ underlying a ⟶
      underlying a ⋙ MonoidalLeftAction.actionLeft Y.carrier W :=
    { app := fun r => (underlying a).map (eX.θ x r).hom ≫
        δₗ (underlying a) V r ≫ σ.app x ⊵ₗ (underlying a).obj r
      naturality := fun r r' f => by
        change (underlying a).map (x ⊴ₗ f) ≫ (underlying a).map (eX.θ x r').hom ≫
            δₗ (underlying a) ((productFunctor (productFunctor L₁ L₂) L₃).obj x) r' ≫
              σ.app x ⊵ₗ (underlying a).obj r' =
          ((underlying a).map (eX.θ x r).hom ≫
            δₗ (underlying a) ((productFunctor (productFunctor L₁ L₂) L₃).obj x) r ≫
              σ.app x ⊵ₗ (underlying a).obj r) ≫
            (productFunctor L₁ (productFunctor L₂ L₃)).obj x ⊴ₗ (underlying a).map f
        rw [← Functor.map_comp_assoc, eX.θ_naturality_right, Functor.map_comp_assoc,
          Category.assoc, Category.assoc, δₗ_naturality_right_assoc,
          MonoidalLeftAction.action_exchange] }
  refine congrArg (fun s => s.app q) (natTrans_ext_pureLeft cP cX
    ((isRightExactLinear_actionLeft X x).comp a.isRightExactLinear)
    (a.isRightExactLinear.comp (isRightExactLinear_actionLeft Y W)) (γ := γ) (γ' := γ')
    fun m n o => ?_)
  refine (carries_pureLeft e x m n o (eP.θ (L₃.obj x) (((pureFunctor cP.pre).obj m).obj n)).hom
    (eQ.θ x (((pureFunctor cQ.pre).obj n).obj o)).hom (eX.θ x (pureLeft cP cX m n o)).hom
    (fun r => (eY.θ x r).hom) (fun f => eY.θ_naturality_right x f) (hP (L₃.obj x) m n) (hQ x n o)
    (hX x (((pureFunctor cP.pre).obj m).obj n) o)
    (hY x m (((pureFunctor cQ.pre).obj n).obj o))).trans ?_
  refine congrArg ((underlying a).map _ ≫ ·) ?_
  refine ((Category.comp_id _).symm).trans (congrArg (δₗ (underlying a) V _ ≫ ·) ?_)
  rw [hσ]
  exact (MonoidalLeftAction.id_actionHomLeft _ _).symm

end TransportIso

end SemisimpleModuleCat

end TensorCat

end
