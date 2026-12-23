/-
The associativity equivalence of products of module categories is a module functor.
-/
import Canon.Lemmas.TensorCat.Picard.ModuleFunctors
import Canon.Lemmas.TensorCat.Picard.ProductTransport
import Canon.TensorCat.BimoduleAssociator

/-!
# Associators of products are module functors

* `TensorCat.SemisimpleModuleCat.isModuleFunctor_of_isAssociator`: the associativity equivalence
  of four products of module categories is a module functor.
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

/-- The object `(m ⊠ n) ⊠ o`. -/
abbrev pureLeft (cP : FinBimodCat.Composite M.toBimod N.toBimod P.toBimod)
    (cX : FinBimodCat.Composite P.toBimod K.toBimod X.toBimod) (m : M.carrier) (n : N.carrier)
    (o : K.carrier) : X.carrier :=
  ((pureFunctor cX.pre).obj (((pureFunctor cP.pre).obj m).obj n)).obj o

/-- The comparison isomorphisms of an associator, on the module categories. -/
structure AssociatorComparison (cP : FinBimodCat.Composite M.toBimod N.toBimod P.toBimod)
    (cX : FinBimodCat.Composite P.toBimod K.toBimod X.toBimod)
    (cQ : FinBimodCat.Composite N.toBimod K.toBimod Q.toBimod)
    (cY : FinBimodCat.Composite M.toBimod Q.toBimod Y.toBimod) (a : X.toBimod ⟶ Y.toBimod) where
  /-- The isomorphisms. -/
  iso (m : M.carrier) (n : N.carrier) (o : K.carrier) :
    (underlying a).obj (pureLeft cP cX m n o) ≅
      ((pureFunctor cY.pre).obj m).obj (((pureFunctor cQ.pre).obj n).obj o)
  /-- They are natural in the first factor. -/
  naturality_left {m m' : M.carrier} (f : m ⟶ m') (n : N.carrier) (o : K.carrier) :
    (underlying a).map (((pureFunctor cX.pre).map (((pureFunctor cP.pre).map f).app n)).app o) ≫
        (iso m' n o).hom =
      (iso m n o).hom ≫ ((pureFunctor cY.pre).map f).app (((pureFunctor cQ.pre).obj n).obj o)
  /-- They are natural in the middle factor. -/
  naturality_middle (m : M.carrier) {n n' : N.carrier} (g : n ⟶ n') (o : K.carrier) :
    (underlying a).map (((pureFunctor cX.pre).map (((pureFunctor cP.pre).obj m).map g)).app o) ≫
        (iso m n' o).hom =
      (iso m n o).hom ≫ ((pureFunctor cY.pre).obj m).map (((pureFunctor cQ.pre).map g).app o)
  /-- They are natural in the last factor. -/
  naturality_right (m : M.carrier) (n : N.carrier) {o o' : K.carrier} (h : o ⟶ o') :
    (underlying a).map (((pureFunctor cX.pre).obj (((pureFunctor cP.pre).obj m).obj n)).map h) ≫
        (iso m n o').hom =
      (iso m n o).hom ≫ ((pureFunctor cY.pre).obj m).map (((pureFunctor cQ.pre).obj n).map h)
  /-- They carry the first balancing. -/
  balancing (m : M.carrier) (x : C.carrier) (n : N.carrier) (o : K.carrier) :
    (underlying a).map (((pureFunctor cX.pre).map (balIso cP.pre m x n).hom).app o) ≫
        (iso m (x ⊙ₗ n) o).hom ≫ ((pureFunctor cY.pre).obj m).map (linIso cQ.pre x n o).hom =
      (iso (x ⊙ₗ m) n o).hom ≫ (balIso cY.pre m x (((pureFunctor cQ.pre).obj n).obj o)).hom
  /-- They carry the second balancing. -/
  balancing_right (m : M.carrier) (n : N.carrier) (x : C.carrier) (o : K.carrier) :
    (underlying a).map (((pureFunctor cX.pre).map
          ((balIso cP.pre m x n).inv ≫ (linIso cP.pre x m n).hom)).app o ≫
        (balIso cX.pre (((pureFunctor cP.pre).obj m).obj n) x o).hom) ≫ (iso m n (x ⊙ₗ o)).hom =
      (iso m (x ⊙ₗ n) o).hom ≫ ((pureFunctor cY.pre).obj m).map (balIso cQ.pre n x o).hom
  /-- They carry the lineators. -/
  lineator (x : C.carrier) (m : M.carrier) (n : N.carrier) (o : K.carrier) :
    (underlying a).map (((pureFunctor cX.pre).map (linIso cP.pre x m n).hom).app o ≫
          (linIso cX.pre x (((pureFunctor cP.pre).obj m).obj n) o).hom) ≫
        δₗ (underlying a) x (pureLeft cP cX m n o) ≫ x ⊴ₗ (iso m n o).hom =
      (iso (x ⊙ₗ m) n o).hom ≫ (linIso cY.pre x m (((pureFunctor cQ.pre).obj n).obj o)).hom
  /-- They carry the right lineators. -/
  rightLineator (m : M.carrier) (n : N.carrier) (o : K.carrier) (x : C.carrier)
    (r : (underlying a).obj (x ⊙ₗ pureLeft cP cX m n o) ⟶
      x ⊙ₗ (underlying a).obj (pureLeft cP cX m n o))
    (hr : r = δᵣ a.toFunctor (pureLeft cP cX m n o : X.toBimod.carrier) x)
    (hcX : IsModuleComposite cX) (hcQ : IsModuleComposite cQ) (hcY : IsModuleComposite cY) :
    (underlying a).map ((balIso cX.pre (((pureFunctor cP.pre).obj m).obj n) x o).inv ≫
          (linIso cX.pre x (((pureFunctor cP.pre).obj m).obj n) o).hom) ≫ r ≫ x ⊴ₗ (iso m n o).hom =
      (iso m n (x ⊙ₗ o)).hom ≫
        ((pureFunctor cY.pre).obj m).map ((balIso cQ.pre n x o).inv ≫ (linIso cQ.pre x n o).hom) ≫
          (balIso cY.pre m x (((pureFunctor cQ.pre).obj n).obj o)).inv ≫
            (linIso cY.pre x m (((pureFunctor cQ.pre).obj n).obj o)).hom

/-- The comparison isomorphisms of an associator of products can be written on the module
categories. -/
theorem exists_associatorComparison (hcP : IsModuleComposite cP)
    (h : FinBimodCat.Composite.IsAssociator cP cX cQ cY a) :
    Nonempty (AssociatorComparison cP cX cQ cY a) := by
  obtain ⟨-, -, -, -, e, h₁, h₂, h₃, h₄, h₅⟩ := h
  refine ⟨⟨fun m n o => e m n o, fun {m m'} f n o => ?_, fun m {n n'} g o => ?_,
    fun m n {o o'} g => ?_, fun m x n o => h₂ m x n o, fun m n x o => ?_,
    fun x m n o => h₄ x m n o, fun m n o x r hr hcX hcQ hcY => ?_⟩⟩
  · have := h₁ f (𝟙 n) (𝟙 o)
    change (underlying a).map (((pureFunctor cX.pre).map (((pureFunctor cP.pre).map f).app n ≫
          ((pureFunctor cP.pre).obj m').map (𝟙 n))).app o ≫
        ((pureFunctor cX.pre).obj (((pureFunctor cP.pre).obj m').obj n)).map (𝟙 o)) ≫ (e m' n o).hom =
      (e m n o).hom ≫ ((pureFunctor cY.pre).map f).app (((pureFunctor cQ.pre).obj n).obj o) ≫
        ((pureFunctor cY.pre).obj m').map (((pureFunctor cQ.pre).map (𝟙 n)).app o ≫
          ((pureFunctor cQ.pre).obj n).map (𝟙 o)) at this
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.comp_id] at this
    exact this.trans (congrArg ((e m n o).hom ≫ ·) (Category.comp_id _))
  · have := h₁ (𝟙 m) g (𝟙 o)
    change (underlying a).map (((pureFunctor cX.pre).map (((pureFunctor cP.pre).map (𝟙 m)).app n ≫
          ((pureFunctor cP.pre).obj m).map g)).app o ≫
        ((pureFunctor cX.pre).obj (((pureFunctor cP.pre).obj m).obj n')).map (𝟙 o)) ≫ (e m n' o).hom =
      (e m n o).hom ≫ ((pureFunctor cY.pre).map (𝟙 m)).app (((pureFunctor cQ.pre).obj n).obj o) ≫
        ((pureFunctor cY.pre).obj m).map (((pureFunctor cQ.pre).map g).app o ≫
          ((pureFunctor cQ.pre).obj n').map (𝟙 o)) at this
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
      Category.comp_id] at this
    exact this.trans (congrArg ((e m n o).hom ≫ ·) (Category.id_comp _))
  · have := h₁ (𝟙 m) (𝟙 n) g
    change (underlying a).map (((pureFunctor cX.pre).map (((pureFunctor cP.pre).map (𝟙 m)).app n ≫
          ((pureFunctor cP.pre).obj m).map (𝟙 n))).app o ≫
        ((pureFunctor cX.pre).obj (((pureFunctor cP.pre).obj m).obj n)).map g) ≫ (e m n o').hom =
      (e m n o).hom ≫ ((pureFunctor cY.pre).map (𝟙 m)).app (((pureFunctor cQ.pre).obj n).obj o) ≫
        ((pureFunctor cY.pre).obj m).map (((pureFunctor cQ.pre).map (𝟙 n)).app o ≫
          ((pureFunctor cQ.pre).obj n).map g) at this
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at this
    exact this.trans (congrArg ((e m n o).hom ≫ ·) (Category.id_comp _))
  · have hb := h₃ m n x o
    let := cP.rightLinear m
    rw [hcP m x n] at hb
    exact hb
  · subst hr
    have h := h₅ m n o x
    let := cX.rightLinear ((cP.functor.functor.obj m).obj n)
    let := cQ.rightLinear n
    let := cY.rightLinear m
    rw [hcX ((cP.functor.functor.obj m).obj n) x o, hcQ n x o,
      hcY m x ((cQ.functor.functor.obj n).obj o)] at h
    exact h

/-- Transformations out of an iterated product are detected on the objects `(m ⊠ n) ⊠ o`. -/
theorem natTrans_ext_pureLeft (cP : FinBimodCat.Composite M.toBimod N.toBimod P.toBimod)
    (cX : FinBimodCat.Composite P.toBimod K.toBimod X.toBimod) {H H' : X.carrier ⥤ Y.carrier}
    (hH : IsRightExactLinear k H) (hH' : IsRightExactLinear k H') {γ γ' : H ⟶ H'}
    (h : ∀ (m : M.carrier) (n : N.carrier) (o : K.carrier),
      γ.app (pureLeft cP cX m n o) = γ'.app (pureLeft cP cX m n o)) : γ = γ' := by
  refine cX.isRelativeDeligneProduct.natTrans_ext (L := Y.carrier) Y.isFiniteAbelian.abelian
    hH hH' fun p o => ?_
  let S : P.carrier ⥤ X.carrier := (pureFunctor cX.pre).flip.obj o
  have hS : IsRightExactLinear k S := cX.functor.isRightExactBilinear.2 o
  exact congrArg (fun s => s.app p) (cP.isRelativeDeligneProduct.natTrans_ext (L := Y.carrier)
    Y.isFiniteAbelian.abelian (hS.comp hH) (hS.comp hH') (γ := Functor.whiskerLeft S γ)
    (γ' := Functor.whiskerLeft S γ') fun m n => h m n o)

/-- A morphism that fits the comparison as a right lineator is the left lineator. -/
theorem eq_δₗ_of_associatorComparison (e : AssociatorComparison cP cX cQ cY a) (m : M.carrier)
    (n : N.carrier) (o : K.carrier) (x : C.carrier)
    (r : (underlying a).obj (x ⊙ₗ pureLeft cP cX m n o) ⟶
      x ⊙ₗ (underlying a).obj (pureLeft cP cX m n o))
    (hr : (underlying a).map ((balIso cX.pre (((pureFunctor cP.pre).obj m).obj n) x o).inv ≫
          (linIso cX.pre x (((pureFunctor cP.pre).obj m).obj n) o).hom) ≫ r ≫ x ⊴ₗ (e.iso m n o).hom =
      (e.iso m n (x ⊙ₗ o)).hom ≫
        ((pureFunctor cY.pre).obj m).map ((balIso cQ.pre n x o).inv ≫ (linIso cQ.pre x n o).hom) ≫
          (balIso cY.pre m x (((pureFunctor cQ.pre).obj n).obj o)).inv ≫
            (linIso cY.pre x m (((pureFunctor cQ.pre).obj n).obj o)).hom) :
    r = δₗ (underlying a) x (pureLeft cP cX m n o) := by
  have h₁ : (e.iso m n (x ⊙ₗ o)).hom ≫
        ((pureFunctor cY.pre).obj m).map ((balIso cQ.pre n x o).inv ≫ (linIso cQ.pre x n o).hom) ≫
          (balIso cY.pre m x (((pureFunctor cQ.pre).obj n).obj o)).inv =
      (underlying a).map ((balIso cX.pre (((pureFunctor cP.pre).obj m).obj n) x o).inv ≫
          ((pureFunctor cX.pre).map (linIso cP.pre x m n).inv).app o) ≫
        (e.iso (x ⊙ₗ m) n o).hom := by
    rw [← cancel_epi ((underlying a).map (((pureFunctor cX.pre).map
        ((balIso cP.pre m x n).inv ≫ (linIso cP.pre x m n).hom)).app o ≫
        (balIso cX.pre (((pureFunctor cP.pre).obj m).obj n) x o).hom)),
      reassoc_of% e.balancing_right, ← Functor.map_comp_assoc, Iso.hom_inv_id_assoc,
      ← cancel_epi ((underlying a).map (((pureFunctor cX.pre).map (balIso cP.pre m x n).hom).app o)),
      reassoc_of% e.balancing, Iso.hom_inv_id, Category.comp_id, ← Functor.map_comp_assoc,
      ← Functor.map_comp_assoc]
    simp [← NatTrans.comp_app_assoc, ← Functor.map_comp, ← NatTrans.comp_app]
  rw [← cancel_epi ((underlying a).map ((balIso cX.pre (((pureFunctor cP.pre).obj m).obj n) x o).inv ≫
      (linIso cX.pre x (((pureFunctor cP.pre).obj m).obj n) o).hom)),
    ← cancel_mono (x ⊴ₗ (e.iso m n o).hom), Category.assoc, Category.assoc]
  refine hr.trans ?_
  rw [reassoc_of% h₁, ← e.lineator, ← Functor.map_comp_assoc]
  simp [← NatTrans.comp_app_assoc, ← Functor.map_comp]

/-- **An associator of products is a module functor.** -/
theorem isModuleFunctor_of_isAssociator (hcP : IsModuleComposite cP) (hcX : IsModuleComposite cX)
    (hcQ : IsModuleComposite cQ) (hcY : IsModuleComposite cY)
    (h : FinBimodCat.Composite.IsAssociator cP cX cQ cY a) : IsModuleFunctor a := by
  obtain ⟨e⟩ := exists_associatorComparison hcP h
  intro q x
  let A := MonoidalLeftAction.actionLeft X.carrier x
  let A' := MonoidalLeftAction.actionLeft Y.carrier x
  let γ : A ⋙ underlying a ⟶ underlying a ⋙ A' :=
    { app := fun p => δᵣ a.toFunctor (p : X.toBimod.carrier) x
      naturality := fun _ _ f => δᵣ_naturality_left a.toFunctor f x }
  let γ' : A ⋙ underlying a ⟶ underlying a ⋙ A' :=
    { app := fun p => δₗ (underlying a) x p
      naturality := fun _ _ f => δₗ_naturality_right (underlying a) x f }
  refine congrArg (fun s => s.app q) (natTrans_ext_pureLeft cP cX
    ((isRightExactLinear_actionLeft X x).comp a.isRightExactLinear)
    (a.isRightExactLinear.comp (isRightExactLinear_actionLeft Y x)) (γ := γ) (γ' := γ')
    fun m n o => ?_)
  exact eq_δₗ_of_associatorComparison e m n o x _
    (e.rightLineator m n o x (γ.app (pureLeft cP cX m n o)) rfl hcX hcQ hcY)

end SemisimpleModuleCat

end TensorCat

end
