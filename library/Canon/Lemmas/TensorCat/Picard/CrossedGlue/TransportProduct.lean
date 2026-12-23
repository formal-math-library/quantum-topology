/-
Products and equivalences of module categories with prescribed autoequivalences.
-/
import Canon.Lemmas.TensorCat.GradedExtension.CompositeFamily
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.TransportTwist
import Canon.Lemmas.TensorCat.Picard.Nerve.Classes
import Canon.Lemmas.TensorCat.Picard.PicardModel

/-!
# Products and equivalences with prescribed autoequivalences

* `TensorCat.SemisimpleModuleCat.TransportData.component_product_iff`: a presentation of a product
  carries the components of two factors to those of the third exactly when its isomorphism of
  autoequivalences matches them.
* `TensorCat.SemisimpleModuleCat.TransportData.exists_product_tensors`: every isomorphism of
  autoequivalences is that of some presentation.
* `TensorCat.SemisimpleModuleCat.TransportData.nonempty_assocIso_of_eq`: four presentations have
  an associativity isomorphism when their isomorphisms associate.
* `TensorCat.SemisimpleModuleCat.TransportData.component_carries`: what an equivalence naming the
  comparison does to components.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory BraidedEquivalenceGroupoid

open scoped MonoidalLeftAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxMonoidal

universe w

namespace SemisimpleModuleCat

namespace TransportData

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier]
  {M N Q : SemisimpleModuleCat k C} {dM : TransportData M} {dN : TransportData N}
  {dQ : TransportData Q} {A A' A'' : BraidedAutGroupoid k C.carrier}

/-- The condition on a presentation that it carries components to components. -/
def IsComponentProduct (c : FinBimodCat.Composite M.toBimod N.toBimod Q.toBimod)
    (tM : ∀ (x : C.carrier) (m : M.carrier), x ⊙ₗ m ⟶ A.of.obj.obj x ⊙ₗ m)
    (tN : ∀ (x : C.carrier) (n : N.carrier), x ⊙ₗ n ⟶ A'.of.obj.obj x ⊙ₗ n)
    (tQ : ∀ (x : C.carrier) (q : Q.carrier), x ⊙ₗ q ⟶ A''.of.obj.obj x ⊙ₗ q)
    (τ : A ⊗ A' ⟶ A'') : Prop :=
  ∀ (x : C.carrier) (m : M.carrier) (n : N.carrier),
    tQ x (((pureFunctor c.pre).obj m).obj n) =
      (linIso c.pre x m n).inv ≫ (balIso c.pre m x n).hom ≫
        ((pureFunctor c.pre).obj m).map (tN x n) ≫
          (balIso c.pre m (A'.of.obj.obj x) n).inv ≫
            ((pureFunctor c.pre).map (tM (A'.of.obj.obj x) m)).app n ≫
              (linIso c.pre (A.of.obj.obj (A'.of.obj.obj x)) m n).hom ≫
                (natTrans τ).app x ⊵ₗ ((pureFunctor c.pre).obj m).obj n

variable {c : FinBimodCat.Composite M.toBimod N.toBimod Q.toBimod}
  {fM : dM.aut ⟶ A} {fN : dN.aut ⟶ A'} {fQ : dQ.aut ⟶ A''}
  {ν : dM.aut ⊗ dN.aut ⟶ dQ.aut}

/-- **A presentation carries components to components exactly when its isomorphism matches
them.** -/
theorem component_product_iff (hν : Tensors dM dN dQ c ν) (τ : A ⊗ A' ⟶ A'') :
    IsComponentProduct c (fun x m => (component fM x m).hom) (fun x n => (component fN x n).hom)
        (fun x q => (component fQ x q).hom) τ ↔
      ν ≫ fQ = (fM ⊗ₘ fN) ≫ τ := by
  obtain ⟨eP, hP, hc⟩ := hν
  -- both sides as the transport of the product followed by a morphism of `C`
  let X (x : C.carrier) : (productFunctor dM.functor dN.functor).obj x ⟶ A''.of.obj.obj x :=
    (tensorUntwist ν).app x ≫ (untwistTo fQ).app x
  let Y (x : C.carrier) : (productFunctor dM.functor dN.functor).obj x ⟶ A''.of.obj.obj x :=
    dM.functor.map ((untwistTo fN).app x) ≫ (untwistTo fM).app (A'.of.obj.obj x) ≫
      (natTrans τ).app x
  have hX (x : C.carrier) (q : Q.carrier) :
      (component fQ x q).hom = (eP.θ x q).hom ≫ X x ⊵ₗ q := by
    have h : 𝟙 (x ⊙ₗ q) ≫ (dQ.transport.θ x q).hom =
        (eP.θ x q).hom ≫ 𝟙 _ ≫ (tensorUntwist ν).app x ⊵ₗ q := hc x q
    rw [Category.id_comp, Category.id_comp] at h
    simp only [component, h, Category.assoc]
    exact congrArg ((eP.θ x q).hom ≫ ·) (MonoidalLeftAction.comp_actionHomLeft _ _ q).symm
  have hY (x : C.carrier) (m : M.carrier) (n : N.carrier) :
      (linIso c.pre x m n).inv ≫ (balIso c.pre m x n).hom ≫
        ((pureFunctor c.pre).obj m).map (component fN x n).hom ≫
          (balIso c.pre m (A'.of.obj.obj x) n).inv ≫
            ((pureFunctor c.pre).map (component fM (A'.of.obj.obj x) m).hom).app n ≫
              (linIso c.pre (A.of.obj.obj (A'.of.obj.obj x)) m n).hom ≫
                (natTrans τ).app x ⊵ₗ ((pureFunctor c.pre).obj m).obj n =
        (eP.θ x (((pureFunctor c.pre).obj m).obj n)).hom ≫
          Y x ⊵ₗ ((pureFunctor c.pre).obj m).obj n := by
    rw [Iso.inv_comp_eq]
    refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (hP x m n))).symm
    rw [pureθ_hom]
    simp only [component, Functor.map_comp, NatTrans.comp_app, Category.assoc]
    rw [balIso_inv_naturality_middle_assoc, ← NatTrans.comp_app_assoc, ← Functor.map_comp,
      dM.transport.θ_naturality_left, Functor.map_comp, NatTrans.comp_app, Category.assoc]
    simp only [Y, MonoidalLeftAction.comp_actionHomLeft]
    rw [linIso_naturality_middle_assoc, linIso_naturality_middle_assoc]
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (Category.assoc _ _ _))))))).symm
  have hXY : ν ≫ fQ = (fM ⊗ₘ fN) ≫ τ ↔ ∀ x, X x = Y x := by
    rw [MonoidalCategory.tensorHom_def']
    constructor
    · intro h x
      have hx := congrArg (fun η => (natTrans η).app x) h
      exact hx.trans (Category.assoc _ _ _)
    · intro h
      refine BraidedEquivalenceGroupoid.hom_ext fun x => ?_
      exact (h x).trans (Category.assoc _ _ _).symm
  rw [hXY]
  constructor
  · intro h x
    have := dQ.isEquivalence_alphaMinus
    refine eq_of_actionHomLeft_eq (M := Q) fun q => ?_
    let γ (g : dM.functor.obj (dN.functor.obj x) ⟶ A''.of.obj.obj x) :
        MonoidalLeftAction.actionLeft Q.carrier (dM.functor.obj (dN.functor.obj x)) ⟶
          MonoidalLeftAction.actionLeft Q.carrier (A''.of.obj.obj x) :=
      (MonoidalLeftAction.curriedAction C.carrier Q.carrier).map g
    refine congrArg (fun s => s.app q) (natTrans_ext_pure c
      (isRightExactLinear_actionLeft Q _) (isRightExactLinear_actionLeft Q _)
      (γ := γ (X x)) (γ' := γ (Y x)) fun m n => ?_)
    refine (cancel_epi (eP.θ x (((pureFunctor c.pre).obj m).obj n)).hom).1 ?_
    exact (hX x _).symm.trans ((h x m n).trans (hY x m n))
  · intro h x m n
    rw [hY x m n, ← h x]
    exact hX x _

variable [IsAlgClosed k] [CharZero k] [IsFusion k C.carrier]

/-- **Every isomorphism of autoequivalences is that of a presentation of a product.** -/
theorem exists_product_tensors (hC : HasTrivialMugerCenter C.carrier) (hM : M.IsInvertible)
    (hN : N.IsInvertible) (hQ : Q.IsInvertible) (ν : dM.aut ⊗ dN.aut ⟶ dQ.aut) :
    ∃ c : Product M N Q, Tensors dM dN dQ c.1 ν := by
  obtain ⟨P, ⟨c₀⟩⟩ := exists_product M N
  have hP := isInvertible_product hC c₀ hM hN
  obtain ⟨dP⟩ := hP.exists_transportData hC
  obtain ⟨ν₀, hν₀⟩ := exists_tensors dM dN dP c₀.1
  let h : dP.aut ⟶ dQ.aut := inv ν₀ ≫ ν
  obtain ⟨H, hH, hH', hn⟩ := exists_equivalence_names hC (isEquivalent_of_hom hC hP hQ h) h
  refine ⟨⟨c₀.1.postcomp H hH', isModuleComposite_postcomp c₀.2 hH hH'⟩, ?_⟩
  obtain ⟨ν', hν'⟩ := exists_tensors dM dN dQ (c₀.1.postcomp H hH')
  have e := tensors_naturality (isModuleFunctor_id M) hH' (c₀.1.isInduced_postcomp H hH')
    (names_id dM) (names_id dN) hn hν₀ hν'
  simp only [h, IsIso.hom_inv_id_assoc, MonoidalCategory.id_tensorHom_id, Category.id_comp] at e
  exact e.symm ▸ hν'

variable {K R X : SemisimpleModuleCat k C} {dK : TransportData K} {dR : TransportData R}
  {dX : TransportData X} {cP : FinBimodCat.Composite M.toBimod N.toBimod Q.toBimod}
  {cX : FinBimodCat.Composite Q.toBimod K.toBimod X.toBimod}
  {cQ : FinBimodCat.Composite N.toBimod K.toBimod R.toBimod}
  {cY : FinBimodCat.Composite M.toBimod R.toBimod X.toBimod}
  {νP : dM.aut ⊗ dN.aut ⟶ dQ.aut} {νX : dQ.aut ⊗ dK.aut ⟶ dX.aut}
  {νQ : dN.aut ⊗ dK.aut ⟶ dR.aut} {νY : dM.aut ⊗ dR.aut ⟶ dX.aut}

omit [CharZero k] in
/-- **Presentations whose isomorphisms associate have an associativity isomorphism.** -/
theorem nonempty_assocIso_of_eq (hC : HasTrivialMugerCenter C.carrier)
    (hcP : IsModuleComposite cP) (hcX : IsModuleComposite cX) (hcQ : IsModuleComposite cQ)
    (hcY : IsModuleComposite cY) (hνP : Tensors dM dN dQ cP νP) (hνX : Tensors dQ dK dX cX νX)
    (hνQ : Tensors dN dK dR cQ νQ) (hνY : Tensors dM dR dX cY νY)
    (e : νP ▷ dK.aut ≫ νX = (α_ dM.aut dN.aut dK.aut).hom ≫ dM.aut ◁ νQ ≫ νY) :
    Nonempty (BimodClass.AssocIso cP cX cQ cY) := by
  obtain ⟨a, a', ha, ⟨η⟩, ⟨ε⟩⟩ := FinBimodCat.Composite.exists_isAssociator cP cX cQ cY
  have ha' : a.toFunctor.IsEquivalence :=
    Functor.IsEquivalence.mk' a'.toFunctor (FinBimodCat.toFunctorIso η).symm
      (FinBimodCat.toFunctorIso ε)
  obtain ⟨h, hh⟩ := exists_names (d := dX) (d' := dX) a ha'
  have hn := tensors_associativity hcP ha ha' hh hνP hνX hνQ hνY
  rw [← e] at hn
  obtain rfl : h = 𝟙 dX.aut :=
    (cancel_epi νX).1 ((cancel_epi (νP ▷ dK.aut)).1
      (hn.trans (congrArg (νP ▷ dK.aut ≫ ·) (Category.comp_id νX).symm)))
  obtain ⟨i⟩ := nonempty_iso_of_names hC
    (isModuleFunctor_of_isAssociator hcP hcX hcQ hcY ha) (isModuleFunctor_id X) ha'
    (isEquivalence_id X) hh (names_id dX)
  exact BimodClass.nonempty_assocIso ha i

omit [IsAlgClosed k] [CharZero k] [IsFusion k C.carrier] in
/-- A module functor carries components to components exactly when it names the comparison. -/
theorem component_carries {A : BraidedAutGroupoid k C.carrier} {fM : dM.aut ⟶ A}
    {fN : dN.aut ⟶ A} (F : M.toBimod ⟶ N.toBimod) :
    (∀ (x : C.carrier) (m : M.carrier),
      δₗ (underlying F) x m ≫ (component fN x ((underlying F).obj m)).hom =
        (underlying F).map (component fM x m).hom ≫ δₗ (underlying F) (A.of.obj.obj x) m) ↔
      Names dM dN F (fM ≫ inv fN) := by
  have hu (x : C.carrier) :
      (untwistTo fM).app x = (untwist (fM ≫ inv fN)).app x ≫ (untwistTo fN).app x := by
    have h := congrArg (fun η => (natTrans η).app x)
      ((Category.assoc fM (inv fN) fN).trans (by simp) : (fM ≫ inv fN) ≫ fN = fM)
    exact h.symm
  have hm (x : C.carrier) (m : M.carrier) :
      (underlying F).map (component fM x m).hom ≫ δₗ (underlying F) (A.of.obj.obj x) m =
        ((underlying F).map (dM.transport.θ x m).hom ≫ δₗ (underlying F) (dM.functor.obj x) m ≫
          (untwist (fM ≫ inv fN)).app x ⊵ₗ (underlying F).obj m) ≫
          (untwistTo fN).app x ⊵ₗ (underlying F).obj m := by
    simp only [component, Functor.map_comp, Category.assoc]
    rw [δₗ_naturality_left, hu, MonoidalLeftAction.comp_actionHomLeft]
  constructor
  · intro h x m
    refine (cancel_mono ((untwistTo fN).app x ⊵ₗ (underlying F).obj m)).1 ?_
    rw [← hm, ← h]
    simp only [component, Category.assoc]
  · intro h x m
    rw [hm, ← h x m]
    simp only [component, Category.assoc]

end TransportData

end SemisimpleModuleCat

end TensorCat

end
