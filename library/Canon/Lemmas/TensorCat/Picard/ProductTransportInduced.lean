/-
Functors induced on products by module functors and what they carry.
-/
import Canon.Lemmas.TensorCat.Picard.HomTransport
import Canon.Lemmas.TensorCat.Picard.ModuleFunctorInduced
import Canon.Lemmas.TensorCat.Picard.ProductTransport

/-!
# Induced functors and transports

* `TensorCat.SemisimpleModuleCat.TransportIso.carries_of_isInduced`: if module functors carry
  `τ` and `τ'`, the functor that they induce on products carries `τ'`, the monodromy twist and `τ` composed horizontally.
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

/-- The comparison isomorphisms of an induced functor, on the module categories. -/
structure InducedComparison (c : FinBimodCat.Composite M.toBimod N.toBimod P.toBimod)
    (c' : FinBimodCat.Composite M'.toBimod N'.toBimod P'.toBimod)
    (F : M.toBimod ⟶ M'.toBimod) (G : N.toBimod ⟶ N'.toBimod) (H : P.toBimod ⟶ P'.toBimod) where
  /-- The isomorphisms. -/
  iso (m : M.carrier) (n : N.carrier) :
    (underlying H).obj (((pureFunctor c.pre).obj m).obj n) ≅
      ((pureFunctor c'.pre).obj ((underlying F).obj m)).obj ((underlying G).obj n)
  /-- They are natural in the first factor. -/
  naturality_left {m m' : M.carrier} (f : m ⟶ m') (n : N.carrier) :
    (underlying H).map (((pureFunctor c.pre).map f).app n) ≫ (iso m' n).hom =
      (iso m n).hom ≫ ((pureFunctor c'.pre).map ((underlying F).map f)).app ((underlying G).obj n)
  /-- They are natural in the second factor. -/
  naturality_right (m : M.carrier) {n n' : N.carrier} (g : n ⟶ n') :
    (underlying H).map (((pureFunctor c.pre).obj m).map g) ≫ (iso m n').hom =
      (iso m n).hom ≫ ((pureFunctor c'.pre).obj ((underlying F).obj m)).map ((underlying G).map g)
  /-- They carry the balancing. -/
  balancing (m : M.carrier) (x : C.carrier) (n : N.carrier) :
    (underlying H).map (balIso c.pre m x n).hom ≫ (iso m (x ⊙ₗ n)).hom ≫
        ((pureFunctor c'.pre).obj ((underlying F).obj m)).map (δₗ (underlying G) x n) =
      (iso (x ⊙ₗ m) n).hom ≫
        ((pureFunctor c'.pre).map (δₗ (underlying F) x m)).app ((underlying G).obj n) ≫
          (balIso c'.pre ((underlying F).obj m) x ((underlying G).obj n)).hom
  /-- They carry the lineators. -/
  lineator (x : C.carrier) (m : M.carrier) (n : N.carrier) :
    (underlying H).map (linIso c.pre x m n).hom ≫
        δₗ (underlying H) x (((pureFunctor c.pre).obj m).obj n) ≫ x ⊴ₗ (iso m n).hom =
      (iso (x ⊙ₗ m) n).hom ≫
        ((pureFunctor c'.pre).map (δₗ (underlying F) x m)).app ((underlying G).obj n) ≫
          (linIso c'.pre x ((underlying F).obj m) ((underlying G).obj n)).hom

/-- The comparison isomorphisms of module functors can be written on the module categories. -/
theorem exists_inducedComparison (hF : IsModuleFunctor F) (h : c.IsInduced c' F G H) :
    Nonempty (InducedComparison c c' F G H) := by
  obtain ⟨e, h₁, h₂, h₃, -⟩ := h
  refine ⟨⟨fun m n => e m n, fun {m m'} f n => ?_, fun m {n n'} g => ?_, fun m x n => ?_, h₃⟩⟩
  · have := h₁ f (𝟙 n)
    change (underlying H).map (((pureFunctor c.pre).map f).app n ≫
        ((pureFunctor c.pre).obj m').map (𝟙 n)) ≫ (e m' n).hom =
      (e m n).hom ≫ ((pureFunctor c'.pre).map ((underlying F).map f)).app ((underlying G).obj n) ≫
        ((pureFunctor c'.pre).obj ((underlying F).obj m')).map ((underlying G).map (𝟙 n)) at this
    simp only [CategoryTheory.Functor.map_id, Category.comp_id] at this
    exact this.trans (congrArg ((e m n).hom ≫ ·) (Category.comp_id _))
  · have := h₁ (𝟙 m) g
    change (underlying H).map (((pureFunctor c.pre).map (𝟙 m)).app n ≫
        ((pureFunctor c.pre).obj m).map g) ≫ (e m n').hom =
      (e m n).hom ≫ ((pureFunctor c'.pre).map ((underlying F).map (𝟙 m))).app ((underlying G).obj n) ≫
        ((pureFunctor c'.pre).obj ((underlying F).obj m)).map ((underlying G).map g) at this
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at this
    exact this.trans (congrArg ((e m n).hom ≫ ·) (Category.id_comp _))
  · have := h₂ m x n
    rw [hF m x] at this
    exact this

namespace TransportIso

variable {L L' L₁ L₁' : C.carrier ⥤ C.carrier} [L.LaxMonoidal] [L'.LaxMonoidal] [L₁.LaxMonoidal]
  [L₁'.LaxMonoidal] {eM : M.TransportIso L} {eN : N.TransportIso L'}
  {eM' : M'.TransportIso L₁} {eN' : N'.TransportIso L₁'}
  {eP : P.TransportIso (productFunctor L L')} {eP' : P'.TransportIso (productFunctor L₁ L₁')}

/-- The transports of the factors, seen through an induced functor on a pure object. -/
theorem pureθ_carries (e : InducedComparison c c' F G H) {τ : L ⟶ L₁} {τ' : L' ⟶ L₁'}
    (hF : Carries (underlying F) eM eM' τ) (hG : Carries (underlying G) eN eN' τ')
    (x : C.carrier) (m : M.carrier) (n : N.carrier) :
    (underlying H).map (pureθ c.pre eM eN x m n).hom ≫ (e.iso (L.obj (L'.obj x) ⊙ₗ m) n).hom ≫
        ((pureFunctor c'.pre).map (δₗ (underlying F) (L.obj (L'.obj x)) m)).app
            ((underlying G).obj n) ≫
          ((pureFunctor c'.pre).map ((L.map (τ'.app x) ≫ τ.app (L₁'.obj x)) ⊵ₗ
            (underlying F).obj m)).app ((underlying G).obj n) =
      (e.iso (x ⊙ₗ m) n).hom ≫
        ((pureFunctor c'.pre).map (δₗ (underlying F) x m)).app ((underlying G).obj n) ≫
          (pureθ c'.pre eM' eN' x ((underlying F).obj m) ((underlying G).obj n)).hom := by
  have h₁ : (underlying F).map (eM.θ (L'.obj x) m).hom ≫
      δₗ (underlying F) (L.obj (L'.obj x)) m ≫
        (L.map (τ'.app x) ≫ τ.app (L₁'.obj x)) ⊵ₗ (underlying F).obj m =
      δₗ (underlying F) (L'.obj x) m ≫ τ'.app x ⊵ₗ (underlying F).obj m ≫
        (eM'.θ (L₁'.obj x) ((underlying F).obj m)).hom := by
    rw [τ.naturality, MonoidalLeftAction.comp_actionHomLeft, ← reassoc_of% hF (L'.obj x) m,
      eM'.θ_naturality_left]
  have h₂ : (underlying H).map (balIso c.pre m (L'.obj x) n).inv ≫ (e.iso (L'.obj x ⊙ₗ m) n).hom ≫
      ((pureFunctor c'.pre).map (δₗ (underlying F) (L'.obj x) m)).app ((underlying G).obj n) =
      (e.iso m (L'.obj x ⊙ₗ n)).hom ≫
        ((pureFunctor c'.pre).obj ((underlying F).obj m)).map (δₗ (underlying G) (L'.obj x) n) ≫
          (balIso c'.pre ((underlying F).obj m) (L'.obj x) ((underlying G).obj n)).inv := by
    rw [← cancel_epi ((underlying H).map (balIso c.pre m (L'.obj x) n).hom),
      ← cancel_mono (balIso c'.pre ((underlying F).obj m) (L'.obj x) ((underlying G).obj n)).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [e.balancing, ← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
  simp only [pureθ_hom, Functor.map_comp, Category.assoc]
  rw [reassoc_of% e.naturality_left, ← NatTrans.comp_app, ← NatTrans.comp_app,
    ← Functor.map_comp, ← Functor.map_comp, h₁]
  simp only [Functor.map_comp, NatTrans.comp_app]
  rw [reassoc_of% h₂, ← balIso_inv_naturality_middle_assoc, reassoc_of% e.naturality_right,
    ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc, ← hG x n,
    Functor.map_comp_assoc, reassoc_of% e.balancing]

/-- Two families of morphisms that extend the transports of the factors, seen through an
induced functor on a pure object. -/
theorem carries_pure (e : InducedComparison c c' F G H) {τ : L ⟶ L₁} {τ' : L' ⟶ L₁'}
    (hF : Carries (underlying F) eM eM' τ) (hG : Carries (underlying G) eN eN' τ')
    (x : C.carrier) (m : M.carrier) (n : N.carrier)
    (t : x ⊙ₗ ((pureFunctor c.pre).obj m).obj n ⟶ L.obj (L'.obj x) ⊙ₗ ((pureFunctor c.pre).obj m).obj n)
    (t' : ∀ q : P'.carrier, x ⊙ₗ q ⟶ L₁.obj (L₁'.obj x) ⊙ₗ q)
    (ht' : ∀ {q r : P'.carrier} (f : q ⟶ r),
      x ⊴ₗ f ≫ t' r = t' q ≫ L₁.obj (L₁'.obj x) ⊴ₗ f)
    (ht : (linIso c.pre x m n).hom ≫ t =
      (pureθ c.pre eM eN x m n).hom ≫ (linIso c.pre (L.obj (L'.obj x)) m n).hom)
    (hq' : (linIso c'.pre x ((underlying F).obj m) ((underlying G).obj n)).hom ≫
        t' (((pureFunctor c'.pre).obj ((underlying F).obj m)).obj ((underlying G).obj n)) =
      (pureθ c'.pre eM' eN' x ((underlying F).obj m) ((underlying G).obj n)).hom ≫
        (linIso c'.pre (L₁.obj (L₁'.obj x)) ((underlying F).obj m) ((underlying G).obj n)).hom) :
    δₗ (underlying H) x (((pureFunctor c.pre).obj m).obj n) ≫
        t' ((underlying H).obj (((pureFunctor c.pre).obj m).obj n)) =
      (underlying H).map t ≫
        δₗ (underlying H) (L.obj (L'.obj x)) (((pureFunctor c.pre).obj m).obj n) ≫
          (L.map (τ'.app x) ≫ τ.app (L₁'.obj x)) ⊵ₗ
            (underlying H).obj (((pureFunctor c.pre).obj m).obj n) := by
  rw [← cancel_epi ((underlying H).map (linIso c.pre x m n).hom),
    ← cancel_mono (L₁.obj (L₁'.obj x) ⊴ₗ (e.iso m n).hom)]
  simp only [Category.assoc]
  rw [← ht' (e.iso m n).hom, reassoc_of% e.lineator, hq', ← Functor.map_comp_assoc, ht,
    Functor.map_comp_assoc, ← MonoidalLeftAction.action_exchange, reassoc_of% e.lineator,
    ← linIso_naturality_middle, reassoc_of% pureθ_carries e hF hG x m n]

/-- **The functor induced by module functors carries the horizontal composite** of what they
carry. -/
theorem carries_of_isInduced (hF' : IsModuleFunctor F) (h : c.IsInduced c' F G H)
    (hP : IsProduct c eM eN eP) (hP' : IsProduct c' eM' eN' eP') {τ : L ⟶ L₁}
    {τ' : L' ⟶ L₁'} {σ : productFunctor L L' ⟶ productFunctor L₁ L₁'}
    (hσ : ∀ x, σ.app x = L.map (τ'.app x) ≫ τ.app (L₁'.obj x))
    (hF : Carries (underlying F) eM eM' τ) (hG : Carries (underlying G) eN eN' τ') :
    Carries (underlying H) eP eP' σ := by
  obtain ⟨e⟩ := exists_inducedComparison hF' h
  intro x p
  have hA : IsRightExactLinear k (MonoidalLeftAction.actionLeft P.carrier x ⋙ underlying H) :=
    (isRightExactLinear_actionLeft P x).comp H.isRightExactLinear
  have hA' : IsRightExactLinear k (underlying H ⋙
      MonoidalLeftAction.actionLeft P'.carrier ((productFunctor L₁ L₁').obj x)) :=
    H.isRightExactLinear.comp (isRightExactLinear_actionLeft P' _)
  let γ : MonoidalLeftAction.actionLeft P.carrier x ⋙ underlying H ⟶ underlying H ⋙
      MonoidalLeftAction.actionLeft P'.carrier ((productFunctor L₁ L₁').obj x) :=
    { app := fun q => δₗ (underlying H) x q ≫ (eP'.θ x ((underlying H).obj q)).hom
      naturality := fun q q' f => by
        change (underlying H).map (x ⊴ₗ f) ≫ δₗ (underlying H) x q' ≫
            (eP'.θ x ((underlying H).obj q')).hom =
          (δₗ (underlying H) x q ≫ (eP'.θ x ((underlying H).obj q)).hom) ≫
            (productFunctor L₁ L₁').obj x ⊴ₗ (underlying H).map f
        rw [δₗ_naturality_right_assoc, Category.assoc, eP'.θ_naturality_right] }
  let γ' : MonoidalLeftAction.actionLeft P.carrier x ⋙ underlying H ⟶ underlying H ⋙
      MonoidalLeftAction.actionLeft P'.carrier ((productFunctor L₁ L₁').obj x) :=
    { app := fun q => (underlying H).map (eP.θ x q).hom ≫
        δₗ (underlying H) ((productFunctor L L').obj x) q ≫ σ.app x ⊵ₗ (underlying H).obj q
      naturality := fun q q' f => by
        change (underlying H).map (x ⊴ₗ f) ≫ (underlying H).map (eP.θ x q').hom ≫
            δₗ (underlying H) ((productFunctor L L').obj x) q' ≫
              σ.app x ⊵ₗ (underlying H).obj q' =
          ((underlying H).map (eP.θ x q).hom ≫
            δₗ (underlying H) ((productFunctor L L').obj x) q ≫
              σ.app x ⊵ₗ (underlying H).obj q) ≫
            (productFunctor L₁ L₁').obj x ⊴ₗ (underlying H).map f
        rw [← Functor.map_comp_assoc, eP.θ_naturality_right, Functor.map_comp_assoc,
          Category.assoc, Category.assoc, δₗ_naturality_right_assoc,
          MonoidalLeftAction.action_exchange] }
  refine congrArg (fun s => s.app p) (c.isRelativeDeligneProduct.natTrans_ext
    (L := P'.carrier) P'.isFiniteAbelian.abelian hA hA' (γ := γ) (γ' := γ') fun m n => ?_)
  have hp := carries_pure e hF hG x m n (eP.θ x (((pureFunctor c.pre).obj m).obj n)).hom
    (fun q => (eP'.θ x q).hom) (fun f => eP'.θ_naturality_right x f) (hP x m n)
    (hP' x ((underlying F).obj m) ((underlying G).obj n))
  rw [← hσ] at hp
  exact hp

end TransportIso

end SemisimpleModuleCat

end TensorCat

end
