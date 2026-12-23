import Canon.Lemmas.SimplicialPresheaf.SmoothGammaDay

/-!
# Day convolution with a representable

On `A × Γ × Q` let `Y(a, i, q)` be the levelwise discrete representable, with `a` and `q` initial.
The Day convolution of `Y(a, i, q)` and `Y(c, j, r)` is `Y(c, i ∧ j, r)`, and the internal hom out of
`Y(a, i, q)` is the shift by `i`.
-/

open CategoryTheory Limits MonoidalCategory Opposite Simplicial

noncomputable section

namespace CategoryTheory.SmoothGammaPresheaf

variable {A : Type} [SmallCategory A] {Q : Type} [SmallCategory Q]

variable (A Q) in
/-- `(c, j, q) ↦ (c, i ∧ j, q)`. -/
def smashWith (i : FinPointed) : (A × FinPointed) × Q ⥤ (A × FinPointed) × Q :=
  ((𝟭 A).prod (Prod.sectR i FinPointed ⋙ FinPointed.smash)).prod (𝟭 Q)

/-- Maps of pairs out of `Y(a, i, q)` and `X` are the maps from `X` to the shift by `i`. -/
def reprPairing {a : A} (ha : IsInitial a) (i : FinPointed) {q : Q} (hq : IsInitial q)
    (X C : (A × FinPointed) × Q ⥤ SSet.{0}) :
    (pairs (discreteCorepr ((a, i), q)) X ⟶ smashPairs Q ⋙ C) ≃ (X ⟶ smashWith A Q i ⋙ C) where
  toFun β :=
    { app := fun x =>
        { app := fun n => ↾fun ξ => pairValue β x.1.1 i x.1.2 x.2
            (Prod.mkHom (Prod.mkHom (ha.to _) (𝟙 i)) (hq.to _)) ξ
          naturality := fun n n' g => by
            ext ξ
            exact pairValue_simplicial β x.1.1 i x.1.2 x.2 g _ ξ }
      naturality := fun x x' u => by
        ext n ξ
        refine Eq.trans (congrArg (fun b => pairValue β x'.1.1 i x'.1.2 x'.2 b
          ((X.map u).app n ξ)) ?_) (pairValue_natural β u.1.1 (𝟙 i) u.1.2 u.2 _ ξ)
        exact _root_.Prod.ext (_root_.Prod.ext (ha.hom_ext _ _) (Category.comp_id _).symm)
          (hq.hom_ext _ _) }
  invFun φ :=
    { app := fun p =>
        { app := fun n => ↾fun fξ => (C.map (Prod.mkHom (Prod.mkHom (𝟙 p.1.1)
            (FinPointed.smash.map (Prod.mkHom fξ.1.1.2 (𝟙 p.1.2.2)))) (𝟙 p.2))).app n
              ((φ.app ((p.1.1, p.1.2.2), p.2)).app n fξ.2)
          naturality := fun n n' g => by
            ext ⟨f, ξ⟩
            exact ConcreteCategory.congr_hom ((φ.app ((p.1.1, p.1.2.2), p.2) ≫
              C.map (Prod.mkHom (Prod.mkHom (𝟙 p.1.1) (FinPointed.smash.map
                (Prod.mkHom f.1.2 (𝟙 p.1.2.2)))) (𝟙 p.2))).naturality g) ξ }
      naturality := fun p p' u => by
        ext n ⟨f, ξ⟩
        let v : ((p.1.1, p.1.2.2), p.2) ⟶ ((p'.1.1, p'.1.2.2), p'.2) :=
          Prod.mkHom (Prod.mkHom u.1.1 u.1.2.2) u.2
        refine (congrArg ((C.map _).app n) (ConcreteCategory.congr_hom
          (NatTrans.congr_app (φ.naturality v) n) ξ)).trans ?_
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app (C.map_comp
          ((smashWith A Q i).map v) _) n) _).symm.trans ((ConcreteCategory.congr_hom
            (NatTrans.congr_app (congrArg C.map ?_) n) _).trans
              (ConcreteCategory.congr_hom (NatTrans.congr_app (C.map_comp _
                ((smashPairs Q).map u)) n) _))
        refine _root_.Prod.ext (_root_.Prod.ext ?_ ?_) ?_
        · exact (Category.comp_id _).trans (Category.id_comp _).symm
        · refine (FinPointed.smash.map_comp _ _).symm.trans
            ((congrArg FinPointed.smash.map ?_).trans (FinPointed.smash.map_comp _ _))
          exact _root_.Prod.ext (Category.id_comp _)
            ((Category.comp_id _).trans (Category.id_comp _).symm)
        · exact (Category.comp_id _).trans (Category.id_comp _).symm }
  left_inv β := by
    ext p n ⟨f, ξ⟩
    refine (pairValue_natural β (𝟙 p.1.1) f.1.2 (𝟙 p.1.2.2) (𝟙 p.2) _ ξ).symm.trans ?_
    refine congrArg₂ (pairValue β p.1.1 p.1.2.1 p.1.2.2 p.2) ?_
      (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_id _) n) ξ)
    exact _root_.Prod.ext (_root_.Prod.ext (ha.hom_ext _ _) (Category.id_comp _)) (hq.hom_ext _ _)
  right_inv φ := by
    ext x n ξ
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app ((congrArg C.map ?_).trans
      (C.map_id _)) n) _)
    exact _root_.Prod.ext (_root_.Prod.ext rfl (FinPointed.smash.map_id _)) rfl

/-- The internal hom out of `Y(a, i, q)` is the shift by `i`. -/
def internalHomReprIso {a : A} (ha : IsInitial a) (i : FinPointed) {q : Q} (hq : IsInitial q)
    (C : (A × FinPointed) × Q ⥤ SSet.{0}) :
    ((internalHom Q).obj (op (discreteCorepr ((a, i), q)))).obj C ≅ smashWith A Q i ⋙ C :=
  Yoneda.ext _ _ (fun η => reprPairing ha i hq _ C (uncurry η))
    (fun φ => curry ((reprPairing ha i hq _ C).symm φ))
    (fun η => by
      rw [Equiv.symm_apply_apply]
      exact pairingEquiv.apply_symm_apply η)
    (fun φ => (congrArg (reprPairing ha i hq _ C) (pairingEquiv.symm_apply_apply _)).trans
      (Equiv.apply_symm_apply _ _))
    fun f g => by
      rw [uncurry_comp_left]
      rfl

/-- Maps out of the representable of `x` are the vertices at `x`. -/
def coreprEquiv {J : Type} [SmallCategory J] (x : J) (Z : J ⥤ SSet.{0}) :
    (discreteCorepr x ⟶ Z) ≃ (Z.obj x) _⦋0⦌ where
  toFun φ := (φ.app x).app (op ⦋0⦌) (𝟙 x)
  invFun v :=
    { app := fun y =>
        { app := fun n => ↾fun f =>
            (Z.map f).app n ((Z.obj x).map (SimplexCategory.isTerminalZero.from n.unop).op v)
          naturality := fun m n g => by
            ext f
            change (Z.map f).app n _ = (Z.obj y).map g ((Z.map f).app m _)
            rw [← NatTrans.naturality_apply, ← Functor.map_comp_apply]
            exact congrArg (fun θ => (Z.map f).app n ((Z.obj x).map θ v))
              (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)) }
      naturality := fun y z g => by
        ext n f
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (Z.map_comp f g) n) _ }
  left_inv φ := by
    ext y n f
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality f) n) (𝟙 x)
    have h₂ := ConcreteCategory.congr_hom
      ((φ.app x).naturality (SimplexCategory.isTerminalZero.from n.unop).op) (𝟙 x)
    exact ((congrArg ((φ.app y).app n) (Category.id_comp f).symm).trans
      (h₁.trans (congrArg ((Z.map f).app n) h₂))).symm
  right_inv v := by
    have e₁ : SimplexCategory.isTerminalZero.from (⦋0⦌ : SimplexCategory) = 𝟙 _ :=
      SimplexCategory.isTerminalZero.hom_ext _ _
    change (Z.map (𝟙 x)).app _ ((Z.obj x).map (SimplexCategory.isTerminalZero.from ⦋0⦌).op v) = v
    rw [e₁, op_id, Functor.map_id_apply]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (Z.map_id x) _) v

/-- Maps out of the Day convolution of `Y(a, i, q)` and `Y(x)`. -/
def dayReprHomEquiv {a : A} (ha : IsInitial a) (i : FinPointed) {q : Q} (hq : IsInitial q)
    (x : (A × FinPointed) × Q) (C : (A × FinPointed) × Q ⥤ SSet.{0}) :
    (((dayTensor Q).obj (discreteCorepr ((a, i), q))).obj (discreteCorepr x) ⟶ C) ≃
      (discreteCorepr ((smashWith A Q i).obj x) ⟶ C) :=
  (((smashPairs Q).lanAdjunction SSet.{0}).homEquiv _ C).trans
    ((reprPairing ha i hq _ C).trans ((coreprEquiv x _).trans (coreprEquiv _ C).symm))

/-- `Y(a, i, q) ⊗ Y(c, j, r) = Y(c, i ∧ j, r)`. -/
def dayTensorReprIso {a : A} (ha : IsInitial a) (i : FinPointed) {q : Q} (hq : IsInitial q)
    (x : (A × FinPointed) × Q) :
    ((dayTensor Q).obj (discreteCorepr ((a, i), q))).obj (discreteCorepr x) ≅
      discreteCorepr ((smashWith A Q i).obj x) :=
  (Coyoneda.ext _ _ (dayReprHomEquiv ha i hq x _).symm (dayReprHomEquiv ha i hq x _)
    (Equiv.apply_symm_apply _) (Equiv.symm_apply_apply _) fun f g => by
      let e {C : (A × FinPointed) × Q ⥤ SSet.{0}} := ((smashPairs Q).lanAdjunction SSet.{0}).homEquiv
        (pairs (discreteCorepr ((a, i), q)) (discreteCorepr x)) C
      have h : coreprEquiv _ _ (dayReprHomEquiv ha i hq x _ f) =
        coreprEquiv x _ (reprPairing ha i hq _ _ (e f)) := Equiv.apply_symm_apply _ _
      refine (coreprEquiv _ _).injective ((Equiv.apply_symm_apply _ _).trans ?_)
      refine (congrArg (fun β => coreprEquiv x _ (reprPairing ha i hq _ _ β))
        (((smashPairs Q).lanAdjunction SSet.{0}).homEquiv_naturality_right f g)).trans ?_
      exact congrArg ((g.app _).app (op ⦋0⦌)) h.symm).symm

end CategoryTheory.SmoothGammaPresheaf
