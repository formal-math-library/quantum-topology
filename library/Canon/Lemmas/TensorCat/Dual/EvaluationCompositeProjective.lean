/-
Projective objects act from both sides by projective objects on the composite of the
evaluation of a duality and its dual, over any field.
-/
import Canon.Lemmas.CategoryTheory.DualEquivalence
import Canon.Lemmas.TensorCat.Dual.DeligneRetractFactor
import Canon.Lemmas.TensorCat.Dual.ProductSwap
import Canon.Lemmas.TensorCat.Dual.TwoDualizableAssembly
import Canon.Lemmas.TensorCat.Dual.ZigzagEvaluationExact
import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# The composite of the evaluation of a duality with its dual

Let `D` be a dual of a finite tensor category `C` over any field, with evaluation `ev` from
`E = C ⊠ D` to vector spaces. On every composite `Z` of `ev` and `ev.dualOp` the objects
`(P ⊙ₗ z) ⊙ᵣ Q`, for `P`, `Q` projective, are projective
(`TensorCat.FinTensorCat.projective_action_composite_evaluation`). So the evaluation is part
of an infinite chain of adjunctions
(`TensorCat.FinTensorCat.nonempty_adjunctionChain_evaluation_of_zigzags`). The field need not
be perfect: simple objects of `Z` need not be retracts of pure tensors.

* By the first zigzag `m ↦ P ⊙ₗ m` is a natural retract of `m ↦ Λ (a ⊗ S m)`, and by the
  second one, with the factors exchanged, `m ↦ Q ⊙ₗ m` is one of `m ↦ Λ' (S' m ⊗ q)`
  (`TensorCat.FinTensorCat.exists_retract_evaluation_action`).
* Taking right adjoints, and left duals in `D`, the functor `n ↦ n ⊙ᵣ Q` on `ev.dualOp` is a
  natural retract of `n ↦ B' (b ⊗ B n)`, with values in `D` and back, `b` projective
  (`TensorCat.FinTensorCat.exists_retract_dualOp_action`).
* Hence `(P ⊙ₗ z) ⊙ᵣ Q` is a retract of the image of a projective object `(a ⊠ b) ⊗ e` of
  `E`, so of a pure tensor of `Z`
  (`TensorCat.FinTensorCat.exists_retract_composite_evaluation`). Since `P` is a retract of
  `(P ⊗ ᘁP) ⊗ P` and `Q` of
  `Q ⊗ (Qᘁ ⊗ Q)`, it is then a retract of a pure tensor of two projective objects.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w

variable {k : Type w} [Field k]

attribute [local instance] FinTensorCat.rigidCategory opLinear

namespace FinTensorCat

open FinBimodCat

variable {C D E E' : FinTensorCat.{w, w, w + 1} k}

/-- If the left action of `Q` on a finite bimodule category `M` to vector spaces is a natural
retract of a right exact functor to `D`, the right tensoring with a projective object and a
right exact functor back, then the right action of `Q` on `M.dualOp` is a natural retract of a
right exact functor to `D`, the left tensoring with a projective object and a right exact
functor back. -/
theorem exists_retract_dualOp_action {M : FinBimodCat k E (vect k)} (Q : E.carrier)
    {q : D.carrier} (hq : Projective q) {S : M.carrier ⥤ D.carrier} (hS : IsRightExactLinear k S)
    {Λ : D.carrier ⥤ M.carrier} (hΛ : IsRightExactLinear k Λ)
    (r : Retract (MonoidalLeftAction.actionLeft M.carrier Q) (S ⋙ tensorRight q ⋙ Λ)) :
    ∃ (b : D.carrier) (B : M.dualOp.carrier ⥤ D.carrier) (B' : D.carrier ⥤ M.dualOp.carrier),
      Projective b ∧ IsRightExactLinear k B ∧ IsRightExactLinear k B' ∧
        Nonempty (Retract (MonoidalRightAction.actionRight M.dualOp.carrier Q)
          ((B ⋙ tensorLeft b) ⋙ B')) := by
  let _ := IsLocallyFinite.toAbelian k M.carrier
  let _ := IsLocallyFinite.toAbelian k D.carrier
  have := hS.isLeftAdjoint fun X Y => IsLocallyFinite.finite_hom (k := k) X Y
  have := hΛ.isLeftAdjoint fun X Y => IsLocallyFinite.finite_hom (k := k) X Y
  have := hS.1
  have := hS.2.1
  have := hΛ.1
  have := hΛ.2.1
  let adjS := Adjunction.ofIsLeftAdjoint S
  let adjΛ := Adjunction.ofIsLeftAdjoint Λ
  let SR := S.rightAdjoint
  let ΛR := Λ.rightAdjoint
  -- the retract of the right adjoints
  let adjQ := actionLeftAdjunction M.carrier (ᘁQ : E.carrier) Q
  let adjK := adjS.comp ((tensorRightAdjunction q qᘁ).comp adjΛ)
  let r' : Retract (MonoidalLeftAction.actionLeft M.carrier (ᘁQ : E.carrier))
      ((ΛR ⋙ tensorRight qᘁ) ⋙ SR) :=
    { i := conjugateEquiv adjQ adjK r.r
      r := conjugateEquiv adjK adjQ r.i
      retract := by rw [conjugateEquiv_comp, r.retract, conjugateEquiv_id] }
  -- right exactness
  let L := opLeftDual D.carrier
  let L' := opRightDual D.carrier
  have hL : IsRightExactLinear k L :=
    ⟨inferInstance, ⟨fun {X Y} f r => leftAdjointMate_smul k r f.unop⟩, inferInstance⟩
  have hL' : IsRightExactLinear k L' :=
    ⟨inferInstance, ⟨fun {X Y} f r => Quiver.Hom.unop_inj (by
      change (r • f)ᘁ = r • fᘁ
      simp [rightAdjointMate])⟩, inferInstance⟩
  have hop : ∀ {A A' : Type (w + 1)} [Category.{w} A] [Preadditive A] [Linear k A]
      [Category.{w} A'] [Preadditive A'] [Linear k A'] {F : A ⥤ A'} {G : A' ⥤ A},
      (F ⊣ G) → ∀ [HasFiniteBiproducts A] [F.Additive] [F.Linear k],
        IsRightExactLinear k G.op := by
    intro A A' _ _ _ _ _ _ F G adj _ _ _
    have := adj.right_adjoint_additive
    have := linear_rightAdjoint (k := k) adj
    have : PreservesLimitsOfSize.{0, 0} G := adj.rightAdjoint_preservesLimits
    have : PreservesFiniteLimits G := ⟨fun _ _ _ => inferInstance⟩
    exact ⟨inferInstance, op_linear k _, preservesFiniteColimits_op _⟩
  have : HasFiniteBiproducts M.carrier := Abelian.hasFiniteBiproducts
  have : HasFiniteBiproducts D.carrier := Abelian.hasFiniteBiproducts
  let b : D.carrier :=
    @HasLeftDual.leftDual D.carrier _ _ qᘁ (LeftRigidCategory.leftDual _)
  let e : (tensorRight qᘁ).op ≅ L ⋙ tensorLeft b ⋙ L' :=
    (Functor.rightUnitor _).symm ≪≫
      Functor.isoWhiskerLeft _ (leftDualEquivalence D.carrier).unitIso ≪≫
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (tensorRightOpLeftDualIso (qᘁ : D.carrier)) L' ≪≫
            Functor.associator L (tensorLeft b) L'
  let e' : ((ΛR ⋙ tensorRight qᘁ) ⋙ SR).op ≅
      ((ΛR.op ⋙ L) ⋙ tensorLeft b) ⋙ L' ⋙ SR.op :=
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft ΛR.op e) SR.op
  refine ⟨b, ΛR.op ⋙ L, L' ⋙ SR.op, ?_, (hop adjΛ).comp hL, hL'.comp (hop adjS), ⟨?_⟩⟩
  · exact Projective.of_iso (@rightLeftDualIso _ _ _ q _ (LeftRigidCategory.leftDual _)).symm hq
  · exact
      { i := NatTrans.op r'.r ≫ e'.hom
        r := e'.inv ≫ NatTrans.op r'.i
        retract := (Category.assoc _ _ _).trans ((congrArg (fun t => NatTrans.op r'.r ≫ t)
          (e'.hom_inv_id_assoc _)).trans (congrArg NatTrans.op r'.retract)) }

/-- On a composite `Z` of `M` and `N` along vector spaces the functors
`z ↦ (P ⊙ₗ z) ⊙ᵣ Q` are given on pure tensors by `(m, n) ↦ (P ⊙ₗ m) ⊠ (n ⊙ᵣ Q)`, naturally. -/
theorem exists_action_obj_obj_iso {A B : FinTensorCat.{w, w, w + 1} k}
    {M : FinBimodCat k A (vect k)} {N : FinBimodCat k (vect k) B} {Z : FinBimodCat k A B}
    (c : Composite M N Z) (P : A.carrier) (Q : B.carrier) :
    ∃ e : ∀ m n, (P ⊙ₗ (c.functor.functor.obj m).obj n) ⊙ᵣ Q ≅
        (c.functor.functor.obj (P ⊙ₗ m)).obj (n ⊙ᵣ Q),
      ∀ {m m'} {n n'} (f : m ⟶ m') (g : n ⟶ n'),
        (P ⊴ₗ ((c.functor.functor.map f).app n ≫ (c.functor.functor.obj m').map g)) ⊵ᵣ Q ≫
            (e m' n').hom =
          (e m n).hom ≫ (c.functor.functor.map (P ⊴ₗ f)).app (n ⊙ᵣ Q) ≫
            (c.functor.functor.obj (P ⊙ₗ m')).map (g ⊵ᵣ Q) := by
  let e₁ : ∀ m n, P ⊙ₗ (c.functor.functor.obj m).obj n ≅
      (c.functor.functor.obj (P ⊙ₗ m)).obj n :=
    fun m n => Functor.LeftLinear.μₗIso (c.functor.functor.flip.obj n) P m
  let e₂ : ∀ m' n, (c.functor.functor.obj m').obj n ⊙ᵣ Q ≅
      (c.functor.functor.obj m').obj (n ⊙ᵣ Q) :=
    fun m' n => Functor.RightLinear.μᵣIso (c.functor.functor.obj m') n Q
  have hf₁ : ∀ {m m'} (f : m ⟶ m') n, P ⊴ₗ (c.functor.functor.map f).app n ≫ (e₁ m' n).hom =
      (e₁ m n).hom ≫ (c.functor.functor.map (P ⊴ₗ f)).app n := fun f n =>
    Functor.LaxLeftLinear.μₗ_naturality_right (c.functor.functor.flip.obj n) P f
  have hg₁ : ∀ m {n n'} (g : n ⟶ n'), P ⊴ₗ (c.functor.functor.obj m).map g ≫ (e₁ m n').hom =
      (e₁ m n).hom ≫ (c.functor.functor.obj (P ⊙ₗ m)).map g := fun m {n n'} g =>
    ((Iso.eq_comp_inv (e₁ m n')).1 (((congrArg (fun t => (e₁ m n).hom ≫ t)
      (c.isBimoduleBalanced.1 P m g)).trans (Iso.hom_inv_id_assoc (e₁ m n) _)).symm.trans
        (Category.assoc _ _ _).symm))
  have hf₂ : ∀ {m m'} (f : m ⟶ m') n, (c.functor.functor.map f).app n ⊵ᵣ Q ≫ (e₂ m' n).hom =
      (e₂ m n).hom ≫ (c.functor.functor.map f).app (n ⊙ᵣ Q) := fun {m m'} f n =>
    ((Iso.eq_comp_inv (e₂ m' n)).1 (((congrArg (fun t => (e₂ m n).hom ≫ t)
      (c.isBimoduleBalanced.2.1 f n Q)).trans (Iso.hom_inv_id_assoc (e₂ m n) _)).symm.trans
        (Category.assoc _ _ _).symm))
  have hg₂ : ∀ m {n n'} (g : n ⟶ n'), (c.functor.functor.obj m).map g ⊵ᵣ Q ≫ (e₂ m n').hom =
      (e₂ m n).hom ≫ (c.functor.functor.obj m).map (g ⊵ᵣ Q) := fun m {n n'} g =>
    Functor.LaxRightLinear.μᵣ_naturality_left (c.functor.functor.obj m) g Q
  refine ⟨fun m n => (MonoidalRightAction.actionRight Z.carrier Q).mapIso (e₁ m n) ≪≫ e₂ _ n,
    fun {m m' n n'} f g => ?_⟩
  simp only [Category.assoc, MonoidalLeftAction.actionHomRight_comp,
    MonoidalRightAction.comp_actionHomLeft]
  let R := MonoidalRightAction.actionRight Z.carrier Q
  have s₁ := comm_square_comp ((R.map_comp _ _).symm.trans ((congrArg R.map (hg₁ m' g)).trans
    (R.map_comp _ _))) (hg₂ (P ⊙ₗ m') g)
  have s₀ := comm_square_comp ((R.map_comp _ _).symm.trans ((congrArg R.map (hf₁ f n)).trans
    (R.map_comp _ _))) (hf₂ (P ⊴ₗ f) n)
  exact (congrArg (fun t => R.map (P ⊴ₗ (c.functor.functor.map f).app n) ≫ t) s₁).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ _) s₀).trans
      (Category.assoc _ _ _)))

/-- For projective objects `p₀`, `q₀` of `C ⊠ D`, on a composite `Z` of the evaluation of a
duality and its dual every object `(p₀ ⊙ₗ z) ⊙ᵣ q₀` is a retract of a pure tensor. -/
theorem exists_retract_composite_evaluation {P : Product C D E} {P' : Product D C E'}
    {ev : FinBimodCat k E (vect k)} {coev : FinBimodCat k (vect k) E'}
    (hz : ∃ (W : FinTensorCat.{w, w, w + 1} k) (T : Product C E' W) (T' : Product E C W)
      (U : Product C (vect k) C) (U' : Product (vect k) C C)
      (I : FinBimodCat k C W) (J : FinBimodCat k W C) (Z : FinBimodCat k C C),
      Product.IsAssociative P P' T T' ∧ U.IsRightUnit ∧ U'.IsLeftUnit ∧
        Nonempty (ExternalProduct (regular C) coev U T I) ∧
          Nonempty (ExternalProduct ev (regular C) T' U' J) ∧
            Nonempty (Composite I J Z) ∧ Nonempty (Bicategory.Equivalence Z (regular C)))
    (hz' : ∃ (W : FinTensorCat.{w, w, w + 1} k) (T : Product D E W) (T' : Product E' D W)
      (U : Product D (vect k) D) (U' : Product (vect k) D D)
      (I : FinBimodCat k D W) (J : FinBimodCat k W D) (Z : FinBimodCat k D D),
      Product.IsAssociative P' P T T' ∧ U.IsRightUnit ∧ U'.IsLeftUnit ∧
        Nonempty (ExternalProduct coev (regular D) U' T' I) ∧
          Nonempty (ExternalProduct (regular D) ev T U J) ∧
            Nonempty (Composite I J Z) ∧ Nonempty (Bicategory.Equivalence Z (regular D)))
    {Z : FinBimodCat k E E} (c : Composite ev ev.dualOp Z) (p₀ q₀ : E.carrier) (z : Z.carrier)
    (hp₀ : Projective p₀) (hq₀ : Projective q₀) :
    ∃ m n, Nonempty (Retract ((p₀ ⊙ₗ z) ⊙ᵣ q₀) ((c.functor.functor.obj m).obj n)) := by
  -- factorizations through `C` and, with the factors exchanged, through `D`
  obtain ⟨K, Λ, ν, ρ, hK, hΛ, hνρ, ⟨a, S, ha, hS, ⟨eK⟩⟩, -⟩ :=
    exists_retract_evaluation_action hz hz' p₀ hp₀
  obtain ⟨W, T, T', U, U', I, J, Y, hT, hU, hU', ⟨eI⟩, ⟨eJ⟩, ⟨cY⟩, ⟨Φ⟩⟩ := hz
  obtain ⟨W₂, T₂, T₂', U₂, U₂', I₂, J₂, Y₂, hT₂, hU₂, hU₂', ⟨eI₂⟩, ⟨eJ₂⟩, ⟨cY₂⟩, ⟨Φ₂⟩⟩ := hz'
  obtain ⟨K₂, Λ₂, ν₂, ρ₂, -, hΛ₂, hνρ₂, -, q, S₂, hq, hS₂, ⟨eK₂⟩⟩ :=
    exists_retract_evaluation_action (P := P.swap) (P' := P'.swap) (coev := coev)
      ⟨W₂, T₂'.swap, T₂.swap, U₂'.swap, U₂.swap, I₂, J₂, Y₂, hT₂.swap, hU₂'.swap, hU₂.swap,
        ⟨eI₂.swap⟩, ⟨eJ₂.swap⟩, ⟨cY₂⟩, ⟨Φ₂⟩⟩
      ⟨W, T'.swap, T.swap, U'.swap, U.swap, I, J, Y, hT.swap, hU'.swap, hU.swap,
        ⟨eI.swap⟩, ⟨eJ.swap⟩, ⟨cY⟩, ⟨Φ⟩⟩ q₀ hq₀
  let j := Functor.isoWhiskerRight eK₂ Λ₂
  obtain ⟨b, B, B', hb, hB, hB', ⟨r'⟩⟩ := exists_retract_dualOp_action q₀ hq hS₂ hΛ₂
    { i := ν₂ ≫ j.hom
      r := j.inv ≫ ρ₂
      retract := by rw [Category.assoc, Iso.hom_inv_id_assoc, hνρ₂] }
  -- the functors to `E` and back
  have hP := P.isDeligneTensorProduct.isRightExactBilinear
  have hc := c.functor.isRightExactBilinear
  obtain ⟨Ψ, eΨ, hΨ, heΨ⟩ := c.isDeligneTensorProduct_vect.exists_functor_app
    E.isFiniteAbelian.abelian
    (S ⋙ Functor.curry.obj P.functor ⋙
      (Functor.whiskeringLeft ev.dualOp.carrier D.carrier E.carrier).obj B)
    ⟨fun m => hB.comp (hP.1 (S.obj m)), fun n => hS.comp (hP.2 (B.obj n))⟩
  obtain ⟨G', eG', hG', heG'⟩ := P.isDeligneTensorProduct.exists_functor_app
    Z.isFiniteAbelian.abelian
    (Λ ⋙ c.functor.functor ⋙
      (Functor.whiskeringLeft D.carrier ev.dualOp.carrier Z.carrier).obj B')
    ⟨fun m => hB'.comp (hc.1 (Λ.obj m)), fun n => hΛ.comp (hc.2 (B'.obj n))⟩
  let x' : E.carrier := P.functor.obj (a, b)
  have hx' : Projective x' := P.isDeligneTensorProduct.projective_obj_obj ha hb
  let eG : ∀ m n, (Ψ ⋙ tensorLeft x').obj ((c.functor.functor.obj m).obj n) ≅
      P.functor.obj (K.obj m, b ⊗ B.obj n) := fun m n =>
    (tensorLeft x').mapIso (eΨ m n) ≪≫
      Functor.Monoidal.μIso P.functor (a, b) (S.obj m, B.obj n) ≪≫
        P.functor.mapIso ((eK.app m).symm.prod (Iso.refl (b ⊗ B.obj n)))
  obtain ⟨eH, heH⟩ := exists_action_obj_obj_iso c p₀ q₀
  obtain ⟨R⟩ := c.isDeligneTensorProduct_vect.nonempty_retract_obj
    (T' := Functor.curry.obj P.functor) (A := K) (A' := Λ) (B := B ⋙ tensorLeft b) (B' := B')
    (U := MonoidalLeftAction.actionLeft ev.carrier p₀)
    (V := MonoidalRightAction.actionRight ev.dualOp.carrier q₀)
    { i := ν, r := ρ, retract := hνρ } r'
    (H := MonoidalLeftAction.actionLeft Z.carrier p₀ ⋙
      MonoidalRightAction.actionRight Z.carrier q₀)
    ((Z.leftAction_bilinear.1 p₀).comp (Z.rightAction_bilinear.1 q₀))
    (G := Ψ ⋙ tensorLeft x') (hΨ.comp (E.tensor_bilinear.1 x')) hG'
    eH heH eG (fun {m m' n n'} f g => by
      have h₁ := heΨ f g
      have h₂ : x' ◁ (P.functor.map (Prod.mkHom (S.map f) (B.map g))) ≫
            Functor.LaxMonoidal.μ P.functor (a, b) (S.obj m', B.obj n') =
          Functor.LaxMonoidal.μ P.functor (a, b) (S.obj m, B.obj n) ≫
            P.functor.map (Prod.mkHom (a ◁ S.map f) (b ◁ B.map g)) :=
        Functor.LaxMonoidal.μ_natural_right P.functor (a, b) (Prod.mkHom (S.map f) (B.map g))
      have hc : ∀ {c₁ c₂ : C.carrier} {d₁ d₂ : D.carrier} (u : c₁ ⟶ c₂) (v : d₁ ⟶ d₂),
          P.functor.map (Prod.mkHom u (𝟙 d₁)) ≫ P.functor.map (Prod.mkHom (𝟙 c₂) v) =
            P.functor.map (Prod.mkHom u v) := fun u v => by
        rw [← Functor.map_comp]; simp
      have h₃ : P.functor.map (Prod.mkHom (a ◁ S.map f) (b ◁ B.map g)) ≫
            P.functor.map (Prod.mkHom (eK.inv.app m') (𝟙 _)) =
          P.functor.map (Prod.mkHom (eK.inv.app m) (𝟙 _)) ≫
            P.functor.map (Prod.mkHom (K.map f) (b ◁ B.map g)) := by
        rw [← Functor.map_comp, ← Functor.map_comp]
        exact congrArg P.functor.map (Prod.ext (eK.inv.naturality f)
          ((Category.comp_id _).trans (Category.id_comp _).symm))
      have h₁' := congrArg (fun t => x' ◁ t)
        (h₁.trans (congrArg (fun t => (eΨ m n).hom ≫ t) (hc (S.map f) (B.map g))))
      simp only [MonoidalCategory.whiskerLeft_comp] at h₁'
      exact (comm_square_comp h₁' (comm_square_comp h₂ h₃)).trans
        (congrArg (fun t => (eG m n).hom ≫ t) (hc (K.map f) (b ◁ B.map g)).symm))
    eG' heG' z
  -- `x' ⊗ Ψ z` is projective, so a retract of a pure tensor
  have hGz : Projective ((Ψ ⋙ tensorLeft x').obj z) :=
    projective_rightActionObj (D := E.carrier) (q := x') (Ψ.obj z)
  obtain ⟨p, d, s, r, -, -, hsr⟩ :=
    P.isDeligneTensorProduct.exists_retract_of_projective _ hGz
  exact ⟨Λ.obj p, B'.obj d, ⟨R.trans (((Retract.mk s r hsr).map G').trans
    (Retract.ofIso (eG' p d)))⟩⟩

/-- **Projective objects act on the composite of the evaluation and its dual by projective
objects, from both sides**, over any field. -/
theorem projective_action_composite_evaluation {P : Product C D E} {P' : Product D C E'}
    {ev : FinBimodCat k E (vect k)} {coev : FinBimodCat k (vect k) E'}
    (hz : ∃ (W : FinTensorCat.{w, w, w + 1} k) (T : Product C E' W) (T' : Product E C W)
      (U : Product C (vect k) C) (U' : Product (vect k) C C)
      (I : FinBimodCat k C W) (J : FinBimodCat k W C) (Z : FinBimodCat k C C),
      Product.IsAssociative P P' T T' ∧ U.IsRightUnit ∧ U'.IsLeftUnit ∧
        Nonempty (ExternalProduct (regular C) coev U T I) ∧
          Nonempty (ExternalProduct ev (regular C) T' U' J) ∧
            Nonempty (Composite I J Z) ∧ Nonempty (Bicategory.Equivalence Z (regular C)))
    (hz' : ∃ (W : FinTensorCat.{w, w, w + 1} k) (T : Product D E W) (T' : Product E' D W)
      (U : Product D (vect k) D) (U' : Product (vect k) D D)
      (I : FinBimodCat k D W) (J : FinBimodCat k W D) (Z : FinBimodCat k D D),
      Product.IsAssociative P' P T T' ∧ U.IsRightUnit ∧ U'.IsLeftUnit ∧
        Nonempty (ExternalProduct coev (regular D) U' T' I) ∧
          Nonempty (ExternalProduct (regular D) ev T U J) ∧
            Nonempty (Composite I J Z) ∧ Nonempty (Bicategory.Equivalence Z (regular D)))
    {Z : FinBimodCat k E E} (c : Composite ev ev.dualOp Z) (p₀ q₀ : E.carrier) (z : Z.carrier)
    (hp₀ : Projective p₀) (hq₀ : Projective q₀) : Projective ((p₀ ⊙ₗ z) ⊙ᵣ q₀) := by
  have hev := projective_evaluation_action_of_zigzags hz hz'
  have hN := ev.projective_dualOp_actionObj hev
  obtain ⟨m, n, ⟨R⟩⟩ := exists_retract_composite_evaluation hz hz' c p₀ q₀ z hp₀ hq₀
  let p₁ : E.carrier := p₀ ⊗ ᘁp₀
  let q₁ : E.carrier := q₀ᘁ ⊗ q₀
  have hp₁ : Projective p₁ := projective_rightActionObj (D := E.carrier) (q := p₀) (ᘁp₀)
  have hq₁ : Projective q₁ := Ostrik.projective_actionObj (B := E.carrier) (q := q₀) q₀ᘁ
  let rp : Retract p₀ (p₁ ⊗ p₀) :=
    { i := (ρ_ p₀).inv ≫ p₀ ◁ η_ (ᘁp₀) p₀ ≫ (α_ _ _ _).inv
      r := ε_ (ᘁp₀) p₀ ▷ p₀ ≫ (λ_ p₀).hom
      retract := by simp [ExactPairing.coevaluation_evaluation_assoc] }
  let rq : Retract q₀ (q₀ ⊗ q₁) :=
    { i := (λ_ q₀).inv ≫ η_ q₀ q₀ᘁ ▷ q₀ ≫ (α_ _ _ _).hom
      r := q₀ ◁ ε_ q₀ q₀ᘁ ≫ (ρ_ q₀).hom
      retract := by simp [ExactPairing.evaluation_coevaluation_assoc] }
  let F := MonoidalLeftAction.actionLeft Z.carrier p₁ ⋙
    MonoidalRightAction.actionRight Z.carrier q₁
  let i : ((p₁ ⊗ p₀ : E.carrier) ⊙ₗ z) ⊙ᵣ (q₀ ⊗ q₁ : E.carrier) ≅ F.obj ((p₀ ⊙ₗ z) ⊙ᵣ q₀) :=
    (MonoidalRightAction.actionRight Z.carrier (q₀ ⊗ q₁ : E.carrier)).mapIso (αₗ p₁ p₀ z) ≪≫
      αᵣ (p₁ ⊙ₗ p₀ ⊙ₗ z) q₀ q₁ ≪≫ (MonoidalRightAction.actionRight Z.carrier q₁).mapIso
        (BimoduleCategory.middleAssocIso p₁ (p₀ ⊙ₗ z) q₀)
  let rpz : Retract ((p₀ ⊙ₗ z) ⊙ᵣ q₀) (((p₁ ⊗ p₀ : E.carrier) ⊙ₗ z) ⊙ᵣ q₀) :=
    rp.map ((MonoidalLeftAction.curriedAction E.carrier Z.carrier).flip.obj z ⋙
      MonoidalRightAction.actionRight Z.carrier q₀)
  let rqz : Retract (((p₁ ⊗ p₀ : E.carrier) ⊙ₗ z) ⊙ᵣ q₀)
      (((p₁ ⊗ p₀ : E.carrier) ⊙ₗ z) ⊙ᵣ (q₀ ⊗ q₁ : E.carrier)) :=
    rq.map ((MonoidalRightAction.curriedAction E.carrier Z.carrier).flip.obj _)
  exact (rpz.trans (rqz.trans ((Retract.ofIso i).trans (R.map F)))).projective
    (p := c.projective_action_obj_obj p₁ q₁ m n (hev p₁ m hp₁) (hN n q₁ hq₁))

/-- The evaluation of a duality is part of an infinite chain of adjunctions of 1-morphisms,
over any field. -/
theorem nonempty_adjunctionChain_evaluation_of_zigzags {P : Product C D E}
    {P' : Product D C E'} {ev : FinBimodCat k E (vect k)} {coev : FinBimodCat k (vect k) E'}
    (hz : ∃ (W : FinTensorCat.{w, w, w + 1} k) (T : Product C E' W) (T' : Product E C W)
      (U : Product C (vect k) C) (U' : Product (vect k) C C)
      (I : FinBimodCat k C W) (J : FinBimodCat k W C) (Z : FinBimodCat k C C),
      Product.IsAssociative P P' T T' ∧ U.IsRightUnit ∧ U'.IsLeftUnit ∧
        Nonempty (ExternalProduct (regular C) coev U T I) ∧
          Nonempty (ExternalProduct ev (regular C) T' U' J) ∧
            Nonempty (Composite I J Z) ∧ Nonempty (Bicategory.Equivalence Z (regular C)))
    (hz' : ∃ (W : FinTensorCat.{w, w, w + 1} k) (T : Product D E W) (T' : Product E' D W)
      (U : Product D (vect k) D) (U' : Product (vect k) D D)
      (I : FinBimodCat k D W) (J : FinBimodCat k W D) (Z : FinBimodCat k D D),
      Product.IsAssociative P' P T T' ∧ U.IsRightUnit ∧ U'.IsLeftUnit ∧
        Nonempty (ExternalProduct coev (regular D) U' T' I) ∧
          Nonempty (ExternalProduct (regular D) ev T U J) ∧
            Nonempty (Composite I J Z) ∧ Nonempty (Bicategory.Equivalence Z (regular D))) :
    Nonempty (AdjunctionChain ev) := by
  obtain ⟨Dp⟩ := ev.nonempty_dualPairing_dualOp (projective_evaluation_action_of_zigzags hz hz')
  exact (Dp.nonempty_adjunctionChain_of_projective fun c P Q z hP hQ =>
    projective_action_composite_evaluation hz hz' c P Q z hP hQ).1

end FinTensorCat

end TensorCat
