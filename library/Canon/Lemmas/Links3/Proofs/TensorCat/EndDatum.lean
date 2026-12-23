import Canon.Bridge.Proofs.TensorCat.TC.Cells
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Spine.EndDatum

/-!
# End data and bimodule categories

An end datum at the point of a collage, as in `Canon.EndDatum`, is the same thing as a monoidal
category and a bimodule category over the monoidal category of the point and over it, as in
`TensorCat.BimoduleCategory`, all of whose operations are right exact linear in each variable.
-/

noncomputable section

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction
open TensorCat.BimoduleCategory

namespace Published3.Links.EndDatum

universe w

variable {k : Type w} [Field k] {V : Canon.Collage k PUnit.{1}}

attribute [local instance] Canon.Collage.monoidal

variable (V) in
/-- The monoidal category of the point of a collage. -/
abbrev Point : Type w := V.Cell PUnit.unit PUnit.unit le_rfl

variable (D : Canon.EndDatum V)

/-- The monoidal structure on the category of the end. -/
@[implicit_reducible]
def monoidal : MonoidalCategory D.last.Obj :=
  letI : MonoidalCategoryStruct D.last.Obj :=
    { tensorObj := fun t s ↦ (D.mul.obj t).obj s
      whiskerLeft := fun t _ _ g ↦ (D.mul.obj t).map g
      whiskerRight := fun f s ↦ (D.mul.map f).app s
      tensorUnit := D.unit
      associator := D.mulAssoc
      leftUnitor := fun t ↦ D.mulLeftUnitor.app t
      rightUnitor := fun t ↦ D.mulRightUnitor.app t }
  { tensorHom_def := fun _ _ ↦ rfl
    id_tensorHom_id := fun t s ↦ by
      change (D.mul.map (𝟙 t)).app s ≫ (D.mul.obj t).map (𝟙 s) = 𝟙 ((D.mul.obj t).obj s)
      simp
    tensorHom_comp_tensorHom := fun {t₁ s₁ r₁ t₂ s₂ r₂} f₁ f₂ g₁ g₂ ↦ by
      change ((D.mul.map f₁).app t₂ ≫ (D.mul.obj s₁).map f₂) ≫
        (D.mul.map g₁).app s₂ ≫ (D.mul.obj r₁).map g₂ =
          (D.mul.map (f₁ ≫ g₁)).app t₂ ≫ (D.mul.obj r₁).map (f₂ ≫ g₂)
      simp
    whiskerLeft_id := fun t s ↦ (D.mul.obj t).map_id s
    id_whiskerRight := fun t s ↦ by
      change (D.mul.map (𝟙 t)).app s = 𝟙 ((D.mul.obj t).obj s)
      simp
    associator_naturality := fun {t₁ t₂ t₃ s₁ s₂ s₃} f₁ f₂ f₃ ↦ by
      change ((D.mul.map ((D.mul.map f₁).app t₂ ≫ (D.mul.obj s₁).map f₂)).app t₃ ≫
        (D.mul.obj ((D.mul.obj s₁).obj s₂)).map f₃) ≫ (D.mulAssoc s₁ s₂ s₃).hom =
          (D.mulAssoc t₁ t₂ t₃).hom ≫ (D.mul.map f₁).app ((D.mul.obj t₂).obj t₃) ≫
            (D.mul.obj s₁).map ((D.mul.map f₂).app t₃ ≫ (D.mul.obj s₂).map f₃)
      simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
      rw [D.mulAssoc_right, reassoc_of% (D.mulAssoc_middle s₁ f₂ t₃),
        reassoc_of% (D.mulAssoc_left f₁ t₂ t₃)]
    leftUnitor_naturality := fun f ↦ D.mulLeftUnitor.hom.naturality f
    rightUnitor_naturality := fun f ↦ D.mulRightUnitor.hom.naturality f
    pentagon := D.pentagon_mul
    triangle := D.triangle_mul }

/-- The right unitor of the end is compatible with the associator of its action. -/
theorem ractAssoc_unit (n : D.edge.Obj) (t : D.last.Obj) :
    (D.ractAssoc n t D.unit).hom ≫ (D.ract.obj n).map (D.mulRightUnitor.hom.app t) =
      D.ractUnitor.hom.app ((D.ract.obj n).obj t) := by
  have inj : ∀ {x y : D.edge.Obj} {a b : x ⟶ y},
      (D.ract.map a).app D.unit = (D.ract.map b).app D.unit → a = b := fun {x y a b} e ↦ by
    have ha : (D.ract.map a).app D.unit ≫ D.ractUnitor.hom.app y = D.ractUnitor.hom.app x ≫ a :=
      D.ractUnitor.hom.naturality a
    have hb : (D.ract.map b).app D.unit ≫ D.ractUnitor.hom.app y = D.ractUnitor.hom.app x ≫ b :=
      D.ractUnitor.hom.naturality b
    rw [e] at ha
    exact (cancel_epi (D.ractUnitor.hom.app x)).1 (ha.symm.trans hb)
  apply inj
  rw [← cancel_mono (D.ractAssoc n t D.unit).hom]
  have hm : (D.ract.map ((D.ract.obj n).map (D.mulRightUnitor.hom.app t))).app D.unit ≫
      (D.ractAssoc n t D.unit).hom = (D.ractAssoc n ((D.mul.obj t).obj D.unit) D.unit).hom ≫
        (D.ract.obj n).map ((D.mul.map (D.mulRightUnitor.hom.app t)).app D.unit) :=
    D.ractAssoc_middle n (D.mulRightUnitor.hom.app t) D.unit
  have hr : (D.ract.obj ((D.ract.obj n).obj t)).map (D.mulLeftUnitor.hom.app D.unit) ≫
      (D.ractAssoc n t D.unit).hom = (D.ractAssoc n t ((D.mul.obj D.unit).obj D.unit)).hom ≫
        (D.ract.obj n).map ((D.mul.obj t).map (D.mulLeftUnitor.hom.app D.unit)) :=
    D.ractAssoc_right n t (D.mulLeftUnitor.hom.app D.unit)
  have hp := D.pentagon_ract n t D.unit D.unit
  rw [← D.triangle_ract, Functor.map_comp, NatTrans.comp_app, Category.assoc, Category.assoc]
  refine (congrArg (_ ≫ ·) hm).trans (Eq.trans ?_ (congrArg (_ ≫ ·) hr).symm)
  rw [← reassoc_of% hp, ← D.triangle_mul, Functor.map_comp]

section Views

attribute [local instance] monoidal Canon.EndDatum.leftAction

/-- The right action of the end on the edge. -/
@[implicit_reducible]
def rightAction : MonoidalRightAction D.last.Obj D.edge.Obj :=
  letI : MonoidalRightActionStruct D.last.Obj D.edge.Obj :=
    { actionObj := fun n t ↦ (D.ract.obj n).obj t
      actionHomRight := fun n _ _ g ↦ (D.ract.obj n).map g
      actionHomLeft := fun f t ↦ (D.ract.map f).app t
      actionAssocIso := fun n t s ↦ (D.ractAssoc n t s).symm
      actionUnitIso := fun n ↦ D.ractUnitor.app n }
  { actionHom_def := fun _ _ ↦ rfl
    actionHomRight_id := fun t n ↦ (D.ract.obj n).map_id t
    id_actionHomLeft := fun t n ↦ by
      change (D.ract.map (𝟙 n)).app t = 𝟙 ((D.ract.obj n).obj t)
      simp
    actionHom_comp := fun {t t' t'' n n' n''} f₁ f₂ g₁ g₂ ↦ by
      change (D.ract.map (f₁ ≫ f₂)).app t ≫ (D.ract.obj n'').map (g₁ ≫ g₂) =
        ((D.ract.map f₁).app t ≫ (D.ract.obj n').map g₁) ≫
          (D.ract.map f₂).app t' ≫ (D.ract.obj n'').map g₂
      simp
    actionAssocIso_hom_naturality := fun {n₁ n₂ t₁ t₂ t₃ t₄} f g h ↦ by
      change ((D.ract.map f).app ((D.mul.obj t₁).obj t₃) ≫
        (D.ract.obj n₂).map ((D.mul.map g).app t₃ ≫ (D.mul.obj t₂).map h)) ≫
          (D.ractAssoc n₂ t₂ t₄).inv = (D.ractAssoc n₁ t₁ t₃).inv ≫
            (D.ract.map ((D.ract.map f).app t₁ ≫ (D.ract.obj n₂).map g)).app t₃ ≫
              (D.ract.obj ((D.ract.obj n₂).obj t₂)).map h
      rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
      simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
      rw [D.ractAssoc_right, reassoc_of% (D.ractAssoc_middle n₂ g t₃),
        reassoc_of% (D.ractAssoc_left f t₁ t₃)]
    actionUnitIso_hom_naturality := fun f ↦ (D.ractUnitor.hom.naturality f).symm
    actionHomRight_whiskerRight := fun f t n ↦
      (Iso.eq_inv_comp _).2 (D.ractAssoc_middle n f t).symm
    whiskerRight_actionHomLeft := fun t _ _ f n ↦
      (Iso.eq_inv_comp _).2 (D.ractAssoc_right n t f).symm
    actionHom_associator := fun t₁ t₂ t₃ n ↦ by
      change (D.ract.obj n).map (D.mulAssoc t₁ t₂ t₃).hom ≫
          (D.ractAssoc n t₁ ((D.mul.obj t₂).obj t₃)).inv ≫
            (D.ractAssoc ((D.ract.obj n).obj t₁) t₂ t₃).inv =
        (D.ractAssoc n ((D.mul.obj t₁).obj t₂) t₃).inv ≫
          (D.ract.map (D.ractAssoc n t₁ t₂).inv).app t₃
      have hinv : (D.ract.map (D.ractAssoc n t₁ t₂).inv).app t₃ ≫
          (D.ract.map (D.ractAssoc n t₁ t₂).hom).app t₃ = 𝟙 _ := by
        simp [← NatTrans.comp_app, ← Functor.map_comp]
      rw [Iso.eq_inv_comp, ← Category.assoc, ← Category.assoc, Iso.comp_inv_eq, Iso.comp_inv_eq,
        Category.assoc, ← D.pentagon_ract, reassoc_of% hinv]
    actionHom_leftUnitor := fun t n ↦ (Iso.eq_inv_comp _).2 (D.triangle_ract n t)
    actionHom_rightUnitor := fun t n ↦ (Iso.eq_inv_comp _).2 (ractAssoc_unit D n t) }

attribute [local instance] rightAction

/-- The edge is a bimodule category. -/
@[implicit_reducible]
def bimodule : TensorCat.BimoduleCategory (Point V) D.last.Obj D.edge.Obj where
  middleAssocIso := D.middle
  middleAssocIso_hom_naturality {c c' n n' t t'} f g h := by
    change ((D.ract.map ((D.act.map f).app n ≫ (D.act.obj c').map g)).app t ≫
      (D.ract.obj ((D.act.obj c').obj n')).map h) ≫ (D.middle c' n' t').hom =
        (D.middle c n t).hom ≫ (D.act.map f).app ((D.ract.obj n).obj t) ≫
          (D.act.obj c').map ((D.ract.map g).app t ≫ (D.ract.obj n').map h)
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
    rw [D.middle_right, reassoc_of% (D.middle_middle c' g t), reassoc_of% (D.middle_left f n t)]
  pentagon_left := D.pentagon_actMiddle
  pentagon_right c n t t' := by
    change (D.middle c n ((D.mul.obj t).obj t')).hom ≫
        (D.act.obj c).map (D.ractAssoc n t t').inv =
      (D.ractAssoc ((D.act.obj c).obj n) t t').inv ≫
        (D.ract.map (D.middle c n t).hom).app t' ≫ (D.middle c ((D.ract.obj n).obj t) t').hom
    rw [Iso.eq_inv_comp, ← reassoc_of% (D.pentagon_middleRact c n t t'), ← Functor.map_comp,
      Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]
  triangle_left := D.middle_actUnitor
  triangle_right := D.middle_unit

end Views

variable (V) in
/-- A monoidal category and a bimodule category over the monoidal category of the point and over
it, all of whose operations are right exact linear in each variable. -/
structure BimoduleDatum where
  /-- The underlying category of the bimodule category. -/
  edge : Canon.FiniteCode k
  /-- The underlying category of the monoidal category. -/
  last : Canon.FiniteCode k
  /-- The monoidal structure. -/
  monoidal : MonoidalCategory last.Obj
  /-- The left action. -/
  leftAction : MonoidalLeftAction (Point V) edge.Obj
  /-- The right action. -/
  rightAction : MonoidalRightAction last.Obj edge.Obj
  /-- The bimodule structure. -/
  bimodule : TensorCat.BimoduleCategory (Point V) last.Obj edge.Obj
  tensor_bilinear : TensorCat.IsRightExactBilinear k (curriedTensor last.Obj)
  leftAction_bilinear :
    TensorCat.IsRightExactBilinear k (MonoidalLeftAction.curriedAction (Point V) edge.Obj)
  rightAction_bilinear :
    TensorCat.IsRightExactBilinear k (MonoidalRightAction.curriedAction last.Obj edge.Obj)

/-- The bimodule category of an end datum. -/
def toBimodule : BimoduleDatum V where
  edge := D.edge
  last := D.last
  monoidal := monoidal D
  leftAction := D.leftAction
  rightAction := rightAction D
  bimodule := bimodule D
  tensor_bilinear := ⟨fun t ↦ TensorCat.isRightExactLinear_iff_other.2 (D.mul_left t),
    fun t ↦ TensorCat.isRightExactLinear_iff_other.2 (D.mul_right t)⟩
  leftAction_bilinear := ⟨fun c ↦ TensorCat.isRightExactLinear_iff_other.2 (D.act_left c),
    fun n ↦ TensorCat.isRightExactLinear_iff_other.2 (D.act_right n)⟩
  rightAction_bilinear := ⟨fun t ↦ TensorCat.isRightExactLinear_iff_other.2 (D.ract_right t),
    fun n ↦ TensorCat.isRightExactLinear_iff_other.2 (D.ract_left n)⟩

/-- The end datum of a bimodule category. -/
def ofBimodule (M : BimoduleDatum V) : Canon.EndDatum V :=
  letI := M.monoidal
  letI := M.leftAction
  letI := M.rightAction
  letI := M.bimodule
  { edge := M.edge
    last := M.last
    act := MonoidalLeftAction.curriedAction (Point V) M.edge.Obj
    ract := (MonoidalRightAction.curriedAction M.last.Obj M.edge.Obj).flip
    mul := curriedTensor M.last.Obj
    act_left := fun c ↦ TensorCat.isRightExactLinear_iff_other.1 (M.leftAction_bilinear.1 c)
    act_right := fun n ↦ TensorCat.isRightExactLinear_iff_other.1 (M.leftAction_bilinear.2 n)
    ract_left := fun n ↦ TensorCat.isRightExactLinear_iff_other.1 (M.rightAction_bilinear.2 n)
    ract_right := fun t ↦ TensorCat.isRightExactLinear_iff_other.1 (M.rightAction_bilinear.1 t)
    mul_left := fun t ↦ TensorCat.isRightExactLinear_iff_other.1 (M.tensor_bilinear.1 t)
    mul_right := fun t ↦ TensorCat.isRightExactLinear_iff_other.1 (M.tensor_bilinear.2 t)
    unit := 𝟙_ M.last.Obj
    actUnitor := NatIso.ofComponents (fun n ↦ λₗ n) fun f ↦
      (MonoidalLeftAction.actionUnitIso_hom_naturality f).symm
    ractUnitor := NatIso.ofComponents (fun n ↦ ρᵣ n) fun f ↦
      (MonoidalRightAction.actionUnitIso_hom_naturality f).symm
    mulLeftUnitor := NatIso.ofComponents (fun t ↦ λ_ t)
    mulRightUnitor := NatIso.ofComponents (fun t ↦ ρ_ t)
    actAssoc := fun c d n ↦ αₗ c d n
    middle := fun c n t ↦ middleAssocIso c n t
    ractAssoc := fun n t t' ↦ (αᵣ n t t').symm
    mulAssoc := fun t t' t'' ↦ α_ t t' t''
    actAssoc_left := fun {c c'} f d n ↦ by
      change (f ▷ d) ⊵ₗ n ≫ (αₗ c' d n).hom = (αₗ c d n).hom ≫ f ⊵ₗ (d ⊙ₗ n)
      simp
    actAssoc_middle := fun c {d d'} g n ↦ by
      change (c ◁ g) ⊵ₗ n ≫ (αₗ c d' n).hom = (αₗ c d n).hom ≫ c ⊴ₗ g ⊵ₗ n
      simp
    actAssoc_right := fun c d {n n'} e ↦ by
      change (c ⊗ d) ⊴ₗ e ≫ (αₗ c d n').hom = (αₗ c d n).hom ≫ c ⊴ₗ d ⊴ₗ e
      simp
    middle_left := fun {c c'} f n t ↦ by
      have h : (f ⊵ₗ n) ⊵ᵣ t ≫ (middleAssocIso c' n t).hom =
          (middleAssocIso c n t).hom ≫ f ⊵ₗ (n ⊙ᵣ t) := by
        simpa using middleAssocIso_hom_naturality f (𝟙 n) (𝟙 t)
      exact h
    middle_middle := fun c {n n'} g t ↦ by
      have h : (c ⊴ₗ g) ⊵ᵣ t ≫ (middleAssocIso c n' t).hom =
          (middleAssocIso c n t).hom ≫ c ⊴ₗ g ⊵ᵣ t := by
        simpa using middleAssocIso_hom_naturality (𝟙 c) g (𝟙 t)
      exact h
    middle_right := fun c n {t t'} e ↦ by
      have h : (c ⊙ₗ n) ⊴ᵣ e ≫ (middleAssocIso c n t').hom =
          (middleAssocIso c n t).hom ≫ c ⊴ₗ n ⊴ᵣ e := by
        simpa using middleAssocIso_hom_naturality (𝟙 c) (𝟙 n) e
      exact h
    ractAssoc_left := fun {n n'} f t t' ↦ by
      change (f ⊵ᵣ t) ⊵ᵣ t' ≫ (αᵣ n' t t').inv = (αᵣ n t t').inv ≫ f ⊵ᵣ (t ⊗ t')
      simp
    ractAssoc_middle := fun n {t t'} g s ↦ by
      change (n ⊴ᵣ g) ⊵ᵣ s ≫ (αᵣ n t' s).inv = (αᵣ n t s).inv ≫ n ⊴ᵣ (g ▷ s)
      simp
    ractAssoc_right := fun n t {s s'} e ↦ by
      change (n ⊙ᵣ t) ⊴ᵣ e ≫ (αᵣ n t s').inv = (αᵣ n t s).inv ≫ n ⊴ᵣ (t ◁ e)
      simp
    mulAssoc_left := fun f r s ↦ by simp
    mulAssoc_middle := fun t _ _ g s ↦ by simp
    mulAssoc_right := fun t r _ _ e ↦ by simp
    pentagon_act := fun c d e n ↦ MonoidalLeftAction.associator_actionHom c d e n
    pentagon_actMiddle := fun c d n t ↦ pentagon_left c d n t
    pentagon_middleRact := fun c n t t' ↦ by
      change (middleAssocIso c n t).hom ⊵ᵣ t' ≫ (middleAssocIso c (n ⊙ᵣ t) t').hom ≫
          c ⊴ₗ (αᵣ n t t').inv =
        (αᵣ (c ⊙ₗ n) t t').inv ≫ (middleAssocIso c n (t ⊗ t')).hom
      rw [Iso.eq_inv_comp, ← reassoc_of% (pentagon_right c n t t')]
      simp
    pentagon_ract := fun n t r s ↦ by
      change (αᵣ n t r).inv ⊵ᵣ s ≫ (αᵣ n (t ⊗ r) s).inv ≫ n ⊴ᵣ (α_ t r s).hom =
        (αᵣ (n ⊙ᵣ t) r s).inv ≫ (αᵣ n t (r ⊗ s)).inv
      rw [← cancel_mono ((αᵣ n t (r ⊗ s)).hom ≫ (αᵣ (n ⊙ᵣ t) r s).hom)]
      simp only [Category.assoc, MonoidalRightAction.actionHom_associator]
      simp
    pentagon_mul := fun t r s q ↦ MonoidalCategory.pentagon t r s q
    triangle_act := fun c n ↦ (MonoidalLeftAction.rightUnitor_actionHom c n).symm
    triangle_ract := fun n t ↦
      (Iso.inv_comp_eq _).2 (MonoidalRightAction.actionHom_leftUnitor t n)
    middle_unit := fun c n ↦ triangle_right c n
    triangle_mul := fun t s ↦ MonoidalCategory.triangle t s }

/-- End data and bimodule categories are the same. -/
def equiv : Canon.EndDatum V ≃ BimoduleDatum V where
  toFun := toBimodule
  invFun := ofBimodule
  left_inv _ := rfl
  right_inv := fun ⟨_, _, m, l, r, _, _, _, _⟩ ↦ by
    obtain @⟨⟨_, wl, wr, th, _, _, _, _⟩, hd⟩ := m
    obtain rfl : @th = fun _ _ _ _ f g ↦ wr f _ ≫ wl _ g := by
      funext _ _ _ _ f g
      exact hd f g
    obtain @⟨⟨_, al, ar, ah, _, _⟩, hl⟩ := l
    obtain rfl : @ah = fun _ _ _ _ f g ↦ al f _ ≫ ar _ g := by
      funext _ _ _ _ f g
      exact hl f g
    obtain @⟨⟨_, br, bl, bh, _, _⟩, hr⟩ := r
    obtain rfl : @bh = fun _ _ _ _ f g ↦ bl f _ ≫ br _ g := by
      funext _ _ _ _ f g
      exact hr f g
    rfl

/-- **Every bimodule category with right exact linear operations comes from exactly one end
datum.** -/
theorem existsUnique_equiv_eq (edge last : Canon.FiniteCode k) (m : MonoidalCategory last.Obj)
    (l : MonoidalLeftAction (Point V) edge.Obj) (r : MonoidalRightAction last.Obj edge.Obj)
    (B : TensorCat.BimoduleCategory (Point V) last.Obj edge.Obj)
    (hm : TensorCat.IsRightExactBilinear k (curriedTensor last.Obj))
    (hl : TensorCat.IsRightExactBilinear k (MonoidalLeftAction.curriedAction (Point V) edge.Obj))
    (hr : TensorCat.IsRightExactBilinear k (MonoidalRightAction.curriedAction last.Obj edge.Obj)) :
    ∃! D : Canon.EndDatum V, equiv D = ⟨edge, last, m, l, r, B, hm, hl, hr⟩ :=
  equiv.bijective.existsUnique _

end Published3.Links.EndDatum

end
