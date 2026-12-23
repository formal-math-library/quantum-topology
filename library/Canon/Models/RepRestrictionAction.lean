import Mathlib.RepresentationTheory.Rep.Res
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Canon.CategoryTheory.Monoidal.Module.Presentable

open CategoryTheory MonoidalCategory

namespace RepRestrictionAction

variable {k G H : Type} [CommRing k] [Group G] [Group H] (f : H →* G)

/-- The data of the restricted action: `v ⊙ n = Res v ⊗ n`, with the associator and left
unitor of `Rep k H` as constraints. -/
@[reducible]
noncomputable def resLeftActionStruct : MonoidalLeftActionStruct (Rep.{0} k G) (Rep.{0} k H) where
  actionObj v n := Rep.res f v ⊗ n
  actionHomLeft g n := (Rep.resFunctor f).map g ▷ n
  actionHomRight v _ _ g := Rep.res f v ◁ g
  actionHom g h := (Rep.resFunctor f).map g ⊗ₘ h
  actionAssocIso u v n := α_ (Rep.res f u) (Rep.res f v) n
  actionUnitIso n := λ_ n

open MonoidalLeftAction in
/-- The restricted action is compatible with the associator of `Rep k G` (pentagon). -/
theorem resLeftAction_associator (u v w : Rep.{0} k G) (n : Rep.{0} k H) :
    letI : MonoidalLeftActionStruct (Rep.{0} k G) (Rep.{0} k H) := resLeftActionStruct f
    (α_ u v w).hom ⊵ₗ n ≫ (αₗ u (v ⊗ w) n).hom ≫ u ⊴ₗ (αₗ v w n).hom =
      (αₗ (u ⊗ v) w n).hom ≫ (αₗ u v (w ⊙ₗ n)).hom :=
  pentagon (Rep.res f u) (Rep.res f v) (Rep.res f w) n

open MonoidalLeftAction in
/-- The restricted action is compatible with the left unitor of `Rep k G`. -/
theorem resLeftAction_leftUnitor (u : Rep.{0} k G) (n : Rep.{0} k H) :
    letI : MonoidalLeftActionStruct (Rep.{0} k G) (Rep.{0} k H) := resLeftActionStruct f
    (λ_ u).hom ⊵ₗ n = (αₗ _ _ _).hom ≫ (λₗ _).hom :=
  leftUnitor_whiskerRight (Rep.res f u) n

open MonoidalLeftAction in
/-- The restricted action is compatible with the right unitor of `Rep k G` (triangle). -/
theorem resLeftAction_rightUnitor (u : Rep.{0} k G) (n : Rep.{0} k H) :
    letI : MonoidalLeftActionStruct (Rep.{0} k G) (Rep.{0} k H) := resLeftActionStruct f
    (ρ_ u).hom ⊵ₗ n = (αₗ _ _ _).hom ≫ u ⊴ₗ (λₗ _).hom :=
  (triangle (Rep.res f u) n).symm

open MonoidalLeftAction in
/-- Whiskering on the left in `Rep k G` acts through the associator of `Rep k H`. -/
theorem resLeftAction_whiskerLeft (u : Rep.{0} k G) {v v' : Rep.{0} k G} (g : v ⟶ v')
    (n : Rep.{0} k H) :
    letI : MonoidalLeftActionStruct (Rep.{0} k G) (Rep.{0} k H) := resLeftActionStruct f
    (u ◁ g) ⊵ₗ n = (αₗ _ _ _).hom ≫ u ⊴ₗ g ⊵ₗ n ≫ (αₗ _ _ _).inv := by
  exact whisker_assoc (Rep.res f u) ((Rep.resFunctor f).map g) n

open MonoidalLeftAction in
/-- Whiskering on the right in `Rep k G` acts through the associator of `Rep k H`. -/
theorem resLeftAction_whiskerRight {u u' : Rep.{0} k G} (v : Rep.{0} k G) (g : u ⟶ u')
    (n : Rep.{0} k H) :
    letI : MonoidalLeftActionStruct (Rep.{0} k G) (Rep.{0} k H) := resLeftActionStruct f
    (g ▷ v) ⊵ₗ n = (αₗ u v n).hom ≫ g ⊵ₗ (v ⊙ₗ n) ≫ (αₗ u' v n).inv := by
  change ((Rep.resFunctor f).map g ▷ Rep.res f v) ▷ n =
    (α_ (Rep.res f u) (Rep.res f v) n).hom ≫ (Rep.resFunctor f).map g ▷ (Rep.res f v ⊗ n) ≫
      (α_ (Rep.res f u') (Rep.res f v) n).inv
  rw [whiskerRight_tensor]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]

open MonoidalLeftAction in
/-- The associator of the restricted action is natural. -/
theorem resLeftAction_assoc_naturality {c₁ c₂ c₃ c₄ : Rep.{0} k G} {d₁ d₂ : Rep.{0} k H}
    (g₁ : c₁ ⟶ c₂) (g₂ : c₃ ⟶ c₄) (h : d₁ ⟶ d₂) :
    letI : MonoidalLeftActionStruct (Rep.{0} k G) (Rep.{0} k H) := resLeftActionStruct f
    ((g₁ ⊗ₘ g₂) ⊙ₗₘ h) ≫ (αₗ c₂ c₄ d₂).hom = (αₗ c₁ c₃ d₁).hom ≫ (g₁ ⊙ₗₘ g₂ ⊙ₗₘ h) :=
  associator_naturality ((Rep.resFunctor f).map g₁) ((Rep.resFunctor f).map g₂) h

/-- The restricted action is functorial in both variables. -/
theorem resLeftAction_comp {c c' c'' : Rep.{0} k G} {d d' d'' : Rep.{0} k H} (g₁ : c ⟶ c')
    (g₂ : c' ⟶ c'') (h₁ : d ⟶ d') (h₂ : d' ⟶ d'') :
    (Rep.resFunctor f).map (g₁ ≫ g₂) ⊗ₘ (h₁ ≫ h₂) =
      ((Rep.resFunctor f).map g₁ ⊗ₘ h₁) ≫ ((Rep.resFunctor f).map g₂ ⊗ₘ h₂) := by
  rw [Functor.map_comp, tensorHom_comp_tensorHom]

/-- `Rep k G` acts on `Rep k H` on the left through restriction along `f : H →* G`:
`v ⊙ n = Res v ⊗ n`, with the associator and left unitor of `Rep k H` as constraints. -/
@[reducible]
noncomputable def resLeftAction : MonoidalLeftAction (Rep.{0} k G) (Rep.{0} k H) where
  toMonoidalLeftActionStruct := resLeftActionStruct f
  actionHom_def g h := tensorHom_def _ _
  actionHomRight_id v n := whiskerLeft_id _ _
  id_actionHomLeft v n := id_whiskerRight _ _
  actionHom_comp := by intros; exact resLeftAction_comp f _ _ _ _
  actionAssocIso_hom_naturality := by intros; exact resLeftAction_assoc_naturality f _ _ _
  actionUnitIso_hom_naturality h := (leftUnitor_naturality h).symm
  whiskerLeft_actionHomLeft := by intros; exact resLeftAction_whiskerLeft f _ _ _
  whiskerRight_actionHomLeft := by intros; exact resLeftAction_whiskerRight f _ _ _
  associator_actionHom := by intros; exact resLeftAction_associator f _ _ _ _
  leftUnitor_actionHom := by intros; exact resLeftAction_leftUnitor f _ _
  rightUnitor_actionHom := by intros; exact resLeftAction_rightUnitor f _ _

/-- Naturality of the middle associator of `Rep k H` as a `Rep k G`–`Rep k H` bimodule in the
acting representation. -/
theorem resMiddle_naturality_left {w w' : Rep.{0} k G} (g : w ⟶ w') (b v : Rep.{0} k H) :
    ((Rep.resFunctor f).map g ▷ b) ▷ v ≫ (α_ (Rep.res f w') b v).hom =
      (α_ (Rep.res f w) b v).hom ≫ (Rep.resFunctor f).map g ▷ (b ⊗ v) :=
  associator_naturality_left _ _ _

/-- Naturality of the middle associator in the bimodule variable. -/
theorem resMiddle_naturality_mid (w : Rep.{0} k G) {b b' : Rep.{0} k H} (g : b ⟶ b')
    (v : Rep.{0} k H) :
    (Rep.res f w ◁ g) ▷ v ≫ (α_ (Rep.res f w) b' v).hom =
      (α_ (Rep.res f w) b v).hom ≫ Rep.res f w ◁ (g ▷ v) :=
  associator_naturality_middle _ _ _

/-- Naturality of the middle associator in the right acting representation. -/
theorem resMiddle_naturality_right (w : Rep.{0} k G) (b : Rep.{0} k H) {v v' : Rep.{0} k H}
    (h : v ⟶ v') :
    (Rep.res f w ⊗ b) ◁ h ≫ (α_ (Rep.res f w) b v').hom =
      (α_ (Rep.res f w) b v).hom ≫ Rep.res f w ◁ (b ◁ h) :=
  associator_naturality_right _ _ _

/-- The middle associator and the left action associator satisfy the pentagon. -/
theorem resMiddle_pentagon_left (w w' : Rep.{0} k G) (b v : Rep.{0} k H) :
    (α_ (Rep.res f w ⊗ Rep.res f w') b v).hom ≫ (α_ (Rep.res f w) (Rep.res f w') (b ⊗ v)).hom =
      (α_ (Rep.res f w) (Rep.res f w') b).hom ▷ v ≫ (α_ (Rep.res f w) (Rep.res f w' ⊗ b) v).hom ≫
        Rep.res f w ◁ (α_ (Rep.res f w') b v).hom :=
  (pentagon _ _ _ _).symm

/-- The middle associator and the right action associator satisfy the pentagon. -/
theorem resMiddle_pentagon_right (w : Rep.{0} k G) (b v v' : Rep.{0} k H) :
    (α_ (Rep.res f w) b (v ⊗ v')).hom ≫ Rep.res f w ◁ (α_ b v v').inv =
      (α_ (Rep.res f w ⊗ b) v v').inv ≫ (α_ (Rep.res f w) b v).hom ▷ v' ≫
        (α_ (Rep.res f w) (b ⊗ v) v').hom := by
  monoidal

/-- The middle associator and the left unitor satisfy the triangle. -/
theorem resMiddle_triangle_left (b v : Rep.{0} k H) :
    (α_ (𝟙_ (Rep.{0} k H)) b v).hom ≫ (λ_ (b ⊗ v)).hom = (λ_ b).hom ▷ v :=
  (leftUnitor_whiskerRight b v).symm

/-- The middle associator and the right unitor satisfy the triangle. -/
theorem resMiddle_triangle_right (w : Rep.{0} k G) (b : Rep.{0} k H) :
    (α_ (Rep.res f w) b (𝟙_ _)).hom ≫ Rep.res f w ◁ (ρ_ b).hom = (ρ_ (Rep.res f w ⊗ b)).hom := by
  rw [whiskerLeft_rightUnitor, Iso.hom_inv_id_assoc]

/-- `Rep k H` is a `Rep k G`–`Rep k H` bimodule: `Rep k G` acts on the left through restriction,
`Rep k H` on the right by `⊗`, and the middle associator `(Res w ⊗ b) ⊗ v ≅ Res w ⊗ (b ⊗ v)` is
the associator of `Rep k H`. -/
@[reducible]
noncomputable def resBimodule :
    letI : MonoidalLeftAction (Rep.{0} k G) (Rep.{0} k H) := resLeftAction f
    MonoidalCategory.BimoduleAction (Rep.{0} k G) (Rep.{0} k H) (Rep.{0} k H) :=
  letI : MonoidalLeftAction (Rep.{0} k G) (Rep.{0} k H) := resLeftAction f
  { middleAssoc := fun w b v => α_ (Rep.res f w) b v
    middleAssoc_naturality_left := by intros; exact resMiddle_naturality_left f _ _ _
    middleAssoc_naturality_mid := by intros; exact resMiddle_naturality_mid f _ _ _
    middleAssoc_naturality_right := by intros; exact resMiddle_naturality_right f _ _ _
    pentagon_left := by intros; exact resMiddle_pentagon_left f _ _ _ _
    pentagon_right := by intros; exact resMiddle_pentagon_right f _ _ _ _
    triangle_left := by intros; exact resMiddle_triangle_left _ _
    triangle_right := by intros; exact resMiddle_triangle_right f _ _ }

/-- The right restricted action is functorial in both variables. -/
theorem resRightAction_comp {c c' c'' : Rep.{0} k G} {d d' d'' : Rep.{0} k H} (f₁ : d ⟶ d')
    (f₂ : d' ⟶ d'') (g₁ : c ⟶ c') (g₂ : c' ⟶ c'') :
    (f₁ ≫ f₂) ⊗ₘ (Rep.resFunctor f).map (g₁ ≫ g₂) =
      (f₁ ⊗ₘ (Rep.resFunctor f).map g₁) ≫ (f₂ ⊗ₘ (Rep.resFunctor f).map g₂) := by
  rw [Functor.map_comp, tensorHom_comp_tensorHom]

/-- The associator of the right restricted action is natural. -/
theorem resRightAction_assoc_naturality {d₁ d₂ : Rep.{0} k H} {c₁ c₂ c₃ c₄ : Rep.{0} k G}
    (g : d₁ ⟶ d₂) (g₁ : c₁ ⟶ c₂) (g₂ : c₃ ⟶ c₄) :
    (g ⊗ₘ ((Rep.resFunctor f).map g₁ ⊗ₘ (Rep.resFunctor f).map g₂)) ≫
        (α_ d₂ (Rep.res f c₂) (Rep.res f c₄)).inv =
      (α_ d₁ (Rep.res f c₁) (Rep.res f c₃)).inv ≫
        ((g ⊗ₘ (Rep.resFunctor f).map g₁) ⊗ₘ (Rep.resFunctor f).map g₂) :=
  associator_inv_naturality _ _ _

/-- Whiskering on the right in `Rep k G` acts through the associator of `Rep k H`. -/
theorem resRightAction_whiskerRight {c' c'' : Rep.{0} k G} (g : c' ⟶ c'') (c : Rep.{0} k G)
    (d : Rep.{0} k H) :
    d ◁ ((Rep.resFunctor f).map g ▷ Rep.res f c) =
      (α_ d (Rep.res f c') (Rep.res f c)).inv ≫ (d ◁ (Rep.resFunctor f).map g) ▷ Rep.res f c ≫
        (α_ d (Rep.res f c'') (Rep.res f c)).hom := by
  monoidal

/-- Whiskering on the left in `Rep k G` acts through the associator of `Rep k H`. -/
theorem resRightAction_whiskerLeft (c : Rep.{0} k G) {c' c'' : Rep.{0} k G} (g : c' ⟶ c'')
    (d : Rep.{0} k H) :
    d ◁ (Rep.res f c ◁ (Rep.resFunctor f).map g) =
      (α_ d (Rep.res f c) (Rep.res f c')).inv ≫ (d ⊗ Rep.res f c) ◁ (Rep.resFunctor f).map g ≫
        (α_ d (Rep.res f c) (Rep.res f c'')).hom := by
  monoidal

/-- The right restricted action is compatible with the associator of `Rep k G` (pentagon). -/
theorem resRightAction_associator (c₁ c₂ c₃ : Rep.{0} k G) (d : Rep.{0} k H) :
    d ◁ (α_ (Rep.res f c₁) (Rep.res f c₂) (Rep.res f c₃)).hom ≫
        (α_ d (Rep.res f c₁) (Rep.res f c₂ ⊗ Rep.res f c₃)).inv ≫
          (α_ (d ⊗ Rep.res f c₁) (Rep.res f c₂) (Rep.res f c₃)).inv =
      (α_ d (Rep.res f c₁ ⊗ Rep.res f c₂) (Rep.res f c₃)).inv ≫
        (α_ d (Rep.res f c₁) (Rep.res f c₂)).inv ▷ Rep.res f c₃ := by
  monoidal

/-- The right restricted action is compatible with the left unitor of `Rep k G` (triangle). -/
theorem resRightAction_leftUnitor (c : Rep.{0} k G) (d : Rep.{0} k H) :
    d ◁ (λ_ (Rep.res f c)).hom = (α_ d (𝟙_ _) (Rep.res f c)).inv ≫ (ρ_ d).hom ▷ Rep.res f c := by
  monoidal

/-- The right restricted action is compatible with the right unitor of `Rep k G`. -/
theorem resRightAction_rightUnitor (c : Rep.{0} k G) (d : Rep.{0} k H) :
    d ◁ (ρ_ (Rep.res f c)).hom = (α_ d (Rep.res f c) (𝟙_ _)).inv ≫ (ρ_ (d ⊗ Rep.res f c)).hom := by
  monoidal

/-- `Rep k G` acts on `Rep k H` on the right through restriction along `f : H →* G`:
`n ⊙ v = n ⊗ Res v`, with the inverse associator and the right unitor of `Rep k H` as
constraints. -/
@[reducible]
noncomputable def resRightAction : MonoidalRightAction (Rep.{0} k G) (Rep.{0} k H) where
  actionObj n v := n ⊗ Rep.res f v
  actionHomLeft g v := g ▷ Rep.res f v
  actionHomRight n _ _ g := n ◁ (Rep.resFunctor f).map g
  actionHom g h := g ⊗ₘ (Rep.resFunctor f).map h
  actionAssocIso n u v := (α_ n (Rep.res f u) (Rep.res f v)).symm
  actionUnitIso n := ρ_ n
  actionHom_def g h := tensorHom_def _ _
  actionHomRight_id c d := whiskerLeft_id _ _
  id_actionHomLeft c d := id_whiskerRight _ _
  actionHom_comp := by intros; exact resRightAction_comp f _ _ _ _
  actionAssocIso_hom_naturality := by intros; exact resRightAction_assoc_naturality f _ _ _
  actionUnitIso_hom_naturality g := (rightUnitor_naturality g).symm
  actionHomRight_whiskerRight := by intros; exact resRightAction_whiskerRight f _ _ _
  whiskerRight_actionHomLeft := by intros; exact resRightAction_whiskerLeft f _ _ _
  actionHom_associator := by intros; exact resRightAction_associator f _ _ _ _
  actionHom_leftUnitor := by intros; exact resRightAction_leftUnitor f _ _
  actionHom_rightUnitor := by intros; exact resRightAction_rightUnitor f _ _

/-- `μ₂ = ℤˣ`, embedded in `μ₂ × μ₂` as the first factor. -/
abbrev inlMu2 : ℤˣ →* ℤˣ × ℤˣ := MonoidHom.inl ℤˣ ℤˣ

/-- `Rep ℚ (μ₂ × μ₂)` acts on `Rep ℚ μ₂` through restriction to the first factor. -/
noncomputable scoped instance muResAction :
    MonoidalLeftAction (Rep.{0} ℚ (ℤˣ × ℤˣ)) (Rep.{0} ℚ ℤˣ) :=
  resLeftAction inlMu2

/-- `Rep ℚ μ₂` is a `Rep ℚ (μ₂ × μ₂)`–`Rep ℚ μ₂` bimodule through restriction on the left. -/
noncomputable scoped instance muResBimodule :
    MonoidalCategory.BimoduleAction (Rep.{0} ℚ (ℤˣ × ℤˣ)) (Rep.{0} ℚ ℤˣ) (Rep.{0} ℚ ℤˣ) :=
  resBimodule inlMu2

/-- `Rep ℚ (μ₂ × μ₂)` acts on `Rep ℚ μ₂` on the right through restriction to the first
factor. -/
noncomputable scoped instance muResRightAction :
    MonoidalRightAction (Rep.{0} ℚ (ℤˣ × ℤˣ)) (Rep.{0} ℚ ℤˣ) :=
  resRightAction inlMu2

/-- The restricted action of `χ` on a representation `n` of `μ₂` is `Res χ ⊗ n`. -/
theorem muResAction_obj (v : Rep.{0} ℚ (ℤˣ × ℤˣ)) (n : Rep.{0} ℚ ℤˣ) :
    MonoidalLeftActionStruct.actionObj v n = Rep.res inlMu2 v ⊗ n := rfl

/-- The sign character of `μ₂ × μ₂` on the second factor: `(a, b) ↦ b` acting on `ℚ`. -/
def signSnd : Representation ℚ (ℤˣ × ℤˣ) ℚ :=
  (Algebra.lsmul ℚ ℚ ℚ).toMonoidHom.comp ((Int.castRingHom ℚ).toMonoidHom.comp
    ((Units.coeHom ℤ).comp (MonoidHom.snd ℤˣ ℤˣ)))

/-- The sign character `χ` of the second factor of `μ₂ × μ₂`, as an object of `Rep ℚ (μ₂ × μ₂)`. -/
abbrev chiSnd : Rep ℚ (ℤˣ × ℤˣ) := Rep.of signSnd

theorem signSnd_apply (g : ℤˣ × ℤˣ) (x : ℚ) : signSnd g x = ((g.2 : ℤ) : ℚ) * x := rfl

/-- `χ` is not the unit of `Rep ℚ (μ₂ × μ₂)`: `(1, -1)` acts by `-1` on `χ`, trivially on `𝟙`. -/
theorem chiSnd_not_iso_unit : IsEmpty (chiSnd ≅ 𝟙_ (Rep ℚ (ℤˣ × ℤˣ))) := by
  refine ⟨fun e => ?_⟩
  have hc := LinearMap.congr_fun (e.hom.hom.isIntertwining' (1, -1)) (1 : ℚ)
  have h0 : e.hom.hom (1 : ℚ) = 0 := by
    change e.hom.hom.toLinearMap (signSnd (1, -1) 1) = e.hom.hom.toLinearMap 1 at hc
    rw [signSnd_apply] at hc
    norm_num at hc
    have hc' : (-(e.hom.hom 1) : ℚ) = e.hom.hom 1 := hc
    have h2 : (2 : ℚ) * e.hom.hom 1 = 0 := by
      rw [two_mul]; nth_rewrite 1 [← hc']; exact neg_add_cancel _
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hid := congrArg (fun p => p.hom.toLinearMap (1 : ℚ)) e.hom_inv_id
  simp only [Rep.hom_comp] at hid
  change e.inv.hom (e.hom.hom 1) = 1 at hid
  rw [h0, map_zero] at hid
  exact zero_ne_one hid

/-- `χ` restricts to the unit of `Rep ℚ μ₂`: the first factor acts trivially on `χ`. -/
def resChiSndIso : Rep.res inlMu2 chiSnd ≅ 𝟙_ (Rep ℚ ℤˣ) :=
  Rep.mkIso { LinearEquiv.refl ℚ ℚ with
    isIntertwining' := fun h => by
      ext
      change ((((inlMu2 h).2 : ℤˣ) : ℤ) : ℚ) * 1 = 1
      simp }

/-- The sign character of `μ₂ × μ₂` on the first factor: `(a, b) ↦ a` acting on `ℚ`. -/
def signFst : Representation ℚ (ℤˣ × ℤˣ) ℚ :=
  (Algebra.lsmul ℚ ℚ ℚ).toMonoidHom.comp ((Int.castRingHom ℚ).toMonoidHom.comp
    ((Units.coeHom ℤ).comp (MonoidHom.fst ℤˣ ℤˣ)))

/-- The sign character of the first factor of `μ₂ × μ₂`, as an object of `Rep ℚ (μ₂ × μ₂)`. -/
abbrev chiFst : Rep ℚ (ℤˣ × ℤˣ) := Rep.of signFst

/-- The restriction of the first sign character to `μ₂` is not the unit: `-1` acts by `-1`. -/
theorem resChiFst_not_iso_unit : IsEmpty (Rep.res inlMu2 chiFst ≅ 𝟙_ (Rep.{0} ℚ ℤˣ)) := by
  refine ⟨fun e => ?_⟩
  have hc := LinearMap.congr_fun (e.hom.hom.isIntertwining' (-1)) (1 : ℚ)
  have h0 : e.hom.hom (1 : ℚ) = 0 := by
    change e.hom.hom.toLinearMap (signFst (inlMu2 (-1)) 1) = e.hom.hom.toLinearMap 1 at hc
    change e.hom.hom.toLinearMap ((((inlMu2 (-1)).1 : ℤˣ) : ℤ) * (1 : ℚ)) =
      e.hom.hom.toLinearMap 1 at hc
    norm_num at hc
    have hc' : (-(e.hom.hom 1) : ℚ) = e.hom.hom 1 := hc
    have h2 : (2 : ℚ) * e.hom.hom 1 = 0 := by
      rw [two_mul]; nth_rewrite 1 [← hc']; exact neg_add_cancel _
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hid := congrArg (fun p => p.hom.toLinearMap (1 : ℚ)) e.hom_inv_id
  simp only [Rep.hom_comp] at hid
  change e.inv.hom (e.hom.hom 1) = 1 at hid
  rw [h0, map_zero] at hid
  exact zero_ne_one hid

end RepRestrictionAction
