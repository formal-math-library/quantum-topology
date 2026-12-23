/-
Coherence of tensor products on the homotopy 2-category of a dicategory object.
-/
import Canon.Lemmas.StatementNotions.Dicategory.CompanionCoherence
import Canon.Lemmas.StatementNotions.Dicategory.CompanionTensor
import Canon.StatementNotions.Dicategory.HomotopyTwoCategory.Unitors

/-!
# Coherence of tensor products

On the homotopy 2-category of a dicategory object in symmetric monoidal categories, the constraints
of the tensor product and the naturality of its associator and unitors are coherent at companions:
they are the comparisons that isomorphisms of 0-cells give.

## Main results

* `StatementNotions.HomotopyTwoCategory.IsCoherent.tensor`: tensor products of comparisons.
* `StatementNotions.HomotopyTwoCategory.isCoherent_tensor_mapId`,
  `StatementNotions.HomotopyTwoCategory.isCoherent_tensor_mapComp`: the constraints.
* `StatementNotions.HomotopyTwoCategory.isCoherent_assocNat`,
  `StatementNotions.HomotopyTwoCategory.isCoherent_leftUnitorNat`,
  `StatementNotions.HomotopyTwoCategory.isCoherent_rightUnitorNat`: the naturality of the associator
  and of the unitors.
-/

universe u v

noncomputable section

open CategoryTheory Bicategory

namespace StatementNotions.HomotopyTwoCategory

/-! ### Comparisons of a pseudofunctor -/

/-- A pseudofunctor takes the left unitor of an identity to the comparison of identities. -/
theorem map₂_leftUnitor_inv {A B : Type*} [Bicategory A] [Bicategory B] (T : A ⥤ᵖ B) (x : A) :
    (T.mapId x).inv ≫ T.map₂ (λ_ (𝟙 x)).inv ≫ (T.mapComp (𝟙 x) (𝟙 x)).hom =
      (λ_ (𝟙 (T.obj x))).inv ≫ (T.mapId x).inv ▷ 𝟙 (T.obj x) ≫ T.map (𝟙 x) ◁ (T.mapId x).inv := by
  have h : T.map₂ (λ_ (𝟙 x)).inv ≫ (T.mapComp (𝟙 x) (𝟙 x)).hom =
      (λ_ (T.map (𝟙 x))).inv ≫ (T.mapId x).inv ▷ T.map (𝟙 x) := by
    rw [← cancel_epi (T.map₂ (λ_ (𝟙 x)).hom), ← Category.assoc, ← T.map₂_comp, Iso.hom_inv_id,
      T.map₂_id, T.map₂_left_unitor]
    simp
  rw [h, leftUnitor_inv_naturality_assoc, whisker_exchange]

/-- The comparison of composites of a pseudofunctor is natural. -/
theorem map₂_mapComp {A B : Type*} [Bicategory A] [Bicategory B] (T : A ⥤ᵖ B) {x y z : A}
    {f f' : x ⟶ y} {g g' : y ⟶ z} (p : f ⟶ f') (q : g ⟶ g') :
    T.map₂ (p ▷ g ≫ f' ◁ q) ≫ (T.mapComp f' g').hom =
      (T.mapComp f g).hom ≫ T.map₂ p ▷ T.map g ≫ T.map f' ◁ T.map₂ q := by
  simp [T.map₂_whisker_left, T.map₂_whisker_right]

/-- Two squares of composites, one after the other. -/
theorem paste_whiskers {B : Type*} [Bicategory B] {x y z : B} {f₀ f₁ f₂ : x ⟶ y} {g₀ g₁ g₂ : y ⟶ z}
    {h₀ h₁ h₂ h₃ : x ⟶ z} {p : h₀ ⟶ h₁} {q : h₁ ⟶ h₂} {r : h₂ ⟶ f₁ ≫ g₁} {s : h₂ ⟶ h₃}
    {t : h₃ ⟶ f₂ ≫ g₂} {k : h₀ ⟶ f₀ ≫ g₀} {c₁ : f₀ ⟶ f₁} {c₂ : g₀ ⟶ g₁} {m₁ : f₁ ⟶ f₂}
    {m₂ : g₁ ⟶ g₂} (h : p ≫ q ≫ r = k ≫ c₁ ▷ g₀ ≫ f₁ ◁ c₂)
    (h' : s ≫ t = r ≫ m₁ ▷ g₁ ≫ f₂ ◁ m₂) :
    (p ≫ q ≫ s) ≫ t = k ≫ (c₁ ≫ m₁) ▷ g₀ ≫ f₂ ◁ (c₂ ≫ m₂) := by
  simp only [Category.assoc, h', reassoc_of% h, comp_whiskerRight, Bicategory.whiskerLeft_comp,
    whisker_exchange_assoc]

open MonoidalCategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory FieldTheoryResults.Dicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod
open HomBicategory HomotopyOneCategory CellClasses Smc

attribute [local instance] Smc.monoidal Smc.symmetric Smc.braided

/-! ### Constraints -/

variable {C : Dicategory smc.{u, v}} {a b c d a' b' c' d' a'' b'' : HomotopyTwoCategory C}

/-- Tensor products of composites. -/
theorem tensorMap_comp {D : a ⟶ b} {D' : a' ⟶ b'} {D'' : a'' ⟶ b''} {x y x' y' x'' y'' :
    HomotopyTwoCategory C} {E : x ⟶ y} {E' : x' ⟶ y'} {E'' : x'' ⟶ y''} (p : D.as.1 ⟶ D'.as.1)
    (p' : D'.as.1 ⟶ D''.as.1) (q : E.as.1 ⟶ E'.as.1) (q' : E'.as.1 ⟶ E''.as.1) :
    tensorMap p q ≫ tensorMap p' q' = tensorMap (p ≫ p') (q ≫ q') := by
  have key {A : Type u} [Category.{v} A] {x y z w x' y' : A} (i : x ≅ y) (f : y ⟶ z) (j : w ≅ z)
      (g : z ⟶ x') (k : y' ≅ x') {h : y ⟶ x'} (e : f ≫ g = h) :
      (i.hom ≫ f ≫ j.inv) ≫ j.hom ≫ g ≫ k.inv = i.hom ≫ h ≫ k.inv := by simp [← e]
  exact key _ _ _ _ _ (tensorHom_comp_tensorHom ..)

/-- Tensor products of identities. -/
theorem tensorMap_id (D : a ⟶ b) (E : c ⟶ d) :
    tensorMap (𝟙 D.as.1) (𝟙 E.as.1) = 𝟙 ((tensor C).map (D ×ₘ E)).as.1 := by
  have key {A : Type u} [Category.{v} A] {x y : A} (i : x ≅ y) {f : y ⟶ y} (hf : f = 𝟙 y) :
      i.hom ≫ f ≫ i.inv = 𝟙 x := by simp [hf]
  exact key _ (id_tensorHom_id _ _)

/-- The comparison for tensor products is compatible with identities. -/
theorem companionTensor_id (a b : HomotopyTwoCategory C) :
    (companionTensor (𝟙 a.cell) (𝟙 b.cell)).hom ≫
        (tensor C).map₂ ((companionId a).hom ×ₘ (companionId b).hom) ≫
          ((tensor C).mapId (a, b)).hom =
      eqToHom (congrArg companionHom (id_tensorHom_id a.cell b.cell)) ≫ (companionId _).hom := by
  have k := (corresponds_companionTensor (𝟙 a.cell) (𝟙 b.cell)).comp
    (((corresponds_companionId a).tensorClass (corresponds_companionId b)).comp
      ((corresponds_self ((tensor C).mapId (a, b)).hom).congr (tensorMap_id (𝟙 a) (𝟙 b)).symm rfl
        rfl))
  refine (k.congr rfl rfl ?_).unique
    ((corresponds_eqToHom (id_tensorHom_id a.cell b.cell)).comp (corresponds_companionId _))
  refine Eq.trans (congrArg (_ ≫ · ≫ _) ((tensor C).map₂_id (𝟙 a ×ₘ 𝟙 b))) ?_
  rw [Category.id_comp, Iso.inv_hom_id]
  exact (Category.id_comp _).symm

/-- The comparison for tensor products is compatible with composites. -/
theorem companionTensor_comp (φ : a.cell ⟶ a'.cell) (φ' : a'.cell ⟶ a''.cell)
    (ψ : b.cell ⟶ b'.cell) (ψ' : b'.cell ⟶ b''.cell) :
    (companionTensor (φ ≫ φ') (ψ ≫ ψ')).hom ≫
        (tensor C).map₂ ((companionComp φ φ').hom ×ₘ (companionComp ψ ψ').hom) ≫
          ((tensor C).mapComp (companionHom φ ×ₘ companionHom ψ)
            (companionHom φ' ×ₘ companionHom ψ')).hom =
      eqToHom (congrArg companionHom (tensorHom_comp_tensorHom φ ψ φ' ψ').symm) ≫
        (companionComp (φ ⊗ₘ ψ) (φ' ⊗ₘ ψ')).hom ≫ (companionTensor φ ψ).hom ▷ _ ≫
          _ ◁ (companionTensor φ' ψ').hom := by
  have hφ := isOver_companionArrow φ
  have hψ := isOver_companionArrow ψ
  have sφ := isOver_shift φ φ'
  have sψ := isOver_shift ψ ψ'
  have k := (corresponds_companionTensor (φ ≫ φ') (ψ ≫ ψ')).comp
    (((corresponds_companionComp φ φ').tensorClass (corresponds_companionComp ψ ψ')).comp
      (corresponds_tensor_mapComp (hφ.composable sφ) (hψ.composable sψ)))
  have t := corresponds_tensor_mapId φ ψ
  have t' := ((t.symm t.source t.target).trans (corresponds_companionTensor φ' ψ')).congr rfl
    (tensorMap_comp ..) rfl
  have hT := isOver_tensorArrow φ ψ
  have sT := isOver_shift (a := (tensor C).obj (a, b)) (a' := (tensor C).obj (a', b'))
    (a'' := (tensor C).obj (a'', b'')) (φ ⊗ₘ ψ) (φ' ⊗ₘ ψ')
  have l := (corresponds_companionComp (φ ⊗ₘ ψ) (φ' ⊗ₘ ψ')).comp
    (((corresponds_companionTensor φ ψ).whiskerRight ((isOver_companionArrow _).composable sT)
      (hT.composable sT)).comp (t'.whiskerLeft (hT.composable sT)
        (hT.composable (sφ.tensorMap sψ))))
  refine (k.congr rfl rfl ?_).unique
    ((corresponds_eqToHom (tensorHom_comp_tensorHom φ ψ φ' ψ').symm).comp l)
  exact (map₂_leftUnitor_inv (tensor C) (a, b)).trans (Category.id_comp _).symm

section

variable {φ φ' : a.cell ⟶ a'.cell} {H H' : a ⟶ a'} {u : companionHom φ ≅ H}
  {u' : companionHom φ' ≅ H'} {ψ ψ' : b.cell ⟶ b'.cell} {L L' : b ⟶ b'} {v : companionHom ψ ≅ L}
  {v' : companionHom ψ' ≅ L'}

/-- Tensor products of coherent 2-morphisms are coherent. -/
theorem IsCoherent.tensor {x : H ⟶ H'} {y : L ⟶ L'} (h : IsCoherent u u' x)
    (h' : IsCoherent v v' y) :
    IsCoherent (a := (tensor C).obj (a, b)) (b := (tensor C).obj (a', b')) (liftTensor u v)
      (liftTensor u' v') ((tensor C).map₂ (x ×ₘ y)) := by
  obtain ⟨rfl, e⟩ := h
  obtain ⟨rfl, e'⟩ := h'
  refine ⟨rfl, ?_⟩
  simp only [eqToHom_refl, Category.id_comp] at e e' ⊢
  have k : (u.hom ×ₘ v.hom) ≫ (x ×ₘ y) = u'.hom ×ₘ v'.hom := Prod.ext e e'
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (((tensor C).map₂_comp _ _).symm.trans
    (congrArg (tensor C).map₂ k)))

variable (a b) in
/-- The comparison of a tensor product of identities is coherent. -/
theorem isCoherent_tensor_mapId : IsCoherent (a := (tensor C).obj (a, b))
    (b := (tensor C).obj (a, b)) (liftTensor (companionId a) (companionId b)) (companionId _)
      ((tensor C).mapId (a, b)).hom :=
  ⟨id_tensorHom_id a.cell b.cell, (Category.assoc _ _ _).trans (companionTensor_id a b)⟩

/-- The comparison of a tensor product of composites is coherent. -/
theorem isCoherent_tensor_mapComp (u : companionHom φ ≅ H) (v : companionHom ψ ≅ L)
    {φ₂ : a'.cell ⟶ a''.cell} {H₂ : a' ⟶ a''} (u₂ : companionHom φ₂ ≅ H₂) {ψ₂ : b'.cell ⟶ b''.cell}
    {L₂ : b' ⟶ b''} (v₂ : companionHom ψ₂ ≅ L₂) :
    IsCoherent (a := (tensor C).obj (a, b)) (b := (tensor C).obj (a'', b''))
      (liftTensor (liftComp u u₂) (liftComp v v₂)) (liftComp (liftTensor u v) (liftTensor u₂ v₂))
        ((tensor C).mapComp (H ×ₘ L) (H₂ ×ₘ L₂)).hom := by
  let F : (a, b) ⟶ (a', b') := companionHom φ ×ₘ companionHom ψ
  let G : (a', b') ⟶ (a'', b'') := companionHom φ₂ ×ₘ companionHom ψ₂
  let x : F ⟶ H ×ₘ L := u.hom ×ₘ v.hom
  let y : G ⟶ H₂ ×ₘ L₂ := u₂.hom ×ₘ v₂.hom
  let z : companionHom (φ ≫ φ₂) ×ₘ companionHom (ψ ≫ ψ₂) ⟶ F ≫ G :=
    (companionComp φ φ₂).hom ×ₘ (companionComp ψ ψ₂).hom
  refine ⟨(tensorHom_comp_tensorHom φ ψ φ₂ ψ₂).symm, ?_⟩
  exact (congrArg (fun t => (_ ≫ t) ≫ _) ((tensor C).map₂_comp z (x ▷ G ≫ (H ×ₘ L) ◁ y))).trans
    ((paste_whiskers ((companionTensor_comp φ φ₂ ψ ψ₂).trans (Category.assoc _ _ _).symm)
      (map₂_mapComp (tensor C) x y)).trans (Category.assoc _ _ _))

end

/-! ### Associators and unitors -/

section

variable {C : Dicategory smc.{u, v}} {a b c a' b' c' : HomotopyTwoCategory C}
  {φ : a.cell ⟶ a'.cell} {H : a ⟶ a'} {ψ : b.cell ⟶ b'.cell} {L : b ⟶ b'} {χ : c.cell ⟶ c'.cell}
  {M : c ⟶ c'}

/-- The comparison for tensor products corresponds to that of identities. -/
theorem corresponds_liftTensor {u : companionHom φ ≅ H} {v : companionHom ψ ≅ L} {I : a ⟶ a}
    {J : b ⟶ b} {p : I.as.1 ⟶ H.as.1} {q : J.as.1 ⟶ L.as.1} {s : 𝟙 a ⟶ I} {t : 𝟙 b ⟶ J}
    (h : Corresponds (companionArrow φ) p s u.hom) (h' : Corresponds (companionArrow ψ) q t v.hom) :
    Corresponds (D := 𝟙 ((tensor C).obj (a, b))) (E := (tensor C).map (I ×ₘ J))
      (E' := (tensor C).map (H ×ₘ L))
      (companionArrow (a := (tensor C).obj (a, b)) (a' := (tensor C).obj (a', b')) (φ ⊗ₘ ψ))
      (tensorMap p q) (((tensor C).mapId (a, b)).inv ≫ tensorClass s t) (liftTensor u v).hom :=
  (corresponds_companionTensor φ ψ).comp (h.tensorClass h')

section

variable {M : Type*} [Bicategory M] (T : M × M ⥤ᵖ M) (a b c : M)

/-- The unit constraint of the tensor product with brackets on the left, inverted. -/
theorem tensorLeftAssoc_mapId_inv : ((tensorLeftAssoc T).mapId ((a, b), c)).inv =
    (T.mapId (T.obj (a, b), c)).inv ≫
      T.map₂ (((T.mapId (a, b)).inv ≫ T.map₂ (𝟙 (𝟙 a) ×ₘ 𝟙 (𝟙 b))) ×ₘ 𝟙 (𝟙 c)) := by
  have e : (T.mapId (a, b)).inv ≫ T.map₂ (𝟙 (𝟙 a) ×ₘ 𝟙 (𝟙 b)) = (T.mapId (a, b)).inv :=
    (congrArg (_ ≫ ·) (T.map₂_id (𝟙 a ×ₘ 𝟙 b))).trans (Category.comp_id _)
  rw [e]
  rfl

/-- The unit constraint of the tensor product with brackets on the right, inverted. -/
theorem tensorRightAssoc_mapId_inv : ((tensorRightAssoc T).mapId ((a, b), c)).inv =
    (T.mapId (a, T.obj (b, c))).inv ≫
      T.map₂ (𝟙 (𝟙 a) ×ₘ ((T.mapId (b, c)).inv ≫ T.map₂ (𝟙 (𝟙 b) ×ₘ 𝟙 (𝟙 c)))) := by
  have e : (T.mapId (b, c)).inv ≫ T.map₂ (𝟙 (𝟙 b) ×ₘ 𝟙 (𝟙 c)) = (T.mapId (b, c)).inv :=
    (congrArg (_ ≫ ·) (T.map₂_id (𝟙 b ×ₘ 𝟙 c))).trans (Category.comp_id _)
  rw [e]
  exact congrArg Iso.inv (Iso.ext (tensorRightAssoc_mapId T ((a, b), c)))

end

/-- Associators of tensor decompositions are natural. -/
theorem assocIso_naturality {A : Type*} [Category A] [MonoidalCategory A]
    {d e f d' e' f' de ef de' ef' p q p' q' : A} (t₁ : p ≅ de ⊗ f) (t₂ : de ≅ d ⊗ e)
    (t₃ : q ≅ d ⊗ ef) (t₄ : ef ≅ e ⊗ f) (t₁' : p' ≅ de' ⊗ f') (t₂' : de' ≅ d' ⊗ e')
    (t₃' : q' ≅ d' ⊗ ef') (t₄' : ef' ≅ e' ⊗ f') (x : d ⟶ d') (y : e ⟶ e') (z : f ⟶ f') :
    (t₁.hom ≫ ((t₂.hom ≫ (x ⊗ₘ y) ≫ t₂'.inv) ⊗ₘ z) ≫ t₁'.inv) ≫ (assocIso t₁' t₂' t₃' t₄').hom =
      (assocIso t₁ t₂ t₃ t₄).hom ≫
        (t₃.hom ≫ (x ⊗ₘ (t₄.hom ≫ (y ⊗ₘ z) ≫ t₄'.inv)) ≫ t₃'.inv) := by
  simp only [assocIso, Iso.trans_hom, Category.assoc, tensorIso_hom, Iso.symm_hom, Iso.refl_hom,
    Iso.inv_hom_id_assoc, tensorHom_comp_tensorHom_assoc, Category.comp_id, Iso.inv_hom_id]
  have h : t₂.hom ≫ (x ⊗ₘ y) ⊗ₘ z = (t₂.hom ⊗ₘ 𝟙 f) ≫ ((x ⊗ₘ y) ⊗ₘ z) := by
    rw [tensorHom_comp_tensorHom, Category.id_comp]
  rw [h, Category.assoc, associator_naturality_assoc]
  simp only [tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.id_comp]

/-- The naturality of the associator at companions is coherent. -/
theorem isCoherent_assocNat_companion (φ : a.cell ⟶ a'.cell) (ψ : b.cell ⟶ b'.cell)
    (χ : c.cell ⟶ c'.cell) :
    IsCoherent (a := (tensor C).obj ((tensor C).obj (a, b), c))
      (b := (tensor C).obj (a', (tensor C).obj (b', c')))
      (liftComp (liftTensor (liftTensor (Iso.refl (companionHom φ)) (Iso.refl (companionHom ψ)))
        (Iso.refl (companionHom χ))) (Iso.refl (companionHom (α_ a'.cell b'.cell c'.cell).hom)))
      (liftComp (Iso.refl (companionHom (α_ a.cell b.cell c.cell).hom))
        (liftTensor (Iso.refl (companionHom φ)) (liftTensor (Iso.refl (companionHom ψ))
          (Iso.refl (companionHom χ)))))
      ((tensorAssociator C).assocNat (companionHom φ) (companionHom ψ) (companionHom χ)).hom := by
  have r {x y : HomotopyTwoCategory C} (θ : x.cell ⟶ y.cell) :
      Corresponds (companionArrow θ) (companionArrow θ) (𝟙 (𝟙 x))
        (Iso.refl (companionHom θ)).hom := corresponds_id _
  have t := corresponds_tensorAssoc_mapId a b c
  refine isCoherent_companionSquare (isOver_assocOneIso ((companionHom φ ×ₘ companionHom ψ) ×ₘ
    companionHom χ)) ?_ (corresponds_liftTensor (corresponds_liftTensor (r φ) (r ψ)) (r χ))
      (corresponds_liftTensor (r φ) (corresponds_liftTensor (r ψ) (r χ)))
      ((t.symm t.source t.target).of_eq ?_ ?_) ?_
  · exact associator_naturality φ ψ χ
  · exact tensorLeftAssoc_mapId_inv (tensor C) a b c
  · exact tensorRightAssoc_mapId_inv (tensor C) a b c
  · exact assocIso_naturality ..

/-- The naturality of the associator is coherent. -/
theorem isCoherent_assocNat (u : companionHom φ ≅ H) (v : companionHom ψ ≅ L)
    (w : companionHom χ ≅ M) :
    IsCoherent (a := (tensor C).obj ((tensor C).obj (a, b), c))
      (b := (tensor C).obj (a', (tensor C).obj (b', c')))
      (liftComp (liftTensor (liftTensor u v) w)
        (Iso.refl (companionHom (α_ a'.cell b'.cell c'.cell).hom)))
      (liftComp (Iso.refl (companionHom (α_ a.cell b.cell c.cell).hom))
        (liftTensor u (liftTensor v w))) ((tensorAssociator C).assocNat H L M).hom := by
  have k := companionSquare_naturality (isOver_assocOneIso ((companionHom φ ×ₘ companionHom ψ) ×ₘ
    companionHom χ)) (isOver_assocOneIso ((H ×ₘ L) ×ₘ M))
    (corresponds_tensorAssoc_map₂ ((u.hom ×ₘ v.hom) ×ₘ w.hom))
  refine IsCoherent.of_comp ((((isCoherent_self u).tensor (isCoherent_self v)).tensor
    (isCoherent_self w)).whiskerRight (Iso.refl _)) ?_
  exact k ▸ (isCoherent_assocNat_companion φ ψ χ).comp
    (((isCoherent_self u).tensor ((isCoherent_self v).tensor (isCoherent_self w))).whiskerLeft
      (Iso.refl _))

/-- Isomorphisms with a unit are natural. -/
theorem cancelUnit_naturality {X Y : smc.{u, v}.Obj} {l : X ⟶ Y} {p q d e : Y.carrier}
    (t : p ≅ l.toFunctor.obj (𝟙_ X.carrier) ⊗ d) (t' : q ≅ l.toFunctor.obj (𝟙_ X.carrier) ⊗ e)
    (x : d ⟶ e) : (t.hom ≫ (𝟙 _ ⊗ₘ x) ≫ t'.inv) ≫ (cancelUnit l t').hom =
      (cancelUnit l t).hom ≫ x := by
  simp [cancelUnit, MonoidalCategory.whisker_exchange_assoc]

/-- Isomorphisms with a unit on the right are natural. -/
theorem swap_cancelUnit_naturality {X Y : smc.{u, v}.Obj} {l : X ⟶ Y} {p q p' q' d e : Y.carrier}
    (t : p ≅ d ⊗ l.toFunctor.obj (𝟙_ X.carrier)) (s : q ≅ l.toFunctor.obj (𝟙_ X.carrier) ⊗ d)
    (t' : p' ≅ e ⊗ l.toFunctor.obj (𝟙_ X.carrier)) (s' : q' ≅ l.toFunctor.obj (𝟙_ X.carrier) ⊗ e)
    (x : d ⟶ e) : (t.hom ≫ (x ⊗ₘ 𝟙 _) ≫ t'.inv) ≫ (swapTensor t' s' ≪≫ cancelUnit l s').hom =
      (swapTensor t s ≪≫ cancelUnit l s).hom ≫ x := by
  simp [cancelUnit, swapTensor, MonoidalCategory.whisker_exchange_assoc]

/-- The naturality of the left unitor is coherent. -/
theorem isCoherent_leftUnitorNat (u : companionHom φ ≅ H) :
    IsCoherent (a := (tensor C).obj (tensorUnit C, a)) (b := a')
      (liftComp (liftTensor (companionId (tensorUnit C)) u)
        (Iso.refl (companionHom (MonoidalCategory.leftUnitor a'.cell).hom)))
      (liftComp (Iso.refl (companionHom (MonoidalCategory.leftUnitor a.cell).hom)) u)
      ((leftUnitor C).hom.naturality H).hom := by
  have k := companionSquare_naturality (isOver_leftUnitorOne (companionHom φ))
    (isOver_leftUnitorOne H) (corresponds_leftUnitorOne u.hom)
  have t := corresponds_leftUnitorOne_id a
  have i : Corresponds (companionArrow φ) (companionArrow φ) (𝟙 (𝟙 a))
    (Iso.refl (companionHom φ)).hom := corresponds_id _
  have e : tensorClass (𝟙 (𝟙 (tensorUnit C))) (𝟙 (𝟙 a)) = 𝟙 _ :=
    (tensor C).map₂_id (𝟙 (tensorUnit C) ×ₘ 𝟙 a)
  have l := isCoherent_companionSquare (isOver_leftUnitorOne (companionHom φ))
    (MonoidalCategory.id_tensorHom (𝟙_ _) φ ▸ MonoidalCategory.leftUnitor_naturality φ)
    (corresponds_liftTensor (corresponds_companionId (tensorUnit C)) i) i
    ((Corresponds.symm (y := Iso.refl _) t t.source t.target).of_eq
      ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) e.symm)) rfl) (cancelUnit_naturality _ _ _)
  exact IsCoherent.of_comp ((isCoherent_id.tensor (isCoherent_self u)).whiskerRight (Iso.refl _))
    (k ▸ l.comp ((isCoherent_self u).whiskerLeft (Iso.refl _)))

/-- The naturality of the right unitor is coherent. -/
theorem isCoherent_rightUnitorNat (u : companionHom φ ≅ H) :
    IsCoherent (a := (tensor C).obj (a, tensorUnit C)) (b := a')
      (liftComp (liftTensor u (companionId (tensorUnit C)))
        (Iso.refl (companionHom (MonoidalCategory.rightUnitor a'.cell).hom)))
      (liftComp (Iso.refl (companionHom (MonoidalCategory.rightUnitor a.cell).hom)) u)
      ((rightUnitor C).hom.naturality H).hom := by
  have k := companionSquare_naturality (isOver_rightUnitorOne (companionHom φ))
    (isOver_rightUnitorOne H) (corresponds_rightUnitorOne u.hom)
  have t := corresponds_rightUnitorOne_id a
  have i : Corresponds (companionArrow φ) (companionArrow φ) (𝟙 (𝟙 a))
    (Iso.refl (companionHom φ)).hom := corresponds_id _
  have e : tensorClass (𝟙 (𝟙 a)) (𝟙 (𝟙 (tensorUnit C))) = 𝟙 _ :=
    (tensor C).map₂_id (𝟙 a ×ₘ 𝟙 (tensorUnit C))
  have l := isCoherent_companionSquare (isOver_rightUnitorOne (companionHom φ))
    (MonoidalCategory.tensorHom_id φ (𝟙_ _) ▸ MonoidalCategory.rightUnitor_naturality φ)
    (corresponds_liftTensor i (corresponds_companionId (tensorUnit C))) i
    ((Corresponds.symm (y := Iso.refl _) t t.source t.target).of_eq
      ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) e.symm)) rfl)
        (swap_cancelUnit_naturality _ _ _ _ _)
  exact IsCoherent.of_comp (((isCoherent_self u).tensor isCoherent_id).whiskerRight (Iso.refl _))
    (k ▸ l.comp ((isCoherent_self u).whiskerLeft (Iso.refl _)))

end

end StatementNotions.HomotopyTwoCategory
