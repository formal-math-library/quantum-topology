/-
The regular module category, and the pairing of a module category with it.
-/
import Canon.Lemmas.TensorCat.Suspension.Box

/-!
# The regular module category as a unit

For a finite semisimple `A`, the category `A` acted on by its tensor product is an object
`regular k A` of `Mod(A)`. For a braided `A` the action is a universal pairing
`(x, a) ↦ x ⊙ᵣ a` of `X` and the regular module category into `X`; the reason is that a crossed
functor with a variable in the regular module category is fixed by its slice at the unit. So for
any universal pairing of `X` with the regular module category the slice at the unit is dense and
has every module functor out of `X` as a restriction.

## Main definitions and results

* `TensorCat.Suspension.regular`: the regular module category.
* `TensorCat.Suspension.rightAct`, `TensorCat.Suspension.leftAct`: the two pairings, universal by
  `isUniversal_rightAct` and `isUniversal_leftAct`.
* `TensorCat.Suspension.Multi.IsUniversal.flip`: universal pairings and exchange of the variables.
* `TensorCat.Suspension.Multi.IsUniversal.isDense_left_one`,
  `TensorCat.Suspension.Multi.IsUniversal.lifts_left_one`: the slice at the unit, with mirror
  images `isDense_right_one` and `lifts_right_one`.
-/

universe w v u

open CategoryTheory MonoidalCategory MonoidalRightAction Functor.OplaxRightLinear

open scoped MonoidalRightAction

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace TensorCat.Suspension

open SemisimpleModuleCat

variable {k : Type w} [Field k] {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] [IsFiniteAbelian k A]
  [IsSemisimple A]

variable (k A) in
/-- The category `A` acted on from the right by its tensor product. -/
@[reducible]
def regular : SemisimpleModuleCat.{v, u} k A where
  carrier := A
  action := selRightfAction A
  isLinearRightAction :=
    { add_actionHomLeft := fun f g a =>
        MonoidalPreadditive.add_whiskerRight (f := f) (g := g) (X := a)
      smul_actionHomLeft := fun c _ _ f a => MonoidalLinear.smul_whiskerRight c f a
      actionHomRight_add := fun m _ _ f g =>
        MonoidalPreadditive.whiskerLeft_add (f := f) (g := g) (X := m)
      actionHomRight_smul := fun c m _ _ f => MonoidalLinear.whiskerLeft_smul m c f }

/-- The shape of one variable in the regular module category. -/
abbrev regularShape : ActionShape.{w, v, u} k A := ActionShape.leaf (regular k A)

variable {X T : SemisimpleModuleCat.{v, u} k A} {Sh : ActionShape.{w, v, u} k A}

namespace Multi

omit [IsFiniteAbelian k A] [IsSemisimple A] in
/-- The components of an isomorphism of multilinear functors, as isomorphisms. -/
def appIsoAt {Φ Φ' : Multi Sh T} (e : Φ ≅ Φ') (i : Sh.I) :
    Φ.functor.obj i ≅ Φ'.functor.obj i :=
  ⟨e.hom.nat.app i, e.inv.nat.app i, hom_inv_app e i, inv_hom_app e i⟩

variable (Θ : Multi (Sh.prod (regularShape (k := k) (A := A))) T)

/-- A value at `a` is the value at the unit with `a` acting. -/
def regularIso (i : Sh.I) (a : A) : Θ.functor.obj (i, a) ≅ Θ.functor.obj (i, 𝟙_ A) ⊙ᵣ a :=
  Θ.functor.mapIso (X := (i, a)) (Y := (i, 𝟙_ A ⊗ a)) (Iso.prod (Iso.refl i) (λ_ a).symm) ≪≫
    Θ.lin (.inr ()) (i, 𝟙_ A) a

/-- The comparison with the value at the unit is natural. -/
theorem regularIso_natural {i i' : Sh.I} (f : i ⟶ i') {a a' : A} (g : a ⟶ a') :
    Θ.functor.map (X := (i, a)) (Y := (i', a')) (f, g) ≫ (Θ.regularIso i' a').hom =
      (Θ.regularIso i a).hom ≫
        Θ.functor.map (X := (i, 𝟙_ A)) (Y := (i', 𝟙_ A)) (f, 𝟙 _) ⊵ᵣ a ≫
          Θ.functor.obj (i', 𝟙_ A) ⊴ᵣ g := by
  have h₁ : Θ.functor.map (X := (i, 𝟙_ A ⊗ a)) (Y := (i', 𝟙_ A ⊗ a)) (f, 𝟙 (𝟙_ A) ▷ a) ≫
      (Θ.lin (.inr ()) (i', 𝟙_ A) a).hom = (Θ.lin (.inr ()) (i, 𝟙_ A) a).hom ≫
        Θ.functor.map (X := (i, 𝟙_ A)) (Y := (i', 𝟙_ A)) (f, 𝟙 _) ⊵ᵣ a :=
    Θ.lin_natural (.inr ()) (i := (i, 𝟙_ A)) (i' := (i', 𝟙_ A)) (f, 𝟙 _) a
  have h₂ : Θ.functor.map (X := (i', 𝟙_ A ⊗ a)) (Y := (i', 𝟙_ A ⊗ a')) (𝟙 i', 𝟙_ A ◁ g) ≫
      (Θ.lin (.inr ()) (i', 𝟙_ A) a').hom = (Θ.lin (.inr ()) (i', 𝟙_ A) a).hom ≫
        Θ.functor.obj (i', 𝟙_ A) ⊴ᵣ g :=
    Θ.lin_naturalA (.inr ()) (i', 𝟙_ A) g
  simp only [regularIso, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  rw [← reassoc_of% h₁, ← h₂]
  simp only [← Functor.map_comp_assoc]
  refine congrArg (fun t => Θ.functor.map t ≫ _) (Prod.ext ?_ ?_)
  · change f ≫ 𝟙 i' = 𝟙 i ≫ f ≫ 𝟙 i'
    simp
  · change g ≫ (λ_ a').inv = (λ_ a).inv ≫ 𝟙 (𝟙_ A) ▷ a ≫ 𝟙_ A ◁ g
    simp

/-- The comparison with the value at the unit and the action in the regular variable. -/
theorem regularIso_tensor (i : Sh.I) (a d : A) :
    (Θ.lin (.inr ()) (i, a) d).hom ≫ (Θ.regularIso i a).hom ⊵ᵣ d =
      (Θ.regularIso i (a ⊗ d)).hom ≫ (αᵣ (Θ.functor.obj (i, 𝟙_ A)) a d).hom := by
  have h₁ : (Θ.lin (.inr ()) (i, 𝟙_ A) (a ⊗ d)).hom ≫
      (αᵣ (Θ.functor.obj (i, 𝟙_ A)) a d).hom =
      Θ.functor.map (X := (i, 𝟙_ A ⊗ (a ⊗ d))) (Y := (i, (𝟙_ A ⊗ a) ⊗ d))
          (𝟙 i, (α_ (𝟙_ A) a d).inv) ≫ (Θ.lin (.inr ()) (i, 𝟙_ A ⊗ a) d).hom ≫
        (Θ.lin (.inr ()) (i, 𝟙_ A) a).hom ⊵ᵣ d :=
    Θ.lin_assoc (.inr ()) (i, 𝟙_ A) a d
  have h₂ : Θ.functor.map (X := (i, a ⊗ d)) (Y := (i, (𝟙_ A ⊗ a) ⊗ d))
      ((Sh.prod regularShape).map (Sum.inr ()) (i := (i, a)) (i' := (i, 𝟙_ A ⊗ a))
        (𝟙 i, (λ_ a).inv) d) ≫ (Θ.lin (.inr ()) (i, 𝟙_ A ⊗ a) d).hom =
      (Θ.lin (.inr ()) (i, a) d).hom ≫
        Θ.functor.map (X := (i, a)) (Y := (i, 𝟙_ A ⊗ a)) (𝟙 i, (λ_ a).inv) ⊵ᵣ d :=
    Θ.lin_natural (.inr ()) (i := (i, a)) (i' := (i, 𝟙_ A ⊗ a)) (𝟙 i, (λ_ a).inv) d
  simp only [regularIso, Iso.trans_hom, Functor.mapIso_hom, comp_actionHomLeft, Category.assoc]
  rw [h₁]
  change (Θ.lin (.inr ()) (i, a) d).hom ≫
      Θ.functor.map (X := (i, a)) (Y := (i, 𝟙_ A ⊗ a)) (𝟙 i, (λ_ a).inv) ⊵ᵣ d ≫ _ = _
  rw [← reassoc_of% h₂, ← Functor.map_comp_assoc]
  refine congrArg (fun t => Θ.functor.map t ≫ _) (Prod.ext ?_ ?_)
  · change 𝟙 i = 𝟙 i ≫ 𝟙 i
    simp
  · change (λ_ a).inv ▷ d = (λ_ (a ⊗ d)).inv ≫ (α_ (𝟙_ A) a d).inv
    simp

/-- The comparison at the unit itself is the unit of the action. -/
theorem regularIso_one (i : Sh.I) :
    (Θ.regularIso i (𝟙_ A)).hom ≫ (ρᵣ (Θ.functor.obj (i, 𝟙_ A))).hom = 𝟙 _ := by
  have h : (Θ.lin (.inr ()) (i, 𝟙_ A) (𝟙_ A)).hom ≫ (ρᵣ (Θ.functor.obj (i, 𝟙_ A))).hom =
      Θ.functor.map (X := (i, 𝟙_ A ⊗ 𝟙_ A)) (Y := (i, 𝟙_ A)) (𝟙 i, (ρ_ (𝟙_ A)).hom) :=
    Θ.lin_unit (.inr ()) (i, 𝟙_ A)
  simp only [regularIso, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  rw [h, ← Functor.map_comp]
  refine (congrArg Θ.functor.map (Prod.ext ?_ ?_)).trans (Θ.functor.map_id _)
  · exact Category.id_comp _
  · change (λ_ (𝟙_ A)).inv ≫ (ρ_ (𝟙_ A)).hom = 𝟙 _
    rw [← unitors_equal]
    exact (λ_ (𝟙_ A)).inv_hom_id

variable {Θ}

/-- A transformation is fixed by its components at the unit. -/
theorem regular_ext {Θ' : Multi (Sh.prod (regularShape (k := k) (A := A))) T} {u w : Θ ⟶ Θ'}
    (h : ∀ i, u.nat.app (i, 𝟙_ A) = w.nat.app (i, 𝟙_ A)) : u = w := by
  refine Multi.hom_ext fun p => ?_
  obtain ⟨i, a⟩ := p
  have hn : ∀ t : Θ ⟶ Θ', t.nat.app (i, a) ≫ (Θ'.regularIso i a).hom =
      (Θ.regularIso i a).hom ≫ t.nat.app (i, 𝟙_ A) ⊵ᵣ a := fun t => by
    simp only [regularIso, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
    rw [← NatTrans.naturality_assoc]
    exact congrArg (_ ≫ ·) (t.comm (.inr ()) (i, 𝟙_ A) a)
  rw [← cancel_mono (Θ'.regularIso i a).hom, hn u, hn w, h i]

end Multi

variable [BraidedCategory A]

variable (X) in
/-- The pairing `(x, a) ↦ x ⊙ᵣ a` of a module category with the regular one. -/
def rightAct : Pairing X (regular k A) X where
  functor :=
    { obj := fun p => p.1 ⊙ᵣ p.2
      map := fun {p q} f => f.1 ⊵ᵣ p.2 ≫ q.1 ⊴ᵣ f.2
      map_id := fun p => by
        change (𝟙 p.1) ⊵ᵣ p.2 ≫ p.1 ⊴ᵣ (𝟙 p.2 : (p.2 : A) ⟶ p.2) = 𝟙 _
        simp
      map_comp := fun {p q r} f g => by
        change (f.1 ≫ g.1) ⊵ᵣ p.2 ≫ r.1 ⊴ᵣ ((f.2 ≫ g.2 : (p.2 : A) ⟶ r.2)) = _
        simp [action_exchange_assoc] }
  lin s p c := match s with
    | .inl _ => swap p.1 c p.2
    | .inr _ => αᵣ p.1 p.2 c
  lin_natural s {p q} f c := by
    rcases s with s | s
    · change ((f.1 ⊵ᵣ c) ⊵ᵣ p.2 ≫ (q.1 ⊙ᵣ c) ⊴ᵣ f.2) ≫ (swap q.1 c q.2).hom =
        (swap p.1 c p.2).hom ≫ (f.1 ⊵ᵣ p.2 ≫ q.1 ⊴ᵣ f.2) ⊵ᵣ c
      rw [Category.assoc, swap_naturality_right, swap_naturality_assoc, comp_actionHomLeft]
    · change (f.1 ⊵ᵣ (p.2 ⊗ c) ≫ q.1 ⊴ᵣ (f.2 ▷ c)) ≫ (αᵣ q.1 q.2 c).hom =
        (αᵣ p.1 p.2 c).hom ≫ (f.1 ⊵ᵣ p.2 ≫ q.1 ⊴ᵣ f.2) ⊵ᵣ c
      simp
  lin_naturalA s p {c c'} g := by
    rcases s with s | s
    · change ((p.1 ⊴ᵣ g) ⊵ᵣ p.2 ≫ (p.1 ⊙ᵣ c') ⊴ᵣ 𝟙 p.2) ≫ (swap p.1 c' p.2).hom =
        (swap p.1 c p.2).hom ≫ (p.1 ⊙ᵣ p.2) ⊴ᵣ g
      rw [actionHomRight_id, Category.comp_id, swap_naturality_left]
    · change ((𝟙 p.1) ⊵ᵣ (p.2 ⊗ c) ≫ p.1 ⊴ᵣ (p.2 ◁ g)) ≫ (αᵣ p.1 p.2 c').hom =
        (αᵣ p.1 p.2 c).hom ≫ (p.1 ⊙ᵣ p.2) ⊴ᵣ g
      simp
  lin_assoc s p c c' := by
    rcases s with s | s
    · change (swap p.1 (c ⊗ c') p.2).hom ≫ (αᵣ (p.1 ⊙ᵣ p.2) c c').hom =
        ((αᵣ p.1 c c').hom ⊵ᵣ p.2 ≫ _ ⊴ᵣ 𝟙 p.2) ≫
          (swap (p.1 ⊙ᵣ c) c' p.2).hom ≫ (swap p.1 c p.2).hom ⊵ᵣ c'
      rw [actionHomRight_id, Category.comp_id, swap_assoc_left]
    · change (αᵣ p.1 p.2 (c ⊗ c')).hom ≫ (αᵣ (p.1 ⊙ᵣ p.2) c c').hom =
        ((𝟙 p.1) ⊵ᵣ _ ≫ p.1 ⊴ᵣ (α_ p.2 c c').inv) ≫
          (αᵣ p.1 (p.2 ⊗ c) c').hom ≫ (αᵣ p.1 p.2 c).hom ⊵ᵣ c'
      rw [id_actionHomLeft, Category.id_comp,
        ← cancel_epi (p.1 ⊴ᵣ (α_ (p.2 : A) c c').hom), ← Category.assoc (p.1 ⊴ᵣ _) (p.1 ⊴ᵣ _),
        ← actionHomRight_comp, Iso.hom_inv_id, actionHomRight_id, Category.id_comp,
        actionHom_associator]
  lin_unit s p := by
    rcases s with s | s
    · change (swap p.1 (𝟙_ A) p.2).hom ≫ (ρᵣ (p.1 ⊙ᵣ p.2)).hom =
        (ρᵣ p.1).hom ⊵ᵣ p.2 ≫ p.1 ⊴ᵣ 𝟙 p.2
      rw [actionHomRight_id, Category.comp_id, swap_unit_left]
    · change (αᵣ p.1 p.2 (𝟙_ A)).hom ≫ (ρᵣ (p.1 ⊙ᵣ p.2)).hom =
        (𝟙 p.1) ⊵ᵣ _ ≫ p.1 ⊴ᵣ (ρ_ p.2).hom
      simp
  map_rel := by
    rintro ⟨x, a⟩ ⟨x', a'⟩ ⟨f, f'⟩ ⟨g, g'⟩ ⟨h, h'⟩ r (⟨hr, h₁, h₂⟩ | ⟨hr, h₁, h₂⟩)
    · obtain rfl : f' = g' := h₁
      obtain rfl : f' = h' := h₂
      obtain rfl : h = f + r • g := hr
      change ((f + r • g) ⊵ᵣ a ≫ x' ⊴ᵣ f' : x ⊙ᵣ a ⟶ x' ⊙ᵣ a') =
        (f ⊵ᵣ a ≫ x' ⊴ᵣ f') + r • (g ⊵ᵣ a ≫ x' ⊴ᵣ f')
      rw [IsLinearRightAction.add_actionHomLeft (k := k),
        IsLinearRightAction.smul_actionHomLeft (k := k), Preadditive.add_comp, Linear.smul_comp]
    · obtain rfl : f = g := h₁
      obtain rfl : f = h := h₂
      obtain rfl : h' = f' + r • g' := hr
      change (f ⊵ᵣ a ≫ x' ⊴ᵣ (f' + r • g') : x ⊙ᵣ a ⟶ x' ⊙ᵣ a') =
        (f ⊵ᵣ a ≫ x' ⊴ᵣ f') + r • (f ⊵ᵣ a ≫ x' ⊴ᵣ g')
      rw [IsLinearRightAction.actionHomRight_add (k := k),
        IsLinearRightAction.actionHomRight_smul (k := k), Preadditive.comp_add, Linear.comp_smul]

/-- The pairing with the regular module category is crossed. -/
theorem crossed_rightAct : (rightAct X).Crossed := fun _ _ x a c d => swap_assoc_right x c a d

/-- The comparison of a crossed pairing with its slice at the unit. -/
def regularLift {q : Pairing X (regular k A) T} (h : q.Crossed) :
    Multi.pushObj (Multi.toHom (q.left (𝟙_ A))) (rightAct X) ≅ q :=
  Multi.isoMk
    (NatIso.ofComponents (fun p => q.lin (.inl ()) (p.1, 𝟙_ A) p.2 ≪≫
      (q.regularIso p.1 p.2).symm) fun {p p'} f => by
      rw [← cancel_mono (q.regularIso p'.1 p'.2).hom]
      change (q.functor.map (X := (p.1 ⊙ᵣ p.2, 𝟙_ A)) (Y := (p'.1 ⊙ᵣ p'.2, 𝟙_ A))
            (f.1 ⊵ᵣ p.2 ≫ p'.1 ⊴ᵣ f.2, 𝟙 (𝟙_ A)) ≫
          (q.lin (.inl ()) (p'.1, 𝟙_ A) p'.2).hom ≫ (q.regularIso p'.1 p'.2).inv) ≫ _ =
        (((q.lin (.inl ()) (p.1, 𝟙_ A) p.2).hom ≫ (q.regularIso p.1 p.2).inv) ≫
          q.functor.map (X := (p.1, p.2)) (Y := (p'.1, p'.2)) (f.1, f.2)) ≫ _
      have h₁ : q.functor.map (X := (p.1 ⊙ᵣ p.2, 𝟙_ A)) (Y := (p'.1 ⊙ᵣ p.2, 𝟙_ A))
          (f.1 ⊵ᵣ p.2, 𝟙 _) ≫ (q.lin (.inl ()) (p'.1, 𝟙_ A) p.2).hom =
          (q.lin (.inl ()) (p.1, 𝟙_ A) p.2).hom ≫
            q.functor.map (X := (p.1, 𝟙_ A)) (Y := (p'.1, 𝟙_ A)) (f.1, 𝟙 _) ⊵ᵣ p.2 :=
        (q.left (𝟙_ A)).lin_natural () f.1 p.2
      have h₂ : q.functor.map (X := (p'.1 ⊙ᵣ p.2, 𝟙_ A)) (Y := (p'.1 ⊙ᵣ p'.2, 𝟙_ A))
          (p'.1 ⊴ᵣ f.2, 𝟙 _) ≫ (q.lin (.inl ()) (p'.1, 𝟙_ A) p'.2).hom =
          (q.lin (.inl ()) (p'.1, 𝟙_ A) p.2).hom ≫ q.functor.obj (p'.1, 𝟙_ A) ⊴ᵣ f.2 :=
        (q.left (𝟙_ A)).lin_naturalA () p'.1 f.2
      have h₃ : q.functor.map (X := (p.1 ⊙ᵣ p.2, 𝟙_ A)) (Y := (p'.1 ⊙ᵣ p'.2, 𝟙_ A))
          (f.1 ⊵ᵣ p.2 ≫ p'.1 ⊴ᵣ f.2, 𝟙 (𝟙_ A)) =
          q.functor.map (X := (p.1 ⊙ᵣ p.2, 𝟙_ A)) (Y := (p'.1 ⊙ᵣ p.2, 𝟙_ A))
              (f.1 ⊵ᵣ p.2, 𝟙 _) ≫
            q.functor.map (X := (p'.1 ⊙ᵣ p.2, 𝟙_ A)) (Y := (p'.1 ⊙ᵣ p'.2, 𝟙_ A))
              (p'.1 ⊴ᵣ f.2, 𝟙 _) :=
        (q.left (𝟙_ A)).functor.map_comp _ _
      rw [h₃]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [h₂, reassoc_of% h₁, q.regularIso_natural, Iso.inv_hom_id_assoc])
    fun s p c => by
      rcases s with s | s
      · have h₁ : (q.regularIso (p.1 ⊙ᵣ c) p.2).hom ≫
            (q.lin (.inl ()) (p.1, 𝟙_ A) c).hom ⊵ᵣ p.2 ≫
              (swap (q.functor.obj (p.1, 𝟙_ A)) c p.2).hom =
            (q.lin (.inl ()) (p.1, p.2) c).hom ≫ (q.regularIso p.1 p.2).hom ⊵ᵣ c := by
          have hn : q.functor.map (X := (p.1 ⊙ᵣ c, p.2)) (Y := (p.1 ⊙ᵣ c, 𝟙_ A ⊗ p.2))
              ((𝟙 p.1) ⊵ᵣ c, (λ_ (p.2 : A)).inv) ≫
                (q.lin (.inl ()) (p.1, 𝟙_ A ⊗ p.2) c).hom =
              (q.lin (.inl ()) (p.1, p.2) c).hom ≫
                q.functor.map (X := (p.1, p.2)) (Y := (p.1, 𝟙_ A ⊗ p.2))
                  (𝟙 p.1, (λ_ (p.2 : A)).inv) ⊵ᵣ c :=
            q.lin_natural (.inl ()) (i := (p.1, p.2)) (i' := (p.1, 𝟙_ A ⊗ p.2))
              (𝟙 p.1, (λ_ (p.2 : A)).inv) c
          rw [id_actionHomLeft] at hn
          simp only [Multi.regularIso, Iso.trans_hom, Functor.mapIso_hom, comp_actionHomLeft,
            Category.assoc]
          change q.functor.map (X := (p.1 ⊙ᵣ c, p.2)) (Y := (p.1 ⊙ᵣ c, 𝟙_ A ⊗ p.2))
              (𝟙 (p.1 ⊙ᵣ c), (λ_ (p.2 : A)).inv) ≫ _ = _
          rw [h () () p.1 (𝟙_ A) c p.2]
          exact (Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ _) hn).trans (Category.assoc _ _ _))
        have h₂ := map_swap (Multi.toHom (q.left (𝟙_ A))) p.1 c p.2
        change ((q.lin (.inl ()) (p.1 ⊙ᵣ c, 𝟙_ A) p.2).hom ≫
              (q.regularIso (p.1 ⊙ᵣ c) p.2).inv) ≫ (q.lin (.inl ()) (p.1, p.2) c).hom =
          (q.functor.map (X := ((p.1 ⊙ᵣ c) ⊙ᵣ p.2, 𝟙_ A)) (Y := ((p.1 ⊙ᵣ p.2) ⊙ᵣ c, 𝟙_ A))
              ((swap p.1 c p.2).hom, 𝟙 _) ≫ (q.lin (.inl ()) (p.1 ⊙ᵣ p.2, 𝟙_ A) c).hom) ≫
            ((q.lin (.inl ()) (p.1, 𝟙_ A) p.2).hom ≫ (q.regularIso p.1 p.2).inv) ⊵ᵣ c
        change q.functor.map (X := ((p.1 ⊙ᵣ c) ⊙ᵣ p.2, 𝟙_ A))
            (Y := ((p.1 ⊙ᵣ p.2) ⊙ᵣ c, 𝟙_ A)) ((swap p.1 c p.2).hom, 𝟙 _) ≫
            (q.lin (.inl ()) (p.1 ⊙ᵣ p.2, 𝟙_ A) c).hom ≫
              (q.lin (.inl ()) (p.1, 𝟙_ A) p.2).hom ⊵ᵣ c =
          (q.lin (.inl ()) (p.1 ⊙ᵣ c, 𝟙_ A) p.2).hom ≫
            (q.lin (.inl ()) (p.1, 𝟙_ A) c).hom ⊵ᵣ p.2 ≫
              (swap (q.functor.obj (p.1, 𝟙_ A)) c p.2).hom at h₂
        simp only [comp_actionHomLeft, Category.assoc]
        rw [reassoc_of% h₂]
        refine congrArg ((q.lin (.inl ()) (p.1 ⊙ᵣ c, 𝟙_ A) p.2).hom ≫ ·) ?_
        rw [Iso.inv_comp_eq, reassoc_of% h₁]
        simp [← comp_actionHomLeft]
      · have h₂ : (q.lin (.inl ()) (p.1, 𝟙_ A) (p.2 ⊗ c)).hom ≫
            (αᵣ (q.functor.obj (p.1, 𝟙_ A)) p.2 c).hom =
            q.functor.map (X := (p.1 ⊙ᵣ (p.2 ⊗ c), 𝟙_ A))
                (Y := ((p.1 ⊙ᵣ p.2) ⊙ᵣ c, 𝟙_ A)) ((αᵣ p.1 p.2 c).hom, 𝟙 _) ≫
              (q.lin (.inl ()) (p.1 ⊙ᵣ p.2, 𝟙_ A) c).hom ≫
                (q.lin (.inl ()) (p.1, 𝟙_ A) p.2).hom ⊵ᵣ c :=
          (q.left (𝟙_ A)).lin_assoc () p.1 p.2 c
        change ((q.lin (.inl ()) (p.1, 𝟙_ A) (p.2 ⊗ c)).hom ≫
              (q.regularIso p.1 (p.2 ⊗ c)).inv) ≫ (q.lin (.inr ()) (p.1, p.2) c).hom =
          (q.functor.map (X := (p.1 ⊙ᵣ (p.2 ⊗ c), 𝟙_ A)) (Y := ((p.1 ⊙ᵣ p.2) ⊙ᵣ c, 𝟙_ A))
              ((αᵣ p.1 p.2 c).hom, 𝟙 _) ≫ (q.lin (.inl ()) (p.1 ⊙ᵣ p.2, 𝟙_ A) c).hom) ≫
            ((q.lin (.inl ()) (p.1, 𝟙_ A) p.2).hom ≫ (q.regularIso p.1 p.2).inv) ⊵ᵣ c
        simp only [comp_actionHomLeft, Category.assoc]
        rw [← reassoc_of% h₂]
        refine congrArg ((q.lin (.inl ()) (p.1, 𝟙_ A) (p.2 ⊗ c)).hom ≫ ·) ?_
        rw [Iso.inv_comp_eq, ← reassoc_of% (q.regularIso_tensor p.1 p.2 c)]
        simp [← comp_actionHomLeft]

/-- The comparison with the slice at the unit is the unit of the action there. -/
theorem regularLift_one {q : Pairing X (regular k A) T} (h : q.Crossed) (x : X.carrier) :
    (regularLift h).hom.nat.app (x, 𝟙_ A) =
      q.functor.map (X := (x ⊙ᵣ 𝟙_ A, 𝟙_ A)) (Y := (x, 𝟙_ A)) ((ρᵣ x).hom, 𝟙 _) := by
  have h₁ : (q.regularIso x (𝟙_ A)).inv = (ρᵣ (q.functor.obj (x, 𝟙_ A))).hom :=
    (Iso.inv_eq_inv _ (ρᵣ (q.functor.obj (x, 𝟙_ A))).symm).2
      (((cancel_mono (ρᵣ (q.functor.obj (x, 𝟙_ A))).hom).1
        ((q.regularIso_one x).trans (Iso.inv_hom_id _).symm)))
  change (q.lin (.inl ()) (x, 𝟙_ A) (𝟙_ A)).hom ≫ (q.regularIso x (𝟙_ A)).inv = _
  rw [h₁]
  exact (q.left (𝟙_ A)).lin_unit () x

/-- The pairing with the regular module category is dense. -/
theorem isDense_rightAct : (rightAct X).IsDense where
  faithful T := ⟨fun {F G η θ} h => Subtype.ext (NatTrans.ext (funext fun x => by
    have hx : η.1.app (x ⊙ᵣ 𝟙_ A) = θ.1.app (x ⊙ᵣ 𝟙_ A) :=
      congrArg (fun t : Multi.pushObj F (rightAct X) ⟶ Multi.pushObj G (rightAct X) =>
        t.nat.app (x, 𝟙_ A)) h
    rw [← cancel_epi (F.functor.map (ρᵣ x : x ⊙ᵣ 𝟙_ A ≅ x).hom), η.1.naturality,
      θ.1.naturality, hx]))⟩
  full T := ⟨fun {F G} t => by
    let τ (x : X.carrier) : F.functor.obj (x ⊙ᵣ 𝟙_ A) ⟶ G.functor.obj (x ⊙ᵣ 𝟙_ A) :=
      t.nat.app (x, 𝟙_ A)
    let app (x : X.carrier) : F.functor.obj x ⟶ G.functor.obj x :=
      F.functor.map (ρᵣ x).inv ≫ τ x ≫ G.functor.map (ρᵣ x).hom
    have ht : ∀ x : X.carrier, F.functor.map (ρᵣ x).hom ≫ app x =
        τ x ≫ G.functor.map (ρᵣ x).hom := fun x => by
      simp [app, ← Functor.map_comp_assoc]
    have hn : ∀ {x y : X.carrier} (f : x ⟶ y),
        F.functor.map f ≫ app y = app x ≫ G.functor.map f := fun {x y} f => by
      have h : F.functor.map (f ⊵ᵣ 𝟙_ A ≫ y ⊴ᵣ 𝟙 (𝟙_ A)) ≫ τ y =
          τ x ≫ G.functor.map (f ⊵ᵣ 𝟙_ A ≫ y ⊴ᵣ 𝟙 (𝟙_ A)) :=
        t.nat.naturality (X := (x, 𝟙_ A)) (Y := (y, 𝟙_ A)) (f, 𝟙 _)
      rw [actionHomRight_id, Category.comp_id] at h
      rw [← cancel_epi (F.functor.map (ρᵣ x : x ⊙ᵣ 𝟙_ A ≅ x).hom), reassoc_of% (ht x),
        ← Functor.map_comp, ← Functor.map_comp_assoc, actionUnitIso_hom_naturality,
        Functor.map_comp, Functor.map_comp, Category.assoc, ht, reassoc_of% h]
    have hl : ∀ (x : X.carrier) (c : A),
        app (x ⊙ᵣ c) ≫ δᵣ G.functor x c = δᵣ F.functor x c ≫ app x ⊵ᵣ c := fun x c => by
      have h : τ (x ⊙ᵣ c) ≫ G.functor.map (swap x c (𝟙_ A)).hom ≫
          δᵣ G.functor (x ⊙ᵣ 𝟙_ A) c =
          (F.functor.map (swap x c (𝟙_ A)).hom ≫ δᵣ F.functor (x ⊙ᵣ 𝟙_ A) c) ≫
            τ x ⊵ᵣ c :=
        t.comm (.inl ()) (x, 𝟙_ A) c
      have h' := h =≫ G.functor.map (ρᵣ x).hom ⊵ᵣ c
      simp only [Category.assoc, ← δᵣ_naturality_left, ← comp_actionHomLeft, ← ht] at h'
      simp only [comp_actionHomLeft, ← δᵣ_naturality_left_assoc] at h'
      simp only [← Functor.map_comp_assoc, swap_unit_right] at h'
      rw [← cancel_epi (F.functor.map (ρᵣ (x ⊙ᵣ c) : (x ⊙ᵣ c) ⊙ᵣ 𝟙_ A ≅ x ⊙ᵣ c).hom),
        reassoc_of% (ht (x ⊙ᵣ c)), h']
    let η : F ⟶ G := hom₂Mk { app := app, naturality := fun _ _ f => hn f } hl
    refine ⟨η, Multi.regular_ext fun x => ?_⟩
    change η.1.app (x ⊙ᵣ 𝟙_ A) = τ x
    rw [← cancel_mono (G.functor.map (ρᵣ x).hom), ← η.1.naturality]
    exact ht x⟩

/-- The pairing with the regular module category is universal. -/
theorem isUniversal_rightAct : (rightAct X).IsUniversal where
  crossed := crossed_rightAct
  dense := isDense_rightAct
  lifts _ h := ⟨_, ⟨regularLift h⟩⟩

namespace Multi

omit [IsFiniteAbelian k A] [IsSemisimple A] [BraidedCategory A] in
/-- Exchanging the variables keeps a pairing dense. -/
theorem IsDense.flip {Y P : SemisimpleModuleCat.{v, u} k A} {p : Pairing X Y P}
    (hd : p.IsDense) : p.flip.IsDense where
  faithful T := ⟨fun {F G η θ} he => hd.hom_ext fun i =>
    congrArg (fun t : pushObj F p.flip ⟶ pushObj G p.flip => t.nat.app (i.2, i.1)) he⟩
  full T := ⟨fun {F G} t =>
    let t' : pushObj F p ⟶ pushObj G p :=
      (pushMap (𝟙 F) p) ≫ (flipFlip _).inv ≫ flipHom ((pushFlip F p).inv ≫ t ≫
        (pushFlip G p).hom) ≫ (flipFlip _).hom
    ⟨hd.lift t', Multi.hom_ext fun i => by
      change (hd.lift t').1.app (p.functor.obj (i.2, i.1)) = t.nat.app i
      rw [IsDense.lift_app]
      change 𝟙 _ ≫ 𝟙 _ ≫ (𝟙 _ ≫ t.nat.app i ≫ 𝟙 _) ≫ 𝟙 _ = _
      simp only [Category.comp_id, Category.id_comp]⟩⟩

end Multi

namespace Multi.IsUniversal

omit [IsFiniteAbelian k A] [IsSemisimple A]

variable {Y P : SemisimpleModuleCat.{v, u} k A}

/-- Exchanging the variables of a pairing that is universal for the reversed braiding. -/
theorem flip {p : Pairing X Y P}
    (h : @Multi.IsUniversal _ _ _ _ _ _ _ _ _ _ _ _ (reverseBraiding A) p) :
    p.flip.IsUniversal where
  crossed := Crossed.of_flip (@IsUniversal.crossed _ _ _ _ _ _ _ _ _ _ _ _ (reverseBraiding A) _ h)
  dense := (@IsUniversal.dense _ _ _ _ _ _ _ _ _ _ _ _ (reverseBraiding A) _ h).flip
  lifts q hq := by
    obtain ⟨F, ⟨e⟩⟩ := @IsUniversal.lifts _ _ _ _ _ _ _ _ _ _ _ _ (reverseBraiding A) _ h _ q.flip
      hq.flip
    exact ⟨F, ⟨pushFlip F p ≪≫ flipIso e ≪≫ flipFlip q⟩⟩

/-- Exchanging the variables of a universal pairing gives one for the reversed braiding. -/
theorem flip_reverse {p : Pairing X Y P} (h : p.IsUniversal) :
    @Multi.IsUniversal _ _ _ _ _ _ _ _ _ _ _ _ (reverseBraiding A) p.flip :=
  have hd : p.flip.IsDense := h.dense.flip
  have hc := h.crossed.flip
  have hl : ∀ {T : SemisimpleModuleCat.{v, u} k A} (q : Pairing Y X T),
      @Crossed _ _ _ _ _ _ _ _ _ _ _ _ (reverseBraiding A) q → p.flip.Lifts q := fun q hq => by
    obtain ⟨F, ⟨e⟩⟩ := h.lifts q.flip (Crossed.of_flip hq)
    exact ⟨F, ⟨pushFlip F p ≪≫ flipIso e ≪≫ flipFlip q⟩⟩
  letI := reverseBraiding A
  ⟨hc, hd, hl⟩

end Multi.IsUniversal

variable (X) in
/-- The pairing `(a, x) ↦ x ⊙ᵣ a` of the regular module category with a module category. -/
def leftAct : Pairing (regular k A) X X :=
  letI := reverseBraiding A
  (rightAct X).flip

/-- The pairing of the regular module category with a module category is universal. -/
theorem isUniversal_leftAct : (leftAct X).IsUniversal :=
  Multi.IsUniversal.flip
    (letI := reverseBraiding A
     isUniversal_rightAct)

namespace Multi.IsUniversal

variable {P : SemisimpleModuleCat.{v, u} k A}

/-- The slice at the unit of a universal pairing with the regular module category is dense. -/
theorem isDense_left_one {p : Pairing X (regular k A) P} (h : p.IsUniversal) :
    (p.left (𝟙_ A)).IsDense where
  faithful T := ⟨fun {F G η θ} he => by
    have hp : pushMap η p = pushMap θ p := regular_ext fun x =>
      congrArg (fun t : pushObj F (p.left (𝟙_ A)) ⟶ pushObj G (p.left (𝟙_ A)) => t.nat.app x) he
    exact h.dense.hom_ext fun i =>
      congrArg (fun t : pushObj F p ⟶ pushObj G p => t.nat.app i) hp⟩
  full T := ⟨fun {F G} t => by
    have hF := h.crossed.pushObj F
    have hG := h.crossed.pushObj G
    let t₁ : toHom ((pushObj F p).left (𝟙_ A)) ⟶ toHom ((pushObj G p).left (𝟙_ A)) :=
      hom₂Mk { app := fun x => t.nat.app x, naturality := fun _ _ f => t.nat.naturality f }
        fun x c => t.comm () x c
    let t' : pushObj F p ⟶ pushObj G p :=
      (regularLift hF).inv ≫ pushMap t₁ (rightAct X) ≫ (regularLift hG).hom
    refine ⟨h.dense.lift t', Multi.hom_ext fun x => ?_⟩
    change (h.dense.lift t').1.app (p.functor.obj (x, 𝟙_ A)) = t.nat.app x
    rw [IsDense.lift_app]
    change (regularLift hF).inv.nat.app (x, 𝟙_ A) ≫ t.nat.app (x ⊙ᵣ 𝟙_ A) ≫
      (regularLift hG).hom.nat.app (x, 𝟙_ A) = _
    rw [← cancel_epi (Multi.appIsoAt (regularLift hF) (x, 𝟙_ A)).hom]
    change (regularLift hF).hom.nat.app (x, 𝟙_ A) ≫ _ = _ ≫ _
    rw [Multi.hom_inv_app_assoc]
    refine (congrArg (_ ≫ ·) (regularLift_one hG x)).trans (Eq.trans ?_
      (congrArg (· ≫ _) (regularLift_one hF x)).symm)
    exact (t.nat.naturality (ρᵣ x).hom).symm⟩

/-- Every module functor out of `X` is a restriction along the slice at the unit. -/
theorem lifts_left_one {p : Pairing X (regular k A) P} (h : p.IsUniversal)
    (Θ : Multi (ActionShape.leaf X) T) : (p.left (𝟙_ A)).Lifts Θ := by
  obtain ⟨F, ⟨e⟩⟩ := h.lifts _ (crossed_rightAct.pushObj (toHom Θ))
  refine ⟨F, ⟨isoMk (NatIso.ofComponents (fun x => Multi.appIsoAt e (x, 𝟙_ A) ≪≫
    Θ.functor.mapIso (ρᵣ x)) fun {x y} f => ?_) fun _ x c => ?_⟩⟩
  · have hn : F.functor.map (p.functor.map (X := (x, 𝟙_ A)) (Y := (y, 𝟙_ A)) (f, 𝟙 _)) ≫
        e.hom.nat.app (y, 𝟙_ A) =
        e.hom.nat.app (x, 𝟙_ A) ≫ Θ.functor.map (f ⊵ᵣ 𝟙_ A ≫ y ⊴ᵣ 𝟙 (𝟙_ A)) :=
      e.hom.nat.naturality (X := (x, 𝟙_ A)) (Y := (y, 𝟙_ A)) (f, 𝟙 _)
    rw [actionHomRight_id, Category.comp_id] at hn
    change F.functor.map (p.functor.map (X := (x, 𝟙_ A)) (Y := (y, 𝟙_ A)) (f, 𝟙 _)) ≫
        e.hom.nat.app (y, 𝟙_ A) ≫ Θ.functor.map (ρᵣ y).hom =
      (e.hom.nat.app (x, 𝟙_ A) ≫ Θ.functor.map (ρᵣ x).hom) ≫ Θ.functor.map f
    rw [reassoc_of% hn, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
      actionUnitIso_hom_naturality]
  · have hc : e.hom.nat.app (x ⊙ᵣ c, 𝟙_ A) ≫ Θ.functor.map (swap x c (𝟙_ A)).hom ≫
        (Θ.lin () (x ⊙ᵣ 𝟙_ A) c).hom =
        (F.functor.map (p.lin (.inl ()) (x, 𝟙_ A) c).hom ≫ δᵣ F.functor _ c) ≫
          e.hom.nat.app (x, 𝟙_ A) ⊵ᵣ c :=
      e.hom.comm (.inl ()) (x, 𝟙_ A) c
    have hl : Θ.functor.map ((ρᵣ x).hom ⊵ᵣ c) ≫ (Θ.lin () x c).hom =
        (Θ.lin () (x ⊙ᵣ 𝟙_ A) c).hom ≫ Θ.functor.map (ρᵣ x).hom ⊵ᵣ c :=
      Θ.lin_natural () (ρᵣ x).hom c
    change (e.hom.nat.app (x ⊙ᵣ c, 𝟙_ A) ≫ Θ.functor.map (ρᵣ (x ⊙ᵣ c)).hom) ≫
        (Θ.lin () x c).hom =
      (F.functor.map (p.lin (.inl ()) (x, 𝟙_ A) c).hom ≫ δᵣ F.functor _ c) ≫
        (e.hom.nat.app (x, 𝟙_ A) ≫ Θ.functor.map (ρᵣ x).hom) ⊵ᵣ c
    refine ((congrArg (fun r => (_ ≫ Θ.functor.map r) ≫ _) (swap_unit_right x c).symm).trans ?_)
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) (comp_actionHomLeft _ _ c).symm).trans rfl)
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans rfl)
    refine Eq.trans ?_ (congrArg (· ≫ _) hc)
    refine (congrArg (fun r => (_ ≫ r) ≫ _) (Θ.functor.map_comp _ _)).trans ?_
    simp only [Category.assoc]
    exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) hl)

/-- The slice at the unit of a universal pairing of the regular module category with another is
dense. -/
theorem isDense_right_one {p : Pairing (regular k A) X P} (h : p.IsUniversal) :
    (p.right (𝟙_ A)).IsDense :=
  have h' := h.flip_reverse
  letI := reverseBraiding A
  isDense_left_one h'

/-- Every module functor out of `X` is a restriction along the slice at the unit in the first
variable. -/
theorem lifts_right_one {p : Pairing (regular k A) X P} (h : p.IsUniversal)
    (Θ : Multi (ActionShape.leaf X) T) : (p.right (𝟙_ A)).Lifts Θ :=
  have h' := h.flip_reverse
  letI := reverseBraiding A
  lifts_left_one h' Θ

end Multi.IsUniversal

end TensorCat.Suspension

end
