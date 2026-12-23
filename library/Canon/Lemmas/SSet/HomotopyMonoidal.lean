import Canon.Lemmas.SSet.HomotopyNaturality

/-!
# A coherent product makes the homotopy category monoidal

If a product on a simplicial set has invertible associativity and unit homotopies which obey Mac
Lane's rules, then its homotopy category is a monoidal category with the product of vertices
(`AdditionalLemmas.IsCoherent.monoidalCategory`). An action that obeys the rules makes the homotopy
category a module category (`AdditionalLemmas.IsCoherent.leftAction`).
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open AdditionalLemmas.NerveAction (mapEdge)

namespace AdditionalLemmas

variable {C M X Y : SSet.{u}}

/-- The homotopy category of a simplicial set. -/
abbrev Ho (X : SSet.{u}) : Type u := ((truncation 2).obj X).HomotopyCategory

/-- A vertex as an object of the homotopy category. -/
abbrev pt (x : X _⦋0⦌) : Ho X := Truncated.HomotopyCategory.mk (V := (truncation 2).obj X) x

/-- Two edges form an edge of the product. -/
def prodEdge {x x' : X _⦋0⦌} {y y' : Y _⦋0⦌} (e : Edge x x') (f : Edge y y') :
    Edge (X := X ⊗ Y) (x, y) (x', y') :=
  Edge.ofTruncated (e.toTruncated.tensor f.toTruncated)

/-- Three commuting squares in a row form a commuting rectangle. -/
theorem rectangle {D : Type*} [Category* D] {X₀ X₁ X₂ X₃ Y₀ Y₁ Y₂ Y₃ : D} {f₁ : X₀ ⟶ X₁}
    {f₂ : X₁ ⟶ X₂} {f₃ : X₂ ⟶ X₃} {g₁ : Y₀ ⟶ Y₁} {g₂ : Y₁ ⟶ Y₂} {g₃ : Y₂ ⟶ Y₃} {b₀ : X₀ ⟶ Y₀}
    {b₁ : X₁ ⟶ Y₁} {b₂ : X₂ ⟶ Y₂} {b₃ : X₃ ⟶ Y₃} (h₁ : f₁ ≫ b₁ = b₀ ≫ g₁)
    (h₂ : f₂ ≫ b₂ = b₁ ≫ g₂) (h₃ : f₃ ≫ b₃ = b₂ ≫ g₃) :
    f₁ ≫ f₂ ≫ f₃ ≫ b₃ = b₀ ≫ g₁ ≫ g₂ ≫ g₃ := by
  rw [h₃, reassoc_of% h₂, reassoc_of% h₁]

section Naturality

variable {t : C ⊗ C ⟶ C} {a : C ⊗ M ⟶ M} (β : Homotopy ((α_ C C M).inv ≫ t ▷ M ≫ a) (C ◁ a ≫ a))

set_option backward.isDefEq.respectTransparency.types false in
/-- The associativity of an action is natural in the first variable. -/
theorem assoc_naturality₁ {x x' : Ho C} (f : x ⟶ x') (y : C _⦋0⦌) (m : M _⦋0⦌) :
    (hoMap a).map (Prod.mkHom ((hoMap t).map (Prod.mkHom f (𝟙 (pt y)))) (𝟙 (pt m))) ≫
        edgeClass (β.component (x'.as.as, y, m)) =
      edgeClass (β.component (x.as.as, y, m)) ≫
        (hoMap a).map (Prod.mkHom f (𝟙 (pt (a.app (op ⦋0⦌) (y, m))))) := by
  let F : Ho C ⥤ Ho M := Prod.sectL _ (pt y) ⋙ hoMap t ⋙ Prod.sectL _ (pt m) ⋙ hoMap a
  let G : Ho C ⥤ Ho M := Prod.sectL _ (pt (a.app (op ⦋0⦌) (y, m))) ⋙ hoMap a
  let θ : F ⟶ G := Truncated.HomotopyCategory.mkNatTrans
    (fun x => edgeClass (β.component (x, y, m))) fun x x' e =>
    edgeClass_comp_eq_of_edge (e₁ := mapEdge a (mapEdge t (.ofTruncated e) (.id y)) (.id m))
      (e₄ := mapEdge a (.ofTruncated e) (.id (a.app (op ⦋0⦌) (y, m))))
      (edgeClass_naturality β (prodEdge (.ofTruncated e) (prodEdge (.id y) (.id m)))) rfl rfl rfl
      (congrArg (fun s => a.app _ (e.edge, s)) (SSet.σ_naturality_apply a 0 (y, m)).symm)
  exact θ.naturality f

set_option backward.isDefEq.respectTransparency.types false in
/-- The associativity of an action is natural in the second variable. -/
theorem assoc_naturality₂ (x : C _⦋0⦌) {y y' : Ho C} (f : y ⟶ y') (m : M _⦋0⦌) :
    (hoMap a).map (Prod.mkHom ((hoMap t).map (Prod.mkHom (𝟙 (pt x)) f)) (𝟙 (pt m))) ≫
        edgeClass (β.component (x, y'.as.as, m)) =
      edgeClass (β.component (x, y.as.as, m)) ≫
        (hoMap a).map (Prod.mkHom (𝟙 (pt x)) ((hoMap a).map (Prod.mkHom f (𝟙 (pt m))))) := by
  let F : Ho C ⥤ Ho M := Prod.sectR (pt x) _ ⋙ hoMap t ⋙ Prod.sectL _ (pt m) ⋙ hoMap a
  let G : Ho C ⥤ Ho M := Prod.sectL _ (pt m) ⋙ hoMap a ⋙ Prod.sectR (pt x) _ ⋙ hoMap a
  let θ : F ⟶ G := Truncated.HomotopyCategory.mkNatTrans
    (fun y => edgeClass (β.component (x, y, m))) fun y y' e =>
    edgeClass_comp_eq_of_edge (e₁ := mapEdge a (mapEdge t (.id x) (.ofTruncated e)) (.id m))
      (e₄ := mapEdge a (.id x) (mapEdge a (.ofTruncated e) (.id m)))
      (edgeClass_naturality β (prodEdge (.id x) (prodEdge (.ofTruncated e) (.id m)))) rfl rfl rfl
      rfl
  exact θ.naturality f

set_option backward.isDefEq.respectTransparency.types false in
/-- The associativity of an action is natural in the third variable. -/
theorem assoc_naturality₃ (x y : C _⦋0⦌) {m m' : Ho M} (f : m ⟶ m') :
    (hoMap a).map (Prod.mkHom (𝟙 (pt (t.app (op ⦋0⦌) (x, y)))) f) ≫
        edgeClass (β.component (x, y, m'.as.as)) =
      edgeClass (β.component (x, y, m.as.as)) ≫
        (hoMap a).map (Prod.mkHom (𝟙 (pt x)) ((hoMap a).map (Prod.mkHom (𝟙 (pt y)) f))) := by
  let F : Ho M ⥤ Ho M := Prod.sectR (pt (t.app (op ⦋0⦌) (x, y))) _ ⋙ hoMap a
  let G : Ho M ⥤ Ho M := Prod.sectR (pt y) _ ⋙ hoMap a ⋙ Prod.sectR (pt x) _ ⋙ hoMap a
  let θ : F ⟶ G := Truncated.HomotopyCategory.mkNatTrans
    (fun m => edgeClass (β.component (x, y, m))) fun m m' e =>
    edgeClass_comp_eq_of_edge (e₁ := mapEdge a (.id (t.app (op ⦋0⦌) (x, y))) (.ofTruncated e))
      (e₄ := mapEdge a (.id x) (mapEdge a (.id y) (.ofTruncated e)))
      (edgeClass_naturality β (prodEdge (.id x) (prodEdge (.id y) (.ofTruncated e))))
      (congrArg (fun s => a.app _ (s, e.edge)) (SSet.σ_naturality_apply t 0 (x, y)).symm) rfl rfl
      rfl
  exact θ.naturality f

set_option backward.isDefEq.respectTransparency.types false in
/-- The associativity of an action is natural. -/
theorem assoc_naturality {x x' y y' : Ho C} {m m' : Ho M} (f : x ⟶ x') (g : y ⟶ y') (h : m ⟶ m') :
    (hoMap a).map (Prod.mkHom ((hoMap t).map (Prod.mkHom f g)) h) ≫
        edgeClass (β.component (x'.as.as, y'.as.as, m'.as.as)) =
      edgeClass (β.component (x.as.as, y.as.as, m.as.as)) ≫
        (hoMap a).map (Prod.mkHom f ((hoMap a).map (Prod.mkHom g h))) := by
  have e₁ : (hoMap a).map (Prod.mkHom ((hoMap t).map (Prod.mkHom f g)) h) =
      (hoMap a).map (Prod.mkHom ((hoMap t).map (Prod.mkHom f (𝟙 y))) (𝟙 m)) ≫
        (hoMap a).map (Prod.mkHom ((hoMap t).map (Prod.mkHom (𝟙 x') g)) (𝟙 m)) ≫
          (hoMap a).map (Prod.mkHom (𝟙 _) h) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    refine congrArg (hoMap a).map (Prod.ext ?_ ?_)
    · refine Eq.trans ?_ (congrArg (_ ≫ ·) (Category.comp_id _)).symm
      rw [← Functor.map_comp]
      exact congrArg (hoMap t).map (Prod.ext (Category.comp_id f).symm (Category.id_comp g).symm)
    · exact ((Category.id_comp _).trans (Category.id_comp _)).symm
  have e₂ : (hoMap a).map (Prod.mkHom f ((hoMap a).map (Prod.mkHom g h))) =
      (hoMap a).map (Prod.mkHom f (𝟙 _)) ≫
        (hoMap a).map (Prod.mkHom (𝟙 x') ((hoMap a).map (Prod.mkHom g (𝟙 m)))) ≫
          (hoMap a).map (Prod.mkHom (𝟙 x') ((hoMap a).map (Prod.mkHom (𝟙 y') h))) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    refine congrArg (hoMap a).map (Prod.ext ?_ ?_)
    · exact ((congrArg (f ≫ ·) (Category.comp_id _)).trans (Category.comp_id _)).symm
    · refine Eq.trans ?_ (Category.id_comp _).symm
      change _ = (hoMap a).map _ ≫ (hoMap a).map _
      rw [← Functor.map_comp]
      exact congrArg (hoMap a).map (Prod.ext (Category.comp_id g).symm (Category.id_comp h).symm)
  rw [e₁, e₂, Category.assoc, Category.assoc]
  exact rectangle (assoc_naturality₁ β f y.as.as m.as.as)
    (assoc_naturality₂ β x'.as.as g m.as.as) (assoc_naturality₃ β x'.as.as y'.as.as h)

end Naturality

section Unit

variable {u : C _⦋0⦌} {a : C ⊗ M ⟶ M} (l : Homotopy (lift (const u) (𝟙 M) ≫ a) (𝟙 M))

/-- The edge from `u m` to `m` that removes the unit. -/
noncomputable def unitEdge (m : M _⦋0⦌) : Edge (a.app (op ⦋0⦌) (u, m)) m :=
  (l.component m).ofEq (congrArg (fun v => a.app (op ⦋0⦌) (v, m)) (const_app_zero u m)) rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- The removal of the unit from `u m` is natural. -/
theorem unit_naturality {m m' : Ho M} (f : m ⟶ m') :
    (hoMap a).map (Prod.mkHom (𝟙 (pt u)) f) ≫ edgeClass (unitEdge l m'.as.as) =
      edgeClass (unitEdge l m.as.as) ≫ f := by
  let F : Ho M ⥤ Ho M := Prod.sectR (pt u) _ ⋙ hoMap a
  let θ : F ⟶ 𝟭 _ := Truncated.HomotopyCategory.mkNatTrans
    (fun m => edgeClass (unitEdge l m)) fun m m' e =>
    edgeClass_comp_eq_of_edge (e₁ := mapEdge a (.id u) (.ofTruncated e)) (e₄ := .ofTruncated e)
      (edgeClass_naturality l (.ofTruncated e))
      (congrArg (fun s => a.app _ (s, e.edge)) (const_app_one u e.edge).symm) rfl rfl rfl
  exact θ.naturality f

variable {t : C ⊗ C ⟶ C} (r : Homotopy (lift (𝟙 C) (const u) ≫ t) (𝟙 C))

/-- The edge from `x u` to `x` that removes the unit. -/
noncomputable def rightUnitEdge (x : C _⦋0⦌) : Edge (t.app (op ⦋0⦌) (x, u)) x :=
  (r.component x).ofEq (congrArg (fun v => t.app (op ⦋0⦌) (x, v)) (const_app_zero u x)) rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- The removal of the unit from `x u` is natural. -/
theorem rightUnit_naturality {x x' : Ho C} (f : x ⟶ x') :
    (hoMap t).map (Prod.mkHom f (𝟙 (pt u))) ≫ edgeClass (rightUnitEdge r x'.as.as) =
      edgeClass (rightUnitEdge r x.as.as) ≫ f := by
  let F : Ho C ⥤ Ho C := Prod.sectL _ (pt u) ⋙ hoMap t
  let θ : F ⟶ 𝟭 _ := Truncated.HomotopyCategory.mkNatTrans
    (fun x => edgeClass (rightUnitEdge r x)) fun x x' e =>
    edgeClass_comp_eq_of_edge (e₁ := mapEdge t (.ofTruncated e) (.id u)) (e₄ := .ofTruncated e)
      (edgeClass_naturality r (.ofTruncated e))
      (congrArg (fun s => t.app _ (e.edge, s)) (const_app_one u e.edge).symm) rfl rfl rfl
  exact θ.naturality f

variable {α : Homotopy ((α_ C C C).inv ≫ t ▷ C ≫ t) (C ◁ t ≫ t)}
  {β : Homotopy ((α_ C C M).inv ≫ t ▷ M ≫ a) (C ◁ a ≫ a)} {l r}

/-- The triangle rule, for the edges that remove the unit. -/
theorem IsCoherent.triangle_unitEdge (h : IsCoherent α r β l) (x : C _⦋0⦌) (m : M _⦋0⦌) :
    edgeClass (β.component (x, u, m)) ≫ mapClass a (.id x) (unitEdge l m) =
      mapClass a (rightUnitEdge r x) (.id m) := by
  have key (v : C _⦋0⦌) (hv : v = u) (L : Edge (a.app (op ⦋0⦌) (v, m)) m)
      (R : Edge (t.app (op ⦋0⦌) (x, v)) x)
      (e : edgeClass (β.component (x, v, m)) ≫ mapClass a (.id x) L = mapClass a R (.id m)) :
      edgeClass (β.component (x, u, m)) ≫
        mapClass a (.id x) (L.ofEq (congrArg (fun v => a.app (op ⦋0⦌) (v, m)) hv) rfl) =
          mapClass a (R.ofEq (congrArg (fun v => t.app (op ⦋0⦌) (x, v)) hv) rfl) (.id m) := by
    subst hv
    exact e
  exact key _ (const_app_zero u m) _ _ (h.triangle x m)

end Unit

section Monoidal

/-- An invertible edge gives an isomorphism of the homotopy category. -/
noncomputable def edgeIso {x y : X _⦋0⦌} {e : Edge x y} (h : Nonempty e.InvStruct) :
    pt x ≅ pt y where
  hom := edgeClass e
  inv := edgeClass h.some.inv
  hom_inv_id := (edgeClass_comp h.some.homInvId).trans (Truncated.HomotopyCategory.homMk_id _)
  inv_hom_id := (edgeClass_comp h.some.invHomId).trans (Truncated.HomotopyCategory.homMk_id _)

variable {u : C _⦋0⦌} {t : C ⊗ C ⟶ C} {α : Homotopy ((α_ C C C).inv ≫ t ▷ C ≫ t) (C ◁ t ≫ t)}
  {r : Homotopy (lift (𝟙 C) (const u) ≫ t) (𝟙 C)} {l : Homotopy (lift (const u) (𝟙 C) ≫ t) (𝟙 C)}

set_option backward.isDefEq.respectTransparency.types false in
/-- If a product obeys Mac Lane's rules and its homotopies are invertible, it makes the homotopy
category monoidal. -/
noncomputable abbrev IsCoherent.monoidalCategory (h : IsCoherent α r α l)
    (hα : α.ComponentwiseInvertible) (hl : l.ComponentwiseInvertible)
    (hr : r.ComponentwiseInvertible) : MonoidalCategory (Ho C) where
  tensorObj x y := (hoMap t).obj (x, y)
  whiskerLeft x _ _ f := (hoMap t).map (Prod.mkHom (𝟙 x) f)
  whiskerRight f y := (hoMap t).map (Prod.mkHom f (𝟙 y))
  tensorHom f g := (hoMap t).map (Prod.mkHom f g)
  tensorUnit := pt u
  associator x y z := edgeIso (hα (x.as.as, y.as.as, z.as.as))
  leftUnitor x := edgeIso (e := unitEdge l x.as.as) ((hl x.as.as).map fun k => k.ofEq rfl)
  rightUnitor x := edgeIso (e := rightUnitEdge r x.as.as) ((hr x.as.as).map fun k => k.ofEq rfl)
  tensorHom_def f g :=
    (congrArg (hoMap t).map (Prod.ext (Category.comp_id f).symm (Category.id_comp g).symm)).trans
      ((hoMap t).map_comp (Prod.mkHom f (𝟙 _)) (Prod.mkHom (𝟙 _) g))
  id_tensorHom_id x y := (hoMap t).map_id (x, y)
  tensorHom_comp_tensorHom f f' g g' :=
    ((hoMap t).map_comp (Prod.mkHom f f') (Prod.mkHom g g')).symm
  whiskerLeft_id x y := (hoMap t).map_id (x, y)
  id_whiskerRight x y := (hoMap t).map_id (x, y)
  associator_naturality := assoc_naturality α
  leftUnitor_naturality := unit_naturality l
  rightUnitor_naturality := rightUnit_naturality r
  pentagon w x y z := h.pentagon w.as.as x.as.as y.as.as z.as.as
  triangle x y := h.triangle_unitEdge x.as.as y.as.as

end Monoidal

section Action

universe v₁ v₂ u₁ u₂

/-- **Kelly's rule for actions**: the triangle for the unit in the second place and the pentagon
imply the triangle for the unit in the first place. -/
theorem left_triangle {E : Type u₁} [Category.{v₁} E] [MonoidalCategory E] {D : Type u₂}
    [Category.{v₂} D] (A : E × D ⥤ D)
    (a : ∀ (x y : E) (m : D), A.obj (x ⊗ y, m) ≅ A.obj (x, A.obj (y, m)))
    (l : ∀ m : D, A.obj (𝟙_ E, m) ≅ m)
    (ha : ∀ {x x' y y' : E} {m m' : D} (f : x ⟶ x') (g : y ⟶ y') (h : m ⟶ m'),
      A.map (Prod.mkHom (f ⊗ₘ g) h) ≫ (a x' y' m').hom =
        (a x y m).hom ≫ A.map (Prod.mkHom f (A.map (Prod.mkHom g h))))
    (hl : ∀ {m m' : D} (f : m ⟶ m'),
      A.map (Prod.mkHom (𝟙 (𝟙_ E)) f) ≫ (l m').hom = (l m).hom ≫ f)
    (hp : ∀ (w x y : E) (m : D), A.map (Prod.mkHom (α_ w x y).hom (𝟙 m)) ≫ (a w (x ⊗ y) m).hom ≫
      A.map (Prod.mkHom (𝟙 w) (a x y m).hom) = (a (w ⊗ x) y m).hom ≫ (a w x (A.obj (y, m))).hom)
    (ht : ∀ (x : E) (m : D), (a x (𝟙_ E) m).hom ≫ A.map (Prod.mkHom (𝟙 x) (l m).hom) =
      A.map (Prod.mkHom (ρ_ x).hom (𝟙 m))) (x : E) (m : D) :
    A.map (Prod.mkHom (λ_ x).hom (𝟙 m)) = (a (𝟙_ E) x m).hom ≫ (l (A.obj (x, m))).hom := by
  have comp {y y' y'' : E} {n n' n'' : D} (f : y ⟶ y') (g : y' ⟶ y'') (h : n ⟶ n') (k : n' ⟶ n'') :
      A.map (Prod.mkHom f h) ≫ A.map (Prod.mkHom g k) = A.map (Prod.mkHom (f ≫ g) (h ≫ k)) :=
    (A.map_comp (Prod.mkHom f h) (Prod.mkHom g k)).symm
  have faithful {n n' : D} {f g : n ⟶ n'} (h : A.map (Prod.mkHom (𝟙 (𝟙_ E)) f) =
      A.map (Prod.mkHom (𝟙 (𝟙_ E)) g)) : f = g := by
    rw [← cancel_epi (l n).hom, ← hl, h, hl]
  apply faithful
  have : IsIso (A.map (Prod.mkHom (α_ (𝟙_ E) (𝟙_ E) x).hom (𝟙 m))) :=
    ⟨A.map (Prod.mkHom (α_ (𝟙_ E) (𝟙_ E) x).inv (𝟙 m)), by
      rw [comp, Iso.hom_inv_id, Category.comp_id]; exact A.map_id _, by
      rw [comp, Iso.inv_hom_id, Category.comp_id]; exact A.map_id _⟩
  rw [← cancel_epi (a (𝟙_ E) (𝟙_ E ⊗ x) m).hom,
    ← cancel_epi (A.map (Prod.mkHom (α_ (𝟙_ E) (𝟙_ E) x).hom (𝟙 m)))]
  have h₁ := ha (𝟙 (𝟙_ E)) (λ_ x).hom (𝟙 m)
  have h₂ := ha (ρ_ (𝟙_ E)).hom (𝟙 x) (𝟙 m)
  have h₃ : A.map (Prod.mkHom (𝟙 x) (𝟙 m)) = 𝟙 _ := A.map_id _
  have h₄ : A.map (Prod.mkHom (𝟙 (𝟙_ E)) ((a (𝟙_ E) x m).hom ≫ (l (A.obj (x, m))).hom)) =
      A.map (Prod.mkHom (𝟙 _) (a (𝟙_ E) x m).hom) ≫ A.map (Prod.mkHom (𝟙 _) (l _).hom) := by
    rw [comp, Category.comp_id]
  rw [← h₁, h₄, ← Category.assoc, comp, reassoc_of% hp, ht, ← h₃, ← h₂, id_tensorHom, tensorHom_id,
    MonoidalCategory.triangle, Category.comp_id]

variable {u : C _⦋0⦌} {t : C ⊗ C ⟶ C} {α : Homotopy ((α_ C C C).inv ≫ t ▷ C ≫ t) (C ◁ t ≫ t)}
  {r : Homotopy (lift (𝟙 C) (const u) ≫ t) (𝟙 C)} {l₀ : Homotopy (lift (const u) (𝟙 C) ≫ t) (𝟙 C)}
  {a : C ⊗ M ⟶ M} {β : Homotopy ((α_ C C M).inv ≫ t ▷ M ≫ a) (C ◁ a ≫ a)}
  {l : Homotopy (lift (const u) (𝟙 M) ≫ a) (𝟙 M)}

set_option backward.isDefEq.respectTransparency.types false in
/-- If an action obeys Mac Lane's rules and its homotopies are invertible, the homotopy category of
`C` acts on that of `M`. -/
noncomputable abbrev IsCoherent.leftAction (h₀ : IsCoherent α r α l₀)
    (hα : α.ComponentwiseInvertible) (hl₀ : l₀.ComponentwiseInvertible)
    (hr : r.ComponentwiseInvertible) (h : IsCoherent α r β l) (hβ : β.ComponentwiseInvertible)
    (hl : l.ComponentwiseInvertible) :
    letI := h₀.monoidalCategory hα hl₀ hr
    MonoidalLeftAction (Ho C) (Ho M) :=
  letI := h₀.monoidalCategory hα hl₀ hr
  { actionObj x m := (hoMap a).obj (x, m)
    actionHomLeft f m := (hoMap a).map (Prod.mkHom f (𝟙 m))
    actionHomRight x _ _ f := (hoMap a).map (Prod.mkHom (𝟙 x) f)
    actionHom f g := (hoMap a).map (Prod.mkHom f g)
    actionAssocIso x y m := edgeIso (hβ (x.as.as, y.as.as, m.as.as))
    actionUnitIso m := edgeIso (e := unitEdge l m.as.as) ((hl m.as.as).map fun k => k.ofEq rfl)
    actionHom_def f g :=
      (congrArg (hoMap a).map (Prod.ext (Category.comp_id f).symm (Category.id_comp g).symm)).trans
        ((hoMap a).map_comp (Prod.mkHom f (𝟙 _)) (Prod.mkHom (𝟙 _) g))
    actionHomRight_id x m := (hoMap a).map_id (x, m)
    id_actionHomLeft x m := (hoMap a).map_id (x, m)
    actionHom_comp f f' g g' := (hoMap a).map_comp (Prod.mkHom f g) (Prod.mkHom f' g')
    actionAssocIso_hom_naturality := assoc_naturality β
    actionUnitIso_hom_naturality f := (unit_naturality l f).symm
    whiskerLeft_actionHomLeft x _ _ f m := ((Iso.eq_comp_inv _).2
      (assoc_naturality₂ β x.as.as f m.as.as)).trans (Category.assoc _ _ _)
    whiskerRight_actionHomLeft y f m := ((Iso.eq_comp_inv _).2
      (assoc_naturality₁ β f y.as.as m.as.as)).trans (Category.assoc _ _ _)
    associator_actionHom w x y m := h.pentagon w.as.as x.as.as y.as.as m.as.as
    leftUnitor_actionHom := left_triangle (hoMap a)
      (fun x y m => edgeIso (hβ (x.as.as, y.as.as, m.as.as)))
      (fun m => edgeIso (e := unitEdge l m.as.as) ((hl m.as.as).map fun k => k.ofEq rfl))
      (assoc_naturality β) (unit_naturality l)
      (fun w x y m => h.pentagon w.as.as x.as.as y.as.as m.as.as)
      (fun x m => h.triangle_unitEdge x.as.as m.as.as)
    rightUnitor_actionHom x m := (h.triangle_unitEdge x.as.as m.as.as).symm }

end Action

end AdditionalLemmas
