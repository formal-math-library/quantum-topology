import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Maps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.LocallyExact

/-!
# Maps of presheaves that are bijective outside some objects

Let `P` be a property of the objects of a site. Let a map `a : A ⟶ G` of presheaves be bijective, up
to coverings and to objects with the property `P`. Then the maps from `A` to a sheaf that vanishes
on these objects are those from `G`.

## Main definitions and results

* `WebsterWilliamson.IsIsoOutside J P a`: the map is bijective outside the objects with the property
  `P`.
* `WebsterWilliamson.IsIsoOutside.existsUnique_comp_eq`: the maps to sheaves.
-/

open CategoryTheory Opposite StatementNotions.WebsterWilliamson

namespace WebsterWilliamson

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {R : Type} [CommRing R]
  {A G : Cᵒᵖ ⥤ ModuleCat.{0} R}

variable (J) in
/-- A map of presheaves is bijective outside the objects with the property `P`: every section in the
kernel vanishes, and every section of the second presheaf is in the image, on the members of a
covering that do not have this property. -/
structure IsIsoOutside (P : ObjectProperty C) (a : A ⟶ G) : Prop where
  exists_map_eq_zero {X : C} (v : A.obj (op X)) (hv : a.app (op X) v = 0) :
    ∃ T ∈ J X, ∀ ⦃Y⦄ (f : Y ⟶ X), T f → P Y ∨ A.map f.op v = 0
  exists_app_eq {X : C} (t : G.obj (op X)) :
    ∃ T ∈ J X, ∀ ⦃Y⦄ (f : Y ⟶ X), T f → P Y ∨ ∃ v, a.app (op Y) v = G.map f.op t

namespace IsIsoOutside

variable {P : ObjectProperty C} {a : A ⟶ G} (ha : IsIsoOutside J P a)
  {W : Sheaf J (ModuleCat.{0} R)} (hW : ∀ X, P X → Subsingleton (W.obj.obj (op X)))

include ha hW

/-- Two sections of `W` are equal if they are equal at the sections of `A` over a section of `G`. -/
theorem section_ext {X : C} (t : G.obj (op X)) {d d' : W.obj.obj (op X)}
    (h : ∀ ⦃Y⦄ (f : Y ⟶ X) (v : A.obj (op Y)), a.app (op Y) v = G.map f.op t →
      W.obj.map f.op d = W.obj.map f.op d') : d = d' := by
  obtain ⟨T, hT, h'⟩ := ha.exists_app_eq t
  refine StatementNotions.WebsterWilliamson.section_ext W hT fun Y f hf ↦ ?_
  obtain h' | ⟨v, hv⟩ := h' f hf
  · exact (hW Y h').elim _ _
  · exact h f v hv

/-- The value of a map to `W` only depends on the image under `a`. -/
theorem app_eq_app (b : A ⟶ W.obj) {X : C} {v v' : A.obj (op X)}
    (hv : a.app (op X) v = a.app (op X) v') : b.app (op X) v = b.app (op X) v' := by
  rw [← sub_eq_zero, ← map_sub] at hv ⊢
  obtain ⟨T, hT, h⟩ := ha.exists_map_eq_zero _ hv
  refine StatementNotions.WebsterWilliamson.section_ext W hT fun Y f hf ↦ ?_
  obtain h | h := h f hf
  · exact (hW Y h).elim _ _
  · exact (ConcreteCategory.congr_hom (b.naturality f.op) _).symm.trans
      ((congrArg (b.app (op Y)) h).trans ((map_zero _).trans (map_zero _).symm))

/-- The values of a map `b` to `W` at the sections of `A` over a section of `G` fit together. -/
theorem exists_value (hP : ∀ {X Y : C}, (Y ⟶ X) → P X → P Y) (b : A ⟶ W.obj) {X : C}
    (t : G.obj (op X)) : ∃ d : W.obj.obj (op X), ∀ ⦃Y⦄ (f : Y ⟶ X) (v : A.obj (op Y)),
      a.app (op Y) v = G.map f.op t → W.obj.map f.op d = b.app (op Y) v := by
  obtain ⟨T, hT, h⟩ := ha.exists_app_eq t
  have h₁ {Y} (f : Y ⟶ X) (hf : T f) : ∃ e : W.obj.obj (op Y), ∀ ⦃Z⦄ (g : Z ⟶ Y)
      (v : A.obj (op Z)), a.app (op Z) v = G.map (g ≫ f).op t →
        W.obj.map g.op e = b.app (op Z) v := by
    obtain h | ⟨v₀, hv₀⟩ := h f hf
    · exact ⟨0, fun Z g v _ ↦ (hW Z (hP g h)).elim _ _⟩
    · refine ⟨b.app (op Y) v₀, fun Z g v hv ↦ ?_⟩
      refine (ConcreteCategory.congr_hom (b.naturality g.op) v₀).symm.trans
        (ha.app_eq_app hW b ?_)
      rw [hv, op_comp, G.map_comp]
      exact (ConcreteCategory.congr_hom (a.naturality g.op) v₀).trans (congrArg (G.map g.op) hv₀)
  choose e he using @h₁
  have hW' : Presieve.IsSheaf J (W.obj ⋙ CategoryTheory.forget _) :=
    (isSheaf_iff_isSheaf_of_type J _).1
      (GrothendieckTopology.HasSheafCompose.isSheaf (F := CategoryTheory.forget _) W.obj W.property)
  have hx : Presieve.FamilyOfElements.Compatible (P := W.obj ⋙ CategoryTheory.forget _)
      (R := T.arrows) fun Y f hf ↦ e f hf := fun Y₁ Y₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ hg ↦ by
    refine ha.section_ext hW (G.map (g₁ ≫ f₁).op t) fun Z' g v hv ↦ ?_
    have h₂ : a.app (op Z') v = G.map ((g ≫ g₁) ≫ f₁).op t := by
      rw [hv, Category.assoc, op_comp (f := g), G.map_comp]
      rfl
    have h₃ {Y} (g₁ : Z ⟶ Y) (d : W.obj.obj (op Y)) :
        W.obj.map g.op (W.obj.map g₁.op d) = W.obj.map (g ≫ g₁).op d := by
      rw [op_comp, W.obj.map_comp]
      rfl
    refine (h₃ g₁ _).trans ((he f₁ hf₁ (g ≫ g₁) v h₂).trans (Eq.trans ?_ (h₃ g₂ _).symm))
    exact (he f₂ hf₂ (g ≫ g₂) v (by rw [h₂, Category.assoc, hg, Category.assoc])).symm
  obtain ⟨d, hd, -⟩ := hW' _ hT _ hx
  refine ⟨d, fun Y f v hv ↦ ?_⟩
  refine StatementNotions.WebsterWilliamson.section_ext W (J.pullback_stable f hT) fun Z g hg ↦ ?_
  have h₂ : a.app (op Z) (A.map g.op v) = G.map (𝟙 Z ≫ g ≫ f).op t := by
    rw [Category.id_comp, op_comp, G.map_comp]
    exact (ConcreteCategory.congr_hom (a.naturality g.op) v).trans (congrArg (G.map g.op) hv)
  have h₃ := he (g ≫ f) hg (𝟙 Z) _ h₂
  have h₄ : W.obj.map (g ≫ f).op d = e (g ≫ f) hg := hd (g ≫ f) hg
  rw [← h₄, op_id, W.obj.map_id, op_comp, W.obj.map_comp] at h₃
  exact h₃.trans (ConcreteCategory.congr_hom (b.naturality g.op) v)

/-- Maps to a sheaf that vanishes on the objects with the property `P` extend uniquely along a map
that is bijective outside these objects. -/
theorem existsUnique_comp_eq (hP : ∀ {X Y : C}, (Y ⟶ X) → P X → P Y) (b : A ⟶ W.obj) :
    ∃! φ : G ⟶ W.obj, a ≫ φ = b := by
  choose d hd using fun X (t : G.obj (op X)) ↦ ha.exists_value hW hP b t
  have key {X : C} {t : G.obj (op X)} {d' : W.obj.obj (op X)} (h : ∀ ⦃Y⦄ (f : Y ⟶ X)
      (v : A.obj (op Y)), a.app (op Y) v = G.map f.op t → W.obj.map f.op d' = b.app (op Y) v) :
      d X t = d' := ha.section_ext hW t fun Y f v hv ↦ (hd X t f v hv).trans (h f v hv).symm
  have hadd {X : C} (t t' : G.obj (op X)) : d X (t + t') = d X t + d X t' := by
    refine ha.section_ext hW t fun Y f v hv ↦ ha.section_ext hW (G.map f.op t') fun Z g v' hv' ↦ ?_
    have h₁ : a.app (op Z) (A.map g.op v) = G.map (g ≫ f).op t := by
      rw [op_comp, G.map_comp]
      exact (ConcreteCategory.congr_hom (a.naturality g.op) v).trans (congrArg (G.map g.op) hv)
    have h₂ : a.app (op Z) v' = G.map (g ≫ f).op t' := by
      rw [op_comp, G.map_comp]
      exact hv'
    have h₃ := hd X (t + t') (g ≫ f) (A.map g.op v + v') (by rw [map_add, map_add, h₁, h₂])
    rw [map_add, ← hd X t _ _ h₁, ← hd X t' _ _ h₂, ← map_add, op_comp, W.obj.map_comp] at h₃
    exact h₃
  refine ⟨{ app X := ModuleCat.ofHom
              { toFun := d X.unop
                map_add' := hadd
                map_smul' r t := ha.section_ext hW t fun Y f v hv ↦ ?_ }
            naturality X Y f := ModuleCat.hom_ext (LinearMap.ext fun t ↦ key fun Z g v hv ↦ ?_) },
    NatTrans.ext (funext fun X ↦ ModuleCat.hom_ext (LinearMap.ext fun v ↦ ?_)), fun ψ hψ ↦
      NatTrans.ext (funext fun X ↦ ModuleCat.hom_ext (LinearMap.ext fun t ↦
        (key fun Y f v hv ↦ ?_).symm))⟩
  · have h₁ := hd X.unop (r • t) f (r • v) (by rw [map_smul, map_smul, hv])
    rw [map_smul, ← hd X.unop t f v hv, ← map_smul] at h₁
    exact h₁
  · have h₁ := hd X.unop t (g ≫ f.unop) v (by rw [hv, op_comp, G.map_comp]; rfl)
    rw [op_comp, W.obj.map_comp] at h₁
    exact h₁
  · have h₁ := hd X.unop (a.app X v) (𝟙 X.unop) v (by rw [op_id, G.map_id]; rfl)
    rw [op_id, W.obj.map_id] at h₁
    exact h₁
  · rw [← hψ]
    exact (ConcreteCategory.congr_hom (ψ.naturality f.op) t).symm.trans
      (congrArg (ψ.app (op Y)) hv.symm)

end IsIsoOutside

end WebsterWilliamson
