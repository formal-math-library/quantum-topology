/-
Change of the arguments of multilinear functors.
-/
import Canon.Lemmas.TensorCat.Suspension.Box

/-!
# Change of arguments

A map of shapes carries the variables of one shape to variables of another, compatibly with the
actions, and multilinear functors are pulled back along it. Substitution, boxes and transport
commute with this; the reassociation of three blocks is the example of interest.

## Main definitions

* `TensorCat.Suspension.ShapeMap`, `TensorCat.Suspension.Multi.reindex`: maps of shapes and the
  pullback.
* `TensorCat.Suspension.ShapeMap.reassoc`, `TensorCat.Suspension.ShapeMap.prodMap`: the
  reassociation and products of maps.
* `TensorCat.Suspension.Multi.boxCongr`: functoriality of boxes in the substituted functors.
-/

universe w v u v₁ u₁

open CategoryTheory MonoidalCategory MonoidalRightAction Functor.OplaxRightLinear

open scoped MonoidalRightAction

noncomputable section

namespace TensorCat.Suspension

open SemisimpleModuleCat

variable {k : Type w} [Field k] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]

/-- A functor of arguments carrying each variable to one of the target, compatibly with the
actions and the linearity relations. -/
structure ShapeMap (Sh Sh' : ActionShape.{w, v, u} k A) where
  /-- The functor of arguments. -/
  functor : Sh.I ⥤ Sh'.I
  /-- The map of variables. -/
  var : Sh.S → Sh'.S
  /-- The compatibility with the actions. -/
  act (s : Sh.S) (i : Sh.I) (c : A) :
    functor.obj (Sh.obj s i c) ≅ Sh'.obj (var s) (functor.obj i) c
  act_natural (s : Sh.S) {i i' : Sh.I} (f : i ⟶ i') (c : A) :
    functor.map (Sh.map s f c) ≫ (act s i' c).hom =
      (act s i c).hom ≫ Sh'.map (var s) (functor.map f) c
  act_naturalA (s : Sh.S) (i : Sh.I) {c c' : A} (g : c ⟶ c') :
    functor.map (Sh.mapA s i g) ≫ (act s i c').hom =
      (act s i c).hom ≫ Sh'.mapA (var s) (functor.obj i) g
  act_assoc (s : Sh.S) (i : Sh.I) (c c' : A) :
    (act s i (c ⊗ c')).hom ≫ (Sh'.assoc (var s) (functor.obj i) c c').hom =
      functor.map (Sh.assoc s i c c').hom ≫ (act s (Sh.obj s i c) c').hom ≫
        Sh'.map (var s) (act s i c).hom c'
  act_unit (s : Sh.S) (i : Sh.I) :
    (act s i (𝟙_ A)).hom ≫ (Sh'.unit (var s) (functor.obj i)).hom =
      functor.map (Sh.unit s i).hom
  map_rel {i j : Sh.I} {f g h : i ⟶ j} {r : k} : Sh.rel f g r h →
    Sh'.rel (functor.map f) (functor.map g) r (functor.map h)

namespace ShapeMap

variable {Sh Sh' Sh'' Sh₁ Sh₁' Sh₂ Sh₂' Sh₃ : ActionShape.{w, v, u} k A}

/-- The identity map of a shape. -/
@[simps, reducible]
def id (Sh : ActionShape.{w, v, u} k A) : ShapeMap Sh Sh where
  functor := 𝟭 Sh.I
  var s := s
  act _ _ _ := Iso.refl _
  act_natural _ _ _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  act_naturalA _ _ _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  act_assoc s _ _ _ := (Category.id_comp _).trans ((congrArg (_ ≫ ·)
    ((congrArg (_ ≫ ·) ((Sh.act s).id_actionHomLeft _ _)).trans
      (Category.comp_id _))).trans (Category.comp_id _)).symm
  act_unit _ _ := Category.id_comp _
  map_rel h := h

/-- The composite of two maps of shapes. -/
@[simps, reducible]
def comp (r : ShapeMap Sh Sh') (r' : ShapeMap Sh' Sh'') : ShapeMap Sh Sh'' where
  functor := r.functor ⋙ r'.functor
  var s := r'.var (r.var s)
  act s i c := r'.functor.mapIso (r.act s i c) ≪≫ r'.act (r.var s) (r.functor.obj i) c
  act_natural s {i i'} f c := by
    change r'.functor.map _ ≫ r'.functor.map _ ≫ _ = (r'.functor.map _ ≫ _) ≫ _
    rw [← Functor.map_comp_assoc, r.act_natural, Functor.map_comp, Category.assoc,
      r'.act_natural, Category.assoc]
    rfl
  act_naturalA s i _ _ g := by
    change r'.functor.map _ ≫ r'.functor.map _ ≫ _ = (r'.functor.map _ ≫ _) ≫ _
    rw [← Functor.map_comp_assoc, r.act_naturalA, Functor.map_comp, Category.assoc,
      r'.act_naturalA, Category.assoc]
    rfl
  act_assoc s i c c' := by
    have hc : ∀ {a b e : Sh''.I} (f : a ⟶ b) (g : b ⟶ e),
        Sh''.map (r'.var (r.var s)) (f ≫ g) c' =
          Sh''.map (r'.var (r.var s)) f c' ≫ Sh''.map (r'.var (r.var s)) g c' := fun f g =>
      @MonoidalRightAction.comp_actionHomLeft _ _ _ _ _ (Sh''.act (r'.var (r.var s))) _ _ _ f g c'
    change (r'.functor.map _ ≫ _) ≫ _ =
      r'.functor.map _ ≫ (r'.functor.map _ ≫ _) ≫ Sh''.map _ (r'.functor.map _ ≫ _) c'
    rw [hc, Category.assoc, Category.assoc]
    refine (congrArg (_ ≫ ·) (r'.act_assoc _ _ c c')).trans ?_
    rw [← Functor.map_comp_assoc, r.act_assoc, Functor.map_comp, Functor.map_comp, Category.assoc,
      Category.assoc, ← Category.assoc (r'.functor.map (Sh'.map _ _ _)), r'.act_natural,
      Category.assoc]
  act_unit s i := by
    change (r'.functor.map _ ≫ _) ≫ _ = r'.functor.map _
    rw [Category.assoc]
    refine (congrArg (_ ≫ ·) (r'.act_unit _ _)).trans ?_
    rw [← Functor.map_comp, r.act_unit]
  map_rel h := r'.map_rel (r.map_rel h)

/-- The product of two maps of shapes. -/
@[simps, reducible]
def prodMap (r₁ : ShapeMap Sh₁ Sh₁') (r₂ : ShapeMap Sh₂ Sh₂') :
    ShapeMap (Sh₁.prod Sh₂) (Sh₁'.prod Sh₂') where
  functor := r₁.functor.prod r₂.functor
  var := Sum.map r₁.var r₂.var
  act s i c := match s with
    | .inl s => Iso.prod (r₁.act s i.1 c) (Iso.refl (r₂.functor.obj i.2))
    | .inr t => Iso.prod (Iso.refl (r₁.functor.obj i.1)) (r₂.act t i.2 c)
  act_natural s {i i'} f c := by
    rcases s with s | t
    · exact Prod.ext (r₁.act_natural s f.1 c) ((Category.comp_id _).trans (Category.id_comp _).symm)
    · exact Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm) (r₂.act_natural t f.2 c)
  act_naturalA s i _ _ g := by
    rcases s with s | t
    · exact Prod.ext (r₁.act_naturalA s i.1 g) ((Category.comp_id _).trans
        ((r₂.functor.map_id _).trans (Category.id_comp _).symm))
    · exact Prod.ext ((Category.comp_id _).trans ((r₁.functor.map_id _).trans
        (Category.id_comp _).symm)) (r₂.act_naturalA t i.2 g)
  act_assoc s i c c' := by
    rcases s with s | t
    · refine Prod.ext (r₁.act_assoc s i.1 c c') ?_
      change 𝟙 _ ≫ 𝟙 _ = r₂.functor.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _
      simp
    · refine Prod.ext ?_ (r₂.act_assoc t i.2 c c')
      change 𝟙 _ ≫ 𝟙 _ = r₁.functor.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _
      simp
  act_unit s i := by
    rcases s with s | t
    · exact Prod.ext (r₁.act_unit s i.1) ((Category.comp_id _).trans (r₂.functor.map_id _).symm)
    · exact Prod.ext ((Category.comp_id _).trans (r₁.functor.map_id _).symm) (r₂.act_unit t i.2)
  map_rel h := h.imp
    (fun h => ⟨r₁.map_rel h.1, congrArg r₂.functor.map h.2.1, congrArg r₂.functor.map h.2.2⟩)
    (fun h => ⟨r₂.map_rel h.1, congrArg r₁.functor.map h.2.1, congrArg r₁.functor.map h.2.2⟩)

variable (Sh₁ Sh₂ Sh₃) in
/-- The reassociation of three blocks. -/
@[simps, reducible]
def reassoc : ShapeMap ((Sh₁.prod Sh₂).prod Sh₃) (Sh₁.prod (Sh₂.prod Sh₃)) where
  functor := CategoryTheory.prod.associator Sh₁.I Sh₂.I Sh₃.I
  var
    | .inl (.inl s) => .inl s
    | .inl (.inr t) => .inr (.inl t)
    | .inr u => .inr (.inr u)
  act s i c := match s with
    | .inl (.inl _) => Iso.refl _
    | .inl (.inr _) => Iso.refl _
    | .inr _ => Iso.refl _
  act_natural s {_ _} f c := by
    rcases s with (s | t) | u <;> exact (Category.comp_id _).trans (Category.id_comp _).symm
  act_naturalA s i _ _ g := by
    rcases s with (s | t) | u <;> exact (Category.comp_id _).trans (Category.id_comp _).symm
  act_assoc s i c c' := by
    rcases s with (s | t) | u
    · exact act_assoc (ShapeMap.id (Sh₁.prod (Sh₂.prod Sh₃))) (.inl s) (i.1.1, i.1.2, i.2) c c'
    · exact act_assoc (ShapeMap.id (Sh₁.prod (Sh₂.prod Sh₃))) (.inr (.inl t))
        (i.1.1, i.1.2, i.2) c c'
    · exact act_assoc (ShapeMap.id (Sh₁.prod (Sh₂.prod Sh₃))) (.inr (.inr u))
        (i.1.1, i.1.2, i.2) c c'
  act_unit s i := by
    rcases s with (s | t) | u <;> exact Category.id_comp _
  map_rel {_ _ _ _ _ _} h := by
    rcases h with ⟨⟨h, h₁, h₂⟩ | ⟨h, h₁, h₂⟩, h₃, h₄⟩ | ⟨h, h₁, h₂⟩
    · exact Or.inl ⟨h, Prod.ext h₁ h₃, Prod.ext h₂ h₄⟩
    · exact Or.inr ⟨Or.inl ⟨h, h₃, h₄⟩, h₁, h₂⟩
    · exact Or.inr ⟨Or.inr ⟨h, congrArg (fun p => p.2) h₁, congrArg (fun p => p.2) h₂⟩,
        congrArg (fun p => p.1) h₁, congrArg (fun p => p.1) h₂⟩

end ShapeMap

namespace Multi

variable {Sh Sh' Sh'' Sh₁ Sh₁' Sh₂ Sh₂' : ActionShape.{w, v, u} k A}
  {X Y P T T' : SemisimpleModuleCat.{v, u} k A}

/-- The pullback of a multilinear functor along a map of shapes. -/
@[simps]
def reindex (r : ShapeMap Sh Sh') (Φ : Multi Sh' T) : Multi Sh T where
  functor := r.functor ⋙ Φ.functor
  lin s i c := Φ.functor.mapIso (r.act s i c) ≪≫ Φ.lin (r.var s) (r.functor.obj i) c
  lin_natural s {i i'} f c := by
    change Φ.functor.map _ ≫ Φ.functor.map _ ≫ _ = (Φ.functor.map _ ≫ _) ≫ _
    rw [← Functor.map_comp_assoc, r.act_natural, Functor.map_comp, Category.assoc,
      Φ.lin_natural, Category.assoc]
    rfl
  lin_naturalA s i _ _ g := by
    change Φ.functor.map _ ≫ Φ.functor.map _ ≫ _ = (Φ.functor.map _ ≫ _) ≫ _
    rw [← Functor.map_comp_assoc, r.act_naturalA, Functor.map_comp, Category.assoc,
      Φ.lin_naturalA, Category.assoc]
    rfl
  lin_assoc s i c c' := by
    change (Φ.functor.map _ ≫ _) ≫ _ =
      Φ.functor.map _ ≫ (Φ.functor.map _ ≫ _) ≫ (Φ.functor.map _ ≫ _) ⊵ᵣ c'
    rw [comp_actionHomLeft, Category.assoc, Category.assoc]
    refine (congrArg (_ ≫ ·) (Φ.lin_assoc _ _ c c')).trans ?_
    rw [← Functor.map_comp_assoc, r.act_assoc, Functor.map_comp, Functor.map_comp, Category.assoc,
      Category.assoc, ← Category.assoc (Φ.functor.map (Sh'.map _ _ _)), Φ.lin_natural,
      Category.assoc]
  lin_unit s i := by
    change (Φ.functor.map _ ≫ _) ≫ _ = Φ.functor.map _
    rw [Category.assoc]
    exact (congrArg (_ ≫ ·) (Φ.lin_unit (r.var s) (r.functor.obj i))).trans
      ((Φ.functor.map_comp _ _).symm.trans (congrArg _ (r.act_unit s i)))
  map_rel h := Φ.map_rel (r.map_rel h)

/-- The pullback of an isomorphism. -/
def reindexIso (r : ShapeMap Sh Sh') {Φ Φ' : Multi Sh' T} (e : Φ ≅ Φ') :
    Φ.reindex r ≅ Φ'.reindex r :=
  isoMk (NatIso.ofComponents (fun i => ⟨e.hom.nat.app (r.functor.obj i),
      e.inv.nat.app (r.functor.obj i), hom_inv_app e _, inv_hom_app e _⟩)
    fun f => e.hom.nat.naturality (r.functor.map f)) fun s i c => by
    change e.hom.nat.app (r.functor.obj (Sh.obj s i c)) ≫ Φ'.functor.map (r.act s i c).hom ≫ _ =
      (Φ.functor.map (r.act s i c).hom ≫ _) ≫ e.hom.nat.app (r.functor.obj i) ⊵ᵣ c
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (e.hom.nat.naturality (r.act s i c).hom).symm).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (e.hom.comm _ _ c)).trans (Category.assoc _ _ _).symm)))

/-- Pulling back twice. -/
def reindexComp (r : ShapeMap Sh Sh') (r' : ShapeMap Sh' Sh'') (Φ : Multi Sh'' T) :
    (Φ.reindex r').reindex r ≅ Φ.reindex (r.comp r') :=
  isoMk (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm) fun s i c => by
    change 𝟙 _ ≫ Φ.functor.map (r'.functor.map _ ≫ _) ≫ _ =
      (Φ.functor.map (r'.functor.map _) ≫ Φ.functor.map _ ≫ _) ≫ 𝟙 _ ⊵ᵣ c
    rw [Functor.map_comp, id_actionHomLeft]
    exact (Category.id_comp _).trans ((Category.assoc _ _ _).trans (Category.comp_id _).symm)

/-- Transport commutes with pullback. -/
def pushReindex (H : T ⟶ T') (r : ShapeMap Sh Sh') (Φ : Multi Sh' T) :
    pushObj H (Φ.reindex r) ≅ (pushObj H Φ).reindex r :=
  isoMk (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm) fun s i c => by
    change 𝟙 _ ≫ H.functor.map (Φ.functor.map _) ≫ H.functor.map _ ≫ δᵣ H.functor _ c =
      (H.functor.map (Φ.functor.map _ ≫ _) ≫ δᵣ H.functor _ c) ≫ 𝟙 _ ⊵ᵣ c
    rw [Functor.map_comp, id_actionHomLeft]
    exact (Category.id_comp _).trans ((Category.assoc _ _ _).symm.trans (Category.comp_id _).symm)

section Congr

variable (Ω : Multi ((ActionShape.leaf P).prod Sh₂) T) {Φ Φ' Φ'' : Multi Sh₁ P}

/-- Substitution is functorial in the substituted functor. -/
def comapFstCongrHom (η : Φ ⟶ Φ') : Ω.comapFst Φ ⟶ Ω.comapFst Φ' where
  nat :=
    { app := fun i => Ω.functor.map (X := (_, i.2)) (Y := (_, i.2)) (η.nat.app i.1, 𝟙 i.2)
      naturality := fun i i' f => by
        change Ω.functor.map (X := (_, _)) (Y := (_, _)) (Φ.functor.map f.1, f.2) ≫ _ =
          _ ≫ Ω.functor.map (X := (_, _)) (Y := (_, _)) (Φ'.functor.map f.1, f.2)
        rw [← Functor.map_comp, ← Functor.map_comp]
        exact congrArg Ω.functor.map (Prod.ext (η.nat.naturality f.1)
          ((Category.comp_id _).trans (Category.id_comp _).symm)) }
  comm s i c := by
    rcases s with s | t
    · exact ((push (toHom (Ω.left i.2))).map η).comm s i.1 c
    · have h := Ω.lin_natural (.inr t) (i := (Φ.functor.obj i.1, i.2))
        (i' := (Φ'.functor.obj i.1, i.2)) (η.nat.app i.1, 𝟙 i.2) c
      have h₁ : (Sh₂.act t).actionHomLeft (𝟙 i.2) c = 𝟙 (Sh₂.obj t i.2 c) :=
        (Sh₂.act t).id_actionHomLeft c i.2
      exact (congrArg (fun g => Ω.functor.map (X := (Φ.functor.obj i.1, _))
        (Y := (Φ'.functor.obj i.1, _)) (η.nat.app i.1, g) ≫ _) h₁.symm).trans h

theorem comapFstCongrHom_comp (η : Φ ⟶ Φ') (θ : Φ' ⟶ Φ'') :
    comapFstCongrHom Ω η ≫ comapFstCongrHom Ω θ = comapFstCongrHom Ω (η ≫ θ) :=
  Multi.hom_ext fun i => (Ω.functor.map_comp (X := (_, i.2)) (Y := (_, i.2)) (Z := (_, i.2))
    (η.nat.app i.1, 𝟙 i.2) (θ.nat.app i.1, 𝟙 i.2)).symm.trans
      (congrArg Ω.functor.map (Prod.ext rfl (Category.id_comp _)))

theorem comapFstCongrHom_id : comapFstCongrHom Ω (𝟙 Φ) = 𝟙 _ :=
  Multi.hom_ext fun i => Ω.functor.map_id (Φ.functor.obj i.1, i.2)

/-- Substitution is functorial in isomorphisms of the substituted functor. -/
def comapFstCongr (η : Φ ≅ Φ') : Ω.comapFst Φ ≅ Ω.comapFst Φ' where
  hom := comapFstCongrHom Ω η.hom
  inv := comapFstCongrHom Ω η.inv
  hom_inv_id := by rw [comapFstCongrHom_comp, η.hom_inv_id, comapFstCongrHom_id]
  inv_hom_id := by rw [comapFstCongrHom_comp, η.inv_hom_id, comapFstCongrHom_id]

end Congr

variable {Φ Φ' : Multi Sh₁ X} {Ψ Ψ' : Multi Sh₂ Y}

/-- Boxes are functorial in isomorphisms of the substituted functors. -/
def boxCongr (q : Pairing X Y T) (η : Φ ≅ Φ') (θ : Ψ ≅ Ψ') : q.box Φ Ψ ≅ q.box Φ' Ψ' :=
  comapFstIso Φ (flipIso (comapFstCongr q.flip θ)) ≪≫ comapFstCongr _ η

end Multi

end TensorCat.Suspension

end
