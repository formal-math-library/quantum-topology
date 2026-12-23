/-
Substitution of module functors in crossed multilinear functors.
-/
import Canon.Lemmas.TensorCat.Suspension.Reindex

/-!
# Substitution of module functors

A module functor is a map of shapes in one variable. Crossed functors stay crossed when pulled
back along products of maps and along the two reassociations of three blocks, and boxes commute
with both.

## Main definitions

* `TensorCat.Suspension.ShapeMap.ofHom`: a module functor as a map of shapes.
* `TensorCat.Suspension.ShapeMap.reassocInv`: the inverse reassociation.
* `TensorCat.Suspension.Multi.boxReindex`, `TensorCat.Suspension.Multi.boxPush`: boxes and maps of
  shapes.
* `TensorCat.Suspension.Multi.reassocSquare`: naturality of the reassociation.
-/

universe w v u v₁ u₁

open CategoryTheory MonoidalCategory MonoidalRightAction Functor.OplaxRightLinear

open scoped MonoidalRightAction

noncomputable section

namespace TensorCat.Suspension

open SemisimpleModuleCat

variable {k : Type w} [Field k] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]

namespace ShapeMap

variable {X Y : SemisimpleModuleCat.{v, u} k A}

/-- A module functor as a map of shapes in one variable. -/
@[simps, reducible]
def ofHom (F : X ⟶ Y) : ShapeMap (ActionShape.leaf X) (ActionShape.leaf Y) where
  functor := F.functor
  var s := s
  act _ x c := lineator F x c
  act_natural _ _ _ f c := δᵣ_naturality_left F.functor f c
  act_naturalA _ x _ _ g := δᵣ_naturality_right F.functor x g
  act_assoc _ x c c' := δᵣ_associativity F.functor x c c'
  act_unit _ x := δᵣ_unitality_hom F.functor x
  map_rel hr := by
    obtain rfl := hr
    exact hom_map_add_smul F _ _ _

variable (Sh₁ Sh₂ Sh₃ : ActionShape.{w, v, u} k A)

/-- The reassociation of three blocks the other way. -/
@[simps, reducible]
def reassocInv : ShapeMap (Sh₁.prod (Sh₂.prod Sh₃)) ((Sh₁.prod Sh₂).prod Sh₃) where
  functor := CategoryTheory.prod.inverseAssociator Sh₁.I Sh₂.I Sh₃.I
  var
    | .inl s => .inl (.inl s)
    | .inr (.inl t) => .inl (.inr t)
    | .inr (.inr u) => .inr u
  act s i c := match s with
    | .inl _ => Iso.refl _
    | .inr (.inl _) => Iso.refl _
    | .inr (.inr _) => Iso.refl _
  act_natural s {_ _} f c := by
    rcases s with s | t | u <;> exact (Category.comp_id _).trans (Category.id_comp _).symm
  act_naturalA s i _ _ g := by
    rcases s with s | t | u <;> exact (Category.comp_id _).trans (Category.id_comp _).symm
  act_assoc s i c c' := by
    rcases s with s | t | u
    · exact act_assoc (ShapeMap.id ((Sh₁.prod Sh₂).prod Sh₃)) (.inl (.inl s))
        ((i.1, i.2.1), i.2.2) c c'
    · exact act_assoc (ShapeMap.id ((Sh₁.prod Sh₂).prod Sh₃)) (.inl (.inr t))
        ((i.1, i.2.1), i.2.2) c c'
    · exact act_assoc (ShapeMap.id ((Sh₁.prod Sh₂).prod Sh₃)) (.inr u)
        ((i.1, i.2.1), i.2.2) c c'
  act_unit s i := by
    rcases s with s | t | u <;> exact Category.id_comp _
  map_rel {_ _ _ _ _ _} h := by
    rcases h with ⟨h, h₁, h₂⟩ | ⟨⟨h, h₁, h₂⟩ | ⟨h, h₁, h₂⟩, h₃, h₄⟩
    · exact Or.inl ⟨Or.inl ⟨h, congrArg (fun p => p.1) h₁, congrArg (fun p => p.1) h₂⟩,
        congrArg (fun p => p.2) h₁, congrArg (fun p => p.2) h₂⟩
    · exact Or.inl ⟨Or.inr ⟨h, h₃, h₄⟩, h₁, h₂⟩
    · exact Or.inr ⟨h, Prod.ext h₃ h₁, Prod.ext h₄ h₂⟩

end ShapeMap

namespace Multi

variable {Sh₁ Sh₂ Sh₃ Sh₁' Sh₂' Sh₃' : ActionShape.{w, v, u} k A}
  {X Y X' Y' T : SemisimpleModuleCat.{v, u} k A}

/-- An identity of arguments composed with a morphism of values is that morphism. -/
theorem map_id_comp (Φ : Multi Sh₁ T) (i : Sh₁.I) {z : T.carrier} (f : Φ.functor.obj i ⟶ z) :
    Φ.functor.map (𝟙 i) ≫ f = f :=
  (congrArg (· ≫ f) (Φ.functor.map_id i)).trans (Category.id_comp f)

theorem box_lin_inl (q : Pairing X Y T) (Φ : Multi Sh₁ X) (Ψ : Multi Sh₂ Y) (s : Sh₁.S)
    (i : Sh₁.I) (j : Sh₂.I) (c : A) :
    ((q.box Φ Ψ).lin (.inl s) (i, j) c).hom =
      q.functor.map (X := (_, _)) (Y := (_, _)) ((Φ.lin s i c).hom, 𝟙 (Ψ.functor.obj j)) ≫
        (q.lin (.inl ()) (Φ.functor.obj i, Ψ.functor.obj j) c).hom := by
  change q.functor.map (X := (_, _)) (Y := (_, _))
    ((Φ.lin s i c).hom, Ψ.functor.map (𝟙 j)) ≫ _ = _
  rw [Ψ.functor.map_id]
  rfl

theorem box_lin_inr (q : Pairing X Y T) (Φ : Multi Sh₁ X) (Ψ : Multi Sh₂ Y) (t : Sh₂.S)
    (i : Sh₁.I) (j : Sh₂.I) (c : A) :
    ((q.box Φ Ψ).lin (.inr t) (i, j) c).hom =
      q.functor.map (X := (_, _)) (Y := (_, _)) (𝟙 (Φ.functor.obj i), (Ψ.lin t j c).hom) ≫
        (q.lin (.inr ()) (Φ.functor.obj i, Ψ.functor.obj j) c).hom := rfl

theorem box_map (q : Pairing X Y T) (Φ : Multi Sh₁ X) (Ψ : Multi Sh₂ Y)
    {i i' : (Sh₁.prod Sh₂).I} (f : i ⟶ i') :
    (q.box Φ Ψ).functor.map f =
      q.functor.map (X := (_, _)) (Y := (_, _)) (Φ.functor.map f.1, Ψ.functor.map f.2) := rfl

/-- Boxes commute with maps of shapes. -/
def boxReindex (q : Pairing X Y T) (r₁ : ShapeMap Sh₁ Sh₁') (r₂ : ShapeMap Sh₂ Sh₂')
    (Φ : Multi Sh₁' X) (Ψ : Multi Sh₂' Y) :
    q.box (Φ.reindex r₁) (Ψ.reindex r₂) ≅ (q.box Φ Ψ).reindex (r₁.prodMap r₂) :=
  isoMk (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm) fun s i c => by
    rcases s with s | t
    · change 𝟙 _ ≫ (q.box Φ Ψ).functor.map (X := (_, _)) (Y := (_, _))
          ((r₁.act s i.1 c).hom, 𝟙 (r₂.functor.obj i.2)) ≫
            ((q.box Φ Ψ).lin (.inl (r₁.var s)) (r₁.functor.obj i.1, r₂.functor.obj i.2) c).hom =
        ((q.box (Φ.reindex r₁) (Ψ.reindex r₂)).lin (.inl s) (i.1, i.2) c).hom ≫ 𝟙 _ ⊵ᵣ c
      rw [box_lin_inl, box_lin_inl, id_actionHomLeft, Category.id_comp, box_map]
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        (q.functor.map_comp _ _).symm)).trans (Eq.trans ?_ (Category.comp_id _).symm)
      refine congrArg (· ≫ _) (congrArg q.functor.map (Prod.ext rfl ?_))
      exact (congrArg (· ≫ _) (Ψ.functor.map_id _)).trans (Category.id_comp _)
    · change 𝟙 _ ≫ (q.box Φ Ψ).functor.map (X := (_, _)) (Y := (_, _))
          (𝟙 (r₁.functor.obj i.1), (r₂.act t i.2 c).hom) ≫
            ((q.box Φ Ψ).lin (.inr (r₂.var t)) (r₁.functor.obj i.1, r₂.functor.obj i.2) c).hom =
        ((q.box (Φ.reindex r₁) (Ψ.reindex r₂)).lin (.inr t) (i.1, i.2) c).hom ≫ 𝟙 _ ⊵ᵣ c
      rw [box_lin_inr, box_lin_inr, id_actionHomLeft, Category.id_comp, box_map]
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        (q.functor.map_comp _ _).symm)).trans (Eq.trans ?_ (Category.comp_id _).symm)
      refine congrArg (· ≫ _) (congrArg q.functor.map (Prod.ext ?_ rfl))
      exact (congrArg (· ≫ _) (Φ.functor.map_id _)).trans (Category.id_comp _)

/-- Substitution of module functors commutes with boxes. -/
def boxPush (q : Pairing X' Y' T) (F : X ⟶ X') (G : Y ⟶ Y') (Φ : Multi Sh₁ X)
    (Ψ : Multi Sh₂ Y) :
    Multi.box (q.reindex ((ShapeMap.ofHom F).prodMap (ShapeMap.ofHom G))) Φ Ψ ≅
      q.box (pushObj F Φ) (pushObj G Ψ) :=
  isoMk (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm) fun s i c => by
    rcases s with s | t
    · change 𝟙 _ ≫ ((q.box (pushObj F Φ) (pushObj G Ψ)).lin (.inl s) (i.1, i.2) c).hom =
        ((Multi.box (q.reindex ((ShapeMap.ofHom F).prodMap (ShapeMap.ofHom G))) Φ Ψ).lin (.inl s) (i.1, i.2) c).hom ≫ 𝟙 _ ⊵ᵣ c
      rw [box_lin_inl, box_lin_inl, id_actionHomLeft]
      refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
      change q.functor.map (X := (_, _)) (Y := (_, _))
          (F.functor.map (Φ.lin s i.1 c).hom ≫ δᵣ F.functor _ c, 𝟙 _) ≫ _ =
        q.functor.map (X := (_, _)) (Y := (_, _))
            (F.functor.map (Φ.lin s i.1 c).hom, G.functor.map (𝟙 _)) ≫
          q.functor.map (X := (_, _)) (Y := (_, _)) (δᵣ F.functor _ c, 𝟙 _) ≫ _
      refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        (q.functor.map_comp _ _).symm)).symm
      rw [G.functor.map_id]
      exact congrArg (· ≫ _) (congrArg q.functor.map (Prod.ext rfl (Category.id_comp _).symm))
    · change 𝟙 _ ≫ ((q.box (pushObj F Φ) (pushObj G Ψ)).lin (.inr t) (i.1, i.2) c).hom =
        ((Multi.box (q.reindex ((ShapeMap.ofHom F).prodMap (ShapeMap.ofHom G))) Φ Ψ).lin (.inr t) (i.1, i.2) c).hom ≫ 𝟙 _ ⊵ᵣ c
      rw [box_lin_inr, box_lin_inr, id_actionHomLeft]
      refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
      change q.functor.map (X := (_, _)) (Y := (_, _))
          (𝟙 (F.functor.obj (Φ.functor.obj i.1)),
            G.functor.map (Ψ.lin t i.2 c).hom ≫ δᵣ G.functor _ c) ≫ _ =
        q.functor.map (X := (_, _)) (Y := (_, _))
            (F.functor.map (𝟙 _), G.functor.map (Ψ.lin t i.2 c).hom) ≫
          q.functor.map (X := (F.functor.obj (Φ.functor.obj i.1), G.functor.obj (Ψ.functor.obj i.2 ⊙ᵣ c)))
            (Y := (F.functor.obj (Φ.functor.obj i.1), G.functor.obj (Ψ.functor.obj i.2) ⊙ᵣ c))
            (𝟙 _, δᵣ G.functor _ c) ≫ _
      refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        (q.functor.map_comp _ _).symm)).symm
      rw [F.functor.map_id]
      exact congrArg (· ≫ _) (congrArg q.functor.map (Prod.ext (Category.id_comp _).symm rfl))

/-- Transformations of the substituted module functors act on a pullback. -/
def reindexMap (q : Pairing X' Y' T) {F F' : X ⟶ X'} {G G' : Y ⟶ Y'} (η : F ⟶ F')
    (θ : G ⟶ G') :
    q.reindex ((ShapeMap.ofHom F).prodMap (ShapeMap.ofHom G)) ⟶
      q.reindex ((ShapeMap.ofHom F').prodMap (ShapeMap.ofHom G')) where
  nat :=
    { app := fun i => q.functor.map (X := (_, _)) (Y := (_, _)) (η.1.app i.1, θ.1.app i.2)
      naturality := fun i i' f => by
        change q.functor.map (X := (_, _)) (Y := (_, _))
            (F.functor.map f.1, G.functor.map f.2) ≫ _ = _ ≫ q.functor.map (X := (_, _))
            (Y := (_, _)) (F'.functor.map f.1, G'.functor.map f.2)
        rw [← Functor.map_comp, ← Functor.map_comp]
        exact congrArg q.functor.map (Prod.ext (η.1.naturality f.1) (θ.1.naturality f.2)) }
  comm s i c := by
    rcases s with s | t
    · change q.functor.map (X := (_, _)) (Y := (_, _)) (η.1.app _, θ.1.app i.2) ≫
          q.functor.map (X := (_, _)) (Y := (_, _)) (δᵣ F'.functor i.1 c, 𝟙 _) ≫
            (q.lin (.inl ()) (F'.functor.obj i.1, G'.functor.obj i.2) c).hom =
        (q.functor.map (X := (_, _)) (Y := (_, _)) (δᵣ F.functor i.1 c, 𝟙 _) ≫
          (q.lin (.inl ()) (F.functor.obj i.1, G.functor.obj i.2) c).hom) ≫
            q.functor.map (X := (_, _)) (Y := (_, _)) (η.1.app i.1, θ.1.app i.2) ⊵ᵣ c
      rw [← Functor.map_comp_assoc, Category.assoc, ← q.lin_natural, ← Functor.map_comp_assoc]
      exact congrArg (· ≫ _) (congrArg q.functor.map (Prod.ext (app_act η i.1 c)
        ((Category.comp_id _).trans (Category.id_comp _).symm)))
    · change q.functor.map (X := (_, _)) (Y := (_, _)) (η.1.app i.1,
            θ.1.app ((ActionShape.leaf Y).obj t i.2 c)) ≫
          q.functor.map (X := (F'.functor.obj i.1, G'.functor.obj (i.2 ⊙ᵣ c)))
            (Y := (F'.functor.obj i.1, G'.functor.obj i.2 ⊙ᵣ c)) (𝟙 _, δᵣ G'.functor i.2 c) ≫
            (q.lin (.inr ()) (F'.functor.obj i.1, G'.functor.obj i.2) c).hom =
        (q.functor.map (X := (F.functor.obj i.1, G.functor.obj (i.2 ⊙ᵣ c)))
            (Y := (F.functor.obj i.1, G.functor.obj i.2 ⊙ᵣ c)) (𝟙 _, δᵣ G.functor i.2 c) ≫
          (q.lin (.inr ()) (F.functor.obj i.1, G.functor.obj i.2) c).hom) ≫
            q.functor.map (X := (_, _)) (Y := (_, _)) (η.1.app i.1, θ.1.app i.2) ⊵ᵣ c
      rw [← Functor.map_comp_assoc, Category.assoc, ← q.lin_natural, ← Functor.map_comp_assoc]
      exact congrArg (· ≫ _) (congrArg q.functor.map (Prod.ext
        ((Category.comp_id _).trans (Category.id_comp _).symm) (app_act θ i.2 c)))

/-- Pulling back along the two reassociations in turn does nothing. -/
def reindexReassocInv (Θ : Multi ((Sh₁.prod Sh₂).prod Sh₃) T) :
    (Θ.reindex (ShapeMap.reassocInv Sh₁ Sh₂ Sh₃)).reindex (ShapeMap.reassoc Sh₁ Sh₂ Sh₃) ≅ Θ :=
  isoMk (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm) fun s i c => by
    rcases s with (s | t) | u <;>
    · change 𝟙 _ ≫ (Θ.lin _ i c).hom =
        (Θ.functor.map (𝟙 _) ≫ Θ.functor.map (𝟙 _) ≫ (Θ.lin _ _ c).hom) ≫ 𝟙 _ ⊵ᵣ c
      simp

/-- Pulling back along the two reassociations in turn, the other way. -/
def reindexReassoc (Θ : Multi (Sh₁.prod (Sh₂.prod Sh₃)) T) :
    (Θ.reindex (ShapeMap.reassoc Sh₁ Sh₂ Sh₃)).reindex (ShapeMap.reassocInv Sh₁ Sh₂ Sh₃) ≅ Θ :=
  isoMk (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm) fun s i c => by
    rcases s with s | t | u <;>
    · change 𝟙 _ ≫ (Θ.lin _ i c).hom =
        (Θ.functor.map (𝟙 _) ≫ Θ.functor.map (𝟙 _) ≫ (Θ.lin _ _ c).hom) ≫ 𝟙 _ ⊵ᵣ c
      simp

/-- The reassociation is natural in the three blocks. -/
def reassocSquare (r₁ : ShapeMap Sh₁ Sh₁') (r₂ : ShapeMap Sh₂ Sh₂') (r₃ : ShapeMap Sh₃ Sh₃')
    (Θ : Multi (Sh₁'.prod (Sh₂'.prod Sh₃')) T) :
    (Θ.reindex (ShapeMap.reassoc Sh₁' Sh₂' Sh₃')).reindex ((r₁.prodMap r₂).prodMap r₃) ≅
      (Θ.reindex (r₁.prodMap (r₂.prodMap r₃))).reindex (ShapeMap.reassoc Sh₁ Sh₂ Sh₃) :=
  isoMk (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm) fun s i c => by
    rcases s with (s | t) | u <;>
    · change 𝟙 _ ≫ Θ.functor.map _ ≫ Θ.functor.map _ ≫ _ =
        (Θ.functor.map _ ≫ Θ.functor.map _ ≫ _) ≫ 𝟙 _ ⊵ᵣ c
      refine (Category.id_comp _).trans (Eq.trans ?_
        ((congrArg (_ ≫ ·) (id_actionHomLeft _ _)).trans (Category.comp_id _)).symm)
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        (Θ.functor.map_comp _ _).symm)).trans (Eq.trans ?_
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Θ.functor.map_comp _ _).symm)).symm)
      exact congrArg (· ≫ _) (congrArg Θ.functor.map (Prod.ext
        ((congrArg (· ≫ _) (r₁.functor.map_id _)).trans
          ((Category.id_comp _).trans (Category.comp_id _).symm))
        (Prod.ext ((congrArg (· ≫ _) (r₂.functor.map_id _)).trans
            ((Category.id_comp _).trans (Category.comp_id _).symm))
          ((congrArg (· ≫ _) (r₃.functor.map_id _)).trans
            ((Category.id_comp _).trans (Category.comp_id _).symm)))))

section Crossed

variable [BraidedCategory A]

/-- Being crossed is invariant under isomorphism. -/
theorem Crossed.of_iso {Θ Θ' : Multi (Sh₁.prod Sh₂) T} (h : Θ.Crossed) (e : Θ ≅ Θ') :
    Θ'.Crossed := fun s t i j c d => by
  have : IsIso (e.hom.nat.app (Sh₁.obj s i c, Sh₂.obj t j d)) :=
    ⟨e.inv.nat.app _, hom_inv_app e _, inv_hom_app e _⟩
  rw [← cancel_epi (e.hom.nat.app (Sh₁.obj s i c, Sh₂.obj t j d))]
  have h₁ := e.hom.comm (.inr t) (Sh₁.obj s i c, j) d
  have h₂ := e.hom.comm (.inl s) (i, Sh₂.obj t j d) c
  have h₃ := congrArg (fun f => f ⊵ᵣ d) (e.hom.comm (.inl s) (i, j) c)
  have h₄ := congrArg (fun f => f ⊵ᵣ c) (e.hom.comm (.inr t) (i, j) d)
  simp only [comp_actionHomLeft] at h₃ h₄
  refine ((reassoc_of% h₁) _).trans (Eq.trans ?_ (((reassoc_of% h₂) _).trans
    (congrArg (_ ≫ ·) h₄)).symm)
  refine (congrArg (_ ≫ ·) (((reassoc_of% h₃) _).trans
    (congrArg (_ ≫ ·) (swap_naturality _ c d)))).trans ?_
  have h₀ := h s t i j c d
  exact ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm).trans
    ((congrArg (· ≫ _) h₀).trans (Category.assoc _ _ _))

/-- A pullback along a product of maps of shapes is crossed. -/
theorem Crossed.reindex {Θ : Multi (Sh₁'.prod Sh₂') T} (h : Θ.Crossed)
    (r₁ : ShapeMap Sh₁ Sh₁') (r₂ : ShapeMap Sh₂ Sh₂') :
    (Θ.reindex (r₁.prodMap r₂)).Crossed := fun s t i j c d => by
  change (Θ.functor.map (X := (_, _)) (Y := (_, _))
      (𝟙 (r₁.functor.obj (Sh₁.obj s i c)), (r₂.act t j d).hom) ≫
      (Θ.lin (.inr (r₂.var t)) (r₁.functor.obj (Sh₁.obj s i c), r₂.functor.obj j) d).hom) ≫
      (Θ.functor.map (X := (_, _)) (Y := (_, _)) ((r₁.act s i c).hom,
        𝟙 (r₂.functor.obj j)) ≫
        (Θ.lin (.inl (r₁.var s)) (r₁.functor.obj i, r₂.functor.obj j) c).hom) ⊵ᵣ d ≫
          (swap (Θ.functor.obj (r₁.functor.obj i, r₂.functor.obj j)) c d).hom =
    (Θ.functor.map (X := (_, _)) (Y := (_, _)) ((r₁.act s i c).hom,
      𝟙 (r₂.functor.obj (Sh₂.obj t j d))) ≫
      (Θ.lin (.inl (r₁.var s)) (r₁.functor.obj i, r₂.functor.obj (Sh₂.obj t j d)) c).hom) ≫
      (Θ.functor.map (X := (_, _)) (Y := (_, _)) (𝟙 (r₁.functor.obj i), (r₂.act t j d).hom) ≫
        (Θ.lin (.inr (r₂.var t)) (r₁.functor.obj i, r₂.functor.obj j) d).hom) ⊵ᵣ c
  simp only [comp_actionHomLeft, Category.assoc]
  rw [← Θ.lin_natural_assoc, ← Θ.lin_natural_assoc]
  refine (congrArg (fun f => _ ≫ f) (congrArg (fun f => _ ≫ f) (h _ _ _ _ c d))).trans ?_
  simp only [← Functor.map_comp_assoc]
  refine congrArg (· ≫ _) (congrArg Θ.functor.map ?_)
  have h₁ : (Sh₁'.act (r₁.var s)).actionHomLeft (𝟙 (r₁.functor.obj i)) c = 𝟙 _ :=
    (Sh₁'.act (r₁.var s)).id_actionHomLeft c _
  have h₂ : (Sh₂'.act (r₂.var t)).actionHomLeft (𝟙 (r₂.functor.obj j)) d = 𝟙 _ :=
    (Sh₂'.act (r₂.var t)).id_actionHomLeft d _
  refine Prod.ext ?_ ?_
  · exact (Category.id_comp _).trans ((congrArg (_ ≫ ·) h₁).trans (Category.comp_id _)).symm
  · exact ((congrArg (_ ≫ ·) h₂).trans (Category.comp_id _)).trans (Category.id_comp _).symm

/-- The reassociation of a crossed functor with crossed slices is crossed. -/
theorem Crossed.reassoc {Θ : Multi (Sh₁.prod (Sh₂.prod Sh₃)) T} (h : Θ.Crossed)
    (h' : ∀ i, (Θ.right i).Crossed) :
    (Θ.reindex (ShapeMap.reassoc Sh₁ Sh₂ Sh₃)).Crossed := by
  rintro (s | t) u ⟨i, j⟩ l c d
  · have h₀ := h s (.inr u) i (j, l) c d
    change (Θ.functor.map (𝟙 _) ≫ _) ≫ (Θ.functor.map (𝟙 _) ≫ _) ⊵ᵣ d ≫ _ =
      (Θ.functor.map (𝟙 _) ≫ _) ≫ (Θ.functor.map (𝟙 _) ≫ _) ⊵ᵣ c
    exact (congrArg₂ (· ≫ ·) (Θ.map_id_comp _ _)
      (congrArg (fun f => f ⊵ᵣ d ≫ _) (Θ.map_id_comp _ _))).trans (h₀.trans
        (congrArg₂ (· ≫ ·) (Θ.map_id_comp _ _) (congrArg (· ⊵ᵣ c) (Θ.map_id_comp _ _))).symm)
  · have h₀ := h' i t u j l c d
    change (Θ.functor.map (𝟙 _) ≫ _) ≫ (Θ.functor.map (𝟙 _) ≫ _) ⊵ᵣ d ≫ _ =
      (Θ.functor.map (𝟙 _) ≫ _) ≫ (Θ.functor.map (𝟙 _) ≫ _) ⊵ᵣ c
    exact (congrArg₂ (· ≫ ·) (Θ.map_id_comp _ _)
      (congrArg (fun f => f ⊵ᵣ d ≫ _) (Θ.map_id_comp _ _))).trans (h₀.trans
        (congrArg₂ (· ≫ ·) (Θ.map_id_comp _ _) (congrArg (· ⊵ᵣ c) (Θ.map_id_comp _ _))).symm)

/-- The slices in the first two blocks of a reassociation are crossed. -/
theorem Crossed.left_reassoc {Θ : Multi (Sh₁.prod (Sh₂.prod Sh₃)) T} (h : Θ.Crossed)
    (l : Sh₃.I) : ((Θ.reindex (ShapeMap.reassoc Sh₁ Sh₂ Sh₃)).left l).Crossed :=
  fun s t i j c d => by
    have h₀ := h s (.inl t) i (j, l) c d
    change (Θ.functor.map (𝟙 _) ≫ _) ≫ (Θ.functor.map (𝟙 _) ≫ _) ⊵ᵣ d ≫ _ =
      (Θ.functor.map (𝟙 _) ≫ _) ≫ (Θ.functor.map (𝟙 _) ≫ _) ⊵ᵣ c
    exact (congrArg₂ (· ≫ ·) (Θ.map_id_comp _ _)
      (congrArg (fun f => f ⊵ᵣ d ≫ _) (Θ.map_id_comp _ _))).trans (h₀.trans
        (congrArg₂ (· ≫ ·) (Θ.map_id_comp _ _) (congrArg (· ⊵ᵣ c) (Θ.map_id_comp _ _))).symm)

/-- The inverse reassociation of a crossed functor with crossed slices is crossed. -/
theorem Crossed.reassocInv {Θ : Multi ((Sh₁.prod Sh₂).prod Sh₃) T} (h : Θ.Crossed)
    (h' : ∀ l, (Θ.left l).Crossed) :
    (Θ.reindex (ShapeMap.reassocInv Sh₁ Sh₂ Sh₃)).Crossed := by
  rintro s (t | u) i ⟨j, l⟩ c d
  · have h₀ := h' l s t i j c d
    change (Θ.functor.map (𝟙 _) ≫ _) ≫ (Θ.functor.map (𝟙 _) ≫ _) ⊵ᵣ d ≫ _ =
      (Θ.functor.map (𝟙 _) ≫ _) ≫ (Θ.functor.map (𝟙 _) ≫ _) ⊵ᵣ c
    exact (congrArg₂ (· ≫ ·) (Θ.map_id_comp _ _)
      (congrArg (fun f => f ⊵ᵣ d ≫ _) (Θ.map_id_comp _ _))).trans (h₀.trans
        (congrArg₂ (· ≫ ·) (Θ.map_id_comp _ _) (congrArg (· ⊵ᵣ c) (Θ.map_id_comp _ _))).symm)
  · have h₀ := h (.inl s) u (i, j) l c d
    change (Θ.functor.map (𝟙 _) ≫ _) ≫ (Θ.functor.map (𝟙 _) ≫ _) ⊵ᵣ d ≫ _ =
      (Θ.functor.map (𝟙 _) ≫ _) ≫ (Θ.functor.map (𝟙 _) ≫ _) ⊵ᵣ c
    exact (congrArg₂ (· ≫ ·) (Θ.map_id_comp _ _)
      (congrArg (fun f => f ⊵ᵣ d ≫ _) (Θ.map_id_comp _ _))).trans (h₀.trans
        (congrArg₂ (· ≫ ·) (Θ.map_id_comp _ _) (congrArg (· ⊵ᵣ c) (Θ.map_id_comp _ _))).symm)

/-- The slices in the last two blocks of an inverse reassociation are crossed. -/
theorem Crossed.right_reassocInv {Θ : Multi ((Sh₁.prod Sh₂).prod Sh₃) T} (h : Θ.Crossed)
    (i : Sh₁.I) : ((Θ.reindex (ShapeMap.reassocInv Sh₁ Sh₂ Sh₃)).right i).Crossed :=
  fun t u j l c d => by
    have h₀ := h (.inr t) u (i, j) l c d
    change (Θ.functor.map (𝟙 _) ≫ _) ≫ (Θ.functor.map (𝟙 _) ≫ _) ⊵ᵣ d ≫ _ =
      (Θ.functor.map (𝟙 _) ≫ _) ≫ (Θ.functor.map (𝟙 _) ≫ _) ⊵ᵣ c
    exact (congrArg₂ (· ≫ ·) (Θ.map_id_comp _ _)
      (congrArg (fun f => f ⊵ᵣ d ≫ _) (Θ.map_id_comp _ _))).trans (h₀.trans
        (congrArg₂ (· ≫ ·) (Θ.map_id_comp _ _) (congrArg (· ⊵ᵣ c) (Θ.map_id_comp _ _))).symm)

/-- Boxes have crossed slices when the substituted functors are crossed. -/
theorem Crossed.box_right (q : Pairing X Y T) (Φ : Multi Sh₁ X) {Ψ : Multi (Sh₂.prod Sh₃) Y}
    (h : Ψ.Crossed) (i : Sh₁.I) : ((q.box Φ Ψ).right i).Crossed :=
  h.pushObj (toHom (q.right (Φ.functor.obj i)))

/-- The same in the first block. -/
theorem Crossed.box_left (q : Pairing X Y T) {Φ : Multi (Sh₁.prod Sh₂) X} (h : Φ.Crossed)
    (Ψ : Multi Sh₃ Y) (l : Sh₃.I) : ((q.box Φ Ψ).left l).Crossed := by
  refine (h.pushObj (toHom (q.left (Ψ.functor.obj l)))).of_iso
    (isoMk (NatIso.ofComponents (fun _ => Iso.refl _) fun f => ?_) fun s i c => ?_)
  · change q.functor.map (X := (_, _)) (Y := (_, _)) (Φ.functor.map f, 𝟙 _) ≫ 𝟙 _ =
      𝟙 _ ≫ q.functor.map (X := (_, _)) (Y := (_, _)) (Φ.functor.map f, Ψ.functor.map (𝟙 l))
    simp
  · change 𝟙 _ ≫ ((q.box Φ Ψ).lin (.inl s) (i, l) c).hom = _
    rw [box_lin_inl]
    exact (Category.id_comp _).trans
      ((congrArg (_ ≫ ·) (id_actionHomLeft c _)).trans (Category.comp_id _)).symm

end Crossed

end Multi

end TensorCat.Suspension

end
