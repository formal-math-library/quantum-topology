import Canon.Other.Proofs.Lemmas.Category.SemisimpleExtension
import Mathlib.CategoryTheory.Bicategory.Product

/-!
# The tensor product of linear functors

The tensor product of two linear functors sends `X ⊠ Y` to `F X ⊠ G Y`; with the tensor product of
natural transformations this is a pseudofunctor of two variables.
-/

universe u

noncomputable section

namespace Canon.SemisimpleLinearCategory

open CategoryTheory Bicategory CategoryTheory.Prod

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A A' A'' B B' B'' : SemisimpleLinearCategory.{u, u, u + 1} k}

/-- Pairs of values form a bilinear bifunctor and so extend to the tensor product. -/
theorem exists_tensorHom (f : A ⟶ A') (g : B ⟶ B') : ∃ G : tensor A B ⟶ tensor A' B',
    Nonempty (boxTimes A B ⋙ (Functor.whiskeringRight _ _ _).obj G.functor ≅
      f.functor ⋙ boxTimes A' B' ⋙ (Functor.whiskeringLeft _ _ _).obj g.functor) := by
  refine exists_extension _ (fun X => ?_) fun Y => ?_
  · have := ((isRightExactBilinear_boxTimes A' B').rightExactLinear_left (f.functor.obj X)).additive
    have := ((isRightExactBilinear_boxTimes A' B').rightExactLinear_left (f.functor.obj X)).linear
    exact ⟨inferInstanceAs (g.functor ⋙ (boxTimes A' B').obj (f.functor.obj X)).Additive,
      inferInstanceAs ((g.functor ⋙ (boxTimes A' B').obj (f.functor.obj X)).Linear k)⟩
  · have := ((isRightExactBilinear_boxTimes A' B').rightExactLinear_right
      (g.functor.obj Y)).additive
    have := ((isRightExactBilinear_boxTimes A' B').rightExactLinear_right (g.functor.obj Y)).linear
    exact ⟨inferInstanceAs (f.functor ⋙ (boxTimes A' B').flip.obj (g.functor.obj Y)).Additive,
      inferInstanceAs ((f.functor ⋙ (boxTimes A' B').flip.obj (g.functor.obj Y)).Linear k)⟩

/-- The tensor product of two linear functors, determined up to isomorphism by its values on the
objects `X ⊠ Y`: it is chosen by the universal property of the tensor product, hence unique up to a
unique isomorphism compatible with `tensorHomIso`. -/
def tensorHom (f : A ⟶ A') (g : B ⟶ B') : tensor A B ⟶ tensor A' B' :=
  (exists_tensorHom f g).choose

/-- The tensor product of linear functors sends `X ⊠ Y` to the tensor product of the values. -/
def tensorHomIso (f : A ⟶ A') (g : B ⟶ B') :
    boxTimes A B ⋙ (Functor.whiskeringRight _ _ _).obj (tensorHom f g).functor ≅
      f.functor ⋙ boxTimes A' B' ⋙ (Functor.whiskeringLeft _ _ _).obj g.functor :=
  (exists_tensorHom f g).choose_spec.some

/-- The defining isomorphism of a tensor product of functors, on pairs. -/
def tensorHomPairIso (f : A ⟶ A') (g : B ⟶ B') :
    Functor.uncurry.obj (boxTimes A B) ⋙ (tensorHom f g).functor ≅
      f.functor.prod g.functor ⋙ Functor.uncurry.obj (boxTimes A' B') :=
  NatIso.ofComponents (fun x => ((tensorHomIso f g).app x.1).app x.2) fun {x y} h => by
    have h1 := congr_app ((tensorHomIso f g).hom.naturality h.1) x.2
    have h2 := ((tensorHomIso f g).hom.app y.1).naturality h.2
    dsimp at h1 h2
    simp [h2, reassoc_of% h1]

/-- A tensor product of labelled functors is labelled by pairs. -/
instance Labelled.tensor (f : A ⟶ A') (g : B ⟶ B') (P : Presentation A) (Q : Presentation B)
    {P' : Presentation A'} {Q' : Presentation B'} [Labelled f P P'] [Labelled g Q Q'] :
    Labelled (tensorHom f g) (P.tensor Q) (P'.tensor Q') where
  map := (Labelled.map f (P := P)).prod (Labelled.map g (P := Q))
  iso := Functor.isoWhiskerLeft (P.functor.prod Q.functor) (tensorHomPairIso f g) ≪≫
    Functor.isoWhiskerRight (NatIso.prod (Labelled.iso (F := f) (P := P))
      (Labelled.iso (F := g) (P := Q))) (Functor.uncurry.obj (boxTimes A' B'))

/-- The labelling of a tensor product on a pair of labels. -/
theorem Labelled.tensor_iso_hom_app (f : A ⟶ A') (g : B ⟶ B') (P : Presentation A)
    (Q : Presentation B) {P' : Presentation A'} {Q' : Presentation B'} [Labelled f P P']
    [Labelled g Q Q'] (x : P.Label) (y : Q.Label) :
    (Labelled.iso (F := tensorHom f g) (P := P.tensor Q)).hom.app (x, y) =
      (tensorHomPairIso f g).hom.app (P.functor.obj x, Q.functor.obj y) ≫
        (Functor.uncurry.obj (boxTimes A' B')).map
          (((Labelled.iso (F := f) (P := P)).hom.app x,
            (Labelled.iso (F := g) (P := Q)).hom.app y) :
              (f.functor.obj (P.functor.obj x), g.functor.obj (Q.functor.obj y)) ⟶ (_, _)) :=
  rfl

/-- The inverse labelling of a tensor product on a pair of labels. -/
theorem Labelled.tensor_iso_inv_app (f : A ⟶ A') (g : B ⟶ B') (P : Presentation A)
    (Q : Presentation B) {P' : Presentation A'} {Q' : Presentation B'} [Labelled f P P']
    [Labelled g Q Q'] (x : P.Label) (y : Q.Label) :
    (Labelled.iso (F := tensorHom f g) (P := P.tensor Q)).inv.app (x, y) =
      (Functor.uncurry.obj (boxTimes A' B')).map
          (((Labelled.iso (F := f) (P := P)).inv.app x,
            (Labelled.iso (F := g) (P := Q)).inv.app y) :
              _ ⟶ (f.functor.obj (P.functor.obj x), g.functor.obj (Q.functor.obj y))) ≫
        (tensorHomPairIso f g).inv.app (P.functor.obj x, Q.functor.obj y) :=
  rfl

/-- The tensor product of two natural transformations, whose component at `X ⊠ Y` is, up to the
defining isomorphisms, the pair of components. -/
def tensorHom₂ {f f' : A ⟶ A'} {g g' : B ⟶ B'} (η : f ⟶ f') (θ : g ⟶ g') :
    tensorHom f g ⟶ tensorHom f' g' :=
  letI := Labelled.self f
  letI := Labelled.self f'
  letI := Labelled.self g
  letI := Labelled.self g'
  extendHom _ _ ((Presentation.self A).tensor (.self B)) (NatTrans.prod η θ)

/-- The tensor product of natural transformations on `X ⊠ Y`. -/
theorem tensorHom₂_app {f f' : A ⟶ A'} {g g' : B ⟶ B'} (η : f ⟶ f') (θ : g ⟶ g')
    (x : A.carrier) (y : B.carrier) :
    (tensorHom₂ η θ).app (((boxTimes A B).obj x).obj y) =
      (tensorHomPairIso f g).hom.app (x, y) ≫
        (Functor.uncurry.obj (boxTimes A' B')).map
          ((η.app x, θ.app y) : (f.functor.obj x, g.functor.obj y) ⟶ _) ≫
        (tensorHomPairIso f' g').inv.app (x, y) := by
  let _ := Labelled.self f
  let _ := Labelled.self f'
  let _ := Labelled.self g
  let _ := Labelled.self g'
  have h := extendHom_app (tensorHom f g) (tensorHom f' g')
    ((Presentation.self A).tensor (.self B))
    (show Labelled.map (tensorHom f g) (P := (Presentation.self A).tensor (.self B)) ⟶
        Labelled.map (tensorHom f' g') (P := (Presentation.self A).tensor (.self B)) from
      NatTrans.prod η θ) ((x, y) : A.carrier × B.carrier)
  refine Eq.trans (by exact h) ?_
  change ((tensorHomPairIso f g).hom.app (x, y) ≫
      (Functor.uncurry.obj (boxTimes A' B')).map (𝟙 (f.functor.obj x, g.functor.obj y))) ≫
    (Functor.uncurry.obj (boxTimes A' B')).map
        ((η.app x, θ.app y) : (f.functor.obj x, g.functor.obj y) ⟶ _) ≫
      ((Functor.uncurry.obj (boxTimes A' B')).map (𝟙 (f'.functor.obj x, g'.functor.obj y)) ≫
        (tensorHomPairIso f' g').inv.app (x, y)) = _
  erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id,
    Category.id_comp]

/-- A functor on pairs applied to two composites through equal objects. -/
theorem map_prod_eqToHom {X Y Z : Type*} [Category* X] [Category* Y] [Category* Z] (Γ : X × Y ⥤ Z)
    {a b b' c : X} {p q q' r : Y} (f : a ⟶ b) (h : b = b') (g : b' ⟶ c) (f' : p ⟶ q)
    (h' : q = q') (g' : q' ⟶ r) :
    Γ.map ((f ≫ eqToHom h ≫ g, f' ≫ eqToHom h' ≫ g') : (a, p) ⟶ (c, r)) =
      Γ.map ((f, f') : (a, p) ⟶ (b, q)) ≫ eqToHom (by rw [h, h']) ≫
        Γ.map ((g, g') : (b', q') ⟶ (c, r)) := by
  subst h h'
  simp [← Functor.map_comp]

/-- The tensor product of identity functors is the identity. -/
def tensorHomId (A B : SemisimpleLinearCategory.{u, u, u + 1} k) :
    tensorHom (𝟙 A) (𝟙 B) ≅ 𝟙 (tensor A B) :=
  coherentIso _ _ ((Presentation.self A).tensor (.self B)) rfl

/-- The tensor product respects composition. -/
def tensorHomComp (f : A ⟶ A') (f' : A' ⟶ A'') (g : B ⟶ B') (g' : B' ⟶ B'') :
    tensorHom (f ≫ f') (g ≫ g') ≅ tensorHom f g ≫ tensorHom f' g' :=
  letI := Labelled.self f
  letI := Labelled.self f'
  letI := Labelled.self g
  letI := Labelled.self g'
  coherentIso _ _ ((Presentation.self A).tensor (.self B)) rfl

/-- On `X ⊠ Y` the comparison with the identity is the defining isomorphism. -/
theorem tensorHomId_app (x : A.carrier) (y : B.carrier) :
    (tensorHomId A B).hom.app (((boxTimes A B).obj x).obj y) =
      (tensorHomPairIso (𝟙 A) (𝟙 B)).hom.app (x, y) := by
  have h := extendHom_app (tensorHom (𝟙 A) (𝟙 B)) (𝟙 (tensor A B))
    ((Presentation.self A).tensor (.self B)) (eqToHom rfl) ((x, y) : A.carrier × B.carrier)
  refine Eq.trans (by exact h) ?_
  change ((tensorHomPairIso (𝟙 A) (𝟙 B)).hom.app (x, y) ≫
      (Functor.uncurry.obj (boxTimes A B)).map ((𝟙 x ≫ 𝟙 x, 𝟙 y ≫ 𝟙 y) : (x, y) ⟶ (x, y))) ≫
    (Functor.uncurry.obj (boxTimes A B)).map (𝟙 (x, y)) ≫
      (𝟙 _ ≫ 𝟙 _) = _
  simp only [Category.comp_id]
  erw [CategoryTheory.Functor.map_id]
  simp

/-- On `X ⊠ Y` the comparison of composites is the composite of the defining isomorphisms. -/
theorem tensorHomComp_app (f : A ⟶ A') (f' : A' ⟶ A'') (g : B ⟶ B') (g' : B' ⟶ B'')
    (x : A.carrier) (y : B.carrier) :
    (tensorHomComp f f' g g').hom.app (((boxTimes A B).obj x).obj y) =
      (tensorHomPairIso (f ≫ f') (g ≫ g')).hom.app (x, y) ≫
        (tensorHomPairIso f' g').inv.app (f.functor.obj x, g.functor.obj y) ≫
          (tensorHom f' g').functor.map ((tensorHomPairIso f g).inv.app (x, y)) := by
  let _ := Labelled.self f
  let _ := Labelled.self f'
  let _ := Labelled.self g
  let _ := Labelled.self g'
  have h := extendHom_app (tensorHom (f ≫ f') (g ≫ g'))
    (tensorHom f g ≫ tensorHom f' g') ((Presentation.self A).tensor (.self B)) (eqToHom rfl)
    ((x, y) : A.carrier × B.carrier)
  refine Eq.trans (by exact h) ?_
  change ((tensorHomPairIso (f ≫ f') (g ≫ g')).hom.app (x, y) ≫
      (Functor.uncurry.obj (boxTimes A'' B'')).map
        (((Labelled.iso (F := f ≫ f') (P := Presentation.self A)).hom.app x,
          (Labelled.iso (F := g ≫ g') (P := Presentation.self B)).hom.app y) :
          (f'.functor.obj (f.functor.obj x), g'.functor.obj (g.functor.obj y)) ⟶
            (f'.functor.obj (f.functor.obj x), g'.functor.obj (g.functor.obj y)))) ≫
    (Functor.uncurry.obj (boxTimes A'' B'')).map
        (𝟙 (f'.functor.obj (f.functor.obj x), g'.functor.obj (g.functor.obj y))) ≫
      (Labelled.iso (F := tensorHom f g ≫ tensorHom f' g')
        (P := (Presentation.self A).tensor (.self B))).inv.app ((x, y) : A.carrier × B.carrier) = _
  rw [Labelled.comp_iso_hom_app, Labelled.comp_iso_hom_app]
  erw [Labelled.comp_iso_inv_app (tensorHom f g) (tensorHom f' g')]
  change ((tensorHomPairIso (f ≫ f') (g ≫ g')).hom.app (x, y) ≫
      (Functor.uncurry.obj (boxTimes A'' B'')).map
        ((f'.functor.map (𝟙 (f.functor.obj x)) ≫ 𝟙 _, g'.functor.map (𝟙 (g.functor.obj y)) ≫ 𝟙 _) :
          (f'.functor.obj (f.functor.obj x), g'.functor.obj (g.functor.obj y)) ⟶
            (f'.functor.obj (f.functor.obj x), g'.functor.obj (g.functor.obj y)))) ≫
    (Functor.uncurry.obj (boxTimes A'' B'')).map
        (𝟙 (f'.functor.obj (f.functor.obj x), g'.functor.obj (g.functor.obj y))) ≫
      ((Functor.uncurry.obj (boxTimes A'' B'')).map
          (𝟙 (f'.functor.obj (f.functor.obj x), g'.functor.obj (g.functor.obj y))) ≫
        (tensorHomPairIso f' g').inv.app (f.functor.obj x, g.functor.obj y)) ≫
      (tensorHom f' g').functor.map ((Functor.uncurry.obj (boxTimes A' B')).map
        (𝟙 (f.functor.obj x, g.functor.obj y)) ≫ (tensorHomPairIso f g).inv.app (x, y)) = _
  rw [CategoryTheory.Functor.map_id f'.functor, CategoryTheory.Functor.map_id g'.functor]
  simp only [Category.comp_id]
  erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  simp

/-- Moving an isomorphism through a natural transformation between composites. -/
theorem comp_label_aux {Z X E E' : Type*} [Category* Z] [Category* X] [Category* E] [Category* E']
    (H : Z ⥤ X) (Γ : X ⥤ E) (Γ' : Z ⥤ E') (G : E' ⥤ E) (ν : H ⋙ Γ ⟶ Γ' ⋙ G) {z₀ z₁ : Z}
    (a : z₁ ⟶ z₀) (a' : z₀ ⟶ z₁) (ha : a' ≫ a = 𝟙 z₀) {w : X} (b : H.obj z₁ ⟶ w)
    (b' : w ⟶ H.obj z₁) (hb : b ≫ b' = 𝟙 _) {e : E} {e' : E'} (p : e ⟶ Γ.obj (H.obj z₀))
    (q : Γ'.obj z₀ ⟶ e') :
    p ≫ ν.app z₀ ≫ G.map q =
      (p ≫ Γ.map (H.map a' ≫ b)) ≫ (Γ.map b' ≫ ν.app z₁) ≫ G.map (Γ'.map a ≫ q) := by
  have h := ν.naturality a
  simp only [Functor.comp_map] at h
  rw [Category.assoc, Category.assoc, ← Functor.map_comp_assoc, Category.assoc, hb,
    Category.comp_id, Functor.map_comp G, ← reassoc_of% h, ← Functor.map_comp_assoc,
    ← Functor.map_comp, ha]
  simp

namespace LabelCoherent

/-- On a pair of labels a tensor product of coherent 2-cells is the composite of the labellings. -/
theorem tensorHom₂_label {f f' : A ⟶ A'} {g g' : B ⟶ B'} (η : f ⟶ f') (θ : g ⟶ g')
    (P : Presentation A) (Q : Presentation B) {P' : Presentation A'} {Q' : Presentation B'}
    [Labelled f P P'] [Labelled f' P P'] [Labelled g Q Q'] [Labelled g' Q Q'] [LabelCoherent η P]
    [LabelCoherent θ Q] (x : P.Label) (y : Q.Label)
    (h₀ : (Labelled.map (tensorHom f g) (P := P.tensor Q)).obj (x, y) =
      (Labelled.map (tensorHom f' g') (P := P.tensor Q)).obj (x, y)) :
    (tensorHom₂ η θ).app ((P.tensor Q).functor.obj (x, y)) =
      (Labelled.iso (F := tensorHom f g) (P := P.tensor Q)).hom.app (x, y) ≫
        eqToHom (congrArg (P'.tensor Q').functor.obj h₀) ≫
        (Labelled.iso (F := tensorHom f' g') (P := P.tensor Q)).inv.app (x, y) := by
  have h := tensorHom₂_app η θ (P.functor.obj x) (Q.functor.obj y)
  refine Eq.trans (by exact h) ?_
  rw [LabelCoherent.app_label (η := η) (P := P) (Q := P') x,
    LabelCoherent.app_label (η := θ) (P := Q) (Q := Q') y, map_prod_eqToHom,
    Labelled.tensor_iso_hom_app, Labelled.tensor_iso_inv_app]
  simp only [Category.assoc]

/-- On a pair of labels the comparison with the identity is the composite of the labellings. -/
theorem tensorHomId_label (P : Presentation A) (Q : Presentation B) (x : P.Label) (y : Q.Label) :
    (tensorHomId A B).hom.app ((P.tensor Q).functor.obj (x, y)) =
      (Labelled.iso (F := tensorHom (𝟙 A) (𝟙 B)) (P := P.tensor Q)).hom.app (x, y) ≫ 𝟙 _ ≫
        (Labelled.iso (F := 𝟙 (SemisimpleLinearCategory.tensor A B)) (P := P.tensor Q)).inv.app
          (x, y) := by
  have h := tensorHomId_app (P.functor.obj x) (Q.functor.obj y)
  refine Eq.trans (by exact h) ?_
  rw [Labelled.tensor_iso_hom_app, Labelled.id_iso_hom_app, Labelled.id_iso_hom_app]
  change _ = (_ ≫ (Functor.uncurry.obj (boxTimes A B)).map
    (𝟙 (P.functor.obj x, Q.functor.obj y))) ≫ 𝟙 _ ≫ (𝟙 _ ≫ 𝟙 _)
  erw [CategoryTheory.Functor.map_id]
  simp

/-- On a pair of labels the comparison of composites is the composite of the labellings. -/
theorem tensorHomComp_label (f : A ⟶ A') (f' : A' ⟶ A'') (g : B ⟶ B') (g' : B' ⟶ B'')
    (P : Presentation A) (Q : Presentation B) {P' : Presentation A'} {Q' : Presentation B'}
    {P'' : Presentation A''} {Q'' : Presentation B''} [Labelled f P P'] [Labelled f' P' P'']
    [Labelled g Q Q'] [Labelled g' Q' Q''] (x : P.Label) (y : Q.Label) :
    (tensorHomComp f f' g g').hom.app ((P.tensor Q).functor.obj (x, y)) =
      (Labelled.iso (F := tensorHom (f ≫ f') (g ≫ g')) (P := P.tensor Q)).hom.app (x, y) ≫ 𝟙 _ ≫
        (Labelled.iso (F := tensorHom f g ≫ tensorHom f' g') (P := P.tensor Q)).inv.app
          (x, y) := by
  have h := tensorHomComp_app f f' g g' (P.functor.obj x) (Q.functor.obj y)
  refine Eq.trans (by exact h) ?_
  rw [Category.id_comp, Labelled.tensor_iso_hom_app,
    Labelled.comp_iso_hom_app, Labelled.comp_iso_hom_app]
  erw [Labelled.comp_iso_inv_app (tensorHom f g) (tensorHom f' g') (P.tensor Q) (x, y)]
  refine (comp_label_aux (f'.functor.prod g'.functor) (Functor.uncurry.obj (boxTimes A'' B''))
    (Functor.uncurry.obj (boxTimes A' B')) (tensorHom f' g').functor (tensorHomPairIso f' g').inv
    ((((Labelled.iso (F := f) (P := P)).inv.app x), ((Labelled.iso (F := g) (P := Q)).inv.app y)) :
      (P'.functor.obj ((Labelled.map f (P := P)).obj x),
        Q'.functor.obj ((Labelled.map g (P := Q)).obj y)) ⟶
      (f.functor.obj (P.functor.obj x), g.functor.obj (Q.functor.obj y)))
    (((Labelled.iso (F := f) (P := P)).hom.app x), ((Labelled.iso (F := g) (P := Q)).hom.app y))
    ?_ (w := (P''.functor.obj ((Labelled.map f' (P := P')).obj ((Labelled.map f (P := P)).obj x)),
      Q''.functor.obj ((Labelled.map g' (P := Q')).obj ((Labelled.map g (P := Q)).obj y))))
    (((Labelled.iso (F := f') (P := P')).hom.app ((Labelled.map f (P := P)).obj x)),
      ((Labelled.iso (F := g') (P := Q')).hom.app ((Labelled.map g (P := Q)).obj y)))
    (((Labelled.iso (F := f') (P := P')).inv.app ((Labelled.map f (P := P)).obj x)),
      ((Labelled.iso (F := g') (P := Q')).inv.app ((Labelled.map g (P := Q)).obj y))) ?_
    ((tensorHomPairIso (f ≫ f') (g ≫ g')).hom.app (P.functor.obj x, Q.functor.obj y))
    ((tensorHomPairIso f g).inv.app (P.functor.obj x, Q.functor.obj y))).trans rfl
  · exact Prod.ext ((Labelled.iso (F := f) (P := P)).hom_inv_id_app x)
      ((Labelled.iso (F := g) (P := Q)).hom_inv_id_app y)
  · exact Prod.ext ((Labelled.iso (F := f') (P := P')).hom_inv_id_app _)
      ((Labelled.iso (F := g') (P := Q')).hom_inv_id_app _)

/-- A tensor product of coherent 2-cells is coherent. -/
instance tensor {f f' : A ⟶ A'} {g g' : B ⟶ B'} (η : f ⟶ f') (θ : g ⟶ g') (P : Presentation A)
    (Q : Presentation B) {P' : Presentation A'} {Q' : Presentation B'} [Labelled f P P']
    [Labelled f' P P'] [Labelled g Q Q'] [Labelled g' Q Q'] [LabelCoherent η P]
    [LabelCoherent θ Q] : LabelCoherent (tensorHom₂ η θ) (P.tensor Q) where
  obj_eq x := Prod.ext (LabelCoherent.obj_eq (η := η) (P := P) (Q := P') x.1)
    (LabelCoherent.obj_eq (η := θ) (P := Q) (Q := Q') x.2)
  app_label x := tensorHom₂_label η θ P Q x.1 x.2 (Prod.ext
    (LabelCoherent.obj_eq (η := η) (P := P) (Q := P') x.1)
    (LabelCoherent.obj_eq (η := θ) (P := Q) (Q := Q') x.2))

/-- The comparison with the identity is coherent for all presentations. -/
instance tensorHomId_hom (P : Presentation A) (Q : Presentation B) :
    LabelCoherent (tensorHomId A B).hom (P.tensor Q) where
  obj_eq _ := rfl
  app_label x := tensorHomId_label P Q x.1 x.2

/-- The comparison of composites is coherent for all presentations. -/
instance tensorHomComp_hom (f : A ⟶ A') (f' : A' ⟶ A'') (g : B ⟶ B') (g' : B' ⟶ B'')
    (P : Presentation A) (Q : Presentation B) {P' : Presentation A'} {Q' : Presentation B'}
    {P'' : Presentation A''} {Q'' : Presentation B''} [Labelled f P P'] [Labelled f' P' P'']
    [Labelled g Q Q'] [Labelled g' Q' Q''] :
    LabelCoherent (tensorHomComp f f' g g').hom (P.tensor Q) where
  obj_eq _ := rfl
  app_label x := tensorHomComp_label f f' g g' P Q x.1 x.2

end LabelCoherent

/-- Two natural transformations out of a tensor product that agree on every `X ⊠ Y` are equal. -/
theorem tensor_natTrans_ext {E : SemisimpleLinearCategory.{u, u, u + 1} k}
    {G G' : tensor A B ⟶ E} {η η' : G ⟶ G'}
    (h : ∀ (x : A.carrier) (y : B.carrier),
      η.app (((boxTimes A B).obj x).obj y) = η'.app (((boxTimes A B).obj x).obj y)) : η = η' :=
  ((Presentation.self A).tensor (.self B)).natTrans_ext fun x => h x.1 x.2

/-- Tensor products of identity transformations are identities. -/
theorem tensorHom₂_id (f : A ⟶ A') (g : B ⟶ B') : tensorHom₂ (𝟙 f) (𝟙 g) = 𝟙 (tensorHom f g) := by
  let _ := Labelled.self f
  let _ := Labelled.self g
  exact LabelCoherent.ext _ _ ((Presentation.self A).tensor (.self B))

/-- Tensor products of transformations respect vertical composition. -/
theorem tensorHom₂_comp {f f' f'' : A ⟶ A'} {g g' g'' : B ⟶ B'} (η : f ⟶ f') (η' : f' ⟶ f'')
    (θ : g ⟶ g') (θ' : g' ⟶ g'') :
    tensorHom₂ (η ≫ η') (θ ≫ θ') = tensorHom₂ η θ ≫ tensorHom₂ η' θ' :=
  tensor_natTrans_ext fun x y => by
    rw [comp_app, tensorHom₂_app, tensorHom₂_app, tensorHom₂_app]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc, ← Functor.map_comp_assoc]
    rfl

/-- Tensor products of transformations respect whiskering on the left. -/
theorem tensorHom₂_whiskerLeft (f : A ⟶ A') (g : B ⟶ B') {p p' : A' ⟶ A''} {q q' : B' ⟶ B''}
    (η : p ⟶ p') (θ : q ⟶ q') :
    tensorHom₂ (f ◁ η) (g ◁ θ) = (tensorHomComp f p g q).hom ≫
      tensorHom f g ◁ tensorHom₂ η θ ≫ (tensorHomComp f p' g q').inv := by
  rw [← Category.assoc, Iso.eq_comp_inv]
  refine tensor_natTrans_ext fun x y => ?_
  rw [comp_app, comp_app, tensorHom₂_app, tensorHomComp_app, tensorHomComp_app]
  have h := (tensorHom₂ η θ).naturality ((tensorHomPairIso f g).inv.app (x, y))
  change _ = _ ≫ (tensorHom₂ η θ).app ((tensorHom f g).functor.obj _)
  simp only [Category.assoc]
  erw [h]
  rw [show (tensorHom₂ η θ).app ((f.functor.prod g.functor ⋙
      Functor.uncurry.obj (boxTimes A' B')).obj (x, y)) = _ from
    tensorHom₂_app η θ (f.functor.obj x) (g.functor.obj y)]
  simp
  rfl

/-- Tensor products of transformations respect whiskering on the right. -/
theorem tensorHom₂_whiskerRight {f f' : A ⟶ A'} {g g' : B ⟶ B'} (η : f ⟶ f') (θ : g ⟶ g')
    (p : A' ⟶ A'') (q : B' ⟶ B'') :
    tensorHom₂ (η ▷ p) (θ ▷ q) = (tensorHomComp f p g q).hom ≫
      tensorHom₂ η θ ▷ tensorHom p q ≫ (tensorHomComp f' p g' q).inv := by
  rw [← Category.assoc, Iso.eq_comp_inv]
  refine tensor_natTrans_ext fun x y => ?_
  rw [comp_app, comp_app, tensorHom₂_app, tensorHomComp_app, tensorHomComp_app]
  have h := (tensorHomPairIso p q).inv.naturality
    ((η.app x, θ.app y) : (f.functor.obj x, g.functor.obj y) ⟶ (f'.functor.obj x, g'.functor.obj y))
  change _ = _ ≫ (tensorHom p q).functor.map ((tensorHom₂ η θ).app _)
  rw [tensorHom₂_app]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Functor.map_comp]
  erw [← Functor.map_comp_assoc (tensorHom p q).functor, Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp, ← reassoc_of% h]
  rfl

variable {A₃ B₃ : SemisimpleLinearCategory.{u, u, u + 1} k}

/-- Tensor products respect associators. -/
theorem tensorHom₂_associator (f : A ⟶ A') (g : A' ⟶ A'') (h : A'' ⟶ A₃) (f' : B ⟶ B')
    (g' : B' ⟶ B'') (h' : B'' ⟶ B₃) :
    tensorHom₂ (α_ f g h).hom (α_ f' g' h').hom =
      (tensorHomComp (f ≫ g) h (f' ≫ g') h').hom ≫
        (tensorHomComp f g f' g').hom ▷ tensorHom h h' ≫
        (α_ (tensorHom f f') (tensorHom g g') (tensorHom h h')).hom ≫
        tensorHom f f' ◁ (tensorHomComp g h g' h').inv ≫
        (tensorHomComp f (g ≫ h) f' (g' ≫ h')).inv := by
  let _ := Labelled.self f
  let _ := Labelled.self f'
  let _ := Labelled.self g
  let _ := Labelled.self g'
  let _ := Labelled.self h
  let _ := Labelled.self h'
  exact LabelCoherent.ext _ _ ((Presentation.self A).tensor (.self B))

/-- Tensor products respect left unitors. -/
theorem tensorHom₂_leftUnitor (f : A ⟶ A') (g : B ⟶ B') :
    tensorHom₂ (λ_ f).hom (λ_ g).hom = (tensorHomComp (𝟙 A) f (𝟙 B) g).hom ≫
      (tensorHomId A B).hom ▷ tensorHom f g ≫ (λ_ (tensorHom f g)).hom := by
  let _ := Labelled.self f
  let _ := Labelled.self g
  exact LabelCoherent.ext _ _ ((Presentation.self A).tensor (.self B))

/-- Tensor products respect right unitors. -/
theorem tensorHom₂_rightUnitor (f : A ⟶ A') (g : B ⟶ B') :
    tensorHom₂ (ρ_ f).hom (ρ_ g).hom = (tensorHomComp f (𝟙 A') g (𝟙 B')).hom ≫
      tensorHom f g ◁ (tensorHomId A' B').hom ≫ (ρ_ (tensorHom f g)).hom := by
  let _ := Labelled.self f
  let _ := Labelled.self g
  exact LabelCoherent.ext _ _ ((Presentation.self A).tensor (.self B))

variable (k) in
/-- The tensor product of finite semisimple linear categories as a pseudofunctor of two
variables: on objects it is `tensor`, on functors `tensorHom` and on natural transformations
`tensorHom₂`.


-/
def tensorPseudofunctor :
    Pseudofunctor
      (SemisimpleLinearCategory.{u, u, u + 1} k × SemisimpleLinearCategory.{u, u, u + 1} k)
      (SemisimpleLinearCategory.{u, u, u + 1} k) where
  obj p := tensor p.1 p.2
  map f := tensorHom f.1 f.2
  map₂ η := tensorHom₂ η.1 η.2
  mapId p := tensorHomId p.1 p.2
  mapComp f g := tensorHomComp f.1 g.1 f.2 g.2
  map₂_id f := tensorHom₂_id f.1 f.2
  map₂_comp η θ := tensorHom₂_comp η.1 θ.1 η.2 θ.2
  map₂_whisker_left f _ _ η := tensorHom₂_whiskerLeft f.1 f.2 η.1 η.2
  map₂_whisker_right η h := tensorHom₂_whiskerRight η.1 η.2 h.1 h.2
  map₂_associator f g h := tensorHom₂_associator f.1 g.1 h.1 f.2 g.2 h.2
  map₂_left_unitor f := tensorHom₂_leftUnitor f.1 f.2
  map₂_right_unitor f := tensorHom₂_rightUnitor f.1 f.2

end Canon.SemisimpleLinearCategory
