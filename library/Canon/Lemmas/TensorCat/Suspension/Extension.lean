/-
Extension of crossed multilinear functors along a dense one.
-/
import Canon.CategoryTheory.Monoidal.Module.SemisimpleCat.Linear
import Canon.Lemmas.TensorCat.Suspension.Product

/-!
# Extension in a first block

Let `Φ` be dense into `P`. Crossed functors with first block `P` correspond, by substitution of
`Φ`, to crossed functors on the shape of `Φ` whose slices are restrictions along `Φ`.

## Main results

* `TensorCat.Suspension.Multi.comapFst_ext`,
  `TensorCat.Suspension.Multi.exists_comapFst_preimage`: substitution is fully faithful.
* `TensorCat.Suspension.Multi.exists_comapFst_iso`: its essential image.
-/

universe w v u v₁ u₁

open CategoryTheory MonoidalCategory MonoidalRightAction Functor.OplaxRightLinear

open scoped MonoidalRightAction

noncomputable section

namespace TensorCat.Suspension

open SemisimpleModuleCat

variable {k : Type w} [Field k] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]

section Conjugate

variable {D : Type*} [Category D] [MonoidalRightAction A D] {x x' x'' y y' y'' : D}

omit [Preadditive A] [Linear k A] [MonoidalPreadditive A] [MonoidalLinear k A]

/-- Conjugated morphisms compose. -/
theorem conj_comp (a : x ≅ y) (a' : x' ≅ y') (a'' : x'' ≅ y'') {g : y ⟶ y'} {g' : y' ⟶ y''}
    {h : y ⟶ y''} (e : g ≫ g' = h) :
    (a.hom ≫ g ≫ a'.inv) ≫ a'.hom ≫ g' ≫ a''.inv = a.hom ≫ h ≫ a''.inv := by
  simp [← e]

/-- A naturality square of lineators, conjugated. -/
theorem conj_natural {z z' : D} (a : x ≅ y) (a' : x' ≅ y') {w w' : D} (c : z ≅ w) (c' : z' ≅ w')
    {d : A} {G : y ⟶ y'} {L : y ⟶ w ⊙ᵣ d} {L' : y' ⟶ w' ⊙ᵣ d} {g : w ⟶ w'}
    (e : G ≫ L' = L ≫ g ⊵ᵣ d) :
    (a.hom ≫ G ≫ a'.inv) ≫ a'.hom ≫ L' ≫ c'.inv ⊵ᵣ d =
      (a.hom ≫ L ≫ c.inv ⊵ᵣ d) ≫ (c.hom ≫ g ≫ c'.inv) ⊵ᵣ d := by
  simp [reassoc_of% e]

/-- The same in the acting object. -/
theorem conj_naturalA {z w : D} (a : x ≅ y) (a' : x' ≅ y') (c : z ≅ w) {d d' : A} {G : y ⟶ y'}
    {L : y ⟶ w ⊙ᵣ d} {L' : y' ⟶ w ⊙ᵣ d'} {g : d ⟶ d'} (e : G ≫ L' = L ≫ w ⊴ᵣ g) :
    (a.hom ≫ G ≫ a'.inv) ≫ a'.hom ≫ L' ≫ c.inv ⊵ᵣ d' =
      (a.hom ≫ L ≫ c.inv ⊵ᵣ d) ≫ z ⊴ᵣ g := by
  simp [reassoc_of% e, action_exchange]

/-- An associativity law of lineators, conjugated. -/
theorem conj_assoc {z w : D} (a : x ≅ y) (a' : x' ≅ y') (b : x'' ≅ y'') (c : z ≅ w) {d d' : A}
    {G : y ⟶ y'} {L : y ⟶ w ⊙ᵣ (d ⊗ d')} {L' : y' ⟶ y'' ⊙ᵣ d'} {L'' : y'' ⟶ w ⊙ᵣ d}
    (e : L ≫ (αᵣ w d d').hom = G ≫ L' ≫ L'' ⊵ᵣ d') :
    (a.hom ≫ L ≫ c.inv ⊵ᵣ (d ⊗ d')) ≫ (αᵣ z d d').hom =
      (a.hom ≫ G ≫ a'.inv) ≫ (a'.hom ≫ L' ≫ b.inv ⊵ᵣ d') ≫
        (b.hom ≫ L'' ≫ c.inv ⊵ᵣ d) ⊵ᵣ d' ≫ 𝟙 _ := by
  simp [← reassoc_of% e]

/-- A unit law of lineators, conjugated. -/
theorem conj_unit {z w : D} (a : x ≅ y) (c : z ≅ w) {L : y ⟶ w ⊙ᵣ 𝟙_ A} {G : y ⟶ w}
    (e : L ≫ (ρᵣ w).hom = G) :
    (a.hom ≫ L ≫ c.inv ⊵ᵣ 𝟙_ A) ≫ (ρᵣ z).hom ≫ 𝟙 _ = a.hom ≫ G ≫ c.inv := by
  simp [← e]

/-- Conjugation cancels on the right. -/
theorem conj_cancel {z w : D} (a : x ≅ y) (c : z ≅ w) {d : A} {L : y ⟶ w ⊙ᵣ d} :
    a.hom ≫ L = (a.hom ≫ L ≫ c.inv ⊵ᵣ d) ≫ c.hom ⊵ᵣ d := by
  simp

end Conjugate

namespace Multi

variable {Sh₁ Sh₂ : ActionShape.{w, v, u} k A} {P X T T' : SemisimpleModuleCat.{v, u} k A}

/-- A transformation in one variable as a module transformation. -/
def toHomMap {Θ Θ' : Multi (ActionShape.leaf X) T} (η : Θ ⟶ Θ') : toHom Θ ⟶ toHom Θ' :=
  hom₂Mk η.nat fun x c => η.comm () x c

/-- The module functor of a transported functor of one variable is the composite. -/
def toHomPush (H : T ⟶ T') (Θ : Multi (ActionShape.leaf X) T) :
    toHom (pushObj H Θ) ⟶ toHom Θ ≫ H :=
  hom₂Mk (𝟙 (Θ.functor ⋙ H.functor)) fun x c => by
    change 𝟙 _ ≫ H.functor.map (Θ.lin () x c).hom ≫ δᵣ H.functor _ c =
      (H.functor.map (Θ.lin () x c).hom ≫ δᵣ H.functor _ c) ≫ 𝟙 _ ⊵ᵣ c
    simp

variable (Φ : Multi Sh₁ P) (Ω : Multi ((ActionShape.leaf P).prod Sh₂) T)

/-- A slice of a substitution is a restriction of the slice. -/
def leftComap (j : Sh₂.I) : pushObj (toHom (Ω.left j)) Φ ≅ (Ω.comapFst Φ).left j :=
  isoMk (NatIso.ofComponents (fun _ => Iso.refl _) fun f =>
      (Category.comp_id _).trans (Category.id_comp _).symm) fun s i c => by
    change 𝟙 _ ≫ Ω.functor.map (X := (_, j)) (Y := (_, j)) ((Φ.lin s i c).hom, 𝟙 j) ≫ _ =
      (Ω.functor.map (X := (_, j)) (Y := (_, j)) ((Φ.lin s i c).hom, 𝟙 j) ≫ _) ≫ 𝟙 _ ⊵ᵣ c
    rw [Category.id_comp, id_actionHomLeft]
    exact (Category.comp_id _).symm

/-- Substitution of a transformation. -/
@[simps]
def comapFstHom {Ω Ω' : Multi ((ActionShape.leaf P).prod Sh₂) T} (η : Ω ⟶ Ω') :
    Ω.comapFst Φ ⟶ Ω'.comapFst Φ where
  nat := Functor.whiskerLeft (Φ.functor.prod (𝟭 Sh₂.I)) η.nat
  comm s i c := by
    rcases s with s | t
    · exact (pushMap (toHomMap (leftHom η i.2)) Φ).comm s i.1 c
    · exact η.comm (.inr t) (Φ.functor.obj i.1, i.2) c

variable {Φ} {Ω}

/-- A transformation is determined by its substitution along a dense functor. -/
theorem comapFst_ext (hΦ : Φ.IsDense) {Ω' : Multi ((ActionShape.leaf P).prod Sh₂) T}
    {η θ : Ω ⟶ Ω'} (h : ∀ i j, η.nat.app (Φ.functor.obj i, j) = θ.nat.app (Φ.functor.obj i, j)) :
    η = θ :=
  Multi.hom_ext fun rj => congrArg (fun t : toHom (Ω.left rj.2) ⟶ toHom (Ω'.left rj.2) =>
    t.1.app rj.1) (hΦ.hom_ext (η := toHomMap (leftHom η rj.2)) (θ := toHomMap (leftHom θ rj.2))
      fun i => h i rj.2)

variable [BraidedCategory A]

variable (Sh₂ P T) in
/-- Module functors indexed by a second block, functorially, linearly and compatibly with the
actions. -/
structure SliceData where
  /-- The module functors. -/
  F : Sh₂.I → (P ⟶ T)
  /-- Functoriality. -/
  map {j j' : Sh₂.I} : (j ⟶ j') → (F j ⟶ F j')
  map_id (j : Sh₂.I) : map (𝟙 j) = 𝟙 (F j)
  map_comp {j j' j'' : Sh₂.I} (g : j ⟶ j') (g' : j' ⟶ j'') : map (g ≫ g') = map g ≫ map g'
  /-- Compatibility with the actions. -/
  slot (t : Sh₂.S) (j : Sh₂.I) (d : A) : F (Sh₂.obj t j d) ≅ F j ≫ actHom T d
  slot_natural (t : Sh₂.S) {j j' : Sh₂.I} (g : j ⟶ j') (d : A) :
    map (Sh₂.map t g d) ≫ (slot t j' d).hom =
      (slot t j d).hom ≫ Bicategory.whiskerRight (map g) (actHom T d)
  slot_naturalA (t : Sh₂.S) (j : Sh₂.I) {d d' : A} (g : d ⟶ d') :
    map (Sh₂.mapA t j g) ≫ (slot t j d').hom =
      (slot t j d).hom ≫ Bicategory.whiskerLeft (F j) (actMap T g)
  slot_assoc (t : Sh₂.S) (j : Sh₂.I) (d d' : A) :
    (slot t j (d ⊗ d')).hom ≫ Bicategory.whiskerLeft (F j) (actAssoc T d d') =
      map (Sh₂.assoc t j d d').hom ≫ (slot t (Sh₂.obj t j d) d').hom ≫
        Bicategory.whiskerRight (slot t j d).hom (actHom T d') ≫
          (Bicategory.associator _ _ _).hom
  slot_unit (t : Sh₂.S) (j : Sh₂.I) :
    (slot t j (𝟙_ A)).hom ≫ Bicategory.whiskerLeft (F j) (actUnit T) ≫
        (Bicategory.rightUnitor (F j)).hom = map (Sh₂.unit t j).hom
  map_rel {j j' : Sh₂.I} {f g h : j ⟶ j'} {r : k} : Sh₂.rel f g r h →
    map h = map f + r • map g

namespace SliceData

variable (D : SliceData Sh₂ P T)

/-- The functor `(r, j) ↦ F j r`. -/
@[simps]
def functor : P.carrier × Sh₂.I ⥤ T.carrier where
  obj rj := (D.F rj.2).functor.obj rj.1
  map {a b} fg := (D.F a.2).functor.map fg.1 ≫ (D.map fg.2).1.app b.1
  map_id rj := by
    change (D.F rj.2).functor.map (𝟙 rj.1) ≫ (D.map (𝟙 rj.2)).1.app rj.1 = _
    rw [D.map_id, CategoryTheory.Functor.map_id, Category.id_comp]
    rfl
  map_comp {a b c} x y := by
    change (D.F a.2).functor.map (x.1 ≫ y.1) ≫ (D.map (x.2 ≫ y.2)).1.app c.1 = _
    rw [D.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
    exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) ((D.map x.2).1.naturality y.1)).trans (Category.assoc _ _ _)))

/-- The components of the compatibility with the actions. -/
@[simps]
def slotApp (t : Sh₂.S) (r : P.carrier) (j : Sh₂.I) (d : A) :
    (D.F (Sh₂.obj t j d)).functor.obj r ≅ (D.F j).functor.obj r ⊙ᵣ d where
  hom := (D.slot t j d).hom.1.app r
  inv := (D.slot t j d).inv.1.app r
  hom_inv_id := congrArg (fun η : D.F _ ⟶ D.F _ => η.1.app r) (D.slot t j d).hom_inv_id
  inv_hom_id := congrArg (fun η : D.F j ≫ actHom T d ⟶ D.F j ≫ actHom T d => η.1.app r)
    (D.slot t j d).inv_hom_id

/-- Naturality of the compatibility in both arguments. -/
theorem slotApp_natural (t : Sh₂.S) {r r' : P.carrier} (f : r ⟶ r') {j j' : Sh₂.I} (g : j ⟶ j')
    (d : A) :
    ((D.F _).functor.map f ≫ (D.map (Sh₂.map t g d)).1.app r') ≫ (D.slot t j' d).hom.1.app r' =
      (D.slot t j d).hom.1.app r ≫ ((D.F j).functor.map f ≫ (D.map g).1.app r') ⊵ᵣ d := by
  have h₁ : (D.map (Sh₂.map t g d)).1.app r' ≫ (D.slot t j' d).hom.1.app r' =
      (D.slot t j d).hom.1.app r' ≫ (D.map g).1.app r' ⊵ᵣ d :=
    congrArg (fun η : _ ⟶ D.F j' ≫ actHom T d => η.1.app r') (D.slot_natural t g d)
  have h₂ : (D.F _).functor.map f ≫ (D.slot t j d).hom.1.app r' =
      (D.slot t j d).hom.1.app r ≫ (D.F j).functor.map f ⊵ᵣ d :=
    (D.slot t j d).hom.1.naturality f
  rw [comp_actionHomLeft, Category.assoc]
  exact (congrArg (_ ≫ ·) h₁).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h₂).trans (Category.assoc _ _ _)))

/-- The lineators of the multilinear functor of the data. -/
def lin (s : ((ActionShape.leaf P).prod Sh₂).S) (rj : P.carrier × Sh₂.I) (c : A) :
    D.functor.obj (((ActionShape.leaf P).prod Sh₂).obj s rj c) ≅ D.functor.obj rj ⊙ᵣ c :=
  match s with
  | .inl _ => lineator (D.F rj.2) rj.1 c
  | .inr t => D.slotApp t rj.1 rj.2 c

/-- The multilinear functor of the data. -/
def toMulti : Multi ((ActionShape.leaf P).prod Sh₂) T where
  functor := D.functor
  lin := D.lin
  lin_natural := by
    rintro (_ | t) ⟨r, j⟩ ⟨r', j'⟩ ⟨f, g⟩ c
    · change ((D.F j).functor.map (f ⊵ᵣ c) ≫ (D.map g).1.app (r' ⊙ᵣ c)) ≫
          δᵣ (D.F j').functor r' c =
        δᵣ (D.F j).functor r c ≫ ((D.F j).functor.map f ≫ (D.map g).1.app r') ⊵ᵣ c
      rw [Category.assoc, app_act (D.map g), δᵣ_naturality_left_assoc, comp_actionHomLeft]
    · exact D.slotApp_natural t f g c
  lin_naturalA := by
    rintro (_ | t) ⟨r, j⟩ c c' g
    · change ((D.F j).functor.map (r ⊴ᵣ g) ≫ (D.map (𝟙 j)).1.app _) ≫ δᵣ (D.F j).functor r c' = _
      rw [D.map_id]
      exact (congrArg (· ≫ _) (Category.comp_id _)).trans
        (δᵣ_naturality_right (D.F j).functor r g)
    · change ((D.F _).functor.map (𝟙 r) ≫ (D.map (Sh₂.mapA t j g)).1.app r) ≫
          (D.slot t j c').hom.1.app r = (D.slot t j c).hom.1.app r ≫ (D.F j).functor.obj r ⊴ᵣ g
      rw [CategoryTheory.Functor.map_id, Category.id_comp]
      exact congrArg (fun η : _ ⟶ D.F j ≫ actHom T c' => η.1.app r) (D.slot_naturalA t j g)
  lin_assoc := by
    rintro (_ | t) ⟨r, j⟩ c c'
    · change δᵣ (D.F j).functor r (c ⊗ c') ≫ _ =
        ((D.F j).functor.map (αᵣ r c c').hom ≫ (D.map (𝟙 j)).1.app _) ≫
          δᵣ (D.F j).functor (r ⊙ᵣ c) c' ≫ δᵣ (D.F j).functor r c ⊵ᵣ c'
      rw [D.map_id]
      exact (δᵣ_associativity (D.F j).functor r c c').trans
        (congrArg (· ≫ _) (Category.comp_id _).symm)
    · change (D.slot t j (c ⊗ c')).hom.1.app r ≫ _ =
        ((D.F _).functor.map (𝟙 r) ≫ (D.map (Sh₂.assoc t j c c').hom).1.app r) ≫
          (D.slot t _ c').hom.1.app r ≫ (D.slot t j c).hom.1.app r ⊵ᵣ c'
      rw [CategoryTheory.Functor.map_id, Category.id_comp]
      exact (congrArg (fun η : _ ⟶ D.F j ≫ actHom T c ≫ actHom T c' => η.1.app r)
        (D.slot_assoc t j c c')).trans
          (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.comp_id _)))
  lin_unit := by
    rintro (_ | t) ⟨r, j⟩
    · change δᵣ (D.F j).functor r (𝟙_ A) ≫ _ =
        (D.F j).functor.map (ρᵣ r).hom ≫ (D.map (𝟙 j)).1.app _
      rw [D.map_id]
      exact (δᵣ_unitality_hom (D.F j).functor r).trans (Category.comp_id _).symm
    · change (D.slot t j (𝟙_ A)).hom.1.app r ≫ _ =
        (D.F _).functor.map (𝟙 r) ≫ (D.map (Sh₂.unit t j).hom).1.app r
      rw [CategoryTheory.Functor.map_id, Category.id_comp]
      exact (congrArg (_ ≫ ·) (Category.comp_id _).symm).trans
        (congrArg (fun η : _ ⟶ D.F j => η.1.app r) (D.slot_unit t j))
  map_rel := by
    rintro ⟨r, j⟩ ⟨r', j'⟩ ⟨f, f'⟩ ⟨g, g'⟩ ⟨x, x'⟩ a (⟨hr, h₁, h₂⟩ | ⟨hr, h₁, h₂⟩)
    · obtain rfl : f' = g' := h₁
      obtain rfl : f' = x' := h₂
      obtain rfl : x = f + a • g := hr
      change ((D.F j).functor.map _ ≫ (D.map f').1.app r' :
          (D.F j).functor.obj r ⟶ (D.F j').functor.obj r') =
        ((D.F j).functor.map f ≫ (D.map f').1.app r' :
            (D.F j).functor.obj r ⟶ (D.F j').functor.obj r') +
          a • ((D.F j).functor.map g ≫ (D.map f').1.app r' :
            (D.F j).functor.obj r ⟶ (D.F j').functor.obj r')
      rw [hom_map_add_smul, Preadditive.add_comp, Linear.smul_comp]
    · obtain rfl : f = g := h₁
      obtain rfl : f = x := h₂
      change ((D.F j).functor.map f ≫ (D.map x').1.app r' :
          (D.F j).functor.obj r ⟶ (D.F j').functor.obj r') =
        ((D.F j).functor.map f ≫ (D.map f').1.app r' :
            (D.F j).functor.obj r ⟶ (D.F j').functor.obj r') +
          a • ((D.F j).functor.map f ≫ (D.map g').1.app r' :
            (D.F j).functor.obj r ⟶ (D.F j').functor.obj r')
      rw [D.map_rel hr]
      exact (Preadditive.comp_add _ _ _ _ _ _).trans
        (congrArg (_ + ·) (Linear.comp_smul _ _ _ _ _ _))

/-- The multilinear functor of the data is crossed. -/
theorem toMulti_crossed : D.toMulti.Crossed := fun _ t r j c d => by
  change (D.slot t j d).hom.1.app (r ⊙ᵣ c) ≫ δᵣ (D.F j).functor r c ⊵ᵣ d ≫
      (swap ((D.F j).functor.obj r) c d).hom =
    δᵣ (D.F _).functor r c ≫ (D.slot t j d).hom.1.app r ⊵ᵣ c
  exact app_act (D.slot t j d).hom r c

end SliceData

/-- Substitution along a dense functor is full on crossed functors. -/
theorem exists_comapFst_preimage (hΦ : Φ.IsDense) {Ω' : Multi ((ActionShape.leaf P).prod Sh₂) T}
    (hΩ : Ω.Crossed) (hΩ' : Ω'.Crossed) (t : Ω.comapFst Φ ⟶ Ω'.comapFst Φ) :
    ∃ η : Ω ⟶ Ω', comapFstHom Φ η = t := by
  let θ (j : Sh₂.I) : toHom (Ω.left j) ⟶ toHom (Ω'.left j) :=
    hΦ.lift ((leftComap Φ Ω j).hom ≫ leftHom t j ≫ (leftComap Φ Ω' j).inv)
  have θ_app : ∀ i j, (θ j).1.app (Φ.functor.obj i) = t.nat.app (i, j) := fun i j => by
    refine (hΦ.lift_app _ i).trans ?_
    change 𝟙 _ ≫ t.nat.app (i, j) ≫ 𝟙 _ = t.nat.app (i, j)
    simp
  have hg : ∀ {j j' : Sh₂.I} (g : j ⟶ j'),
      toHomMap (Ω.leftMap g) ≫ θ j' = θ j ≫ toHomMap (Ω'.leftMap g) := fun {j j'} g =>
    hΦ.hom_ext fun i => by
      change Ω.functor.map (X := (_, j)) (Y := (_, j')) (𝟙 _, g) ≫ (θ j').1.app _ =
        (θ j).1.app _ ≫ Ω'.functor.map (X := (_, j)) (Y := (_, j')) (𝟙 _, g)
      rw [θ_app, θ_app]
      have h := t.nat.naturality (X := (i, j)) (Y := (i, j')) (𝟙 i, g)
      change Ω.functor.map (X := (_, j)) (Y := (_, j')) (Φ.functor.map (𝟙 i), g) ≫ _ =
        _ ≫ Ω'.functor.map (X := (_, j)) (Y := (_, j')) (Φ.functor.map (𝟙 i), g) at h
      rw [Φ.functor.map_id] at h
      exact h
  refine ⟨{ nat := { app := fun rj => (θ rj.2).1.app rj.1, naturality := ?_ }, comm := ?_ },
    Multi.hom_ext fun ij => θ_app ij.1 ij.2⟩
  · rintro ⟨r, j⟩ ⟨r', j'⟩ ⟨f, g⟩
    have h₁ : Ω.functor.map (X := (r, j)) (Y := (r', j)) (f, 𝟙 j) ≫ (θ j).1.app r' =
        (θ j).1.app r ≫ Ω'.functor.map (X := (r, j)) (Y := (r', j)) (f, 𝟙 j) :=
      (θ j).1.naturality f
    have h₂ : Ω.functor.map (X := (r', j)) (Y := (r', j')) (𝟙 r', g) ≫ (θ j').1.app r' =
        (θ j).1.app r' ≫ Ω'.functor.map (X := (r', j)) (Y := (r', j')) (𝟙 r', g) :=
      congrArg (fun η : toHom (Ω.left j) ⟶ toHom (Ω'.left j') => η.1.app r') (hg g)
    have hc : ∀ Ξ : Multi ((ActionShape.leaf P).prod Sh₂) T,
        Ξ.functor.map (X := (r, j)) (Y := (r', j')) (f, g) =
          Ξ.functor.map (X := (r, j)) (Y := (r', j)) (f, 𝟙 j) ≫
            Ξ.functor.map (X := (r', j)) (Y := (r', j')) (𝟙 r', g) := fun Ξ =>
      (congrArg _ (Prod.ext (Category.comp_id f).symm (Category.id_comp g).symm)).trans
        (Ξ.functor.map_comp (X := (r, j)) (Y := (r', j)) (Z := (r', j')) (f, 𝟙 j) (𝟙 r', g))
    exact ((congrArg (· ≫ _) (hc Ω)).trans (Category.assoc _ _ _)).trans
      ((congrArg (_ ≫ ·) h₂).trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (hc Ω').symm)))))
  · rintro (_ | t') ⟨r, j⟩ c
    · exact app_act (θ j) r c
    · have h : θ (Sh₂.obj t' j c) ≫ toHomMap (leftSlot hΩ' t' j c).hom ≫ toHomPush _ _ =
          (toHomMap (leftSlot hΩ t' j c).hom ≫ toHomPush _ _) ≫
            Bicategory.whiskerRight (θ j) (actHom T c) :=
        hΦ.hom_ext fun i => by
          change (θ (Sh₂.obj t' j c)).1.app _ ≫ (Ω'.lin (.inr t') (_, j) c).hom ≫ 𝟙 _ =
            ((Ω.lin (.inr t') (_, j) c).hom ≫ 𝟙 _) ≫ (θ j).1.app _ ⊵ᵣ c
          rw [θ_app, θ_app]
          exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans ((t.comm (.inr t') (i, j) c).trans
            (congrArg (· ≫ _) (Category.comp_id _).symm))
      have h' : (θ (Sh₂.obj t' j c)).1.app r ≫ (Ω'.lin (.inr t') (r, j) c).hom ≫ 𝟙 _ =
          ((Ω.lin (.inr t') (r, j) c).hom ≫ 𝟙 _) ≫ (θ j).1.app r ⊵ᵣ c :=
        congrArg (fun η : _ ⟶ toHom (Ω'.left j) ≫ actHom T c => η.1.app r) h
      exact ((congrArg (_ ≫ ·) (Category.comp_id _)).symm.trans h').trans
        (congrArg (· ≫ _) (Category.comp_id _))

/-- Substitution along a dense functor reaches the crossed functors whose slices in the first
block are restrictions along it. -/
theorem exists_comapFst_iso (hΦ : Φ.IsDense) {Θ : Multi (Sh₁.prod Sh₂) T} (h : Θ.Crossed)
    (hl : ∀ j, Φ.Lifts (Θ.left j)) :
    ∃ Ω : Multi ((ActionShape.leaf P).prod Sh₂) T, Ω.Crossed ∧
      Nonempty (Ω.comapFst Φ ≅ Θ) := by
  choose F e using hl
  replace e := fun j => (e j).some
  let E (j : Sh₂.I) (i : Sh₁.I) :
      (F j).functor.obj (Φ.functor.obj i) ≅ Θ.functor.obj (i, j) :=
    ⟨(e j).hom.nat.app i, (e j).inv.nat.app i, hom_inv_app _ _, inv_hom_app _ _⟩
  let Fmap {j j' : Sh₂.I} (g : j ⟶ j') : F j ⟶ F j' :=
    hΦ.lift ((e j).hom ≫ Θ.leftMap g ≫ (e j').inv)
  have Fmap_app : ∀ {j j' : Sh₂.I} (g : j ⟶ j') (i : Sh₁.I),
      (Fmap g).1.app (Φ.functor.obj i) = (E j i).hom ≫
        Θ.functor.map (X := (i, j)) (Y := (i, j')) (𝟙 i, g) ≫ (E j' i).inv := fun g i =>
    hΦ.lift_app _ i
  let S (t : Sh₂.S) (j : Sh₂.I) (d : A) : F (Sh₂.obj t j d) ≅ F j ≫ actHom T d :=
    hΦ.liftIso (e _ ≪≫ leftSlot h t j d ≪≫ (push (actHom T d)).mapIso (e j).symm ≪≫
      (pushComp (F j) (actHom T d) Φ).symm)
  have S_app : ∀ (t : Sh₂.S) (j : Sh₂.I) (d : A) (i : Sh₁.I),
      (S t j d).hom.1.app (Φ.functor.obj i) = (E (Sh₂.obj t j d) i).hom ≫
        (Θ.lin (.inr t) (i, j) d).hom ≫ (E j i).inv ⊵ᵣ d := fun t j d i => by
    refine (hΦ.lift_app _ i).trans ?_
    change _ ≫ _ ≫ _ ≫ 𝟙 _ = _
    exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.comp_id _))
  have Fmap_id : ∀ j : Sh₂.I, Fmap (𝟙 j) = 𝟙 (F j) := fun j => hΦ.hom_ext fun i => by
    rw [Fmap_app]
    change _ ≫ Θ.functor.map (𝟙 (i, j)) ≫ _ = 𝟙 _
    rw [Θ.functor.map_id, Category.id_comp]
    exact hom_inv_app (e j) i
  have hc : ∀ {j j' j'' : Sh₂.I} (g : j ⟶ j') (g' : j' ⟶ j'') (i : Sh₁.I),
      Θ.functor.map (X := (i, j)) (Y := (i, j')) (𝟙 i, g) ≫
          Θ.functor.map (X := (i, j')) (Y := (i, j'')) (𝟙 i, g') =
        Θ.functor.map (X := (i, j)) (Y := (i, j'')) (𝟙 i, g ≫ g') := fun g g' i => by
    rw [← Functor.map_comp]
    exact congrArg Θ.functor.map (Prod.ext (Category.id_comp _) rfl)
  have Fmap_comp : ∀ {j j' j'' : Sh₂.I} (g : j ⟶ j') (g' : j' ⟶ j''),
      Fmap (g ≫ g') = Fmap g ≫ Fmap g' := fun {j j' j''} g g' => hΦ.hom_ext fun i => by
    change _ = (Fmap g).1.app _ ≫ (Fmap g').1.app _
    rw [Fmap_app, Fmap_app, Fmap_app]
    exact (conj_comp (E j i) (E j' i) (E j'' i) (hc g g' i)).symm
  have hnat : ∀ (t : Sh₂.S) {j j' : Sh₂.I} (g : j ⟶ j') (d : A),
      Fmap (Sh₂.map t g d) ≫ (S t j' d).hom =
        (S t j d).hom ≫ Bicategory.whiskerRight (Fmap g) (actHom T d) :=
    fun t j j' g d => hΦ.hom_ext fun i => by
      change (Fmap _).1.app _ ≫ (S t j' d).hom.1.app _ =
        (S t j d).hom.1.app _ ≫ (Fmap g).1.app _ ⊵ᵣ d
      rw [Fmap_app, S_app, S_app, Fmap_app]
      exact conj_natural (E _ i) (E _ i) (E j i) (E j' i)
        (Θ.lin_natural (.inr t) (i := (i, j)) (i' := (i, j')) (𝟙 i, g) d)
  have hnatA : ∀ (t : Sh₂.S) (j : Sh₂.I) {d d' : A} (g : d ⟶ d'),
      Fmap (Sh₂.mapA t j g) ≫ (S t j d').hom =
        (S t j d).hom ≫ Bicategory.whiskerLeft (F j) (actMap T g) :=
    fun t j d d' g => hΦ.hom_ext fun i => by
      change (Fmap _).1.app _ ≫ (S t j d').hom.1.app _ =
        (S t j d).hom.1.app _ ≫ (F j).functor.obj (Φ.functor.obj i) ⊴ᵣ g
      rw [Fmap_app, S_app, S_app]
      exact conj_naturalA (E _ i) (E _ i) (E j i) (Θ.lin_naturalA (.inr t) (i, j) g)
  have hassoc : ∀ (t : Sh₂.S) (j : Sh₂.I) (d d' : A),
      (S t j (d ⊗ d')).hom ≫ Bicategory.whiskerLeft (F j) (actAssoc T d d') =
        Fmap (Sh₂.assoc t j d d').hom ≫ (S t (Sh₂.obj t j d) d').hom ≫
          Bicategory.whiskerRight (S t j d).hom (actHom T d') ≫
            (Bicategory.associator _ _ _).hom :=
    fun t j d d' => hΦ.hom_ext fun i => by
      change (S t j (d ⊗ d')).hom.1.app _ ≫ (αᵣ ((F j).functor.obj (Φ.functor.obj i)) d d').hom =
        (Fmap _).1.app _ ≫ (S t _ d').hom.1.app _ ≫ (S t j d).hom.1.app _ ⊵ᵣ d' ≫ 𝟙 _
      rw [Fmap_app, S_app, S_app, S_app]
      exact conj_assoc (E _ i) (E _ i) (E _ i) (E j i) (Θ.lin_assoc (.inr t) (i, j) d d')
  have hunit : ∀ (t : Sh₂.S) (j : Sh₂.I),
      (S t j (𝟙_ A)).hom ≫ Bicategory.whiskerLeft (F j) (actUnit T) ≫ (Bicategory.rightUnitor (F j)).hom =
        Fmap (Sh₂.unit t j).hom :=
    fun t j => hΦ.hom_ext fun i => by
      change (S t j (𝟙_ A)).hom.1.app _ ≫
        (ρᵣ ((F j).functor.obj (Φ.functor.obj i))).hom ≫ 𝟙 _ = (Fmap _).1.app _
      rw [Fmap_app, S_app]
      exact conj_unit (E _ i) (E j i) (Θ.lin_unit (.inr t) (i, j))
  have hrel : ∀ {j j' : Sh₂.I} {f g h' : j ⟶ j'} {r : k}, Sh₂.rel f g r h' →
      Fmap h' = Fmap f + r • Fmap g := fun {j j' f g h' r} hr => hΦ.hom_ext fun i => by
    change (Fmap h').1.app _ = (Fmap f).1.app _ + r • (Fmap g).1.app _
    rw [Fmap_app, Fmap_app, Fmap_app,
      Θ.map_rel (i := (i, j)) (j := (i, j')) (f := (𝟙 i, f)) (g := (𝟙 i, g)) (h := (𝟙 i, h'))
        (r := r) (Or.inr ⟨hr, rfl, rfl⟩)]
    simp
  let D : SliceData Sh₂ P T := ⟨F, Fmap, Fmap_id, Fmap_comp, S, hnat, hnatA, hassoc, hunit, hrel⟩
  refine ⟨D.toMulti, D.toMulti_crossed, ⟨isoMk (NatIso.ofComponents
    (fun ij => ⟨(e ij.2).hom.nat.app ij.1, (e ij.2).inv.nat.app ij.1, hom_inv_app _ _,
      inv_hom_app _ _⟩) ?_) ?_⟩⟩
  · rintro ⟨i, j⟩ ⟨i', j'⟩ ⟨f, g⟩
    change ((F j).functor.map (Φ.functor.map f) ≫ (Fmap g).1.app (Φ.functor.obj i')) ≫
        (E j' i').hom = (E j i).hom ≫ Θ.functor.map (X := (i, j)) (Y := (i', j')) (f, g)
    have hn : (F j).functor.map (Φ.functor.map f) ≫ (E j i').hom =
        (E j i).hom ≫ Θ.functor.map (X := (i, j)) (Y := (i', j)) (f, 𝟙 j) :=
      (e j).hom.nat.naturality f
    rw [Fmap_app]
    simp only [Category.assoc]
    rw [Iso.inv_hom_id, Category.comp_id, reassoc_of% hn, ← Functor.map_comp]
    exact congrArg (_ ≫ ·) (congrArg Θ.functor.map
      (Prod.ext (Category.comp_id _) (Category.id_comp _)))
  · rintro (s | t) ⟨i, j⟩ c
    · refine ((e j).hom.comm s i c).trans (congrArg (· ≫ _) ?_)
      change _ = ((F j).functor.map _ ≫ (Fmap (𝟙 j)).1.app _) ≫ _
      rw [Fmap_id]
      exact congrArg (· ≫ _) (Category.comp_id _).symm
    · change (E (Sh₂.obj t j c) i).hom ≫ (Θ.lin (.inr t) (i, j) c).hom =
        (S t j c).hom.1.app _ ≫ (E j i).hom ⊵ᵣ c
      rw [S_app]
      exact conj_cancel (E _ i) (E j i)

end Multi

end TensorCat.Suspension

end
