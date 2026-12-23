/-
Trifunctors from the labels of their cells.
-/
import Canon.Lemmas.StatementNotions.Tricategory.Labelling
import Canon.Lemmas.StatementNotions.Trifunctor.Classes
import Canon.Lemmas.StatementNotions.Trifunctor.UnitAxiom

/-!
# Trifunctors from the labels of their cells

If a tricategory has one 1-morphism and one 2-morphism between any two objects and 1-morphisms, and
its 3-morphisms have labels in a commutative group, then transformations and trifunctors to it are
given by labels.

## Main definitions

* `StatementNotions.Labelling.square η f`: the label of a naturality square of a transformation `η`.
* `StatementNotions.Labelling.equivalence`: the equivalence of pseudofunctors with given labels.
* `StatementNotions.Labelling.trifunctor`: the trifunctor with given `χ` and `ι`, and the label `1`
  for the other cells.
-/

universe w v u w' v' u' u₀ uO t

noncomputable section

open CategoryTheory CobordismLurie Opposite AlgebraicTricategory
open CategoryTheory.Bicategory hiding idNat pasteNat
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions.Labelling

variable {𝒯 : AlgebraicTricategory.{w', v', u', u₀}} {A : Type t} [CommGroup A]
  (l : Labelling 𝒯 A)

section Isomorphisms

variable {a b : 𝒯.Obj} {x y : 𝒯.Hom a b} (f g : x ⟶ y) (u : A)

/-- The isomorphism with a given label. -/
def isoOf : f ≅ g where
  hom := ((l.bijective f g).2 u).choose
  inv := ((l.bijective g f).2 u⁻¹).choose
  hom_inv_id := l.ext (by
    rw [map_comp, ((l.bijective f g).2 u).choose_spec, ((l.bijective g f).2 u⁻¹).choose_spec,
      map_id, mul_inv_cancel])
  inv_hom_id := l.ext (by
    rw [map_comp, ((l.bijective f g).2 u).choose_spec, ((l.bijective g f).2 u⁻¹).choose_spec,
      map_id, inv_mul_cancel])

@[simp] theorem map_isoOf : l.label (l.isoOf f g u).hom = u :=
  ((l.bijective f g).2 u).choose_spec

end Isomorphisms

section Modifications

variable {X : Type u} [Bicategory.{w, v} X] {a b : 𝒯.Obj} {F G H K : X ⥤ᵖ 𝒯.Hom a b}

/-- The label of a component of a modification. -/
def component {η θ : F ⟶ G} (Γ : η ⟶ θ) (x : X) : A := l.label (Γ.as.app x)

theorem modification_ext {η θ : F ⟶ G} {Γ Δ : η ⟶ θ}
    (h : ∀ x, l.component Γ x = l.component Δ x) : Γ = Δ :=
  Pseudofunctor.StrongTrans.homCategory.ext fun x => l.ext (h x)

@[simp] theorem component_comp {η θ κ : F ⟶ G} (Γ : η ⟶ θ) (Δ : θ ⟶ κ) (x : X) :
    l.component (Γ ≫ Δ) x = l.component Γ x * l.component Δ x := l.map_comp _ _

@[simp] theorem component_id (η : F ⟶ G) (x : X) : l.component (𝟙 η) x = 1 := l.map_id _

@[simp] theorem component_whiskerLeft (η : F ⟶ G) {θ κ : G ⟶ H} (Γ : θ ⟶ κ) (x : X) :
    l.component (η ◁ Γ) x = l.component Γ x := l.map_whiskerLeft _ _

@[simp] theorem component_whiskerRight {η θ : F ⟶ G} (Γ : η ⟶ θ) (κ : G ⟶ H) (x : X) :
    l.component (Γ ▷ κ) x = l.component Γ x := l.map_whiskerRight _ _

@[simp] theorem component_associator (η : F ⟶ G) (θ : G ⟶ H) (κ : H ⟶ K) (x : X) :
    l.component (α_ η θ κ).hom x = 1 := l.map_assoc _ _ _

@[simp] theorem component_leftUnitor (η : F ⟶ G) (x : X) : l.component (λ_ η).hom x = 1 :=
  l.map_left _

@[simp] theorem component_rightUnitor (η : F ⟶ G) (x : X) : l.component (ρ_ η).hom x = 1 :=
  l.map_right _

@[simp] theorem component_inv {η θ : F ⟶ G} (Γ : η ≅ θ) (x : X) :
    l.component Γ.inv x = (l.component Γ.hom x)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← component_comp, Γ.hom_inv_id, component_id])

/-- The label of a naturality square. -/
def square (η : F ⟶ G) {x y : X} (f : x ⟶ y) : A := l.label (η.naturality f).hom

@[simp] theorem square_id {x y : X} (f : x ⟶ y) : l.square (𝟙 F) f = 1 :=
  (l.map_comp _ _).trans ((congrArg₂ _ (l.map_right _) ((l.map_inv _).trans
    (inv_eq_one.2 (l.map_left _)))).trans (mul_one _))

@[simp] theorem square_comp (η : F ⟶ G) (θ : G ⟶ H) {x y : X} (f : x ⟶ y) :
    l.square (η ≫ θ) f = l.square η f * l.square θ f := by
  change l.label ((α_ (F.map f) (η.app y) (θ.app y)).inv ≫ (η.naturality f).hom ▷ θ.app y ≫
    (α_ (η.app x) (G.map f) (θ.app y)).hom ≫ η.app x ◁ (θ.naturality f).hom ≫
      (α_ (η.app x) (θ.app x) (H.map f)).inv) = _
  simp [square]

/-- The naturality square of a composite. -/
theorem square_mul (η : F ⟶ G) {x y z : X} (f : x ⟶ y) (g : y ⟶ z) :
    l.square η (f ≫ g) * l.label (G.mapComp f g).hom =
      l.label (F.mapComp f g).hom * (l.square η f * l.square η g) := by
  have h := congrArg l.label (η.naturality_comp f g)
  simp only [map_comp, map_whiskerLeft, map_whiskerRight, map_inv, map_assoc, inv_one, one_mul,
    mul_one] at h
  exact h.trans (congrArg (_ * ·) (mul_comm _ _))

/-- Transformations with equal labels are isomorphic. -/
def isoOfSquare {η θ : F ⟶ G} (h : ∀ {x y : X} (f : x ⟶ y), l.square η f = l.square θ f) : η ≅ θ :=
  Pseudofunctor.StrongTrans.isoMk (fun _ => l.isoOf _ _ 1) fun f => l.ext (by
    have := h f
    unfold square at this
    simp [this])

@[simp] theorem component_isoOfSquare {η θ : F ⟶ G}
    (h : ∀ {x y : X} (f : x ⟶ y), l.square η f = l.square θ f) (x : X) :
    l.component (l.isoOfSquare h).hom x = 1 := l.map_isoOf _ _ 1

end Modifications

variable [∀ a b (x y : 𝒯.Hom a b), Unique (x ⟶ y)]

section Transformations

variable {X : Type u} [Bicategory.{w, v} X] {a b : 𝒯.Obj} {F G F' G' : X ⥤ᵖ 𝒯.Hom a b}

include l in
/-- Transformations are equal if their labels are. -/
theorem heq_of_naturality (hF : F = F') (hG : G = G') {η : Pseudofunctor.StrongTrans F G}
    {θ : Pseudofunctor.StrongTrans F' G'} (h : ∀ {x y : X} (f : x ⟶ y),
      l.label (η.naturality f).hom = l.label (θ.naturality f).hom) : η ≍ θ := by
  subst hF hG
  rcases η with ⟨η₀, η₁⟩
  rcases θ with ⟨θ₀, θ₁⟩
  obtain rfl : η₀ = θ₀ := funext fun _ => Subsingleton.elim _ _
  obtain rfl : @η₁ = @θ₁ := by
    funext _ _ f
    exact Iso.ext (l.ext (h f))
  rfl

/-- The transformation with given labels. -/
def transformation (u : ∀ {x y : X}, (x ⟶ y) → A)
    (h₂ : ∀ {x y : X} {f g : x ⟶ y} (η : f ⟶ g),
      l.label (F.map₂ η) * u g = u f * l.label (G.map₂ η))
    (h₀ : ∀ x, u (𝟙 x) * l.label (G.mapId x).hom = l.label (F.mapId x).hom)
    (h₁ : ∀ {x y z : X} (f : x ⟶ y) (g : y ⟶ z), u (f ≫ g) * l.label (G.mapComp f g).hom =
      l.label (F.mapComp f g).hom * (u f * u g)) : F.StrongTrans G where
  app _ := default
  naturality f := l.isoOf _ _ (u f)
  naturality_naturality η := l.ext (by simpa using h₂ η)
  naturality_id x := l.ext (by simpa using h₀ x)
  naturality_comp f g := l.ext (by simpa [mul_comm (u g)] using h₁ f g)

@[simp] theorem square_transformation (u : ∀ {x y : X}, (x ⟶ y) → A) (h₂ h₀ h₁) {x y : X}
    (f : x ⟶ y) : l.square (l.transformation (F := F) (G := G) u h₂ h₀ h₁) f = u f :=
  l.map_isoOf _ _ _

/-- The equivalence with given labels. -/
def equivalence (u : ∀ {x y : X}, (x ⟶ y) → A)
    (h₂ : ∀ {x y : X} {f g : x ⟶ y} (η : f ⟶ g),
      l.label (F.map₂ η) * u g = u f * l.label (G.map₂ η))
    (h₀ : ∀ x, u (𝟙 x) * l.label (G.mapId x).hom = l.label (F.mapId x).hom)
    (h₁ : ∀ {x y z : X} (f : x ⟶ y) (g : y ⟶ z), u (f ≫ g) * l.label (G.mapComp f g).hom =
      l.label (F.mapComp f g).hom * (u f * u g)) : Bicategory.Equivalence F G where
  hom := l.transformation u h₂ h₀ h₁
  inv := l.transformation (fun f => (u f)⁻¹)
    (fun {_ _ f g} η => by
      rw [← mul_left_inj (u g), inv_mul_cancel_right, mul_assoc, h₂, inv_mul_cancel_left])
    (fun x => by rw [← h₀, inv_mul_cancel_left])
    (fun f g => by rw [← mul_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq, h₁])
  unit := l.isoOfSquare fun f => by simp
  counit := l.isoOfSquare fun f => by simp
  left_triangle := Iso.ext (l.modification_ext fun x => by simp [leftZigzag, bicategoricalComp])

end Transformations

variable [∀ a b, Subsingleton (𝒯.Hom a b)]

section Equalities

variable {X : Type u} [Bicategory.{w, v} X] {a b : 𝒯.Obj} {F G : X ⥤ᵖ 𝒯.Hom a b}

include l

/-- Pseudofunctors are equal if their labels are. -/
theorem pseudofunctor_ext
    (h₂ : ∀ {x y : X} {f g : x ⟶ y} (η : f ⟶ g), l.label (F.map₂ η) = l.label (G.map₂ η))
    (h₀ : ∀ x, l.label (F.mapId x).hom = l.label (G.mapId x).hom)
    (h₁ : ∀ {x y z : X} (f : x ⟶ y) (g : y ⟶ z),
      l.label (F.mapComp f g).hom = l.label (G.mapComp f g).hom) : F = G := by
  rcases F with ⟨⟨⟨⟨F, F'⟩, F₂⟩, _, _⟩, F₀, F₁⟩
  rcases G with ⟨⟨⟨⟨G, G'⟩, G₂⟩, _, _⟩, G₀, G₁⟩
  obtain rfl : F = G := funext fun _ => Subsingleton.elim _ _
  obtain rfl : @F' = @G' := by
    funext
    exact Subsingleton.elim _ _
  obtain rfl : @F₂ = @G₂ := by
    funext _ _ _ _ η
    exact l.ext (h₂ η)
  obtain rfl : F₀ = G₀ := funext fun x => Iso.ext (l.ext (h₀ x))
  obtain rfl : @F₁ = @G₁ := by
    funext _ _ _ f g
    exact Iso.ext (l.ext (h₁ f g))
  rfl

/-- Isomorphisms are equal if their labels are. -/
theorem iso_heq {x y x' y' : 𝒯.Hom a b} {f g : x ⟶ y} {f' g' : x' ⟶ y'} {e : f ≅ g}
    {e' : f' ≅ g'} (h : l.label e.hom = l.label e'.hom) : e ≍ e' := by
  obtain rfl := Subsingleton.elim x x'
  obtain rfl := Subsingleton.elim y y'
  obtain rfl := Subsingleton.elim f f'
  obtain rfl := Subsingleton.elim g g'
  exact heq_of_eq (Iso.ext (l.ext h))

end Equalities

section Trifunctors

open Trifunctor

variable {O : Type uO} {D : (LabelledSimplex O)ᵒᵖ ⥤ Bicat.{w, v, u}}

/-- The trifunctor with given transformations `χ` and `ι`, and the label `1` for the other cells. -/
def trifunctor (segal : IsSegal D) (obj : O → 𝒯.Obj)
    (hom : ∀ (s : LabelledSimplex O) {i j : Fin (s.len + 1)} (_ : i ≤ j),
      D.obj (op s) ⥤ᵖ 𝒯.Hom (obj (s.vert i)) (obj (s.vert j)))
    (hom_restrict : ∀ (s : LabelledSimplex O) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))
      {i j : Fin (m + 1)} (ij : i ≤ j),
      (restrict D s θ).comp (hom ⟨m, s.vert ∘ θ⟩ ij) = hom s (θ.monotone ij))
    (χ : ∀ (s : LabelledSimplex O) {i j k : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k),
      Bicategory.Equivalence (tensor (hom s ij) (hom s jk)) (hom s (ij.trans jk)))
    (χ_restrict : ∀ (s : LabelledSimplex O) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))
      {i j k : Fin (m + 1)} (ij : i ≤ j) (jk : j ≤ k) {τ τ' : D.obj (op s)} (g : τ ⟶ τ'),
      l.square (χ ⟨m, s.vert ∘ θ⟩ ij jk).hom ((restrict D s θ).map g) =
        l.square (χ s (θ.monotone ij) (θ.monotone jk)).hom g)
    (χ_assoc : ∀ (s : LabelledSimplex O) {i j k m : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k)
      (km : k ≤ m) {τ τ' : D.obj (op s)} (g : τ ⟶ τ'),
      l.square (χ s ij jk).hom g * l.square (χ s (ij.trans jk) km).hom g =
        l.square (χ s jk km).hom g * l.square (χ s ij (jk.trans km)).hom g)
    (ι : ∀ (s : LabelledSimplex O) (i : Fin (s.len + 1)),
      Bicategory.Equivalence (identity _ (obj (s.vert i))) (hom s (le_refl i)))
    (ι_restrict : ∀ (s : LabelledSimplex O) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))
      (i : Fin (m + 1)) {τ τ' : D.obj (op s)} (g : τ ⟶ τ'),
      l.square (ι ⟨m, s.vert ∘ θ⟩ i).hom ((restrict D s θ).map g) = l.square (ι s (θ i)).hom g)
    (ι_left : ∀ (s : LabelledSimplex O) {i j : Fin (s.len + 1)} (ij : i ≤ j)
      {τ τ' : D.obj (op s)} (g : τ ⟶ τ'),
      l.square (ι s i).hom g * l.square (χ s (le_refl i) ij).hom g = 1)
    (ι_right : ∀ (s : LabelledSimplex O) {i j : Fin (s.len + 1)} (ij : i ≤ j)
      {τ τ' : D.obj (op s)} (g : τ ⟶ τ'),
      l.square (ι s j).hom g * l.square (χ s ij (le_refl j)).hom g = 1) : Trifunctor D 𝒯 where
  segal := segal
  obj := obj
  hom := hom
  hom_restrict := hom_restrict
  χ := composites hom_restrict χ fun s _ θ _ _ _ ij jk => l.heq_of_naturality
    (tensor_restrict hom_restrict s θ ij jk) (hom_restrict s θ _) (χ_restrict s θ ij jk)
  χ_restrict := composites_restrict hom_restrict χ _
  ι := units hom_restrict ι fun s _ θ i => l.heq_of_naturality (comp_identity ..)
    (hom_restrict s θ _) (ι_restrict s θ i)
  ι_restrict := units_restrict hom_restrict ι _
  ω _ _ _ _ _ _ _ _ _ := l.isoOf _ _ 1
  ω_naturality s _ _ _ _ ij jk kl _ _ g := l.omega_naturality _ _ _ _ g _ _ (by
    rw [l.map_isoOf, l.map_isoOf, one_mul, mul_one]
    exact χ_assoc s ij jk kl g)
  ω_restrict _ _ _ _ _ _ _ _ _ _ _ := l.iso_heq (by rw [l.map_isoOf, l.map_isoOf])
  γ _ _ _ _ _ := l.isoOf _ _ 1
  γ_naturality s _ _ ij _ _ g := l.gamma_naturality _ _ g _ _ (by
    rw [l.map_isoOf, l.map_isoOf, mul_one]
    exact (ι_left s ij g).symm)
  γ_restrict _ _ _ _ _ _ _ := l.iso_heq (by rw [l.map_isoOf, l.map_isoOf])
  δ _ _ _ _ _ := l.isoOf _ _ 1
  δ_naturality s _ _ ij _ _ g := l.delta_naturality _ _ g _ _ (by
    rw [l.map_isoOf, l.map_isoOf, mul_one]
    exact (ι_right s ij g).symm)
  δ_restrict _ _ _ _ _ _ _ := l.iso_heq (by rw [l.map_isoOf, l.map_isoOf])
  hta1 := hta1_iff_forall.2 fun _ _ _ _ _ _ _ _ _ _ _ => l.hta1 (l.map_isoOf _ _ 1)
    (l.map_isoOf _ _ 1) (l.map_isoOf _ _ 1) (l.map_isoOf _ _ 1) (l.map_isoOf _ _ 1)
  hta2 := hta2_iff_forall.2 fun _ _ _ _ _ _ _ =>
    l.hta2 (l.map_isoOf _ _ 1) (l.map_isoOf _ _ 1) (l.map_isoOf _ _ 1)

end Trifunctors

end StatementNotions.Labelling
