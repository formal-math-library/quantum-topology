import Canon.CategoryTheory.Monoidal.AlgebraObject
import Canon.Lemmas.ComplementaryLemmas.NerveMonoidal.Pentagon
import Canon.Lemmas.SSet.HomotopyNaturality

/-!
# A commutative group acts on the point

A commutative group `Γ`, as a discrete monoidal category, acts trivially on the point.  An element
of `Γ` moves across the functor `pt × pt → BΓ` as itself.

The identity and the constant functor of `BΓ` agree on the vertex, and they are equivalent only if
`Γ` is trivial.
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet InfinityCat
open AdditionalLemmas

namespace RefinedNotions.SimpleTensors

/-- A set as a discrete simplicial set. -/
abbrev discrete (S : Type) : SSet.{0} := (Functor.const _).obj S

/-- The constant homotopy between equal maps. -/
def constHomotopy {X Y : SSet.{0}} {f g : X ⟶ Y} (h : f = g) : Homotopy f g where
  h := fst _ _ ≫ f
  h₀ := by simp
  h₁ := by simp [h]
  rel := by
    ext n ⟨⟨x, hx⟩, _⟩
    exact hx.elim

/-- The constant homotopy has invertible components. -/
theorem componentwiseInvertible_constHomotopy {X Y : SSet.{0}} {f g : X ⟶ Y} (h : f = g) :
    (constHomotopy h).ComponentwiseInvertible := fun x => by
  have e : ((constHomotopy h).component x).edge = Y.σ 0 (f.app _ x) :=
    AdditionalLemmas.edge_component_of_const _ rfl x
  subst h
  obtain h : (constHomotopy rfl).component x = Edge.id (f.app _ x) := Edge.ext e
  exact h ▸ ⟨.invStructId _⟩

variable (Γ : Type) [CommGroup Γ]

/-- The multiplication of a commutative group as a monoidal structure on the discrete simplicial
set. -/
def multiplication : MonoidalData (discrete Γ) where
  tensor := { app _ := ↾fun p : Γ × Γ => p.1 * p.2 }
  unit := (1 : Γ)
  associator := constHomotopy (by ext n ⟨a, b, c⟩; exact mul_assoc (G := Γ) a b c)
  leftUnitor := constHomotopy (by ext n a; exact one_mul (M := Γ) a)
  rightUnitor := constHomotopy (by ext n a; exact mul_one (M := Γ) a)
  invertible := ⟨componentwiseInvertible_constHomotopy _, componentwiseInvertible_constHomotopy _,
    componentwiseInvertible_constHomotopy _⟩

/-- It is symmetric. -/
def symmetry : (multiplication Γ).SymmetricData where
  braiding := constHomotopy (by ext n ⟨a, b⟩; exact mul_comm (G := Γ) b a)
  invertible := componentwiseInvertible_constHomotopy _
  laws :=
    { hexagon := fun {K} a b c => by
        let P : K ⊗ Δ[2] ⟶ discrete Γ :=
          fst K Δ[2] ≫ lift a (lift b c ≫ (multiplication Γ).tensor) ≫ (multiplication Γ).tensor
        refine ⟨P, P, P, P, ?_, rfl, rfl, ?_, ?_, ?_, rfl, ?_, rfl⟩ <;> ext n ⟨k, s⟩
        · exact (mul_assoc (G := Γ) _ _ _).symm
        · exact mul_comm (G := Γ) _ _
        · exact (mul_assoc (G := Γ) _ _ _).symm
        · exact (mul_left_comm (G := Γ) _ _ _).trans (mul_assoc (G := Γ) _ _ _).symm
        · exact mul_left_comm (G := Γ) _ _ _
      symmetry := fun {K} a b => by
        refine ⟨fst K Δ[2] ≫ lift a b ≫ (multiplication Γ).tensor, rfl, ?_, rfl⟩
        ext n ⟨k, s⟩
        exact mul_comm (G := Γ) _ _ }

/-- The point. -/
abbrev point : SSet.{0} := discrete PUnit

/-- The group acts trivially on the point. -/
def trivialAction : (multiplication Γ).LeftAction point where
  act := { app _ := ↾fun _ => PUnit.unit }
  associator := constHomotopy rfl
  unitor := constHomotopy rfl
  invertible := ⟨componentwiseInvertible_constHomotopy _, componentwiseInvertible_constHomotopy _⟩
  coherent := AdditionalLemmas.isCoherent_of_const rfl rfl rfl rfl

/-- The vertex of the classifying space. -/
abbrev base : (nerve (SingleObj Γ)) _⦋0⦌ := nerveEquiv.symm (SingleObj.star Γ)

/-- The functor on pairs whose value is the object of `BΓ`. -/
abbrev pair : point ⊗ point ⟶ nerve (SingleObj Γ) := const (base Γ)

variable {D : Type} [SmallCategory D]

/-- The nerve of a constant functor is constant. -/
theorem nerveMap_const {J : Type} [SmallCategory J] (x : D) :
    nerveMap ((Functor.const J).obj x) = const (nerveEquiv.symm x) := rfl

/-- The elements of the group as objects of a discrete category. -/
def elements : discrete Γ ⟶ nerve (Discrete Γ) where
  app _ := ↾fun g => (Functor.const _).obj ⟨g⟩

/-- The elements of the group as automorphisms of the object of `BΓ`. -/
def automorphisms : (Functor.const (Discrete Γ)).obj (SingleObj.star Γ) ⟶
    (Functor.const (Discrete Γ)).obj (SingleObj.star Γ) :=
  Discrete.natTrans fun g => (g.as : Γ)

section Loop

open ComplementaryLemmas.NerveMonoidal

variable {K X : SSet.{0}} {x : D} {f g h : K _⦋0⦌ → (x ⟶ x)} {r s t : K ⊗ Δ[1] ⟶ nerve D}

/-- The map `r` is a family of endomorphisms `f` of the object `x`. -/
structure IsLoop (x : D) (f : K _⦋0⦌ → (x ⟶ x)) (r : K ⊗ Δ[1] ⟶ nerve D) : Prop where
  source : ι₀ ≫ r = const (nerveEquiv.symm x)
  target : ι₁ ≫ r = const (nerveEquiv.symm x)
  component (k : K _⦋0⦌) : componentAt r k = ComposableArrows.mk₁ (f k)

/-- The constant family. -/
theorem isLoop_const : IsLoop x (fun _ : K _⦋0⦌ => 𝟙 x) (const (nerveEquiv.symm x)) where
  source := comp_const _ _
  target := comp_const _ _
  component _ := (AdditionalLemmas.const_app_one _ _).trans (congrArg Edge.edge (nerve.edgeMk_id x)).symm

/-- Families of endomorphisms compose as endomorphisms do. -/
theorem IsLoop.isComposite (hr : IsLoop x f r) (hs : IsLoop x g s) (ht : IsLoop x h t)
    (e : ∀ k, f k ≫ g k = h k) : IsCompositeTransformation r s t :=
  isComposite_of_components (hr.target.trans hs.source.symm) (ht.source.trans hr.source.symm)
    (ht.target.trans hs.target.symm) fun k =>
      ⟨x, x, x, f k, g k, hr.component k, hs.component k, e k ▸ ht.component k⟩

/-- The composite of two families of endomorphisms. -/
theorem IsLoop.comp_eq (hr : IsLoop x f r) (hs : IsLoop x g s) (ht : IsLoop x h t)
    (e : IsCompositeTransformation r s t) (k : K _⦋0⦌) : f k ≫ g k = h k := by
  have H := (componentAt_of_isComposite e (hr.component k) (hs.component k)).symm.trans
    (ht.component k)
  have H' : nerve.edgeMk (f k ≫ g k) = nerve.edgeMk (h k) := Edge.ext H
  exact (nerve.homEquiv_edgeMk _).symm.trans
    ((congrArg nerve.homEquiv H').trans (nerve.homEquiv_edgeMk _))

/-- A homotopy from a constant map to itself is a family of endomorphisms. -/
theorem isLoop_homotopy {a b : X ⟶ nerve D} (ha : a = const (nerveEquiv.symm x))
    (hb : b = const (nerveEquiv.symm x)) (H : Homotopy a b) (φ : X _⦋0⦌ → (x ⟶ x))
    (hφ : ∀ y, (H.component y).edge = ComposableArrows.mk₁ (φ y)) (p : K ⟶ X) :
    IsLoop x (fun k => φ (p.app _ k)) (p ▷ Δ[1] ≫ H.h) where
  source := by
    rw [ι₀_comp_assoc, H.h₀, ha]
    exact comp_const _ _
  target := by
    rw [ι₁_comp_assoc, H.h₁, hb]
    exact comp_const _ _
  component k := (componentAt_whisker H p rfl).trans (hφ _)

end Loop

/-- An element of the group moves across `pair` as itself. -/
def moveAcross : Homotopy
    ((α_ (discrete Γ) point point).inv ≫ (trivialAction Γ).act ▷ point ≫ pair Γ)
    (lift (snd (discrete Γ) (point ⊗ point) ≫ fst point point)
      (lift (fst (discrete Γ) (point ⊗ point))
        (snd (discrete Γ) (point ⊗ point) ≫ snd point point) ≫ (trivialAction Γ).act) ≫ pair Γ) :=
  AdditionalLemmas.NerveAction.homotopyOn (fst _ _ ≫ elements Γ) (automorphisms Γ) rfl rfl

variable {Γ} in
/-- A family of elements of the group is a family of automorphisms. -/
theorem isLoop_moveAcross {K : SSet.{0}} (v : K ⟶ discrete Γ) (e : K ⟶ point ⊗ point) :
    IsLoop (SingleObj.star Γ) (fun k => (v.app _ k : Γ)) (lift v e ▷ Δ[1] ≫ (moveAcross Γ).h) :=
  isLoop_homotopy (comp_const _ _) (comp_const _ _) (moveAcross Γ) (fun y => (y.1 : Γ))
    (fun y => AdditionalLemmas.NerveAction.edge_component_homotopyOn _ (automorphisms Γ) rfl rfl y)
      (lift v e)

/-- A family of pairs gives the identity. -/
theorem isLoop_pair {K : SSet.{0}} (f : K ⊗ Δ[1] ⟶ point ⊗ point) :
    IsLoop (SingleObj.star Γ) (fun _ : K _⦋0⦌ => 𝟙 _) (f ≫ pair Γ) := by
  have h : f ≫ pair Γ = const (nerveEquiv.symm (SingleObj.star Γ)) := comp_const _ _
  exact h ▸ isLoop_const

/-- The identity and the constant functor of `BΓ` agree on the vertex. -/
theorem pair_comp_id : pair Γ ≫ 𝟙 (nerve (SingleObj Γ)) = pair Γ ≫ const (base Γ) :=
  (Category.comp_id _).trans (comp_const _ _).symm

/-- They are not equivalent: the group would be trivial. -/
theorem isEmpty_homotopy_const [Nontrivial Γ] :
    IsEmpty (Homotopy (𝟙 (nerve (SingleObj Γ))) (const (base Γ))) := ⟨fun H => by
  obtain ⟨g, hg⟩ := exists_ne (1 : Γ)
  let e : Edge (base Γ) (base Γ) := nerve.edgeMk (x := SingleObj.star Γ) (y := SingleObj.star Γ)
    (show Γ from g)
  have h : element (H.component (base Γ)) * element (e.map (𝟙 _)) =
      element (e.map (const (base Γ))) * element (H.component (base Γ)) := homEquiv_naturality H e
  have h₁ : element (e.map (𝟙 _)) = g :=
    (element_eq_of_edge (e' := e) rfl).trans (nerve.homEquiv_edgeMk _)
  have h₂ : element (e.map (const (base Γ))) = (1 : Γ) :=
    (element_eq_of_edge (e' := Edge.id (base Γ)) (const_app_one _ _)).trans (nerve.homEquiv_id _)
  rw [h₁, h₂, mul_comm] at h
  exact hg (mul_right_cancel h)⟩

variable {Γ} in
/-- A functor from the point to `BΓ` is the vertex. -/
theorem eq_const (f : point ⟶ nerve (SingleObj Γ)) : f = const (base Γ) := by
  ext n x
  rw [const_app, ← Subsingleton.elim (f.app (op ⦋0⦌) PUnit.unit) (base Γ)]
  exact ConcreteCategory.congr_hom (f.naturality (n.unop.const ⦋0⦌ 0).op) PUnit.unit

variable {Γ} in
/-- A transformation between functors from the point to `BΓ` is an element of the group. -/
theorem exists_isLoop (r : point ⊗ Δ[1] ⟶ nerve (SingleObj Γ)) :
    ∃ g : Γ, IsLoop (SingleObj.star Γ) (fun _ => g) r := by
  obtain ⟨x, y, g, hg⟩ := ComposableArrows.mk₁_surjective
    (ComplementaryLemmas.NerveMonoidal.componentAt r PUnit.unit)
  exact ⟨g, eq_const _, eq_const _, fun _ => hg⟩

section Functors

open ComplementaryLemmas.NerveMonoidal

variable {Γ}

/-- A functor takes a family of endomorphisms to one. -/
theorem IsLoop.map {D' : Type} [SmallCategory D'] {K : SSet.{0}} {x : D} {f : K _⦋0⦌ → (x ⟶ x)}
    {r : K ⊗ Δ[1] ⟶ nerve D} (h : IsLoop x f r) (F : D ⥤ D') :
    IsLoop (F.obj x) (fun k => F.map (f k)) (r ≫ nerveMap F) := by
  have e : (const (nerveEquiv.symm x) : K ⟶ nerve D) ≫ nerveMap F =
      const (nerveEquiv.symm (F.obj x)) :=
    (const_comp _ _).trans (congrArg const (ComposableArrows.ext₀ rfl))
  exact
    { source := (congrArg (· ≫ nerveMap F) h.source).trans e
      target := (congrArg (· ≫ nerveMap F) h.target).trans e
      component := fun k => (congrArg ((nerveMap F).app _) (h.component k)).trans
        (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm) }

/-- A functor on the only pair is constant. -/
theorem exists_eq_const (G : point ⊗ point ⟶ nerve D) :
    ∃ x : D, G = const (nerveEquiv.symm x) := by
  obtain ⟨x, hx⟩ := nerveEquiv.symm.surjective
    (show (nerve D) _⦋0⦌ from G.app (op ⦋0⦌) (⟨⟩, ⟨⟩))
  refine ⟨x, ?_⟩
  rw [hx]
  ext n ⟨⟨⟩, ⟨⟩⟩
  have h := G.naturality (n.unop.const ⦋0⦌ 0).op
  exact ConcreteCategory.congr_hom h ((⟨⟩, ⟨⟩) : PUnit × PUnit)

/-- The functor on `BΓ` given by a homomorphism from the group. -/
def ofHom {x : D} (φ : Γ → (x ⟶ x)) (h₁ : φ 1 = 𝟙 x) (h₂ : ∀ g h, φ (g * h) = φ g ≫ φ h) :
    SingleObj Γ ⥤ D where
  obj _ := x
  map g := φ g
  map_id _ := h₁
  map_comp f g := (congrArg φ (mul_comm (G := Γ) g f)).trans (h₂ f g)

/-- An equality of functors on the only pair gives the identity. -/
theorem isLoop_constHomotopy {x : D} {G : point ⊗ point ⟶ nerve D}
    (e : G = const (nerveEquiv.symm x)) {K : SSet.{0}} (f : K ⟶ point ⊗ point) :
    IsLoop x (fun _ : K _⦋0⦌ => 𝟙 x) (f ▷ Δ[1] ≫ (constHomotopy e).h) := by
  subst e
  have h : (f ▷ Δ[1] ≫ fst _ _) ≫ (const (nerveEquiv.symm x) : point ⊗ point ⟶ nerve D) =
    const (nerveEquiv.symm x) := comp_const _ _
  exact h ▸ isLoop_const

/-- A morphism that is an invertible edge is an isomorphism. -/
theorem isIso_of_invStruct {x y : D} {f : x ⟶ y} (I : (nerve.edgeMk f).InvStruct) : IsIso f := by
  obtain ⟨g, hg⟩ := nerve.edgeMk_surjective I.inv
  have h₁ := nerve.homEquiv_comp I.homInvId
  have h₂ := nerve.homEquiv_comp I.invHomId
  rw [← hg, nerve.homEquiv_edgeMk, nerve.homEquiv_edgeMk] at h₁ h₂
  exact ⟨g, h₁.trans (nerve.homEquiv_id _), h₂.trans (nerve.homEquiv_id _)⟩

/-- An equivalence of functors on the only pair is an isomorphism of their values. -/
theorem exists_iso {G G' : point ⊗ point ⟶ nerve D} {x y : D}
    (hG : G = const (nerveEquiv.symm x)) (hG' : G' = const (nerveEquiv.symm y)) (θ : Homotopy G G')
    (hθ : θ.ComponentwiseInvertible) :
    ∃ a : x ≅ y, ∀ p, (θ.component p).edge = ComposableArrows.mk₁ a.hom := by
  subst hG hG'
  obtain ⟨a, ha⟩ := nerve.edgeMk_surjective (x := x) (y := y) (θ.component (⟨⟩, ⟨⟩))
  have : IsIso a := isIso_of_invStruct (ha ▸ (hθ (⟨⟩, ⟨⟩)).some)
  exact ⟨asIso a, fun p => congrArg Edge.edge ha.symm⟩

end Functors

/-- The functor `pt × pt → pt`. -/
abbrev toPoint : point ⊗ point ⟶ point := fst point point

end RefinedNotions.SimpleTensors

end
