import Canon.Lemmas.Supergeometry.Line.Concordance
import Canon.Lemmas.Supergeometry.Line.FermionIso

/-!
# Field theories with isomorphic twists

Field theories with isomorphic twists correspond to each other, and so do their concordance classes.
In particular, the twist of free fermions may be chosen at will.

## Main definitions

* `Supermanifold.LineTwist.Iso T T'`: the isomorphisms of two twists.
* `Supermanifold.FreeFermions.twistIso F F'`: two twists of free fermions of the same degree are
  isomorphic.
* `Supermanifold.LineFieldTheory.changeTwist θ`: the field theories with the other twist.
* `Supermanifold.LineTwist.Iso.classEquiv θ`: the concordance classes with the other twist.
-/

open TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold

open ModuleSheaf LineBordism.Over

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type u}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X] [SecondCountableTopology X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {G : Type*}
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless] {Y : Type u}
  [TopologicalSpace Y] [ChartedSpace G Y] [IsManifold J ∞ Y] [T2Space Y] [SecondCountableTopology Y]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] {G' : Type*}
  [TopologicalSpace G'] {K : ModelWithCorners ℝ F' G'} [K.Boundaryless] {Z : Type u}
  [TopologicalSpace Z] [ChartedSpace G' Z] [IsManifold K ∞ Z] [T2Space Z]
  [SecondCountableTopology Z] {T T' : LineTwist K Z} {𝕜 : Type} [RCLike 𝕜]

/-- An isomorphism of twists: isomorphisms of the families of all bordisms that commute with the
maps of bordisms, the units and the multiplications. -/
@[ext]
structure LineTwist.Iso (T T' : LineTwist K Z) where
  /-- The isomorphism at each bordism. -/
  hom : ∀ {S : Supermanifold.{u}} {A₀ A₁ : LineObject.Over K Z S} (B : LineBordism.Over A₀ A₁),
    Operator (T.obj B) (T'.obj B)
  /-- Its inverse. -/
  inv : ∀ {S : Supermanifold.{u}} {A₀ A₁ : LineObject.Over K Z S} (B : LineBordism.Over A₀ A₁),
    Operator (T'.obj B) (T.obj B)
  inv_hom : ∀ {S : Supermanifold.{u}} {A₀ A₁ : LineObject.Over K Z S} (B : LineBordism.Over A₀ A₁)
    U x, (inv B).app U ((hom B).app U x) = x
  hom_inv : ∀ {S : Supermanifold.{u}} {A₀ A₁ : LineObject.Over K Z S} (B : LineBordism.Over A₀ A₁)
    U x, (hom B).app U ((inv B).app U x) = x
  hom_map : ∀ {S' S : Supermanifold.{u}} {f : Hom S' S} {A₀' A₁' : LineObject.Over K Z S'}
    {A₀ A₁ : LineObject.Over K Z S} {B' : LineBordism.Over A₀' A₁'} {B : LineBordism.Over A₀ A₁}
    (φ : Map f B' B) U x, (hom B').app _ ((T.map φ).app U x) = (T'.map φ).app U ((hom B).app U x)
  hom_glue : ∀ {S : Supermanifold.{u}} {A₀ A₁ A₂ : LineObject.Over K Z S}
    {B₁ : LineBordism.Over A₀ A₁} {B₂ : LineBordism.Over A₁ A₂} {B : LineBordism.Over A₀ A₂}
    (g : Gluing B₁ B₂ B) U x y, (hom B).app U ((T.glue g).app U x y) =
      (T'.glue g).app U ((hom B₂).app U x) ((hom B₁).app U y)
  hom_one : ∀ {S : Supermanifold.{u}} (A : LineObject.Over K Z S),
    (hom (refl A)).app ⊤ (T.one A) = T'.one A
  hom_union : ∀ {S : Supermanifold.{u}} {A₀ A₁ C₀ C₁ D₀ D₁ : LineObject.Over K Z S}
    {B : LineBordism.Over A₀ A₁} {C : LineBordism.Over C₀ C₁} {D : LineBordism.Over D₀ D₁}
    (w : Union B C D) U x y, (hom D).app U ((T.union w).app U x y) =
      (T'.union w).app U ((hom B).app U x) ((hom C).app U y)

namespace LineTwist.Iso

/-- The identity of a twist. -/
def refl (T : LineTwist K Z) : T.Iso T where
  hom _ := .id _
  inv _ := .id _
  inv_hom _ _ _ := rfl
  hom_inv _ _ _ := rfl
  hom_map _ _ _ := rfl
  hom_glue _ _ _ _ := rfl
  hom_one _ := rfl
  hom_union _ _ _ _ := rfl

variable (θ : T.Iso T') {S : Supermanifold.{u}} {A₀ A₁ : LineObject.Over K Z S}

/-- The composite of two isomorphisms of twists. -/
def trans {T'' : LineTwist K Z} (θ' : T'.Iso T'') : T.Iso T'' where
  hom B := (θ'.hom B).comp (θ.hom B)
  inv B := (θ.inv B).comp (θ'.inv B)
  inv_hom B U x := (congrArg ((θ.inv B).app U) (θ'.inv_hom B U _)).trans (θ.inv_hom B U x)
  hom_inv B U x := (congrArg ((θ'.hom B).app U) (θ.hom_inv B U _)).trans (θ'.hom_inv B U x)
  hom_map φ U x := (congrArg ((θ'.hom _).app _) (θ.hom_map φ U x)).trans (θ'.hom_map φ U _)
  hom_glue g U x y :=
    (congrArg ((θ'.hom _).app U) (θ.hom_glue g U x y)).trans (θ'.hom_glue g U _ _)
  hom_one A := (congrArg ((θ'.hom _).app ⊤) (θ.hom_one A)).trans (θ'.hom_one A)
  hom_union w U x y :=
    (congrArg ((θ'.hom _).app U) (θ.hom_union w U x y)).trans (θ'.hom_union w U _ _)

theorem injective_hom (B : LineBordism.Over A₀ A₁) (U : Opens S.space) :
    Function.Injective ((θ.hom B).app U) :=
  Function.LeftInverse.injective (θ.inv_hom B U)

/-- The inverse of an isomorphism of twists. -/
def symm : T'.Iso T where
  hom := θ.inv
  inv := θ.hom
  inv_hom := θ.hom_inv
  hom_inv := θ.inv_hom
  hom_map φ U x := θ.injective_hom _ _ <| by rw [θ.hom_map, θ.hom_inv, θ.hom_inv]
  hom_glue g U x y := θ.injective_hom _ _ <| by rw [θ.hom_glue, θ.hom_inv, θ.hom_inv, θ.hom_inv]
  hom_one A := θ.injective_hom _ _ <| by rw [θ.hom_one, θ.hom_inv]
  hom_union w U x y := θ.injective_hom _ _ <| by rw [θ.hom_union, θ.hom_inv, θ.hom_inv, θ.hom_inv]

end LineTwist.Iso

/-- Two twists of free fermions of the same degree are isomorphic. -/
def FreeFermions.twistIso {n : ℤ} {T T' : LineTwist 𝓘(ℝ, PUnit.{1}) PUnit.{1}}
    (F : FreeFermions n T) (F' : FreeFermions n T') : T.Iso T' where
  hom := F.comparison F'
  inv := F'.comparison F
  inv_hom B _ := F.comparison_comparison F' B
  hom_inv B _ := F'.comparison_comparison F B
  hom_map φ _ := F.comparison_map F' φ
  hom_glue g _ := F.comparison_glue F' g
  hom_one := F.comparison_one F'
  hom_union w _ := F.comparison_union F' w

namespace LineFieldTheory

variable {g : C^∞⟮I, X; K, Z⟯}

/-- The field theory with the twist `T` that corresponds to one with an isomorphic twist. -/
def changeTwist (θ : T.Iso T') (Φ : LineFieldTheory T' I X g 𝕜) : LineFieldTheory T I X g 𝕜 where
  obj := Φ.obj
  scalars := Φ.scalars
  map := Φ.map
  map_scalars := Φ.map_scalars
  isPullback_map := Φ.isPullback_map
  map_id := Φ.map_id
  map_comp := Φ.map_comp
  map_flip := Φ.map_flip
  act B := (Φ.act B).precomp (θ.hom (B.push g)) (.id _)
  act_scalars B U _ := Φ.act_scalars B U _
  one_act A U e := (congrArg (fun x => (Φ.act _).app U x e) (((θ.hom _).natural le_top _).trans
    (congrArg _ (θ.hom_one (A.push g))))).trans (Φ.one_act A U e)
  glue_act k U x₂ x₁ e := (congrArg (fun x => (Φ.act _).app U x e)
    (θ.hom_glue (k.push g) U x₂ x₁)).trans (Φ.glue_act k U _ _ e)
  map_act φ φ₀ φ₁ h₀ h₁ U x e := (Φ.map_act φ φ₀ φ₁ h₀ h₁ U _ e).trans
    (congrArg (fun x => (Φ.act _).app _ x _) (θ.hom_map (φ.push g) U x).symm)
  union := Φ.union
  isTensor_union := Φ.isTensor_union
  union_comm := Φ.union_comm
  union_assoc := Φ.union_assoc
  map_union := Φ.map_union
  act_union w w₀ w₁ h₁ h₂ h₃ h₄ U x y e e' p q hy he :=
    (congrArg (fun x => (Φ.act _).app U x _) (θ.hom_union (w.push g) U x y)).trans
      (Φ.act_union w w₀ w₁ h₁ h₂ h₃ h₄ U _ _ e e' p q (((θ.hom _).map_parity U y).symm.trans
        ((congrArg _ hy).trans (map_zsmul _ _ _))) he)
  unit := Φ.unit
  isFreeOn_unit := Φ.isFreeOn_unit
  map_unit := Φ.map_unit
  unit_union := Φ.unit_union

/-- Isomorphic field theories remain isomorphic with the other twist. -/
def Iso.changeTwist {Φ Ψ : LineFieldTheory T' I X g 𝕜} (e : Iso Φ Ψ) (θ : T.Iso T') :
    Iso (Φ.changeTwist θ) (Ψ.changeTwist θ) where
  hom := e.hom
  hom_act B U _ := e.hom_act B U _
  hom_map := e.hom_map
  hom_union := e.hom_union
  hom_unit := e.hom_unit
  hom_scalars := e.hom_scalars
  hom_restrict := e.hom_restrict
  hom_parity := e.hom_parity

/-- A change of the twist followed by its inverse. -/
def changeTwistSymm (θ : T.Iso T') (Φ : LineFieldTheory T I X g 𝕜) :
    Iso ((Φ.changeTwist θ.symm).changeTwist θ) Φ where
  hom _ _ := .refl _ _
  hom_act B U x e := congrArg (fun x => (Φ.act B).app U x e) (θ.inv_hom (B.push g) U x)
  hom_map _ _ _ := rfl
  hom_union _ _ _ _ := rfl
  hom_unit _ _ := rfl
  hom_scalars _ _ _ _ := rfl
  hom_restrict _ _ _ _ _ := rfl
  hom_parity _ _ _ := rfl

section

variable {T : LineTwist 𝓘(ℝ, PUnit.{u + 1}) PUnit.{u + 1}}
  {Φ Ψ : LineFieldTheory T I X (𝕜 := 𝕜)}

/-- The slices of the constant field theory over the cylinder. -/
def Iso.slice (e : Φ.Iso Ψ) (t : ℝ) :
    Iso ((Φ.comap ⟨Prod.fst, contMDiff_fst⟩).comap (EuclideanFieldTheory.slice I X t)) Ψ where
  hom := e.hom
  hom_act := e.hom_act
  hom_map := e.hom_map
  hom_union := e.hom_union
  hom_unit := e.hom_unit
  hom_scalars := e.hom_scalars
  hom_restrict := e.hom_restrict
  hom_parity := e.hom_parity

theorem Iso.isConcordant (e : Φ.Iso Ψ) : Φ.IsConcordant Ψ :=
  ⟨Φ.comap ⟨Prod.fst, contMDiff_fst⟩, ⟨(Iso.refl Φ).slice 0⟩, ⟨e.slice 1⟩⟩

end

end LineFieldTheory

namespace LineTwist.Iso

open LineFieldTheory

variable {T T' : LineTwist 𝓘(ℝ, PUnit.{u + 1}) PUnit.{u + 1}} (θ : T.Iso T')

theorem isConcordant_changeTwist {Φ Ψ : LineFieldTheory T' I X (𝕜 := 𝕜)} (h : Φ.IsConcordant Ψ) :
    (Φ.changeTwist θ).IsConcordant (Ψ.changeTwist θ) :=
  let ⟨Θ, ⟨e₀⟩, ⟨e₁⟩⟩ := h
  ⟨Θ.changeTwist θ, ⟨e₀.changeTwist θ⟩, ⟨e₁.changeTwist θ⟩⟩

/-- The concordance classes of field theories with isomorphic twists. -/
def classEquiv : Quot (IsConcordant (T := T') (I := I) (X := X) (𝕜 := 𝕜)) ≃
    Quot (IsConcordant (T := T) (I := I) (X := X) (𝕜 := 𝕜)) where
  toFun := Quot.map (changeTwist θ) fun _ _ => θ.isConcordant_changeTwist
  invFun := Quot.map (changeTwist θ.symm) fun _ _ => θ.symm.isConcordant_changeTwist
  left_inv := Quot.ind fun Φ => Quot.sound (changeTwistSymm θ.symm Φ).isConcordant
  right_inv := Quot.ind fun Φ => Quot.sound (changeTwistSymm θ Φ).isConcordant

/-- The bijection of concordance classes is natural in smooth maps. -/
theorem classEquiv_pullback (Φ : LineFieldTheory T' I X (𝕜 := 𝕜)) (g : C^∞⟮J, Y; I, X⟯) :
    θ.classEquiv (Quot.mk _ (Φ.comap g)) = Quot.mk _ ((Φ.changeTwist θ).comap g) :=
  rfl

end LineTwist.Iso

end Supermanifold

end
