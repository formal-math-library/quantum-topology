/-
Equivalences of homomorphisms into the Morita bicategory given by isomorphisms of algebras.
-/
import Canon.Lemmas.Morita.Based
import Canon.CategoryTheory.Bicategory.Transformation

/-!
# Transport along isomorphisms of algebras

Let `F`, `G` be homomorphisms of bicategories into the Morita bicategory. An isomorphism of
algebras `e x : F x ≃ G x` for every object `x` and a bijection `φ f : F f ≃ G f`, linear along
them, for every 1-cell `f`, natural in 2-cells and compatible with the unit and composition
constraints, give an adjoint equivalence `F ≌ G` whose components are the companions of the
isomorphisms and whose naturality squares are `m ⊗ 1 ↦ 1 ⊗ φ m`.

## Main definitions

* `Morita.Alg2.TransportMaps F G`: the isomorphisms of algebras and the bijections `(e, φ)`.
* `Morita.Alg2.IsTransport`: the conditions on these data.
* `Morita.Alg2.transportTrans`: the transformation they give.
* `Morita.Alg2.transportEquivalence`: the adjoint equivalence they give.
-/

universe w v u' u

open CategoryTheory Bicategory MulOpposite
open scoped Pseudofunctor.StrongTrans

namespace Morita

namespace Alg2

open Bimodule
open Based (base)

variable {k : Type u} [CommRing k] {X : Type u'} [Bicategory.{w, v} X]
  {F G : X ⥤ᵖ Alg2.{u} k}

variable (F G) in
/-- An isomorphism of algebras `F x ≃ G x` at each object and a linear bijection `F f ≃ G f` at
each 1-cell. -/
def TransportMaps :=
  (∀ x, (F.obj x).carrier ≃ₐ[k] (G.obj x).carrier) ×
    (∀ {x y : X} (f : x ⟶ y), (F.map f).carrier ≃ₗ[k] (G.map f).carrier)

/-- The bijections `t.2 f : F f ≃ G f` are linear along the isomorphisms of algebras `t.1`,
natural in 2-cells and compatible with the unit and composition constraints of `F` and `G`. -/
def IsTransport (t : TransportMaps F G) : Prop :=
  (∀ {x y : X} (f : x ⟶ y), IsHom (F.map f).str
      ((G.map f).str.restrict (t.1 x).toAlgHom (AlgHom.op (t.1 y).toAlgHom)) (t.2 f).toLinearMap) ∧
    (∀ {x y : X} {f g : x ⟶ y} (η : f ⟶ g) m, t.2 g (F.map₂ η m) = G.map₂ η (t.2 f m)) ∧
    (∀ x a, t.2 (𝟙 x) ((F.mapId x).inv a) = (G.mapId x).inv (t.1 x a)) ∧
    ∀ {x y z : X} (f : x ⟶ y) (g : y ⟶ z) m n,
      t.2 (f ≫ g) ((F.mapComp f g).inv (tmul (F.map f).str (F.map g).str m n)) =
        (G.mapComp f g).inv (tmul (G.map f).str (G.map g).str (t.2 f m) (t.2 g n))

variable {t : TransportMaps F G}

/-- The inverse isomorphisms and bijections satisfy the same conditions. -/
theorem IsTransport.symm (h : IsTransport t) :
    IsTransport ((fun x => (t.1 x).symm, fun f => (t.2 f).symm) : TransportMaps G F) := by
  obtain ⟨hs, hn, hi, hc⟩ := h
  refine ⟨fun {x y} f => ⟨fun a m => ?_, fun b m => ?_⟩, fun {x y f g} η m => ?_,
    fun x a => ?_, fun f g m n => ?_⟩
  · apply (t.2 f).injective
    show t.2 f ((t.2 f).symm ((G.map f).str.lsmul a m)) =
      t.2 f ((F.map f).str.lsmul ((t.1 x).symm a) ((t.2 f).symm m))
    rw [square_lsmul (hs f), LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      AlgEquiv.apply_symm_apply]
  · apply (t.2 f).injective
    show t.2 f ((t.2 f).symm ((G.map f).str.rsmul b m)) =
      t.2 f ((F.map f).str.rsmul (op ((t.1 y).symm b.unop)) ((t.2 f).symm m))
    rw [square_rsmul (hs f), LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      AlgEquiv.apply_symm_apply, op_unop]
  · apply (t.2 g).injective
    rw [hn, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  · apply (t.2 (𝟙 x)).injective
    rw [hi, LinearEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
  · apply (t.2 (f ≫ g)).injective
    rw [hc, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]

/-- Two 2-cells out of `F f ≫ companion` that agree at the elements `m ⊗ 1` are equal. -/
theorem ext_square {A B C : Alg2.{u} k} {M : A ⟶ B} {c : B.carrier ≃ₐ[k] C.carrier} {R : A ⟶ C}
    {η θ : M ≫ companion c ⟶ R}
    (h : ∀ m : M.carrier, η (tmul M.str (companion c).str m (1 : B.carrier)) =
      θ (tmul M.str (companion c).str m (1 : B.carrier))) : η = θ := by
  refine hom₂_ext₂ fun m (y : B.carrier) => ?_
  have hy : tmul M.str (companion c).str m y =
      tmul M.str (companion c).str (M.str.rsmul (op y) m) (1 : B.carrier) :=
    ((congrArg (tmul M.str (companion c).str m) (mul_one y).symm).trans
      (tmul_rsmul (s := M.str) (t := (companion c).str) y m (1 : B.carrier)).symm)
  rw [hy]
  exact h _

/-- Two 2-cells out of `(M ≫ N) ≫ companion` that agree at the elements `(m ⊗ n) ⊗ 1` are
equal. -/
theorem ext_square₂ {A B B' C : Alg2.{u} k} {M : A ⟶ B} {N : B ⟶ B'}
    {c : B'.carrier ≃ₐ[k] C.carrier} {R : A ⟶ C} {η θ : (M ≫ N) ≫ companion c ⟶ R}
    (h : ∀ m n, η (tmul (M ≫ N).str (companion c).str (tmul M.str N.str m n) (1 : B'.carrier)) =
      θ (tmul (M ≫ N).str (companion c).str (tmul M.str N.str m n) (1 : B'.carrier))) :
    η = θ := by
  refine hom₂_ext₃ fun m n (y : B'.carrier) => ?_
  have hy : tmul (M ≫ N).str (companion c).str (tmul M.str N.str m n) y =
      tmul (M ≫ N).str (companion c).str (tmul M.str N.str m (N.str.rsmul (op y) n))
        (1 : B'.carrier) :=
    ((congrArg (tmul (M ≫ N).str (companion c).str (tmul M.str N.str m n)) (mul_one y).symm).trans
      (tmul_rsmul (s := (M ≫ N).str) (t := (companion c).str) y (tmul M.str N.str m n)
        (1 : B'.carrier)).symm)
  rw [hy]
  exact h _ _

variable (h : IsTransport t)

/-- The squares of a transport are natural in 2-cells. -/
theorem transport_naturality {x y : X} {f g : x ⟶ y} (η : f ⟶ g) :
    F.map₂ η ▷ companion (t.1 y) ≫ (squareIso (h.1 g)).hom =
      (squareIso (h.1 f)).hom ≫ companion (t.1 x) ◁ G.map₂ η := by
  refine ext_square fun m => ?_
  let : Based (F.map f) := ⟨m⟩
  let : Based (F.map g) := ⟨F.map₂ η m⟩
  let : Based (G.map f) := ⟨t.2 f m⟩
  let : Based (G.map g) := ⟨G.map₂ η (t.2 f m)⟩
  have : Preserves (F.map₂ η) := ⟨rfl⟩
  have : Preserves (G.map₂ η) := ⟨rfl⟩
  have : Preserves (squareIso (h.1 f)).hom := Preserves.squareIso _ rfl
  have : Preserves (squareIso (h.1 g)).hom := Preserves.squareIso _ (h.2.1 η m)
  exact (Preserves.map_base (η := F.map₂ η ▷ companion (t.1 y) ≫ (squareIso (h.1 g)).hom)).trans
    (Preserves.map_base (η := (squareIso (h.1 f)).hom ≫ companion (t.1 x) ◁ G.map₂ η)).symm

/-- The squares of a transport are compatible with the unit constraints. -/
theorem transport_naturality_id (x : X) :
    (squareIso (h.1 (𝟙 x))).hom ≫ companion (t.1 x) ◁ (G.mapId x).hom =
      (F.mapId x).hom ▷ companion (t.1 x) ≫ (λ_ (companion (t.1 x))).hom ≫
        (ρ_ (companion (t.1 x))).inv := by
  let : Based (F.map (𝟙 x)) := ⟨(F.mapId x).inv (base : (𝟙 (F.obj x) : _ ⟶ _).carrier)⟩
  let : Based (G.map (𝟙 x)) := ⟨(G.mapId x).inv (base : (𝟙 (G.obj x) : _ ⟶ _).carrier)⟩
  have : Cyclic (F.map (𝟙 x)) := Cyclic.of_iso (F.mapId x)
  have : Preserves (F.mapId x).hom := ⟨inv_hom_apply _ _⟩
  have : Preserves (G.mapId x).hom := ⟨inv_hom_apply _ _⟩
  have : Preserves (squareIso (h.1 (𝟙 x))).hom :=
    Preserves.squareIso _ ((h.2.2.1 x (1 : (F.obj x).carrier)).trans (congrArg (G.mapId x).inv (map_one (t.1 x))))
  exact eq_of_preserves _ _

/-- The squares of a transport are compatible with the composition constraints. -/
theorem transport_naturality_comp {x y z : X} (f : x ⟶ y) (g : y ⟶ z) :
    (squareIso (h.1 (f ≫ g))).hom ≫ companion (t.1 x) ◁ (G.mapComp f g).hom =
      (F.mapComp f g).hom ▷ companion (t.1 z) ≫ (α_ _ _ _).hom ≫
        F.map f ◁ (squareIso (h.1 g)).hom ≫ (α_ _ _ _).inv ≫
          (squareIso (h.1 f)).hom ▷ G.map g ≫ (α_ _ _ _).hom := by
  refine (cancel_epi ((F.mapComp f g).inv ▷ companion (t.1 z))).1 (ext_square₂ fun m n => ?_)
  let : Based (F.map f) := ⟨m⟩
  let : Based (F.map g) := ⟨n⟩
  let : Based (F.map (f ≫ g)) := ⟨(F.mapComp f g).inv (base : (F.map f ≫ F.map g).carrier)⟩
  let : Based (G.map f) := ⟨t.2 f m⟩
  let : Based (G.map g) := ⟨t.2 g n⟩
  let : Based (G.map (f ≫ g)) := ⟨(G.mapComp f g).inv (base : (G.map f ≫ G.map g).carrier)⟩
  have : Preserves (F.mapComp f g).hom := ⟨inv_hom_apply _ _⟩
  have : Preserves (G.mapComp f g).hom := ⟨inv_hom_apply _ _⟩
  have : Preserves (squareIso (h.1 f)).hom := Preserves.squareIso _ rfl
  have : Preserves (squareIso (h.1 g)).hom := Preserves.squareIso _ rfl
  have : Preserves (squareIso (h.1 (f ≫ g))).hom := Preserves.squareIso _ (h.2.2.2 f g m n)
  exact (Preserves.map_base (η := (F.mapComp f g).inv ▷ companion (t.1 z) ≫
      (squareIso (h.1 (f ≫ g))).hom ≫ companion (t.1 x) ◁ (G.mapComp f g).hom)).trans
    (Preserves.map_base (η := (F.mapComp f g).inv ▷ companion (t.1 z) ≫
      (F.mapComp f g).hom ▷ companion (t.1 z) ≫ (α_ _ _ _).hom ≫
        F.map f ◁ (squareIso (h.1 g)).hom ≫ (α_ _ _ _).inv ≫
          (squareIso (h.1 f)).hom ▷ G.map g ≫ (α_ _ _ _).hom)).symm

variable (t) in
/-- The transformation whose components are the companions of the isomorphisms and whose
naturality squares are those of the bijections. -/
def transportTrans : F ⟶ G where
  app x := companion (t.1 x)
  naturality f := squareIso (h.1 f)
  naturality_naturality η := transport_naturality h η
  naturality_id x := transport_naturality_id h x
  naturality_comp f g := transport_naturality_comp h f g

omit h in
/-- The isomorphism `𝟙 ≅ companion e ≫ companion e⁻¹`, `1 ↦ 1 ⊗ 1`. -/
def transportUnit {A B : Alg2.{u} k} (c : A.carrier ≃ₐ[k] B.carrier) :
    𝟙 A ≅ companion c ≫ companion c.symm :=
  (Marking.id A).cell ((Marking.refl c).comp (Marking.refl c.symm))
    (LinearMap.ext fun a => (c.symm_apply_apply a).symm)

omit h in
/-- The isomorphism `companion e⁻¹ ≫ companion e ≅ 𝟙`, `1 ⊗ 1 ↦ 1`. -/
def transportCounit {A B : Alg2.{u} k} (c : A.carrier ≃ₐ[k] B.carrier) :
    companion c.symm ≫ companion c ≅ 𝟙 B :=
  ((Marking.refl c.symm).comp (Marking.refl c)).cell (Marking.id B)
    (LinearMap.ext fun b => c.apply_symm_apply b)

omit h in
instance Preserves.transportUnit {A B : Alg2.{u} k} (c : A.carrier ≃ₐ[k] B.carrier) :
    Preserves (Alg2.transportUnit c).hom := by
  unfold Alg2.transportUnit
  infer_instance

omit h in
instance Preserves.transportCounit {A B : Alg2.{u} k} (c : A.carrier ≃ₐ[k] B.carrier) :
    Preserves (Alg2.transportCounit c).hom := by
  unfold Alg2.transportCounit
  infer_instance

/-- The unit of the equivalence at an object, `1 ↦ 1 ⊗ 1`, is natural. -/
theorem transport_unit_natural {x y : X} (f : x ⟶ y) :
    F.map f ◁ (transportUnit (t.1 y)).hom ≫ ((transportTrans t h ≫ transportTrans ((fun x => (t.1 x).symm, fun f => (t.2 f).symm) : TransportMaps G F) h.symm).naturality f).hom =
      ((𝟙 F : F ⟶ F).naturality f).hom ≫ (transportUnit (t.1 x)).hom ▷ F.map f := by
  refine hom₂_ext₂ fun m (b : (F.obj y).carrier) => ?_
  have hb : tmul (F.map f).str (𝟙 (F.obj y) : F.obj y ⟶ F.obj y).str m b =
      tmul (F.map f).str (𝟙 (F.obj y) : F.obj y ⟶ F.obj y).str
        ((F.map f).str.rsmul (op b) m) (1 : (F.obj y).carrier) :=
    ((congrArg _ (mul_one b).symm).trans (tmul_rsmul (s := (F.map f).str)
      (t := (𝟙 (F.obj y) : F.obj y ⟶ F.obj y).str) b m (1 : (F.obj y).carrier)).symm)
  refine (congrArg _ hb).trans (Eq.trans ?_ (congrArg _ hb).symm)
  let : Based (F.map f) := ⟨(F.map f).str.rsmul (op b) m⟩
  let : Based (G.map f) := ⟨t.2 f base⟩
  have : Preserves (squareIso (h.1 f)).hom := Preserves.squareIso _ rfl
  have : Preserves (squareIso (h.symm.1 f)).hom :=
    Preserves.squareIso _ ((t.2 f).symm_apply_apply _)
  refine (Preserves.map_base (η := F.map f ◁ (transportUnit (t.1 y)).hom ≫
      (α_ _ _ _).inv ≫ (squareIso (h.1 f)).hom ▷ _ ≫ (α_ _ _ _).hom ≫
        companion (t.1 x) ◁ (squareIso (h.symm.1 f)).hom ≫ (α_ _ _ _).inv)).trans
    (Preserves.map_base (η := ((ρ_ (F.map f)).hom ≫ (λ_ (F.map f)).inv) ≫
      (transportUnit (t.1 x)).hom ▷ F.map f)).symm

/-- The counit of the equivalence at an object, `1 ⊗ 1 ↦ 1`, is natural. -/
theorem transport_counit_natural {x y : X} (f : x ⟶ y) :
    G.map f ◁ (transportCounit (t.1 y)).hom ≫ ((𝟙 G : G ⟶ G).naturality f).hom =
      ((transportTrans ((fun x => (t.1 x).symm, fun f => (t.2 f).symm) : TransportMaps G F) h.symm ≫ transportTrans t h).naturality f).hom ≫ (transportCounit (t.1 x)).hom ▷ G.map f := by
  refine hom₂_ext₂ fun m p => ?_
  obtain ⟨b, rfl⟩ := Cyclic.exists_lsmul
    (f := companion (t.1 y).symm ≫ companion (t.1 y)) p
  refine (congrArg _ (tmul_rsmul b m _).symm).trans
    (Eq.trans ?_ (congrArg _ (tmul_rsmul b m _)))
  let : Based (G.map f) := ⟨(G.map f).str.rsmul (op b) m⟩
  let : Based (F.map f) := ⟨(t.2 f).symm base⟩
  have : Preserves (squareIso (h.symm.1 f)).hom := Preserves.squareIso _ rfl
  have : Preserves (squareIso (h.1 f)).hom :=
    Preserves.squareIso _ ((t.2 f).apply_symm_apply _)
  refine (Preserves.map_base (η := G.map f ◁ (transportCounit (t.1 y)).hom ≫
      (ρ_ (G.map f)).hom ≫ (λ_ (G.map f)).inv)).trans
    (Preserves.map_base (η := ((α_ _ _ _).inv ≫ (squareIso (h.symm.1 f)).hom ▷ _ ≫ (α_ _ _ _).hom ≫
      companion (t.1 x).symm ◁ (squareIso (h.1 f)).hom ≫ (α_ _ _ _).inv) ≫
        (transportCounit (t.1 x)).hom ▷ G.map f)).symm

variable (t) in
/-- The adjoint equivalence with components the companions of the isomorphisms and of their
inverses, unit `1 ↦ 1 ⊗ 1` and counit `1 ⊗ 1 ↦ 1`. -/
def transportEquivalence : F ≌ G where
  hom := transportTrans t h
  inv := transportTrans
    ((fun x => (t.1 x).symm, fun f => (t.2 f).symm) : TransportMaps G F)
    h.symm
  unit := Pseudofunctor.StrongTrans.isoMk (fun x => transportUnit (t.1 x))
    fun f => transport_unit_natural h f
  counit := Pseudofunctor.StrongTrans.isoMk (fun x => transportCounit (t.1 x))
    fun f => transport_counit_natural h f
  left_triangle := Iso.ext (Pseudofunctor.StrongTrans.homCategory.ext fun x =>
    eq_of_preserves (leftZigzag (transportUnit (t.1 x)).hom (transportCounit (t.1 x)).hom)
      ((λ_ (companion (t.1 x))).hom ≫ (ρ_ (companion (t.1 x))).inv))

end Alg2

end Morita
