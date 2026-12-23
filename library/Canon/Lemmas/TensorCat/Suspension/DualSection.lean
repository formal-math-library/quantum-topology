/-
An object whose slice is the identity: the coevaluation of a module category.
-/
import Canon.CategoryTheory.Bicategory.Linear.FiniteSemisimpleTwoCategory
import Canon.Lemmas.TensorCat.Dual.BilinearLifting
import Canon.Lemmas.TensorCat.Suspension.DualCategory
import Canon.Lemmas.TensorCat.Suspension.Reindex
import Canon.Lemmas.TensorCat.Suspension.RegularHom

/-!
# The object of the coevaluation

Let `x₀` be a generator of `X`, let `g` be its orbit and `f` a right adjoint of `g`. The counit
`f ≫ g ⟶ 𝟙` has a section, so the identity of `X` is a direct summand of `f ≫ g`. Let `Y` be the
category of module functors `X ⟶ A` and `Ω` a pairing of `X` with an object receiving a pairing of
`Y` and `X`, which at `x`, `F ⊠ x'` is `x' ⊙ᵣ F x`. The idempotent that cuts out the identity
is a value of the slices of `Ω` at an endomorphism of `f ⊠ x₀`, so the image of that endomorphism
has the identity as slice.

## Main results

* `TensorCat.Suspension.exists_counit_section`: the section of the counit.
* `TensorCat.Suspension.exists_slice_iso_id`: an object with slice the identity.
-/

universe w v u

open CategoryTheory Bicategory MonoidalCategory MonoidalRightAction Functor.OplaxRightLinear
  Functor.LaxRightLinear Limits

open scoped MonoidalRightAction

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace TensorCat.Suspension

open SemisimpleModuleCat

variable {k : Type w} [Field k] {A : Type (max u v)} [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] [IsFiniteAbelian k A]
  [IsSemisimple A] [BraidedCategory A]
  {X Z : SemisimpleModuleCat.{v, max u v} k A} {x₀ : X.carrier}

omit [MonoidalCategory A] in
/-- In a semisimple category every morphism is a split epimorphism followed by a split
monomorphism. -/
theorem exists_split_factorisation {C : Type*} [Category C] [Preadditive C] [Linear k C]
    [IsLocallyFinite k C] [IsSemisimple C] {a b : C} (p : a ⟶ b) :
    ∃ (W : C) (r : a ⟶ W) (i : W ⟶ b) (r' : W ⟶ a) (i' : b ⟶ W),
      r ≫ i = p ∧ r' ≫ r = 𝟙 W ∧ i ≫ i' = 𝟙 W := by
  obtain ⟨ab, hab⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst hab
  obtain ⟨⟨i', hi⟩⟩ := (IsSemisimple.isSplitMono_of_mono (image.ι p)).exists_splitMono
  obtain ⟨⟨r', hr⟩⟩ := (IsSemisimple.isSplitEpi_of_epi (factorThruImage p)).exists_splitEpi
  exact ⟨image p, factorThruImage p, image.ι p, r', i', image.fac p, hr, hi⟩

/-- The triangle identity of an adjunction with an orbit, at the unit. -/
theorem triangle_app_one {f : X ⟶ regular k A} (adj : orbit X x₀ ⊣ f) :
    (orbit X x₀).functor.map (adj.unit.1.app (𝟙_ A)) ≫
      adj.counit.1.app ((orbit X x₀).functor.obj (𝟙_ A)) = 𝟙 _ := by
  have h := congrArg (fun t : 𝟙 (regular k A) ≫ orbit X x₀ ⟶ orbit X x₀ ≫ 𝟙 X =>
    t.1.app (𝟙_ A)) adj.left_triangle
  simp only [leftZigzag, bicategoricalComp] at h
  simp [BicategoricalCoherence.iso] at h
  change (orbit X x₀).functor.map (adj.unit.1.app (𝟙_ A)) ≫ 𝟙 _ ≫
    adj.counit.1.app ((orbit X x₀).functor.obj (𝟙_ A)) = 𝟙 _ ≫ 𝟙 _ at h
  rw [Category.id_comp, Category.id_comp] at h
  exact h

/-- The counit of an adjunction with the orbit of a generator has a section. -/
theorem exists_counit_section (hx : IsGenerator x₀) (hs : Linear.IsFiniteSemisimple k (X ⟶ X))
    {f : X ⟶ regular k A} (adj : orbit X x₀ ⊣ f) :
    ∃ s : 𝟙 X ⟶ f ≫ orbit X x₀, s ≫ adj.counit = 𝟙 (𝟙 X) := by
  have := HomCat.isFiniteAbelian hs
  have := HomCat.isSemisimple hs
  let ε : HomCat.of (f ≫ orbit X x₀) ⟶ HomCat.of (𝟙 X) := adj.counit
  have : Epi ε := ⟨fun {W} a b hab => by
    refine hx.hom_ext (η := a) (θ := b) ?_
    have : IsSplitEpi (adj.counit.1.app ((orbit X x₀).functor.obj (𝟙_ A))) :=
      .mk' ⟨_, triangle_app_one adj⟩
    have h : a.1.app (x₀ ⊙ᵣ 𝟙_ A) = b.1.app (x₀ ⊙ᵣ 𝟙_ A) :=
      (cancel_epi (adj.counit.1.app ((orbit X x₀).functor.obj (𝟙_ A)))).1
        (congrArg (fun t : f ≫ orbit X x₀ ⟶ W.hom => t.1.app _) hab)
    rw [← cancel_epi ((𝟙 X : X ⟶ X).functor.map
      (ρᵣ x₀ : x₀ ⊙ᵣ 𝟙_ A ≅ x₀).hom)]
    exact (a.1.naturality _).trans ((congrArg (· ≫ _) h).trans (b.1.naturality _).symm)⟩
  obtain ⟨⟨s, hs⟩⟩ :=
    (IsSemisimple.isSplitEpi_of_epi_of_isLocallyFinite k ε).exists_splitEpi
  exact ⟨s, hs⟩

section Slice

variable {hx : IsGenerator x₀} {hs : Linear.IsFiniteSemisimple k (X ⟶ regular k A)}
  {q : Pairing (HomAt.module X (regular k A) x₀ hx hs) X Z} {Ω : Pairing X Z X}
  (e : (Ω.box (Multi.leafProbe X) q).reindex (ShapeMap.reassoc _ _ _) ≅
    (leftAct X).box (HomAt.eval hx hs) (Multi.leafProbe X))

/-- The value of `Ω` at `x`, `F ⊠ x'`. -/
abbrev sliceAt (x : X.carrier) (F : (HomAt.module X (regular k A) x₀ hx hs).carrier)
    (x' : X.carrier) :
    Ω.functor.obj (x, q.functor.obj (F, x')) ≅ x' ⊙ᵣ (HomAt.fn hx hs F).functor.obj x :=
  Multi.appIsoAt e ((x, F), x')

theorem sliceAt_natural {x y : X.carrier} (a : x ⟶ y)
    {F G : (HomAt.module X (regular k A) x₀ hx hs).carrier} (b : F ⟶ G) {x' y' : X.carrier}
    (c : x' ⟶ y') :
    Ω.functor.map (X := (x, q.functor.obj (F, x'))) (Y := (y, q.functor.obj (G, y')))
        (a, q.functor.map (X := (F, x')) (Y := (G, y')) (b, c)) ≫ (sliceAt e y G y').hom =
      (sliceAt e x F x').hom ≫ c ⊵ᵣ (HomAt.fn hx hs F).functor.obj x ≫
        y' ⊴ᵣ ((HomAt.fn hx hs F).functor.map a ≫ (HomAt.lift b).1.app y) :=
  e.hom.nat.naturality (X := ((x, F), x')) (Y := ((y, G), y')) ((a, b), c)

theorem sliceAt_lin_fst (x : X.carrier) (F : (HomAt.module X (regular k A) x₀ hx hs).carrier)
    (x' : X.carrier) (d : A) :
    (sliceAt e (x ⊙ᵣ d) F x').hom ≫ x' ⊴ᵣ δᵣ (HomAt.fn hx hs F).functor x d ≫
        (αᵣ x' ((HomAt.fn hx hs F).functor.obj x) d).hom =
      (Ω.lin (.inl ()) (x, q.functor.obj (F, x')) d).hom ≫ (sliceAt e x F x').hom ⊵ᵣ d := by
  have h := e.hom.comm (.inl (.inl ())) ((x, F), x') d
  have hq : q.functor.map (X := (F, x')) (Y := (F, x')) (𝟙 F, 𝟙 x') = 𝟙 _ :=
    q.functor.map_id (F, x')
  have hΩ : Ω.functor.map (X := (x ⊙ᵣ d, q.functor.obj (F, x')))
      (Y := (x ⊙ᵣ d, q.functor.obj (F, x'))) (𝟙 (x ⊙ᵣ d), 𝟙 _) = 𝟙 _ := Ω.functor.map_id _
  refine Eq.trans ?_ (h.trans ?_)
  · change _ = _ ≫ ((𝟙 x') ⊵ᵣ _ ≫ x' ⊴ᵣ δᵣ (HomAt.fn hx hs F).functor x d) ≫ _
    rw [id_actionHomLeft, Category.id_comp]
    rfl
  · change (Ω.functor.map (X := (_, q.functor.obj (F, x'))) (Y := (_, q.functor.obj (F, x')))
      (𝟙 (x ⊙ᵣ d), q.functor.map (X := (F, x')) (Y := (F, x')) (𝟙 F, 𝟙 x')) ≫
      Ω.functor.map (X := (_, q.functor.obj (F, x'))) (Y := (_, q.functor.obj (F, x')))
        (𝟙 (x ⊙ᵣ d), q.functor.map (X := (F, x')) (Y := (F, x')) (𝟙 (F, x'))) ≫ _) ≫ _ = _
    rw [q.functor.map_id (F, x'), hq, hΩ, Category.id_comp, Category.id_comp]
    rfl

/-- A slice of `Ω` at a pure object is a composite with an orbit. -/
def slicePure (F : (HomAt.module X (regular k A) x₀ hx hs).carrier) (x' : X.carrier) :
    Multi.toHom (Ω.left (q.functor.obj (F, x'))) ≅ HomAt.fn hx hs F ≫ orbit X x' :=
  homIsoMk (NatIso.ofComponents (fun x => sliceAt e x F x') fun {x y} a => by
    have h := sliceAt_natural e a (𝟙 F) (𝟙 x')
    rw [show q.functor.map (X := (F, x')) (Y := (F, x')) (𝟙 F, 𝟙 x') = 𝟙 _ from
      q.functor.map_id (F, x')] at h
    refine h.trans (congrArg (_ ≫ ·) ?_)
    change (𝟙 x') ⊵ᵣ _ ≫ x' ⊴ᵣ (_ ≫ (HomAt.lift (𝟙 F)).1.app y) = (orbit X x').functor.map _
    rw [orbit_map, id_actionHomLeft, Category.id_comp]
    refine congrArg (x' ⊴ᵣ ·) ?_
    exact (congrArg (fun t : HomAt.fn hx hs F ⟶ HomAt.fn hx hs F => _ ≫ t.1.app y)
      ((HomAt.evalData hx hs).map_id F)).trans (Category.comp_id _)) fun x d => by
    change _ ≫ (orbit X x').functor.map (δᵣ (HomAt.fn hx hs F).functor x d) ≫
      (αᵣ x' _ d).hom = _
    rw [orbit_map]
    exact sliceAt_lin_fst e x F x' d

theorem sliceAt_lin_snd (x : X.carrier) (F : (HomAt.module X (regular k A) x₀ hx hs).carrier)
    (x' : X.carrier) (c : A) :
    Ω.functor.map (X := (x, _)) (Y := (x, _)) (𝟙 x, (q.lin (.inl ()) (F, x') c).hom) ≫
        (Ω.lin (.inr ()) (x, q.functor.obj (F, x')) c).hom ≫ (sliceAt e x F x').hom ⊵ᵣ c =
      (sliceAt e x
          ((HomAt.module X (regular k A) x₀ hx hs).action.actionObj F c) x').hom ≫
        (αᵣ x' ((HomAt.fn hx hs F).functor.obj x) c).hom := by
  have h := e.hom.comm (.inl (.inr ())) ((x, F), x') c
  refine Eq.trans ?_ (h.symm.trans ?_)
  · change _ = ((Ω.box (Multi.leafProbe X) q).functor.map (𝟙 (x,
      ((HomAt.module X (regular k A) x₀ hx hs).action.actionObj F c, x'))) ≫
      Ω.functor.map (X := (x, _)) (Y := (x, _))
      (𝟙 x, (q.lin (.inl ()) (F, x') c).hom) ≫ _) ≫ _
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
    exact (Category.assoc _ _ _).symm
  · refine congrArg (_ ≫ ·) ?_
    change ((𝟙 x') ⊵ᵣ _ ≫ x' ⊴ᵣ 𝟙 _) ≫ _ = _
    rw [id_actionHomLeft, actionHomRight_id, Category.id_comp, Category.id_comp]
    rfl

theorem sliceAt_lin_trd (x : X.carrier) (F : (HomAt.module X (regular k A) x₀ hx hs).carrier)
    (x' : X.carrier) (c : A) :
    Ω.functor.map (X := (x, _)) (Y := (x, _)) (𝟙 x, (q.lin (.inr ()) (F, x') c).hom) ≫
        (Ω.lin (.inr ()) (x, q.functor.obj (F, x')) c).hom ≫ (sliceAt e x F x').hom ⊵ᵣ c =
      (sliceAt e x F (x' ⊙ᵣ c)).hom ≫
        ((leftAct X).lin (.inr ()) ((HomAt.fn hx hs F).functor.obj x, x') c).hom := by
  have h := e.hom.comm (.inr ()) ((x, F), x') c
  refine Eq.trans ?_ (h.symm.trans ?_)
  · change _ = ((Ω.box (Multi.leafProbe X) q).functor.map (𝟙 (x, (F, x' ⊙ᵣ c))) ≫
      Ω.functor.map (X := (x, _)) (Y := (x, _))
      (𝟙 x, (q.lin (.inr ()) (F, x') c).hom) ≫ _) ≫ _
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
    exact (Category.assoc _ _ _).symm
  · refine congrArg (_ ≫ ·) ?_
    change ((𝟙 (x' ⊙ᵣ c)) ⊵ᵣ _ ≫ (x' ⊙ᵣ c) ⊴ᵣ 𝟙 _) ≫ _ = _
    rw [id_actionHomLeft, actionHomRight_id, Category.id_comp, Category.id_comp]
    rfl

end Slice

/-- A transformation from an orbit to a composite with an action comes from a morphism at the
generating object of the orbit. -/
theorem exists_orbit_splitting {c₀ : A}
    (θ : orbit X x₀ ⟶ actHom (regular k A) c₀ ≫ orbit X x₀) :
    ∃ σ : x₀ ⟶ x₀ ⊙ᵣ c₀, ∀ a : A, σ ⊵ᵣ a ≫ ((leftAct X).lin (.inr ()) (a, x₀) c₀).hom ≫
      (αᵣ x₀ a c₀).inv = θ.1.app a := by
  let σ : x₀ ⟶ x₀ ⊙ᵣ c₀ := (ρᵣ x₀).inv ≫ θ.1.app (𝟙_ A) ≫ x₀ ⊴ᵣ (λ_ c₀).hom
  let τ : orbit X x₀ ⟶ actHom (regular k A) c₀ ≫ orbit X x₀ :=
    orbitMap X σ ≫ Multi.toHomMap
        (Multi.leftSlot (isUniversal_leftAct (X := X)).crossed () x₀ c₀).hom ≫
      Multi.toHomPush (actHom X c₀) _ ≫ (actHomComm (orbit X x₀) c₀).hom
  have hτ : ∀ a : A, τ.1.app a = σ ⊵ᵣ a ≫
      ((leftAct X).lin (.inr ()) (a, x₀) c₀).hom ≫ (αᵣ x₀ a c₀).inv := fun a => by
    change (orbitMap X σ).1.app a ≫ ((leftAct X).lin (.inr ()) (a, x₀) c₀).hom ≫ 𝟙 _ ≫
      (αᵣ x₀ a c₀).inv = _
    rw [orbitMap_app, Category.id_comp]
  refine ⟨σ, fun a => ?_⟩
  rw [← hτ]
  refine congrArg (fun t : orbit X x₀ ⟶ _ => t.1.app a) (regularHom_ext ?_)
  rw [hτ]
  have h : ((leftAct X).lin (.inr ()) (𝟙_ A, x₀) c₀).hom ≫ (ρᵣ x₀).hom ⊵ᵣ c₀ =
      (ρᵣ (x₀ ⊙ᵣ c₀)).hom :=
    @swap_unit_right _ _ _ (reverseBraiding A) X.carrier _ _ x₀ c₀
  rw [← cancel_mono (αᵣ x₀ (𝟙_ A) c₀).hom, ← cancel_mono ((ρᵣ x₀).hom ⊵ᵣ c₀)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [h]
  refine (actionUnitIso_hom_naturality σ).symm.trans ?_
  refine ((Iso.hom_inv_id_assoc _ _).trans ?_)
  exact congrArg (θ.1.app (𝟙_ A) ≫ ·) (actionHom_leftUnitor c₀ x₀)

/-- An endomorphism of `f ⊠ x₀` whose slices are the idempotent of a section of the counit. -/
theorem exists_slice_idempotent {hx : IsGenerator x₀}
    {hs : Linear.IsFiniteSemisimple k (X ⟶ regular k A)}
    {q : Pairing (HomAt.module X (regular k A) x₀ hx hs) X Z} {Ω : Pairing X Z X}
    (e : (Ω.box (Multi.leafProbe X) q).reindex (ShapeMap.reassoc _ _ _) ≅
      (leftAct X).box (HomAt.eval hx hs) (Multi.leafProbe X))
    {f : X ⟶ regular k A} (adj : orbit X x₀ ⊣ f) (s : 𝟙 X ⟶ f ≫ orbit X x₀) :
    ∃ p : q.functor.obj (HomAt.of f, x₀) ⟶ q.functor.obj (HomAt.of f, x₀),
      Multi.toHomMap (Multi.leftMap Ω p) ≫ (slicePure e (HomAt.of f) x₀).hom =
        (slicePure e (HomAt.of f) x₀).hom ≫ adj.counit ≫ s := by
  let g := orbit X x₀
  let Y := HomAt.module X (regular k A) x₀ hx hs
  let F₀ : Y.carrier := HomAt.of f
  let c₀ : A := f.functor.obj (g.functor.obj (𝟙_ A))
  let ω : actHom (regular k A) c₀ ≅ g ≫ f := regularHomIso _ _ (λ_ c₀)
  let θ : g ⟶ actHom (regular k A) c₀ ≫ g :=
    (Bicategory.rightUnitor g).inv ≫ g ◁ s ≫ (α_ g f g).inv ≫ ω.inv ▷ g
  obtain ⟨σ, hσ⟩ := exists_orbit_splitting θ
  let η : f ≫ actHom (regular k A) c₀ ⟶ f :=
    f ◁ ω.hom ≫ (α_ f g f).inv ≫ adj.counit ▷ f ≫ (Bicategory.leftUnitor f).hom
  let b : Y.action.actionObj F₀ c₀ ⟶ F₀ := HomAt.mk η
  have hb : HomAt.lift b = η := hx.hom_ext (HomAt.lift_app b)
  have hη : ∀ x : X.carrier, η.1.app x =
      ω.hom.1.app (f.functor.obj x) ≫ f.functor.map (adj.counit.1.app x) := fun x => by
    change _ ≫ 𝟙 _ ≫ _ ≫ 𝟙 _ = _
    rw [Category.id_comp, Category.comp_id]
    rfl
  refine ⟨q.functor.map (X := (F₀, x₀)) (Y := (F₀, x₀ ⊙ᵣ c₀)) (𝟙 F₀, σ) ≫
    (q.lin (.inr ()) (F₀, x₀) c₀).hom ≫ (q.lin (.inl ()) (F₀, x₀) c₀).inv ≫
      q.functor.map (X := (Y.action.actionObj F₀ c₀, x₀)) (Y := (F₀, x₀)) (b, 𝟙 x₀),
    Subtype.ext (NatTrans.ext (funext fun x => ?_))⟩
  let Λ : q.functor.obj (F₀, x₀ ⊙ᵣ c₀) ⟶ q.functor.obj (Y.action.actionObj F₀ c₀, x₀) :=
    (q.lin (.inr ()) (F₀, x₀) c₀).hom ≫ (q.lin (.inl ()) (F₀, x₀) c₀).inv
  let u : A := f.functor.obj x
  have h₁ : Ω.functor.map (X := (x, _)) (Y := (x, _))
      (𝟙 x, q.functor.map (X := (F₀, x₀)) (Y := (F₀, x₀ ⊙ᵣ c₀)) (𝟙 F₀, σ)) ≫
        (sliceAt e x F₀ (x₀ ⊙ᵣ c₀)).hom = (sliceAt e x F₀ x₀).hom ≫ σ ⊵ᵣ u := by
    rw [sliceAt_natural]
    refine congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) ?_).trans (Category.comp_id _))
    refine (congrArg ((x₀ ⊙ᵣ c₀) ⊴ᵣ ·) ?_).trans (actionHomRight_id _ _)
    exact (congrArg (fun t : f ⟶ f => f.functor.map (𝟙 x) ≫ t.1.app x)
      ((HomAt.evalData hx hs).map_id F₀)).trans ((Category.comp_id _).trans (f.functor.map_id x))
  have h₂ : Ω.functor.map (X := (x, _)) (Y := (x, _)) (𝟙 x, Λ) ≫
        (sliceAt e x (Y.action.actionObj F₀ c₀) x₀).hom =
      (sliceAt e x F₀ (x₀ ⊙ᵣ c₀)).hom ≫ ((leftAct X).lin (.inr ()) (u, x₀) c₀).hom ≫
        (αᵣ x₀ u c₀).inv := by
    rw [← cancel_mono (αᵣ x₀ u c₀).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    refine ((congrArg (_ ≫ ·) (sliceAt_lin_snd e x F₀ x₀ c₀).symm).trans
      ((Category.assoc _ _ _).symm.trans ?_)).trans (sliceAt_lin_trd e x F₀ x₀ c₀)
    refine congrArg (· ≫ _) ((Ω.functor.map_comp (X := (x, _)) (Y := (x, _)) (Z := (x, _))
      (𝟙 x, Λ) (𝟙 x, _)).symm.trans (congrArg Ω.functor.map (Prod.ext ?_ ?_)))
    · exact Category.id_comp _
    · exact (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _))
  have h₃ : Ω.functor.map (X := (x, _)) (Y := (x, _))
      (𝟙 x, q.functor.map (X := (Y.action.actionObj F₀ c₀, x₀)) (Y := (F₀, x₀)) (b, 𝟙 x₀)) ≫
        (sliceAt e x F₀ x₀).hom = (sliceAt e x (Y.action.actionObj F₀ c₀) x₀).hom ≫
          x₀ ⊴ᵣ (ω.hom.1.app u ≫ f.functor.map (adj.counit.1.app x)) := by
    rw [sliceAt_natural, ← hη, ← hb]
    refine congrArg (_ ≫ ·) ?_
    rw [id_actionHomLeft]
    refine (Category.id_comp _).trans (congrArg (x₀ ⊴ᵣ ·) ?_)
    exact (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ x)).trans (Category.id_comp _)
  change Ω.functor.map (X := (x, _)) (Y := (x, _)) (𝟙 x, _ ≫ _ ≫ _ ≫ _) ≫
    (sliceAt e x F₀ x₀).hom = _
  rw [← Category.assoc (q.lin (.inr ()) (F₀, x₀) c₀).hom]
  change (Ω.right x).functor.map (_ ≫ Λ ≫ _) ≫ _ = _
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
  change Ω.functor.map (X := (x, _)) (Y := (x, _))
      (𝟙 x, q.functor.map (X := (F₀, x₀)) (Y := (F₀, x₀ ⊙ᵣ c₀)) (𝟙 F₀, σ)) ≫
    Ω.functor.map (X := (x, _)) (Y := (x, _)) (𝟙 x, Λ) ≫
    Ω.functor.map (X := (x, _)) (Y := (x, _))
      (𝟙 x, q.functor.map (X := (Y.action.actionObj F₀ c₀, x₀)) (Y := (F₀, x₀)) (b, 𝟙 x₀)) ≫
      _ = _
  rw [h₃, reassoc_of% h₂, reassoc_of% h₁]
  refine congrArg (_ ≫ ·) ?_
  rw [reassoc_of% (hσ u)]
  change ((𝟙 _) ≫ s.1.app (g.functor.obj u) ≫ 𝟙 _ ≫ g.functor.map (ω.inv.1.app u)) ≫ _ =
    adj.counit.1.app x ≫ s.1.app x
  rw [← orbit_map, Category.id_comp, Category.id_comp, Category.assoc, ← Functor.map_comp,
    ← Category.assoc (ω.inv.1.app u), show ω.inv.1.app u ≫ ω.hom.1.app u = 𝟙 _ from
      congrArg (fun t : g ≫ f ⟶ g ≫ f => t.1.app u) ω.inv_hom_id, Category.id_comp]
  exact (s.1.naturality (adj.counit.1.app x)).symm

/-- **An object with slice the identity.** -/
theorem exists_slice_iso_id {hx : IsGenerator x₀}
    {hs : Linear.IsFiniteSemisimple k (X ⟶ regular k A)}
    {q : Pairing (HomAt.module X (regular k A) x₀ hx hs) X Z} {Ω : Pairing X Z X}
    (e : (Ω.box (Multi.leafProbe X) q).reindex (ShapeMap.reassoc _ _ _) ≅
      (leftAct X).box (HomAt.eval hx hs) (Multi.leafProbe X))
    (hX : Linear.IsFiniteSemisimple k (X ⟶ X))
    (ha : ∀ g : regular k A ⟶ X, HasAdjoints g) :
    ∃ W : Z.carrier, Nonempty (Multi.toHom (Ω.left W) ≅ 𝟙 X) := by
  obtain ⟨f, ⟨adj⟩⟩ := (ha (orbit X x₀)).1
  obtain ⟨s, hsε⟩ := exists_counit_section hx hX adj
  obtain ⟨p, hp⟩ := exists_slice_idempotent e adj s
  obtain ⟨W, r, i, r', i', hfac, hr, hi⟩ := exists_split_factorisation (k := k) p
  let K := slicePure e (HomAt.of f) x₀
  let S {W W' : Z.carrier} (m : W ⟶ W') := Multi.toHomMap (Multi.leftMap Ω m)
  have Scomp : ∀ {W W' W'' : Z.carrier} (m : W ⟶ W') (m' : W' ⟶ W''),
      S (m ≫ m') = S m ≫ S m' := fun {W W' W''} m m' => Subtype.ext (NatTrans.ext (funext
        fun x => (Ω.right x).functor.map_comp m m'))
  have Sid : ∀ W : Z.carrier, S (𝟙 W) = 𝟙 _ := fun W => Subtype.ext (NatTrans.ext (funext
    fun x => (Ω.right x).functor.map_id W))
  refine ⟨W, ⟨⟨S (i) ≫ K.hom ≫ adj.counit, s ≫ K.inv ≫ S (r), ?_, ?_⟩⟩⟩
  · have hSr : S r' ≫ S (r) = 𝟙 _ := by rw [← Scomp, hr, Sid]
    have hSi : S (i) ≫ S i' = 𝟙 _ := by rw [← Scomp, hi, Sid]
    have hK : K.hom ≫ adj.counit ≫ s ≫ K.inv = S p := by
      rw [← Category.assoc adj.counit, ← Category.assoc K.hom, ← hp]
      simp [S, K]
    have hp₂ : S r ≫ S i = S p := by rw [← Scomp, hfac]
    have hidem : S p ≫ S p = S p := by
      rw [← hK]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% hsε]
    have h₁ : S i ≫ S r = 𝟙 _ := by
      have h := S r' ≫= hidem =≫ S i'
      rw [← hp₂] at h
      simpa only [Category.assoc, hSi, hSr, reassoc_of% hSr, Category.comp_id] using h
    calc (S i ≫ K.hom ≫ adj.counit) ≫ s ≫ K.inv ≫ S r
        = S i ≫ S p ≫ S r := by rw [← hK]; simp only [Category.assoc]
      _ = 𝟙 _ := by
          rw [← hp₂, Category.assoc, reassoc_of% h₁]
          exact h₁
  · have hp' : S r ≫ S i ≫ K.hom = K.hom ≫ adj.counit ≫ s := by
      rw [← reassoc_of% (Scomp r i), hfac]
      exact hp
    simp only [Category.assoc]
    rw [reassoc_of% hp', Iso.inv_hom_id_assoc, reassoc_of% hsε, hsε]

end TensorCat.Suspension

end
