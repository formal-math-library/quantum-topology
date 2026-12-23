/-
Transport data seen from a braided autoequivalence.
-/
import Canon.Lemmas.TensorCat.Picard.PicardTensorator
import Canon.Lemmas.TensorCat.Picard.InvertibleOfAlpha

/-!
# Transport data seen from a braided autoequivalence

Transport data `d` on a module category `M` with an isomorphism `f : d.aut ⟶ A` make isomorphisms
`x ⊙ₗ m ≅ A x ⊙ₗ m`.

* `TensorCat.SemisimpleModuleCat.TransportData.component f`: the isomorphisms, with their
  behaviour at `a ⊙ₗ m` and at `x ⊗ y`.
* `TensorCat.SemisimpleModuleCat.TransportData.exists_component_eq`: every family that behaves so
  on an invertible module category is of this form.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory BraidedEquivalenceGroupoid

open scoped MonoidalLeftAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxMonoidal

universe w

namespace SemisimpleModuleCat

namespace TransportData

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier]
  {M N Q : SemisimpleModuleCat k C} {d : TransportData M} {A : BraidedAutGroupoid k C.carrier}

/-- A morphism out of the twisted functor, without the twist. -/
def untwistTo (f : d.aut ⟶ A) : d.functor ⟶ A.of.obj.toFunctor where
  app := (natTrans f).app
  naturality {_ _} g := (natTrans f).naturality g

instance (f : d.aut ⟶ A) (x : C.carrier) : IsIso ((untwistTo f).app x) :=
  inferInstanceAs (IsIso ((natTrans f).app x))

/-- The isomorphism `x ⊙ₗ m ≅ A x ⊙ₗ m` of transport data with a morphism to `A`. -/
def component (f : d.aut ⟶ A) (x : C.carrier) (m : M.carrier) :
    x ⊙ₗ m ≅ A.of.obj.obj x ⊙ₗ m where
  hom := (d.transport.θ x m).hom ≫ (untwistTo f).app x ⊵ₗ m
  inv := inv ((untwistTo f).app x) ⊵ₗ m ≫ (d.transport.θ x m).inv
  hom_inv_id := by simp [← MonoidalLeftAction.comp_actionHomLeft_assoc]
  inv_hom_id := by simp [← MonoidalLeftAction.comp_actionHomLeft]

/-- The components are natural. -/
theorem component_naturality (f : d.aut ⟶ A) {x y : C.carrier} {m m' : M.carrier} (g : x ⟶ y)
    (g' : m ⟶ m') :
    (g ⊙ₗₘ g') ≫ (component f y m').hom = (component f x m).hom ≫ (A.of.obj.map g ⊙ₗₘ g') := by
  rw [MonoidalLeftAction.actionHom_def, MonoidalLeftAction.actionHom_def]
  simp only [component, Category.assoc]
  rw [d.transport.θ_naturality_right_assoc, d.transport.θ_naturality_left_assoc]
  simp only [MonoidalLeftAction.action_exchange, ← MonoidalLeftAction.comp_actionHomLeft_assoc,
    (untwistTo f).naturality]

/-- On `a ⊙ₗ m` a component is that at `m`, between two braidings. -/
theorem component_action (f : d.aut ⟶ A) (x a : C.carrier) (m : M.carrier) :
    (component f x (a ⊙ₗ m)).hom =
      (αₗ x a m).inv ≫ (β_ a x).inv ⊵ₗ m ≫ (αₗ a x m).hom ≫ a ⊴ₗ (component f x m).hom ≫
        (αₗ a (A.of.obj.obj x) m).inv ≫ (β_ (A.of.obj.obj x) a).inv ⊵ₗ m ≫
          (αₗ (A.of.obj.obj x) a m).hom := by
  simp only [component, d.transport.θ_action, Category.assoc,
    MonoidalLeftAction.actionHomRight_comp, TensorCat.actionHomRight_actionHomLeft,
    MonoidalLeftAction.actionHomLeft_action, Iso.hom_inv_id_assoc,
    ← MonoidalLeftAction.comp_actionHomLeft_assoc]
  simp

/-- At `x ⊗ y` a component is made from those at `x` and `y`. -/
theorem component_tensor (f : d.aut ⟶ A) (x y : C.carrier) (m : M.carrier) :
    (component f (x ⊗ y) m).hom =
      (β_ x y).hom ⊵ₗ m ≫ (αₗ y x m).hom ≫ y ⊴ₗ (component f x m).hom ≫
        (αₗ y (A.of.obj.obj x) m).inv ≫ (β_ (A.of.obj.obj x) y).inv ⊵ₗ m ≫
          (αₗ (A.of.obj.obj x) y m).hom ≫ A.of.obj.obj x ⊴ₗ (component f y m).hom ≫
            (αₗ (A.of.obj.obj x) (A.of.obj.obj y) m).inv ≫ μ A.of.obj.toFunctor x y ⊵ₗ m := by
  have hμ : μ d.functor x y ≫ d.functor.map ((β_ y x).inv ≫ (β_ x y).inv) ≫
        (untwistTo f).app (x ⊗ y) =
      ((untwistTo f).app x ⊗ₘ (untwistTo f).app y) ≫ μ A.of.obj.toFunctor x y := by
    have : NatTrans.IsMonoidal (natTrans f) := f.iso.hom.hom.isMonoidal
    exact (Category.assoc _ _ _).symm.trans
      (NatTrans.IsMonoidal.tensor (τ := natTrans f) x y)
  rw [← Iso.hom_inv_id_assoc (αₗ x y m) (component f (x ⊗ y) m).hom]
  simp only [component]
  have h := d.transport.θ_naturality_left ((β_ y x).inv ≫ (β_ x y).inv) m
  have h' : (d.transport.θ (x ⊗ y) m).hom =
      ((β_ x y).hom ≫ (β_ y x).hom) ⊵ₗ m ≫ (d.transport.θ (x ⊗ y) m).hom ≫
        d.functor.map ((β_ y x).inv ≫ (β_ x y).inv) ⊵ₗ m := by
    rw [← h, ← MonoidalLeftAction.comp_actionHomLeft_assoc]
    simp
  rw [h']
  simp only [Category.assoc, ← MonoidalLeftAction.comp_actionHomLeft]
  rw [← Iso.hom_inv_id_assoc (αₗ x y m) ((d.transport.θ (x ⊗ y) m).hom ≫ _),
    reassoc_of% d.transport.θ_tensor x y m, d.transport.θ_action]
  simp only [← MonoidalLeftAction.comp_actionHomLeft, Category.assoc, hμ]
  simp only [Category.assoc, MonoidalLeftAction.actionHomRight_comp,
    MonoidalLeftAction.comp_actionHomLeft, Iso.hom_inv_id_assoc]
  set φ := (untwistTo f).app x
  set ψ := (untwistTo f).app y
  have e₁ : y ⊴ₗ φ ⊵ₗ m ≫ (αₗ y (A.of.obj.obj x) m).inv ≫
      (β_ (A.of.obj.obj x) y).inv ⊵ₗ m ≫ (αₗ (A.of.obj.obj x) y m).hom =
      (αₗ y (d.functor.obj x) m).inv ≫ (β_ (d.functor.obj x) y).inv ⊵ₗ m ≫
        (αₗ (d.functor.obj x) y m).hom ≫ φ ⊵ₗ (y ⊙ₗ m) := by
    simp only [TensorCat.actionHomRight_actionHomLeft, MonoidalLeftAction.actionHomLeft_action,
      Category.assoc, Iso.hom_inv_id_assoc, ← MonoidalLeftAction.comp_actionHomLeft_assoc]
    simp
  have e₂ : φ ⊵ₗ (d.functor.obj y ⊙ₗ m) ≫ A.of.obj.obj x ⊴ₗ ψ ⊵ₗ m ≫
      (αₗ (A.of.obj.obj x) (A.of.obj.obj y) m).inv =
      (αₗ (d.functor.obj x) (d.functor.obj y) m).inv ≫ (φ ⊗ₘ ψ) ⊵ₗ m := by
    have h := MonoidalLeftAction.actionAssocIso_inv_naturality φ ψ (𝟙 m)
    simpa only [MonoidalLeftAction.actionHom_id, MonoidalLeftAction.actionHom_def,
      MonoidalLeftAction.actionHomRight_id, Category.comp_id, Category.assoc] using h
  rw [reassoc_of% e₁, ← MonoidalLeftAction.action_exchange_assoc, reassoc_of% e₂]
  simp

section Family

variable {F : C.carrier ⥤ C.carrier} [F.Monoidal]
  (t : ∀ (x : C.carrier) (m : M.carrier), x ⊙ₗ m ≅ F.obj x ⊙ₗ m)
  (hn : ∀ {x y : C.carrier} {m m' : M.carrier} (g : x ⟶ y) (g' : m ⟶ m'),
    (g ⊙ₗₘ g') ≫ (t y m').hom = (t x m).hom ≫ (F.map g ⊙ₗₘ g'))
  (ht : ∀ (x y : C.carrier) (m : M.carrier), (t (x ⊗ y) m).hom =
    (β_ x y).hom ⊵ₗ m ≫ (αₗ y x m).hom ≫ y ⊴ₗ (t x m).hom ≫
      (αₗ y (F.obj x) m).inv ≫ (β_ (F.obj x) y).inv ⊵ₗ m ≫
        (αₗ (F.obj x) y m).hom ≫ F.obj x ⊴ₗ (t y m).hom ≫
          (αₗ (F.obj x) (F.obj y) m).inv ≫ μ F x y ⊵ₗ m)

include hn ht

/-- A family that is natural and behaves at `x ⊗ y` as components do is `ε` at the unit. -/
theorem family_unit (m : M.carrier) : (t (𝟙_ C.carrier) m).hom = ε F ⊵ₗ m := by
  let T : 𝟙_ C.carrier ⊙ₗ m ≅ 𝟙_ C.carrier ⊙ₗ m :=
    t (𝟙_ C.carrier) m ≪≫
      ((MonoidalLeftAction.curriedAction C.carrier M.carrier).mapIso
        (Functor.Monoidal.εIso F).symm).app m
  have hT : (t (𝟙_ C.carrier) m).hom = T.hom ≫ ε F ⊵ₗ m := by
    change _ = ((t (𝟙_ C.carrier) m).hom ≫ (Functor.Monoidal.εIso F).inv ⊵ₗ m) ≫ _
    simp [← MonoidalLeftAction.comp_actionHomLeft]
  have key : (β_ (F.obj (𝟙_ C.carrier)) (𝟙_ C.carrier)).inv =
      (λ_ (F.obj (𝟙_ C.carrier))).hom ≫ (ρ_ (F.obj (𝟙_ C.carrier))).inv := by simp
  have h := hn (λ_ (𝟙_ C.carrier)).hom (𝟙 m)
  rw [MonoidalLeftAction.actionHom_id, MonoidalLeftAction.actionHom_id, ht, hT, key] at h
  have hl : (λ_ (𝟙_ C.carrier)).hom ⊵ₗ m ≫ T.hom ≫ ε F ⊵ₗ m =
      (λ_ (𝟙_ C.carrier)).hom ⊵ₗ m ≫ T.hom ≫ T.hom ≫ ε F ⊵ₗ m := by
    refine h.trans ?_
    have e₁ : ∀ X : 𝟙_ C.carrier ⊙ₗ m ⟶ 𝟙_ C.carrier ⊙ₗ m,
        (αₗ (𝟙_ C.carrier) (𝟙_ C.carrier) m).hom ≫ 𝟙_ C.carrier ⊴ₗ X ≫
          (αₗ (𝟙_ C.carrier) (𝟙_ C.carrier) m).inv ≫ (λ_ (𝟙_ C.carrier)).hom ⊵ₗ m =
        (λ_ (𝟙_ C.carrier)).hom ⊵ₗ m ≫ X := fun X => by
      rw [MonoidalLeftAction.leftUnitor_actionHom, Category.assoc, Iso.inv_hom_id_assoc]
      simp
    have e₂ : 𝟙_ C.carrier ⊴ₗ ε F ⊵ₗ m ≫ (αₗ (𝟙_ C.carrier) (F.obj (𝟙_ C.carrier)) m).inv ≫
        ((λ_ (F.obj (𝟙_ C.carrier))).hom ≫ (ρ_ (F.obj (𝟙_ C.carrier))).inv) ⊵ₗ m ≫
          (αₗ (F.obj (𝟙_ C.carrier)) (𝟙_ C.carrier) m).hom = ε F ⊵ₗ (𝟙_ C.carrier ⊙ₗ m) := by
      have e : 𝟙_ C.carrier ◁ ε F ≫ (λ_ (F.obj (𝟙_ C.carrier))).hom ≫
          (ρ_ (F.obj (𝟙_ C.carrier))).inv = ε F ▷ 𝟙_ C.carrier := by
        rw [leftUnitor_naturality_assoc, rightUnitor_inv_naturality, unitors_equal,
          Iso.hom_inv_id_assoc]
      rw [TensorCat.actionHomRight_actionHomLeft, MonoidalLeftAction.actionHomLeft_action]
      simp only [Category.assoc, Iso.hom_inv_id_assoc,
        ← MonoidalLeftAction.comp_actionHomLeft_assoc, e]
    have e₃ : ε F ⊵ₗ (F.obj (𝟙_ C.carrier) ⊙ₗ m) ≫
        (αₗ (F.obj (𝟙_ C.carrier)) (F.obj (𝟙_ C.carrier)) m).inv =
      (αₗ (𝟙_ C.carrier) (F.obj (𝟙_ C.carrier)) m).inv ≫ (ε F ▷ F.obj (𝟙_ C.carrier)) ⊵ₗ m := by
      rw [MonoidalLeftAction.actionHomLeft_action]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have e₄ : 𝟙_ C.carrier ⊴ₗ ε F ⊵ₗ m ≫ (αₗ (𝟙_ C.carrier) (F.obj (𝟙_ C.carrier)) m).inv =
      (αₗ (𝟙_ C.carrier) (𝟙_ C.carrier) m).inv ≫ (𝟙_ C.carrier ◁ ε F) ⊵ₗ m := by
      rw [TensorCat.actionHomRight_actionHomLeft]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have e₅ : 𝟙_ C.carrier ◁ ε F ≫ ε F ▷ F.obj (𝟙_ C.carrier) ≫
        μ F (𝟙_ C.carrier) (𝟙_ C.carrier) ≫ F.map (λ_ (𝟙_ C.carrier)).hom =
        (λ_ (𝟙_ C.carrier)).hom ≫ ε F := by
      rw [← Functor.LaxMonoidal.left_unitality F (𝟙_ C.carrier), leftUnitor_naturality]
    have hβ : (β_ (𝟙_ C.carrier) (𝟙_ C.carrier)).hom = 𝟙 _ := by simp [unitors_inv_equal]
    simp only [hβ, MonoidalLeftAction.id_actionHomLeft, Category.id_comp,
      MonoidalLeftAction.actionHomRight_comp, Category.assoc]
    rw [reassoc_of% e₂, ← MonoidalLeftAction.action_exchange_assoc,
      ← MonoidalLeftAction.action_exchange_assoc, reassoc_of% e₃, reassoc_of% e₄,
      ← MonoidalLeftAction.comp_actionHomLeft, ← MonoidalLeftAction.comp_actionHomLeft,
      ← MonoidalLeftAction.comp_actionHomLeft, e₅, MonoidalLeftAction.comp_actionHomLeft,
      ← MonoidalLeftAction.actionHomRight_comp_assoc, reassoc_of% e₁ (T.hom ≫ T.hom)]
  rw [cancel_epi, cancel_epi] at hl
  have hid : T.hom = 𝟙 _ := by
    rw [← cancel_mono (ε F ⊵ₗ m)]
    simpa using hl.symm
  rw [hT, hid, Category.id_comp]

/-- A family that behaves as components do is a transport of the untwisted functor. -/
theorem exists_untwist_transport
    (ha : ∀ (x a : C.carrier) (m : M.carrier), (t x (a ⊙ₗ m)).hom =
      (αₗ x a m).inv ≫ (β_ a x).inv ⊵ₗ m ≫ (αₗ a x m).hom ≫ a ⊴ₗ (t x m).hom ≫
        (αₗ a (F.obj x) m).inv ≫ (β_ (F.obj x) a).inv ⊵ₗ m ≫ (αₗ (F.obj x) a m).hom) :
    ∃ e : M.TransportIso (monodromyUntwist C.carrier ⋙ F),
      ∀ (x : C.carrier) (m : M.carrier), (e.θ x m).hom = (t x m).hom := by
  have hl {x y : C.carrier} (g : x ⟶ y) (m : M.carrier) :
      g ⊵ₗ m ≫ (t y m).hom = (t x m).hom ≫ F.map g ⊵ₗ m := by
    simpa [MonoidalLeftAction.actionHom_def] using hn g (𝟙 m)
  refine exists_transportIso_θ_hom_eq (L := monodromyUntwist C.carrier ⋙ F) t
    (fun x {m m'} g => ?_) (fun {_ _} g m => hl g m) (fun x a m => ?_) (fun m => ?_)
    fun x y m => ?_
  · change _ = (t x m).hom ≫ F.obj x ⊴ₗ g
    have h := hn (𝟙 x) g
    rw [MonoidalLeftAction.id_actionHom, CategoryTheory.Functor.map_id,
      MonoidalLeftAction.id_actionHom] at h
    exact h
  · change _ = (t x (a ⊙ₗ m)).hom ≫ (αₗ (F.obj x) a m).inv ≫
      (β_ (F.obj x) a).hom ⊵ₗ m ≫ (αₗ a (F.obj x) m).hom
    rw [ha]
    simp
    rfl
  · rw [family_unit t hn ht]
    change _ = _ ≫ (ε F ≫ F.map (𝟙 _ ≫ 𝟙 _)) ⊵ₗ m
    simp
    rfl
  · have h := hl ((β_ x y).hom ≫ (β_ y x).hom) m
    rw [MonoidalLeftAction.comp_actionHomLeft, Category.assoc] at h
    have e : (αₗ x y m).inv ≫ (t (x ⊗ y) m).hom = (t x (y ⊙ₗ m)).hom ≫
        F.obj x ⊴ₗ (t y m).hom ≫ (αₗ (F.obj x) (F.obj y) m).inv ≫
          (μ F x y ≫ F.map ((β_ x y).hom ≫ (β_ y x).hom)) ⊵ₗ m := by
      rw [← cancel_epi ((β_ x y).hom ⊵ₗ m ≫ (β_ y x).hom ⊵ₗ m ≫ (αₗ x y m).hom)]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, ha,
        MonoidalLeftAction.comp_actionHomLeft]
      rw [h, ht]
      simp
    exact e

end Family

/-- **A family that behaves as components do comes from transport data.** -/
theorem exists_component_eq [IsAlgClosed k] [CharZero k] [IsFusion k C.carrier]
    (hC : HasTrivialMugerCenter C.carrier) (hM : M.IsInvertible)
    (t : ∀ (x : C.carrier) (m : M.carrier), x ⊙ₗ m ≅ A.of.obj.obj x ⊙ₗ m)
    (hn : ∀ {x y : C.carrier} {m m' : M.carrier} (g : x ⟶ y) (g' : m ⟶ m'),
      (g ⊙ₗₘ g') ≫ (t y m').hom = (t x m).hom ≫ (A.of.obj.map g ⊙ₗₘ g'))
    (ha : ∀ (x a : C.carrier) (m : M.carrier), (t x (a ⊙ₗ m)).hom =
      (αₗ x a m).inv ≫ (β_ a x).inv ⊵ₗ m ≫ (αₗ a x m).hom ≫ a ⊴ₗ (t x m).hom ≫
        (αₗ a (A.of.obj.obj x) m).inv ≫ (β_ (A.of.obj.obj x) a).inv ⊵ₗ m ≫
          (αₗ (A.of.obj.obj x) a m).hom)
    (ht : ∀ (x y : C.carrier) (m : M.carrier), (t (x ⊗ y) m).hom =
      (β_ x y).hom ⊵ₗ m ≫ (αₗ y x m).hom ≫ y ⊴ₗ (t x m).hom ≫
        (αₗ y (A.of.obj.obj x) m).inv ≫ (β_ (A.of.obj.obj x) y).inv ⊵ₗ m ≫
          (αₗ (A.of.obj.obj x) y m).hom ≫ A.of.obj.obj x ⊴ₗ (t y m).hom ≫
            (αₗ (A.of.obj.obj x) (A.of.obj.obj y) m).inv ≫ μ A.of.obj.toFunctor x y ⊵ₗ m) :
    ∃ (d : TransportData M) (f : d.aut ⟶ A),
      ∀ (x : C.carrier) (m : M.carrier), (component f x m).hom = (t x m).hom := by
  obtain ⟨⟨_, _⟩, ⟨_, _⟩, _, _⟩ := A.of.property
  let : A.of.obj.toFunctor.Monoidal := Functor.Monoidal.ofLaxMonoidal _
  have := (hM.isEquivalence_alpha hC).2
  obtain ⟨e, he⟩ := exists_untwist_transport (F := A.of.obj.toFunctor) t hn ht ha
  let d : TransportData M := ⟨monodromyUntwist C.carrier ⋙ A.of.obj.toFunctor, e⟩
  refine ⟨d, homMk (F := d.aut) (G := A)
    { app := fun x => 𝟙 (A.of.obj.obj x)
      naturality := fun _ _ g => (Category.comp_id _).trans (Category.id_comp _).symm }
    ⟨?_, fun x y => ?_⟩ (@NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun x => inferInstanceAs (IsIso (𝟙 (A.of.obj.obj x)))), fun x m => ?_⟩
  · change ((ε A.of.obj.toFunctor ≫ A.of.obj.map (𝟙 _ ≫ 𝟙 _)) ≫ A.of.obj.map (𝟙 _)) ≫ 𝟙 _ =
      ε A.of.obj.toFunctor
    simp
  · change ((μ A.of.obj.toFunctor x y ≫ A.of.obj.map ((β_ x y).hom ≫ (β_ y x).hom)) ≫
        A.of.obj.map ((β_ y x).inv ≫ (β_ x y).inv)) ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ A.of.obj.toFunctor x y
    simp [← Functor.map_comp]
  · change (e.θ x m).hom ≫ 𝟙 (A.of.obj.obj x) ⊵ₗ m = _
    rw [he, MonoidalLeftAction.id_actionHomLeft]
    exact Category.comp_id _

end TransportData

end SemisimpleModuleCat

end TensorCat

end
