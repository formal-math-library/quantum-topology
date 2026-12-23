/-
The identifications with `C` determined by a tensorator that matches comparisons.
-/
import Canon.Lemmas.TensorCat.GradedExtension.Comparison
import Canon.Lemmas.TensorCat.GradedExtension.Tensorator

/-!
# The trivial component under a tensorator

Let a tensorator between two extensions carry bimodule functors `a g` onto the components of the
first to bimodule functors `a' g` and comparisons of the one family to those of the other. Then it
fixes `C`: there is a monoidal isomorphism `F ∘ ι ≅ ι'` through which the lineators of `a g` go to
those of `a' g`.

* `TensorCat.GradedExtension.Tensorator.Matches`: the comparisons are carried to the comparisons.
* `TensorCat.GradedExtension.Tensorator.Matches.exists_inclIso`: the isomorphism.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w t

variable {k : Type w} [Field k]

/-- A morphism is recovered from its tensor product with an isomorphism of objects isomorphic to
the unit. -/
private theorem tensorHom_left_cancel {A : Type*} [Category A] [MonoidalCategory A]
    {X Y U V : A} (e : V ≅ 𝟙_ A) (η : U ≅ V) {f f' : X ⟶ Y}
    (h : f ⊗ₘ η.hom = f' ⊗ₘ η.hom) : f = f' := by
  rw [MonoidalCategory.tensorHom_def', MonoidalCategory.tensorHom_def', cancel_epi] at h
  rw [← whiskerRight_iff, ← cancel_epi (X ◁ e.hom), whisker_exchange, whisker_exchange, h]

/-- A morphism of tensor products with objects isomorphic to the unit is a tensor product with
the isomorphism of these. -/
private theorem conj_tensorHom {A : Type*} [Category A] [MonoidalCategory A]
    {X Y U V : A} (e : V ≅ 𝟙_ A) (η : U ≅ V) (p : X ⊗ U ⟶ Y ⊗ V) :
    ((ρ_ X).inv ≫ X ◁ (η ≪≫ e).inv ≫ p ≫ Y ◁ e.hom ≫ (ρ_ Y).hom) ⊗ₘ η.hom = p := by
  rw [MonoidalCategory.tensorHom_def', ← cancel_mono (Y ◁ e.hom ≫ (ρ_ Y).hom), Category.assoc,
    ← whisker_exchange_assoc, rightUnitor_naturality,
    ← whiskerLeft_comp_assoc, Iso.hom_inv_id_assoc, ← whiskerLeft_comp_assoc]
  rw [show η.hom ≫ e.hom = (η ≪≫ e).hom from rfl, Iso.hom_inv_id, whiskerLeft_id,
    Category.id_comp]

namespace GradedExtension

variable {C : FinTensorCat.{w, w, w + 1} k} {G : Type t} [Group G] {E E' : GradedExtension C G}

theorem leftLineator_naturality_left {Q : FinBimodCat k C C} (q : Q ⟶ E.toBimod)
    {c c' : C.carrier} (f : c ⟶ c') (y : Q.carrier) :
    (intoTotal q).map (f ⊵ₗ y) ≫ leftLineator q c' y =
      leftLineator q c y ≫ E.incl.map f ▷ (intoTotal q).obj y :=
  δₗ_naturality_left q.toFunctor f y

theorem leftLineator_associativity {Q : FinBimodCat k C C} (q : Q ⟶ E.toBimod)
    (c c' : C.carrier) (y : Q.carrier) :
    leftLineator q (c ⊗ c') y ≫
        Functor.OplaxMonoidal.δ E.incl c c' ▷ (intoTotal q).obj y ≫
          (α_ (E.ι.obj c).obj (E.ι.obj c').obj ((intoTotal q).obj y)).hom =
      (intoTotal q).map (αₗ c c' y).hom ≫ leftLineator q c (c' ⊙ₗ y) ≫
        (E.ι.obj c).obj ◁ leftLineator q c' y :=
  δₗ_associativity q.toFunctor c c' y

namespace Tensorator

variable {ω : G → G → G → kˣ} (t : Tensorator ω E E') {M : G → FinBimodCat k C C}
  {c : ∀ {g h f : G}, g * h = f → FinBimodCat.Composite (M g) (M h) (M f)}
  {a : ∀ g, M g ⟶ E.toBimod} {a' : ∀ g, M g ⟶ E'.toBimod}
  (η : ∀ g, intoTotal (a g) ⋙ t.functor ≅ intoTotal (a' g))

/-- The tensorator carries the comparisons `κ` to the comparisons `κ'` through `η`. -/
def Matches (κ : ∀ {g h f : G} (e : g * h = f), Comparison (c e) (a g) (a h) (a f))
    (κ' : ∀ {g h f : G} (e : g * h = f), Comparison (c e) (a' g) (a' h) (a' f)) : Prop :=
  ∀ {g h f : G} (e : g * h = f) (u : (M g).carrier) (v : (M h).carrier),
    t.functor.map ((κ e).iso u v).hom ≫ (t.tensorIso _ _).inv ≫
        ((η g).hom.app u ⊗ₘ (η h).hom.app v) =
      (η f).hom.app _ ≫ ((κ' e).iso u v).hom

variable (θ : ∀ b, t.functor.obj (E.ι.obj b).obj ≅ (E'.ι.obj b).obj)

/-- The left lineators at `m` are carried to each other through `θ`. -/
def CarriesLeft (g : G) (b : C.carrier) (m : (M g).carrier) : Prop :=
  (η g).hom.app (b ⊙ₗ m) ≫ leftLineator (a' g) b m =
    t.functor.map (leftLineator (a g) b m) ≫
      (t.tensorIso _ _).inv ≫ ((θ b).hom ⊗ₘ (η g).hom.app m)

/-- The right lineators at `m` are carried to each other through `θ`. -/
def CarriesRight (g : G) (m : (M g).carrier) (b : C.carrier) : Prop :=
  (η g).hom.app (m ⊙ᵣ b) ≫ rightLineator (a' g) m b =
    t.functor.map (rightLineator (a g) m b) ≫
      (t.tensorIso _ _).inv ≫ ((η g).hom.app m ⊗ₘ (θ b).hom)

namespace Matches

variable {t η θ} {κ : ∀ {g h f : G} (e : g * h = f), Comparison (c e) (a g) (a h) (a f)}
  {κ' : ∀ {g h f : G} (e : g * h = f), Comparison (c e) (a' g) (a' h) (a' f)}
  (hm : t.Matches η @κ @κ') (hmem : ∀ g u, E.grading.component g ((intoTotal (a g)).obj u))

include hm hmem

/-- Carrying the left lineators passes from a factor to a product. -/
theorem carriesLeft_composite (hω : ∀ g h, ω 1 g h = 1) {g h f : G} (e : g * h = f)
    {b : C.carrier} {u : (M g).carrier} (v : (M h).carrier) (hu : t.CarriesLeft η θ g b u) :
    t.CarriesLeft η θ f b (((c e).functor.functor.obj u).obj v) := by
  unfold CarriesLeft at hu ⊢
  rw [← cancel_epi (t.functor.map ((intoTotal (a f)).map
      (δₗ ((c e).functor.functor.flip.obj v) b u))),
    ← cancel_mono ((E'.ι.obj b).obj ◁ ((κ' e).iso u v).hom)]
  simp only [Category.assoc]
  erw [reassoc_of% (η f).hom.naturality (δₗ ((c e).functor.functor.flip.obj v) b u),
    (κ' e).left, reassoc_of% (hm e (b ⊙ₗ u) v).symm]
  rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, hu, Category.comp_id,
    reassoc_of% t.tensorIso_inv_comp_whiskerRight, ← id_tensorHom, tensorHom_comp_tensorHom,
    Category.comp_id]
  erw [← hm e u v]
  rw [t.tensorIso_inv_comp_whiskerLeft, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
    ← Functor.map_comp_assoc, Category.assoc]
  erw [(κ e).left b u v]
  simp only [Functor.map_comp, Category.assoc]
  rw [t.map_associator_tensorHom (E.ι.obj b).property (hmem g u) (hmem h v) (hω g h)]

/-- Carrying the left lineators to the second factor carries the right ones of the first. -/
theorem carriesRight_tensorHom (hω : ∀ g h, ω g 1 h = 1) {g h f : G} (e : g * h = f)
    {b : C.carrier} (u : (M g).carrier) {v : (M h).carrier} (hv : t.CarriesLeft η θ h b v) :
    ((η g).hom.app (u ⊙ᵣ b) ≫ rightLineator (a' g) u b) ⊗ₘ (η h).hom.app v =
      (t.functor.map (rightLineator (a g) u b) ≫ (t.tensorIso _ _).inv ≫
        ((η g).hom.app u ⊗ₘ (θ b).hom)) ⊗ₘ (η h).hom.app v := by
  unfold CarriesLeft at hv
  rw [← cancel_mono (α_ ((intoTotal (a' g)).obj u) (E'.ι.obj b).obj
      ((intoTotal (a' h)).obj v)).hom,
    ← cancel_epi (t.tensorIso ((intoTotal (a g)).obj (u ⊙ᵣ b)) ((intoTotal (a h)).obj v)).inv,
    ← cancel_epi (t.functor.map ((κ e).iso (u ⊙ᵣ b) v).hom)]
  rw [← tensorHom_comp_whiskerRight, Category.assoc]
  erw [reassoc_of% hm e (u ⊙ᵣ b) v]
  erw [← (κ' e).balancing u b v,
    ← reassoc_of% (η f).hom.naturality ((c e).functor.balancing u b v).hom,
    reassoc_of% (hm e u (b ⊙ₗ v)).symm]
  rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, hv,
    t.tensorIso_inv_comp_whiskerLeft, reassoc_of% t.tensorIso_inv_comp_whiskerRight]
  erw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
  simp only [Category.assoc]
  erw [(κ e).balancing u b v]
  simp only [Functor.map_comp, Category.assoc]
  rw [t.map_associator_tensorHom (hmem g u) (E.ι.obj b).property (hmem h v) (hω g h)]

omit hm hmem in
/-- Carrying the left lineators depends on the object up to isomorphism. -/
theorem carriesLeft_of_iso {g : G} {b : C.carrier} {m m' : (M g).carrier} (i : m ⟶ m') [IsIso i]
    (hu : t.CarriesLeft η θ g b m) : t.CarriesLeft η θ g b m' := by
  unfold CarriesLeft at hu ⊢
  rw [← cancel_epi (t.functor.map ((intoTotal (a g)).map (b ⊴ₗ i)))]
  erw [reassoc_of% (η g).hom.naturality (b ⊴ₗ i), leftLineator_naturality (a' g) b i,
    reassoc_of% hu]
  rw [← Functor.map_comp_assoc, leftLineator_naturality (a g) b i, Functor.map_comp_assoc,
    ← t.tensorIso_inv_comp_whiskerLeft, ← id_tensorHom, tensorHom_comp_tensorHom,
    Category.comp_id]
  exact congrArg (fun φ => _ ≫ _ ≫ (_ ⊗ₘ φ)) ((η g).hom.naturality i).symm

omit hm hmem in
/-- An equivalence with a tensorator carries the unit to a unit. -/
theorem nonempty_obj_unit_iso [t.functor.IsEquivalence] :
    Nonempty (t.functor.obj (𝟙_ E.total.carrier) ≅ 𝟙_ E'.total.carrier) :=
  ⟨(ρ_ _).symm ≪≫ whiskerLeftIso _ (t.functor.objObjPreimageIso (𝟙_ E'.total.carrier)).symm ≪≫
    t.tensorIso _ _ ≪≫ t.functor.mapIso (λ_ _) ≪≫ t.functor.objObjPreimageIso _⟩

/-- A tensorator matching comparisons fixes `C`: a monoidal isomorphism `F ∘ ι ≅ ι'` through which
the lineators are carried to each other. -/
theorem exists_inclIso [t.functor.IsEquivalence] (hω₁ : ∀ g h, ω 1 g h = 1)
    (hω₂ : ∀ g h, ω g 1 h = 1) (hfull : ∀ g, (intoTotal (a g)).Full)
    (hfaith : ∀ g, (intoTotal (a g)).Faithful)
    (hess : ∀ x, E.grading.component 1 x → (intoTotal (a 1)).essImage x) :
    ∃ j : E.incl ⋙ t.functor ≅ E'.incl,
      (∀ b b', (t.tensorIso (E.incl.obj b) (E.incl.obj b')).hom ≫
          t.functor.map (Functor.LaxMonoidal.μ E.incl b b') ≫ j.hom.app (b ⊗ b') =
        (j.hom.app b ⊗ₘ j.hom.app b') ≫ Functor.LaxMonoidal.μ E'.incl b b') ∧
      (∀ g b m, t.CarriesLeft η (fun b => j.app b) g b m) ∧
      ∀ g m b, t.CarriesRight η (fun b => j.app b) g m b := by
  obtain ⟨w, ⟨e₁⟩⟩ := hess _ E.grading.unit_mem
  obtain ⟨u₀⟩ := nonempty_obj_unit_iso (t := t)
  -- the image of `w` is isomorphic to the unit
  let e : (intoTotal (a' 1)).obj w ≅ 𝟙_ E'.total.carrier :=
    ((η 1).app w).symm ≪≫ t.functor.mapIso e₁ ≪≫ u₀
  let Λ : ∀ b : C.carrier, t.functor.obj (E.ι.obj b).obj ⊗ t.functor.obj ((intoTotal (a 1)).obj w) ≅
      (E'.ι.obj b).obj ⊗ (intoTotal (a' 1)).obj w := fun b =>
    t.tensorIso _ _ ≪≫ (t.functor.mapIso (asIso (leftLineator (a 1) b w))).symm ≪≫
      (η 1).app (b ⊙ₗ w) ≪≫ asIso (leftLineator (a' 1) b w)
  let θ : ∀ b : C.carrier, t.functor.obj (E.ι.obj b).obj ≅ (E'.ι.obj b).obj := fun b =>
    (ρ_ _).symm ≪≫ whiskerLeftIso _ ((η 1).app w ≪≫ e).symm ≪≫ Λ b ≪≫ whiskerLeftIso _ e ≪≫ ρ_ _
  have hθ : ∀ b, (θ b).hom ⊗ₘ (η 1).hom.app w = (Λ b).hom := fun b =>
    conj_tensorHom e ((η 1).app w) (Λ b).hom
  have hw : ∀ b, t.CarriesLeft η θ 1 b w := fun b => by
    unfold CarriesLeft
    rw [hθ]
    simp only [Λ, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv, Iso.app_hom, asIso_hom,
      asIso_inv, Iso.inv_hom_id_assoc]
    erw [← Functor.map_comp_assoc, IsIso.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
  have hL : ∀ g b m, t.CarriesLeft η θ g b m := fun g b m => by
    have := hfull g
    have := hfaith g
    let i : ((c (one_mul g)).functor.functor.obj w).obj m ≅ m :=
      (intoTotal (a g)).preimageIso ((κ (one_mul g)).iso w m ≪≫ whiskerRightIso e₁ _ ≪≫ λ_ _)
    exact carriesLeft_of_iso i.hom
      (hm.carriesLeft_composite hmem hω₁ (one_mul g) m (hw b))
  have hR : ∀ g m b, t.CarriesRight η θ g m b := fun g m b =>
    tensorHom_left_cancel e ((η 1).app w)
      (hm.carriesRight_tensorHom hmem hω₂ (mul_one g) m (hL 1 b w))
  have hnat : ∀ {b b' : C.carrier} (f : b ⟶ b'),
      t.functor.map (E.incl.map f) ≫ (θ b').hom = (θ b).hom ≫ E'.incl.map f := fun {b b'} f => by
    refine tensorHom_left_cancel e ((η 1).app w) ?_
    rw [← cancel_epi (t.tensorIso _ _).inv,
      ← cancel_epi (t.functor.map (leftLineator (a 1) b w))]
    have h := hw b'
    have h' := hw b
    unfold CarriesLeft at h h'
    conv_rhs => rw [Iso.app_hom, ← tensorHom_comp_whiskerRight]
    erw [← reassoc_of% h']
    erw [← leftLineator_naturality_left (a' 1) f w,
      ← reassoc_of% (η 1).hom.naturality (f ⊵ₗ w), h]
    rw [← Functor.map_comp_assoc]
    erw [leftLineator_naturality_left (a 1) f w]
    rw [Functor.map_comp_assoc]
    erw [t.tensorIso_inv_comp_whiskerRight]
    rfl
  have hten : ∀ b b', (t.tensorIso (E.incl.obj b) (E.incl.obj b')).hom ≫
      t.functor.map (Functor.LaxMonoidal.μ E.incl b b') ≫ (θ (b ⊗ b')).hom =
      ((θ b).hom ⊗ₘ (θ b').hom) ≫ Functor.LaxMonoidal.μ E'.incl b b' := fun b b' => by
    suffices h : t.functor.map (Functor.OplaxMonoidal.δ E.incl b b') ≫
        (t.tensorIso _ _).inv ≫ ((θ b).hom ⊗ₘ (θ b').hom) =
        (θ (b ⊗ b')).hom ≫ Functor.OplaxMonoidal.δ E'.incl b b' by
      rw [← cancel_mono (Functor.OplaxMonoidal.δ E'.incl b b')]
      simp only [Category.assoc, Functor.Monoidal.μ_δ]
      rw [← h, ← Functor.map_comp_assoc, Functor.Monoidal.μ_δ, CategoryTheory.Functor.map_id,
        Category.id_comp, Iso.hom_inv_id_assoc]
      exact (Category.comp_id _).symm
    refine tensorHom_left_cancel e ((η 1).app w) ?_
    rw [← cancel_mono (α_ (E'.ι.obj b).obj (E'.ι.obj b').obj ((intoTotal (a' 1)).obj w)).hom,
      ← cancel_epi (t.tensorIso _ _).inv,
      ← cancel_epi (t.functor.map (leftLineator (a 1) (b ⊗ b') w))]
    have h := hw (b ⊗ b')
    have h₁ := hL 1 b (b' ⊙ₗ w)
    have h₂ := hw b'
    unfold CarriesLeft at h h₁ h₂
    conv_rhs => rw [← tensorHom_comp_whiskerRight, Category.assoc]
    rw [Iso.app_hom]
    erw [← reassoc_of% h]
    erw [leftLineator_associativity (a' 1) b b' w,
      ← reassoc_of% (η 1).hom.naturality (αₗ b b' w).hom, reassoc_of% h₁]
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, h₂,
      t.tensorIso_inv_comp_whiskerLeft]
    erw [reassoc_of% t.tensorIso_inv_comp_whiskerRight]
    erw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
      Category.assoc, ← leftLineator_associativity (a 1) b b' w]
    simp only [Functor.map_comp, Category.assoc]
    rw [t.map_associator_tensorHom (E.ι.obj b).property (E.ι.obj b').property (hmem 1 w)
      (hω₁ 1 1)]
    rfl
  exact ⟨NatIso.ofComponents θ hnat, hten, hL, hR⟩

end Matches

end Tensorator

end GradedExtension

end TensorCat

end
