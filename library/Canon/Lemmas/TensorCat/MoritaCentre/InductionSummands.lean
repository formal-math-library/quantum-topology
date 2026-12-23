/-
Calculations on the summands of the induced objects of the Drinfeld centre.
-/
import Canon.Lemmas.Center.Induction

/-!
# The summands of the induction and the half-braidings

In the setting of `Canon.Lemmas.Center.Induction`, with a finite split semisimple family `X` and
right duals `X' i`:

* `TensorCat.MoritaCentre.iota_adjHom_whiskerLeft_inductionUnit`: for an object `T` with a
  half-braiding, the morphism `ind (T ⊗ V) ⟶ T ⊗ ind V` determined by `T ◁` the unit is the
  inverse half-braiding of `T` on every summand, so it is invertible;
* `TensorCat.MoritaCentre.kappa`: the projection of the induced object on the summand of a
  member isomorphic to the unit, a natural left inverse of the unit which is compatible with
  that morphism;
* `TensorCat.MoritaCentre.exists_loop_eq_sum`: the loop of an object `d` formed by the unit, the
  half-braiding of the induction of `𝟙` and the projection is a sum of morphisms through `𝟙`.
-/

universe w' w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory Pivotal
open CategoryTheory.Semisimple

noncomputable section

namespace TensorCat.MoritaCentre

open CenterInduction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section NoSum

/-- The inverse half-braiding at a right dual `W'` is the mate of the half-braiding at `W`. -/
theorem halfBraiding_inv_eq_mate {T : C} (b : HalfBraiding T) (W W' : C) [ExactPairing W W'] :
    (b.β W').inv =
      (𝟙 _ ⊗≫ (W' ⊗ T) ◁ η_ W W' ⊗≫ W' ◁ (b.β W).hom ▷ W' ⊗≫ ε_ W W' ▷ (T ⊗ W') ⊗≫ 𝟙 _ :
        W' ⊗ T ⟶ T ⊗ W') := by
  rw [← cancel_epi (b.β W').hom, Iso.hom_inv_id]
  symm
  calc
    _ = 𝟙 _ ⊗≫ ((b.β W').hom ▷ 𝟙_ C ≫ (W' ⊗ T) ◁ η_ W W') ⊗≫ W' ◁ (b.β W).hom ▷ W' ⊗≫
          ε_ W W' ▷ (T ⊗ W') ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (T ⊗ W') ◁ η_ W W' ⊗≫
          ((α_ T W' W).inv ≫ (b.β W').hom ▷ W ≫ (α_ W' T W).hom ≫ W' ◁ (b.β W).hom ≫
            (α_ W' W T).inv) ▷ W' ⊗≫ ε_ W W' ▷ (T ⊗ W') ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (T ⊗ W') ◁ η_ W W' ⊗≫
          ((b.β (W' ⊗ W)).hom ≫ ε_ W W' ▷ T) ▷ W' ⊗≫ 𝟙 _ := by
      rw [← HalfBraiding.monoidal]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ (W' ◁ η_ W W' ⊗≫ ε_ W W' ▷ W') ⊗≫ 𝟙 _ := by
      rw [← HalfBraiding.naturality, HalfBraiding.β_unit_hom]; monoidal
    _ = 𝟙 _ := by
      rw [ExactPairing.coevaluation_evaluation'']; monoidal

/-- The half-braiding of `T` moved through a summand: `W' ⊗ (T ⊗ V) ⊗ W ≅ T ⊗ (W' ⊗ V ⊗ W)`. -/
def summandShift {T : C} (b : HalfBraiding T) (V W W' : C) :
    W' ⊗ (T ⊗ V) ⊗ W ≅ T ⊗ (W' ⊗ V ⊗ W) where
  hom := 𝟙 _ ⊗≫ (b.β W').inv ▷ (V ⊗ W) ⊗≫ 𝟙 _
  inv := 𝟙 _ ⊗≫ (b.β W').hom ▷ (V ⊗ W) ⊗≫ 𝟙 _
  hom_inv_id := by
    calc _ = 𝟙 _ ⊗≫ ((b.β W').inv ≫ (b.β W').hom) ▷ (V ⊗ W) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [Iso.inv_hom_id]; monoidal
  inv_hom_id := by
    calc _ = 𝟙 _ ⊗≫ ((b.β W').hom ≫ (b.β W').inv) ▷ (V ⊗ W) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [Iso.hom_inv_id]; monoidal

/-- The coevaluation of `W` inserted before `V ⊗ W`, landing in `W ⊗ (W' ⊗ V ⊗ W)`. -/
def unitPush (V W W' : C) [ExactPairing W W'] : V ⊗ W ⟶ W ⊗ (W' ⊗ V ⊗ W) :=
  𝟙 _ ⊗≫ η_ W W' ▷ (V ⊗ W) ⊗≫ 𝟙 _

/-- A morphism of the middle object slides out of a summand mapped to `𝟙 ⊗ V ⊗ 𝟙`. -/
theorem dmap_unit_natural {V V' : C} (f : V ⟶ V') (W W' : C) (p : W' ⟶ 𝟙_ C) (q : W ⟶ 𝟙_ C) :
    W' ◁ f ▷ W ≫ dmap V' p q ≫ (λ_ (V' ⊗ 𝟙_ C)).hom ≫ (ρ_ V').hom =
      dmap V p q ≫ (λ_ (V ⊗ 𝟙_ C)).hom ≫ (ρ_ V).hom ≫ f := by
  dsimp only [dmap]
  calc
    _ = 𝟙 _ ⊗≫ (W' ◁ f ▷ W ≫ p ▷ (V' ⊗ W)) ⊗≫ V' ◁ q ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ p ▷ (V ⊗ W) ⊗≫ (f ▷ W ≫ V' ◁ q) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by
      rw [← whisker_exchange]; monoidal

end NoSum

variable [Preadditive C] [MonoidalPreadditive C]
variable {k : Type w'} [Semiring k] [Linear k C] [MonoidalLinear k C]
variable [HasFiniteBiproducts C]
variable {ι : Type w} [Fintype ι] {X : ι → C} (X' : ι → C) [∀ i, ExactPairing (X i) (X' i)]
variable (h : IsSplitSemisimple k X)

/-- The unit of the induction followed by the half-braiding with `W` is the coevaluation of `W`
followed by the canonical morphism of `W`. -/
theorem inductionUnit_whiskerRight_sigma (V W W' : C) [ExactPairing W W'] :
    inductionUnit X' V h ▷ W ≫ sigma X' V h W W' =
      unitPush V W W' ≫ W ◁ iota X' V h W W' := by
  rw [inductionUnit, ← Category.assoc (λ_ V).inv, comp_whiskerRight, Category.assoc,
    iota_whiskerRight_sigma X' V h W W' (𝟙_ C) (𝟙_ C), braidComp,
    ← iota_leftUnitor X' h W W', MonoidalCategory.whiskerLeft_comp]
  simp only [← Category.assoc]
  congr 1
  dsimp only [unitPush, pushR, dmap]
  monoidal

/-- Restricting along a canonical morphism the map out of the induction determined by `T ◁` the
unit gives the half-braiding of `T` moved through the summand. -/
theorem iota_adjHom_whiskerLeft_inductionUnit (V : C) {T : C} (b : HalfBraiding T)
    (b' : HalfBraiding (T ⊗ indObj X X' V)) (W W' : C) [ExactPairing W W']
    (hb' : (b'.β W).hom = (α_ _ _ _).hom ≫ T ◁ sigma X' V h W W' ≫ (α_ _ _ _).inv ≫
      (b.β W).hom ▷ indObj X X' V ≫ (α_ _ _ _).hom) :
    iota X' (T ⊗ V) h W W' ≫ adjHom (X := X) X' (T ⊗ V) b' (T ◁ inductionUnit X' V h) =
      (summandShift b V W W').hom ≫ T ◁ iota X' V h W W' := by
  rw [iota_adjHom (X := X) X' h b' _ W W', adjComp, hb']
  calc
    _ = 𝟙 _ ⊗≫ W' ◁ T ◁ (inductionUnit X' V h ▷ W ≫ sigma X' V h W W') ⊗≫
          W' ◁ (b.β W).hom ▷ indObj X X' V ⊗≫ ε_ W W' ▷ (T ⊗ indObj X X' V) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ W' ◁ T ◁ unitPush V W W' ⊗≫
          W' ◁ ((T ⊗ W) ◁ iota X' V h W W' ≫ (b.β W).hom ▷ indObj X X' V) ⊗≫
          ε_ W W' ▷ (T ⊗ indObj X X' V) ⊗≫ 𝟙 _ := by
      rw [inductionUnit_whiskerRight_sigma]; monoidal
    _ = 𝟙 _ ⊗≫ W' ◁ T ◁ unitPush V W W' ⊗≫
          W' ◁ (b.β W).hom ▷ (W' ⊗ V ⊗ W) ⊗≫
          (((W' ⊗ W) ⊗ T) ◁ iota X' V h W W' ≫ ε_ W W' ▷ T ▷ indObj X X' V) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (𝟙 _ ⊗≫ (W' ⊗ T) ◁ η_ W W' ⊗≫ W' ◁ (b.β W).hom ▷ W' ⊗≫
          ε_ W W' ▷ (T ⊗ W') ⊗≫ 𝟙 _ : W' ⊗ T ⟶ T ⊗ W') ▷ (V ⊗ W) ⊗≫
          T ◁ iota X' V h W W' := by
      rw [whisker_exchange]; dsimp only [unitPush]; monoidal
    _ = _ := by
      rw [← halfBraiding_inv_eq_mate]; dsimp only [summandShift]; monoidal

/-- The map out of the induction determined by `T ◁` the unit is invertible. -/
theorem isIso_adjHom_whiskerLeft_inductionUnit (V : C) {T : C} (b : HalfBraiding T)
    (b' : HalfBraiding (T ⊗ indObj X X' V))
    (hb' : ∀ i, (b'.β (X i)).hom = (α_ _ _ _).hom ≫ T ◁ sigma X' V h (X i) (X' i) ≫
      (α_ _ _ _).inv ≫ (b.β (X i)).hom ▷ indObj X X' V ≫ (α_ _ _ _).hom) :
    IsIso (adjHom (X := X) X' (T ⊗ V) b' (T ◁ inductionUnit X' V h)) := by
  have hF : ∀ i, inj X X' (T ⊗ V) i ≫ adjHom (X := X) X' (T ⊗ V) b' (T ◁ inductionUnit X' V h) =
      (summandShift b V (X i) (X' i)).hom ≫ T ◁ inj X X' V i := fun i => by
    rw [← iota_family X' (T ⊗ V) h i, ← iota_family X' V h i]
    exact iota_adjHom_whiskerLeft_inductionUnit X' h V b b' (X i) (X' i) (hb' i)
  let g : T ⊗ indObj X X' V ⟶ indObj X X' (T ⊗ V) :=
    ∑ i, T ◁ prj X X' V i ≫ (summandShift b V (X i) (X' i)).inv ≫ inj X X' (T ⊗ V) i
  have hg : ∀ a, T ◁ inj X X' V a ≫ g =
      (summandShift b V (X a) (X' a)).inv ≫ inj X X' (T ⊗ V) a := fun a =>
    map_inj_desc X' V (tensorLeft T)
      (fun i => (summandShift b V (X i) (X' i)).inv ≫ inj X X' (T ⊗ V) i) a
  refine ⟨g, ?_, ?_⟩
  · refine map_indObj_hom_ext X' (T ⊗ V) (𝟭 C) fun i => ?_
    change inj X X' (T ⊗ V) i ≫ _ ≫ g = inj X X' (T ⊗ V) i ≫ 𝟙 _
    rw [← Category.assoc, hF i, Category.assoc, hg i, Iso.hom_inv_id_assoc, Category.comp_id]
  · refine map_indObj_hom_ext X' V (tensorLeft T) fun i => ?_
    change T ◁ inj X X' V i ≫ g ≫ _ = T ◁ inj X X' V i ≫ 𝟙 _
    rw [← Category.assoc, hg i, Category.assoc, hF i, Iso.inv_hom_id_assoc, Category.comp_id]

/-- The half-braiding of the induction is determined by the unit: `adjHom` of the unit is the
identity. -/
theorem adjHom_inductionUnit_self [RigidCategory C] (V : C) :
    adjHom (X := X) X' V (CenterInduction.halfBraiding X' V h) (inductionUnit X' V h) = 𝟙 _ := by
  have key := adjHom_inductionUnit X' h (CenterInduction.halfBraiding X' V h) (𝟙 _) fun i => by
    rw [id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_id, Category.comp_id]
    exact induction_β_hom X' V h (X i) (X' i)
  rwa [Category.comp_id] at key

/-- The induction of a morphism of `C`, restricted along a canonical morphism, is that morphism
whiskered. -/
theorem iota_adjHom_comp_inductionUnit [RigidCategory C] {V V' : C} (f : V ⟶ V') (W W' : C)
    [ExactPairing W W'] :
    iota X' V h W W' ≫
        adjHom (X := X) X' V (CenterInduction.halfBraiding X' V' h) (f ≫ inductionUnit X' V' h) =
      W' ◁ f ▷ W ≫ iota X' V' h W W' := by
  have h2 := iota_adjHom (X := X) X' h (CenterInduction.halfBraiding X' V' h) (inductionUnit X' V' h) W W'
  rw [adjHom_inductionUnit_self, Category.comp_id] at h2
  rw [iota_adjHom (X := X) X' h _ _ W W', h2, adjComp, adjComp]
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-! ### The projection on the summand of the unit -/

variable (u : ι) (e : X u ≅ 𝟙_ C)

/-- The projection of the induced object on the summand of the member isomorphic to the unit,
identified with `V`. -/
def kappa (V : C) : indObj X X' V ⟶ V :=
  prj X X' V u ≫ dmap V (rightMate (𝟙_ C) (𝟙_ C) (X u) (X' u) e.inv) e.hom ≫
    (λ_ (V ⊗ 𝟙_ C)).hom ≫ (ρ_ V).hom

omit [MonoidalPreadditive C] in
/-- The projection vanishes on the other summands. -/
theorem inj_kappa_of_ne (V : C) {i : ι} (hi : i ≠ u) :
    inj X X' V i ≫ kappa X' u e V = 0 := by
  classical
  rw [kappa, ← Category.assoc, biproduct.ι_π_ne _ hi, zero_comp]

omit [MonoidalPreadditive C] in
/-- The projection on its summand. -/
theorem inj_kappa (V : C) :
    inj X X' V u ≫ kappa X' u e V =
      dmap V (rightMate (𝟙_ C) (𝟙_ C) (X u) (X' u) e.inv) e.hom ≫
        (λ_ (V ⊗ 𝟙_ C)).hom ≫ (ρ_ V).hom := by
  classical
  rw [kappa, ← Category.assoc, biproduct.ι_π_self, Category.id_comp]

/-- The projection is natural. -/
theorem kappa_naturality [RigidCategory C] {V V' : C} (f : V ⟶ V') :
    adjHom (X := X) X' V (CenterInduction.halfBraiding X' V' h) (f ≫ inductionUnit X' V' h) ≫
      kappa X' u e V' = kappa X' u e V ≫ f := by
  refine map_indObj_hom_ext X' V (𝟭 C) fun i => ?_
  change inj X X' V i ≫ _ = inj X X' V i ≫ _
  rw [← Category.assoc, ← iota_family X' V h i, iota_adjHom_comp_inductionUnit X' h f,
    iota_family X' V' h i, iota_family X' V h i, Category.assoc,
    ← Category.assoc (inj X X' V i)]
  by_cases hi : i = u
  · subst hi
    rw [inj_kappa X' i e V', inj_kappa X' i e V, dmap_unit_natural]
    simp only [Category.assoc]
  · rw [inj_kappa_of_ne X' u e V' hi, inj_kappa_of_ne X' u e V hi, comp_zero, zero_comp]

/-- The unit of the induction followed by the projection is the identity. -/
theorem inductionUnit_kappa (V : C) : inductionUnit X' V h ≫ kappa X' u e V = 𝟙 V := by
  have h1 : iota X' V h (𝟙_ C) (𝟙_ C) =
      dmap V (rightMate (X u) (X' u) (𝟙_ C) (𝟙_ C) e.hom) e.inv ≫ inj X X' V u := by
    rw [← iota_family X' V h u]
    have key := iota_dinatural X' V h (X u) (X' u) (𝟙_ C) (𝟙_ C) e.hom
    calc iota X' V h (𝟙_ C) (𝟙_ C)
        = dmap V (𝟙 _) e.inv ≫ dmap V (𝟙 _) e.hom ≫ iota X' V h (𝟙_ C) (𝟙_ C) := by
          rw [dmap_comp_assoc, Category.id_comp, Iso.inv_hom_id, dmap_id, Category.id_comp]
      _ = _ := by
          rw [← key, dmap_comp_assoc, Category.id_comp, Category.comp_id]
  rw [inductionUnit, h1]
  simp only [Category.assoc]
  rw [inj_kappa X' u e V, dmap_comp_assoc, ← rightMate_comp (Y' := X' u), Iso.inv_hom_id,
    rightMate_id, dmap_id]
  monoidal

/-- The map determined by `T ◁` the unit is compatible with the projections. -/
theorem adjHom_whiskerLeft_kappa (V : C) {T : C} (b : HalfBraiding T)
    (b' : HalfBraiding (T ⊗ indObj X X' V))
    (hb' : ∀ i, (b'.β (X i)).hom = (α_ _ _ _).hom ≫ T ◁ sigma X' V h (X i) (X' i) ≫
      (α_ _ _ _).inv ≫ (b.β (X i)).hom ▷ indObj X X' V ≫ (α_ _ _ _).hom) :
    adjHom (X := X) X' (T ⊗ V) b' (T ◁ inductionUnit X' V h) ≫ T ◁ kappa X' u e V =
      kappa X' u e (T ⊗ V) := by
  refine map_indObj_hom_ext X' _ (𝟭 C) fun i => ?_
  change inj X X' _ i ≫ _ ≫ _ = inj X X' _ i ≫ _
  rw [← Category.assoc, ← iota_family X' (T ⊗ V) h i,
    iota_adjHom_whiskerLeft_inductionUnit X' h V b b' (X i) (X' i) (hb' i), iota_family,
    iota_family, Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
  by_cases hi : i = u
  · subst hi
    rw [inj_kappa X' i e V, inj_kappa X' i e]
    let p := rightMate (𝟙_ C) (𝟙_ C) (X i) (X' i) e.inv
    have hp : (b.β (X' i)).inv ≫ T ◁ p = p ▷ T ≫ (b.β (𝟙_ C)).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, HalfBraiding.naturality]
    have hu : (b.β (𝟙_ C)).inv = (λ_ T).hom ≫ (ρ_ T).inv := by
      rw [← cancel_epi (b.β (𝟙_ C)).hom, Iso.hom_inv_id, HalfBraiding.β_unit_hom]
      simp
    dsimp only [summandShift, dmap]
    calc
      _ = 𝟙 _ ⊗≫ ((b.β (X' i)).inv ≫ T ◁ p) ▷ (V ⊗ X i) ⊗≫ T ◁ V ◁ e.hom ⊗≫ 𝟙 _ := by
        monoidal
      _ = _ := by
        rw [hp, hu]; monoidal
  · rw [inj_kappa_of_ne X' u e V hi, inj_kappa_of_ne X' u e _ hi,
      MonoidalPreadditive.whiskerLeft_zero, comp_zero]

omit [Preadditive C] [MonoidalPreadditive C] [HasFiniteBiproducts C] [Fintype ι]
  [∀ i, ExactPairing (X i) (X' i)] in
/-- The coevaluation of `d` followed on the two new strands by morphisms to the unit factors
through the unit. -/
theorem unitPush_comp_dmap (d d' : C) [ExactPairing d d'] (p : d' ⟶ 𝟙_ C) (q : d ⟶ 𝟙_ C) :
    (λ_ d).inv ≫ unitPush (𝟙_ C) d d' ≫
        d ◁ (dmap (𝟙_ C) p q ≫ (λ_ (𝟙_ C ⊗ 𝟙_ C)).hom ≫ (ρ_ (𝟙_ C)).hom) ≫ (ρ_ d).hom =
      q ≫ η_ d d' ≫ d ◁ p ≫ (ρ_ d).hom := by
  dsimp only [unitPush, dmap]
  calc
    _ = 𝟙 _ ⊗≫ η_ d d' ▷ d ⊗≫ d ◁ (p ▷ d ≫ 𝟙_ C ◁ q) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (η_ d d' ▷ d ≫ (d ⊗ d') ◁ q) ⊗≫ d ◁ p ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [← whisker_exchange]; monoidal

/-- The loop of `d` formed by the unit, the half-braiding of the induction of `𝟙` and the
projection is a sum of morphisms through the unit object. -/
theorem exists_loop_eq_sum (d d' : C) [ExactPairing d d'] :
    ∃ (n : ℕ) (a : Fin n → (d ⟶ 𝟙_ C)) (c : Fin n → (𝟙_ C ⟶ d)),
      (λ_ d).inv ≫ inductionUnit X' (𝟙_ C) h ▷ d ≫ sigma X' (𝟙_ C) h d d' ≫
        d ◁ kappa X' u e (𝟙_ C) ≫ (ρ_ d).hom = ∑ j, a j ≫ c j := by
  obtain ⟨D⟩ := h.decomp d
  have hterm : ∀ j, ∃ (a : d ⟶ 𝟙_ C) (c : 𝟙_ C ⟶ d),
      (λ_ d).inv ≫ unitPush (𝟙_ C) d d' ≫
        d ◁ (dmap (𝟙_ C) (rightMate (X (D.idx j)) (X' (D.idx j)) d d' (D.ι j)) (D.π j) ≫
          inj X X' (𝟙_ C) (D.idx j) ≫ kappa X' u e (𝟙_ C)) ≫ (ρ_ d).hom = a ≫ c := by
    intro j
    rcases eq_or_ne (D.idx j) u with hj | hj
    · subst hj
      rw [inj_kappa X' (D.idx j) e, dmap_comp_assoc]
      exact ⟨_, _, unitPush_comp_dmap d d' _ _⟩
    · refine ⟨0, 0, ?_⟩
      rw [inj_kappa_of_ne X' u e _ hj]
      simp
  choose a c hac using hterm
  refine ⟨D.n, a, c, ?_⟩
  calc
    _ = (λ_ d).inv ≫ unitPush (𝟙_ C) d d' ≫
          d ◁ (iota X' (𝟙_ C) h d d' ≫ kappa X' u e (𝟙_ C)) ≫ (ρ_ d).hom := by
      rw [MonoidalCategory.whiskerLeft_comp, ← Category.assoc (inductionUnit X' (𝟙_ C) h ▷ d),
        inductionUnit_whiskerRight_sigma]
      simp only [Category.assoc]
    _ = _ := by
      rw [iota_eq_iotaOf X' (𝟙_ C) h D, iotaOf, Preadditive.sum_comp,
        CategoryTheory.whiskerLeft_sum, Preadditive.sum_comp, Preadditive.comp_sum,
        Preadditive.comp_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [Category.assoc]; exact hac j

end TensorCat.MoritaCentre
