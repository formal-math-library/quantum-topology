import Canon.Other.Proofs.Lemmas.Category.Center.Induction.Object

/-!
# Crossing through the unit

An object `X` sits in its induced object as the summand of the member isomorphic to the unit.
Seen from there, the induced half-braiding at `U` is the sum, over dual bases of the morphisms
between the unit and `U`, of the crossings through the unit.
-/

open CategoryTheory MonoidalCategory ExactPairing Limits Module

namespace Canon.DrinfeldCenter

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The crossing of `X` with `U` that passes through the unit. -/
def crossUnit (X : C) {U V : C} (g : 𝟙_ C ⟶ V) (f : U ⟶ 𝟙_ C) : X ⊗ U ⟶ V ⊗ X :=
  X ◁ f ≫ (ρ_ X).hom ≫ (λ_ X).inv ≫ g ▷ X

/-- A morphism before a crossing through the unit goes into its second part. -/
theorem whiskerLeft_comp_crossUnit (X : C) {U U' V : C} (a : U' ⟶ U) (g : 𝟙_ C ⟶ V)
    (f : U ⟶ 𝟙_ C) : X ◁ a ≫ crossUnit X g f = crossUnit X g (a ≫ f) := by
  simp [crossUnit]

/-- A morphism after a crossing through the unit goes into its first part. -/
theorem crossUnit_comp_whiskerRight (X : C) {U V V' : C} (a : V ⟶ V') (g : 𝟙_ C ⟶ V)
    (f : U ⟶ 𝟙_ C) : crossUnit X g f ≫ a ▷ X = crossUnit X (g ≫ a) f := by
  simp [crossUnit]

variable {k : Type*} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- Crossings through the unit, as a bilinear map. -/
def crossUnitHom (X U V : C) :
    (𝟙_ C ⟶ V) →ₗ[k] (U ⟶ 𝟙_ C) →ₗ[k] (X ⊗ U ⟶ V ⊗ X) :=
  LinearMap.mk₂ k (fun g f => crossUnit X g f)
    (fun g g' f => by simp [crossUnit])
    (fun c g f => by simp [crossUnit])
    (fun g f f' => by simp [crossUnit])
    (fun c g f => by simp [crossUnit])

/-- The bilinear map `crossUnitHom` is `crossUnit`. -/
@[simp]
theorem crossUnitHom_apply (X : C) {U V : C} (g : 𝟙_ C ⟶ V) (f : U ⟶ 𝟙_ C) :
    crossUnitHom (k := k) X U V g f = crossUnit X g f :=
  rfl

variable {ι : Type w} [Fintype ι] {s : ι → C} (h : IsSplittingFamily k s) {u : ι}
  (e : s u ≅ 𝟙_ C)

private noncomputable def crossMemberHom (X U V : C) :
    (s u ⟶ V) →ₗ[k] (U ⟶ s u) →ₗ[k] (X ⊗ U ⟶ V ⊗ X) :=
  (crossUnitHom X U V).compl₁₂ (Linear.leftComp k V e.inv) (Linear.rightComp k U e.hom)

omit [Fintype ι] in
@[simp]
private theorem crossMemberHom_apply (X : C) {U V : C} (g : s u ⟶ V) (f : U ⟶ s u) :
    crossMemberHom (k := k) e X U V g f = crossUnit X (e.inv ≫ g) (f ≫ e.hom) :=
  rfl

/-- The sum of the crossings of `X` with `U` through the copies of the unit in `U`. -/
noncomputable def unitSwap (X U : C) : X ⊗ U ⟶ U ⊗ X :=
  ∑ b, crossUnit X (e.inv ≫ h.incl U u b) (h.proj U u b ≫ e.hom)

/-- The crossing through the copies of the unit is natural. -/
theorem unitSwap_naturality (X : C) {U V : C} (f : U ⟶ V) :
    X ◁ f ≫ unitSwap h e X V = unitSwap h e X U ≫ f ▷ X := by
  have key := h.sum_natural f u (crossMemberHom e X U V)
  simp only [crossMemberHom_apply, Category.assoc] at key
  simp only [unitSwap, Preadditive.comp_sum, Preadditive.sum_comp, whiskerLeft_comp_crossUnit,
    crossUnit_comp_whiskerRight, Category.assoc, key]

/-- At the member isomorphic to the unit `unitSwap` is one crossing through the unit. -/
theorem unitSwap_self (X : C) : unitSwap h e X (s u) = crossUnit X e.inv e.hom := by
  have hterm : ∀ b, crossUnit X (e.inv ≫ h.incl (s u) u b) (h.proj (s u) u b ≫ e.hom) =
      crossUnit X e.inv ((h.proj (s u) u b ≫ h.incl (s u) u b) ≫ e.hom) := fun b => by
    obtain ⟨c, hc⟩ := h.exists_smul u (h.incl (s u) u b)
    simp only [hc, Linear.comp_smul, Linear.smul_comp, Category.comp_id]
    simp [crossUnit]
  have htot := h.total (s u)
  rw [Finset.sum_eq_single u (fun j _ hj => Finset.sum_eq_zero fun b _ => by
    rw [h.eq_zero j u hj (h.incl (s u) j b), comp_zero]) (by simp)] at htot
  simp only [unitSwap, hterm, ← crossUnitHom_apply (k := k), ← map_sum, ← Preadditive.sum_comp,
    htot, Category.id_comp]

omit [MonoidalLinear k C] in
/-- At every other member `unitSwap` vanishes. -/
theorem unitSwap_of_ne (X : C) {i : ι} (hi : i ≠ u) : unitSwap h e X (s i) = 0 :=
  Finset.sum_eq_zero fun b _ => by
    simp [crossUnit, h.eq_zero u i hi.symm (h.incl (s i) u b)]

variable [RightRigidCategory C] [HasFiniteBiproducts C]

/-- The dual of the member isomorphic to the unit mapped to the unit. -/
private noncomputable def dualToUnit : ((s u)ᘁ : C) ⟶ 𝟙_ C :=
  (ρ_ _).inv ≫ ((s u)ᘁ : C) ◁ e.inv ≫ ε_ (s u) ((s u)ᘁ : C)

private noncomputable def dualOfUnit : 𝟙_ C ⟶ ((s u)ᘁ : C) :=
  η_ (s u) ((s u)ᘁ : C) ≫ e.hom ▷ ((s u)ᘁ : C) ≫ (λ_ _).hom

omit [Preadditive C] [MonoidalPreadditive C] [HasFiniteBiproducts C] [Fintype ι] in
@[reassoc]
private theorem dualOfUnit_dualToUnit : dualOfUnit e ≫ dualToUnit e = 𝟙 _ := by
  calc
    _ = 𝟙 _ ⊗≫ η_ (s u) ((s u)ᘁ : C) ⊗≫
        (e.hom ▷ (((s u)ᘁ : C) ⊗ 𝟙_ C) ≫ 𝟙_ C ◁ (((s u)ᘁ : C) ◁ e.inv)) ⊗≫
        ε_ (s u) ((s u)ᘁ : C) ⊗≫ 𝟙 _ := by
      dsimp only [dualOfUnit, dualToUnit]; monoidal
    _ = 𝟙 _ ⊗≫ (η_ (s u) ((s u)ᘁ : C) ▷ 𝟙_ C ≫ (s u ⊗ ((s u)ᘁ : C)) ◁ e.inv) ⊗≫
        (e.hom ▷ (((s u)ᘁ : C) ⊗ s u) ≫ 𝟙_ C ◁ ε_ (s u) ((s u)ᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ e.inv ⊗≫ (η_ (s u) ((s u)ᘁ : C) ▷ s u ⊗≫ s u ◁ ε_ (s u) ((s u)ᘁ : C)) ⊗≫
        e.hom ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, ← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (e.inv ≫ e.hom) ⊗≫ 𝟙 _ := by rw [evaluation_coevaluation'']; monoidal
    _ = _ := by rw [e.inv_hom_id]; monoidal

omit [Preadditive C] [MonoidalPreadditive C] [HasFiniteBiproducts C] [Fintype ι] in
private theorem dualOfUnit_mateProj {U : C} (p : U ⊗ s u ⟶ s u) :
    dualOfUnit e ▷ U ≫ mateProj p ≫ dualToUnit e =
      (λ_ U).hom ≫ (ρ_ U).inv ≫ U ◁ e.inv ≫ p ≫ e.hom := by
  calc
    _ = 𝟙 _ ⊗≫ dualOfUnit e ▷ U ⊗≫
        (mateProj p ▷ 𝟙_ C ≫ ((s u)ᘁ : C) ◁ e.inv) ⊗≫ ε_ (s u) ((s u)ᘁ : C) ⊗≫ 𝟙 _ := by
      dsimp only [dualToUnit]; monoidal
    _ = 𝟙 _ ⊗≫ dualOfUnit e ▷ U ⊗≫ (((s u)ᘁ : C) ⊗ U) ◁ e.inv ⊗≫
        (mateProj p ▷ s u ≫ ε_ (s u) ((s u)ᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ dualOfUnit e ▷ U ⊗≫
        ((s u)ᘁ : C) ◁ ((ρ_ U).inv ≫ U ◁ e.inv ≫ p ≫ e.hom ≫ e.inv) ⊗≫
        ε_ (s u) ((s u)ᘁ : C) ⊗≫ 𝟙 _ := by
      rw [mateProj_whiskerRight_ev, e.hom_inv_id]; monoidal
    _ = 𝟙 _ ⊗≫ (dualOfUnit e ▷ U ≫
        ((s u)ᘁ : C) ◁ ((ρ_ U).inv ≫ U ◁ e.inv ≫ p ≫ e.hom)) ⊗≫ dualToUnit e ⊗≫ 𝟙 _ := by
      dsimp only [dualToUnit]; monoidal
    _ = 𝟙 _ ⊗≫ ((ρ_ U).inv ≫ U ◁ e.inv ≫ p ≫ e.hom) ⊗≫
        (dualOfUnit e ≫ dualToUnit e) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [dualOfUnit_dualToUnit]; monoidal

variable (X : C)

/-- The embedding of `X` in its induced object. -/
noncomputable def unitIncl : X ⟶ inductionCarrier s X :=
  ((λ_ X).inv ≫ e.inv ▷ X ≫ (ρ_ _).inv ≫ (s u ⊗ X) ◁ dualOfUnit e) ≫
    biproduct.ι (fun i => inductionSummand X s i) u

/-- The projection of the induced object of `X` onto `X`. -/
noncomputable def unitProj : inductionCarrier s X ⟶ X :=
  biproduct.π (fun i => inductionSummand X s i) u ≫
    (s u ⊗ X) ◁ dualToUnit e ≫ (ρ_ _).hom ≫ e.hom ▷ X ≫ (λ_ X).hom

omit [MonoidalPreadditive C] in
/-- The object `X` is a retract of its induced object. -/
@[reassoc]
theorem unitIncl_unitProj : unitIncl e X ≫ unitProj e X = 𝟙 X := by
  simp only [unitIncl, unitProj, Category.assoc, biproduct.ι_π_self_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, dualOfUnit_dualToUnit]
  simp

include h in
/-- On the summand at the unit, projecting to `X` and embedding back changes nothing. -/
theorem ι_unitProj_unitIncl (h1 : 𝟙 (𝟙_ C) ≠ 0) :
    biproduct.ι (fun i => inductionSummand X s i) u ≫ unitProj e X ≫ unitIncl e X =
      biproduct.ι (fun i => inductionSummand X s i) u := by
  obtain ⟨μ, hμ⟩ := h.exists_smul_rightDual u (dualToUnit e ≫ dualOfUnit e)
  have h2 : μ • 𝟙 (𝟙_ C) = (1 : k) • 𝟙 (𝟙_ C) := by
    have := congrArg (fun m => dualOfUnit e ≫ m ≫ dualToUnit e) hμ
    simp only [Category.assoc, dualOfUnit_dualToUnit,
      Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id] at this
    rw [one_smul]
    exact this.symm
  have hd : dualToUnit e ≫ dualOfUnit e = 𝟙 _ := by
    rw [hμ, smul_left_injective k h1 h2, one_smul]
  simp only [unitIncl, unitProj, Category.assoc, biproduct.ι_π_self_assoc, Iso.hom_inv_id_assoc,
    hom_inv_whiskerRight_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, hd]
  simp

/-- Seen from `X` the induced half-braiding is `unitSwap`. -/
theorem unitIncl_braiding_unitProj (ψ : ∀ i, s i ≅ (((s i)ᘁ)ᘁ : C))
    {δ : ι → k} (h1 : 𝟙 (𝟙_ C) ≠ 0)
    (hδ : ∀ i, rightQuantumTrace (ψ i).inv = δ i • 𝟙 (𝟙_ C)) (hδ0 : ∀ i, δ i ≠ 0) (U : C) :
    unitIncl e X ▷ U ≫ ((inductionObj h ψ δ X h1 hδ hδ0).2.β U).hom ≫ U ◁ unitProj e X =
      unitSwap h e X U := by
  classical
  have hblock : ((λ_ X).inv ≫ e.inv ▷ X ≫ (ρ_ _).inv ≫ (s u ⊗ X) ◁ dualOfUnit e) ▷ U ≫
      inductionBlock h X U u u ≫
        U ◁ ((s u ⊗ X) ◁ dualToUnit e ≫ (ρ_ _).hom ≫ e.hom ▷ X ≫ (λ_ X).hom) =
      unitSwap h e X U := by
    have hterm : ∀ (g : s u ⟶ U ⊗ s u) (p : U ⊗ s u ⟶ s u),
        ((λ_ X).inv ≫ e.inv ▷ X ≫ (ρ_ _).inv ≫ (s u ⊗ X) ◁ dualOfUnit e) ▷ U ≫
          strand X g (mateProj p) ≫
            U ◁ ((s u ⊗ X) ◁ dualToUnit e ≫ (ρ_ _).hom ≫ e.hom ▷ X ≫ (λ_ X).hom) =
        crossUnit X (e.inv ≫ g ≫ U ◁ e.hom ≫ (ρ_ U).hom)
          (((ρ_ U).inv ≫ U ◁ e.inv ≫ p) ≫ e.hom) := by
      intro g p
      calc
        _ = 𝟙 _ ⊗≫ e.inv ▷ (X ⊗ U) ⊗≫
            ((s u ⊗ X) ◁ (dualOfUnit e ▷ U) ≫ g ▷ X ▷ (((s u)ᘁ : C) ⊗ U)) ⊗≫
            ((U ⊗ s u) ⊗ X) ◁ (mateProj p ≫ dualToUnit e) ⊗≫
            (U ◁ e.hom) ▷ X ▷ 𝟙_ C ⊗≫ 𝟙 _ := by
          simp only [strand, tensorHom_def, Iso.trans_hom, whiskerRightIso_hom]
          monoidal
        _ = 𝟙 _ ⊗≫ (e.inv ≫ g) ▷ (X ⊗ U) ⊗≫
            (((U ⊗ s u) ⊗ X) ◁ (dualOfUnit e ▷ U ≫ mateProj p ≫ dualToUnit e) ≫
              (U ◁ e.hom) ▷ X ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; monoidal
        _ = 𝟙 _ ⊗≫ (e.inv ≫ g ≫ U ◁ e.hom ≫ (ρ_ U).hom) ▷ (X ⊗ U) ⊗≫
            (U ⊗ X) ◁ (dualOfUnit e ▷ U ≫ mateProj p ≫ dualToUnit e) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; monoidal
        _ = 𝟙 _ ⊗≫ ((e.inv ≫ g ≫ U ◁ e.hom ≫ (ρ_ U).hom) ▷ (X ⊗ U) ≫
            U ◁ (X ◁ ((ρ_ U).inv ≫ U ◁ e.inv ≫ p ≫ e.hom))) ⊗≫ 𝟙 _ := by
          rw [dualOfUnit_mateProj]; monoidal
        _ = _ := by
          rw [← whisker_exchange]
          dsimp only [crossUnit]
          monoidal
    have key := h.sum_natural (U ◁ e.hom ≫ (ρ_ U).hom) u
      ((crossMemberHom e X U U).compl₂
        (Linear.leftComp k (s u) ((ρ_ U).inv ≫ U ◁ e.inv)))
    simp only [LinearMap.compl₂_apply, crossMemberHom_apply, Linear.leftComp_apply,
      Category.assoc] at key
    simp only [inductionBlock, Preadditive.sum_comp, Preadditive.comp_sum, hterm, Category.assoc]
    rw [key]
    simp [unitSwap]
  have hl : ∀ j, U ◁ biproduct.ι (fun i => inductionSummand X s i) j ≫
      U ◁ biproduct.π (fun i => inductionSummand X s i) u =
        U ◁ (biproduct.ι (fun i => inductionSummand X s i) j ≫ biproduct.π _ u) := fun j =>
    (MonoidalCategory.whiskerLeft_comp _ _ _).symm
  have hr : ∀ i, biproduct.ι (fun i => inductionSummand X s i) u ▷ U ≫
      biproduct.π (fun i => inductionSummand X s i) i ▷ U =
        (biproduct.ι (fun i => inductionSummand X s i) u ≫ biproduct.π _ i) ▷ U := fun i =>
    (comp_whiskerRight _ _ _).symm
  simp only [inductionObj, unitIncl, unitProj, comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
  simp only [reassoc_of% hl, reassoc_of% hr]
  rw [Finset.sum_eq_single u, Finset.sum_eq_single u]
  · simpa using hblock
  · intro j _ hj
    simp [biproduct.ι_π_ne _ hj]
  · simp
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [biproduct.ι_π_ne _ hi.symm]
  · simp

end Canon.DrinfeldCenter
