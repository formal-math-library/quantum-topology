import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Canon.Lemmas.MainEquivalence.Deformations.CoefficientSquares
import Canon.Lemmas.MainEquivalence.Deformations.FibreIntegrals

/-!
# Commuting operators with coefficients

Two operators `N ⟶ N ⊗ L` and `N ⟶ N ⊗ L'` of a braided category commute if their two composites
agree up to the exchange of `L` and `L'`.  This is kept by braided functors, by the Leibniz rule and
by integrals.  So for an operator `g` with coefficients in `T` and two maps `κ : W T ⟶ L` and
`κ' : W T ⟶ L'` the operators that `g` gives with coefficients in `L` and `L'` commute, as soon as
this holds before an integral, or before a change of base.

## Main definitions and results

* `SatakeTheory.MainEquivalence.OperatorsCommute`: commuting operators.
* `SatakeTheory.MainEquivalence.CoefficientsCommute`: `κ` and `κ'` give commuting operators.
* `SatakeTheory.MainEquivalence.CoefficientsCommute.leibniz`: the Leibniz rule.
* `SatakeTheory.MainEquivalence.CoefficientsCommute.baseChange`
* `SatakeTheory.MainEquivalence.CoefficientsCommute.of_universal`: integrals.
-/

noncomputable section

open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

section Braided

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] {M N L L' : C}

/-- Two operators with coefficients **commute** up to the exchange of the coefficients. -/
def OperatorsCommute (x : N ⟶ N ⊗ L) (y : N ⟶ N ⊗ L') : Prop :=
  x ≫ y ▷ L = y ≫ x ▷ L' ≫ (α_ _ _ _).hom ≫ N ◁ (β_ L L').hom ≫ (α_ _ _ _).inv

/-- Conjugate operators. -/
theorem OperatorsCommute.conj {x : N ⟶ N ⊗ L} {y : N ⟶ N ⊗ L'} (h : OperatorsCommute x y)
    (e : M ≅ N) : OperatorsCommute (e.hom ≫ x ≫ e.inv ▷ L) (e.hom ≫ y ≫ e.inv ▷ L') := by
  unfold OperatorsCommute at h ⊢
  have h' := congrArg (fun f ↦ e.hom ≫ f ≫ e.inv ▷ L' ▷ L) h
  simp only [assoc] at h'
  have h₁ : (e.inv ▷ L) ▷ L' ≫ (α_ _ _ _).hom ≫ M ◁ (β_ L L').hom ≫ (α_ _ _ _).inv =
      (α_ _ _ _).hom ≫ N ◁ (β_ L L').hom ≫ (α_ _ _ _).inv ≫ (e.inv ▷ L') ▷ L := by
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, associator_inv_naturality_left]
  simp only [assoc, comp_whiskerRight, inv_hom_whiskerRight_assoc, h₁]
  exact h'

/-- Operators on the second factor. -/
theorem OperatorsCommute.leibnizRight {x : N ⟶ N ⊗ L} {y : N ⟶ N ⊗ L'} (h : OperatorsCommute x y) :
    OperatorsCommute (leibnizRight (𝟙 M) x) (leibnizRight (𝟙 M) y) := by
  unfold OperatorsCommute at h ⊢
  have h' := congrArg (fun f ↦ M ◁ f ≫ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ▷ L) h
  simp only [leibnizRight_id, comp_whiskerRight, assoc, MonoidalCategory.whiskerLeft_comp] at h' ⊢
  rw [← associator_inv_naturality_middle_assoc, ← associator_inv_naturality_middle_assoc, h']
  simp

/-- Operators on different factors. -/
theorem operatorsCommute_leibnizLeft_leibnizRight (x : M ⟶ M ⊗ L) (y : N ⟶ N ⊗ L') :
    OperatorsCommute (leibnizLeft x (𝟙 N)) (leibnizRight (𝟙 M) y) := by
  have hx : leibnizLeft x (𝟙 N) = x ▷ N ≫ (α_ M L N).hom ≫ M ◁ (β_ L N).hom ≫ (α_ M N L).inv := by
    rw [leibnizLeft, tensorμ]
    simp [tensorHom_def]
  have hy : M ◁ (β_ L N).hom ≫ (α_ M N L).inv ≫ (M ◁ y) ▷ L = M ◁ L ◁ y ≫
      M ◁ (β_ L (N ⊗ L')).hom ≫ (α_ M (N ⊗ L') L).inv := by
    rw [← associator_inv_naturality_middle, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, BraidedCategory.braiding_naturality_right]
  unfold OperatorsCommute
  rw [hx, leibnizRight_id, comp_whiskerRight, assoc, assoc, assoc, reassoc_of% hy,
    ← associator_naturality_right_assoc, ← whisker_exchange_assoc,
    BraidedCategory.braiding_tensor_right_hom]
  simp

end Braided

section Symmetric

variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C] {M N L L' : C}

/-- Commuting operators commute. -/
theorem OperatorsCommute.symm {x : N ⟶ N ⊗ L} {y : N ⟶ N ⊗ L'} (h : OperatorsCommute x y) :
    OperatorsCommute y x := by
  unfold OperatorsCommute at h ⊢
  rw [reassoc_of% h]
  simp [← MonoidalCategory.whiskerLeft_comp_assoc]

variable [Preadditive C] [MonoidalPreadditive C]

/-- Sums of operators. -/
theorem OperatorsCommute.add {x x' : N ⟶ N ⊗ L} {y : N ⟶ N ⊗ L'} (h : OperatorsCommute x y)
    (h' : OperatorsCommute x' y) : OperatorsCommute (x + x') y := by
  unfold OperatorsCommute at h h' ⊢
  rw [Preadditive.add_comp, h, h', MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp,
    Preadditive.comp_add]

/-- **The Leibniz rule** gives commuting operators. -/
theorem OperatorsCommute.leibniz {x : M ⟶ M ⊗ L} {y : M ⟶ M ⊗ L'} (h : OperatorsCommute x y)
    {x' : N ⟶ N ⊗ L} {y' : N ⟶ N ⊗ L'} (h' : OperatorsCommute x' y') :
    OperatorsCommute (leibniz (𝟙 M) x (𝟙 N) x') (leibniz (𝟙 M) y (𝟙 N) y') := by
  have h₁ : OperatorsCommute (leibnizLeft x (𝟙 N)) (leibnizLeft y (𝟙 N)) := by
    rw [leibnizLeft_id_eq, leibnizLeft_id_eq]
    exact h.leibnizRight.conj (β_ M N)
  exact ((h₁.add (operatorsCommute_leibnizLeft_leibnizRight y x').symm).symm.add
    ((operatorsCommute_leibnizLeft_leibnizRight x y').add h'.leibnizRight).symm).symm

end Symmetric

section Functors

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  [BraidedCategory C] [BraidedCategory D] {N L L' : C} {x : N ⟶ N ⊗ L} {y : N ⟶ N ⊗ L'}

/-- Braided functors keep the exchange of the coefficients. -/
theorem map_exchange_comp_δ (W : C ⥤ D) [W.Braided] (N L L' : C) :
    W.map ((α_ N L L').hom ≫ N ◁ (β_ L L').hom ≫ (α_ N L' L).inv) ≫ δ W (N ⊗ L') L ≫
        δ W N L' ▷ W.obj L =
      δ W (N ⊗ L) L' ≫ δ W N L ▷ W.obj L' ≫ (α_ _ _ _).hom ≫ W.obj N ◁ (β_ _ _).hom ≫
        (α_ _ _ _).inv := by
  have hβ : δ W L L' ≫ (β_ _ _).hom = W.map (β_ L L').hom ≫ δ W L' L := by
    rw [Functor.map_braiding]
    simp
  rw [Functor.OplaxMonoidal.associativity_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hβ,
    MonoidalCategory.whiskerLeft_comp_assoc, δ_natural_right_assoc,
    Functor.OplaxMonoidal.associativity_inv]
  simp only [Functor.map_comp, assoc]

omit [BraidedCategory C] [BraidedCategory D] in
/-- The composite of two maps with coefficients. -/
theorem withCoefficients_comp_withCoefficients (W : C ⥤ D) [W.Monoidal] {M N P L L' : C}
    (x : M ⟶ N ⊗ L) (y : N ⟶ P ⊗ L') {E E' : D} (a : W.obj L ⟶ E) (b : W.obj L' ⟶ E') :
    withCoefficients W x a ≫ withCoefficients W y b ▷ E =
      W.map (x ≫ y ▷ L) ≫ δ W _ _ ≫ δ W _ _ ▷ _ ≫ (W.obj P ◁ b ⊗ₘ a) := by
  simp only [withCoefficients, Functor.map_comp, assoc, comp_whiskerRight, tensorHom_def,
    δ_natural_left_assoc, whisker_exchange_assoc, whisker_exchange]

/-- Braided functors keep commuting operators. -/
theorem OperatorsCommute.withCoefficients (h : OperatorsCommute x y) (W : C ⥤ D) [W.Braided]
    {P P' : D} (a : W.obj L ⟶ P) (b : W.obj L' ⟶ P') :
    OperatorsCommute (withCoefficients W x a) (withCoefficients W y b) := by
  unfold OperatorsCommute at h ⊢
  have h' := withCoefficients_comp_withCoefficients W y x b a
  rw [withCoefficients_comp_withCoefficients, reassoc_of% h', h, ← assoc y, W.map_comp, assoc]
  congr 1
  rw [reassoc_of% map_exchange_comp_δ W N L L']
  congr 2
  have hβ : (β_ (W.obj L) (W.obj L')).hom ≫ b ▷ W.obj L ≫ P' ◁ a =
      a ▷ W.obj L' ≫ P ◁ b ≫ (β_ P P').hom := by
    rw [BraidedCategory.braiding_naturality_right, BraidedCategory.braiding_naturality_left_assoc,
      whisker_exchange]
  have h₁ := congrArg (fun f ↦ (α_ _ _ _).hom ≫ W.obj N ◁ f ≫ (α_ _ _ _).inv) hβ
  simp only [MonoidalCategory.whiskerLeft_comp, assoc] at h₁
  simpa only [tensorHom_def, assoc, whisker_assoc, tensor_whiskerLeft, Iso.inv_hom_id_assoc]

variable {M : D} {Q : C ⥤ D} [Q.Braided] {η : M ⟶ Q.obj N} (hη : Q.IsUniversalArrowTo η)

include hη

/-- Commuting operators on an integral. -/
theorem OperatorsCommute.of_universal {x₀ : M ⟶ M ⊗ Q.obj L} {y₀ : M ⟶ M ⊗ Q.obj L'}
    (h : OperatorsCommute x₀ y₀)
    (hx : η ≫ MainEquivalence.withCoefficients Q x (𝟙 _) = x₀ ≫ η ▷ _)
    (hy : η ≫ MainEquivalence.withCoefficients Q y (𝟙 _) = y₀ ≫ η ▷ _) : OperatorsCommute x y := by
  have hc {l l' : C} {x : N ⟶ N ⊗ l} {y : N ⟶ N ⊗ l'} {x₀ : M ⟶ M ⊗ Q.obj l}
      {y₀ : M ⟶ M ⊗ Q.obj l'} (hx : η ≫ MainEquivalence.withCoefficients Q x (𝟙 _) = x₀ ≫ η ▷ _)
      (hy : η ≫ MainEquivalence.withCoefficients Q y (𝟙 _) = y₀ ≫ η ▷ _) :
      η ≫ Q.map (x ≫ y ▷ l) ≫ δ Q _ _ ≫ δ Q _ _ ▷ _ = x₀ ≫ y₀ ▷ _ ≫ (η ▷ _) ▷ _ := by
    have h' := withCoefficients_comp_withCoefficients Q x y (𝟙 _) (𝟙 _)
    rw [whiskerLeft_id, id_tensorHom_id, comp_id] at h'
    rw [← h', reassoc_of% hx, ← comp_whiskerRight, hy, comp_whiskerRight]
  unfold OperatorsCommute at h ⊢
  refine (hη _).1 ?_
  rw [← cancel_mono (δ Q _ _ ≫ δ Q _ _ ▷ _), assoc, assoc, hc hx hy, reassoc_of% h,
    ← assoc y, Q.map_comp, assoc, map_exchange_comp_δ Q N L L', reassoc_of% hc hy hx]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, associator_inv_naturality_left]

end Functors

section Coefficients

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

/-- Monoidal transformations and maps with coefficients. -/
theorem app_comp_withCoefficients {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] (e : F ⟶ G)
    [NatTrans.IsMonoidal e] {M N t : C} {L : D} (h : M ⟶ N ⊗ t) (κ : G.obj t ⟶ L) :
    e.app M ≫ withCoefficients G h κ = withCoefficients F h (e.app t ≫ κ) ≫ e.app N ▷ L := by
  have h₁ : e.app (N ⊗ t) ≫ δ G N t = δ F N t ≫ (e.app N ⊗ₘ e.app t) := by
    rw [← cancel_epi (μ F N t), Functor.Monoidal.μ_δ_assoc,
      reassoc_of% (NatTrans.IsMonoidal.tensor (τ := e) N t), Functor.Monoidal.μ_δ, comp_id]
  simp only [withCoefficients, assoc, ← e.naturality_assoc, reassoc_of% h₁, tensorHom_def,
    MonoidalCategory.whiskerLeft_comp, whisker_exchange, whisker_exchange_assoc]

variable [BraidedCategory D] (W : C ⥤ D) [W.Monoidal] {N T : C} {L L' : D}

/-- Two maps `κ` and `κ'` of the coefficients **commute on an operator** if they give commuting
operators with coefficients. -/
def CoefficientsCommute (g : N ⟶ N ⊗ T) (κ : W.obj T ⟶ L) (κ' : W.obj T ⟶ L') : Prop :=
  OperatorsCommute (withCoefficients W g κ) (withCoefficients W g κ')

variable {W} in
/-- All coefficients commute on zero. -/
theorem coefficientsCommute_zero [Preadditive C] [Preadditive D] [W.Additive] (κ : W.obj T ⟶ L)
    (κ' : W.obj T ⟶ L') : CoefficientsCommute W (0 : N ⟶ N ⊗ T) κ κ' := by
  simp [CoefficientsCommute, OperatorsCommute, withCoefficients]

end Coefficients

section Leibniz

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  [BraidedCategory C] [SymmetricCategory D] [Preadditive C] [Preadditive D]
  [MonoidalPreadditive D] {W : C ⥤ D} [W.Braided] [W.Additive] {M N T : C} {L L' : D}

omit [MonoidalPreadditive D] in
/-- Maps with coefficients that the Leibniz rule gives. -/
theorem withCoefficients_leibniz (g : M ⟶ M ⊗ T) (g' : N ⟶ N ⊗ T) (κ : W.obj T ⟶ L) :
    withCoefficients W (leibniz (𝟙 M) g (𝟙 N) g') κ = δ W M N ≫
      leibniz (𝟙 _) (withCoefficients W g κ) (𝟙 _) (withCoefficients W g' κ) ≫ μ W M N ▷ L := by
  have h₁ := withCoefficients_leibnizLeft W g (𝟙 N) κ
  have h₂ := withCoefficients_leibnizRight W (𝟙 M) g' κ
  rw [W.map_id] at h₁ h₂
  rw [leibniz, leibniz, Preadditive.add_comp, Preadditive.comp_add, ← h₁, ← h₂, withCoefficients,
    W.map_add, Preadditive.add_comp]
  rfl

/-- **The Leibniz rule** for coefficients that commute. -/
theorem CoefficientsCommute.leibniz {g : M ⟶ M ⊗ T} {κ : W.obj T ⟶ L} {κ' : W.obj T ⟶ L'}
    (h : CoefficientsCommute W g κ κ') {g' : N ⟶ N ⊗ T} (h' : CoefficientsCommute W g' κ κ') :
    CoefficientsCommute W (leibniz (𝟙 M) g (𝟙 N) g') κ κ' := by
  unfold CoefficientsCommute
  rw [withCoefficients_leibniz, withCoefficients_leibniz]
  exact (OperatorsCommute.leibniz h h').conj (Functor.Monoidal.μIso W M N).symm

end Leibniz

section Squares

variable {K K' C C' : Type*} [Category* K] [Category* K'] [Category* C] [Category* C']
  [MonoidalCategory K] [MonoidalCategory K'] [MonoidalCategory C] [MonoidalCategory C']
  [BraidedCategory C] [BraidedCategory C'] {W : K ⥤ C} [W.Monoidal] {W' : K' ⥤ C'} [W'.Monoidal]
  {U : K ⥤ K'} [U.Monoidal] {G : C ⥤ C'} [G.Braided] (e : U ⋙ W' ≅ W ⋙ G)
  [NatTrans.IsMonoidal e.hom] {N t : K} {L L' : C}

/-- Coefficients that commute on an operator **change base**. -/
theorem CoefficientsCommute.baseChange {θ : N ⟶ N ⊗ t} {κ : W.obj t ⟶ L} {κ' : W.obj t ⟶ L'}
    (h : CoefficientsCommute W θ κ κ') {t' : K'} {τ : U.obj t ⟶ t'} {P P' : C'} {l : G.obj L ⟶ P}
    {l' : G.obj L' ⟶ P'} {κ₁ : W'.obj t' ⟶ P} {κ₁' : W'.obj t' ⟶ P'}
    (h₁ : W'.map τ ≫ κ₁ = e.hom.app t ≫ G.map κ ≫ l)
    (h₁' : W'.map τ ≫ κ₁' = e.hom.app t ≫ G.map κ' ≫ l') :
    CoefficientsCommute W' (withCoefficients U θ τ) κ₁ κ₁' := by
  have key {Q : C} {κ : W.obj t ⟶ Q} {P : C'} {l : G.obj Q ⟶ P} {κ₁ : W'.obj t' ⟶ P}
      (h₁ : W'.map τ ≫ κ₁ = e.hom.app t ≫ G.map κ ≫ l) :
      withCoefficients W' (withCoefficients U θ τ) κ₁ =
        (e.app N).hom ≫ withCoefficients G (withCoefficients W θ κ) l ≫ (e.app N).inv ▷ P := by
    have h := app_comp_withCoefficients e.hom θ (G.map κ ≫ l)
    rw [withCoefficients_comp, withCoefficients_comp, h₁, Iso.app_hom, reassoc_of% h,
      ← comp_whiskerRight, Iso.app_inv, Iso.hom_inv_id_app]
    simp
  unfold CoefficientsCommute at h ⊢
  rw [key h₁, key h₁']
  exact (h.withCoefficients G l l').conj (e.app N)

/-- Coefficients that commute on an operator commute on its **integral**. -/
theorem CoefficientsCommute.of_universal {M : K'} {η : M ⟶ U.obj N}
    (hη : G.IsUniversalArrowTo (W'.map η ≫ e.hom.app N)) {x : M ⟶ M ⊗ U.obj t} {g : N ⟶ N ⊗ t}
    (hg : η ≫ withCoefficients U g (𝟙 _) = x ≫ η ▷ _) {κ : W.obj t ⟶ L} {κ' : W.obj t ⟶ L'}
    (h : CoefficientsCommute W' x (e.hom.app t ≫ G.map κ) (e.hom.app t ≫ G.map κ')) :
    CoefficientsCommute W g κ κ' := by
  have key {Q : C} (κ : W.obj t ⟶ Q) : (W'.map η ≫ e.hom.app N) ≫
      withCoefficients G (withCoefficients W g κ) (𝟙 _) =
        withCoefficients W' x (e.hom.app t ≫ G.map κ) ≫ (W'.map η ≫ e.hom.app N) ▷ _ := by
    rw [withCoefficients_comp, assoc, app_comp_withCoefficients, comp_id, comp_whiskerRight,
      ← assoc (withCoefficients W' x _), withCoefficients_comp_whiskerRight, ← hg,
      ← map_comp_withCoefficients, assoc, withCoefficients_comp, W'.map_id]
    exact congrArg (fun f ↦ W'.map η ≫ withCoefficients (U ⋙ W') g f ≫ _) (id_comp _).symm
  exact OperatorsCommute.of_universal hη h (key κ) (key κ')

omit [MonoidalCategory K] [MonoidalCategory K'] [MonoidalCategory C] [MonoidalCategory C']
  [BraidedCategory C] [BraidedCategory C'] [W.Monoidal] [W'.Monoidal] [U.Monoidal] [G.Braided]
  [NatTrans.IsMonoidal e.hom] in
/-- Maps of coefficients along squares, each the identification of equal functors, restrict. -/
theorem coefficients_restrict {A B : Type*} [Category* A] [Category* B] {V : A ⥤ B} {R : A ⥤ K}
    {Q : B ⥤ C} {R' : A ⥤ K'} {Q' : B ⥤ C'} (b : R ⋙ W ≅ V ⋙ Q) (b' : R' ⋙ W' ≅ V ⋙ Q')
    (j : Q' ≅ Q ⋙ G) (he : ∀ M, ∃ h, e.hom.app M = eqToHom h)
    (hb : ∀ M, ∃ h, b.hom.app M = eqToHom h) (hb' : ∀ M, ∃ h, b'.hom.app M = eqToHom h)
    (hj : ∀ M, ∃ h, j.hom.app M = eqToHom h) {T : A} {L : B} (κ : V.obj T ⟶ L)
    (h : U.obj (R.obj T) = R'.obj T) :
    W'.map (eqToHom h) ≫ b'.hom.app T ≫ Q'.map κ =
      e.hom.app (R.obj T) ≫ G.map (b.hom.app T ≫ Q.map κ) ≫ j.inv.app L := by
  obtain ⟨_, he⟩ := he (R.obj T)
  obtain ⟨_, hb⟩ := hb T
  obtain ⟨_, hb'⟩ := hb' T
  obtain ⟨_, hj⟩ := hj (V.obj T)
  have hκ : Q'.map κ = j.hom.app _ ≫ G.map (Q.map κ) ≫ j.inv.app L := by
    rw [← Functor.comp_map, ← j.hom.naturality_assoc, Iso.hom_inv_id_app, comp_id]
  rw [he, hb, hb', hκ, hj]
  simp only [Functor.map_comp, eqToHom_map, eqToHom_trans_assoc, assoc]

end Squares

end SatakeTheory.MainEquivalence
