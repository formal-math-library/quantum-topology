import Canon.Other.Proofs.Lemmas.Category.Center.Projector

/-!
# Natural cocycles of a tensor product are coboundaries

Let a linear monoidal category be split by a finite family with isomorphisms `ψ i` to the double
duals, weighted by scalars `δ i` so that the weighted loop of the family is an automorphism of the
unit. Averaging the last argument of a `3`-cocycle over the family shows that it is the coboundary
of a natural endomorphism of the tensor product: this is the vanishing of the third cohomology
group of the category.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The action of an endomorphism of the unit on an object, from the right. -/
def unitEndAct (e : 𝟙_ C ⟶ 𝟙_ C) (X : C) : X ⟶ X :=
  (ρ_ X).inv ≫ X ◁ e ≫ (ρ_ X).hom

@[reassoc]
theorem unitEndAct_naturality (e : 𝟙_ C ⟶ 𝟙_ C) {X Y : C} (f : X ⟶ Y) :
    f ≫ unitEndAct e Y = unitEndAct e X ≫ f := by
  simp only [unitEndAct, Category.assoc]
  rw [← rightUnitor_naturality, rightUnitor_inv_naturality_assoc, whisker_exchange_assoc]

theorem unitEndAct_tensor (e : 𝟙_ C ⟶ 𝟙_ C) (X Y : C) :
    unitEndAct e (X ⊗ Y) = X ◁ unitEndAct e Y := by
  simp only [unitEndAct]; monoidal

theorem unitEndAct_comp (e e' : 𝟙_ C ⟶ 𝟙_ C) (X : C) :
    unitEndAct e X ≫ unitEndAct e' X = unitEndAct (e ≫ e') X := by
  simp [unitEndAct]

theorem unitEndAct_id (X : C) : unitEndAct (𝟙 (𝟙_ C)) X = 𝟙 X := by
  simp [unitEndAct]

/-- A loop slides past a strand on the left. -/
theorem loopVia_whiskerLeft [RightRigidCategory C] {U : C} (ψ : U ≅ ((Uᘁ)ᘁ : C)) (W : C) {A B : C}
    (h : A ⊗ U ⟶ B ⊗ U) :
    loopVia ψ ((α_ W A U).hom ≫ W ◁ h ≫ (α_ W B U).inv) = W ◁ loopVia ψ h := by
  simp only [loopVia]; monoidal

/-- A family of morphisms from `(X ⊗ Y) ⊗ Z` to `X ⊗ (Y ⊗ Z)` is natural. -/
def IsNaturalTriple (f : ∀ X Y Z : C, (X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z)) : Prop :=
  ∀ {X X' Y Y' Z Z' : C} (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z'),
    ((a ⊗ₘ b) ⊗ₘ c) ≫ f X' Y' Z' = f X Y Z ≫ (a ⊗ₘ (b ⊗ₘ c))

/-- A family of endomorphisms of tensor products is natural. -/
def IsNaturalPair (g : ∀ X Y : C, X ⊗ Y ⟶ X ⊗ Y) : Prop :=
  ∀ {X X' Y Y' : C} (a : X ⟶ X') (b : Y ⟶ Y'), (a ⊗ₘ b) ≫ g X' Y' = g X Y ≫ (a ⊗ₘ b)

variable [Preadditive C]

/-- The linearised pentagon equation, which makes a family of morphisms a `3`-cocycle. -/
def IsAssociatorCocycle (f : ∀ X Y Z : C, (X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z)) : Prop :=
  ∀ W X Y Z : C,
    f W X Y ▷ Z ≫ (α_ W (X ⊗ Y) Z).hom ≫ W ◁ (α_ X Y Z).hom +
      (α_ W X Y).hom ▷ Z ≫ f W (X ⊗ Y) Z ≫ W ◁ (α_ X Y Z).hom +
      (α_ W X Y).hom ▷ Z ≫ (α_ W (X ⊗ Y) Z).hom ≫ W ◁ f X Y Z =
    f (W ⊗ X) Y Z ≫ (α_ W X (Y ⊗ Z)).hom + (α_ (W ⊗ X) Y Z).hom ≫ f W X (Y ⊗ Z)

/-- The coboundary of a family of endomorphisms of tensor products. -/
def associatorCoboundary (g : ∀ X Y : C, X ⊗ Y ⟶ X ⊗ Y) (X Y Z : C) :
    (X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z) :=
  g X Y ▷ Z ≫ (α_ X Y Z).hom + g (X ⊗ Y) Z ≫ (α_ X Y Z).hom -
    (α_ X Y Z).hom ≫ g X (Y ⊗ Z) - (α_ X Y Z).hom ≫ X ◁ g Y Z

variable {k : Type*} [Field k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] {ι : Type w} [Fintype ι]

section Average

variable {s : ι → C} (ψ : ∀ i, s i ≅ (((s i)ᘁ)ᘁ : C)) (δ : ι → k) {A B : C}

/-- The weighted sum of the loops of a family of morphisms. -/
def loopAverage (K : ∀ i, A ⊗ s i ⟶ B ⊗ s i) : A ⟶ B :=
  ∑ i, δ i • loopVia (ψ i) (K i)

omit [MonoidalLinear k C] in
theorem loopAverage_add (K K' : ∀ i, A ⊗ s i ⟶ B ⊗ s i) :
    loopAverage ψ δ (fun i => K i + K' i) = loopAverage ψ δ K + loopAverage ψ δ K' := by
  simp [loopAverage, loopVia, Preadditive.comp_add, Preadditive.add_comp, Finset.sum_add_distrib,
    MonoidalPreadditive.add_whiskerRight]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
theorem loopAverage_conj {A' B' : C} (a : A' ⟶ A) (b : B ⟶ B') (K : ∀ i, A ⊗ s i ⟶ B ⊗ s i) :
    loopAverage ψ δ (fun i => a ▷ s i ≫ K i ≫ b ▷ s i) = a ≫ loopAverage ψ δ K ≫ b := by
  simp [loopAverage, loopVia_naturality, Preadditive.comp_sum, Preadditive.sum_comp]

theorem loopAverage_whiskerLeft (W : C) (K : ∀ i, A ⊗ s i ⟶ B ⊗ s i) :
    loopAverage ψ δ (fun i => (α_ W A (s i)).hom ≫ W ◁ K i ≫ (α_ W B (s i)).inv) =
      W ◁ loopAverage ψ δ K := by
  simp [loopAverage, loopVia_whiskerLeft, whiskerLeft_sum]

theorem loopAverage_whiskerRight (f : A ⟶ B) :
    loopAverage ψ δ (fun i => f ▷ s i) =
      f ≫ unitEndAct (∑ i, δ i • leftQuantumTrace (ψ i).hom) B := by
  simp only [loopAverage, loopVia_whiskerRight, unitEndAct, whiskerLeft_sum, Preadditive.comp_sum,
    Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MonoidalLinear.whiskerLeft_smul B (δ i)]
  simp

end Average

variable {s : ι → C} {ψ : ∀ i, s i ≅ (((s i)ᘁ)ᘁ : C)} {δ : ι → k}

/-- The weighted loop of the family is central. -/
theorem unitEndAct_loop_tensor (hs : IsSplittingFamily k s) (τ : (𝟙_ C ⟶ 𝟙_ C) →ₗ[k] k)
    (hδ : ∀ i, τ (rightQuantumTrace (ψ i).inv) = δ i) (X V : C) :
    unitEndAct (∑ i, δ i • leftQuantumTrace (ψ i).hom) (X ⊗ V) =
      unitEndAct (∑ i, δ i • leftQuantumTrace (ψ i).hom) X ▷ V := by
  have h := DrinfeldCenter.sum_loopVia_tensor (ψ := ψ) (δ := δ) hs τ hδ
    (fun W => 𝟙 (X ⊗ W)) (fun f => by simp) V
  have e1 := loopAverage_whiskerRight ψ δ (𝟙 (X ⊗ V))
  have e2 := loopAverage_whiskerRight ψ δ (𝟙 X)
  simp only [Category.id_comp, id_whiskerRight, loopAverage] at e1 e2
  simpa [e1, e2] using h

/-- A natural `3`-cocycle is the coboundary of a natural family, as soon as some weighted loop of
a splitting family is an automorphism of the unit. -/
theorem exists_eq_associatorCoboundary (hs : IsSplittingFamily k s)
    (τ : (𝟙_ C ⟶ 𝟙_ C) →ₗ[k] k) (hδ : ∀ i, τ (rightQuantumTrace (ψ i).inv) = δ i)
    (hE : IsIso (∑ i, δ i • leftQuantumTrace (ψ i).hom))
    {f : ∀ X Y Z : C, (X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z)} (hn : IsNaturalTriple f)
    (hf : IsAssociatorCocycle f) :
    ∃ g : ∀ X Y : C, X ⊗ Y ⟶ X ⊗ Y, IsNaturalPair g ∧ f = associatorCoboundary g := by
  let E : 𝟙_ C ⟶ 𝟙_ C := ∑ i, δ i • leftQuantumTrace (ψ i).hom
  have : IsIso E := hE
  let φ : ∀ X Y Z : C, (X ⊗ Y) ⊗ Z ⟶ (X ⊗ Y) ⊗ Z := fun X Y Z => f X Y Z ≫ (α_ X Y Z).inv
  let G : ∀ X Y : C, X ⊗ Y ⟶ X ⊗ Y := fun X Y => loopAverage ψ δ fun i => φ X Y (s i)
  have hφ : ∀ {X X' Y Y' Z Z' : C} (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z'),
      ((a ⊗ₘ b) ⊗ₘ c) ≫ φ X' Y' Z' = φ X Y Z ≫ ((a ⊗ₘ b) ⊗ₘ c) := fun a b c => by
    simp only [φ, Category.assoc]
    rw [← Category.assoc, hn a b c, Category.assoc, associator_inv_naturality]
  have hG : IsNaturalPair G := fun {X X' Y Y'} a b => by
    have h1 := loopAverage_conj ψ δ (a ⊗ₘ b) (𝟙 (X' ⊗ Y')) fun i => φ X' Y' (s i)
    have h2 := loopAverage_conj ψ δ (𝟙 (X ⊗ Y)) (a ⊗ₘ b) fun i => φ X Y (s i)
    simp only [id_whiskerRight, Category.comp_id, Category.id_comp] at h1 h2
    rw [← h1, ← h2]
    refine congrArg (loopAverage ψ δ) (funext fun i => ?_)
    simpa using hφ a b (𝟙 (s i))
  have key : ∀ W X Y : C, φ W X Y ≫ unitEndAct E ((W ⊗ X) ⊗ Y) +
      (α_ W X Y).hom ≫ G W (X ⊗ Y) ≫ (α_ W X Y).inv +
      (α_ W X Y).hom ≫ W ◁ G X Y ≫ (α_ W X Y).inv = G (W ⊗ X) Y + G W X ▷ Y := fun W X Y => by
    have h : ∀ Z, φ W X Y ▷ Z + (α_ W X Y).hom ▷ Z ≫ φ W (X ⊗ Y) Z ≫ (α_ W X Y).inv ▷ Z +
        (α_ W X Y).hom ▷ Z ≫ ((α_ W (X ⊗ Y) Z).hom ≫ W ◁ φ X Y Z ≫ (α_ W (X ⊗ Y) Z).inv) ≫
          (α_ W X Y).inv ▷ Z =
        φ (W ⊗ X) Y Z + (α_ (W ⊗ X) Y Z).hom ≫ φ W X (Y ⊗ Z) ≫ (α_ (W ⊗ X) Y Z).inv := fun Z => by
      have := congrArg (fun m => m ≫ (α_ W X (Y ⊗ Z)).inv ≫ (α_ (W ⊗ X) Y Z).inv) (hf W X Y Z)
      simp only [Preadditive.add_comp] at this
      refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_).trans
        (this.trans (congrArg₂ (· + ·) ?_ ?_)) <;> simp only [φ] <;> monoidal
    have h' := congrArg (loopAverage ψ δ) (funext fun i => h (s i))
    have hslide := DrinfeldCenter.sum_loopVia_tensor (ψ := ψ) (δ := δ) hs τ hδ
      (fun Z => φ W X Z) (fun c => by simpa using hφ (𝟙 W) (𝟙 X) c) Y
    rw [loopAverage_add, loopAverage_add, loopAverage_add, loopAverage_whiskerRight,
      loopAverage_conj, loopAverage_conj, loopAverage_whiskerLeft] at h'
    refine h'.trans (congrArg (G (W ⊗ X) Y + ·) ?_)
    exact hslide
  refine ⟨fun X Y => G X Y ≫ unitEndAct (inv E) (X ⊗ Y), fun a b => ?_, ?_⟩
  · rw [← Category.assoc, hG a b, Category.assoc, unitEndAct_naturality, Category.assoc]
  funext W X Y
  have hinv : ∀ X V : C, unitEndAct (inv E) (X ⊗ V) = unitEndAct (inv E) X ▷ V := fun X V => by
    have hl : unitEndAct E X ▷ V ≫ unitEndAct (inv E) X ▷ V = 𝟙 _ := by
      rw [← comp_whiskerRight, unitEndAct_comp, IsIso.hom_inv_id, unitEndAct_id, id_whiskerRight]
    have hr : unitEndAct (inv E) (X ⊗ V) ≫ unitEndAct E X ▷ V = 𝟙 _ := by
      rw [← unitEndAct_loop_tensor hs τ hδ, unitEndAct_comp, IsIso.inv_hom_id, unitEndAct_id]
    rw [← Category.comp_id (unitEndAct (inv E) (X ⊗ V)), ← hl, ← Category.assoc, hr,
      Category.id_comp]
  have hf' : f W X Y = φ W X Y ≫ unitEndAct E _ ≫ unitEndAct (inv E) _ ≫ (α_ W X Y).hom := by
    rw [← Category.assoc (unitEndAct E _), unitEndAct_comp, IsIso.hom_inv_id, unitEndAct_id]
    simp [φ]
  rw [hf', ← Category.assoc, eq_sub_of_add_eq (eq_sub_of_add_eq (key W X Y))]
  simp only [associatorCoboundary, Preadditive.sub_comp, Preadditive.add_comp, Category.assoc,
    comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
  have e1 : ∀ (m : (W ⊗ X) ⊗ Y ⟶ (W ⊗ X) ⊗ Y), m ≫ unitEndAct (inv E) _ ≫ (α_ W X Y).hom =
      m ≫ unitEndAct (inv E) (W ⊗ X) ▷ Y ≫ (α_ W X Y).hom := fun m => by rw [hinv]
  have e2 : (α_ W X Y).inv ≫ unitEndAct (inv E) ((W ⊗ X) ⊗ Y) ≫ (α_ W X Y).hom =
      W ◁ unitEndAct (inv E) (X ⊗ Y) := by
    rw [← unitEndAct_naturality, Iso.inv_hom_id_assoc, unitEndAct_tensor]
  have e3 : unitEndAct (inv E) (W ⊗ X ⊗ Y) = W ◁ unitEndAct (inv E) (X ⊗ Y) :=
    unitEndAct_tensor _ _ _
  simp only [e1, e2, e3]
  abel

end Canon
