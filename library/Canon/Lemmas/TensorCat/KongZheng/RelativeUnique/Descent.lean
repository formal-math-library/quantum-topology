/-
Descent of a monoidal structure along a monoidal functor that detects natural transformations.
-/
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Descent of a monoidal structure

Let `U : X ⥤ R` and `U' : X ⥤ R'` be monoidal functors and `G : R ⥤ R'` a functor with an
isomorphism `E : U ⋙ G ≅ U'`. The tensorators of `U` and `U'` give isomorphisms
`G (U a) ⊗ G (U b) ≅ G (U a ⊗ U b)` (`MonoidalDescent.tensorIso`).

* `MonoidalDescent.exists_monoidal`: when natural transformations between the functors in a
  class `good` are detected on the objects `U a` and can be prescribed there, compatibly with
  the morphisms that these isomorphisms respect, `G` has a monoidal structure making `E`
  monoidal.
-/

namespace MonoidalDescent

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe v u v' u' v₀ u₀

variable {X : Type u₀} [Category.{v₀} X] [MonoidalCategory X] {R : Type u} [Category.{v} R]
  [MonoidalCategory R] {R' : Type u'} [Category.{v'} R'] [MonoidalCategory R']
  {U : X ⥤ R} [U.Monoidal] {U' : X ⥤ R'} [U'.Monoidal] {G : R ⥤ R'} (E : U ⋙ G ≅ U')

/-- The isomorphism `G (U a) ⊗ G (U b) ≅ G (U a ⊗ U b)` made of the two tensorators. -/
noncomputable def tensorIso (a b : X) :
    G.obj (U.obj a) ⊗ G.obj (U.obj b) ≅ G.obj (U.obj a ⊗ U.obj b) :=
  (E.app a ⊗ᵢ E.app b) ≪≫ Functor.Monoidal.μIso U' a b ≪≫ (E.app (a ⊗ b)).symm ≪≫
    (G.mapIso (Functor.Monoidal.μIso U a b)).symm

/-- The defining property of `tensorIso`. -/
@[reassoc]
theorem tensorIso_hom_fac (a b : X) :
    (tensorIso E a b).hom ≫ G.map (μ U a b) ≫ E.hom.app (a ⊗ b) =
      (E.hom.app a ⊗ₘ E.hom.app b) ≫ μ U' a b := by
  simp [tensorIso, ← Functor.map_comp_assoc]

/-- A morphism `f : U a ⟶ U a'` that `tensorIso` respects on both sides. -/
def IsRespected {a a' : X} (f : U.obj a ⟶ U.obj a') : Prop :=
  ∀ b : X,
    G.map f ▷ G.obj (U.obj b) ≫ (tensorIso E a' b).hom =
        (tensorIso E a b).hom ≫ G.map (f ▷ U.obj b) ∧
      G.obj (U.obj b) ◁ G.map f ≫ (tensorIso E b a').hom =
        (tensorIso E b a).hom ≫ G.map (U.obj b ◁ f)

/-- `tensorIso` respects `f` on the left as soon as `f` and its counterpart `f'` are
compatible with the tensorators through compatible morphisms `Z` and `Z'`. -/
theorem whiskerRight_tensorIso {a a' : X} {f : U.obj a ⟶ U.obj a'}
    {f' : U'.obj a ⟶ U'.obj a'} (hf : G.map f ≫ E.hom.app a' = E.hom.app a ≫ f') (b : X)
    {Z : U.obj (a ⊗ b) ⟶ U.obj (a' ⊗ b)} {Z' : U'.obj (a ⊗ b) ⟶ U'.obj (a' ⊗ b)}
    (hZ : G.map Z ≫ E.hom.app (a' ⊗ b) = E.hom.app (a ⊗ b) ≫ Z')
    (hμ : f ▷ U.obj b ≫ μ U a' b = μ U a b ≫ Z)
    (hμ' : f' ▷ U'.obj b ≫ μ U' a' b = μ U' a b ≫ Z') :
    G.map f ▷ G.obj (U.obj b) ≫ (tensorIso E a' b).hom =
      (tensorIso E a b).hom ≫ G.map (f ▷ U.obj b) := by
  rw [← cancel_mono (G.map (μ U a' b) ≫ E.hom.app (a' ⊗ b))]
  simp only [Category.assoc, tensorIso_hom_fac]
  rw [← Functor.map_comp_assoc, hμ, Functor.map_comp_assoc, hZ, tensorIso_hom_fac_assoc,
    ← hμ']
  change G.map f ▷ (U ⋙ G).obj b ≫ (E.hom.app a' ⊗ₘ E.hom.app b) ≫ μ U' a' b = _
  rw [whiskerRight_comp_tensorHom_assoc, hf]
  simp [tensorHom_def_assoc, ← whisker_exchange_assoc]

/-- The mirror of `whiskerRight_tensorIso`. -/
theorem whiskerLeft_tensorIso {a a' : X} {f : U.obj a ⟶ U.obj a'}
    {f' : U'.obj a ⟶ U'.obj a'} (hf : G.map f ≫ E.hom.app a' = E.hom.app a ≫ f') (b : X)
    {Z : U.obj (b ⊗ a) ⟶ U.obj (b ⊗ a')} {Z' : U'.obj (b ⊗ a) ⟶ U'.obj (b ⊗ a')}
    (hZ : G.map Z ≫ E.hom.app (b ⊗ a') = E.hom.app (b ⊗ a) ≫ Z')
    (hμ : U.obj b ◁ f ≫ μ U b a' = μ U b a ≫ Z)
    (hμ' : U'.obj b ◁ f' ≫ μ U' b a' = μ U' b a ≫ Z') :
    G.obj (U.obj b) ◁ G.map f ≫ (tensorIso E b a').hom =
      (tensorIso E b a).hom ≫ G.map (U.obj b ◁ f) := by
  rw [← cancel_mono (G.map (μ U b a') ≫ E.hom.app (b ⊗ a'))]
  simp only [Category.assoc, tensorIso_hom_fac]
  rw [← Functor.map_comp_assoc, hμ, Functor.map_comp_assoc, hZ, tensorIso_hom_fac_assoc,
    ← hμ']
  change (U ⋙ G).obj b ◁ G.map f ≫ (E.hom.app b ⊗ₘ E.hom.app a') ≫ μ U' b a' = _
  rw [whiskerLeft_comp_tensorHom_assoc, hf]
  simp [tensorHom_def_assoc]

omit [MonoidalCategory X] [MonoidalCategory R] [MonoidalCategory R'] [U.Monoidal]
  [U'.Monoidal] in
/-- Compatibility with `E` passes to composites of three morphisms. -/
theorem map_comp₃ {a₀ a₁ a₂ a₃ : X} {f : U.obj a₀ ⟶ U.obj a₁} {g : U.obj a₁ ⟶ U.obj a₂}
    {h : U.obj a₂ ⟶ U.obj a₃} {f' : U'.obj a₀ ⟶ U'.obj a₁} {g' : U'.obj a₁ ⟶ U'.obj a₂}
    {h' : U'.obj a₂ ⟶ U'.obj a₃} (hf : G.map f ≫ E.hom.app a₁ = E.hom.app a₀ ≫ f')
    (hg : G.map g ≫ E.hom.app a₂ = E.hom.app a₁ ≫ g')
    (hh : G.map h ≫ E.hom.app a₃ = E.hom.app a₂ ≫ h') :
    G.map (f ≫ g ≫ h) ≫ E.hom.app a₃ = E.hom.app a₀ ≫ f' ≫ g' ≫ h' := by
  simp [hh, reassoc_of% hg, reassoc_of% hf]

/-- `tensorIso` respects the morphisms of `X`. -/
theorem isRespected_map {a a' : X} (g : a ⟶ a') : IsRespected E (U.map g) := fun b =>
  ⟨whiskerRight_tensorIso E (E.hom.naturality g) b (E.hom.naturality (g ▷ b))
      (Functor.LaxMonoidal.μ_natural_left U g b) (Functor.LaxMonoidal.μ_natural_left U' g b),
    whiskerLeft_tensorIso E (E.hom.naturality g) b (E.hom.naturality (b ◁ g))
      (Functor.LaxMonoidal.μ_natural_right U b g) (Functor.LaxMonoidal.μ_natural_right U' b g)⟩

/-- A functor `G` with an isomorphism `E : U ⋙ G ≅ U'` of functors between monoidal categories
is monoidal, with `E` monoidal, when natural transformations between `good` functors `R ⥤ R'`
are detected on the objects `U a`, can be prescribed there compatibly with the respected
morphisms, and `good` contains `G` and is stable under tensoring with fixed objects. -/
theorem exists_monoidal (good : (R ⥤ R') → Prop) (hG : good G)
    (hright : ∀ {H : R ⥤ R'}, good H → ∀ z : R', good (H ⋙ tensorRight z))
    (hleft : ∀ {H : R ⥤ R'}, good H → ∀ z : R', good (H ⋙ tensorLeft z))
    (hright' : ∀ {H : R ⥤ R'}, good H → ∀ z : R, good (tensorRight z ⋙ H))
    (hleft' : ∀ {H : R ⥤ R'}, good H → ∀ z : R, good (tensorLeft z ⋙ H))
    (hext : ∀ {H H' : R ⥤ R'}, good H → good H' → ∀ (α β : H ⟶ H'),
      (∀ a, α.app (U.obj a) = β.app (U.obj a)) → α = β)
    (hexist : ∀ {H H' : R ⥤ R'}, good H → good H' →
      ∀ θ : ∀ a, H.obj (U.obj a) ≅ H'.obj (U.obj a),
        (∀ {a a' : X} (f : U.obj a ⟶ U.obj a'), IsRespected E f →
          H.map f ≫ (θ a').hom = (θ a).hom ≫ H'.map f) →
        ∃ φ : H ≅ H', ∀ a, φ.hom.app (U.obj a) = (θ a).hom) :
    ∃ _ : G.Monoidal, NatTrans.IsMonoidal E.hom := by
  -- in the first variable, against a generator
  have hν : ∀ b, ∃ φ : G ⋙ tensorRight (G.obj (U.obj b)) ≅ tensorRight (U.obj b) ⋙ G,
      ∀ a, φ.hom.app (U.obj a) = (tensorIso E a b).hom := fun b =>
    hexist (hright hG _) (hright' hG _) (fun a => tensorIso E a b) fun f hf => (hf b).1
  choose ν hν using hν
  have νnat : ∀ {b b' : X} (f : U.obj b ⟶ U.obj b'), IsRespected E f → ∀ p : R,
      G.obj p ◁ G.map f ≫ (ν b').hom.app p = (ν b).hom.app p ≫ G.map (p ◁ f) := by
    intro b b' f hf p
    refine congrArg (fun t => t.app p) (hext (hright hG _) (hright' hG _)
      (Functor.whiskerLeft G ((tensoringRight R').map (G.map f)) ≫ (ν b').hom)
      ((ν b).hom ≫ Functor.whiskerRight ((tensoringRight R).map f) G) fun a => ?_)
    simpa [hν] using (hf a).2
  -- in the second variable
  have hm : ∀ p : R, ∃ φ : G ⋙ tensorLeft (G.obj p) ≅ tensorLeft p ⋙ G,
      ∀ b, φ.hom.app (U.obj b) = (ν b).hom.app p := fun p =>
    hexist (hleft hG _) (hleft' hG _) (fun b => (ν b).app p) fun f hf => νnat f hf p
  choose m hm using hm
  obtain ⟨μI, hμI⟩ : ∃ μI : ∀ p q : R, G.obj p ⊗ G.obj q ≅ G.obj (p ⊗ q),
      ∀ p q, (μI p q).hom = (m p).hom.app q := ⟨fun p q => (m p).app q, fun _ _ => rfl⟩
  have natR : ∀ (p : R) {q q' : R} (g : q ⟶ q'),
      G.obj p ◁ G.map g ≫ (μI p q').hom = (μI p q).hom ≫ G.map (p ◁ g) := by
    intro p q q' g
    rw [hμI, hμI]
    exact (m p).hom.naturality g
  have natL : ∀ {p p' : R} (f : p ⟶ p') (q : R),
      G.map f ▷ G.obj q ≫ (μI p' q).hom = (μI p q).hom ≫ G.map (f ▷ q) := by
    intro p p' f q
    rw [hμI, hμI]
    refine congrArg (fun t => t.app q) (hext (hleft hG _) (hleft' hG _)
      (Functor.whiskerLeft G ((tensoringLeft R').map (G.map f)) ≫ (m p').hom)
      ((m p).hom ≫ Functor.whiskerRight ((tensoringLeft R).map f) G) fun b => ?_)
    simpa [hm] using (ν b).hom.naturality f
  have μgen : ∀ a b, (μI (U.obj a) (U.obj b)).hom = (tensorIso E a b).hom := fun a b => by
    simp [hμI, hm, hν]
  -- associativity, one variable at a time
  let Assoc : R → R → R → Prop := fun p q r =>
    (μI p q).hom ▷ G.obj r ≫ (μI (p ⊗ q) r).hom ≫ G.map (α_ p q r).hom =
      (α_ (G.obj p) (G.obj q) (G.obj r)).hom ≫ G.obj p ◁ (μI q r).hom ≫ (μI p (q ⊗ r)).hom
  have assoc₀ : ∀ a b c, Assoc (U.obj a) (U.obj b) (U.obj c) := by
    intro a b c
    change _ = _
    rw [← cancel_mono (G.map (U.obj a ◁ μ U b c) ≫ G.map (μ U a (b ⊗ c)) ≫
      E.hom.app (a ⊗ b ⊗ c))]
    simp only [Category.assoc]
    rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
    simp only [Category.assoc]
    rw [← Functor.LaxMonoidal.associativity U a b c]
    simp only [Functor.map_comp, Category.assoc]
    have hα := E.hom.naturality (α_ a b c).hom
    simp only [Functor.comp_map] at hα
    rw [hα, ← reassoc_of% (natL (μ U a b) (U.obj c)),
      ← reassoc_of% (natR (U.obj a) (μ U b c)), μgen, μgen, μgen, μgen]
    rw [tensorIso_hom_fac_assoc, tensorIso_hom_fac]
    simp only [Functor.comp_obj] at *
    rw [whiskerRight_comp_tensorHom_assoc, whiskerRight_comp_tensorHom_assoc,
      whiskerLeft_comp_tensorHom_assoc, whiskerLeft_comp_tensorHom_assoc, tensorIso_hom_fac,
      tensorIso_hom_fac, ← tensorHom_comp_whiskerRight, ← tensorHom_comp_whiskerLeft]
    simp only [Category.assoc]
    rw [← associator_naturality_assoc, Functor.LaxMonoidal.associativity U' a b c]
  have assoc₁ : ∀ a b r, Assoc (U.obj a) (U.obj b) r := by
    intro a b r
    let α : G ⋙ tensorLeft (G.obj (U.obj a) ⊗ G.obj (U.obj b)) ⟶
        tensorLeft (U.obj b) ⋙ tensorLeft (U.obj a) ⋙ G :=
      { app := fun r => (μI (U.obj a) (U.obj b)).hom ▷ G.obj r ≫
          (μI (U.obj a ⊗ U.obj b) r).hom ≫ G.map (α_ (U.obj a) (U.obj b) r).hom
        naturality := fun r r' g => by
          dsimp
          rw [whisker_exchange_assoc, reassoc_of% (natR (U.obj a ⊗ U.obj b) g),
            ← Functor.map_comp, associator_naturality_right, Functor.map_comp, Category.assoc,
            Category.assoc] }
    let β : G ⋙ tensorLeft (G.obj (U.obj a) ⊗ G.obj (U.obj b)) ⟶
        tensorLeft (U.obj b) ⋙ tensorLeft (U.obj a) ⋙ G :=
      { app := fun r => (α_ (G.obj (U.obj a)) (G.obj (U.obj b)) (G.obj r)).hom ≫
          G.obj (U.obj a) ◁ (μI (U.obj b) r).hom ≫ (μI (U.obj a) (U.obj b ⊗ r)).hom
        naturality := fun r r' g => by
          dsimp
          rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
            natR (U.obj b) g, MonoidalCategory.whiskerLeft_comp_assoc,
            natR (U.obj a) (U.obj b ◁ g), Category.assoc, Category.assoc] }
    exact congrArg (fun t => t.app r)
      (hext (hleft hG _) (hleft' (hleft' hG _) _) α β fun c => assoc₀ a b c)
  have assoc₂ : ∀ a q r, Assoc (U.obj a) q r := by
    intro a q r
    let α : G ⋙ tensorLeft (G.obj (U.obj a)) ⋙ tensorRight (G.obj r) ⟶
        tensorRight r ⋙ tensorLeft (U.obj a) ⋙ G :=
      { app := fun q => (μI (U.obj a) q).hom ▷ G.obj r ≫
          (μI (U.obj a ⊗ q) r).hom ≫ G.map (α_ (U.obj a) q r).hom
        naturality := fun q q' g => by
          dsimp
          rw [← comp_whiskerRight_assoc, natR (U.obj a) g, comp_whiskerRight_assoc,
            reassoc_of% (natL (U.obj a ◁ g) r), ← Functor.map_comp, associator_naturality_middle,
            Functor.map_comp, Category.assoc, Category.assoc] }
    let β : G ⋙ tensorLeft (G.obj (U.obj a)) ⋙ tensorRight (G.obj r) ⟶
        tensorRight r ⋙ tensorLeft (U.obj a) ⋙ G :=
      { app := fun q => (α_ (G.obj (U.obj a)) (G.obj q) (G.obj r)).hom ≫
          G.obj (U.obj a) ◁ (μI q r).hom ≫ (μI (U.obj a) (q ⊗ r)).hom
        naturality := fun q q' g => by
          dsimp
          rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
            natL g r, MonoidalCategory.whiskerLeft_comp_assoc, natR (U.obj a) (g ▷ r),
            Category.assoc, Category.assoc] }
    exact congrArg (fun t => t.app q)
      (hext (hright (hleft hG _) _) (hright' (hleft' hG _) _) α β fun b => assoc₁ a b r)
  have assoc₃ : ∀ p q r, Assoc p q r := by
    intro p q r
    let α : G ⋙ tensorRight (G.obj q) ⋙ tensorRight (G.obj r) ⟶ tensorRight (q ⊗ r) ⋙ G :=
      { app := fun p => (μI p q).hom ▷ G.obj r ≫ (μI (p ⊗ q) r).hom ≫ G.map (α_ p q r).hom
        naturality := fun p p' g => by
          dsimp
          rw [← comp_whiskerRight_assoc, natL g q, comp_whiskerRight_assoc,
            reassoc_of% (natL (g ▷ q) r), ← Functor.map_comp, associator_naturality_left,
            Functor.map_comp, Category.assoc, Category.assoc] }
    let β : G ⋙ tensorRight (G.obj q) ⋙ tensorRight (G.obj r) ⟶ tensorRight (q ⊗ r) ⋙ G :=
      { app := fun p => (α_ (G.obj p) (G.obj q) (G.obj r)).hom ≫
          G.obj p ◁ (μI q r).hom ≫ (μI p (q ⊗ r)).hom
        naturality := fun p p' g => by
          dsimp
          rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, natL g (q ⊗ r),
            Category.assoc, Category.assoc] }
    exact congrArg (fun t => t.app p)
      (hext (hright (hright hG _) _) (hright' hG _) α β fun a => assoc₂ a q r)
  -- the unit
  let εI : 𝟙_ R' ≅ G.obj (𝟙_ R) :=
    Functor.Monoidal.εIso U' ≪≫ (E.app (𝟙_ X)).symm ≪≫
      (G.mapIso (Functor.Monoidal.εIso U)).symm
  have hε : εI.hom ≫ G.map (ε U) ≫ E.hom.app (𝟙_ X) = ε U' := by
    simp [εI, ← Functor.map_comp_assoc]
  have hlu : ∀ p : R, (λ_ (G.obj p)).hom =
      εI.hom ▷ G.obj p ≫ (μI (𝟙_ R) p).hom ≫ G.map (λ_ p).hom := by
    intro p
    let α : G ⋙ tensorLeft (𝟙_ R') ⟶ G :=
      { app := fun p => (λ_ (G.obj p)).hom
        naturality := fun p p' g => by simp }
    let β : G ⋙ tensorLeft (𝟙_ R') ⟶ G :=
      { app := fun p => εI.hom ▷ G.obj p ≫ (μI (𝟙_ R) p).hom ≫ G.map (λ_ p).hom
        naturality := fun p p' g => by
          dsimp
          rw [whisker_exchange_assoc, reassoc_of% (natR (𝟙_ R) g), ← Functor.map_comp,
            leftUnitor_naturality, Functor.map_comp, Category.assoc, Category.assoc] }
    refine congrArg (fun t => t.app p) (hext (hleft hG _) hG α β fun a => ?_)
    change (λ_ (G.obj (U.obj a))).hom =
      εI.hom ▷ G.obj (U.obj a) ≫ (μI (𝟙_ R) (U.obj a)).hom ≫ G.map (λ_ (U.obj a)).hom
    rw [← cancel_mono (E.hom.app a)]
    simp only [Category.assoc]
    have hn := E.hom.naturality (λ_ a).hom
    simp only [Functor.comp_map] at hn
    rw [Functor.LaxMonoidal.left_unitality U a]
    simp only [Functor.map_comp, Category.assoc]
    rw [hn, ← reassoc_of% (natL (ε U) (U.obj a)), μgen, tensorIso_hom_fac_assoc,
      ← comp_whiskerRight_assoc]
    simp only [tensorHom_def, Category.assoc, ← comp_whiskerRight_assoc, hε]
    rw [← whisker_exchange_assoc, ← Functor.LaxMonoidal.left_unitality U']
    simp
  have hru : ∀ p : R, (ρ_ (G.obj p)).hom =
      G.obj p ◁ εI.hom ≫ (μI p (𝟙_ R)).hom ≫ G.map (ρ_ p).hom := by
    intro p
    let α : G ⋙ tensorRight (𝟙_ R') ⟶ G :=
      { app := fun p => (ρ_ (G.obj p)).hom
        naturality := fun p p' g => by simp }
    let β : G ⋙ tensorRight (𝟙_ R') ⟶ G :=
      { app := fun p => G.obj p ◁ εI.hom ≫ (μI p (𝟙_ R)).hom ≫ G.map (ρ_ p).hom
        naturality := fun p p' g => by
          dsimp
          rw [← whisker_exchange_assoc, reassoc_of% (natL g (𝟙_ R)), ← Functor.map_comp,
            rightUnitor_naturality, Functor.map_comp, Category.assoc, Category.assoc] }
    refine congrArg (fun t => t.app p) (hext (hright hG _) hG α β fun a => ?_)
    change (ρ_ (G.obj (U.obj a))).hom =
      G.obj (U.obj a) ◁ εI.hom ≫ (μI (U.obj a) (𝟙_ R)).hom ≫ G.map (ρ_ (U.obj a)).hom
    rw [← cancel_mono (E.hom.app a)]
    simp only [Category.assoc]
    have hn := E.hom.naturality (ρ_ a).hom
    simp only [Functor.comp_map] at hn
    rw [Functor.LaxMonoidal.right_unitality U a]
    simp only [Functor.map_comp, Category.assoc]
    rw [hn, ← reassoc_of% (natR (U.obj a) (ε U)), μgen, tensorIso_hom_fac_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc]
    simp only [tensorHom_def', Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hε]
    rw [whisker_exchange_assoc, ← Functor.LaxMonoidal.right_unitality U']
    simp
  let core : G.CoreMonoidal :=
    { εIso := εI
      μIso := μI
      μIso_hom_natural_left := fun f q => natL f q
      μIso_hom_natural_right := fun p g => natR p g
      associativity := assoc₃
      left_unitality := hlu
      right_unitality := hru }
  let : G.Monoidal := core.toMonoidal
  refine ⟨inferInstance, ⟨?_, fun a b => ?_⟩⟩
  · change (εI.hom ≫ G.map (ε U)) ≫ E.hom.app (𝟙_ X) = ε U'
    rw [Category.assoc, hε]
  · change ((μI (U.obj a) (U.obj b)).hom ≫ G.map (μ U a b)) ≫ E.hom.app (a ⊗ b) =
      (E.hom.app a ⊗ₘ E.hom.app b) ≫ μ U' a b
    rw [Category.assoc, μgen, tensorIso_hom_fac]

end MonoidalDescent
