import Canon.Lemmas.Bimod.Basic
import Canon.Lemmas.TensorCat.CocompletionSeparation
import Canon.Lemmas.TensorCat.DualCoendFunctor
import Canon.TensorCat.ThreeModular

/-!
# The integral of a modular category is unique up to sign

Let `f = F / Ann ω` be the quotient of the coend of a 2-modular category.  A morphism `𝟙 ⟶ f` is
determined by its values on the objects of the category, which a loop coloured by `f` encircles:
these values determine its pairing with `F`.  So the integral `μ` and the constant `λ` are unique up
to a common sign.

## Main results

* `TensorCat.IsPairingOfCoend.whiskerLeft_comp`: the pairing by loops.
* `TensorCat.isModularIntegral_iff`: the pairs `(μ, λ)` are `(μ, λ)` and `(-μ, -λ)`.
-/

universe w v₁ v₂ u₁ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory Limits Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] {ι : C ⥤ D} [ι.Monoidal]

/-- The tangle of the pairing is a loop around `Y` followed by the evaluation. -/
theorem coendPairingTangle_eq_loop [LeftRigidCategory C] (X Y : C) :
    coendPairingTangle X Y = (α_ (X ⊗ (ᘁX : C)) Y (ᘁY : C)).inv ≫
      (((α_ X (ᘁX : C) Y).hom ≫ X ◁ ((β_ (ᘁX : C) Y).hom ≫ (β_ Y (ᘁX : C)).hom) ≫
        (α_ X (ᘁX : C) Y).inv) ≫ ε_ (ᘁX : C) X ▷ Y ≫ (λ_ Y).hom) ▷ (ᘁY : C) ≫ ε_ (ᘁY : C) Y := by
  rw [coendPairingTangle, MonoidalCategory.tensorHom_def]
  monoidal

/-- The pairing of the coend with the component of `Y` is a loop around `Y` followed by the
evaluation. -/
theorem IsPairingOfCoend.whiskerLeft_comp [LeftRigidCategory C] {F : D}
    {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F} {ω : F ⊗ F ⟶ 𝟙_ D} (hω : IsPairingOfCoend ι F i ω)
    {e : F ⟶ 𝟙_ D} (he : IsCoendCounit ι F i e) {Y : C} {Ω : F ⊗ ι.obj Y ⟶ F ⊗ ι.obj Y}
    (hΩ : IsRightMonodromy ι F i Y Ω) :
    F ◁ i Y ≫ ω = F ◁ δ ι Y (ᘁY : C) ≫ (α_ F (ι.obj Y) (ι.obj (ᘁY : C))).inv ≫
      (Ω ≫ e ▷ ι.obj Y ≫ (λ_ (ι.obj Y)).hom) ▷ ι.obj (ᘁY : C) ≫ μ ι Y (ᘁY : C) ≫
        ι.map (ε_ (ᘁY : C) Y) ≫ η ι := by
  refine (hω.1.whiskerRight (Y ⊗ (ᘁY : C))).hom_ext fun X => ?_
  change i X ▷ ι.obj (Y ⊗ (ᘁY : C)) ≫ F ◁ i Y ≫ ω = i X ▷ ι.obj (Y ⊗ (ᘁY : C)) ≫ _
  rw [← tensorHom_def_assoc, hω.2, coendPairingTangle_eq_loop, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, reassoc_of% hΩ.2 X,
    ← comp_whiskerRight_assoc, he.2]
  simp only [onTensor, Functor.map_comp, Functor.Monoidal.map_associator_inv,
    Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_leftUnitor, Category.assoc,
    comp_whiskerRight, Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.whiskerRight_μ_δ_assoc]

omit [BraidedCategory C] in
/-- An endomorphism of the unit object acts on the other factor of a tensor product. -/
theorem leftUnitor_inv_comp_unit_whiskerRight (s : 𝟙_ C ⟶ 𝟙_ C) (X : C) :
    (λ_ (ι.obj X)).inv ≫ (ε ι ≫ ι.map s ≫ η ι) ▷ ι.obj X =
      ι.map ((λ_ X).inv ≫ s ▷ X ≫ (λ_ X).hom) ≫ (λ_ (ι.obj X)).inv := by
  rw [← cancel_mono (λ_ (ι.obj X)).hom]
  simp only [Functor.map_comp, Functor.Monoidal.map_leftUnitor_inv, Functor.Monoidal.map_leftUnitor,
    Functor.Monoidal.map_whiskerRight, Category.assoc, comp_whiskerRight,
    Functor.Monoidal.μ_δ_assoc, Iso.inv_hom_id, Category.comp_id]

variable [Abelian D]

/-- The tensor product of a cocompletion is additive. -/
theorem IsCocompletion.monoidalPreadditive (h : IsCocompletion ι) : MonoidalPreadditive D := by
  have key (G : D ⥤ D) (hG : PreservesColimitsOfSize.{v₁, v₁} G) : G.Additive := by
    have : PreservesFiniteColimits G := PreservesColimitsOfSize.preservesFiniteColimits G
    have := preservesBinaryBiproducts_of_preservesBinaryCoproducts G
    exact Functor.additive_of_preservesBinaryBiproducts G
  have hr M := key _ (h.preservesColimits_tensorRight M)
  have hl M := key _ (h.preservesColimits_tensorLeft M)
  exact
    { whiskerLeft_zero := fun {X Y Z} => (tensorLeft X).map_zero Y Z
      zero_whiskerRight := fun {X Y Z} => (tensorRight X).map_zero Y Z
      whiskerLeft_add := fun {X Y Z} f g => (tensorLeft X).map_add
      add_whiskerRight := fun {X Y Z} f g => (tensorRight X).map_add }

variable [RigidCategory C] {F : D} {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F} {ω : F ⊗ F ⟶ 𝟙_ D}
  {f : D} {π : F ⟶ f}

/-- A morphism `𝟙 ⟶ f` is zero when it vanishes on every object. -/
theorem IsCocompletion.eq_zero_of_loop (h : IsCocompletion ι) (hω : IsPairingOfCoend ι F i ω)
    {K : D} {incl : K ⟶ F} (hK : IsPairingAnnihilator ω incl) (hπ : incl ≫ π = 0) [Epi π]
    {e : F ⟶ 𝟙_ D} (he : IsCoendCounit ι F i e) {y : 𝟙_ D ⟶ f}
    (hy : ∀ X : C, ∃ (Ω : F ⊗ ι.obj X ⟶ F ⊗ ι.obj X) (a : f ⊗ ι.obj X ⟶ ι.obj X),
      IsRightMonodromy ι F i X Ω ∧ π ▷ ι.obj X ≫ a = Ω ≫ e ▷ ι.obj X ≫ (λ_ (ι.obj X)).hom ∧
      y ▷ ι.obj X ≫ a = 0) : y = 0 := by
  have := h.monoidalPreadditive
  have := h.preservesColimits_tensorRight F
  have : PreservesFiniteColimits (tensorRight F) :=
    PreservesColimitsOfSize.preservesFiniteColimits (tensorRight F)
  rw [← cancel_epi (pullback.fst y π), comp_zero]
  refine h.hom_ext _ _ fun X p => ?_
  obtain ⟨q, hq⟩ : ∃ q : ι.obj X ⟶ F, q = p ≫ pullback.snd y π := ⟨_, rfl⟩
  have h1 : q ≫ π = (p ≫ pullback.fst y π) ≫ y := by
    rw [hq, Category.assoc, Category.assoc, pullback.condition]
  -- the pairing with `q` vanishes
  have h2 : q ▷ F ≫ ω = 0 := (hω.1.whiskerLeft X).hom_ext fun Y => by
    change ι.obj X ◁ i Y ≫ _ = ι.obj X ◁ i Y ≫ _
    obtain ⟨Ω, a, hΩ, ha, hya⟩ := hy Y
    have h4 : q ▷ ι.obj Y ≫ π ▷ ι.obj Y ≫ a = 0 := by
      rw [← comp_whiskerRight_assoc, h1, comp_whiskerRight_assoc, hya, comp_zero]
    rw [whisker_exchange_assoc, hω.whiskerLeft_comp he hΩ, ← ha, ← whisker_exchange_assoc,
      associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, h4]
    simp
  have h3 : Limits.image.ι q ▷ F ≫ ω = 0 := by
    have : Epi (factorThruImage q ▷ F) := inferInstanceAs (Epi ((tensorRight F).map _))
    rw [← cancel_epi (factorThruImage q ▷ F), ← comp_whiskerRight_assoc, Limits.image.fac, h2,
      comp_zero]
  obtain ⟨l, hl⟩ := hK.2.2 _ inferInstance h3
  rw [← Category.assoc, ← h1, ← Limits.image.fac q, ← hl, Category.assoc, Category.assoc, hπ,
    comp_zero, comp_zero, comp_zero]

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C} {m m' : 𝟙_ D ⟶ f}
  {l l' : kˣ}

/-- The inclusion of a 2-modular category in its cocompletion is additive. -/
theorem IsTwoModular.additive (h : IsTwoModular k ι θ F i ω π) : ι.Additive := by
  obtain ⟨⟨-, ⟨a, rfl⟩, -⟩, hι, -⟩ := h
  have := hι.preservesFiniteColimits
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts ι
  exact Functor.additive_of_preservesBinaryBiproducts ι

/-- The values of the integral on the objects, for any choice of the morphisms in the definition. -/
theorem IsModularIntegral.loop_eq (h : IsModularIntegral k ι θ F i ω π m l) [Epi π]
    {e : F ⟶ 𝟙_ D} (he : IsCoendCounit ι F i e) {N : F ⟶ F} {T : f ≅ f}
    (hN : ∀ L : C, i L ≫ N = ι.map (θ.hom.app L ▷ (ᘁL : C)) ≫ i L) (hT : N ≫ π = π ≫ T.hom) {X : C}
    {Ω : F ⊗ ι.obj X ⟶ F ⊗ ι.obj X} {a : f ⊗ ι.obj X ⟶ ι.obj X} (hΩ : IsRightMonodromy ι F i X Ω)
    (ha : π ▷ ι.obj X ≫ a = Ω ≫ e ▷ ι.obj X ≫ (λ_ (ι.obj X)).hom) :
    (λ_ (ι.obj X)).inv ≫ (m ≫ T.hom) ▷ ι.obj X ≫ a = ι.map ((l : k) • θ.inv.app X) ∧
      (λ_ (ι.obj X)).inv ≫ (m ≫ T.inv) ▷ ι.obj X ≫ a =
        ι.map (((l⁻¹ : kˣ) : k) • θ.hom.app X) := by
  obtain ⟨⟨-, hι, -⟩, hF, -, -, e', -, N', T', -, -, he', -, -, hN', hT', hX⟩ := h
  obtain ⟨Ω', a', hΩ', ha', h1, h2⟩ := hX X
  obtain rfl : e' = e := hF.hom_ext fun L => (he'.2 L).trans (he.2 L).symm
  obtain rfl : N' = N := hF.hom_ext fun L => (hN' L).trans (hN L).symm
  obtain rfl : T' = T := by
    ext
    rw [← cancel_epi π, ← hT', hT]
  obtain rfl : Ω' = Ω := (hF.whiskerRight X).hom_ext fun L => (hΩ'.2 L).trans (hΩ.2 L).symm
  have := hι.preservesColimits_tensorRight (ι.obj X)
  have : PreservesFiniteColimits (tensorRight (ι.obj X)) :=
    PreservesColimitsOfSize.preservesFiniteColimits _
  have : Epi (π ▷ ι.obj X) := inferInstanceAs (Epi ((tensorRight (ι.obj X)).map π))
  obtain rfl : a' = a := by rw [← cancel_epi (π ▷ ι.obj X), ha', ha]
  exact ⟨h1, h2⟩

/-- The integral and the constant of a 2-modular category are unique up to a common sign. -/
theorem IsModularIntegral.eq_or_eq_neg (h : IsModularIntegral k ι θ F i ω π m l)
    (h' : IsModularIntegral k ι θ F i ω π m' l') : m' = m ∧ l' = l ∨ m' = -m ∧ l' = -l := by
  have hadd := h.1.additive
  obtain ⟨⟨-, -, ⟨_, _⟩, hk, -⟩, hι, hω, -, K, incl, hK, ⟨hw, ⟨hc⟩⟩, -⟩ := h.1
  have := hι.monoidalPreadditive
  have := hι.faithful
  have : Epi π := epi_of_isColimit_cofork hc
  obtain ⟨-, hF, -, -, e, -, N, T, -, -, he, -, -, hN, hT, hX⟩ := id h
  obtain ⟨s, hs⟩ : ∃ s : k → (𝟙_ D ⟶ 𝟙_ D), ∀ c, s c = ε ι ≫ ι.map (c • 𝟙 (𝟙_ C)) ≫ η ι :=
    ⟨_, fun _ => rfl⟩
  have hact (c : k) (y : 𝟙_ D ⟶ f) (X : C) (a : f ⊗ ι.obj X ⟶ ι.obj X) :
      (λ_ (ι.obj X)).inv ≫ (s c ≫ y) ▷ ι.obj X ≫ a =
        ι.map (c • 𝟙 X) ≫ (λ_ (ι.obj X)).inv ≫ y ▷ ι.obj X ≫ a := by
    have h1 : (λ_ X).inv ≫ (c • 𝟙 (𝟙_ C)) ▷ X ≫ (λ_ X).hom = c • 𝟙 X := by simp
    rw [hs, comp_whiskerRight_assoc, reassoc_of% leftUnitor_inv_comp_unit_whiskerRight (ι := ι), h1]
  have key (S : f ≅ f) (c : k) (t : ∀ X : C, X ⟶ X) (d d' : k) (hd : d' = c * d)
      (hS : ∀ (X : C) (Ω : F ⊗ ι.obj X ⟶ F ⊗ ι.obj X) (a : f ⊗ ι.obj X ⟶ ι.obj X),
        IsRightMonodromy ι F i X Ω → π ▷ ι.obj X ≫ a = Ω ≫ e ▷ ι.obj X ≫ (λ_ (ι.obj X)).hom →
        (λ_ (ι.obj X)).inv ≫ (m ≫ S.hom) ▷ ι.obj X ≫ a = ι.map (d • t X) ∧
        (λ_ (ι.obj X)).inv ≫ (m' ≫ S.hom) ▷ ι.obj X ≫ a = ι.map (d' • t X)) :
      m' = s c ≫ m := by
    rw [← cancel_mono S.hom, ← sub_eq_zero, Category.assoc]
    refine hι.eq_zero_of_loop hω hK hw he fun X => ?_
    obtain ⟨Ω, a, hΩ, ha, -⟩ := hX X
    obtain ⟨h1, h2⟩ := hS X Ω a hΩ ha
    refine ⟨Ω, a, hΩ, ha, ?_⟩
    rw [← cancel_epi (λ_ (ι.obj X)).inv, Bimod.sub_whiskerRight', Preadditive.sub_comp,
      Preadditive.comp_sub, h2, hact, h1, ← ι.map_comp, hd, Linear.smul_comp, Category.id_comp,
      smul_smul, sub_self, comp_zero]
  have h1 : m' = s (l' / l) ≫ m := key T _ (fun X => θ.inv.app X) l l' (by field_simp)
    fun X Ω a hΩ ha => ⟨(h.loop_eq he hN hT hΩ ha).1, (h'.loop_eq he hN hT hΩ ha).1⟩
  have h2 : m' = s (l / l') ≫ m := key T.symm _ (fun X => θ.hom.app X) (l⁻¹ : kˣ) (l'⁻¹ : kˣ)
    (by simp; field_simp)
    fun X Ω a hΩ ha => ⟨(h.loop_eq he hN hT hΩ ha).2, (h'.loop_eq he hN hT hΩ ha).2⟩
  -- the value on the unit object
  have h3 : (l' / l : k) = l / l' := by
    obtain ⟨Ω, a, hΩ, ha, h3, -⟩ := hX (𝟙_ C)
    have h4 := congrArg (fun y => (λ_ (ι.obj (𝟙_ C))).inv ≫ (y ≫ T.hom) ▷ ι.obj (𝟙_ C) ≫ a)
      (h1.symm.trans h2)
    simp only [Category.assoc] at h4
    rw [hact, hact, h3, ← ι.map_comp, ← ι.map_comp] at h4
    have h5 := congrArg (· ≫ ((l : k)⁻¹ • θ.hom.app (𝟙_ C))) (ι.map_injective h4)
    simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul,
      Iso.inv_hom_id_app, inv_mul_cancel_left₀ l.ne_zero] at h5
    refine hk.1 ?_
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    exact h5
  have h5 : (l' : k) = l ∨ (l' : k) = -l := by
    rw [← sq_eq_sq_iff_eq_or_eq_neg]
    field_simp at h3
    exact h3
  refine h5.imp (fun h5 => ?_) fun h5 => ?_
  · rw [h5, div_self l.ne_zero] at h1
    exact ⟨by simpa [hs] using h1, Units.ext h5⟩
  · rw [h5, neg_div, div_self l.ne_zero] at h1
    exact ⟨by simpa [hs] using h1, Units.ext h5⟩

/-- The opposites of the integral and of the constant are another such pair. -/
theorem IsModularIntegral.neg (h : IsModularIntegral k ι θ F i ω π m l) :
    IsModularIntegral k ι θ F i ω π (-m) (-l) := by
  have := h.1.additive
  have := h.1.2.1.monoidalPreadditive
  obtain ⟨h0, hF, p, p', e, e', N, T, hp, hp', he, he', ⟨h1, h2⟩, hN, hT, hX⟩ := h
  refine ⟨h0, hF, p, p', e, e', N, T, hp, hp', he, he', ⟨?_, ?_⟩, hN, hT, fun X => ?_⟩
  · simp only [Bimod.neg_whiskerRight', Preadditive.neg_comp, Preadditive.comp_neg, h1]
  · simp only [Bimod.whiskerLeft_neg', Preadditive.neg_comp, Preadditive.comp_neg, h2]
  · obtain ⟨Ω, a, hΩ, ha, h3, h4⟩ := hX X
    refine ⟨Ω, a, hΩ, ha, ?_, ?_⟩
    · simp only [Bimod.neg_whiskerRight', Preadditive.neg_comp, Preadditive.comp_neg, h3,
        Units.val_neg, neg_smul, Functor.map_neg]
    · simp only [Bimod.neg_whiskerRight', Preadditive.neg_comp, Preadditive.comp_neg, h4,
        inv_neg, Units.val_neg, neg_smul, Functor.map_neg]

/-- **The pair of the integral `μ` and the constant `λ` of a 2-modular category is unique up to a
common sign.** -/
theorem isModularIntegral_iff (h : IsModularIntegral k ι θ F i ω π m l) :
    IsModularIntegral k ι θ F i ω π m' l' ↔ m' = m ∧ l' = l ∨ m' = -m ∧ l' = -l :=
  ⟨h.eq_or_eq_neg, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exacts [h, h.neg]⟩

end TensorCat
