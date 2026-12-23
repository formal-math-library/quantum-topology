/-
3-modular categories through a coend in the category itself.
-/
import Canon.Lemmas.TensorCat.CocompletionSeparation
import Canon.Lemmas.TensorCat.DualCoendFunctor
import Canon.Lemmas.TensorCat.LegHopf
import Canon.Lemmas.TensorCat.TwistIntegral
import Canon.Lemmas.TensorCat.TwoModularStructure

/-!
# 3-modular categories with a coend in the category itself

The axioms of a 3-modular category `C` concern the coend `F = ∫ X ⊗ X∨` in a cocompletion of `C`.
When `F` is the image of a coend of `C`, they can be read in `C`.

## Main results

* `TensorCat.IsPairingAnnihilator.map`: the annihilator of a form on an object of `C` is its
  annihilator in a cocompletion.
* `TensorCat.isTwoModular_of_isDualCoend`: `C` is 2-modular when the twist of `F` preserves the
  annihilator of the pairing.
* `TensorCat.exists_isThreeModular_of_isDualCoend`: `C` is 3-modular when, moreover, `F` has a
  two-sided integral outside the annihilator.
* `TensorCat.IsThreeModular.exists_integral_of_isDualCoend`: a 3-modular category has these
  properties.
-/

universe w v₁ v₂ u₁ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory Limits Functor.LaxMonoidal Functor.OplaxMonoidal

section Integral

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {H : C} {m : H ⊗ H ⟶ H}
  {e : H ⟶ 𝟙_ C} {σ : 𝟙_ C ⟶ H}

/-- A two-sided integral goes to one under an epimorphism compatible with the multiplications and
the counits. -/
theorem IsTwoSidedIntegral.comp_epi (h : IsTwoSidedIntegral m e σ) {H' : C} (p : H ⟶ H') [Epi p]
    {m' : H' ⊗ H' ⟶ H'} {e' : H' ⟶ 𝟙_ C} (hm : (p ⊗ₘ p) ≫ m' = m ≫ p) (he : p ≫ e' = e) :
    IsTwoSidedIntegral m' e' (σ ≫ p) := by
  constructor
  · rw [← cancel_epi p, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
      comp_whiskerRight_assoc, ← MonoidalCategory.tensorHom_def_assoc, hm, reassoc_of% h.1,
      reassoc_of% he]
  · rw [← cancel_epi p, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
      MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.tensorHom_def'_assoc, hm,
      reassoc_of% h.2, reassoc_of% he]

/-- A faithful monoidal functor preserves and reflects two-sided integrals. -/
theorem isTwoSidedIntegral_map_iff {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
    (ι : C ⥤ D) [ι.Monoidal] [ι.Faithful] :
    IsTwoSidedIntegral (μ ι H H ≫ ι.map m) (ι.map e ≫ η ι) (ε ι ≫ ι.map σ) ↔
      IsTwoSidedIntegral m e σ := by
  refine and_congr ?_ ?_
  · rw [comp_whiskerRight_assoc, μ_natural_left_assoc, left_unitality_inv_assoc, Category.assoc,
      Functor.Monoidal.η_ε_assoc, ← ι.map_comp, ← ι.map_comp, ← ι.map_comp,
      ι.map_injective.eq_iff]
  · rw [MonoidalCategory.whiskerLeft_comp_assoc, μ_natural_right_assoc, right_unitality_inv_assoc,
      Category.assoc, Functor.Monoidal.η_ε_assoc, ← ι.map_comp, ← ι.map_comp, ← ι.map_comp,
      ι.map_injective.eq_iff]

end Integral

section Cocompletion

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Abelian D] {ι : C ⥤ D} [ι.Monoidal]

/-- The functor to a cocompletion preserves monomorphisms. -/
theorem IsCocompletion.mono_map (h : IsCocompletion ι) {X Y : C} (f : X ⟶ Y) [Mono f] :
    Mono (ι.map f) := by
  have := h.full
  have := h.faithful
  refine ⟨fun a b hab => h.hom_ext _ _ fun Z p => ?_⟩
  obtain ⟨x, hx⟩ := ι.map_surjective (p ≫ a)
  obtain ⟨y, hy⟩ := ι.map_surjective (p ≫ b)
  rw [← hx, ← hy, (cancel_mono f).1 (ι.map_injective (a₁ := x ≫ f) (a₂ := y ≫ f) ?_)]
  rw [ι.map_comp, ι.map_comp, hx, hy, Category.assoc, Category.assoc, hab]

omit [BraidedCategory C] [Abelian D] in
/-- The image of a form on `F ⊗ F` in a larger category, on the image of a morphism to `F`. -/
theorem map_whiskerRight_comp_pairing {F L : C} (ω : F ⊗ F ⟶ 𝟙_ C) (j : L ⟶ F) :
    ι.map j ▷ ι.obj F ≫ μ ι F F ≫ ι.map ω ≫ η ι = μ ι L F ≫ ι.map (j ▷ F ≫ ω) ≫ η ι := by
  rw [μ_natural_left_assoc, ι.map_comp_assoc]

end Cocompletion

section Annihilator

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [MonoidalCategory C] [RightRigidCategory C]
  {F K : C} {ω : F ⊗ F ⟶ 𝟙_ C} {incl : K ⟶ F}

/-- Every morphism to `F` that a form kills in the first variable factors through the annihilator
of the form. -/
theorem IsPairingAnnihilator.exists_lift (hK : IsPairingAnnihilator ω incl) {L : C} (j : L ⟶ F)
    (hj : j ▷ F ≫ ω = 0) : ∃ l : L ⟶ K, l ≫ incl = j := by
  have := (tensorRightAdjunction F (Fᘁ : C)).isLeftAdjoint
  have hp : Epi (Abelian.factorThruImage j ▷ F) :=
    (tensorRight F).map_epi (Abelian.factorThruImage j)
  obtain ⟨l, hl⟩ := hK.2.2 (Abelian.image.ι j) inferInstance <| by
    rw [← cancel_epi (Abelian.factorThruImage j ▷ F), comp_zero, ← Category.assoc,
      ← comp_whiskerRight, Abelian.image.fac, hj]
  exact ⟨Abelian.factorThruImage j ≫ l, by rw [Category.assoc, hl, Abelian.image.fac]⟩

/-- The annihilator of a form is its annihilator in a cocompletion. -/
theorem IsPairingAnnihilator.map [BraidedCategory C] {D : Type u₂} [Category.{v₂} D]
    [MonoidalCategory D] [Abelian D] {ι : C ⥤ D} [ι.Monoidal] (hι : IsCocompletion ι)
    (hK : IsPairingAnnihilator ω incl) :
    IsPairingAnnihilator (μ ι F F ≫ ι.map ω ≫ η ι) (ι.map incl) := by
  have := hι.full
  have := hι.faithful
  have := hK.1
  have hzero : ι.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_full ι
  have hmono := hι.mono_map incl
  refine ⟨hmono, ?_, fun K' j _ hj => ?_⟩
  · rw [map_whiskerRight_comp_pairing, hK.2.1, ι.map_zero, zero_comp, comp_zero]
  · obtain ⟨J, _, _, G, c, rfl, ⟨hc⟩⟩ := hι.exists_filtered_colimit K'
    choose t ht using fun s => ι.map_surjective (c.ι.app s ≫ j)
    have h0 (s : J) : t s ▷ F ≫ ω = 0 := ι.map_injective <| by
      have h1 := map_whiskerRight_comp_pairing (ι := ι) ω (t s)
      rw [ht, comp_whiskerRight_assoc, hj, comp_zero, eq_comm, Preadditive.IsIso.comp_left_eq_zero,
        Preadditive.IsIso.comp_right_eq_zero] at h1
      rw [h1, ι.map_zero]
    choose l hl using fun s => hK.exists_lift (t s) (h0 s)
    have hnat : ∀ ⦃s s' : J⦄ (g : s ⟶ s'), ι.map (G.map g) ≫ ι.map (l s') = ι.map (l s) :=
      fun s s' g => by
        have h2 := c.w g
        rw [← cancel_mono (ι.map incl), Category.assoc, ← ι.map_comp (l s'), ← ι.map_comp (l s), hl,
          hl, ht, ht, ← Category.assoc]
        exact congrArg (· ≫ j) h2
    refine ⟨hc.desc ⟨ι.obj K, { app := fun s => ι.map (l s), naturality := fun s s' g => ?_ }⟩,
      hc.hom_ext fun s => ?_⟩
    · simpa using hnat g
    · rw [hc.fac_assoc, ← ht, ← hl, ι.map_comp]

end Annihilator

section Down

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Abelian D] {ι : C ⥤ D} [ι.Monoidal]
  {θ : 𝟭 C ≅ 𝟭 C} {F K : C} {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F} {ω : F ⊗ F ⟶ 𝟙_ C} {incl : K ⟶ F}
  {m : F ⊗ F ⟶ F} {e : F ⟶ 𝟙_ C} {N : F ≅ F}
  {F' : D} {i' : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F'} {ω' : F' ⊗ F' ⟶ 𝟙_ D} {f : D} {π : F' ⟶ f}
  {μ' : 𝟙_ D ⟶ f} {l : kˣ}

/-- What a 3-modular category satisfies on a coend in the category itself. -/
theorem IsThreeModular.exists_integral_of_isDualCoend
    (h : IsThreeModular k ι θ F' i' ω' π μ' l)
    (hF : IsDualCoend ι (ι.obj F) fun L => ι.map (i L))
    (hω : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = coendPairingTangle X Y)
    (hK : IsPairingAnnihilator ω incl) (hm : IsLegMul i m)
    (he : ∀ X : C, i X ≫ e = ε_ (ᘁX : C) X)
    (hN : ∀ L : C, i L ≫ N.hom = θ.hom.app L ▷ (ᘁL : C) ≫ i L) :
    (∃ T : K ⟶ K, incl ≫ N.hom = T ≫ incl) ∧
      ∃ σ : 𝟙_ C ⟶ F, IsTwoSidedIntegral m e σ ∧ ¬ ∃ s : 𝟙_ C ⟶ K, s ≫ incl = σ := by
  obtain ⟨⟨⟨hC, hι, hω', -, K', incl', hK', ⟨w, -⟩, N', hN', ⟨T', hT'⟩, -⟩, hX⟩, -,
    hF', m', ε', σ', hm', hε', hσ', hσμ⟩ := h
  obtain ⟨-, ⟨a, ha⟩, -, hk, -, -, -, hsmall⟩ := hC
  subst ha
  have := hι.full
  have := hι.faithful
  have := hι.hasColimits
  have := hK.1
  have hmono := hι.mono_map incl
  have hl := hι.preservesColimits_tensorLeft
  have hr := hι.preservesColimits_tensorRight
  have hzero : ι.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_full ι
  obtain ⟨φ, hφ, -⟩ := hF.existsUnique_iso hF'
  have hφω : (φ.hom ⊗ₘ φ.hom) ≫ ω' = μ ι F F ≫ ι.map ω ≫ η ι :=
    hF.pair_hom_ext_of_preservesColimits hl hr fun X Y => by
      rw [tensorHom_comp_tensorHom_assoc, hφ, hφ, hω'.2, μ_natural_assoc, ← ι.map_comp_assoc, hω]
  have hφm : (φ.hom ⊗ₘ φ.hom) ≫ m' = μ ι F F ≫ ι.map m ≫ φ.hom :=
    hF.pair_hom_ext_of_preservesColimits hl hr fun X Y => by
      rw [tensorHom_comp_tensorHom_assoc, hφ, hφ, (hm' X Y).1, μ_natural_assoc,
        ← ι.map_comp_assoc, hm.left, ι.map_comp_assoc, hφ]
  have hφε : φ.hom ≫ ε' = ι.map e ≫ η ι := hF.hom_ext fun X => by
    rw [← Category.assoc, hφ, hε'.2, ← ι.map_comp_assoc, he]
  have hφN : ι.map N.hom ≫ φ.hom = φ.hom ≫ N' := hF.hom_ext fun X => by
    rw [← ι.map_comp_assoc, hN, ι.map_comp_assoc, hφ, ← Category.assoc, hφ, hN']
  have hzero' {L : C} (j : L ⟶ F) :
      (ι.map j ≫ φ.hom) ▷ F' ≫ ω' = 0 ↔ j ▷ F ≫ ω = 0 := by
    have h1 : ι.obj L ◁ φ.hom ≫ (ι.map j ≫ φ.hom) ▷ F' ≫ ω' =
        μ ι L F ≫ ι.map (j ▷ F ≫ ω) ≫ η ι := by
      rw [← map_whiskerRight_comp_pairing, ← hφω, whisker_exchange_assoc, comp_whiskerRight_assoc,
        MonoidalCategory.tensorHom_def_assoc]
    rw [← Preadditive.IsIso.comp_left_eq_zero (ι.obj L ◁ φ.hom), h1,
      Preadditive.IsIso.comp_left_eq_zero, Preadditive.IsIso.comp_right_eq_zero]
    exact ⟨fun h0 => ι.map_injective (h0.trans (ι.map_zero _ _).symm), fun h0 => by
      rw [h0, ι.map_zero]⟩
  obtain ⟨s, hs⟩ := hK'.2.2 (ι.map incl ≫ φ.hom) inferInstance ((hzero' incl).2 hK.2.1)
  obtain ⟨σ, hσ₀⟩ := ι.map_surjective (η ι ≫ σ' ≫ φ.inv)
  have hσ₁ : σ' ≫ φ.inv = ε ι ≫ ι.map σ := by rw [hσ₀, Functor.Monoidal.ε_η_assoc]
  refine ⟨?_, σ, (isTwoSidedIntegral_map_iff ι).1 ?_, ?_⟩
  · refine (hK.exists_lift (incl ≫ N.hom) ((hzero' _).1 ?_)).imp fun T hT => hT.symm
    rw [ι.map_comp, Category.assoc, hφN, ← Category.assoc, ← hs, Category.assoc, hT',
      ← Category.assoc, comp_whiskerRight_assoc, hK'.2.1, comp_zero]
  · rw [← hσ₁]
    refine hσ'.comp_epi φ.inv ?_ ?_
    · rw [← cancel_epi (φ.hom ⊗ₘ φ.hom), reassoc_of% hφm, tensorHom_comp_tensorHom_assoc,
        Iso.hom_inv_id, Category.comp_id]
      simp
    · rw [Iso.inv_comp_eq, hφε]
  · rintro ⟨t, rfl⟩
    have h1 : η ι ≫ σ' = ι.map t ≫ s ≫ incl' := by
      rw [hs, ← ι.map_comp_assoc, hσ₀, Category.assoc, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
    have h2 : μ' = 0 := by
      rw [← hσμ, ← Functor.Monoidal.ε_η_assoc (F := ι) σ', h1]
      simp [w]
    obtain ⟨_, _, _, _, _, _, T, _, _, _, _, _, _, _, hX⟩ := hX
    obtain ⟨_, E, -, -, h3, -⟩ := hX (𝟙_ C)
    have := hr (ι.obj (𝟙_ C))
    have : PreservesFiniteColimits (tensorRight (ι.obj (𝟙_ C))) :=
      PreservesColimitsOfSize.preservesFiniteColimits _
    have : (tensorRight (ι.obj (𝟙_ C))).PreservesZeroMorphisms :=
      Functor.preservesZeroMorphisms_of_preserves_initial_object
    have h4 : (0 : 𝟙_ D ⟶ f) ▷ ι.obj (𝟙_ C) = 0 := (tensorRight (ι.obj (𝟙_ C))).map_zero _ _
    rw [h2, zero_comp, h4, zero_comp, comp_zero] at h3
    have h5 : (l : k) • θ.inv.app (𝟙_ C) = 0 :=
      ι.map_injective (h3.symm.trans (ι.map_zero _ _).symm)
    have h6 : θ.inv.app (𝟙_ C) = 0 := (smul_eq_zero_iff_right l.ne_zero).1 h5
    have h7 : 𝟙 (𝟙_ C) = 0 := by
      rw [← Functor.id_obj (𝟙_ C), ← θ.hom_inv_id_app (𝟙_ C), h6, comp_zero]
    exact one_ne_zero (hk.1 (by rw [map_one, map_zero]; exact h7))

end Down

section Encircle

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  [RigidCategory C] {f : C} {j : ∀ X : C, X ⊗ (ᘁX : C) ⟶ f} {w : f ⊗ f ⟶ 𝟙_ C}

/-- A quotient of the coend with a pairing acts on every object `X`, by encircling it: the pairing
with a leg at `X` is the action, closed by the evaluation of `X`. -/
theorem exists_encircle (hw : ∀ X Y : C, (j X ⊗ₘ j Y) ≫ w = coendPairingTangle X Y) (X : C) :
    ∃ E : f ⊗ X ⟶ X, (∀ M : C, j M ▷ X ≫ E = monodromyAction M X) ∧
      (α_ f X (ᘁX : C)).inv ≫ E ▷ (ᘁX : C) ≫ ε_ (ᘁX : C) X = f ◁ j X ≫ w := by
  let g : (f ⊗ X) ⊗ (ᘁX : C) ⟶ 𝟙_ C := (α_ f X (ᘁX : C)).hom ≫ f ◁ j X ≫ w
  have hE : (tensorRightHomEquiv (f ⊗ X) (ᘁX : C) X (𝟙_ C) g ≫ (λ_ X).hom) ▷ (ᘁX : C) ≫
      ε_ (ᘁX : C) X = g := by
    apply (tensorRightHomEquiv (f ⊗ X) (ᘁX : C) X (𝟙_ C)).injective
    generalize tensorRightHomEquiv (f ⊗ X) (ᘁX : C) X (𝟙_ C) g = b
    rw [← Equiv.eq_symm_apply]
    simp only [tensorRightHomEquiv, Equiv.coe_fn_symm_mk]
    monoidal
  refine ⟨tensorRightHomEquiv (f ⊗ X) (ᘁX : C) X (𝟙_ C) g ≫ (λ_ X).hom, fun M => ?_, ?_⟩
  · refine eq_of_whiskerRight_comp_evaluation (X := (ᘁX : C)) ?_
    rw [← cancel_epi (α_ _ _ _).inv, ← coendPairingTangle_eq_monodromyAction,
      comp_whiskerRight_assoc, hE, ← associator_inv_naturality_left_assoc, ← hw,
      MonoidalCategory.tensorHom_def]
    simp [g]
  · rw [hE]
    simp [g]

/-- The right monodromy of a coend of the category itself, with its image in a larger category. -/
theorem IsDualCoend.exists_rightMonodromy {F : C} {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F}
    (hF : IsDualCoend (𝟭 C) F i) {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] (ι : C ⥤ D)
    [ι.Monoidal] (hFι : IsDualCoend ι (ι.obj F) fun L => ι.map (i L)) (X : C) :
    ∃ Ω : F ⊗ X ⟶ F ⊗ X,
      (∀ e : F ⟶ 𝟙_ C, (∀ L : C, i L ≫ e = ε_ (ᘁL : C) L) →
        ∀ L : C, i L ▷ X ≫ Ω ≫ e ▷ X ≫ (λ_ X).hom = monodromyAction L X) ∧
      IsRightMonodromy ι (ι.obj F) (fun L => ι.map (i L)) X (onTensor ι Ω) := by
  have hd : ∀ ⦃A B : C⦄ (f : A ⟶ B), f ▷ (ᘁB : C) ≫ i B = A ◁ (ᘁf) ≫ i A := fun A B f => hF.1 f
  obtain ⟨Ω, hΩ, -⟩ := (hF.whiskerRight X).2
    (fun L => ((α_ L (ᘁL : C) X).hom ≫ L ◁ ((β_ (ᘁL : C) X).hom ≫ (β_ X (ᘁL : C)).hom) ≫
      (α_ L (ᘁL : C) X).inv) ≫ i L ▷ X) fun A B f => by
    change (f ▷ (ᘁB : C)) ▷ X ≫ _ ≫ i B ▷ X = (A ◁ (ᘁf)) ▷ X ≫ _ ≫ i A ▷ X
    have h1 := whiskerRight_comp_doubleBraiding (ᘁf) X
    simp only [Category.assoc]
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_left_assoc, ← comp_whiskerRight, hd f, comp_whiskerRight,
      ← associator_inv_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, ← h1,
      MonoidalCategory.whiskerLeft_comp_assoc, associator_naturality_middle_assoc]
  have hΩ' : ∀ L : C, i L ▷ X ≫ Ω = ((α_ L (ᘁL : C) X).hom ≫
      L ◁ ((β_ (ᘁL : C) X).hom ≫ (β_ X (ᘁL : C)).hom) ≫ (α_ L (ᘁL : C) X).inv) ≫ i L ▷ X := hΩ
  refine ⟨Ω, fun e he L => ?_, hFι, fun L => ?_⟩
  · rw [reassoc_of% hΩ' L, ← comp_whiskerRight_assoc, he, monodromyAction]
  · rw [onTensor, μ_natural_left_assoc, ← ι.map_comp_assoc, hΩ', ι.map_comp_assoc,
      ← δ_natural_left, onTensor]
    simp only [Category.assoc]

omit [BraidedCategory C] in
/-- An element that pairs with the legs at `X` as the endomorphism `t` does, up to a scalar,
encircles `X` as `t`. -/
theorem encircle_eq_smul {k : Type w} [Field k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] {X : C} {E : f ⊗ X ⟶ X}
    (hE : (α_ f X (ᘁX : C)).inv ≫ E ▷ (ᘁX : C) ≫ ε_ (ᘁX : C) X = f ◁ j X ≫ w) {a : 𝟙_ C ⟶ f}
    {g : f ⟶ 𝟙_ C} {t : X ⟶ X} {p : k} (ha : (λ_ f).inv ≫ a ▷ f ≫ w = g ≫ (p • 𝟙 (𝟙_ C)))
    (hg : j X ≫ g = t ▷ (ᘁX : C) ≫ ε_ (ᘁX : C) X) :
    (λ_ X).inv ≫ a ▷ X ≫ E = p • t := by
  refine eq_of_whiskerRight_comp_evaluation (X := (ᘁX : C)) ?_
  have h1 : (λ_ X).inv ▷ (ᘁX : C) ≫ a ▷ X ▷ (ᘁX : C) = (λ_ (X ⊗ (ᘁX : C))).inv ≫
      a ▷ (X ⊗ (ᘁX : C)) ≫ (α_ f X (ᘁX : C)).inv := by monoidal
  rw [comp_whiskerRight_assoc, comp_whiskerRight_assoc, reassoc_of% h1, hE,
    ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc, ha, reassoc_of% hg,
    MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul,
    Category.comp_id]

end Encircle

section Up

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Abelian D] {ι : C ⥤ D} [ι.Monoidal]
  {θ : 𝟭 C ≅ 𝟭 C} {F K : C} {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F} {ω : F ⊗ F ⟶ 𝟙_ C} {incl : K ⟶ F}
  {m : F ⊗ F ⟶ F} {e : F ⟶ 𝟙_ C} {N : F ≅ F}

/-- (M2) in the category itself makes the category 2-modular. -/
theorem isTwoModular_of_isDualCoend (hC : IsNoetherianAbelianRibbon k θ) (hι : IsCocompletion ι)
    (hF : IsDualCoend ι (ι.obj F) fun L => ι.map (i L))
    (hω : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = coendPairingTangle X Y)
    (hK : IsPairingAnnihilator ω incl)
    (hN : ∀ L : C, i L ≫ N.hom = θ.hom.app L ▷ (ᘁL : C) ≫ i L) {T : K ⟶ K}
    (hT : incl ≫ N.hom = T ≫ incl) {f : C} {π : F ⟶ f} {w : incl ≫ π = 0}
    (hπ : IsColimit (CokernelCofork.ofπ π w)) :
    IsTwoModular k ι θ (ι.obj F) (fun L => ι.map (i L)) (μ ι F F ≫ ι.map ω ≫ η ι) (ι.map π) := by
  obtain ⟨-, ⟨a, ha⟩, -⟩ := id hC
  subst ha
  have := hι.full
  have := hι.preservesFiniteColimits
  have hzero : ι.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_full ι
  have hw : ι.map incl ≫ ι.map π = 0 := by rw [← ι.map_comp, w, ι.map_zero]
  obtain ⟨S, hS⟩ := CokernelCofork.IsColimit.desc' hπ (N.hom ≫ π) <| by
    rw [reassoc_of% hT, w, comp_zero]
  have hS' : π ≫ S = N.hom ≫ π := hS
  refine ⟨hC, hι, ⟨hF, fun X Y => ?_⟩, ι.obj_mem_essImage f, ι.obj K, ι.map incl, hK.map hι,
    ⟨hw, ⟨CokernelCofork.mapIsColimit _ hπ ι⟩⟩, ι.map N.hom, fun L => ?_,
    ⟨ι.map T, by rw [← ι.map_comp, hT, ι.map_comp]⟩, ι.map S,
    by rw [← ι.map_comp, ← hS', ι.map_comp]⟩
  · rw [μ_natural_assoc, ← ι.map_comp_assoc, hω]
  · rw [← ι.map_comp, hN, ι.map_comp]

/-- (M2) and an integral of the coend outside the annihilator make the category 3-modular. -/
theorem exists_isThreeModular_of_isDualCoend (hC : IsNoetherianAbelianRibbon k θ)
    (hι : IsCocompletion ι) (hF : IsDualCoend (𝟭 C) F i)
    (hFι : IsDualCoend ι (ι.obj F) fun L => ι.map (i L))
    (hω : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = coendPairingTangle X Y)
    (hsymm : ∀ a : 𝟙_ C ⟶ F, (λ_ F).inv ≫ a ▷ F ≫ ω = (ρ_ F).inv ≫ F ◁ a ≫ ω)
    (hK : IsPairingAnnihilator ω incl) (hm : IsLegMul i m)
    (he : ∀ X : C, i X ≫ e = ε_ (ᘁX : C) X)
    (hN : ∀ L : C, i L ≫ N.hom = θ.hom.app L ▷ (ᘁL : C) ≫ i L) {T : K ⟶ K}
    (hT : incl ≫ N.hom = T ≫ incl) {σ : 𝟙_ C ⟶ F} (hσ : IsTwoSidedIntegral m e σ)
    (hσK : ¬ ∃ s : 𝟙_ C ⟶ K, s ≫ incl = σ) :
    ∃ (f : D) (π : ι.obj F ⟶ f) (μ' : 𝟙_ D ⟶ f) (l : kˣ),
      IsThreeModular k ι θ (ι.obj F) (fun L => ι.map (i L)) (μ ι F F ≫ ι.map ω ≫ η ι) π μ' l := by
  obtain ⟨hθ, ⟨a, ha⟩, ⟨_, _⟩, hk, hsq, -, hnoeth, -⟩ := id hC
  subst ha
  have := hι.full
  have := hι.faithful
  have := hK.1
  have h2 := isTwoModular_of_isDualCoend hC hι hFι hω hK hN hT (w := cokernel.condition incl)
    (cokernelIsCokernel incl)
  obtain ⟨j, S, hj, hfam, hker, hS⟩ := h2.exists_legs (Iso.refl _)
  obtain ⟨π, hπ⟩ : ∃ π : F ⟶ cokernel incl, π = cokernel.π incl := ⟨_, rfl⟩
  have hepi : Epi π := hπ ▸ inferInstance
  rw [← hπ] at h2
  have hj' (X : C) : j X = i X ≫ π := ι.map_injective <| by
    rw [ι.map_comp, hπ, ← hj]
    simp
  have := hnoeth (cokernel incl)
  obtain ⟨w, m', e', -, γ, hw, hnd, hm', he', -, hγ⟩ := hfam.exists_structure hker
  have hS' (X : C) : j X ≫ S.inv = θ.inv.app X ▷ (ᘁX : C) ≫ j X := by
    rw [Iso.comp_inv_eq, Category.assoc, hS, ← comp_whiskerRight_assoc, Iso.inv_hom_id_app]
    simp
  have hπw : (π ⊗ₘ π) ≫ w = ω := hF.isLegFamily.pair_hom_ext fun X Y => by
    rw [tensorHom_comp_tensorHom_assoc, ← hj', ← hj', hw, hω]
  have hπm : (π ⊗ₘ π) ≫ m' = m ≫ π := hF.isLegFamily.pair_hom_ext fun X Y => by
    rw [tensorHom_comp_tensorHom_assoc, ← hj', ← hj', hm'.left, reassoc_of% hm.left X Y, hj']
  have hπe : π ≫ e' = e := hF.hom_ext fun X => by
    change i X ≫ π ≫ e' = i X ≫ e
    rw [← Category.assoc, ← hj', he', he]
  have hπS : N.hom ≫ π = π ≫ S.hom := hF.hom_ext fun X => by
    change i X ≫ N.hom ≫ π = i X ≫ π ≫ S.hom
    rw [reassoc_of% hN X, ← hj', ← Category.assoc, ← hj', hS]
  have hΛ := hσ.comp_epi π hπm hπe
  have hΛ0 : σ ≫ π ≠ 0 := fun h0 => hσK <| by
    obtain ⟨s, hs⟩ := KernelFork.IsLimit.lift'
      (Abelian.monoIsKernelOfCokernel _ (cokernelIsCokernel incl)) σ (by rw [← h0, hπ]; rfl)
    exact ⟨s, hs⟩
  have hswap (b : 𝟙_ C ⟶ F) : (λ_ _).inv ≫ (b ≫ π) ▷ _ ≫ w = (ρ_ _).inv ≫ _ ◁ (b ≫ π) ≫ w := by
    have h1 := hsymm b
    rw [← hπw, MonoidalCategory.tensorHom_def_assoc, ← comp_whiskerRight_assoc,
      ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc,
      ← MonoidalCategory.tensorHom_def_assoc, MonoidalCategory.tensorHom_def'_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, whisker_exchange_assoc,
      ← rightUnitor_inv_naturality_assoc, cancel_epi] at h1
    exact h1
  obtain ⟨p, hp⟩ := hk.2 ((σ ≫ π) ≫ S.hom ≫ e')
  obtain ⟨q, hq⟩ := hk.2 ((σ ≫ π) ≫ S.inv ≫ e')
  have hp0 : p ≠ 0 := fun h0 =>
    hfam.integral_comp_twist_ne_zero hθ hw hnd hγ hm' he' hS hΛ.2 hΛ0 <| by
      rw [← hp, h0, map_zero]
  have hq0 : q ≠ 0 := fun h0 =>
    hfam.integral_comp_inv_twist_ne_zero hθ hw hnd hm' he' hS' hΛ.2 hΛ0 <| by
      rw [← hq, h0, map_zero]
  obtain ⟨c, hc⟩ := hsq (p * q)⁻¹
  have hc1 : c * p * (c * q) = 1 := by
    rw [mul_mul_mul_comm, ← hc, inv_mul_cancel₀ (mul_ne_zero hp0 hq0)]
  let l : kˣ := ⟨c * p, c * q, hc1, by rw [mul_comm, hc1]⟩
  have hσ₁ : IsTwoSidedIntegral m e (c • σ) := by
    constructor
    · rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, hσ.1,
        Linear.comp_smul]
    · rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, hσ.2,
        Linear.comp_smul]
  have hΛ₁ := hσ₁.comp_epi π hπm hπe
  have hp' : (σ ≫ π) ≫ S.hom ≫ e' = p • 𝟙 (𝟙_ C) :=
    hp.symm.trans (Algebra.algebraMap_eq_smul_one p)
  have hq' : (σ ≫ π) ≫ S.inv ≫ e' = q • 𝟙 (𝟙_ C) :=
    hq.symm.trans (Algebra.algebraMap_eq_smul_one q)
  have hp₁ : ((c • σ) ≫ π) ≫ S.hom ≫ e' = (l : k) • 𝟙 (𝟙_ C) := by
    rw [Linear.smul_comp, Linear.smul_comp, hp', smul_smul]
  have hq₁ : ((c • σ) ≫ π) ≫ S.inv ≫ e' = ((l⁻¹ : kˣ) : k) • 𝟙 (𝟙_ C) := by
    rw [Linear.smul_comp, Linear.smul_comp, hq', smul_smul]
    rfl
  have hplus : (λ_ _).inv ≫ (((c • σ) ≫ π) ≫ S.hom) ▷ _ ≫ w =
      (S.inv ≫ e') ≫ ((l : k) • 𝟙 (𝟙_ C)) := by
    have h1 := hswap ((c • σ) ≫ N.hom)
    rw [Category.assoc (c • σ), hπS, ← Category.assoc (c • σ),
      hfam.loop_twist hθ hw hm' he' hγ hS hΛ₁.2, hp₁] at h1
    rw [h1, Category.assoc]
  have hminus : (λ_ _).inv ≫ (((c • σ) ≫ π) ≫ S.inv) ▷ _ ≫ w =
      (S.hom ≫ e') ≫ (((l⁻¹ : kˣ) : k) • 𝟙 (𝟙_ C)) := by
    have hπS' : N.inv ≫ π = π ≫ S.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, hπS, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have h1 := hswap ((c • σ) ≫ N.inv)
    rw [Category.assoc (c • σ), hπS', ← Category.assoc (c • σ),
      hfam.loop_inv_twist hθ hw hm' he' hS' hΛ₁.2, hq₁] at h1
    rw [h1, Category.assoc]
  have hmul : IsDualCoendMul ι hFι (μ ι F F ≫ ι.map m) := (isDualCoendMul_iff_LM _).2 fun X Y => by
    rw [μ_natural_assoc, ← ι.map_comp, hm.left, ι.map_comp]
  have hcounit : IsCoendCounit ι (ι.obj F) (fun L => ι.map (i L)) (ι.map e ≫ η ι) :=
    ⟨hFι, fun X => by rw [← ι.map_comp_assoc, he]⟩
  refine ⟨ι.obj (cokernel incl), ι.map π, ε ι ≫ ι.map ((c • σ) ≫ π), l, ⟨h2, hFι,
    μ ι F F ≫ ι.map m, μ ι _ _ ≫ ι.map m', ι.map e ≫ η ι, ι.map e' ≫ η ι, ι.map N.hom, ι.mapIso S,
    hmul, ?_, hcounit, ?_, (isTwoSidedIntegral_map_iff ι).2 hΛ₁, fun L => ?_, ?_, fun X => ?_⟩,
    ι.obj_mem_essImage F, hFι, μ ι F F ≫ ι.map m, ι.map e ≫ η ι, ε ι ≫ ι.map (c • σ), hmul, hcounit,
    (isTwoSidedIntegral_map_iff ι).2 hσ₁, ?_⟩
  · rw [μ_natural_assoc, ← ι.map_comp, hπm, ι.map_comp, Category.assoc]
  · rw [← ι.map_comp_assoc, hπe]
  · rw [← ι.map_comp, hN, ι.map_comp]
  · rw [← ι.map_comp, hπS, ι.map_comp, ι.mapIso_hom]
  · obtain ⟨Ω, hΩ, hΩ'⟩ := hF.exists_rightMonodromy ι hFι X
    obtain ⟨E, hE, hE'⟩ := exists_encircle hw X
    have hπE : π ▷ X ≫ E = Ω ≫ e ▷ X ≫ (λ_ X).hom := hF.isLegFamily.right_hom_ext fun L => by
      rw [hΩ e he, ← comp_whiskerRight_assoc, ← hj', hE]
    have hloop (b : 𝟙_ C ⟶ cokernel incl) : (λ_ (ι.obj X)).inv ≫ (ε ι ≫ ι.map b) ▷ ι.obj X ≫
        μ ι _ X ≫ ι.map E = ι.map ((λ_ X).inv ≫ b ▷ X ≫ E) := by
      rw [comp_whiskerRight_assoc, μ_natural_left_assoc, left_unitality_inv_assoc, ← ι.map_comp,
        ← ι.map_comp]
    refine ⟨onTensor ι Ω, μ ι _ X ≫ ι.map E, hΩ', ?_, ?_, ?_⟩
    · rw [μ_natural_left_assoc, ← ι.map_comp, hπE, onTensor, comp_whiskerRight]
      simp only [Category.assoc]
      rw [δ_natural_left_assoc, left_unitality_hom, ← ι.map_comp, ← ι.map_comp]
    · rw [Category.assoc, ι.mapIso_hom, ← ι.map_comp, hloop, encircle_eq_smul hE' hplus]
      rw [← Category.assoc, hS', Category.assoc, he']
    · rw [Category.assoc, ι.mapIso_inv, ← ι.map_comp, hloop, encircle_eq_smul hE' hminus]
      rw [← Category.assoc, hS, Category.assoc, he']
  · rw [Category.assoc, ι.map_comp]

end Up

end TensorCat
