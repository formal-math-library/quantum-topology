import Canon.Lemmas.TensorCat.CocompletionCoend
import Canon.Lemmas.TensorCat.LegFamily
import Canon.TensorCat.TwoModular

/-!
# The quotient of the coend of a 2-modular category

The quotient `f` of the coend of a 2-modular category by the annihilator of its pairing comes from
an object of the category, where its legs are dinatural and jointly epimorphic and kill exactly
what is linked trivially with every leg.
-/

universe w v₁ v₂ u₁ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory Limits

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Abelian D] {ι : C ⥤ D} [ι.Monoidal]
  {θ : 𝟭 C ≅ 𝟭 C} {F : D} {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F} {ω : F ⊗ F ⟶ 𝟙_ D} {f : D}
  {π : F ⟶ f}

/-- The quotient `f = F / Ann ω` of the coend of a 2-modular category comes from an object `f₀` of
the category, with dinatural and jointly epimorphic legs `j_X : X ⊗ X∨ ⟶ f₀`. A morphism to
`X ⊗ X∨` is killed by `j_X` when it is linked trivially with every object, and the twist of `X`
acts on the legs as an automorphism of `f₀`. -/
theorem IsTwoModular.exists_legs (h : IsTwoModular k ι θ F i ω π) {f₀ : C} (e : ι.obj f₀ ≅ f) :
    ∃ (j : ∀ X : C, X ⊗ (ᘁX : C) ⟶ f₀) (N : f₀ ≅ f₀),
      (∀ X : C, ι.map (j X) ≫ e.hom = i X ≫ π) ∧ IsLegFamily j ∧
      (∀ {X A : C} (g : A ⟶ X ⊗ (ᘁX : C)), g ≫ j X = 0 ↔
        ∀ Y : C, g ▷ (Y ⊗ (ᘁY : C)) ≫ coendPairingTangle X Y = 0) ∧
      ∀ X : C, j X ≫ N.hom = θ.hom.app X ▷ (ᘁX : C) ≫ j X := by
  obtain ⟨hC, hι, hω, -, K, incl, hK, ⟨w, ⟨hπ⟩⟩, N₀, hN₀, -, T, hT⟩ := h
  obtain ⟨-, -, -, -, -, hfin, -, hsmall⟩ := hC
  have := hι.full
  have := hι.faithful
  have hepi : Epi π := epi_of_isColimit_cofork hπ
  have hj (X : C) : ι.map (ι.preimage (i X ≫ π ≫ e.inv)) = i X ≫ π ≫ e.inv := ι.map_preimage _
  have hfam : IsLegFamily fun X => ι.preimage (i X ≫ π ≫ e.inv) := by
    refine ⟨fun {A B} g => ι.map_injective ?_, fun {Z a b} hab => ι.map_injective ?_⟩
    · rw [ι.map_comp, ι.map_comp, hj, hj, ← Category.assoc, ← Category.assoc (ι.map _)]
      exact congrArg (· ≫ π ≫ e.inv) (hω.1.1 g)
    · have h1 : π ≫ e.inv ≫ ι.map a = π ≫ e.inv ≫ ι.map b := hω.1.hom_ext fun X => by
        have h2 := congrArg ι.map (hab X)
        rw [ι.map_comp, ι.map_comp, hj] at h2
        simpa only [Category.assoc] using h2
      exact (cancel_epi e.inv).1 ((cancel_epi π).1 h1)
  have hT' (X : C) : ι.preimage (i X ≫ π ≫ e.inv) ≫ ι.preimage (e.hom ≫ T ≫ e.inv) =
      θ.hom.app X ▷ (ᘁX : C) ≫ ι.preimage (i X ≫ π ≫ e.inv) := ι.map_injective <| by
    rw [ι.map_comp, ι.map_comp, hj, ι.map_preimage]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← reassoc_of% hT, reassoc_of% hN₀ X]
  have hTepi : Epi (ι.preimage (e.hom ≫ T ≫ e.inv)) := ⟨fun a b hab => hfam.hom_ext fun X => by
    have h1 := congrArg (ι.preimage (i X ≫ π ≫ e.inv) ≫ ·) hab
    simp only [reassoc_of% hT' X] at h1
    exact (cancel_epi (θ.hom.app X ▷ (ᘁX : C))).1 h1⟩
  have hTiso : IsIso (ι.preimage (e.hom ≫ T ≫ e.inv)) := by
    have := hfin f₀ f₀
    obtain ⟨s, hs⟩ := (LinearMap.injective_iff_surjective
      (f := Linear.leftComp k f₀ (ι.preimage (e.hom ≫ T ≫ e.inv)))).1
        (fun a b hab => (cancel_epi _).1 hab) (𝟙 f₀)
    have : IsSplitMono (ι.preimage (e.hom ≫ T ≫ e.inv)) := ⟨⟨s, hs⟩⟩
    exact isIso_of_epi_of_isSplitMono _
  refine ⟨fun X => ι.preimage (i X ≫ π ≫ e.inv), asIso (ι.preimage (e.hom ≫ T ≫ e.inv)),
    fun X => ?_, hfam, fun {X A} g => ?_, hT'⟩
  · rw [hj, Category.assoc, Category.assoc, e.inv_hom_id, Category.comp_id]
  have hpair (Y : C) : ι.obj A ◁ i Y ≫ (ι.map g ≫ i X) ▷ F ≫ ω =
      Functor.LaxMonoidal.μ ι _ _ ≫ ι.map (g ▷ (Y ⊗ (ᘁY : C)) ≫ coendPairingTangle X Y) ≫
        Functor.OplaxMonoidal.η ι := by
    have h1 := hω.2 X Y
    rw [tensorHom_def', Category.assoc] at h1
    rw [comp_whiskerRight, Category.assoc, whisker_exchange_assoc, h1, ι.map_comp,
      Category.assoc, Functor.LaxMonoidal.μ_natural_left_assoc]
  have hzero : ι.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_full ι
  constructor
  · intro hg Y
    have h1 : (ι.map g ≫ i X) ≫ π = 0 := by
      have h2 := congrArg ι.map hg
      rw [ι.map_comp, hj, ι.map_zero] at h2
      rw [← cancel_mono e.inv, zero_comp]
      simpa only [Category.assoc] using h2
    have := hK.1
    obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' (Abelian.monoIsKernelOfCokernel _ hπ) _ h1
    have h2 := hpair Y
    rw [← hl, comp_whiskerRight, Category.assoc] at h2
    change _ ≫ _ ≫ incl ▷ F ≫ ω = _ at h2
    rw [hK.2.1, comp_zero, comp_zero, eq_comm, Preadditive.IsIso.comp_left_eq_zero,
      Preadditive.IsIso.comp_right_eq_zero] at h2
    exact ι.map_injective (h2.trans (ι.map_zero _ _).symm)
  · intro hg
    have := hι.hasColimits
    have := hι.preservesColimits_tensorLeft (ι.obj A)
    have h1 : (ι.map g ≫ i X) ▷ F ≫ ω = 0 :=
      (hω.1.map_of_preservesColimits (tensorLeft (ι.obj A))).hom_ext fun Y => by
        change ι.obj A ◁ i Y ≫ _ = ι.obj A ◁ i Y ≫ _
        rw [hpair, hg, ι.map_zero, zero_comp, comp_zero, comp_zero]
    have := hι.preservesColimits_tensorRight F
    have : PreservesFiniteColimits (tensorRight F) :=
      PreservesColimitsOfSize.preservesFiniteColimits _
    have hp : Epi (Abelian.factorThruImage (ι.map g ≫ i X) ▷ F) :=
      inferInstanceAs (Epi ((tensorRight F).map (Abelian.factorThruImage (ι.map g ≫ i X))))
    obtain ⟨l, hl⟩ := hK.2.2 (Abelian.image.ι (ι.map g ≫ i X)) inferInstance <| by
      rw [← cancel_epi (Abelian.factorThruImage (ι.map g ≫ i X) ▷ F), comp_zero,
        ← Category.assoc, ← comp_whiskerRight, Abelian.image.fac, h1]
    refine ι.map_injective ?_
    rw [ι.map_comp, hj, ι.map_zero, ← Category.assoc, ← Abelian.image.fac (ι.map g ≫ i X), ← hl]
    simp only [Category.assoc, reassoc_of% w, zero_comp, comp_zero]

end TensorCat
