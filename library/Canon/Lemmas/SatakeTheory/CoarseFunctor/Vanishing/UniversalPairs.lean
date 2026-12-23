import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Canon.Lemmas.SatakeTheory.Tori.Mates.CarriedWords

/-!
# Universal arrows from pairs of colours and modules

Let the objects over an operator be pairs of a colour and a module, with an operation by which the
colour acts.  When the values of this action have universal arrows to transports of modules along
another operation, the pairs have universal arrows over the action to these transports.  This is
stated on homotopy categories, naturally in the colour and in the module.

See more: Lurie, *Higher algebra*, Section 4.2.1.

## Main results

* `SatakeTheory.exists_universalAction`: universal arrows and cocartesian arrows.
* `SatakeTheory.exists_universalPairs`: the universal arrows of families of pairs.
* `SatakeTheory.exists_pairModules`, `SatakeTheory.exists_pairColours`: the two parts of the pairs.
-/

universe w

open CategoryTheory Functor SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
open InfinityCat.SegalFibration (mapHo mapHo_comp)

noncomputable section

namespace SatakeTheory

section

variable {𝒴 𝒮 𝒟 ℬ 𝒵 : Type*} [Category* 𝒴] [Category* 𝒮] [Category* 𝒟] [Category* ℬ] [Category* 𝒵]

/-- **Universal arrows over a category**: let the functors `P` and `G` send an object to the ends of
strongly cocartesian arrows over one arrow, and let `η` be universal arrows to the values of `P`.
After strongly cocartesian arrows over `f`, they are universal among the arrows over `f` to the
values of `G`. -/
theorem exists_universalAction {q : 𝒴 ⥤ 𝒮} {s₀ s₁ s : 𝒮} {r : s₀ ⟶ s₁} {f : s ⟶ s₁}
    (Λ : ℬ ⥤ q.Fiber s₁) [Λ.Full] [Λ.Faithful] {P : 𝒟 ⥤ ℬ} {D G : 𝒟 ⥤ 𝒴}
    (hG : ∀ {F F' : 𝒟} (h : F ⟶ F'), q.IsHomLift (𝟙 s₁) (G.map h))
    (τ : D ⟶ P ⋙ Λ ⋙ Fiber.fiberInclusion) (hτ : ∀ F, q.IsStronglyCocartesian r (τ.app F))
    (τ' : D ⟶ G) (hτ' : ∀ F, q.IsStronglyCocartesian r (τ'.app F))
    {W : 𝒵 ⥤ 𝒴} {β : 𝒵 ⥤ ℬ} (ω₀ : W ⟶ β ⋙ Λ ⋙ Fiber.fiberInclusion)
    (hω₀ : ∀ Z, q.IsStronglyCocartesian f (ω₀.app Z)) {T : 𝒵 ⥤ 𝒟} (η : β ⟶ T ⋙ P)
    (hη : ∀ Z, P.IsUniversalArrowTo (η.app Z)) :
    ∃ ω : W ⟶ T ⋙ G, (∀ Z, q.IsHomLift f (ω.app Z)) ∧ ∀ Z F (ψ : W.obj Z ⟶ G.obj F),
      q.IsHomLift f ψ → ∃! h : T.obj Z ⟶ F, ω.app Z ≫ G.map h = ψ := by
  have hΛ {B B' : ℬ} (a : B ⟶ B') :
      q.IsHomLift (𝟙 s₁) ((Λ ⋙ Fiber.fiberInclusion).map a) := (Λ.map a).2
  -- the transports of the two functors are isomorphic
  let e F : (P ⋙ Λ ⋙ Fiber.fiberInclusion).obj F ≅ G.obj F :=
    IsStronglyCocartesian.codomainIsoOfBaseIso q (g := Iso.refl s₁) (Category.comp_id r).symm
      (τ.app F) (τ'.app F)
  have he F : τ.app F ≫ (e F).hom = τ'.app F :=
    IsStronglyCocartesian.fac q r (τ.app F) (Category.comp_id r).symm (τ'.app F)
  have he' F : q.IsHomLift (𝟙 s₁) (e F).hom :=
    IsStronglyCocartesian.map_isHomLift q r (τ.app F) (Category.comp_id r).symm (τ'.app F)
  let κ : P ⋙ Λ ⋙ Fiber.fiberInclusion ≅ G := NatIso.ofComponents e fun {F F'} h => by
    have := hG h
    have : q.IsHomLift (𝟙 s₁) ((P ⋙ Λ ⋙ Fiber.fiberInclusion).map h) := hΛ (P.map h)
    refine IsStronglyCocartesian.ext q r (τ.app F) (𝟙 s₁) ?_
    rw [reassoc_of% he, ← τ'.naturality, ← τ.naturality_assoc, he]
  let ω : W ⟶ T ⋙ G := ω₀ ≫ whiskerRight η _ ≫ whiskerLeft T κ.hom
  have hω Z F (h : T.obj Z ⟶ F) : ω.app Z ≫ G.map h =
      ω₀.app Z ≫ (Λ ⋙ Fiber.fiberInclusion).map (η.app Z ≫ P.map h) ≫ (e F).hom := by
    rw [Functor.map_comp, Category.assoc]
    refine (Category.assoc _ _ _).trans (congrArg (ω₀.app Z ≫ ·) ?_)
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (κ.hom.naturality h).symm)
  refine ⟨ω, fun Z => ?_, fun Z F ψ hψ => ?_⟩
  · have := hΛ (η.app Z)
    have h : q.IsHomLift f
      (ω₀.app Z ≫ (Λ ⋙ Fiber.fiberInclusion).map (η.app Z) ≫ (e (T.obj Z)).hom) := inferInstance
    exact h
  · let ψ' := IsStronglyCocartesian.map q f (ω₀.app Z) (g := 𝟙 s₁) (Category.comp_id f).symm ψ
    have hψ' : q.IsHomLift (𝟙 s₁) (ψ' ≫ (e F).inv) := inferInstance
    obtain ⟨a, ha⟩ := Λ.map_surjective (⟨ψ' ≫ (e F).inv, hψ'⟩ : Λ.obj (β.obj Z) ⟶ Λ.obj (P.obj F))
    have ha' : (Λ ⋙ Fiber.fiberInclusion).map a = ψ' ≫ (e F).inv :=
      congrArg Fiber.fiberInclusion.map ha
    have key (h : T.obj Z ⟶ F) : ω.app Z ≫ G.map h = ψ ↔ η.app Z ≫ P.map h = a := by
      have := hΛ (η.app Z ≫ P.map h)
      rw [hω, ← (Λ ⋙ Fiber.fiberInclusion).map_injective.eq_iff, ha', Iso.eq_comp_inv]
      refine ⟨fun h' => IsStronglyCocartesian.ext q f (ω₀.app Z) (𝟙 s₁) ?_, fun h' => ?_⟩
      · rw [h', IsStronglyCocartesian.fac]
      · rw [h', IsStronglyCocartesian.fac]
    simpa only [key] using (hη Z F).existsUnique a

/-- A transformation between functors of two variables, in both variables at once. -/
theorem exists_uncurry {F : 𝒮 × 𝒟 ⥤ 𝒴} {G : 𝒮 ⥤ 𝒟 ⥤ ℬ} {H : ℬ ⥤ 𝒴}
    (η : curry.obj F ⟶ G ⋙ (whiskeringRight _ _ _).obj H) :
    ∃ η' : F ⟶ uncurry.obj G ⋙ H, ∀ Z, η'.app Z = (η.app Z.1).app Z.2 := by
  let ε : G ⋙ (whiskeringRight _ _ _).obj H ⟶ curry.obj (uncurry.obj G ⋙ H) :=
    { app X := { app Y := 𝟙 _ } }
  refine ⟨(fullyFaithfulCurry (C := 𝒮) (D := 𝒟) (E := 𝒴)).preimage (η ≫ ε), fun Z => ?_⟩
  exact (NatTrans.congr_app (NatTrans.congr_app
    (fullyFaithfulCurry.map_preimage (η ≫ ε)) Z.1) Z.2).trans (Category.comp_id _)

end

variable {O O' : Type w} [Category.{0} O] [Category.{0} O'] {Y R : SSet.{w}} {q : Y ⟶ nerve O}
  {r : R ⟶ nerve O'} (hq : InnerFibration q)

include hq in
/-- A carried family has cocartesian arrows to its end. -/
theorem Carries.exists_natTrans_ι {K : SSet.{w}} {s s' : O} {f : s ⟶ s'}
    {g : K ⟶ (fibre q (nerveEquiv.symm s) : SSet.{w})}
    {a : K ⟶ (fibre q (nerveEquiv.symm s') : SSet.{w})} (h : Carries q f g a) :
    ∃ σ : mapHo (g ≫ (fibre _ _).ι) ⟶ mapHo (a ≫ (fibre _ _).ι),
      ∀ x, (indexFunctor q).IsStronglyCocartesian f (σ.app x) := by
  rw [mapHo_comp, mapHo_comp]
  exact h.exists_natTrans_fibreToFiber hq

variable {A C P : SSet.{w}} {s₀ s₁ s : O} {s' : O'}
  {g : A ⊗ C ⟶ (fibre q (nerveEquiv.symm s) : SSet.{w})}
  {i : C ⟶ (fibre q (nerveEquiv.symm s₀) : SSet.{w})}

include hq in
/-- The modules of a family of pairs. -/
theorem exists_pairModules {t : s ⟶ s₀} (h : Carries q t g (snd _ _ ≫ i)) :
    ∃ τ : hoPair A C ⋙ mapHo (g ≫ (fibre _ _).ι) ⟶
        CategoryTheory.Prod.snd _ _ ⋙ mapHo (i ≫ (fibre _ _).ι),
      ∀ Z, (indexFunctor q).IsStronglyCocartesian t (τ.app Z) := by
  obtain ⟨σ, hσ⟩ := h.exists_natTrans_ι hq
  have e : hoPair A C ⋙ mapHo ((snd A C ≫ i) ≫ (fibre _ _).ι) =
      CategoryTheory.Prod.snd _ _ ⋙ mapHo (i ≫ (fibre _ _).ι) := by
    rw [Category.assoc, mapHo_comp, ← Functor.assoc, hoPair_comp_snd]
  exact e ▸ ⟨whiskerLeft (hoPair A C) σ, fun _ => hσ _⟩

/-- The colours of a family of pairs. -/
theorem exists_pairColours [Quasicategory A] [Quasicategory C] (hr : InnerFibration r) {c : Y ⟶ R}
    {c' : (fibre q (nerveEquiv.symm s) : SSet.{w}) ⟶ fibre r (nerveEquiv.symm s')}
    (hc : c' ≫ (fibre _ _).ι = (fibre _ _).ι ≫ c)
    {v : A ⟶ (fibre r (nerveEquiv.symm s') : SSet.{w})}
    (h : AreNaturallyEquivalent (g ≫ c') (fst _ _ ≫ v)) :
    ∃ γ : (hoPair A C ⋙ mapHo (g ≫ (fibre _ _).ι)) ⋙ mapHo c ≅
        CategoryTheory.Prod.fst _ _ ⋙ mapHo (v ≫ (fibre _ _).ι),
      ∀ Z, (indexFunctor r).IsHomLift (𝟙 s') (γ.hom.app Z) := by
  have := quasicategory_of_innerFibration r
  have := quasicategory_fibre r (nerveEquiv.symm s')
  have := quasicategory_tensorObj A C
  obtain ⟨e⟩ := h.nonempty_iso_hoFunctor
  let γ := isoWhiskerLeft (hoPair A C) (isoWhiskerRight e
    (fibreToFiber r (nerveEquiv.symm s') ⋙ Fiber.fiberInclusion))
  have e₁ : hoPair A C ⋙ mapHo (g ≫ c') ⋙ mapHo (fibre r (nerveEquiv.symm s')).ι =
      (hoPair A C ⋙ mapHo (g ≫ (fibre _ _).ι)) ⋙ mapHo c := by
    rw [Functor.assoc, ← mapHo_comp, ← mapHo_comp, Category.assoc, Category.assoc, hc]
  have e₂ : hoPair A C ⋙ mapHo (fst A C ≫ v) ⋙ mapHo (fibre r (nerveEquiv.symm s')).ι =
      CategoryTheory.Prod.fst _ _ ⋙ mapHo (v ≫ (fibre _ _).ι) := by
    rw [mapHo_comp, Functor.assoc, ← mapHo_comp, ← Functor.assoc, hoPair_comp_fst]
  exact e₁ ▸ e₂ ▸ ⟨γ, fun _ => ((fibreToFiber r (nerveEquiv.symm s')).map (e.hom.app _)).2⟩

include hq in
/-- **Universal arrows from pairs**: let `P` be the objects over `s₁`, where `F` is the transport of
the modules `i` along `r` and `b` is the action of the pairs `g` along `f`.  Universal arrows from
`b` to the values of `F` give universal arrows over `f` from the pairs to transports of modules. -/
theorem exists_universalPairs {r : s₀ ⟶ s₁} {f : s ⟶ s₁}
    {M : P ⟶ (fibre q (nerveEquiv.symm s₁) : SSet.{w})} (hM : InfinityCat.IsEquivalence M)
    {F : C ⟶ P} (hr : Carries q r i (F ≫ M)) {b : A ⊗ C ⟶ P} (hf : Carries q f g (b ≫ M))
    {T : ((truncation 2).obj A).HomotopyCategory × ((truncation 2).obj C).HomotopyCategory ⥤
      ((truncation 2).obj C).HomotopyCategory} (η : hoPair A C ⋙ mapHo b ⟶ T ⋙ mapHo F)
    (hη : ∀ Z, (mapHo F).IsUniversalArrowTo (η.app Z))
    {G : ((truncation 2).obj C).HomotopyCategory ⥤ ((truncation 2).obj Y).HomotopyCategory}
    (hG : ∀ {N N'} (h : N ⟶ N'), (indexFunctor q).IsHomLift (𝟙 s₁) (G.map h))
    (τ : mapHo (i ≫ (fibre _ _).ι) ⟶ G)
    (hτ : ∀ N, (indexFunctor q).IsStronglyCocartesian r (τ.app N)) :
    ∃ ω : hoPair A C ⋙ mapHo (g ≫ (fibre _ _).ι) ⟶ T ⋙ G,
      (∀ Z, (indexFunctor q).IsHomLift f (ω.app Z)) ∧
      ∀ Z N (ψ : (hoPair A C ⋙ mapHo (g ≫ (fibre _ _).ι)).obj Z ⟶ G.obj N),
        (indexFunctor q).IsHomLift f ψ → ∃! h : T.obj Z ⟶ N, ω.app Z ≫ G.map h = ψ := by
  have := quasicategory_of_innerFibration q
  have := quasicategory_fibre q (nerveEquiv.symm s₁)
  have := isEquivalence_fibreToFiber q (nerveEquiv.symm s₁)
  have : (mapHo M).IsEquivalence := isEquivalence_hoFunctor_map hM
  have hΛ : (mapHo M ⋙ fibreToFiber q (nerveEquiv.symm s₁)).IsEquivalence := inferInstance
  let Λ : ((truncation 2).obj P).HomotopyCategory ⥤ (indexFunctor q).Fiber s₁ :=
    mapHo M ⋙ fibreToFiber q (nerveEquiv.symm s₁)
  have : Λ.IsEquivalence := hΛ
  have e {K : SSet.{w}} (a : K ⟶ P) : mapHo ((a ≫ M) ≫ (fibre _ _).ι) =
      mapHo a ⋙ Λ ⋙ Fiber.fiberInclusion := by
    rw [mapHo_comp, mapHo_comp]
    rfl
  obtain ⟨ρ, hρ⟩ : ∃ ρ : mapHo (i ≫ (fibre _ _).ι) ⟶ mapHo F ⋙ Λ ⋙ Fiber.fiberInclusion,
      ∀ N, (indexFunctor q).IsStronglyCocartesian r (ρ.app N) := e F ▸ hr.exists_natTrans_ι hq
  obtain ⟨ω, hω⟩ : ∃ ω : mapHo (g ≫ (fibre _ _).ι) ⟶ mapHo b ⋙ Λ ⋙ Fiber.fiberInclusion,
      ∀ Z, (indexFunctor q).IsStronglyCocartesian f (ω.app Z) := e b ▸ hf.exists_natTrans_ι hq
  let ω₀ : hoPair A C ⋙ mapHo (g ≫ (fibre _ _).ι) ⟶
    (hoPair A C ⋙ mapHo b) ⋙ Λ ⋙ Fiber.fiberInclusion := whiskerLeft (hoPair A C) ω
  exact exists_universalAction Λ hG ρ hρ τ hτ ω₀ (fun _ => hω _) η hη

end SatakeTheory

end
