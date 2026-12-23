import Canon.Lemmas.MicrolocalSheaf.Assembly.DerivedStalk
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactPlus
import Canon.Lemmas.MicrolocalSheaf.Manifold.Basic
import Canon.MicrolocalSheaf.SheafQuantization

/-!
# Independence of the chosen derived category

Two choices of the derived category of an abelian category are equivalent by the functor that
the identity induces. For sheaves of modules the equivalence keeps local boundedness and
micro-support and commutes with inverse image, so existence and uniqueness of a kernel with
given initial value and bound on the micro-support do not depend on the choices.

## Main results

* `CategoryTheory.derivedChange`: the comparison of two choices.
* `MicrolocalSheaf.isLocallyBounded_change_iff`, `MicrolocalSheaf.microSupport_change`.
* `MicrolocalSheaf.existsUnique_kernel_transfer`: the transfer of existence and uniqueness.
-/

universe w w' w₁ w₂ w₃ u v

open CategoryTheory Limits TopologicalSpace Opposite
open TopCat.Sheaf.Microlocal
open scoped Manifold

noncomputable section

namespace CategoryTheory

section Change

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The functor that the identity of an abelian category induces between two choices of its
derived category. -/
def derivedChange (d₁ : HasDerivedCategory.{w₁} C) (d₂ : HasDerivedCategory.{w₂} C) :
    @DerivedCategory C _ _ d₁ ⥤ @DerivedCategory C _ _ d₂ :=
  @Functor.mapDerivedCategory C _ _ d₁ C _ _ d₂ (𝟭 C) _ _ _

/-- Going to another choice and back is the identity. -/
def derivedChangeCompIso (d₁ : HasDerivedCategory.{w₁} C) (d₂ : HasDerivedCategory.{w₂} C) :
    derivedChange d₁ d₂ ⋙ derivedChange d₂ d₁ ≅ 𝟭 (@DerivedCategory C _ _ d₁) :=
  (@Functor.mapDerivedComp C _ _ C _ _ C _ _ d₁ d₂ d₁ (𝟭 C) (𝟭 C) _ _ _ _ _ _ _ _).symm ≪≫
    (letI := d₁; NatIso.mapDerived (Functor.leftUnitor (𝟭 C)) ≪≫ Functor.mapDerivedId)

instance isEquivalence_derivedChange (d₁ : HasDerivedCategory.{w₁} C)
    (d₂ : HasDerivedCategory.{w₂} C) : (derivedChange d₁ d₂).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (derivedChange d₁ d₂) (derivedChange d₂ d₁)
    (derivedChangeCompIso d₁ d₂).symm (derivedChangeCompIso d₂ d₁)).isEquivalence_functor

end Change

/-- A fully faithful change of both sides carries existence and uniqueness of an object with
given image, up to unique isomorphism compatible with the identifications, to the other side. -/
theorem existsUnique_iso_transfer {A A' B B' : Type*} [Category A] [Category A'] [Category B]
    [Category B'] (E : A ⥤ A') [E.IsEquivalence] (F : B ⥤ B') [F.IsEquivalence] {G : A ⥤ B}
    {G' : A' ⥤ B'} (θ : G ⋙ F ≅ E ⋙ G') {c : B} {c' : B'} (γ : F.obj c ≅ c') {P : A → Prop}
    {P' : A' → Prop} (hP : ∀ {X Y}, (E.obj X ≅ Y) → (P X ↔ P' Y))
    (h : (∃ X, P X ∧ Nonempty (G.obj X ≅ c)) ∧
      ∀ (X X' : A) (α : G.obj X ≅ c) (α' : G.obj X' ≅ c), P X → P X' →
        ∃! e : X ≅ X', G.map e.hom ≫ α'.hom = α.hom) :
    (∃ Y, P' Y ∧ Nonempty (G'.obj Y ≅ c')) ∧
      ∀ (Y Y' : A') (β : G'.obj Y ≅ c') (β' : G'.obj Y' ≅ c'), P' Y → P' Y' →
        ∃! e : Y ≅ Y', G'.map e.hom ≫ β'.hom = β.hom := by
  obtain ⟨⟨X₀, hX₀, ⟨α₀⟩⟩, huniq⟩ := h
  refine ⟨⟨E.obj X₀, (hP (Iso.refl _)).1 hX₀,
    ⟨(θ.app X₀).symm ≪≫ F.mapIso α₀ ≪≫ γ⟩⟩, fun Y Y' β β' hY hY' => ?_⟩
  let ε := E.objObjPreimageIso Y
  let ε' := E.objObjPreimageIso Y'
  let a := θ.app (E.objPreimage Y) ≪≫ G'.mapIso ε ≪≫ β ≪≫ γ.symm
  let a' := θ.app (E.objPreimage Y') ≪≫ G'.mapIso ε' ≪≫ β' ≪≫ γ.symm
  have key : ∀ e : E.objPreimage Y ≅ E.objPreimage Y',
      (G.map e.hom ≫ (F.preimageIso a').hom = (F.preimageIso a).hom) ↔
        G'.map (ε.inv ≫ E.map e.hom ≫ ε'.hom) ≫ β'.hom = β.hom := fun e => by
    rw [← F.map_injective.eq_iff, F.map_comp, Functor.preimageIso_hom, Functor.preimageIso_hom,
      F.map_preimage, F.map_preimage]
    simp only [a, a', Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Iso.symm_hom]
    have hn : F.map (G.map e.hom) ≫ θ.hom.app _ = θ.hom.app _ ≫ G'.map (E.map e.hom) :=
      θ.hom.naturality e.hom
    rw [reassoc_of% hn, cancel_epi, ← Category.assoc, ← Category.assoc, ← Category.assoc,
      cancel_mono, ← cancel_epi (G'.map ε.hom) (g := G'.map _ ≫ β'.hom)]
    simp only [← Functor.map_comp_assoc, Iso.hom_inv_id_assoc, Category.assoc]
  obtain ⟨e, he, hu⟩ := huniq _ _ (F.preimageIso a) (F.preimageIso a')
    ((hP ε).2 hY) ((hP ε').2 hY')
  refine ⟨ε.symm ≪≫ E.mapIso e ≪≫ ε', (key e).1 he, fun f hf => ?_⟩
  have h1 : E.map (E.preimageIso (ε ≪≫ f ≪≫ ε'.symm)).hom = ε.hom ≫ f.hom ≫ ε'.inv := by simp
  have h2 := hu (E.preimageIso (ε ≪≫ f ≪≫ ε'.symm)) ((key _).2 (by simpa [h1] using hf))
  ext
  simp [← h2]

end CategoryTheory

namespace MicrolocalSheaf

variable {k : Type u} [Ring k]

section Space

variable {X : TopCat.{u}} (d₁ : HasDerivedCategory.{w₁} (TopCat.Sheaf (ModuleCat.{u} k) X))
  (d₂ : HasDerivedCategory.{w₂} (TopCat.Sheaf (ModuleCat.{u} k) X))

/-- A sheaf in degree zero is the same for both choices. -/
def derivedChangeSingleIso :
    (letI := d₁; DerivedCategory.singleFunctor (TopCat.Sheaf (ModuleCat.{u} k) X) 0) ⋙
        derivedChange d₁ d₂ ≅
      (letI := d₂; DerivedCategory.singleFunctor (TopCat.Sheaf (ModuleCat.{u} k) X) 0) :=
  @Functor.mapDerivedCategorySingleFunctor _ _ _ d₁ _ _ _ d₂ (𝟭 _) _ _ _ 0 ≪≫
    Functor.leftUnitor _

/-- Cohomology is the same for both choices. -/
def derivedChangeHomologyIso (n : ℤ) :
    derivedChange d₁ d₂ ⋙
        (letI := d₂; DerivedCategory.homologyFunctor (TopCat.Sheaf (ModuleCat.{u} k) X) n) ≅
      (letI := d₁; DerivedCategory.homologyFunctor (TopCat.Sheaf (ModuleCat.{u} k) X) n) :=
  @Functor.mapDerivedHomologyIso _ _ _ d₁ _ _ _ d₂ (𝟭 _) _ _ _ n ≪≫ Functor.rightUnitor _

/-- The comparison commutes with shifts. -/
def derivedChangeShiftIso (i : ℤ) :
    (letI := d₁; shiftFunctor (DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) X)) i) ⋙
        derivedChange d₁ d₂ ≅
      derivedChange d₁ d₂ ⋙
        (letI := d₂; shiftFunctor (DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) X)) i) :=
  (@Functor.mapDerivedCategory _ _ _ d₁ _ _ _ d₂ (𝟭 _) _ _ _).commShiftIso i

variable {d₁ d₂} {F : @DerivedCategory _ _ _ d₁} {G : @DerivedCategory _ _ _ d₂}

/-- Local boundedness does not depend on the choice. -/
theorem isLocallyBounded_change_iff (ε : (derivedChange d₁ d₂).obj F ≅ G) :
    (letI := d₁; IsLocallyBounded F) ↔ (letI := d₂; IsLocallyBounded G) := by
  refine forall_congr' fun x => exists_congr fun U => and_congr_right' <| exists_congr fun a =>
    exists_congr fun b => forall₂_congr fun y _ => forall₂_congr fun i _ => ?_
  exact Iso.isZero_iff ((moduleStalk k y).mapIso
    (((derivedChangeHomologyIso d₁ d₂ i).app F).symm ≪≫
      (letI := d₂; (DerivedCategory.homologyFunctor _ i).mapIso ε)))

/-- Vanishing of supported stalks does not depend on the choice. -/
theorem supportStalkVanishes_change_iff (ε : (derivedChange d₁ d₂).obj F ≅ G) (Ω : Opens X)
    (x : X) :
    (letI := d₁; SupportStalkVanishes Ω x F) ↔ (letI := d₂; SupportStalkVanishes Ω x G) := by
  let S₁ := letI := d₁; DerivedCategory.singleFunctor (TopCat.Sheaf (ModuleCat.{u} k) X) 0
  let S₂ := letI := d₂; DerivedCategory.singleFunctor (TopCat.Sheaf (ModuleCat.{u} k) X) 0
  let σ : S₁ ⋙ derivedChange d₁ d₂ ≅ S₂ := derivedChangeSingleIso d₁ d₂
  let φ := fun i : ℤ => (derivedChangeShiftIso d₁ d₂ i).app F ≪≫
    (letI := d₂; (shiftFunctor (DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) X)) i).mapIso ε)
  refine forall_congr' fun i => forall_congr' fun V => forall_congr' fun _ =>
    Equiv.forall_congr
      (((Functor.FullyFaithful.ofFullyFaithful (derivedChange d₁ d₂)).homEquiv).trans
        (Iso.homCongr (σ.app (relativeOpenSheaf k Ω V)) (φ i))) fun s =>
      exists_congr fun W => exists_congr fun h => and_congr_right' ?_
  show S₁.map (relativeOpenSheafMap k Ω h) ≫ s = 0 ↔ S₂.map (relativeOpenSheafMap k Ω h) ≫
    (σ.inv.app _ ≫ (derivedChange d₁ d₂).map s ≫ (φ i).hom) = 0
  rw [σ.inv.naturality_assoc (relativeOpenSheafMap k Ω h), Functor.comp_map,
    ← Functor.map_comp_assoc]
  constructor
  · intro h0; simp [h0]
  · intro h0
    refine (derivedChange d₁ d₂).map_injective ?_
    rw [Functor.map_zero, ← cancel_mono (φ i).hom, ← cancel_epi (σ.inv.app _)]
    simpa using h0

end Space

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {Y : Type u} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I 1 Y]
  {d₁ : HasDerivedCategory.{w₁} (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of Y))}
  {d₂ : HasDerivedCategory.{w₂} (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of Y))}
  {F : @DerivedCategory _ _ _ d₁} {G : @DerivedCategory _ _ _ d₂}

/-- The micro-support does not depend on the choice. -/
theorem microSupport_change (ε : (derivedChange d₁ d₂).obj F ≅ G) :
    (letI := d₁; microSupport I F) = (letI := d₂; microSupport I G) := by
  ext p
  simp only [microSupport, Set.mem_ofPred_eq, supportStalkVanishes_change_iff ε]

end Manifold

attribute [local instance] pullback_preservesFiniteLimits pullback_additive

/-- The comparison commutes with derived inverse image. -/
def derivedChangeInverseImageIso {X Y : TopCat.{u}} (f : X ⟶ Y)
    (d₁ : HasDerivedCategory.{w₁} (TopCat.Sheaf (ModuleCat.{u} k) Y))
    (d₂ : HasDerivedCategory.{w₂} (TopCat.Sheaf (ModuleCat.{u} k) Y))
    (e₁ : HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X))
    (e₂ : HasDerivedCategory.{w'} (TopCat.Sheaf (ModuleCat.{u} k) X)) :
    (letI := d₁; letI := e₁; derivedInverseImage k f) ⋙ derivedChange e₁ e₂ ≅
      derivedChange d₁ d₂ ⋙ (letI := d₂; letI := e₂; derivedInverseImage k f) :=
  let P := TopCat.Sheaf.pullback (ModuleCat.{u} k) f
  (@Functor.mapDerivedComp _ _ _ _ _ _ _ _ _ d₁ e₁ e₂ P (𝟭 _) _ _ _ _ _ _ _ _).symm ≪≫
    (letI := d₁; letI := e₂; NatIso.mapDerived (Functor.rightUnitor P ≪≫ (Functor.leftUnitor P).symm)) ≪≫
    @Functor.mapDerivedComp _ _ _ _ _ _ _ _ _ d₁ d₂ e₂ (𝟭 _) P _ _ _ _ _ _ _ _

/-- **Transfer between choices of derived categories.** If existence and uniqueness of an object
on a manifold with bounded cohomology, micro-support in `Γ` and given inverse image along `f`
hold for one pair of derived categories, then they hold for every pair. -/
theorem existsUnique_kernel_transfer {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] {Y : Type u} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I 1 Y]
    (Γ : Set (Manifold.CotangentBundle I Y)) {X : TopCat.{u}} (f : X ⟶ TopCat.of Y)
    (S : TopCat.Sheaf (ModuleCat.{u} k) X)
    (d₁ : HasDerivedCategory.{w₁} (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of Y)))
    (e₁ : HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X))
    (d₂ : HasDerivedCategory.{w₂} (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of Y)))
    (e₂ : HasDerivedCategory.{w'} (TopCat.Sheaf (ModuleCat.{u} k) X))
    (h : letI := d₁; letI := e₁;
      (∃ K, IsLocallyBounded K ∧ microSupport I K ⊆ Γ ∧
        Nonempty ((derivedInverseImage k f).obj K ≅
          (DerivedCategory.singleFunctor _ 0).obj S)) ∧
      ∀ (K K' : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of Y)))
        (α : (derivedInverseImage k f).obj K ≅ (DerivedCategory.singleFunctor _ 0).obj S)
        (α' : (derivedInverseImage k f).obj K' ≅ (DerivedCategory.singleFunctor _ 0).obj S),
        IsLocallyBounded K → IsLocallyBounded K' → microSupport I K ⊆ Γ →
        microSupport I K' ⊆ Γ →
        ∃! e : K ≅ K', (derivedInverseImage k f).map e.hom ≫ α'.hom = α.hom) :
    letI := d₂; letI := e₂;
      (∃ K, IsLocallyBounded K ∧ microSupport I K ⊆ Γ ∧
        Nonempty ((derivedInverseImage k f).obj K ≅
          (DerivedCategory.singleFunctor _ 0).obj S)) ∧
      ∀ (K K' : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of Y)))
        (α : (derivedInverseImage k f).obj K ≅ (DerivedCategory.singleFunctor _ 0).obj S)
        (α' : (derivedInverseImage k f).obj K' ≅ (DerivedCategory.singleFunctor _ 0).obj S),
        IsLocallyBounded K → IsLocallyBounded K' → microSupport I K ⊆ Γ →
        microSupport I K' ⊆ Γ →
        ∃! e : K ≅ K', (derivedInverseImage k f).map e.hom ≫ α'.hom = α.hom := by
  obtain ⟨⟨K₀, hb, hs, hα⟩, huniq⟩ := h
  have key := existsUnique_iso_transfer (derivedChange d₁ d₂) (derivedChange e₁ e₂)
    (derivedChangeInverseImageIso f d₁ d₂ e₁ e₂) ((derivedChangeSingleIso e₁ e₂).app S)
    (P := fun K => (letI := d₁; IsLocallyBounded K ∧ microSupport I K ⊆ Γ))
    (P' := fun K => (letI := d₂; IsLocallyBounded K ∧ microSupport I K ⊆ Γ))
    (fun ε => and_congr (isLocallyBounded_change_iff ε) (by rw [microSupport_change ε]))
    ⟨⟨K₀, ⟨hb, hs⟩, hα⟩, fun K K' α α' hK hK' => huniq K K' α α' hK.1 hK'.1 hK.2 hK'.2⟩
  obtain ⟨⟨L, ⟨hLb, hLs⟩, hβ⟩, huniq'⟩ := key
  exact ⟨⟨L, hLb, hLs, hβ⟩, fun K K' α α' h1 h1' h2 h2' =>
    huniq' K K' α α' ⟨h1, h2⟩ ⟨h1', h2'⟩⟩

end MicrolocalSheaf
