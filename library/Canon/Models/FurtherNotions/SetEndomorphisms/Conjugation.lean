import Canon.Lemmas.ChainFactorization.HochschildUnique
import Canon.Lemmas.InfinityCat.KanExtension.ColimitCriterion
import Canon.Lemmas.InfinityCat.SectionKan.FreeInitial
import Canon.Lemmas.InfinityCat.SectionKan.PointSections
import Canon.Models.FurtherTheory.SetCentres.IntervalMonoids
import Canon.Models.FurtherNotions.SetEndomorphisms.HigherHochschild
import Canon.Models.FurtherNotions.SetEndomorphisms.UnderlyingSets

/-!
# Equivalences of algebras act on centres in sets by conjugation

The centre of an algebra over the little `0`-cubes in sets is the set of all maps of its underlying
set to itself, and an equivalence `e` of algebras sends such a map `z` to `e ∘ z ∘ e⁻¹`.

## Main result

* `FurtherNotions.SetEndomorphisms.exists_conjugation`
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  ChainFactorization FactorizationHomology FurtherTheory FurtherTheory.SetCentres

noncomputable section

namespace FurtherNotions.SetEndomorphisms

section Slices

variable {T : SSet.{1}} {J D : Type 1} [Category.{0} J] [Category.{0} D]
  (Φ : T ⊗ nerve J ⟶ nerve D)

/-- The functor at a vertex is the restriction to the vertex. -/
theorem nerveMap_slice (t : T _⦋0⦌) :
    nerveMap (slice Φ t) = lift (SSet.const t) (𝟙 _) ≫ Φ := by
  refine hom_ext_of_app_one fun e => ?_
  obtain ⟨i, j, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  exact (nerveMap_app_mk₁ (F := slice Φ t) f).trans
    (((nerve.mk₁_homEquiv_apply ((pairEdge (Edge.id t) f).map Φ)).trans
      (ComposableArrows.mk₁_hom _)).trans (congrArg (Φ.app (op ⦋1⦌))
        (Prod.ext (const_app_one (A := nerve J) t (ComposableArrows.mk₁ f)).symm rfl)))

/-- The transformation at an edge, at one object. -/
theorem sliceMap_app {t t' : T _⦋0⦌} (e : Edge t t') (j : J) : (sliceMap Φ e).app j =
    nerve.homEquiv (e.map (lift (𝟙 T) (SSet.const (nerveEquiv.symm j)) ≫ Φ)) := by
  have h : (SSet.const (nerveEquiv.symm j) : T ⟶ nerve J).app (op ⦋1⦌) e.edge =
      (nerve.edgeMk (𝟙 j)).edge :=
    (const_app_one _ _).trans (congrArg Edge.edge (nerve.edgeMk_id j)).symm
  exact congrArg nerve.homEquiv (Edge.ext (congrArg (Φ.app (op ⦋1⦌)) (Prod.ext rfl h.symm)))

end Slices

/-- Naturally equivalent maps to the nerve of a category are isomorphic, naturally along edges. -/
theorem exists_iso_of_equivalence {T : SSet.{1}} {D : Type 1} [Category.{0} D]
    {F G : T ⟶ nerve D} (h : AreNaturallyEquivalent F G) :
    ∃ i : ∀ t, nerveEquiv (F.app _ t) ≅ nerveEquiv (G.app _ t), ∀ {t t' : T _⦋0⦌} (e : Edge t t'),
      nerve.homEquiv (e.map F) ≫ (i t').hom = (i t).hom ≫ nerve.homEquiv (e.map G) := by
  obtain ⟨H, h₀, h₁, hH⟩ := h
  have hi : ∀ x, IsIso (nerve.homEquiv (componentEdge H h₀ h₁ x)) := fun x =>
    (isInvertibleEdge_iff_isIso_homEquiv _).1 (isInvertibleEdge_of_edge_eq
      (f := Edge.mk' _) (component_eq_app_σ H x) (hH x))
  exact ⟨fun t => @asIso _ _ _ _ _ (hi t), fun e => homEquiv_map_comp_componentEdge H h₀ h₁ e⟩

/-- Maps of actions are compatible with the action. -/
theorem act_map {L L' : ModuleFamily.{1} ⥤ Type}
    (hL : IsSegal ModuleFamily.indexFunctor moduleCoCartesian L)
    (hL' : IsSegal ModuleFamily.indexFunctor moduleCoCartesian L') (τ : L ⟶ L')
    (a : L.obj ModuleFamily.algebra) (m : L.obj ModuleFamily.module) :
    act hL' (τ.app _ a) (τ.app _ m) = τ.app _ (act hL a m) := by
  obtain ⟨z, hz⟩ := (bijective_actingPair hL).2 (a, m)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hz
  rw [act_eq, NatTrans.naturality_apply, NatTrans.naturality_apply, act_eq,
    NatTrans.naturality_apply]

section Conjugation

variable {T : SSet.{1}}

/-- A family of actions by all maps: its algebras are the maps of its modules to themselves, on
which edges of the parameters act by conjugation. -/
theorem exists_conjugation_of_slices {Λ : T ⊗ nerve ModuleFamily.{1} ⟶ nerve Type}
    (hs : ∀ t, IsSegal ModuleFamily.indexFunctor moduleCoCartesian (slice Λ t))
    (ha : ∀ t, ActsByAll (slice Λ t)) {X : ModuleFamily.{1}} (r : X ⟶ ModuleFamily.algebra)
    (hr : ∀ t, Function.Bijective ((slice Λ t).map r)) {G₀ G₁ : T ⟶ nerve Type}
    (h₀ : lift (𝟙 T) (SSet.const (nerveEquiv.symm ModuleFamily.module)) ≫ Λ = G₀)
    (h₁ : AreNaturallyEquivalent G₁ (lift (𝟙 T) (SSet.const (nerveEquiv.symm X)) ≫ Λ)) :
    ∃ a : ∀ t, setAt G₁ t ≃ (setAt G₀ t → setAt G₀ t), ∀ {t t' : T _⦋0⦌} (e : Edge t t') z,
      a t' (mapAt G₁ e z) ∘ mapAt G₀ e = mapAt G₀ e ∘ a t z := by
  subst h₀
  obtain ⟨i, hi⟩ := exists_iso_of_equivalence h₁
  refine ⟨fun t => Equiv.ofBijective (fun z x => act (hs t) ((slice Λ t).map r ((i t).hom z)) x) ?_,
    fun {t t'} e z => funext fun x => ?_⟩
  · exact ((actsByAll_iff_bijective_act (hs t)).1 (ha t)).comp
      ((hr t).comp (i t).toEquiv.bijective)
  · have h : (i t').hom (mapAt G₁ e z) = (sliceMap Λ e).app X ((i t).hom z) :=
      (ConcreteCategory.congr_hom (hi e) z).trans
        (ConcreteCategory.congr_hom (sliceMap_app Λ e X) _).symm
    let G₀ := lift (𝟙 T) (SSet.const (nerveEquiv.symm ModuleFamily.module)) ≫ Λ
    have h₀ : ∀ y : setAt G₀ t, mapAt G₀ e y = (sliceMap Λ e).app ModuleFamily.module y := fun y =>
      (ConcreteCategory.congr_hom (sliceMap_app Λ e ModuleFamily.module) y).symm
    have h₁ : (slice Λ t').map r ((i t').hom (mapAt G₁ e z)) =
        (sliceMap Λ e).app _ ((slice Λ t).map r ((i t).hom z)) := by
      rw [h]
      exact (NatTrans.naturality_apply (sliceMap Λ e) r _).symm
    change act (hs t') _ (mapAt G₀ e x) = mapAt G₀ e (act (hs t) _ x)
    rw [h₁, h₀]
    exact (act_map (hs t) (hs t') (sliceMap Λ e) _ x).trans (h₀ _).symm

end Conjugation

section Families

variable {C : SSet.{1}}
  (S : C ⟶ (ihom (nerve ModuleFamily.{1} ⊗ (cubeFamilies.{1} 0 : SSet.{1}))).obj (nerve TypeProd))

/-- The sets of a family of actions at one point. -/
def actionSets : C ⊗ nerve ModuleFamily.{1} ⟶ nerve Type :=
  lift (lift (snd _ _) (SSet.const (cubesVertex fun _ : Fin 1 => 1))) (fst _ _) ≫
    MonoidalClosed.uncurry S ≫ nerveMap total

/-- The sets of one action. -/
theorem slice_actionSets {B : (FunTensor (cubeFamilies.proj.{1} 0) TypeProd.proj : SSet.{1}) _⦋0⦌}
    (F : (algebraActions (cubeFamilies.proj.{1} 0) TypeProd.proj B : SSet.{1}) _⦋0⦌) {c : C _⦋0⦌}
    (h : S.app _ c = F.1) :
    slice (actionSets S) c = colours (pairing F) onePoint ⋙ total := by
  refine NerveCone.nerveMap_injective ?_
  have h₁ : nerveMap (colours (pairing F) onePoint ⋙ total) =
      nerveMap (colours (pairing F) onePoint) ≫ nerveMap total := rfl
  rw [nerveMap_slice, h₁, nerveMap_colours, SetCentres.pairing, ← h,
    homVertexEquiv_symm_app_eq_lift_comp_uncurry]
  rfl

/-- The sets of a family of actions at one family of colours. -/
theorem lift_const_actionSets (v : (nerve ModuleFamily.{1}) _⦋0⦌)
    {w : (nerve ModuleFamily.{1} ⊗ (cubeFamilies.{1} 0 : SSet.{1})) _⦋0⦌}
    (hw : w = (v, cubesVertex fun _ : Fin 1 => 1)) :
    lift (𝟙 C) (SSet.const v) ≫ actionSets S = S ≫ evalVertex _ w ≫ nerveMap total := by
  have h : lift (𝟙 C) (SSet.const v) ≫ lift (lift (snd C (nerve ModuleFamily.{1}))
      (SSet.const (cubesVertex fun _ : Fin 1 => 1))) (fst _ _) = lift (SSet.const w) (𝟙 C) := by
    subst hw
    rfl
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ MonoidalClosed.uncurry S ≫ nerveMap total)
    h)).trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap total)
      (SectionKan.comp_evalVertex S w)).symm.trans (Category.assoc _ _ _)))

variable {HC : C ⟶
  (core (FunTensor (cubeFamilies.proj.{1} 1) TypeProd.proj : SSet.{1}) : SSet.{1})}

/-- The sets of an algebra over the little intervals that is the algebra part of a family of
actions. -/
theorem areNaturallyEquivalent_intervalSets
    (hE : AreNaturallyEquivalentOver TypeProd.proj
      (MonoidalClosed.uncurry (S ≫ (MonoidalClosed.pre
        (intervalModules ▷ (cubeFamilies.{1} 0 : SSet.{1}))).app (nerve TypeProd)))
      (MonoidalClosed.uncurry (HC ≫ (core _).ι ≫ (FunTensor (cubeFamilies.proj 1) TypeProd.proj).ι ≫
        (MonoidalClosed.pre (cubesProduct (Nat.add_comm 1 0))).app (nerve TypeProd)))) :
    AreNaturallyEquivalent (HC ≫ underlyingSets 1) (lift (𝟙 C) (SSet.const
      (nerveEquiv.symm (LittleIntervals.modulesOf (intervals 1)) : (nerve ModuleFamily.{1}) _⦋0⦌)) ≫
        actionSets S) := by
  let one {n : ℕ} : (cubeFamilies.{1} n : SSet.{1}) _⦋0⦌ := cubesVertex fun _ : Fin 1 => 1
  let k : ((cubeFamilies.{1} 1 : SSet.{1}) ⊗ (cubeFamilies.{1} 0 : SSet.{1})) _⦋0⦌ := (one, one)
  obtain ⟨H, h₀, h₁, -, hH⟩ := (CatTransfer.areNaturallyEquivalentOver_comp_left
    (lift (SSet.const k) (𝟙 C)) hE).exists_invertibleTransformation
  have h : AreNaturallyEquivalent _ _ := ⟨H, h₀, h₁, hH⟩
  rw [← SectionKan.comp_evalVertex, ← SectionKan.comp_evalVertex, Category.assoc,
    SectionKan.pre_evalVertex, Category.assoc, Category.assoc, Category.assoc,
    SectionKan.pre_evalVertex] at h
  have e' : (rectNerve.{1} 1).app (op ⦋0⦌) (nerveEquiv.symm (intervals.{1} 1)) = one := rfl
  have e : (intervalModules.{1}).app (op ⦋0⦌) one =
      nerveEquiv.symm (LittleIntervals.modulesOf (intervals 1)) := by
    rw [← e']
    exact (congrArg (fun f => f.app (op ⦋0⦌) (nerveEquiv.symm (intervals.{1} 1)))
      rectNerve_comp_intervalModules).trans (nerveMap_app_mk₀ _ _)
  have e₀ := lift_const_actionSets S (nerveEquiv.symm (LittleIntervals.modulesOf (intervals 1)))
    (w := (intervalModules ▷ (cubeFamilies.{1} 0 : SSet.{1})).app _ k) (Prod.ext e rfl)
  have e₁ : (cubesProduct (Nat.add_comm 1 0)).app _ k = one :=
    cubesProduct_app_cubesVertex (Nat.add_comm 1 0) (fun _ : Fin 1 => 1) fun _ : Fin 1 => 1
  rw [e₁] at h
  rw [e₀]
  exact (h.comp_right (nerveMap total)).symm

end Families

variable {HC HC' : (core (FunTensor (cubeFamilies.proj.{1} 0) TypeProd.proj : SSet.{1}) : SSet.{1}) ⟶
  (core (FunTensor (cubeFamilies.proj.{1} 1) TypeProd.proj : SSet.{1}) : SSet.{1})}

/-- Two functors that are higher Hochschild cohomology have naturally equivalent underlying sets. -/
theorem areNaturallyEquivalent_underlyingSets (h : IsHigherHochschildCohomology TypeProd.proj 0 HC)
    (h' : IsHigherHochschildCohomology TypeProd.proj 0 HC') :
    AreNaturallyEquivalent (HC ≫ underlyingSets 1) (HC' ≫ underlyingSets 1) := by
  let one {n : ℕ} : (singleCubes.{1} n : SSet.{1}) _⦋0⦌ :=
    ⟨cubesVertex fun _ : Fin 1 => 1, (vertex_mem_fullSubcomplex_iff _).2 fun _ => rfl⟩
  let k : ((singleCubes.{1} 1 : SSet.{1}) ⊗ (singleCubes.{1} 0 : SSet.{1})) _⦋0⦌ := (one, one)
  obtain ⟨H, h₀, h₁, -, hH⟩ := (CatTransfer.areNaturallyEquivalentOver_comp_left
    (lift (SSet.const k) (𝟙 _)) (h.areNaturallyEquivalentOver h')).exists_invertibleTransformation
  have key : AreNaturallyEquivalent _ _ := ⟨H, h₀, h₁, hH⟩
  rw [← SectionKan.comp_evalVertex, ← SectionKan.comp_evalVertex] at key
  simp only [Category.assoc, SectionKan.pre_evalVertex] at key
  have e : (((singleCubes.{1} 1).ι ⊗ₘ (singleCubes.{1} 0).ι) ≫ cubesProduct (Nat.add_comm 1 0)).app
      (op ⦋0⦌) k = cubesVertex fun _ : Fin 1 => 1 :=
    cubesProduct_app_cubesVertex (Nat.add_comm 1 0) (fun _ : Fin 1 => 1) fun _ : Fin 1 => 1
  rw [e] at key
  exact key.comp_right (nerveMap total)

/-- The sets on which a family of centres acts are those of the algebras. -/
theorem lift_module_actionSets
    {S : (core (FunTensor (cubeFamilies.proj.{1} 0) TypeProd.proj : SSet.{1}) : SSet.{1}) ⟶
      (ihom (nerve ModuleFamily.{1} ⊗ (cubeFamilies.{1} 0 : SSet.{1}))).obj (nerve TypeProd)}
    (h : S ≫ (MonoidalClosed.pre (moduleInclusion (cubeFamilies.{1} 0 : SSet.{1}))).app _ =
      (core _).ι ≫ (FunTensor (cubeFamilies.proj.{1} 0) TypeProd.proj).ι) :
    lift (𝟙 _) (SSet.const (nerveEquiv.symm ModuleFamily.module : (nerve ModuleFamily.{1}) _⦋0⦌)) ≫
      actionSets S = underlyingSets 0 := by
  rw [lift_const_actionSets S (nerveEquiv.symm ModuleFamily.module) (w := (moduleInclusion
    (cubeFamilies.{1} 0 : SSet.{1})).app (op ⦋0⦌) (cubesVertex fun _ : Fin 1 => 1)) rfl,
    ← SectionKan.pre_evalVertex, Category.assoc, reassoc_of% h]
  rfl

/-- **In sets higher Hochschild cohomology of an algebra over the little `0`-cubes is the set of all
maps of its set to itself, on which equivalences of algebras act by conjugation.** -/
theorem exists_conjugation (h : IsHigherHochschildCohomology TypeProd.proj 0 HC) :
    ∃ a : ∀ B, setAt (HC ≫ underlyingSets 1) B ≃
        (setAt (underlyingSets 0) B → setAt (underlyingSets 0) B), ∀ {B B'} (e : Edge B B') z,
      a B' (mapAt (HC ≫ underlyingSets 1) e z) ∘ mapAt (underlyingSets 0) e =
        mapAt (underlyingSets 0) e ∘ a B z := by
  obtain ⟨HC', h'⟩ := exists_isEnvelopeHochschildCohomology
  have hHC := areNaturallyEquivalent_underlyingSets h (isHigherHochschildCohomology_of_envelope h')
  obtain ⟨S, -, hSB, hSc, hE⟩ := h'
  have hs : ∀ B, IsSegal ModuleFamily.indexFunctor moduleCoCartesian (slice (actionSets S) B) :=
    fun B => by
      obtain ⟨F, -, hF⟩ := hSc B
      rw [slice_actionSets S F hF]
      exact (isPairing_pairing _).isSegal_colours onePoint
  have ha : ∀ B, ActsByAll (slice (actionSets S) B) := fun B => by
    obtain ⟨F, hc, hF⟩ := hSc B
    rw [slice_actionSets S F hF]
    exact actsByAll_of_isCentre hc
  exact exists_conjugation_of_slices hs ha
    (X := LittleIntervals.modulesOf (intervals 1)) (ModuleFamily.regroup _ fun _ => (0 : Fin 1))
    (fun B => bijective_regroup (hs B) _ _) (lift_module_actionSets hSB)
    (hHC.trans (areNaturallyEquivalent_intervalSets S hE))

end FurtherNotions.SetEndomorphisms

end
