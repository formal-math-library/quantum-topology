import Canon.Lemmas.SatakeTheory.Tori.Orbit.FamilyObjects

/-!
# Families of pairs

Let transport along two transformations `F ⟶ G` and `F ⟶ c`, where `c` is constant, split the
fibres of a family over the values of a functor `F`.  Then a family of objects over `F` is a pair
of a family over `G` and one over `c`.

See more: Lurie, *Higher topos theory*, Section 3.3.1.

## Main results

* `SatakeTheory.IsFamilyObject.exists_isEquivalence_lift`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat LanglandsTheory

namespace SatakeTheory

section Fibres

variable {O D : Type u} [Category.{0} O] [Category.{0} D] {R M M₀ : SSet.{u}} {r : R ⟶ nerve O}
  {F G : D ⥤ O} {c : O} {α : F ⟶ G} {β : F ⟶ (Functor.const D).obj c} {a : M ⟶ R} {b : M ⟶ nerve D}
  {a₀ : M₀ ⟶ R} {b₀ : M₀ ⟶ nerve D} {T : M ⟶ M₀}
  {κ : M ⟶ (fibre r (nerveEquiv.symm c) : SSet.{u})}

/-- **Products fibre by fibre**: transports to a base change and to a fixed fibre. -/
theorem isEquivalence_fibreMap_lift (hr : IsCoCartesianFibration r)
    (sM : IsPullback a b r (nerveMap F)) (sM₀ : IsPullback a₀ b₀ r (nerveMap G))
    (hb : lift T κ ≫ fst _ _ ≫ b₀ = b) (hT : IsTransportOf r α b a (T ≫ a₀))
    (hκ : IsTransportOf r β b a (κ ≫ (fibre r _).ι)) (X : D)
    (hX : ∃ (A : (fibre r (nerveEquiv.symm (F.obj X)) : SSet.{u}) ⟶
          fibre r (nerveEquiv.symm (G.obj X)))
        (B : (fibre r (nerveEquiv.symm (F.obj X)) : SSet.{u}) ⟶ fibre r (nerveEquiv.symm c)),
      IsAssociatedFunctor r (nerve.edgeMk (α.app X)) A ∧
        IsAssociatedFunctor r (nerve.edgeMk (β.app X)) B ∧ IsEquivalence (lift A B)) :
    IsEquivalence (fibreMap (lift T κ) hb (nerveEquiv.symm X)) := by
  obtain ⟨A, B, hA, hB, hAB⟩ := hX
  have := hr.1
  have := fun P => quasicategory_fibre r (nerveEquiv.symm P)
  have hv : ∀ (F : D ⥤ O), (nerveMap F).app (op ⦋0⦌) (nerveEquiv.symm X) =
    nerveEquiv.symm (F.obj X) := fun F => ComposableArrows.ext₀ rfl
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback sM (hv F)
  obtain ⟨e₀, he₀⟩ := exists_fibre_iso_of_isPullback sM₀ (hv G)
  let V := (fibre r (nerveEquiv.symm c) : SSet.{u})
  let f : (fibre b (nerveEquiv.symm X) : SSet.{u}) ⟶ fibre b₀ (nerveEquiv.symm X) :=
    fibreMap T (by rw [← hb, lift_fst_assoc]) _
  have h : IsEquivalence (lift f ((fibre b (nerveEquiv.symm X)).ι ≫ κ)) := by
    refine isEquivalence_lift_of_iso e e₀ (Iso.refl V) ?_ ?_ hAB
    · refine hT.areNaturallyEquivalent_fibre hr X hA he ?_
      rw [Category.assoc, he₀, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ a₀) (Subcomplex.lift_ι _ _)
    · refine hκ.areNaturallyEquivalent_fibre hr X hB he ?_
      rw [Iso.refl_hom, Category.comp_id, Category.assoc]
      rfl
  let i := SectionKan.fibreFstCompIso b₀ V (nerveEquiv.symm X)
  have h' : fibreMap (lift T κ) hb (nerveEquiv.symm X) ≫ i.hom =
      lift f ((fibre b (nerveEquiv.symm X)).ι ≫ κ) := by
    subst hb
    refine CartesianMonoidalCategory.hom_ext _ _ ((cancel_mono (fibre b₀ _).ι).1 ?_)
      ((SectionKan.fibreMap_lift_snd b₀ T κ _).trans (lift_snd _ _).symm)
    rw [lift_fst]
    exact (SectionKan.fibreMap_lift_fst b₀ T κ _).trans (Straightening.fibreMap_ι _ _ _).symm
  have := (h' ▸ h).iso_comp_iso (Iso.refl _) i.symm
  simpa using this

variable {Q : SSet.{u}}

/-- **Families over a category with a transport to a fixed fibre are products.** -/
theorem isEquivalence_lift_transport_const (hr : IsCoCartesianFibration r)
    (sM : IsPullback a b r (nerveMap F)) (sM₀ : IsPullback a₀ b₀ r (nerveMap G))
    (hb : T ≫ b₀ = b) (hT : IsTransportOf r α b a (T ≫ a₀))
    (hκ : IsTransportOf r β b a (κ ≫ (fibre r _).ι))
    (h : ∀ X, ∃ (A : (fibre r (nerveEquiv.symm (F.obj X)) : SSet.{u}) ⟶
          fibre r (nerveEquiv.symm (G.obj X)))
        (B : (fibre r (nerveEquiv.symm (F.obj X)) : SSet.{u}) ⟶ fibre r (nerveEquiv.symm c)),
      IsAssociatedFunctor r (nerve.edgeMk (α.app X)) A ∧
        IsAssociatedFunctor r (nerve.edgeMk (β.app X)) B ∧ IsEquivalence (lift A B)) :
    IsEquivalence (lift T κ) := by
  have := hr.1
  have := quasicategory_fibre r (nerveEquiv.symm c)
  have hM : IsCoCartesianFibration b := .of_isPullback sM hr
  have hM₀ : IsCoCartesianFibration b₀ := .of_isPullback sM₀ hr
  have hb' : lift T κ ≫ fst _ _ ≫ b₀ = b := by rw [lift_fst_assoc, hb]
  have hc : ∀ e, IsCoCartesianEdge b e →
      IsCoCartesianEdge (fst _ _ ≫ b₀) ((lift T κ).app _ e) := fun e he => by
    have he' := hr.isCoCartesianEdge_app_of_isPullback sM he
    obtain ⟨H, hH, hH₀, hH₁, hHe⟩ := hT
    obtain ⟨H', hH', hH₀', hH₁', hHe'⟩ := hκ
    refine SectionKan.isCoCartesianEdge_fst_comp (.of_isPullback sM₀ ?_) ?_
    · have := isCoCartesianEdge_app_end hr.1 H e (by rwa [hH₀]) hHe
      rwa [hH₁] at this
    · have := isCoCartesianEdge_app_end hr.1 H' e (by rwa [hH₀']) hHe'
      rw [hH₁'] at this
      obtain ⟨I⟩ := IsCoCartesianEdge.invStruct_fibre (Edge.mk' (κ.app _ e)) this
      exact ⟨I.ofEq rfl⟩
  suffices h' : ∀ s, IsEquivalence (fibreMap (lift T κ) hb' s) by
    subst hb'
    exact isEquivalence_of_fibrewise (SectionKan.isCoCartesianFibration_fst_comp hM₀) hM hc h'
  intro s
  obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective s
  exact isEquivalence_fibreMap_lift hr sM sM₀ hb' hT hκ X (h X)

end Fibres

section Families

variable {O D : Type u} [Category.{0} O] [Category.{0} D] {R S S₀ S₁ : SSet.{u}} {r : R ⟶ nerve O}
  {F G : D ⥤ O} {c : O} {α : F ⟶ G} {β : F ⟶ (Functor.const D).obj c}
  {ev : nerve D ⊗ S ⟶ R} {ev₀ : nerve D ⊗ S₀ ⟶ R} {ev₁ : nerve D ⊗ S₁ ⟶ R}

/-- The objects over a category with two complementary transports, as a product over it. -/
theorem exists_isEquivalence_lift_transport_const (hr : IsCoCartesianFibration r)
    (h : ∀ X, ∃ (A : (fibre r (nerveEquiv.symm (F.obj X)) : SSet.{u}) ⟶
          fibre r (nerveEquiv.symm (G.obj X)))
        (B : (fibre r (nerveEquiv.symm (F.obj X)) : SSet.{u}) ⟶ fibre r (nerveEquiv.symm c)),
      IsAssociatedFunctor r (nerve.edgeMk (α.app X)) A ∧
        IsAssociatedFunctor r (nerve.edgeMk (β.app X)) B ∧ IsEquivalence (lift A B)) :
    ∃ (V : SSet.{u}) (j : V ⟶ R) (T : pullback r (nerveMap F) ⟶ pullback r (nerveMap G))
      (κ : pullback r (nerveMap F) ⟶ V), Quasicategory V ∧ Mono j ∧
      (∀ {L : SSet.{u}} (f : L ⟶ R) (t : L ⟶ nerve D),
        f ≫ r = t ≫ nerveMap ((Functor.const D).obj c) ↔ ∃ g : L ⟶ V, g ≫ j = f) ∧
      T ≫ pullback.snd _ _ = pullback.snd _ _ ∧
      IsTransportOf r α (pullback.snd _ _) (pullback.fst _ _) (T ≫ pullback.fst _ _) ∧
      IsTransportOf r β (pullback.snd _ _) (pullback.fst _ _) (κ ≫ j) ∧
      IsEquivalence (lift T κ) := by
  have := hr.1
  have sM := IsPullback.of_hasPullback r (nerveMap F)
  obtain ⟨T, hTb, hT⟩ : ∃ T : pullback r (nerveMap F) ⟶ pullback r (nerveMap G),
      T ≫ pullback.snd _ _ = pullback.snd _ _ ∧
        IsTransportOf r α (pullback.snd _ _) (pullback.fst _ _) (T ≫ pullback.fst _ _) := by
    obtain ⟨e, he⟩ := exists_isTransportOf hr α _ _ sM.w
    exact ⟨pullback.lift e (pullback.snd _ _) he.comp_eq, pullback.lift_snd _ _ _,
      by rwa [pullback.lift_fst]⟩
  obtain ⟨e, he⟩ := exists_isTransportOf hr β _ _ sM.w
  have hc {L : SSet.{u}} (t : L ⟶ nerve D) : t ≫ nerveMap ((Functor.const D).obj c) =
      SSet.const (nerveEquiv.symm c) :=
    (congrArg (t ≫ ·) (nerveMap_const c)).trans (comp_const _ _)
  refine ⟨_, (fibre r (nerveEquiv.symm c)).ι, T,
    Subcomplex.lift e (range_le_fibre _ _ _ (he.comp_eq.trans (hc _))), quasicategory_fibre r _,
    inferInstance, fun f t => ⟨fun hf => ⟨Subcomplex.lift f (range_le_fibre _ _ _
      (hf.trans (hc t))), Subcomplex.lift_ι _ _⟩, ?_⟩, hTb, hT, he,
    isEquivalence_lift_transport_const hr sM (IsPullback.of_hasPullback r (nerveMap G)) hTb hT he h⟩
  rintro ⟨g, rfl⟩
  exact ((Category.assoc _ _ _).trans ((congrArg (g ≫ ·) (fibre_ι_comp _ _)).trans
    (comp_const _ _))).trans (hc t).symm

/-- **Families of pairs are pairs of families.** -/
theorem IsFamilyObject.exists_isEquivalence_lift [Quasicategory S] [Quasicategory S₀]
    [Quasicategory S₁] (hr : IsCoCartesianFibration r) (hS : IsFamilyObject r (nerveMap F) ev)
    (hS₀ : IsFamilyObject r (nerveMap G) ev₀)
    (hS₁ : IsFamilyObject r (nerveMap ((Functor.const D).obj c)) ev₁)
    (h : ∀ X, ∃ (A : (fibre r (nerveEquiv.symm (F.obj X)) : SSet.{u}) ⟶
          fibre r (nerveEquiv.symm (G.obj X)))
        (B : (fibre r (nerveEquiv.symm (F.obj X)) : SSet.{u}) ⟶ fibre r (nerveEquiv.symm c)),
      IsAssociatedFunctor r (nerve.edgeMk (α.app X)) A ∧
        IsAssociatedFunctor r (nerve.edgeMk (β.app X)) B ∧ IsEquivalence (lift A B)) :
    ∃ (Φ₀ : S ⟶ S₀) (Φ₁ : S ⟶ S₁), IsTransportOf r α (fst _ _) ev (nerve D ◁ Φ₀ ≫ ev₀) ∧
      IsTransportOf r β (fst _ _) ev (nerve D ◁ Φ₁ ≫ ev₁) ∧ IsEquivalence (lift Φ₀ Φ₁) := by
  have := hr.1
  have sM := IsPullback.of_hasPullback r (nerveMap F)
  have hM : IsCoCartesianFibration (pullback.snd r (nerveMap F)) := .of_isPullback sM hr
  obtain ⟨V, j, T, κ, _, _, hV, hTb, hT, hκ, hTκ⟩ :=
    exists_isEquivalence_lift_transport_const hr h
  have hq := SectionKan.isCoCartesianFibration_fst_comp (N := V)
    (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback r (nerveMap G)) hr)
  obtain ⟨-, g, hg, hη, hε⟩ := hTκ.isEquivalenceOver hM hq (by rw [lift_fst_assoc, hTb])
  -- the maps
  let W : nerve D ⊗ S ⟶ pullback r (nerveMap F) := pullback.lift ev (fst _ _) hS.comp
  have hW₁ : W ≫ pullback.fst _ _ = ev := pullback.lift_fst _ _ _
  have hW₂ : W ≫ pullback.snd _ _ = fst _ _ := pullback.lift_snd _ _ _
  obtain ⟨Φ₀, hΦ₀⟩ := hS₀.exists_map (W ≫ T ≫ pullback.fst _ _) (by
    rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% hTb, reassoc_of% hW₂])
  obtain ⟨Φ₁, hΦ₁⟩ := hS₁.exists_map (W ≫ κ ≫ j) ((hV _ _).2 ⟨W ≫ κ, Category.assoc _ _ _⟩)
  obtain ⟨n, hn⟩ := (hV (nerve D ◁ snd S₀ S₁ ≫ ev₁) (fst _ _)).1 (by
    rw [Category.assoc, hS₁.comp, whiskerLeft_fst_assoc])
  let N : nerve D ⊗ (S₀ ⊗ S₁) ⟶ pullback r (nerveMap G) ⊗ V :=
    lift (pullback.lift (nerve D ◁ fst _ _ ≫ ev₀) (fst _ _) (by
      rw [Category.assoc, hS₀.comp, whiskerLeft_fst_assoc])) n
  have hN₀ : N ≫ fst _ _ ≫ pullback.snd _ _ = fst _ _ := by
    rw [lift_fst_assoc, pullback.lift_snd]
  have hN₁ : N ≫ fst _ _ ≫ pullback.fst _ _ = nerve D ◁ fst _ _ ≫ ev₀ := by
    rw [lift_fst_assoc, pullback.lift_fst]
  have hN₂ : N ≫ snd _ _ ≫ j = nerve D ◁ snd _ _ ≫ ev₁ := by rw [lift_snd_assoc, hn]
  obtain ⟨Ψ, hΨ⟩ := hS.exists_map (N ≫ g ≫ pullback.fst _ _) (by
    rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% hg, reassoc_of% hN₀])
  have hΦ : nerve D ◁ lift Φ₀ Φ₁ ≫ N = W ≫ lift T κ := by
    refine CartesianMonoidalCategory.hom_ext _ _ (pullback.hom_ext ?_ ?_) ((cancel_mono j).1 ?_) <;>
      simp only [Category.assoc, lift_fst_assoc, lift_snd_assoc]
    · rw [hN₁, ← whiskerLeft_comp_assoc, lift_fst, hΦ₀]
    · rw [hN₀, hTb, hW₂, whiskerLeft_fst]
    · rw [hN₂, ← whiskerLeft_comp_assoc, lift_snd, hΦ₁]
  have hΨW : nerve D ◁ Ψ ≫ W = N ≫ g := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, hW₁, hΨ, Category.assoc]
    · rw [Category.assoc, hW₂, whiskerLeft_fst, Category.assoc, hg, hN₀]
  have := innerFibration_fst S₀ S₁
  have := quasicategory_of_innerFibration (fst S₀ S₁)
  refine ⟨Φ₀, Φ₁, ?_, ?_, inferInstance, inferInstance, Ψ, ?_, ?_⟩
  · have := hT.comp_left W
    rwa [hW₁, hW₂, ← hΦ₀] at this
  · have := hκ.comp_left W
    rwa [hW₁, hW₂, ← hΦ₁] at this
  · refine hS.equivalent ?_
    have h := areNaturallyEquivalentOver_comp_base (r := r) _ sM.w
      (CatTransfer.areNaturallyEquivalentOver_comp_left W hη)
    rwa [Category.comp_id, hW₁, ← Category.assoc W, ← hΦ, Category.assoc, Category.assoc, ← hΨ,
      ← whiskerLeft_comp_assoc, ← Category.id_comp ev, ← whiskerLeft_id] at h
  · have h := CatTransfer.areNaturallyEquivalentOver_comp_left N hε
    have h₀ : AreNaturallyEquivalent (Ψ ≫ Φ₀) (fst S₀ S₁) := hS₀.equivalent (by
      have h := areNaturallyEquivalentOver_comp_base (r := r)
        (fst _ _ ≫ pullback.fst r (nerveMap G))
        (by rw [Category.assoc, pullback.condition, Category.assoc]) h
      simp only [Category.assoc, Category.id_comp, lift_fst_assoc] at h
      rwa [hN₁, ← reassoc_of% hΨW, ← hΦ₀, ← whiskerLeft_comp_assoc] at h)
    have h₁ : AreNaturallyEquivalent (Ψ ≫ Φ₁) (snd S₀ S₁) := hS₁.equivalent (by
      have h := areNaturallyEquivalentOver_comp_base (r := r) (snd _ _ ≫ j)
        ((hV _ (fst _ _ ≫ pullback.snd r (nerveMap G))).2 ⟨snd _ _, rfl⟩) h
      simp only [Category.assoc, Category.id_comp, lift_snd_assoc] at h
      rwa [hN₂, ← reassoc_of% hΨW, ← hΦ₁, ← whiskerLeft_comp_assoc] at h)
    have h₂ := (h₀.lift_left (Ψ ≫ Φ₁)).trans (h₁.lift (fst S₀ S₁))
    rwa [← comp_lift, lift_fst_snd] at h₂

end Families

end SatakeTheory
