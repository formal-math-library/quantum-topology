import Canon.Lemmas.SatakeTheory.Existence.Pairs.FibreProduct
import Canon.Lemmas.SatakeTheory.Existence.Pairs.PairSums

/-!
# Coproducts in one member of the objects of a fibre product

A map over the nerve of a category from the fibre product of two families to a third keeps
coproducts, over an object of the base, in one member when the maps of fibres with the other member
constant preserve them.

## Main definitions and results

* `SatakeTheory.fibrePairMap`: the map of pairs of objects of two fibres.
* `SatakeTheory.isFiberSum_map_of_fst`, `SatakeTheory.isFiberSum_map_of_snd`: coproducts in the first
  and in the second member.
-/

universe v u w

open CategoryTheory Functor Simplicial Opposite Limits SSet InfinityCat MonoidalCategory
  CartesianMonoidalCategory
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace SatakeTheory

/-- A constant map gives a constant functor of homotopy categories. -/
theorem mapHomotopyCategory_const {X Y : SSet.{u}} (y : Y _⦋0⦌) :
    mapHomotopyCategory ((truncation 2).map (SSet.const y : X ⟶ Y)) =
      (Functor.const _).obj (HomotopyCategory.mk y) := by
  have h : ∀ {a b : Y _⦋0⦌} (d : Edge a b), d.edge = (Edge.id y).edge → ∃ (ha : a = y) (hb : b = y),
      HomotopyCategory.homMk d.toTruncated =
        eqToHom (congrArg (fun z => HomotopyCategory.mk (V := (truncation 2).obj Y) z)
          (ha.trans hb.symm)) := fun {a b} d h => by
    obtain rfl : a = y := d.src_eq.symm.trans ((congrArg _ h).trans (Edge.id y).src_eq)
    obtain rfl : b = a := d.tgt_eq.symm.trans ((congrArg _ h).trans (Edge.id a).tgt_eq)
    obtain rfl : d = Edge.id b := Edge.ext h
    exact ⟨rfl, rfl, HomotopyCategory.homMk_id _⟩
  refine HomotopyCategory.functor_ext (fun x => congrArg
    (fun z => HomotopyCategory.mk (V := (truncation 2).obj Y) z) (InfinityCat.const_app_zero y x))
    fun x x' e => ?_
  obtain ⟨_, _, he⟩ := h ((Edge.ofTruncated e).map (SSet.const y)) (by
    change Y.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y = Y.σ 0 y
    exact congrArg (fun g : ⦋1⦌ ⟶ ⦋0⦌ => Y.map g.op y) (Subsingleton.elim _ _))
  exact he.trans ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)).symm

variable {S : Type u} [Category.{v} S] {A B M Z : SSet.{max u v}} {p : A ⟶ nerve S}
  {q : B ⟶ nerve S} {m : M ⟶ nerve S}

section Pairs

variable (p q) in
/-- The pairs of objects of two fibres over one object. -/
noncomputable def fibrePair (s : (nerve S) _⦋0⦌) :
    (fibre p s : SSet.{max u v}) ⊗ (fibre q s : SSet.{max u v}) ⟶ pullback p q :=
  pullback.lift (fst _ _ ≫ (fibre p s).ι) (snd _ _ ≫ (fibre q s).ι) (by
    rw [Category.assoc, Category.assoc, fibre_ι_comp, fibre_ι_comp, SSet.comp_const,
      SSet.comp_const])

/-- A pair of maps to two fibres is the pair of maps to the families. -/
theorem lift_fibrePair {L : SSet.{max u v}} {s : (nerve S) _⦋0⦌}
    (f : L ⟶ (fibre p s : SSet.{max u v})) (g : L ⟶ (fibre q s : SSet.{max u v}))
    (h : (f ≫ (fibre p s).ι) ≫ p = (g ≫ (fibre q s).ι) ≫ q) :
    lift f g ≫ fibrePair p q s = pullback.lift (f ≫ (fibre p s).ι) (g ≫ (fibre q s).ι) h :=
  pullback.hom_ext
    (by rw [Category.assoc, fibrePair, pullback.lift_fst, pullback.lift_fst, lift_fst_assoc])
    (by rw [Category.assoc, fibrePair, pullback.lift_snd, pullback.lift_snd, lift_snd_assoc])

variable {Ψ : pullback p q ⟶ M} (hΨ : Ψ ≫ m = pullback.snd p q ≫ q) (s : (nerve S) _⦋0⦌)

/-- A map of pairs of objects of two fibres. -/
noncomputable def fibrePairMap :
    (fibre p s : SSet.{max u v}) ⊗ (fibre q s : SSet.{max u v}) ⟶ fibre m s :=
  Subcomplex.lift (fibrePair p q s ≫ Ψ) (range_le_fibre _ _ _ (by
    rw [Category.assoc, hΨ, fibrePair, pullback.lift_snd_assoc, Category.assoc, fibre_ι_comp,
      SSet.comp_const]))

theorem fibrePairMap_ι : fibrePairMap hΨ s ≫ (fibre m s).ι = fibrePair p q s ≫ Ψ :=
  Subcomplex.lift_ι _ _

end Pairs

variable [Quasicategory A] [Quasicategory M] [InnerFibration p] [InnerFibration m] {π₁ : Z ⟶ A}
  {π₂ : Z ⟶ B}
  (h : IsPullbackFunctor (mapHomotopyCategory ((truncation 2).map π₁))
    (mapHomotopyCategory ((truncation 2).map π₂)) (indexFunctor q) (indexFunctor p))
  {Φ : Z ⟶ M} (hΦ : Φ ≫ m = π₂ ≫ q) {s : (nerve S) _⦋0⦌} {b : B _⦋0⦌}
  {j : (fibre p s : SSet.{max u v}) ⟶ Z} (h₁ : j ≫ π₁ = (fibre p s).ι) (h₂ : j ≫ π₂ = SSet.const b)
  {G : (fibre p s : SSet.{max u v}) ⟶ fibre m s} (hG : G ≫ (fibre m s).ι = j ≫ Φ) {Λ : Type w}

include h hΦ h₁ h₂ hG in
/-- **Coproducts in one member are kept**, the other one being fixed, when they are preserved by the
map of fibres with the other member constant. -/
theorem isFiberSum_mapHomotopyCategory
    [PreservesColimitsOfShape (Discrete Λ) (mapHomotopyCategory ((truncation 2).map G))]
    {z : Λ → ((truncation 2).obj Z).HomotopyCategory} {z' : ((truncation 2).obj Z).HomotopyCategory}
    {u : ∀ l, z l ⟶ z'} (hu : ∀ l, (indexFunctor (π₂ ≫ q)).IsHomLift (𝟙 (nerveEquiv s)) (u l))
    (hs : IsFiberSum (indexFunctor p) (nerveEquiv s) fun l =>
      (mapHomotopyCategory ((truncation 2).map π₁)).map (u l))
    [∀ l, IsIso ((mapHomotopyCategory ((truncation 2).map π₂)).map (u l))]
    (β : (mapHomotopyCategory ((truncation 2).map π₂)).obj z' ≅ HomotopyCategory.mk b)
    (hβ : (indexFunctor q).IsHomLift (𝟙 (nerveEquiv s)) β.hom) :
    IsFiberSum (indexFunctor m) (nerveEquiv s) fun l =>
      (mapHomotopyCategory ((truncation 2).map Φ)).map (u l) := by
  have := isEquivalence_fibreToFiber p s
  have := isEquivalence_fibreToFiber m s
  let H : ∀ {X Y : SSet.{max u v}}, (X ⟶ Y) → _ := fun f =>
    mapHomotopyCategory ((truncation 2).map f)
  have e : ∀ {X Y W : SSet.{max u v}} {f : X ⟶ Y} {g : Y ⟶ W} {k : X ⟶ W}, f ≫ g = k →
      H f ⋙ H g = H k := fun {X Y W f g k} h =>
    (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp f g)).symm.trans (congrArg H h)
  have e₁ : H j ⋙ H π₁ = fibreToFiber p s ⋙ Fiber.fiberInclusion := e h₁
  have e₂ := (e h₂).trans (mapHomotopyCategory_const b)
  have e₃ : H G ⋙ fibreToFiber m s ⋙ Fiber.fiberInclusion = H j ⋙ H Φ :=
    (e hG).trans (e rfl).symm
  have hT : H Φ ⋙ indexFunctor m = H π₂ ⋙ indexFunctor q :=
    (mapHomotopyCategory_comp_indexFunctor m Φ).trans ((congrArg indexFunctor hΦ).trans
      (mapHomotopyCategory_comp_indexFunctor q π₂).symm)
  refine PairOver.isFiberSum_map h (eqToIso e₁) (fun c => ?_) (eqToIso e₂) (fun c => ?_) hT
    (fun {F K} i ⟨hi⟩ => ?_) (fun l => ?_) hs β hβ
  · rw [eqToIso.hom, eqToHom_app]
    exact IsHomLift.eqToHom_domain_lift_id _ ((congrArg (fun K => (indexFunctor p).obj (K.obj c))
      e₁).trans ((fibreToFiber p s).obj c).2)
  · rw [eqToIso.hom, eqToHom_app]
    exact IsHomLift.eqToHom_domain_lift_id _ ((congrArg (fun K => (indexFunctor q).obj (K.obj c))
      e₂).trans (IsHomLift.codomain_eq (indexFunctor q) (𝟙 (nerveEquiv s)) β.hom))
  · have := hu l
    rwa [← mapHomotopyCategory_comp_indexFunctor] at this
  · have hc := (isFiberSum_iff fun l => (H G ⋙ fibreToFiber m s).map (i l)).2
      ⟨isColimitMapCoconeCofanMkEquiv _ _ _ (isColimitOfPreserves (H G ⋙ fibreToFiber m s) hi)⟩
    have hl : ∀ c, (indexFunctor m).IsHomLift (𝟙 (nerveEquiv s))
        ((eqToIso e₃).hom.app c) := fun c => by
      rw [eqToIso.hom, eqToHom_app]
      exact IsHomLift.eqToHom_domain_lift_id _ ((H G ⋙ fibreToFiber m s).obj c).2
    exact hc.of_iso (fun l => (eqToIso e₃).app (F l)) ((eqToIso e₃).app K) (fun l => hl _) (hl _)
      fun l => ((eqToIso e₃).hom.naturality (i l)).symm

section FibreProduct

variable {Ψ : pullback p q ⟶ M} (hΨ : Ψ ≫ m = pullback.snd p q ≫ q) (s : (nerve S) _⦋0⦌)
variable [Quasicategory B] [Quasicategory (pullback p q)]
  {z : Λ → ((truncation 2).obj (pullback p q)).HomotopyCategory}
  {z' : ((truncation 2).obj (pullback p q)).HomotopyCategory}
  (hz : (indexFunctor (pullback.snd p q ≫ q)).obj z' = nerveEquiv s) {u : ∀ l, z l ⟶ z'}
  (hu : ∀ l, (indexFunctor (pullback.snd p q ≫ q)).IsHomLift (𝟙 (nerveEquiv s)) (u l))

include hz hu

/-- **Coproducts of pairs with the second member fixed** are kept when the maps of fibres with this
member constant preserve coproducts. -/
theorem isFiberSum_map_of_fst (hG : ∀ b : (fibre q s : SSet.{max u v}) _⦋0⦌,
      PreservesColimitsOfShape (Discrete Λ) (mapHomotopyCategory ((truncation 2).map
        (lift (𝟙 _) (SSet.const b) ≫ fibrePairMap hΨ s))))
    (hs : IsFiberSum (indexFunctor p) (nerveEquiv s) fun l =>
      (mapHomotopyCategory ((truncation 2).map (pullback.fst p q))).map (u l))
    [∀ l, IsIso ((mapHomotopyCategory ((truncation 2).map (pullback.snd p q))).map (u l))] :
    IsFiberSum (indexFunctor m) (nerveEquiv s) fun l =>
      (mapHomotopyCategory ((truncation 2).map Ψ)).map (u l) := by
  obtain ⟨w, rfl⟩ := HomotopyCategory.mk_surjective z'
  let b : (fibre q s : SSet.{max u v}) _⦋0⦌ := ⟨(pullback.snd p q).app _ w,
    (vertex_mem_fibre_iff q s _).2 (nerveEquiv.injective hz)⟩
  have := hG b
  refine isFiberSum_mapHomotopyCategory (isPullbackFunctor_fibreProduct p q) hΨ
    (b := (pullback.snd p q).app _ w) (j := lift (𝟙 _) (SSet.const b) ≫ fibrePair p q s) ?_ ?_
    (G := lift (𝟙 _) (SSet.const b) ≫ fibrePairMap hΨ s) ?_ hu hs (Iso.refl _) (IsHomLift.id hz)
  · rw [Category.assoc, fibrePair, pullback.lift_fst, lift_fst_assoc, Category.id_comp]
  · rw [Category.assoc, fibrePair, pullback.lift_snd, lift_snd_assoc, SSet.const_comp]
    rfl
  · rw [Category.assoc, fibrePairMap_ι, Category.assoc]

omit [InnerFibration p] in
/-- **Coproducts of pairs with the first member fixed** are kept when the maps of fibres with this
member constant preserve coproducts. -/
theorem isFiberSum_map_of_snd [InnerFibration q] (hG : ∀ a : (fibre p s : SSet.{max u v}) _⦋0⦌,
      PreservesColimitsOfShape (Discrete Λ) (mapHomotopyCategory ((truncation 2).map
        (lift (SSet.const a) (𝟙 _) ≫ fibrePairMap hΨ s))))
    (hs : IsFiberSum (indexFunctor q) (nerveEquiv s) fun l =>
      (mapHomotopyCategory ((truncation 2).map (pullback.snd p q))).map (u l))
    [∀ l, IsIso ((mapHomotopyCategory ((truncation 2).map (pullback.fst p q))).map (u l))] :
    IsFiberSum (indexFunctor m) (nerveEquiv s) fun l =>
      (mapHomotopyCategory ((truncation 2).map Ψ)).map (u l) := by
  obtain ⟨w, rfl⟩ := HomotopyCategory.mk_surjective z'
  have e : pullback.snd p q ≫ q = pullback.fst p q ≫ p := pullback.condition.symm
  rw [e] at hz hu
  let a : (fibre p s : SSet.{max u v}) _⦋0⦌ := ⟨(pullback.fst p q).app _ w,
    (vertex_mem_fibre_iff p s _).2 (nerveEquiv.injective hz)⟩
  have := hG a
  refine isFiberSum_mapHomotopyCategory (isPullbackFunctor_fibreProduct p q).symm (hΨ.trans e)
    (b := (pullback.fst p q).app _ w) (j := lift (SSet.const a) (𝟙 _) ≫ fibrePair p q s) ?_ ?_
    (G := lift (SSet.const a) (𝟙 _) ≫ fibrePairMap hΨ s) ?_ hu hs (Iso.refl _) (IsHomLift.id hz)
  · rw [Category.assoc, fibrePair, pullback.lift_snd, lift_snd_assoc, Category.id_comp]
  · rw [Category.assoc, fibrePair, pullback.lift_fst, lift_fst_assoc, SSet.const_comp]
    rfl
  · rw [Category.assoc, fibrePairMap_ι, Category.assoc]

end FibreProduct

end SatakeTheory
