import Canon.Lemmas.SatakeTheory.Existence.Pairs.MemberSums

/-!
# Coproducts kept by maps of families

A map over the nerve of a category from one family to another keeps the coproducts of the objects
over one object when the map of fibres preserves them.

## Main results

* `CategoryTheory.isPullbackFunctor_id`: a category over another is its own pullback.
* `SatakeTheory.isFiberSum_map_of_fibre`
-/

universe v u w

open CategoryTheory Functor Simplicial Limits SSet InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

/-- A category over another is its own pullback along the identity. -/
theorem CategoryTheory.isPullbackFunctor_id {𝒳 𝒮 : Type*} [Category* 𝒳] [Category* 𝒮] (P : 𝒳 ⥤ 𝒮) :
    IsPullbackFunctor (𝟭 𝒳) P (𝟭 𝒮) P where
  isHomLift_map _ _ _ _ h := h
  exists_obj _ e h := ⟨e, h, rfl⟩
  existsUnique_hom _ _ _ _ _ ψ h := ⟨ψ, ⟨h, rfl⟩, fun _ h' => h'.2⟩

namespace SatakeTheory

variable {S : Type u} [Category.{v} S] {A M : SSet.{max u v}} {p : A ⟶ nerve S} {m : M ⟶ nerve S}
  [Quasicategory A] [Quasicategory M] [InnerFibration p] [InnerFibration m] {g : A ⟶ M}
  (hg : g ≫ m = p) {s : (nerve S) _⦋0⦌} {Λ : Type w}

include hg in
/-- **Coproducts of the objects over one object are kept** when the map of fibres preserves them. -/
theorem isFiberSum_map_of_fibre {G : (fibre p s : SSet.{max u v}) ⟶ fibre m s}
    (hG : G ≫ (fibre m s).ι = (fibre p s).ι ≫ g)
    [PreservesColimitsOfShape (Discrete Λ) (mapHomotopyCategory ((truncation 2).map G))]
    {z : Λ → ((truncation 2).obj A).HomotopyCategory} {z' : ((truncation 2).obj A).HomotopyCategory}
    {u : ∀ l, z l ⟶ z'} (hz : (indexFunctor p).obj z' = nerveEquiv s)
    (hu : ∀ l, (indexFunctor p).IsHomLift (𝟙 (nerveEquiv s)) (u l))
    (hs : IsFiberSum (indexFunctor p) (nerveEquiv s) u) :
    IsFiberSum (indexFunctor m) (nerveEquiv s) fun l =>
      (mapHomotopyCategory ((truncation 2).map g)).map (u l) := by
  have := isEquivalence_fibreToFiber p s
  have := isEquivalence_fibreToFiber m s
  let H : ∀ {X Y : SSet.{max u v}}, (X ⟶ Y) → _ := fun f =>
    mapHomotopyCategory ((truncation 2).map f)
  have e : ∀ {X Y W : SSet.{max u v}} {f : X ⟶ Y} {g : Y ⟶ W} {k : X ⟶ W}, f ≫ g = k →
      H f ⋙ H g = H k := fun {X Y W f g k} h =>
    (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp f g)).symm.trans (congrArg H h)
  have e₁ : H (fibre p s).ι ⋙ 𝟭 _ = fibreToFiber p s ⋙ Fiber.fiberInclusion := rfl
  have e₂ : H (fibre p s).ι ⋙ indexFunctor p = (Functor.const _).obj (nerveEquiv s) :=
    indexFunctor_fibre p s
  have e₃ : H G ⋙ fibreToFiber m s ⋙ Fiber.fiberInclusion = H (fibre p s).ι ⋙ H g :=
    (e hG).trans (e rfl).symm
  have hT : H g ⋙ indexFunctor m = indexFunctor p ⋙ 𝟭 S :=
    (mapHomotopyCategory_comp_indexFunctor m g).trans (congrArg indexFunctor hg)
  have : ∀ l, IsIso ((indexFunctor p).map (u l)) := fun l => by
    have := hu l
    rw [IsHomLift.fac' (indexFunctor p) (𝟙 (nerveEquiv s)) (u l)]
    infer_instance
  refine PairOver.isFiberSum_map (isPullbackFunctor_id (indexFunctor p)) (eqToIso e₁) (fun c => ?_)
    (eqToIso e₂) (fun c => ?_) hT (fun {F K} i hi => ?_) hu hs (eqToIso hz)
    (IsHomLift.eqToHom_domain_lift_id hz hz)
  · exact IsHomLift.id ((fibreToFiber p s).obj c).2
  · rw [eqToIso.hom, eqToHom_app]
    exact IsHomLift.eqToHom_domain_lift_id _ (Functor.congr_obj e₂ c)
  · have hc := (isFiberSum_iff fun l => (H G ⋙ fibreToFiber m s).map (i l)).2
      ⟨isColimitMapCoconeCofanMkEquiv _ _ _ (isColimitOfPreserves (H G ⋙ fibreToFiber m s) hi.some)⟩
    have hl : ∀ c, (indexFunctor m).IsHomLift (𝟙 (nerveEquiv s))
        ((eqToIso e₃).hom.app c) := fun c => by
      rw [eqToIso.hom, eqToHom_app]
      exact IsHomLift.eqToHom_domain_lift_id _ ((H G ⋙ fibreToFiber m s).obj c).2
    exact hc.of_iso (fun l => (eqToIso e₃).app (F l)) ((eqToIso e₃).app K) (fun l => hl _) (hl _)
      fun l => ((eqToIso e₃).hom.naturality (i l)).symm

end SatakeTheory
