import Canon.Lemmas.InfinityCat.AdjunctionOverFibre
import Canon.Lemmas.SatakeTheory.Tori.Lift.SectionFamily

/-!
# Composition of sections with maps, homotopies and adjunctions

A map over `T` from `p : E ⟶ T` to `p' : E' ⟶ T` composes with the sections of `p` along a map
`t : T ⟶ S`, a homotopy over `T` gives a homotopy of such maps, and an adjunction over `T` gives an
adjunction of the families of sections over `S`, hence one of their fibres.

See more: Lurie, *Higher algebra*, Definition 7.3.2.2 and Proposition 7.3.2.5.

## Main definitions and results

* `SatakeTheory.SectionFamily.map`, `SatakeTheory.SectionFamily.mapHomotopy`: composition of sections.
* `SatakeTheory.SectionFamily.exists_adjunction`: the adjunction of the families of sections.
* `SatakeTheory.SectionFamily.exists_fibreAdjunction`: the adjunction of their fibres.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace SatakeTheory.SectionFamily

variable {S T E E' E'' K K' : SSet.{u}} {t : T ⟶ S} {p : E ⟶ T} {p' : E' ⟶ T} {p'' : E'' ⟶ T}

/-- Maps to a family of sections with the same projection and the same values are equal. -/
theorem hom_ext {f f' : K ⟶ sectionFamily t p} (h : f ≫ proj t p = f' ≫ proj t p)
    (hv : ∀ {n : SimplexCategoryᵒᵖ} (z : K.obj n) (y : T.obj n) (h₁) (h₂),
      eval (f.app n z) y h₁ = eval (f'.app n z) y h₂) : f = f' := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun z => ?_
  refine ext_eval (ConcreteCategory.congr_hom (NatTrans.congr_app h n) z) fun {k} γ y h₁ h₂ => ?_
  have e₁ := NatTrans.naturality_apply f γ z
  have e₂ := NatTrans.naturality_apply f' γ z
  exact (eval_congr e₁.symm rfl h₁ (h₁.trans (congrArg _ e₁.symm))).trans
    ((hv _ y _ (h₂.trans (congrArg _ e₂.symm))).trans (eval_congr e₂ rfl _ h₂))

/-- The values of the sections after a homotopy over `T`. -/
def homotopyPairs (h : E ⊗ K ⟶ E') :
    (matchedPairs (fst (sectionFamily t p) K ≫ proj t p) t : SSet.{u}) ⟶ E' :=
  CartesianMonoidalCategory.lift
    (valueMap ((matchedPairs _ _).ι ≫ fst _ _ ≫ fst _ _) ((matchedPairs _ _).ι ≫ snd _ _)
      (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun z => z.2))
    ((matchedPairs _ _).ι ≫ fst _ _ ≫ snd _ _) ≫ h

/-- The values lie over their arguments. -/
theorem homotopyPairs_comp {h : E ⊗ K ⟶ E'} (hh : h ≫ p' = fst E K ≫ p) :
    homotopyPairs (t := t) (p := p) h ≫ p' = (matchedPairs _ _).ι ≫ snd _ _ := by
  rw [homotopyPairs, Category.assoc, hh, lift_fst_assoc, valueMap_comp]

/-- **Composition of sections with a homotopy over `T`.** -/
def mapHomotopy (h : E ⊗ K ⟶ E') (hh : h ≫ p' = fst E K ≫ p) :
    sectionFamily t p ⊗ K ⟶ sectionFamily t p' :=
  lift (homotopyPairs h) (homotopyPairs_comp hh)

/-- The composite lies over the base. -/
theorem mapHomotopy_proj (h : E ⊗ K ⟶ E') (hh : h ≫ p' = fst E K ≫ p) :
    mapHomotopy (t := t) h hh ≫ proj t p' = fst _ K ≫ proj t p :=
  rfl

/-- The values of the composite. -/
theorem eval_mapHomotopy (h : E ⊗ K ⟶ E') (hh : h ≫ p' = fst E K ≫ p) {n : SimplexCategoryᵒᵖ}
    (x : (sectionFamily t p).obj n) (k : K.obj n) (y : T.obj n) (h₁) (h₂) :
    eval ((mapHomotopy (t := t) h hh).app n (x, k)) y h₁ = h.app n (eval x y h₂, k) :=
  eval_lift (homotopyPairs h) (homotopyPairs_comp hh) (x, k) y h₁ h₁.symm

/-- Composition of sections with a map over `T`. -/
def map (f : E ⟶ E') (hf : f ≫ p' = p) : sectionFamily t p ⟶ sectionFamily t p' :=
  lift (valueMap ((matchedPairs (proj t p) t).ι ≫ fst _ _) ((matchedPairs _ _).ι ≫ snd _ _)
      (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun z => z.2) ≫ f)
    (by rw [Category.assoc, hf, valueMap_comp])

/-- Composition of sections lies over the base. -/
theorem map_proj (f : E ⟶ E') (hf : f ≫ p' = p) : map (t := t) f hf ≫ proj t p' = proj t p :=
  rfl

/-- The values of the composite. -/
theorem eval_map_app (f : E ⟶ E') (hf : f ≫ p' = p) {n : SimplexCategoryᵒᵖ}
    (x : (sectionFamily t p).obj n) (y : T.obj n) (h₁) (h₂) :
    eval ((map (t := t) f hf).app n x) y h₁ = f.app n (eval x y h₂) :=
  eval_lift _ _ x y h₁ h₁.symm

variable {f : E ⟶ E'} (hf : f ≫ p' = p)

/-- Composition with the identity. -/
theorem map_id : map (t := t) (𝟙 E) (Category.id_comp p) = 𝟙 _ :=
  hom_ext rfl fun z y h₁ h₂ => eval_map_app (𝟙 E) _ z y h₁ h₂

/-- Composition with a composite. -/
theorem map_comp {g : E' ⟶ E''} (hg : g ≫ p'' = p') :
    map (t := t) (f ≫ g) (by rw [Category.assoc, hg, hf]) = map f hf ≫ map g hg :=
  hom_ext rfl fun z y h₁ h₂ => (eval_map_app (f ≫ g) _ z y h₁ h₁).trans
    ((eval_map_app g hg ((map f hf).app _ z) y h₂ h₁).trans
      (congrArg (g.app _) (eval_map_app f hf z y h₁ h₁))).symm

/-- The start of the composite with a homotopy. -/
theorem ι₀_mapHomotopy {h : E ⊗ Δ[1] ⟶ E'} (hh : h ≫ p' = fst E _ ≫ p) (h₀ : ι₀ ≫ h = f) :
    ι₀ ≫ mapHomotopy (t := t) h hh = map f hf :=
  hom_ext rfl fun z y h₁ h₂ => (eval_mapHomotopy h hh z _ y h₁ h₁).trans
    ((ConcreteCategory.congr_hom (NatTrans.congr_app h₀ _) (eval z y h₁)).trans
      (eval_map_app f hf z y h₂ h₁).symm)

/-- The end of the composite with a homotopy. -/
theorem ι₁_mapHomotopy {h : E ⊗ Δ[1] ⟶ E'} (hh : h ≫ p' = fst E _ ≫ p) (h₁ : ι₁ ≫ h = f) :
    ι₁ ≫ mapHomotopy (t := t) h hh = map f hf :=
  hom_ext rfl fun z y h₂ h₃ => (eval_mapHomotopy h hh z _ y h₂ h₂).trans
    ((ConcreteCategory.congr_hom (NatTrans.congr_app h₁ _) (eval z y h₂)).trans
      (eval_map_app f hf z y h₃ h₂).symm)

/-- A homotopy followed by a map. -/
theorem mapHomotopy_map {h : E ⊗ K ⟶ E'} (hh : h ≫ p' = fst E K ≫ p) {g : E' ⟶ E''}
    (hg : g ≫ p'' = p') {k : E ⊗ K ⟶ E''} (hk : h ≫ g = k) :
    mapHomotopy (t := t) h hh ≫ map g hg =
      mapHomotopy k (by rw [← hk, Category.assoc, hg, hh]) := by
  subst hk
  exact hom_ext rfl fun z y h₁ h₂ => (eval_map_app g hg _ y h₁ h₁).trans
    ((congrArg (g.app _) (eval_mapHomotopy h hh z.1 z.2 y h₁ h₁)).trans
      (eval_mapHomotopy (h ≫ g) _ z.1 z.2 y h₂ h₁).symm)

/-- A map followed by a homotopy. -/
theorem map_mapHomotopy {h : E' ⊗ K ⟶ E''} (hh : h ≫ p'' = fst E' K ≫ p') {k : E ⊗ K ⟶ E''}
    (hk : f ▷ K ≫ h = k) :
    map (t := t) f hf ▷ K ≫ mapHomotopy h hh =
      mapHomotopy k (by rw [← hk, Category.assoc, hh, whiskerRight_fst_assoc, hf]) := by
  subst hk
  exact hom_ext rfl fun z y h₁ h₂ =>
    (eval_mapHomotopy h hh ((map f hf).app _ z.1) z.2 y h₁ h₁).trans
      ((congrArg (fun e => h.app _ (e, z.2)) (eval_map_app f hf z.1 y h₁ h₁)).trans
        (eval_mapHomotopy (f ▷ K ≫ h) _ z.1 z.2 y h₂ h₁).symm)

/-- A homotopy restricted along a map of its parameters. -/
theorem whiskerLeft_mapHomotopy {h : E ⊗ K ⟶ E'} (hh : h ≫ p' = fst E K ≫ p) (g : K' ⟶ K)
    {k : E ⊗ K' ⟶ E'} (hk : E ◁ g ≫ h = k) :
    sectionFamily t p ◁ g ≫ mapHomotopy h hh =
      mapHomotopy k (by rw [← hk, Category.assoc, hh, whiskerLeft_fst_assoc]) := by
  subst hk
  refine hom_ext ?_ fun z y h₁ h₂ => (eval_mapHomotopy h hh z.1 (g.app _ z.2) y h₁ h₁).trans
    (eval_mapHomotopy (E ◁ g ≫ h) _ z.1 z.2 y h₂ h₁).symm
  rw [Category.assoc, mapHomotopy_proj, mapHomotopy_proj, whiskerLeft_fst_assoc]

/-- The constant homotopy at a map. -/
theorem mapHomotopy_fst {h : E ⊗ K ⟶ E'} (hh : h ≫ p' = fst E K ≫ p) (hf' : h = fst E K ≫ f) :
    mapHomotopy (t := t) h hh = fst _ K ≫ map f hf := by
  subst hf'
  exact hom_ext rfl fun z y h₁ h₂ => (eval_mapHomotopy (fst E K ≫ f) hh z.1 z.2 y h₁ h₁).trans
    (eval_map_app f hf z.1 y h₂ h₁).symm

section Adjunction

variable {M N : SSet.QCat.{u}} {m : M.obj ⟶ T} {n : N.obj ⟶ T} {F : M ⟶ N} {G : N ⟶ M}
  {adj : InfinityCat.Adjunction F G} (hadj : adj.IsOver m n)

/-- **An adjunction over `T` composes with sections**: it gives an adjunction over `S` of the
families of sections. -/
theorem exists_adjunction (hM : Quasicategory (sectionFamily t m))
    (hN : Quasicategory (sectionFamily t n)) :
    ∃ a : InfinityCat.Adjunction (C := ⟨sectionFamily t m, hM⟩) (D := ⟨sectionFamily t n, hN⟩)
        (ObjectProperty.homMk (map F.hom hadj.1)) (ObjectProperty.homMk (map G.hom hadj.2.1)),
      a.IsOver (proj t m) (proj t n) ∧ a.unit = mapHomotopy adj.unit hadj.2.2.1 ∧
        a.counit = mapHomotopy adj.counit hadj.2.2.2.1 := by
  obtain ⟨hF, hG, hu, hc, ⟨σ, hσ, h₂, h₀, h₁⟩, τ, hτ, k₂, k₀, k₁⟩ := id hadj
  have l₂ := (whiskerLeft_mapHomotopy (t := t) hσ _ h₂).trans (mapHomotopy_map hu hF rfl).symm
  have l₀ := (whiskerLeft_mapHomotopy (t := t) hσ _ h₀).trans (map_mapHomotopy hF hc rfl).symm
  have l₁ := (whiskerLeft_mapHomotopy (t := t) hσ _ rfl).trans (mapHomotopy_fst hF _ h₁)
  have r₂ := (whiskerLeft_mapHomotopy (t := t) hτ _ k₂).trans (map_mapHomotopy hG hu rfl).symm
  have r₀ := (whiskerLeft_mapHomotopy (t := t) hτ _ k₀).trans (mapHomotopy_map hc hG rfl).symm
  have r₁ := (whiskerLeft_mapHomotopy (t := t) hτ _ rfl).trans (mapHomotopy_fst hG _ k₁)
  exact ⟨{
    unit := mapHomotopy adj.unit hu
    counit := mapHomotopy adj.counit hc
    ι₀_unit := (ι₀_mapHomotopy (Category.id_comp m) _ adj.ι₀_unit).trans map_id
    ι₁_unit := (ι₁_mapHomotopy (by rw [Category.assoc, hG, hF]) _ adj.ι₁_unit).trans
      (map_comp hF hG)
    ι₀_counit := (ι₀_mapHomotopy (by rw [Category.assoc, hF, hG]) _ adj.ι₀_counit).trans
      (map_comp hG hF)
    ι₁_counit := (ι₁_mapHomotopy (Category.id_comp n) _ adj.ι₁_counit).trans map_id
    left_triangle := ⟨_, l₂, l₀, l₁⟩
    right_triangle := ⟨_, r₂, r₀, r₁⟩ },
    ⟨rfl, rfl, rfl, rfl, ⟨_, rfl, l₂, l₀, l₁⟩, _, rfl, r₂, r₀, r₁⟩, rfl, rfl⟩

/-- **An adjunction over `T` gives adjunctions of sections over each vertex of `S`.** -/
theorem exists_fibreAdjunction [Quasicategory S] [InnerFibration (proj t m)]
    [InnerFibration (proj t n)] (s : S _⦋0⦌) :
    ∃ a : InfinityCat.Adjunction
        (ObjectProperty.homMk (fibreMap (map F.hom hadj.1) (map_proj _ _) s) :
          (⟨_, quasicategory_fibre (proj t m) s⟩ : SSet.QCat.{u}) ⟶
            ⟨_, quasicategory_fibre (proj t n) s⟩)
        (ObjectProperty.homMk (fibreMap (map G.hom hadj.2.1) (map_proj _ _) s)),
      a.unit ≫ (fibre (proj t m) s).ι =
          (fibre (proj t m) s).ι ▷ Δ[1] ≫ mapHomotopy adj.unit hadj.2.2.1 ∧
        a.counit ≫ (fibre (proj t n) s).ι =
          (fibre (proj t n) s).ι ▷ Δ[1] ≫ mapHomotopy adj.counit hadj.2.2.2.1 := by
  obtain ⟨a, ha, hu, hc⟩ := exists_adjunction hadj (quasicategory_of_innerFibration (proj t m))
    (quasicategory_of_innerFibration (proj t n))
  rw [← hu, ← hc]
  exact ha.exists_fibreAdjunction_unit s

end Adjunction

end SatakeTheory.SectionFamily
