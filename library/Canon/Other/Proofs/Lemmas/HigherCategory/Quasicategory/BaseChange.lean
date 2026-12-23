import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Right

/-!
# Base change of right anodyne maps

For a map `ω : W ⟶ T`, base change along `ω` carries every right anodyne map over `T` to a right
anodyne map as soon as it does so for the horns of positive index: the dependent product along `ω`
of a right fibration is then a right fibration.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd)

universe u

namespace SSet

variable {W T : SSet.{u}} (ω : W ⟶ T)

namespace baseChange

variable {B B' : SSet.{u}} (π : B ⟶ T)

/-- The pairs with the same image in `T`. -/
def complex : (B ⊗ W).Subcomplex where
  obj m := {x | π.app m x.1 = ω.app m x.2}
  map {m m'} a x hx := by
    change π.app m' (B.map a x.1) = ω.app m' (W.map a x.2)
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
    exact congrArg (T.map a) hx

/-- Membership in the base change. -/
theorem mem_complex {π : B ⟶ T} {m : SimplexCategoryᵒᵖ} {x : (B ⊗ W).obj m} :
    x ∈ (complex ω π).obj m ↔ π.app m x.1 = ω.app m x.2 :=
  Iff.rfl

/-- Base change is functorial in maps over `T`. -/
def map {π : B ⟶ T} {π' : B' ⟶ T} (i : B ⟶ B') (h : i ≫ π' = π) :
    (complex ω π : SSet.{u}) ⟶ (complex ω π' : SSet.{u}) :=
  Subcomplex.lift ((complex ω π).ι ≫ i ▷ W) (by
    rintro m - ⟨⟨⟨b, w⟩, hw⟩, rfl⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app h m) b).trans ((mem_complex ω).1 hw))

/-- Base change carries a subcomplex to a right anodyne map if its preimage is right anodyne. -/
theorem rightAnodyne_map_of_preimage (A : B.Subcomplex) (π : B ⟶ T)
    (h : rightAnodyne (A.preimage ((complex ω π).ι ≫ fst _ _)).ι) :
    rightAnodyne (map ω (π := A.ι ≫ π) A.ι rfl) := by
  let P := A.preimage ((complex ω π).ι ≫ fst _ _)
  let f : (P : SSet.{u}) ⟶ (complex ω (A.ι ≫ π) : SSet.{u}) :=
    { app := fun m ↦ ↾fun x ↦ ⟨(⟨x.1.1.1, x.2⟩, x.1.1.2), x.1.2⟩
      naturality := fun _ _ _ ↦ rfl }
  let e : (P : SSet.{u}) ≅ (complex ω (A.ι ≫ π) : SSet.{u}) :=
    { hom := f
      inv :=
        { app := fun m ↦ ↾fun x ↦ ⟨⟨(x.1.1.1, x.1.2), x.2⟩, x.1.1.2⟩
          naturality := fun _ _ _ ↦ rfl } }
  have i : Arrow.mk P.ι ≅ Arrow.mk (map ω (π := A.ι ≫ π) A.ι rfl) :=
    Arrow.isoMk e (Iso.refl _) rfl
  exact (rightAnodyne.arrow_mk_iso_iff i).1 h

end baseChange

/-- A simplex of the dependent product along `ω` of a constant diagram: a simplex of `T` and a
natural family of simplices of `U` on its base change. -/
structure DependentSimplex (U : SSet.{u}) (m : SimplexCategoryᵒᵖ) where
  /-- The simplex of `T`. -/
  base : T.obj m
  /-- The values on the base change. -/
  value {k : SimplexCategoryᵒᵖ} (θ : m ⟶ k) (w : W.obj k) : T.map θ base = ω.app k w → U.obj k
  natural {k k' : SimplexCategoryᵒᵖ} (θ : m ⟶ k) (w : W.obj k) (h : T.map θ base = ω.app k w)
    (a : k ⟶ k') (h' : T.map (θ ≫ a) base = ω.app k' (W.map a w)) :
    value (θ ≫ a) (W.map a w) h' = U.map a (value θ w h)

namespace DependentSimplex

variable {ω} {U V : SSet.{u}} {m : SimplexCategoryᵒᵖ}

/-- Such simplices are equal when their bases and values agree. -/
theorem ext' {s t : DependentSimplex ω U m} (h : s.base = t.base)
    (h' : ∀ {k : SimplexCategoryᵒᵖ} (θ : m ⟶ k) (w : W.obj k) (e : T.map θ s.base = ω.app k w)
      (e' : T.map θ t.base = ω.app k w), s.value θ w e = t.value θ w e') : s = t := by
  obtain ⟨b, v, _⟩ := s
  obtain ⟨b', v', _⟩ := t
  obtain rfl : b = b' := h
  obtain rfl : @v = @v' := by
    funext k θ w e
    exact h' θ w e e
  rfl

/-- Values at equal operators and simplices are equal. -/
theorem value_congr (s : DependentSimplex ω U m) {k : SimplexCategoryᵒᵖ} {θ θ' : m ⟶ k}
    {w w' : W.obj k} (hθ : θ = θ') (hw : w = w') (e : T.map θ s.base = ω.app k w)
    (e' : T.map θ' s.base = ω.app k w') : s.value θ w e = s.value θ' w' e' := by
  subst hθ hw
  rfl

end DependentSimplex

/-- The dependent product along `ω` of a constant diagram. -/
def dependentProduct (U : SSet.{u}) : SSet.{u} where
  obj m := DependentSimplex ω U m
  map {m m'} a := ↾fun s ↦
    { base := T.map a s.base
      value := fun θ w h ↦ s.value (a ≫ θ) w ((T.map_comp_apply a θ s.base).trans h)
      natural := fun θ w h b h' ↦
        (s.value_congr (Category.assoc a θ b).symm rfl _ (by
          rw [Category.assoc, T.map_comp_apply]; exact h')).trans (s.natural (a ≫ θ) w _ b _) }
  map_id m := ConcreteCategory.hom_ext _ _ fun s ↦
    DependentSimplex.ext' (T.map_id_apply m s.base) fun θ w _ _ ↦
      s.value_congr (Category.id_comp θ) rfl _ _
  map_comp a b := ConcreteCategory.hom_ext _ _ fun s ↦
    DependentSimplex.ext' (T.map_comp_apply a b s.base) fun θ w _ _ ↦
      s.value_congr (Category.assoc a b θ) rfl _ _

namespace dependentProduct

variable {ω} {U V : SSet.{u}} {B B' : SSet.{u}}

/-- The projection to `T`. -/
def proj : dependentProduct ω U ⟶ T where
  app _ := ↾fun s ↦ s.base

/-- The dependent product is functorial in the coefficients. -/
def map (f : U ⟶ V) : dependentProduct ω U ⟶ dependentProduct ω V where
  app _ := ↾fun s ↦
    { base := s.base
      value := fun θ w h ↦ f.app _ (s.value θ w h)
      natural := fun θ w h a h' ↦
        (congrArg (f.app _) (s.natural θ w h a h')).trans (NatTrans.naturality_apply f a _) }
  naturality _ _ _ := rfl

/-- A map out of a base change as a map to the dependent product. -/
def curry (π : B ⟶ T) (φ : (baseChange.complex ω π : SSet.{u}) ⟶ U) :
    B ⟶ dependentProduct ω U where
  app m := ↾fun b ↦
    { base := π.app m b
      value := fun {k} θ w h ↦
        φ.app k ⟨(B.map θ b, w),
          (baseChange.mem_complex ω).2 ((NatTrans.naturality_apply π θ b).trans h)⟩
      natural := fun {k k'} θ w h a h' ↦ by
        refine Eq.trans ?_ (NatTrans.naturality_apply φ a _)
        exact congrArg (φ.app k') (Subtype.ext (Prod.ext (B.map_comp_apply θ a b) rfl)) }
  naturality m m' a := ConcreteCategory.hom_ext _ _ fun b ↦
    DependentSimplex.ext' (NatTrans.naturality_apply π a b) fun {k} θ w _ _ ↦ by
      change φ.app k _ = φ.app k _
      exact congrArg (φ.app k) (Subtype.ext (Prod.ext (B.map_comp_apply a θ b).symm rfl))

/-- The map on the base change of a map to the dependent product. -/
def uncurry (π : B ⟶ T) (ψ : B ⟶ dependentProduct ω U) (h : ψ ≫ proj = π) :
    (baseChange.complex ω π : SSet.{u}) ⟶ U where
  app m := ↾fun x ↦ (ψ.app m x.1.1).value (𝟙 m) x.1.2 (by
    rw [T.map_id_apply]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app h m) x.1.1).trans
      ((baseChange.mem_complex ω).1 x.2))
  naturality m m' a := ConcreteCategory.hom_ext _ _ fun ⟨⟨b, w⟩, hw⟩ ↦ by
    have hb : T.map (𝟙 m) (ψ.app m b).base = ω.app m w := by
      rw [T.map_id_apply]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app h m) b).trans
        ((baseChange.mem_complex ω).1 hw)
    have ha : T.map (𝟙 m ≫ a) (ψ.app m b).base = ω.app m' (W.map a w) := by
      rw [T.map_comp_apply, hb, NatTrans.naturality_apply]
    refine Eq.trans ?_ ((ψ.app m b).natural (𝟙 m) w hb a ha)
    change (ψ.app m' (B.map a b)).value (𝟙 m') (W.map a w) _ = _
    have key : ∀ (s t : DependentSimplex ω U m') (e : s = t) (h₁ h₂),
        s.value (𝟙 m') (W.map a w) h₁ = t.value (𝟙 m') (W.map a w) h₂ := by
      rintro s _ rfl h₁ h₂
      rfl
    refine (key _ _ (NatTrans.naturality_apply ψ a b) _ ?_).trans ?_
    · rw [T.map_id_apply]
      rw [Category.id_comp] at ha
      exact ha
    · exact (ψ.app m b).value_congr (by simp) rfl _ _

/-- Currying commutes with maps of the base. -/
theorem comp_curry {π : B ⟶ T} {π' : B' ⟶ T} (i : B ⟶ B') (h : i ≫ π' = π)
    (φ : (baseChange.complex ω π' : SSet.{u}) ⟶ U) :
    i ≫ curry π' φ = curry π (baseChange.map ω i h ≫ φ) := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun b ↦
    DependentSimplex.ext' (ConcreteCategory.congr_hom (NatTrans.congr_app h m) b)
      fun θ w _ _ ↦ ?_
  exact congrArg (φ.app _) (Subtype.ext (Prod.ext (NatTrans.naturality_apply i θ b).symm rfl))

/-- Currying commutes with maps of the coefficients. -/
theorem curry_map (π : B ⟶ T) (φ : (baseChange.complex ω π : SSet.{u}) ⟶ U) (f : U ⟶ V) :
    curry π φ ≫ map f = curry π (φ ≫ f) :=
  rfl

/-- Currying is injective. -/
theorem curry_injective (π : B ⟶ T) {φ φ' : (baseChange.complex ω π : SSet.{u}) ⟶ U}
    (h : curry π φ = curry π φ') : φ = φ' := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  have key : ∀ (s t : DependentSimplex ω U m) (_ : s = t) (h₁ h₂),
      s.value (𝟙 m) x.1.2 h₁ = t.value (𝟙 m) x.1.2 h₂ := by
    rintro s _ rfl h₁ h₂
    rfl
  have e := key _ _ (ConcreteCategory.congr_hom (NatTrans.congr_app h m) x.1.1)
    ((T.map_id_apply m (π.app m x.1.1)).trans ((baseChange.mem_complex ω).1 x.2))
    ((T.map_id_apply m (π.app m x.1.1)).trans ((baseChange.mem_complex ω).1 x.2))
  have hx : ∀ hp, (⟨(B.map (𝟙 m) x.1.1, x.1.2), hp⟩ : (baseChange.complex ω π).obj m) = x :=
    fun _ ↦ Subtype.ext (Prod.ext (B.map_id_apply m _) rfl)
  exact (congrArg (φ.app m) (hx _)).symm.trans (e.trans (congrArg (φ'.app m) (hx _)))

/-- A map to the dependent product is the curried one of its uncurried map. -/
theorem curry_uncurry (π : B ⟶ T) (ψ : B ⟶ dependentProduct ω U) (h : ψ ≫ proj = π) :
    curry π (uncurry π ψ h) = ψ := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun b ↦
    DependentSimplex.ext' (ConcreteCategory.congr_hom (NatTrans.congr_app h m) b).symm
      fun {k} θ w e e' ↦ ?_
  have key : ∀ (s t : DependentSimplex ω U k) (_ : s = t) (h₁ h₂),
      s.value (𝟙 k) w h₁ = t.value (𝟙 k) w h₂ := by
    rintro s _ rfl h₁ h₂
    rfl
  refine (key _ _ (NatTrans.naturality_apply ψ θ b) _ ?_).trans ?_
  · rw [T.map_id_apply]
    exact e'
  · exact (ψ.app m b).value_congr (Category.comp_id θ) rfl _ _

end dependentProduct

variable {ω}

/-- If base change along `ω` carries the horns of positive index to right anodyne maps, it carries
every right anodyne map to a right anodyne map. -/
theorem rightAnodyne_baseChange_map
    (hω : ∀ (n : ℕ) (i : Fin (n + 2)), 0 < i → ∀ σ : (Δ[n + 1] : SSet.{u}) ⟶ T,
      rightAnodyne (baseChange.map ω (π := Λ[n + 1, i].ι ≫ σ) Λ[n + 1, i].ι rfl))
    {B B' : SSet.{u}} {i : B ⟶ B'} (hi : rightAnodyne i) {π : B ⟶ T} {π' : B' ⟶ T}
    (h : i ≫ π' = π) : rightAnodyne (baseChange.map ω i h) := by
  intro U V f hf
  have hD : IsRightFibration_o (dependentProduct.map (ω := ω) f) := by
    intro n j hj
    refine ⟨fun {a b} sq ↦ ?_⟩
    let σ : (Δ[n + 1] : SSet.{u}) ⟶ T := b ≫ dependentProduct.proj
    have ha : a ≫ dependentProduct.proj = Λ[n + 1, j].ι ≫ σ :=
      (congrArg (· ≫ dependentProduct.proj) sq.w).trans (Category.assoc _ _ _)
    have sq' : CommSq (dependentProduct.uncurry _ a ha)
        (baseChange.map ω (π := Λ[n + 1, j].ι ≫ σ) Λ[n + 1, j].ι rfl) f
        (dependentProduct.uncurry σ b rfl) := by
      refine ⟨dependentProduct.curry_injective _ ?_⟩
      rw [← dependentProduct.curry_map, dependentProduct.curry_uncurry, sq.w,
        ← dependentProduct.comp_curry, dependentProduct.curry_uncurry]
    have := hω n j hj σ f hf
    refine CommSq.HasLift.mk' ⟨dependentProduct.curry σ sq'.lift, ?_, ?_⟩
    · rw [dependentProduct.comp_curry _ rfl, sq'.fac_left, dependentProduct.curry_uncurry]
    · rw [dependentProduct.curry_map, sq'.fac_right, dependentProduct.curry_uncurry]
  have hl := hi _ hD
  refine ⟨fun {a b} sq ↦ ?_⟩
  have sq' : CommSq (dependentProduct.curry π a) i (dependentProduct.map f)
      (dependentProduct.curry π' b) :=
    ⟨by rw [dependentProduct.curry_map, sq.w, dependentProduct.comp_curry i h]⟩
  have hproj : sq'.lift ≫ dependentProduct.proj = π' :=
    congrArg (· ≫ dependentProduct.proj) sq'.fac_right
  refine CommSq.HasLift.mk'
    ⟨dependentProduct.uncurry π' sq'.lift hproj, dependentProduct.curry_injective π ?_,
      dependentProduct.curry_injective π' ?_⟩
  · rw [← dependentProduct.comp_curry i h, dependentProduct.curry_uncurry, sq'.fac_left]
  · rw [← dependentProduct.curry_map, dependentProduct.curry_uncurry, sq'.fac_right]

end SSet
