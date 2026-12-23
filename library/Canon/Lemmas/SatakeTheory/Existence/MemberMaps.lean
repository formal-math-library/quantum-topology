import Canon.Lemmas.CategoryTheory.FiberedCategory.UniversalAlongAdjunction

/-!
# Maps to an object are families of maps to its transports

Let transports of a fibre along some morphisms identify it with the product of the fibres at their
ends, as far as morphisms are concerned.  Then a morphism to an object of the fibre, over any
morphism of the base along which its start can be pushed, is a family of morphisms to the ends of
cocartesian arrows out of the object.

See more: Lurie, *Higher algebra*, Remark 2.1.2.18.

## Main results

* `SatakeTheory.existsUnique_vertical`: morphisms of the fibre.
* `SatakeTheory.existsUnique_members`: morphisms over any morphism of the base.
-/

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory Functor

namespace SatakeTheory

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {𝒳 : Type u₂} [Category.{v₂} 𝒳] {P : 𝒳 ⥤ 𝒮} {I : Type*}
  {X : 𝒮} {Y : I → 𝒮} {f : ∀ i, X ⟶ Y i} {T : 𝒳} {M : I → 𝒳} {m : ∀ i, T ⟶ M i}

section Vertical

variable {A : Type u₃} [Category.{v₃} A] {ιA : A ⥤ 𝒳} {B : I → Type u₄} [∀ i, Category.{v₄} (B i)]
  {ιB : ∀ i, B i ⥤ 𝒳} {G : ∀ i, A ⥤ B i} {τ : ∀ i (y : A), ιA.obj y ⟶ (ιB i).obj ((G i).obj y)}

/-- **Morphisms of a fibre** that transports identify with a product are families of morphisms over
the morphisms of the base to the ends of cocartesian arrows. -/
theorem existsUnique_vertical (hA : P.IsFibreModel X ιA) (hB : ∀ i, P.IsFibreModel (Y i) (ιB i))
    (hG : ∀ x y : A, Function.Bijective fun (n : x ⟶ y) i => (G i).map n)
    (hτ : ∀ i y, P.IsStronglyCocartesian (f i) (τ i y))
    (hnat : ∀ i {y y' : A} (n : y ⟶ y'), ιA.map n ≫ τ i y' = τ i y ≫ (ιB i).map ((G i).map n))
    (hT : P.obj T = X) (hm : ∀ i, P.IsStronglyCocartesian (f i) (m i)) {Z : 𝒳} (hZ : P.obj Z = X)
    (φ : ∀ i, Z ⟶ M i) (hφ : ∀ i, P.IsHomLift (f i) (φ i)) :
    ∃! θ : Z ⟶ T, P.IsHomLift (𝟙 X) θ ∧ ∀ i, θ ≫ m i = φ i := by
  obtain ⟨t, rfl⟩ := hA.exists_obj_eq T hT
  obtain ⟨z, rfl⟩ := hA.exists_obj_eq Z hZ
  have hi : ∀ i, ∃ c : (ιB i).obj ((G i).obj t) ≅ M i, P.IsHomLift (𝟙 (Y i)) c.hom ∧
      τ i t ≫ c.hom = m i := fun i => by
    have := hτ i t
    have := hm i
    exact exists_iso_of_isStronglyCocartesian (π := P) (f := f i) (τ i t) (m i)
  choose c hc hcm using hi
  have hinv : ∀ i, P.IsHomLift (𝟙 (Y i)) (c i).inv := fun i =>
    have := hc i
    IsHomLift.lift_id_inv P (Y i) (c i)
  -- the morphisms of the fibres at the ends
  have hn : ∀ i, ∃ n : (G i).obj z ⟶ (G i).obj t,
      τ i z ≫ (ιB i).map n ≫ (c i).hom = φ i := fun i => by
    have := hτ i z
    have := hφ i
    have := hinv i
    let ψ :=
      IsStronglyCocartesian.map P (f i) (τ i z) (g := 𝟙 (Y i)) (Category.comp_id _).symm (φ i)
    have : P.IsHomLift (𝟙 (Y i)) ψ :=
      IsStronglyCocartesian.map_isHomLift P (f i) (τ i z) (Category.comp_id _).symm (φ i)
    obtain ⟨n, hn⟩ := (hB i).exists_map_eq (ψ ≫ (c i).inv) (isHomLift_id_comp _ _)
    refine ⟨n, ?_⟩
    rw [hn, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact IsStronglyCocartesian.fac P (f i) (τ i z) (Category.comp_id _).symm (φ i)
  choose n hn using hn
  obtain ⟨n₀, hn₀⟩ := (hG z t).2 n
  replace hn₀ : ∀ i, (G i).map n₀ = n i := congrFun hn₀
  have key : ∀ (n' : z ⟶ t) i, ιA.map n' ≫ m i = τ i z ≫ (ιB i).map ((G i).map n') ≫ (c i).hom :=
    fun n' i => by rw [← hcm i, reassoc_of% (hnat i n')]
  refine ⟨ιA.map n₀, ⟨hA.isHomLift n₀, fun i => ?_⟩, ?_⟩
  · rw [key, hn₀, hn]
  rintro θ ⟨hθ, hθm⟩
  obtain ⟨n', rfl⟩ := hA.exists_map_eq θ hθ
  refine congrArg ιA.map ((hG z t).1 (funext fun i =>
    (hB i).map_injective (m := (G i).map n') (m' := (G i).map n₀) ?_))
  have := hτ i z
  have := (hB i).isHomLift ((G i).map n')
  have := (hB i).isHomLift ((G i).map n₀)
  refine IsStronglyCocartesian.ext P (f i) (τ i z) (𝟙 (Y i)) ((cancel_mono (c i).hom).1 ?_)
  rw [Category.assoc, Category.assoc, ← key, hθm, hn₀, hn]

end Vertical

/-- **Morphisms over any morphism of the base** along which their start can be pushed are families
of morphisms as soon as those of the fibre are. -/
theorem existsUnique_members {R : 𝒮} {g : R ⟶ X} {D Z : 𝒳} {c : D ⟶ Z}
    (hc : P.IsStronglyCocartesian g c) (hm : ∀ i, P.IsHomLift (f i) (m i))
    (h : ∀ φ : ∀ i, Z ⟶ M i, (∀ i, P.IsHomLift (f i) (φ i)) →
      ∃! θ : Z ⟶ T, P.IsHomLift (𝟙 X) θ ∧ ∀ i, θ ≫ m i = φ i)
    (φ : ∀ i, D ⟶ M i) (hφ : ∀ i, P.IsHomLift (g ≫ f i) (φ i)) :
    ∃! θ : D ⟶ T, P.IsHomLift g θ ∧ ∀ i, θ ≫ m i = φ i := by
  let ψ : ∀ i, Z ⟶ M i := fun i =>
    have := hφ i
    IsStronglyCocartesian.map P g c (f' := g ≫ f i) rfl (φ i)
  have hψ : ∀ i, P.IsHomLift (f i) (ψ i) := fun i =>
    have := hφ i
    IsStronglyCocartesian.map_isHomLift P g c (f' := g ≫ f i) rfl (φ i)
  have hcψ : ∀ i, c ≫ ψ i = φ i := fun i =>
    have := hφ i
    IsStronglyCocartesian.fac P g c (f' := g ≫ f i) rfl (φ i)
  obtain ⟨θ, ⟨hθ, hθm⟩, hu⟩ := h ψ hψ
  refine ⟨c ≫ θ, ⟨?_, fun i => by rw [Category.assoc, hθm, hcψ]⟩, ?_⟩
  · exact Category.comp_id g ▸ IsHomLift.comp P g (𝟙 X) c θ
  rintro θ' ⟨hθ', hθm'⟩
  let χ := IsStronglyCocartesian.map P g c (g := 𝟙 X) (Category.comp_id g).symm θ'
  have hχ : P.IsHomLift (𝟙 X) χ :=
    IsStronglyCocartesian.map_isHomLift P g c (Category.comp_id g).symm θ'
  have hcχ : c ≫ χ = θ' := IsStronglyCocartesian.fac P g c (Category.comp_id g).symm θ'
  rw [← hcχ, hu χ ⟨hχ, fun i => ?_⟩]
  have := hm i
  have := hψ i
  have : P.IsHomLift (f i) (χ ≫ m i) := isHomLift_comp_of_id_left χ (m i)
  exact IsStronglyCocartesian.ext P g c (f i) (by rw [← Category.assoc, hcχ, hθm', hcψ])

end SatakeTheory
