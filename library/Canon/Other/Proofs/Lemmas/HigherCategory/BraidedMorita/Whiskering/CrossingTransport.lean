import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Whiskering.Balance

/-!
# Transporting crossings along monoidal functors

The image under a monoidal functor of a crossing of objects, read between the tensor comparisons,
is a crossing of the images. Such crossings are moved along monoidal isomorphisms and along
factorisations of monoidal functors, and middle morphisms crossing them are moved with them.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.6.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe v₁ v₂ v₃ u₁ u₂ u₃

section

variable {T : Type u₁} [Category.{v₁} T] [MonoidalCategory T]

/-- A morphism crosses an object if it does so after transporting along isomorphisms. -/
theorem crossing_transfer {L L₀ R R₀ P P₀ : T} {cl : L ⊗ P ⟶ P ⊗ L} {cr : R ⊗ P ⟶ P ⊗ R}
    {cl₀ : L₀ ⊗ P₀ ⟶ P₀ ⊗ L₀} {cr₀ : R₀ ⊗ P₀ ⟶ P₀ ⊗ R₀} {a : P ⟶ P₀} [IsIso a]
    {jl : L ⟶ L₀} {jr : R ⟶ R₀} {m : L ⟶ R} {M : L₀ ⟶ R₀}
    (hjr : IsIso jr) (hm : m ≫ jr = jl ≫ M) (h₁ : cl ≫ (a ⊗ₘ jl) = (jl ⊗ₘ a) ≫ cl₀)
    (h₂ : cr ≫ (a ⊗ₘ jr) = (jr ⊗ₘ a) ≫ cr₀) (h₃ : cl₀ ≫ P₀ ◁ M = M ▷ P₀ ≫ cr₀) :
    cl ≫ P ◁ m = m ▷ P ≫ cr := by
  rw [← cancel_mono (a ⊗ₘ jr), Category.assoc, Category.assoc, h₂, ← id_tensorHom,
    tensorHom_comp_tensorHom, Category.id_comp, hm]
  calc cl ≫ (a ⊗ₘ jl ≫ M) = cl ≫ (a ⊗ₘ jl) ≫ P₀ ◁ M := by
        rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
    _ = (jl ⊗ₘ a) ≫ M ▷ P₀ ≫ cr₀ := by rw [reassoc_of% h₁, h₃]
    _ = m ▷ P ≫ (jr ⊗ₘ a) ≫ cr₀ := by
        simp only [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp,
          Category.comp_id, hm]

end

section

variable {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
  {T : Type u₂} [Category.{v₂} T] [MonoidalCategory T] (F : X ⥤ T) [F.Monoidal]

/-- A middle morphism crossing in the whiskered form crosses the images of the crossings. -/
theorem crossing_of_whiskered {l r y : X} {M : F.obj l ⟶ F.obj r} {κl : l ⊗ y ⟶ y ⊗ l}
    {κr : r ⊗ y ⟶ y ⊗ r} {κr' : y ⊗ r ⟶ r ⊗ y} (hκ : κr' ≫ κr = 𝟙 _)
    (h : δ F l y ≫ M ▷ F.obj y ≫ μ F r y =
      F.map κl ≫ (δ F y l ≫ F.obj y ◁ M ≫ μ F y r) ≫ F.map κr') :
    (μ F l y ≫ F.map κl ≫ δ F y l) ≫ F.obj y ◁ M =
      M ▷ F.obj y ≫ μ F r y ≫ F.map κr ≫ δ F y r := by
  have e : M ▷ F.obj y ≫ μ F r y =
      μ F l y ≫ F.map κl ≫ (δ F y l ≫ F.obj y ◁ M ≫ μ F y r) ≫ F.map κr' := by
    rw [← h, Functor.Monoidal.μ_δ_assoc]
  rw [reassoc_of% e]
  simp only [Category.assoc]
  rw [← F.map_comp_assoc, hκ]
  simp

/-- Images of morphisms commuting with crossings commute with the images of the crossings. -/
theorem crossing_map {r r' y : X} {κ : r ⊗ y ⟶ y ⊗ r} {κ' : r' ⊗ y ⟶ y ⊗ r'} {h : r ⟶ r'}
    (hκ : κ ≫ y ◁ h = h ▷ y ≫ κ') :
    (μ F r y ≫ F.map κ ≫ δ F y r) ≫ F.obj y ◁ F.map h =
      F.map h ▷ F.obj y ≫ μ F r' y ≫ F.map κ' ≫ δ F y r' := by
  rw [μ_natural_left_assoc, ← F.map_comp_assoc, ← hκ, F.map_comp_assoc, Category.assoc,
    Category.assoc, δ_natural_right]

/-- The crossing of the unit is moved by the unit comparison to the image of the crossing of the
unit. -/
theorem crossing_ε (y : X) :
    ((λ_ (F.obj y)).hom ≫ (ρ_ (F.obj y)).inv) ≫ F.obj y ◁ ε F =
      ε F ▷ F.obj y ≫ μ F (𝟙_ X) y ≫ F.map ((λ_ y).hom ≫ (ρ_ y).inv) ≫ δ F y (𝟙_ X) := by
  have e : F.map (ρ_ y).inv ≫ δ F y (𝟙_ X) = (ρ_ (F.obj y)).inv ≫ F.obj y ◁ ε F := by simp
  rw [F.map_comp_assoc, e, Functor.LaxMonoidal.left_unitality]
  simp only [Category.assoc]

variable {Y : Type u₃} [Category.{v₃} Y] [MonoidalCategory Y]

/-- The image of a crossing under a composite is the image of its image. -/
theorem crossing_comp (J : Y ⥤ X) [J.Monoidal] {a b c d : Y} (h : a ⊗ b ⟶ c ⊗ d) :
    μ (J ⋙ F) a b ≫ (J ⋙ F).map h ≫ δ (J ⋙ F) c d =
      μ F (J.obj a) (J.obj b) ≫ F.map (μ J a b ≫ J.map h ≫ δ J c d) ≫
        δ F (J.obj c) (J.obj d) := by
  simp

variable {G : X ⥤ T} [G.Monoidal] {F}

/-- Monoidal isomorphisms intertwine the images of crossings. -/
theorem crossing_iso (α : F ≅ G) [NatTrans.IsMonoidal α.hom] {a b c d : X} (h : a ⊗ b ⟶ c ⊗ d) :
    (μ F a b ≫ F.map h ≫ δ F c d) ≫ (α.hom.app c ⊗ₘ α.hom.app d) =
      (α.hom.app a ⊗ₘ α.hom.app b) ≫ μ G a b ≫ G.map h ≫ δ G c d := by
  have e : δ F c d ≫ (α.hom.app c ⊗ₘ α.hom.app d) = α.hom.app (c ⊗ d) ≫ δ G c d := by
    rw [← cancel_epi (μ F c d), Functor.Monoidal.μ_δ_assoc, NatTrans.IsMonoidal.tensor_assoc,
      Functor.Monoidal.μ_δ, Category.comp_id]
  simp only [Category.assoc]
  rw [e, α.hom.naturality_assoc, NatTrans.IsMonoidal.tensor_assoc]

end

section

variable {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
  {Y : Type u₂} [Category.{v₂} Y] [MonoidalCategory Y]
  {T : Type u₃} [Category.{v₃} T] [MonoidalCategory T]
  {box : X ⥤ Y} [box.Monoidal] {K : Y ⥤ T} [K.Monoidal] {Φ : X ⥤ T} [Φ.Monoidal]
  (α : box ⋙ K ≅ Φ) [NatTrans.IsMonoidal α.hom]

/-- A crossing of an image moves along a factorisation to the crossing it comes from. -/
theorem crossing_junction {r₀ y : X} {r : Y} {i : r ⟶ box.obj r₀} {κ₀ : r₀ ⊗ y ⟶ y ⊗ r₀}
    {κ : r ⊗ box.obj y ⟶ box.obj y ⊗ r}
    (h : κ ≫ box.obj y ◁ i = i ▷ box.obj y ≫ μ box r₀ y ≫ box.map κ₀ ≫ δ box y r₀) :
    (μ K r (box.obj y) ≫ K.map κ ≫ δ K (box.obj y) r) ≫
        (α.hom.app y ⊗ₘ (K.map i ≫ α.hom.app r₀)) =
      ((K.map i ≫ α.hom.app r₀) ⊗ₘ α.hom.app y) ≫ μ Φ r₀ y ≫ Φ.map κ₀ ≫ δ Φ y r₀ := by
  have e₁ : (α.hom.app y ⊗ₘ (K.map i ≫ α.hom.app r₀)) =
      K.obj (box.obj y) ◁ K.map i ≫ (α.hom.app y ⊗ₘ α.hom.app r₀) := by simp [tensorHom_def']
  have e₂ : ((K.map i ≫ α.hom.app r₀) ⊗ₘ α.hom.app y) =
      K.map i ▷ K.obj (box.obj y) ≫ (α.hom.app r₀ ⊗ₘ α.hom.app y) := by simp [tensorHom_def]
  have h₁ := reassoc_of% (crossing_map K h)
  have h₃ := crossing_iso α κ₀
  rw [crossing_comp K box κ₀] at h₃
  simp only [Category.assoc] at h₁ h₃
  rw [e₁, e₂]
  simp only [Category.assoc]
  rw [h₁, ← h₃]

/-- A whiskered middle morphism moves along a factorisation. -/
theorem whiskeredMiddle_junction {z l₀ r₀ : X} {l r : Y} {il : l ⟶ box.obj l₀}
    {ir : r ⟶ box.obj r₀} {m : K.obj l ⟶ K.obj r} {M : Φ.obj l₀ ⟶ Φ.obj r₀}
    (hm : m ≫ K.map ir ≫ α.hom.app r₀ = K.map il ≫ α.hom.app l₀ ≫ M) :
    (δ K (box.obj z) l ≫ K.obj (box.obj z) ◁ m ≫ μ K (box.obj z) r) ≫
        K.map (box.obj z ◁ ir ≫ μ box z r₀) ≫ α.hom.app (z ⊗ r₀) =
      K.map (box.obj z ◁ il ≫ μ box z l₀) ≫ α.hom.app (z ⊗ l₀) ≫
        δ Φ z l₀ ≫ Φ.obj z ◁ M ≫ μ Φ z r₀ := by
  have e : ∀ {q : Y} {s : X} (i : q ⟶ box.obj s),
      μ K (box.obj z) q ≫ K.map (box.obj z ◁ i ≫ μ box z s) ≫ α.hom.app (z ⊗ s) =
        (α.hom.app z ⊗ₘ (K.map i ≫ α.hom.app s)) ≫ μ Φ z s := fun {q s} i ↦ by
    have ht := NatTrans.IsMonoidal.tensor (τ := α.hom) z s
    rw [Functor.LaxMonoidal.comp_μ, Category.assoc] at ht
    rw [K.map_comp_assoc, ← μ_natural_right_assoc, ht]
    simp [tensorHom_def']
  have h₁ : K.map (box.obj z ◁ il ≫ μ box z l₀) ≫ α.hom.app (z ⊗ l₀) =
      δ K (box.obj z) l ≫ (α.hom.app z ⊗ₘ (K.map il ≫ α.hom.app l₀)) ≫ μ Φ z l₀ := by
    rw [← e, Functor.Monoidal.δ_μ_assoc]
  rw [reassoc_of% h₁, Functor.Monoidal.μ_δ_assoc]
  simp only [Category.assoc]
  rw [e]
  simp only [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id,
    Category.assoc, hm]

end

end Canon
