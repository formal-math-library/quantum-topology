/-
The central structure of the action functor of a central right action.
-/
import Canon.Lemmas.PrTensor.CenterAction

/-!
# The central structure of a central action functor

Let `L : A₁ ⥤ Center M` and `Ρ : A ⥤ Center M` be monoidal functors to the Drinfeld centre
of a monoidal category `M`, and `T : A₁ × A ⥤ Center M` a monoidal functor with a monoidal
isomorphism `e : L a₁ ⊗ Ρ a ≅ T (a₁, a)`. Let `Ψ ≅ 𝟭 A` be a monoidal endofunctor of `A`.
The action functor `(m, a) ↦ m ⊙ᵣ a = m ⊗ Ρ a` is monoidal
(`PrTensorLemmas.actFunctorMonoidal`), and

* `PrTensorLemmas.centerCentralIso`: `L a₁ ⊙ᵣ Ψ a ≅ T (a₁, a)`, naturally in `(a₁, a)`;
* `PrTensorLemmas.centerCentralIso_isMonoidal`: this isomorphism is monoidal.
-/

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalRightAction

universe v₁ v₂ v₃ u₁ u₂ u₃

section Center

variable {M : Type u₁} [Category.{v₁} M] [MonoidalCategory M]

/-- The underlying morphism of the interchange `tensorμ` of the Drinfeld centre is the tensor
constraint `actCenterμ` of the action of the centre. -/
theorem center_tensorμ_f (X₁ X₂ Y₁ Y₂ : Center M) :
    (tensorμ X₁ X₂ Y₁ Y₂).f = actCenterμ X₁.1 X₂ Y₁.1 Y₂ := by
  simp only [tensorμ, actCenterμ, Center.comp_f, Center.associator_hom_f,
    Center.associator_inv_f, Center.whiskerLeft_f, Center.whiskerRight_f, Center.tensor_fst]
  rfl

/-- The naturality behind `centerCentralIso`, with arbitrary morphisms in place of the values
of the functors. -/
theorem centerCentralIso_naturality_aux {x x' y₀ y₀' y y' t t' : M} (f : x ⟶ x')
    (g₀ : y₀ ⟶ y₀') (k : y₀ ⟶ y) (k' : y₀' ⟶ y') (g : y ⟶ y') (E : x ⊗ y ⟶ t)
    (E' : x' ⊗ y' ⟶ t') (τ : t ⟶ t') (hk : g₀ ≫ k' = k ≫ g) (h : (f ⊗ₘ g) ≫ E' = E ≫ τ) :
    (f ▷ y₀ ≫ x' ◁ g₀) ≫ (x' ◁ k' ≫ E') = (x ◁ k ≫ E) ≫ τ := by
  simp only [Category.assoc]
  rw [← h, ← whiskerLeft_comp_assoc, hk, whiskerLeft_comp_assoc, ← whisker_exchange_assoc,
    tensorHom_def, Category.assoc]

/-- The unit compatibility behind `centerCentralIso_isMonoidal`, with arbitrary morphisms in
place of the structure maps of the functors. -/
theorem centerCentralIso_unit_aux {x y y' t : M} (εL : 𝟙_ M ⟶ x) (εΡ : 𝟙_ M ⟶ y)
    (j : y ⟶ y') (j' : y' ⟶ y) (E : x ⊗ y ⟶ t) (εT : 𝟙_ M ⟶ t) (hj : j ≫ j' = 𝟙 y)
    (h : (λ_ (𝟙_ M)).inv ≫ (εL ⊗ₘ εΡ) ≫ E = εT) :
    (((λ_ (𝟙_ M)).inv ≫ 𝟙_ M ◁ εΡ) ≫ (εL ▷ y ≫ x ◁ j)) ≫ (x ◁ j' ≫ E) = εT := by
  rw [← h, tensorHom_def' εL]
  simp only [Category.assoc]
  rw [← whiskerLeft_comp_assoc, hj, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- The tensor compatibility behind `centerCentralIso_isMonoidal`, with arbitrary morphisms
in place of the structure maps of the functors. -/
theorem centerCentralIso_tensor_aux {x x' x₂ y₀ y₁ y₂ t t' t₂ : M} {z z' w w' : Center M}
    (k : z ⟶ w) (k' : z' ⟶ w') (μL : x ⊗ x' ⟶ x₂) (μ₀ : z.1 ⊗ z'.1 ⟶ y₀) (j : y₀ ⟶ y₁)
    (j' : y₁ ⟶ y₂) (μr : w.1 ⊗ w'.1 ⟶ y₂) (E : x ⊗ w.1 ⟶ t) (E' : x' ⊗ w'.1 ⟶ t')
    (E₂ : x₂ ⊗ y₂ ⟶ t₂) (μT : t ⊗ t' ⟶ t₂)
    (hj : μ₀ ≫ j ≫ j' = (k.f ⊗ₘ k'.f) ≫ μr)
    (h : actCenterμ x w x' w' ≫ (μL ⊗ₘ μr) ≫ E₂ = (E ⊗ₘ E') ≫ μT) :
    ((actCenterμ x z x' z' ≫ (x ⊗ x') ◁ μ₀) ≫ (μL ▷ y₀ ≫ x₂ ◁ j)) ≫ (x₂ ◁ j' ≫ E₂) =
      ((x ◁ k.f ≫ E) ⊗ₘ (x' ◁ k'.f ≫ E')) ≫ μT := by
  have hn : ((x ◁ k.f) ⊗ₘ (x' ◁ k'.f)) ≫ actCenterμ x w x' w' =
      actCenterμ x z x' z' ≫ (x ⊗ x') ◁ (k.f ⊗ₘ k'.f) := by
    simpa only [id_tensorHom, MonoidalCategory.whiskerLeft_id] using
      actCenterμ_natural (𝟙 x) k (𝟙 x') k'
  rw [← tensorHom_comp_tensorHom]
  simp only [Category.assoc]
  rw [← h, reassoc_of% hn]
  congr 1
  rw [← whiskerLeft_comp_assoc, ← whisker_exchange_assoc, ← whiskerLeft_comp_assoc, hj,
    whiskerLeft_comp_assoc, tensorHom_def' μL, Category.assoc]

end Center

section

variable {A₁ : Type u₃} [Category.{v₃} A₁]
  {A : Type u₂} [Category.{v₂} A] [MonoidalCategory A]
  {M : Type u₁} [Category.{v₁} M] [MonoidalCategory M]
  (L : A₁ ⥤ Center M) (Ρ : A ⥤ Center M) [Ρ.Monoidal] (T : A₁ × A ⥤ Center M)
  (e : L.prod Ρ ⋙ tensor (Center M) ≅ T) (Ψ : A ⥤ A) (ψ : Ψ ≅ 𝟭 A)

/-- The isomorphism `L a₁ ⊙ᵣ Ψ a = L a₁ ⊗ Ρ (Ψ a) ≅ L a₁ ⊗ Ρ a ≅ T (a₁, a)`, natural in
`(a₁, a)`, from the isomorphisms `ψ : Ψ ≅ 𝟭 A` and `e : L a₁ ⊗ Ρ a ≅ T (a₁, a)`. -/
noncomputable def centerCentralIso :
    letI := centralRightAction Ρ
    ((L ⋙ Center.forget M).prod Ψ) ⋙
        Functor.uncurry.obj (MonoidalRightAction.curriedAction A M).flip ≅
      T ⋙ Center.forget M :=
  letI := centralRightAction Ρ
  NatIso.ofComponents
    (fun p => whiskerLeftIso (L.obj p.1).1
        ((Center.forget M).mapIso (Ρ.mapIso (ψ.app p.2))) ≪≫
      (Center.forget M).mapIso (e.app p))
    (fun {p q} f => centerCentralIso_naturality_aux (L.map f.1).f (Ρ.map (Ψ.map f.2)).f
      (Ρ.map (ψ.hom.app p.2)).f (Ρ.map (ψ.hom.app q.2)).f (Ρ.map f.2).f (e.hom.app p).f
      (e.hom.app q).f (T.map f).f
      (by rw [← Center.comp_f, ← Ρ.map_comp, ψ.hom.naturality f.2, Ρ.map_comp]; rfl)
      (congrArg Center.Hom.f (e.hom.naturality f)))

theorem centerCentralIso_hom_app (p : A₁ × A) :
    letI := centralRightAction Ρ
    (centerCentralIso L Ρ T e Ψ ψ).hom.app p =
      ((L.obj p.1).1 ◁ (Ρ.map (ψ.hom.app p.2)).f) ≫ (e.hom.app p).f :=
  rfl

/-- The isomorphism `centerCentralIso` is monoidal when `e` and `ψ` are. -/
theorem centerCentralIso_isMonoidal [MonoidalCategory A₁] [L.Monoidal] [T.Monoidal] [Ψ.Monoidal]
    (he : NatTrans.IsMonoidal e.hom) (hψ : NatTrans.IsMonoidal ψ.hom) :
    letI := centralRightAction Ρ
    letI := actFunctorMonoidal Ρ
    NatTrans.IsMonoidal (centerCentralIso L Ρ T e Ψ ψ).hom := by
  let _ := centralRightAction Ρ
  let _ := actFunctorMonoidal Ρ
  refine ⟨?_, ?_⟩
  · have h : (λ_ (𝟙_ M)).inv ≫ ((ε L).f ⊗ₘ (ε Ρ).f) ≫ (e.hom.app (𝟙_ A₁, 𝟙_ A)).f =
        (ε T).f := by
      have := congrArg Center.Hom.f he.unit
      simp only [Functor.LaxMonoidal.comp_ε, tensor_ε, Center.comp_f, Center.leftUnitor_inv_f,
        Category.assoc] at this
      exact this
    have hj : (Ρ.map (ε Ψ)).f ≫ (Ρ.map (ψ.hom.app (𝟙_ A))).f = 𝟙 (Ρ.obj (𝟙_ A)).1 := by
      rw [← Center.comp_f, ← Ρ.map_comp, hψ.unit]
      exact congrArg Center.Hom.f (Ρ.map_id _)
    have hL : ε (L ⋙ Center.forget M) = (ε L).f := Category.id_comp _
    have hT : ε (T ⋙ Center.forget M) = (ε T).f := Category.id_comp _
    change (ε (Functor.uncurry.obj (MonoidalRightAction.curriedAction A M).flip) ≫
        (ε (L ⋙ Center.forget M) ▷ (Ρ.obj (𝟙_ A)).1 ≫
          (L.obj (𝟙_ A₁)).1 ◁ (Ρ.map (ε Ψ)).f)) ≫
        ((L.obj (𝟙_ A₁)).1 ◁ (Ρ.map (ψ.hom.app (𝟙_ A))).f ≫ (e.hom.app (𝟙_ A₁, 𝟙_ A)).f) =
      ε (T ⋙ Center.forget M)
    rw [actFunctorMonoidal_ε Ρ, hL, hT]
    exact centerCentralIso_unit_aux _ _ _ _ _ _ hj h
  · rintro ⟨a₁, a⟩ ⟨a₁', a'⟩
    have h : actCenterμ (L.obj a₁).1 (Ρ.obj a) (L.obj a₁').1 (Ρ.obj a') ≫
          ((μ L a₁ a₁').f ⊗ₘ (μ Ρ a a').f) ≫ (e.hom.app (a₁ ⊗ a₁', a ⊗ a')).f =
        ((e.hom.app (a₁, a)).f ⊗ₘ (e.hom.app (a₁', a')).f) ≫ (μ T (a₁, a) (a₁', a')).f := by
      have := congrArg Center.Hom.f (he.tensor (a₁, a) (a₁', a'))
      simpa [center_tensorμ_f] using this
    have hj : (μ Ρ (Ψ.obj a) (Ψ.obj a')).f ≫ (Ρ.map (μ Ψ a a')).f ≫
          (Ρ.map (ψ.hom.app (a ⊗ a'))).f =
        ((Ρ.map (ψ.hom.app a)).f ⊗ₘ (Ρ.map (ψ.hom.app a')).f) ≫ (μ Ρ a a').f := by
      have hψ' : μ Ψ a a' ≫ ψ.hom.app (a ⊗ a') = ψ.hom.app a ⊗ₘ ψ.hom.app a' := by simp
      rw [← Center.comp_f, ← Ρ.map_comp, hψ', ← Center.comp_f, ← μ_natural]
      rfl
    have hL : μ (L ⋙ Center.forget M) a₁ a₁' = (μ L a₁ a₁').f := Category.id_comp _
    have hT : μ (T ⋙ Center.forget M) (a₁, a) (a₁', a') = (μ T (a₁, a) (a₁', a')).f :=
      Category.id_comp _
    change (μ (Functor.uncurry.obj (MonoidalRightAction.curriedAction A M).flip)
          ((L.obj a₁).1, Ψ.obj a) ((L.obj a₁').1, Ψ.obj a') ≫
        (μ (L ⋙ Center.forget M) a₁ a₁' ▷ (Ρ.obj (Ψ.obj a ⊗ Ψ.obj a')).1 ≫
          (L.obj (a₁ ⊗ a₁')).1 ◁ (Ρ.map (μ Ψ a a')).f)) ≫
        ((L.obj (a₁ ⊗ a₁')).1 ◁ (Ρ.map (ψ.hom.app (a ⊗ a'))).f ≫
          (e.hom.app (a₁ ⊗ a₁', a ⊗ a')).f) =
      (((L.obj a₁).1 ◁ (Ρ.map (ψ.hom.app a)).f ≫ (e.hom.app (a₁, a)).f) ⊗ₘ
        ((L.obj a₁').1 ◁ (Ρ.map (ψ.hom.app a')).f ≫ (e.hom.app (a₁', a')).f)) ≫
        μ (T ⋙ Center.forget M) (a₁, a) (a₁', a')
    rw [actFunctorMonoidal_μ Ρ, hL, hT]
    exact centerCentralIso_tensor_aux (Ρ.map (ψ.hom.app a)) (Ρ.map (ψ.hom.app a')) _ _ _ _ _ _
      _ _ _ hj h

end

end PrTensorLemmas
