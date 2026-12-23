/-
Infinitesimal rigidity of multifusion categories.
-/
import Canon.Lemmas.Ocneanu.Weights

/-!
# Infinitesimal rigidity of multifusion categories

In a multifusion category over an algebraically closed field of characteristic zero every
first-order change of the constraints that satisfies the linearised pentagon and triangle
identities is produced by a first-order gauge
(`TensorCat.Ocneanu.exists_gauge_of_isCocycle`): the third Davydov-Yetter cohomology, with
units, vanishes.  The associator part is the averaging theorem
`TensorCat.Ocneanu.AveragingData.exists_primitive` divided by the invertible natural
endomorphism `zeta`; the unit part follows from the linearised triangle identity.
-/

namespace TensorCat.Ocneanu

open CategoryTheory MonoidalCategory

universe w v u

section Units

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- If families `l'`, `r'` satisfy `α ≫ X ◁ l' Y = r' X ▷ Y`, then both come from one
endomorphism of the unit object. -/
theorem exists_unit_of_triangle (l' : ∀ X : C, 𝟙_ C ⊗ X ⟶ X) (r' : ∀ X : C, X ⊗ 𝟙_ C ⟶ X)
    (h : ∀ X Y : C, (α_ X (𝟙_ C) Y).hom ≫ X ◁ l' Y = r' X ▷ Y) :
    ∃ e : 𝟙_ C ⟶ 𝟙_ C, (∀ X : C, l' X = e ▷ X ≫ (λ_ X).hom) ∧
      ∀ X : C, r' X = X ◁ e ≫ (ρ_ X).hom := by
  obtain ⟨e, he⟩ : ∃ e : 𝟙_ C ⟶ 𝟙_ C, r' (𝟙_ C) = (ρ_ (𝟙_ C)).hom ≫ e :=
    ⟨(ρ_ (𝟙_ C)).inv ≫ r' (𝟙_ C), by simp⟩
  have hl' : ∀ Y : C, l' Y = e ▷ Y ≫ (λ_ Y).hom := by
    intro Y
    have h1 : l' Y = (λ_ (𝟙_ C ⊗ Y)).inv ≫ (𝟙_ C ◁ l' Y) ≫ (λ_ Y).hom := by
      rw [leftUnitor_naturality, Iso.inv_hom_id_assoc]
    have h2 : 𝟙_ C ◁ l' Y = (α_ (𝟙_ C) (𝟙_ C) Y).inv ≫ r' (𝟙_ C) ▷ Y := by
      rw [← h, Iso.inv_hom_id_assoc]
    rw [h1, h2, he, comp_whiskerRight]
    simp only [Category.assoc]
    rw [← unitors_equal, ← leftUnitor_tensor_hom_assoc]
    simp
  refine ⟨e, hl', fun X => ?_⟩
  have h1 : r' X = (ρ_ (X ⊗ 𝟙_ C)).inv ≫ (r' X ▷ 𝟙_ C) ≫ (ρ_ X).hom := by
    rw [rightUnitor_naturality, Iso.inv_hom_id_assoc]
  have h2 : e ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom = (ρ_ (𝟙_ C)).hom ≫ e := by
    rw [unitors_equal, rightUnitor_naturality]
  rw [h1, ← h, hl' (𝟙_ C), h2, MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]
  rw [← reassoc_of% (MonoidalCategory.rightUnitor_tensor_hom X (𝟙_ C)), Iso.inv_hom_id_assoc]

end Units

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- A cocycle whose associator part is the coboundary of a natural family `m` is the coboundary
of a gauge with that family. -/
theorem Change.IsCocycle.exists_gauge_of_a_eq [MonoidalPreadditive C] {c : Change C}
    (hc : c.IsCocycle) (m : ∀ X Y : C, X ⊗ Y ⟶ X ⊗ Y)
    (hm : ∀ {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂),
      (f ⊗ₘ g) ≫ m Y₁ Y₂ = m X₁ X₂ ≫ (f ⊗ₘ g))
    (ha : ∀ X Y Z : C,
      m X Y ▷ Z ≫ (α_ X Y Z).hom + m (X ⊗ Y) Z ≫ (α_ X Y Z).hom + c.a X Y Z =
        (α_ X Y Z).hom ≫ X ◁ m Y Z + (α_ X Y Z).hom ≫ m X (Y ⊗ Z)) :
    ∃ g : Gauge C, c.IsCoboundaryOf g := by
  have key : ∀ X Y : C, (α_ X (𝟙_ C) Y).hom ≫ X ◁ (c.l Y + m (𝟙_ C) Y ≫ (λ_ Y).hom) =
      (c.r X + m X (𝟙_ C) ≫ (ρ_ X).hom) ▷ Y := by
    intro X Y
    have h1 : m X (𝟙_ C ⊗ Y) ≫ X ◁ (λ_ Y).hom = X ◁ (λ_ Y).hom ≫ m X Y := by
      have := hm (𝟙 X) (λ_ Y).hom
      rw [id_tensorHom] at this
      exact this.symm
    have h2 : m (X ⊗ 𝟙_ C) Y ≫ (ρ_ X).hom ▷ Y = (ρ_ X).hom ▷ Y ≫ m X Y := by
      have := hm (ρ_ X).hom (𝟙 Y)
      rw [tensorHom_id] at this
      exact this.symm
    have h3 : c.a X (𝟙_ C) Y = (α_ X (𝟙_ C) Y).hom ≫ X ◁ m (𝟙_ C) Y +
        (α_ X (𝟙_ C) Y).hom ≫ m X (𝟙_ C ⊗ Y) - m X (𝟙_ C) ▷ Y ≫ (α_ X (𝟙_ C) Y).hom -
        m (X ⊗ 𝟙_ C) Y ≫ (α_ X (𝟙_ C) Y).hom := by
      rw [← ha X (𝟙_ C) Y]; abel
    have h4 := hc.triangle X Y
    rw [h3] at h4
    simp only [Preadditive.add_comp, Preadditive.sub_comp, Category.assoc, h1,
      MonoidalCategory.triangle, h2] at h4
    simp only [MonoidalPreadditive.whiskerLeft_add, MonoidalPreadditive.add_whiskerRight,
      Preadditive.comp_add, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]
    rw [← h4]
    simp only [← MonoidalCategory.whiskerLeft_comp, ← comp_whiskerRight]
    simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
      MonoidalCategory.triangle_assoc]
    abel
  obtain ⟨e, hel, her⟩ := exists_unit_of_triangle _ _ key
  refine ⟨{ m := m, e := -e, m_naturality := hm }, ⟨ha, fun X => ?_, fun X => ?_⟩⟩
  · have h1 : (-e) ▷ X = -(e ▷ X) := (tensorRight X).map_neg
    change (-e) ▷ X ≫ (λ_ X).hom + m (𝟙_ C) X ≫ (λ_ X).hom + c.l X = 0
    rw [h1, Preadditive.neg_comp, ← hel X]; abel
  · have h1 : X ◁ (-e) = -(X ◁ e) := (tensorLeft X).map_neg
    change X ◁ (-e) ≫ (ρ_ X).hom + m X (𝟙_ C) ≫ (ρ_ X).hom + c.r X = 0
    rw [h1, Preadditive.neg_comp, ← her X]; abel

/-- Infinitesimal rigidity from averaging data with an invertible `zeta`. -/
theorem Change.IsCocycle.exists_gauge_of_averagingData {k : Type w} [Field k] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] (d : AveragingData k C)
    (hd : ∀ B : C, IsIso (d.zeta B)) {c : Change C} (hc : c.IsCocycle) :
    ∃ g : Gauge C, c.IsCoboundaryOf g := by
  obtain ⟨mt, hnat, hmt⟩ := d.exists_primitive c hc.pentagon
  have := hd
  have hinv : ∀ {B B' : C} (f : B ⟶ B'), f ≫ inv (d.zeta B') = inv (d.zeta B) ≫ f := by
    intro B B' f
    rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, d.zeta_naturality]
  refine hc.exists_gauge_of_a_eq (fun X Y => inv (d.zeta (X ⊗ Y)) ≫ mt X Y) ?_ ?_
  · intro X₁ X₂ Y₁ Y₂ f g
    rw [reassoc_of% (hinv (f ⊗ₘ g)), hnat, Category.assoc]
  · intro X Y Z
    have h := congrArg (fun t => inv (d.zeta ((X ⊗ Y) ⊗ Z)) ≫ t) (hmt X Y Z)
    simp only [Preadditive.comp_add, IsIso.inv_hom_id_assoc] at h
    have e1 : inv (d.zeta ((X ⊗ Y) ⊗ Z)) = inv (d.zeta (X ⊗ Y)) ▷ Z := by
      refine IsIso.inv_eq_of_hom_inv_id ?_
      rw [d.zeta_tensor, ← comp_whiskerRight, IsIso.hom_inv_id, id_whiskerRight]
    have e3 : inv (d.zeta (X ⊗ (Y ⊗ Z))) = X ◁ inv (d.zeta (Y ⊗ Z)) := by
      refine IsIso.inv_eq_of_hom_inv_id ?_
      rw [d.zeta_tensor', ← MonoidalCategory.whiskerLeft_comp, IsIso.hom_inv_id,
        MonoidalCategory.whiskerLeft_id]
    have e2 := hinv (α_ X Y Z).hom
    rw [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc, ← e1,
      Category.assoc, h, ← reassoc_of% e2, ← reassoc_of% e2, e3]

/-- **Infinitesimal rigidity.**  In a multifusion category over an algebraically closed field of
characteristic zero every first-order change of the constraints that satisfies the linearised
pentagon and triangle identities is produced by a first-order gauge. -/
theorem exists_gauge_of_isCocycle (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    [Linear k C] [MonoidalPreadditive C] [IsMultifusion k C] (c : Change C) (hc : c.IsCocycle) :
    ∃ g : Gauge C, c.IsCoboundaryOf g := by
  have : MonoidalLinear k C := IsMultitensor.monoidalLinear
  obtain ⟨d, hd⟩ := exists_averagingData k C
  exact hc.exists_gauge_of_averagingData d hd

end TensorCat.Ocneanu
