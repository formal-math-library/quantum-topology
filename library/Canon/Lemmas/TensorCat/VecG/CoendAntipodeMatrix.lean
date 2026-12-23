import Canon.TensorCat.CoendAntipode
import Canon.Lemmas.TensorCat.VecG.CoendHopfMap

/-!
# The unit and the antipode of the coend of graded vector spaces

For a finite abelian group `G` and a trivial associator the unit of the coend is `e_1` and the
antipode, characterised by `TensorCat.IsCoendAntipode`, is `e_g ↦ e_{g⁻¹}`, also in the image
of an additive monoidal functor.

* `TensorCat.VecG.isCoendAntipode_iff`, `TensorCat.VecG.isCoendAntipode_map`: the antipode.
-/

universe u

open CategoryTheory MonoidalCategory Limits groupCohomology

namespace TensorCat

namespace VecG

section Model

variable {k : Type u} [CommRing k] {G : Type} [CommGroup G] (ζ : mulAbelianCocycles₃ G kˣ)
  (h1 : ∀ a b c, (mulAbelianCocycles₃.toCocycle ζ).1 a b c = 1)

include h1

variable [Fintype G] [DecidableEq G]

/-- The unit of the coend is the basis vector `e_1`. -/
theorem coendUnit_eq : coendUnit (𝟭 (VecG k (mulAbelianCocycles₃.toCocycle ζ))) coendι =
    coendBasis k ζ 1 :=
  coev_comp_coendι_one ζ h1

/-- The entries of the counit followed by the unit. -/
theorem mat_evaluation_comp_coendUnit (X : VecG k (mulAbelianCocycles₃.toCocycle ζ))
    (a b : X.ι) (x : G) :
    mat (ε_ (ᘁX : VecG k (mulAbelianCocycles₃.toCocycle ζ)) X ≫
      coendUnit (𝟭 (VecG k (mulAbelianCocycles₃.toCocycle ζ))) coendι) (a, b) x =
      if b = a then (if x = 1 then 1 else 0) else 0 := by
  rw [coendUnit_eq ζ h1, mat_comp_apply]
  change ∑ u : PUnit, _ = _
  rw [Fintype.sum_unique, mat_evaluation ζ h1, mat_coendBasis]
  by_cases hab : a = b <;> simp [hab, Ne.symm]

/-- A morphism is the antipode of the coend exactly when it is `e_g ↦ e_{g⁻¹}`. -/
theorem isCoendAntipode_iff
    {hF : IsDualCoend (𝟭 (VecG k (mulAbelianCocycles₃.toCocycle ζ)))
      (coendObj k (mulAbelianCocycles₃.toCocycle ζ)) coendι}
    (hm : IsDualCoendMul (𝟭 (VecG k (mulAbelianCocycles₃.toCocycle ζ))) hF (coendMul k ζ))
    (γ : coendObj k (mulAbelianCocycles₃.toCocycle ζ) ⟶
      coendObj k (mulAbelianCocycles₃.toCocycle ζ)) :
    IsCoendAntipode (𝟭 (VecG k (mulAbelianCocycles₃.toCocycle ζ))) hm γ ↔
      γ = (coendAntipode ζ).hom := by
  have hred : ∀ {A B E : VecG k (mulAbelianCocycles₃.toCocycle ζ)} (f : A ⟶ B) (g : B ⟶ E),
      (𝟭 _).map f ≫ g = f ≫ g := fun f g => rfl
  constructor
  · intro hγ
    apply hom_ext
    intro (g : G) (x : G)
    let X : VecG k (mulAbelianCocycles₃.toCocycle ζ) := single k _ g
    have h := congrArg (fun T => mat T ((PUnit.unit, PUnit.unit) : PUnit × PUnit) (x * g)) (hγ X).1
    simp only [Functor.OplaxMonoidal.id_δ, Functor.OplaxMonoidal.id_η, Category.id_comp,
      hred] at h
    rw [coendComulLeg_comp_antipode_left ζ h1,
      mat_evaluation_comp_coendUnit ζ h1 X PUnit.unit PUnit.unit, if_pos rfl, if_pos rfl] at h
    change mat γ g (x * g * g⁻¹) = if x * g = 1 then (1 : k) else 0 at h
    rw [mul_inv_cancel_right] at h
    rw [h, mat_coendAntipode]
    exact if_congr (mul_eq_one_iff_eq_inv.trans eq_comm) rfl rfl
  · rintro rfl X
    simp only [Functor.OplaxMonoidal.id_δ, Functor.OplaxMonoidal.id_η, Category.id_comp, hred]
    constructor
    · apply hom_ext
      rintro ⟨a, b⟩ (x : G)
      rw [coendComulLeg_comp_antipode_left ζ h1, mat_evaluation_comp_coendUnit ζ h1,
        mat_coendAntipode]
      refine if_congr Iff.rfl (if_congr ?_ rfl rfl) rfl
      rw [eq_comm, mul_eq_right]
    · apply hom_ext
      rintro ⟨a, b⟩ (x : G)
      rw [coendComulLeg_comp_antipode_right ζ h1, mat_evaluation_comp_coendUnit ζ h1,
        mat_coendAntipode]
      refine if_congr Iff.rfl (if_congr ?_ rfl rfl) rfl
      rw [eq_comm, mul_eq_left]

end Model

section Map

variable {k : Type} [Field k] {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
  {ζ : mulAbelianCocycles₃ G kˣ} {D : Type*} [Category D] [Preadditive D] [MonoidalCategory D]
  (Φ : VecG k (mulAbelianCocycles₃.toCocycle ζ) ⥤ D) [Φ.Additive] [Φ.Monoidal]
  (h1 : ∀ a b c, (mulAbelianCocycles₃.toCocycle ζ).1 a b c = 1)

include h1

omit [Preadditive D] [Φ.Additive] in
/-- The image of the unit of the coend. -/
theorem coendUnit_map :
    coendUnit Φ (fun L => Φ.map (coendι L)) =
      Functor.LaxMonoidal.ε Φ ≫ Φ.map (coendBasis k ζ 1) := by
  have h := coendUnit_eq ζ h1
  simp only [coendUnit, Functor.LaxMonoidal.id_ε, Category.id_comp] at h
  simp only [coendUnit]
  rw [← Φ.map_comp]
  exact congrArg (fun T => Functor.LaxMonoidal.ε Φ ≫ Φ.map T) h

/-- A morphism is the antipode of the image exactly when it is the image of the antipode. -/
theorem isCoendAntipode_map :
    IsCoendAntipode Φ (isDualCoendMul_map Φ h1) (Φ.map (coendAntipode ζ).hom) := by
  intro X
  have h := (isCoendAntipode_iff ζ h1 (isDualCoendMul_coendMul ζ h1 isDualCoend_coendObj) _).2 rfl X
  simp only [Functor.OplaxMonoidal.id_δ, Functor.OplaxMonoidal.id_η, Category.id_comp] at h
  rw [coendUnit_map Φ h1, Functor.Monoidal.η_ε_assoc, ← Φ.map_comp, ← coendUnit_eq ζ h1,
    ← Φ.map_comp]
  simp only [Functor.LaxMonoidal.μ_natural_assoc, Functor.Monoidal.δ_μ_assoc, ← Φ.map_comp]
  exact ⟨congrArg Φ.map h.1, congrArg Φ.map h.2⟩

/-- A morphism whose image is the antipode of the image is the antipode. -/
theorem isCoendAntipode_of_map [Φ.Faithful]
    {hF : IsDualCoend Φ (Φ.obj (coendObj k (mulAbelianCocycles₃.toCocycle ζ)))
      (fun L => Φ.map (coendι L))}
    {hm : IsDualCoendMul Φ hF (Functor.LaxMonoidal.μ Φ _ _ ≫ Φ.map (coendMul k ζ))}
    {a : coendObj k (mulAbelianCocycles₃.toCocycle ζ) ⟶
      coendObj k (mulAbelianCocycles₃.toCocycle ζ)}
    (ha : IsCoendAntipode Φ hm (Φ.map a)) :
    IsCoendAntipode (𝟭 (VecG k (mulAbelianCocycles₃.toCocycle ζ)))
      (isDualCoendMul_coendMul ζ h1 isDualCoend_coendObj) a := by
  intro X
  have h := ha X
  rw [coendUnit_map Φ h1, Functor.Monoidal.η_ε_assoc, ← Φ.map_comp, ← coendUnit_eq ζ h1,
    ← Φ.map_comp] at h
  simp only [Functor.LaxMonoidal.μ_natural_assoc, Functor.Monoidal.δ_μ_assoc,
    ← Φ.map_comp] at h
  simp only [Functor.OplaxMonoidal.id_δ, Functor.OplaxMonoidal.id_η, Category.id_comp]
  exact ⟨Φ.map_injective h.1, Φ.map_injective h.2⟩

end Map

end VecG

end TensorCat
