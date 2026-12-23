import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.ThickeningFamily
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Restrict

/-!
# Families of bordisms cut to smaller intervals

Cutting a family of bordisms of any dimension to a grid whose intervals lie within those of its
own, interval by interval, commutes with reindexing; a thickening is cut to a thickening.

## Main results

* `Canon.Bordism.BordismFamilyOfDim.restrict_id_reindex`.
* `Canon.Bordism.thickeningFamily_restrict`.
-/

open CategoryTheory Set

noncomputable section

namespace Canon.Bordism

variable {D n m m' : ℕ} {k k' : Fin n → ℕ} {l : ℕ} {a b : SimplexCategory}

namespace IntervalGrid

/-- Each interval of `K` lies within that of `I`. -/
def Within (K I : IntervalGrid k l) : Prop :=
  ∀ i j s, (I i).lo j s ≤ (K i).lo j s ∧ (K i).hi j s ≤ (I i).hi j s

/-- A grid within another refines it. -/
theorem Within.refines {K I : IntervalGrid k l} (h : K.Within I) :
    K.Refines I (ContinuousMap.id _) :=
  fun i j s ↦ ⟨j, h i j s⟩

/-- The box of a grid within another lies in its box. -/
theorem Within.box_subset {K I : IntervalGrid k l} (h : K.Within I) : K.box ⊆ I.box :=
  fun _ hq ↦ h.refines.mapsTo_box hq

/-- Reindexing keeps a grid within another. -/
theorem Within.reindex {K I : IntervalGrid k b.len} (h : K.Within I)
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) :
    (K.reindex g f).Within (I.reindex g f) :=
  fun i j _ ↦ h i (g i j) _

/-- A grid lies within itself. -/
theorem within_refl (I : IntervalGrid k l) : I.Within I := fun _ _ _ ↦ ⟨le_rfl, le_rfl⟩

end IntervalGrid

namespace BordismFamilyOfDim

/-- Equal families restricted to equal grids are equal. -/
theorem restrict_id_congr {σ σ' : BordismFamilyOfDim D n m k l} (hσ : σ = σ')
    {K K' : IntervalGrid k l} (hK : K.Within σ.intervals) (hK' : K'.Within σ'.intervals)
    (h : K = K') :
    σ.restrict (.id _) K hK.refines = σ'.restrict (.id _) K' hK'.refines := by
  subst hσ h; rfl

/-- A family restricted to its own grid is itself. -/
theorem restrict_id_self (σ : BordismFamilyOfDim D n m k l) :
    σ.restrict (.id _) σ.intervals (IntervalGrid.within_refl _).refines = σ :=
  BordismFamilyOfDim.ext rfl (funext fun β ↦ Set.ext fun _ ↦
    ⟨fun h ↦ h.2, fun h ↦ ⟨(σ.isBordismFamily β).mem_box _ h, h⟩⟩)

/-- Cutting commutes with reindexing. -/
theorem restrict_id_reindex (σ : BordismFamilyOfDim D n m k b.len) {K : IntervalGrid k b.len}
    (hK : K.Within σ.intervals) (φ : Fin m → Option (Fin m'))
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) :
    (σ.restrict (.id _) K hK.refines).reindex φ g f =
      (σ.reindex φ g f).restrict (.id _) (K.reindex g f) (hK.reindex g f).refines := by
  refine BordismFamilyOfDim.ext rfl (funext fun β' ↦ Set.ext fun p ↦ ⟨?_, ?_⟩)
  · rintro ⟨hp, β, hβ, -, hpart⟩
    exact ⟨hp, (hK.reindex g f).box_subset hp, β, hβ, hpart⟩
  · rintro ⟨hp, -, β, hβ, hpart⟩
    exact ⟨hp, β, hβ, K.mapsTo_box_reindex g f (x := timeParam p) hp, hpart⟩

end BordismFamilyOfDim

/-- A thickened family cut to smaller intervals is that family over them. -/
theorem thickeningFamily_restrict {d : ℕ} {k : Fin 1 → ℕ} {M : ClosedManifold d}
    {e : TopologicalSimplex l → M.carrier → ℕ → ℝ} (I : IntervalGrid k l)
    (he : IsEmbeddingFamily e) {K : IntervalGrid k l} (hK : K.Within I) :
    (thickeningFamily I he).restrict (.id _) K hK.refines = thickeningFamily K he :=
  BordismFamilyOfDim.ext rfl (funext fun _ ↦ Set.ext fun _ ↦
    ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hK.box_subset h.1, h.2⟩⟩)

end Canon.Bordism
