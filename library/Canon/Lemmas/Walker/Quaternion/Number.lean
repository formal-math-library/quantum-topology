/-
The intersection number of the representation spaces of the quaternion splitting.
-/
import Canon.Lemmas.Manifold.Intersection
import Canon.Lemmas.Walker.Quaternion.Sign

/-!
# The intersection number of the quaternion splitting

The irreducible loci of the two free groups of the quaternion splitting meet in one point of that of
the surface group, transversely, with the sign `-1`.

## Main result

* `ComparisonTheorems.Walker.Quaternion.IsSplitting.transverse_and_intersectionNumber_eq`
-/

open Casson.IsCassonOrientation Matrix SU2Rep
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.Walker.Quaternion

variable {Γ G₁ G₂ : Type*} [Group Γ] [Group G₁] [Group G₂] {a b : Fin 2 → Γ} {j₁ : Γ →* G₁}
  {j₂ : Γ →* G₂} {x₁ : FreeGroupBasis (Fin 2) G₁} {x₂ : FreeGroupBasis (Fin 2) G₂}
  {r₁ : irreducibleLocus G₁ → irreducibleLocus Γ} {r₂ : irreducibleLocus G₂ → irreducibleLocus Γ}

/-- The restrictions to the surface meet only at the class of the quaternion group. -/
theorem IsSplitting.eq_of_eq (h : IsSplitting a b j₁ j₂ x₁ x₂)
    (hr₁ : ∀ σ (hσ : RepSpace.mk σ ∈ irreducibleLocus G₁),
      (r₁ ⟨_, hσ⟩).1 = RepSpace.mk (σ.comp j₁))
    (hr₂ : ∀ σ (hσ : RepSpace.mk σ ∈ irreducibleLocus G₂),
      (r₂ ⟨_, hσ⟩).1 = RepSpace.mk (σ.comp j₂))
    {y₁ : irreducibleLocus G₁} {y₂ : irreducibleLocus G₂} (hy : r₁ y₁ = r₂ y₂) :
    y₁ = ⟨_, mk_fstRep_mem x₁⟩ ∧ y₂ = ⟨_, mk_sndRep_mem x₂⟩ := by
  obtain ⟨_, σ₁, rfl, h₁⟩ := y₁
  obtain ⟨_, σ₂, rfl, h₂⟩ := y₂
  have := h.mk_eq h₂ ((hr₁ σ₁ _).symm.trans ((congrArg Subtype.val hy).trans (hr₂ σ₂ _)))
  exact ⟨Subtype.ext this.1, Subtype.ext this.2⟩

/-- **The restrictions to the surface are transverse, and their intersection number is `-1`.** -/
theorem IsSplitting.transverse_and_intersectionNumber_eq (h : IsSplitting a b j₁ j₂ x₁ x₂)
    [HasTraceCharts G₁ (3 * 2 - 3)] [HasTraceCharts G₂ (3 * 2 - 3)] [HasTraceCharts Γ (6 * 2 - 6)]
    {o₁ : Manifold.Orientation (𝓡 (3 * 2 - 3)) (irreducibleLocus G₁)}
    {o₂ : Manifold.Orientation (𝓡 (3 * 2 - 3)) (irreducibleLocus G₂)}
    {oS : Manifold.Orientation (𝓡 (6 * 2 - 6)) (irreducibleLocus Γ)}
    (ho₁ : IsPresentationOrientation x₁ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₁)
    (ho₂ : IsPresentationOrientation x₂ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₂)
    (hoS : IsSymplecticOrientation a b oS)
    (hr₁ : ∀ σ (hσ : RepSpace.mk σ ∈ irreducibleLocus G₁),
      (r₁ ⟨_, hσ⟩).1 = RepSpace.mk (σ.comp j₁))
    (hr₂ : ∀ σ (hσ : RepSpace.mk σ ∈ irreducibleLocus G₂),
      (r₂ ⟨_, hσ⟩).1 = RepSpace.mk (σ.comp j₂)) :
    Manifold.Transverse (𝓡 (3 * 2 - 3)) (𝓡 (3 * 2 - 3)) (𝓡 (6 * 2 - 6)) r₁ r₂ ∧
      Manifold.intersectionNumber o₁ o₂ oS r₁ r₂ = -1 := by
  have hs := h.intersectionSign_eq ho₁ ho₂ hoS hr₁ hr₂
  refine ⟨fun y₁ y₂ hy => ?_, (Manifold.intersectionNumber_eq_single _ _ _ _ _
    fun y₁ y₂ hy => h.eq_of_eq hr₁ hr₂ hy).trans hs⟩
  obtain ⟨rfl, rfl⟩ := h.eq_of_eq hr₁ hr₂ hy
  exact (Manifold.intersectionSign_ne_zero_iff.1 (hs.trans_ne (by decide))).2.2

end ComparisonTheorems.Walker.Quaternion

end
