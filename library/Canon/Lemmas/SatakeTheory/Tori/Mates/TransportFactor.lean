import Canon.InfinityCat.LinearFunctors
import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Lemmas.InfinityCat.NervePrism
import Canon.Lemmas.InfinityCat.TwoCells
import Canon.Lemmas.SatakeTheory.HeckeAssembly.TransportFamilies
import Canon.Lemmas.SatakeTheory.Unique.Linear.RelativeTriangles

/-!
# Families of arrows factor through transports

In a coCartesian fibration a family of arrows over one arrow of the base factors through the
transports of its sources, by a transformation in the fibre.  So a map of families that need not
keep coCartesian edges is compared with transports by a transformation.

See more: Lurie, *Higher topos theory*, Proposition 3.1.2.3.

## Main results

* `SatakeTheory.exists_transport_factor`
-/

universe u v

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open SSet.Truncated (HomotopyCategory)
open InfinityCat.MapEdge (component)

namespace SatakeTheory

variable {D : Type u} [Category.{v} D] {K X Y : SSet.{max u v}} {p : X ⟶ nerve D} {q : Y ⟶ nerve D}
  {s t : (nerve D) _⦋0⦌}

/-- **A family of arrows factors through transports** with the same starts. -/
theorem exists_transport_factor (hp : IsCoCartesianFibration p) (f : Edge s t)
    {h h' : K ⊗ Δ[1] ⟶ X} (hh : IsCoCartesianTransformation p f.edge h)
    (hh' : h' ≫ p = snd K Δ[1] ≫ SSet.yonedaEquiv.symm f.edge) (h₀ : ι₀ ≫ h = ι₀ ≫ h')
    {g g' : K ⟶ fibre p t} (h₁ : ι₁ ≫ h = g ≫ (fibre p t).ι)
    (h₁' : ι₁ ≫ h' = g' ≫ (fibre p t).ι) :
    ∃ m : K ⊗ Δ[1] ⟶ fibre p t, ι₀ ≫ m = g ∧ ι₁ ≫ m = g' ∧
      ∀ (k : K _⦋0⦌) {x : X _⦋0⦌} (a : Edge x (g.app _ k).1) (a' : Edge x (g'.app _ k).1)
        (d : Edge (g.app _ k).1 (g'.app _ k).1),
        a.edge = SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h) →
        a'.edge = SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h') →
        d.edge = (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ m)).1 →
          Nonempty (Edge.CompStruct a d a') := by
  let τ : (Δ[2] : SSet.{max u v}) ⟶ nerve D := stdSimplex.σ 1 ≫ SSet.yonedaEquiv.symm f.edge
  have hδ : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{max u v}) ∧
      stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{max u v}) ∧
      stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
        SSet.const (X := (Δ[1] : SSet.{max u v})) (stdSimplex.obj₀Equiv.symm 1) := by
    refine ⟨?_, ?_, ?_⟩ <;>
      exact SSet.yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
  have hτ₀ : stdSimplex.δ 0 ≫ τ = SSet.const t := by
    rw [reassoc_of% hδ.2.2, const_comp, yonedaEquiv_symm_app_one, f.tgt_eq]
  obtain ⟨σ, -, hσ₂, hσ₁, hσp⟩ := exists_factor_triangle hp ⊥ h h' h₀ (snd K Δ[2] ≫ τ)
    (by rw [whiskerLeft_snd_assoc, reassoc_of% hδ.1, hh.1])
    (by rw [whiskerLeft_snd_assoc, reassoc_of% hδ.2.1, hh'])
    (fst _ _ ≫ Subcomplex.isInitialBot.to _)
    (by ext d ⟨x, _⟩; exact x.2.elim) (by ext d ⟨x, _⟩; exact x.2.elim)
    (by ext d ⟨x, _⟩; exact x.2.elim) hh.2
  have hσ₀ : (K ◁ stdSimplex.δ 0 ≫ σ) ≫ p = SSet.const t := by
    rw [Category.assoc, hσp, whiskerLeft_snd_assoc, hτ₀, comp_const]
  let m : K ⊗ Δ[1] ⟶ fibre p t := Subcomplex.lift _ (range_le_fibre p t _ hσ₀)
  have hm : m ≫ (fibre p t).ι = K ◁ stdSimplex.δ 0 ≫ σ := Subcomplex.lift_ι _ _
  have side (k : K _⦋0⦌) (i : Fin 3) :
      X.δ i (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[2]) ≫ σ)) =
        SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ K ◁ stdSimplex.δ i ≫ σ) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, lift_whiskerLeft_assoc, Category.id_comp, comp_lift_assoc,
      comp_const, Category.comp_id]
  refine ⟨m, ?_, ?_, fun k x a a' d ha ha' hd => ⟨.mk (SSet.yonedaEquiv
    (lift (SSet.const k) (𝟙 Δ[2]) ≫ σ)) ?_ ?_ ?_⟩⟩
  · rw [← cancel_mono (fibre p t).ι, Category.assoc, hm, ← h₁, ← hσ₂, ← Category.assoc,
      ← Category.assoc, ι₀_whiskerLeft_δ_zero]
  · rw [← cancel_mono (fibre p t).ι, Category.assoc, hm, ← h₁', ← hσ₁, ← Category.assoc,
      ← Category.assoc, ι₁_whiskerLeft_δ_zero]
  · rw [side, hσ₂, ha]
  · rw [side, ← hm, hd]
    exact SSet.yonedaEquiv_comp (lift (SSet.const k) (𝟙 Δ[1]) ≫ m) (fibre p t).ι
  · rw [side, hσ₁, ha']

end SatakeTheory
