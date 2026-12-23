/-
General position of the vertical segments of a thickened surface against isotopies of bands.
-/
import Canon.Lemmas.Skein.Relative.CocorePush.Map
import Canon.Lemmas.Skein.Relative.IsoGeneric
import Canon.Lemmas.Skein.Relative.IsoStep

/-!
# Isotopies of relative framed links and the cocores of the dent

Let `D` be a smooth embedding of the plane in a surface `F`.  A family of subsets `κ w` of the
thickened surface `F × [0, 1]`, each contained in the vertical line over a point `D (p w)`, is in
general position with respect to the isotopies of bands of every region
(`Skein.HasGenericPairs`) as soon as the points `p w` fill an open subset of the plane.  This is
the case of the cocores `Skein.Dent.cocore D w` of the dent, `w` in the open unit disc.

So two relative framed links of a region of `F × [0, 1]`, each of which misses a cocore, and
which are isotopic in the region, are joined by a finite chain of isotopies of bands each of
which misses one cocore (`Skein.Directed.RelIsotopic.eqvGen_relCocoreStep_of_isRelLink`), provided
the region has junctions (`Skein.HasJunctions`).

## Main results

* `Skein.Dent.hasGenericPairs_of_subset`: general position of subsets of vertical lines.
* `Skein.Dent.hasGenericPairs`: general position of the cocores of the dent.
-/

open Set Function
open scoped Manifold ContDiff

namespace Skein

namespace Dent

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F]
  {D : EuclideanSpace ℝ (Fin 2) → F}

/-- **General position of subsets of vertical lines.**  Let `D` be a smooth embedding of the
plane in a surface `F`, and let `κ w` be a subset of the vertical line of `F × [0, 1]` over the
point `D (p w)`, where the points `p w` fill an open subset of the plane.  Then the sets `κ w`
are in general position with respect to the isotopies of bands of every region `N`. -/
theorem hasGenericPairs_of_subset [T2Space F] [IsManifold J ∞ F]
    (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    (N : Set (F × unitInterval)) {k : ℕ} (ξ : Fin k → ℝ → F × unitInterval) {ι : Type*}
    {κ : ι → Set (F × unitInterval)} {p : ι → EuclideanSpace ℝ (Fin 2)}
    (hp : (interior (range p)).Nonempty) (hκ : ∀ w, ∀ x ∈ κ w, x.1 = D (p w)) :
    HasGenericPairs (J.prod (𝓡∂ 1)) N ξ κ := by
  intro n m b a hb ha _
  obtain ⟨w₁, hw₁, w₂, hw₂, -, hpair, hT⟩ := Dent.exists_pair_cores_forall_not hJ hD hb ha
    isOpen_interior hp isOpen_interior hp
  obtain ⟨v₁, rfl⟩ := interior_subset hw₁
  obtain ⟨v₂, rfl⟩ := interior_subset hw₂
  -- a centre line which meets `κ v` meets the vertical line over `D (p v)`
  have hmeet : ∀ (u : ℝ) (v : ι), ¬Disjoint (relCoreSet (b u) (a u)) (κ v) →
      (∃ i s, (b u i (s, 0)).1 = D (p v)) ∨
        ∃ j, ∃ s ∈ Icc (0 : ℝ) 1, (a u j (s, 0)).1 = D (p v) := by
    intro u v hnd
    obtain ⟨x, hx, hxκ⟩ := not_disjoint_iff.1 hnd
    rcases hx with ⟨i, s, rfl⟩ | ⟨j, s, hs0, hs1, rfl⟩
    · exact Or.inl ⟨i, s, hκ v _ hxκ⟩
    · exact Or.inr ⟨j, s, ⟨hs0, hs1⟩, hκ v _ hxκ⟩
  have hends : ∀ u ∈ ({0, 1} : Set ℝ),
      Disjoint (relCoreSet (b u) (a u)) (κ v₁ ∪ κ v₂) := by
    intro u hu
    rw [disjoint_union_right]
    obtain ⟨hbu, hau⟩ := hT u hu
    constructor
    · by_contra hnd
      rcases hmeet u v₁ hnd with ⟨i, s, h⟩ | ⟨j, s, hs, h⟩
      · exact (hbu i s).1 h
      · exact (hau j s hs).1 h
    · by_contra hnd
      rcases hmeet u v₂ hnd with ⟨i, s, h⟩ | ⟨j, s, hs, h⟩
      · exact (hbu i s).2 h
      · exact (hau j s hs).2 h
  refine ⟨v₁, v₂, fun u _ => ?_, hends 0 (by simp), hends 1 (by simp)⟩
  by_contra hnot
  rw [not_or] at hnot
  exact hpair u ⟨hmeet u v₁ hnot.1, hmeet u v₂ hnot.2⟩

/-- **General position of the cocores of the dent.**  The cocores `{D w} × [3/4, 1]`, `w` in the
open unit disc, are in general position with respect to the isotopies of bands of every
region. -/
theorem hasGenericPairs [T2Space F] [IsManifold J ∞ F] (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    (N : Set (F × unitInterval)) {k : ℕ} (ξ : Fin k → ℝ → F × unitInterval) :
    HasGenericPairs (J.prod (𝓡∂ 1)) N ξ
      fun w : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 => cocore D w := by
  refine hasGenericPairs_of_subset hJ hD N ξ (p := Subtype.val) ?_ fun w x hx => hx.1
  rw [Subtype.range_coe, Metric.isOpen_ball.interior_eq]
  exact ⟨0, Metric.mem_ball_self one_pos⟩

end Dent

end Skein
