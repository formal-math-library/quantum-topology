/-
The natural system of generators of a pair with clean oriented pieces.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.PointGenerator
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.StalkGenerators

/-!
# The system of generators

When the intersection is covered by disjoint clean open pieces with orienting forms, and pull-back
along maps of families carries the elements of data to those of the pulled back data, the
generators at the points form a natural system of generators of the stalks.

## Main results

* `FarTopology.SkeinFloer.nonempty_stalkGenerators_of_pullback`.
-/

open CategoryTheory Limits TopologicalSpace Opposite TopCat.Sheaf.Microlocal
open Matrix Set

noncomputable section

namespace FarTopology.SkeinFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

variable (K : Type) [Field K] {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V] {L : PairData V} {ι : Type} {Z : ι → Opens L.intersection}

/-- **Clean oriented pieces give a natural system of generators.** -/
theorem nonempty_stalkGenerators_of_pullback (hd : Pairwise fun a b => Disjoint (Z a) (Z b))
    {kk mm : ι → ℕ} (hclean : ∀ i, ∀ x ∈ Z i, IsCleanAt L (kk i) x.1)
    (e : ∀ i, Fin L.halfDim ≃ Fin (mm i) ⊕ Fin (kk i)) (ν : ∀ i, V → V [⋀^Fin (kk i)]→ₗ[ℂ] ℂ)
    (hν : ∀ i, IsOrientingForm L (e i) (Subtype.val '' (Z i : Set L.intersection)) (ν i))
    (hpull : ∀ (c' c : ChartFamily L) (g : ChartFamily.Hom c' c) (i : ι) (z : c'.crit)
      (D : OrientedDatum c (e i) (ν i) (g.critMap z)),
      stalkHomologyMap (g.vanishingCyclesPullback K) z (-(kk i : ℤ)) (D.element K) =
        (D.pullback g).element K) :
    Nonempty (StalkGenerators L K Z fun i => -(kk i : ℤ)) := by
  classical
  let P : ∀ (c : ChartFamily L) (z : c.crit) (j : ℤ) (i : ι), Prop := fun c z j i =>
    c.toIntersection z ∈ Z i ∧ -(kk i : ℤ) = j
  let gen : ∀ (c : ChartFamily L) (z : c.crit) (j : ℤ),
      (moduleStalk K z).obj ((c.vanishingCycles K).homology j) := fun c z j =>
    if h : ∃ i, P c z j i then h.choose_spec.2 ▸ pointGenerator K (e h.choose) (ν h.choose) z
    else 0
  have huniq : ∀ (c : ChartFamily L) (z : c.crit) (i i' : ι), c.toIntersection z ∈ Z i →
      c.toIntersection z ∈ Z i' → i' = i := fun c z i i' hi hi' => by
    by_contra hne
    exact (hd hne).le_bot ⟨hi', hi⟩
  have hgen : ∀ (c : ChartFamily L) (z : c.crit) (i : ι), c.toIntersection z ∈ Z i →
      gen c z (-(kk i : ℤ)) = pointGenerator K (e i) (ν i) z := by
    intro c z i hi
    have h : ∃ i', P c z (-(kk i : ℤ)) i' := ⟨i, hi, rfl⟩
    have key : ∀ (i' : ι) (_ : i' = i) (hj : -(kk i' : ℤ) = -(kk i : ℤ)),
        hj ▸ pointGenerator K (e i') (ν i') z = pointGenerator K (e i) (ν i) z := by
      rintro _ rfl hj
      rfl
    exact (dif_pos h).trans (key _ (huniq c z i _ hi h.choose_spec.1) h.choose_spec.2)
  refine ⟨⟨gen, fun c z i j hi hj => isZero_stalk_of_clean K (hν i) (hclean i) hi hj,
    fun c z i hi => ?_, fun c z i hi => ?_, fun c' c g z i hi => ?_⟩⟩
  · rw [hgen c z i hi]
    exact bijective_smul_pointGenerator K (hν i) (hclean i) hi
  · obtain ⟨O, hzO, s, hs⟩ := exists_section_pointGenerator K (hν i) (hclean i) hi
    exact ⟨O, hzO, s, fun z' h' hi' => (hs z' h' hi').trans (hgen c z' i hi').symm⟩
  · have hi' : c.toIntersection (g.critMap z) ∈ Z i := by
      have e' : c.toIntersection (g.critMap z) = c'.toIntersection z :=
        ConcreteCategory.congr_hom g.critMap_toIntersection z
      rw [e']
      exact hi
    rw [hgen c _ i hi', hgen c' z i hi]
    obtain ⟨D, hD, -⟩ := exists_datum_boxes K (hν i) (hclean i) hi'
    rw [← hD, hpull c' c g i z D]
    exact element_eq_pointGenerator K (hν i) (hclean i) hi _

end FarTopology.SkeinFloer

end
