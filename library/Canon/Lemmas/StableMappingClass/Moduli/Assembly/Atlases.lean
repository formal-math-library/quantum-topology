/-
The Deligne–Mumford intersection data from orbifold charts.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Data
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.ThreePoints
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Atlas
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Stabilisation
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Exports

/-!
# Intersection data from charts

If the spaces of stable curves are compact and Hausdorff, have orbifold charts at all curves with
the automorphism groups as stabilisers which have and lift families, and forgetting is continuous,
they form intersection data of the Deligne–Mumford spaces: the integrals are those of the atlases
and the classes of sections are push-forwards of the unit class.

## Main results

* `exists_isOrbifoldAtlas_moduli`, `exists_isDeligneMumford_of_charts`.
-/

open Set Metric ModuliIntersectionData

noncomputable section

namespace StableMappingClass.Moduli

/-- Every space of stable curves, the empty ones included, has an atlas in which the weights of
smooth curves count their automorphisms and local universal families lift. -/
theorem exists_isOrbifoldAtlas_moduli
    (hchart : ∀ g n, 2 < 2 * g + n → ∀ C : StableNodalCurve g n,
      ∃ c : OrbifoldChart (3 * g + n - 3) (StableNodalCurve.Moduli g n),
        c.toFun 0 = StableNodalCurve.Moduli.mk C ∧
        (∀ v ∈ c.source, ∀ C', StableNodalCurve.Moduli.mk C' = c.toFun v →
          Nat.card (automorphisms C') = c.stabilizerCard v) ∧
        HasFamilies c ∧ LiftsFamilies c) (g n : ℕ) :
    ∃ (weight : StableNodalCurve.Moduli g n → ℕ)
      (chart : StableNodalCurve.Moduli g n →
        OrbifoldChart (3 * g + n - 3) (StableNodalCurve.Moduli g n)),
      IsOrbifoldAtlas weight chart ∧
      (∀ C, C.nodes = 0 → weight (StableNodalCurve.Moduli.mk C) = C.automorphismCount) ∧
      ∀ φ B, StableNodalCurve.IsLocalFamily (g := g) (n := n) (3 * g + n - 3) φ B →
        ∃ (U : Set (Fin (3 * g + n - 3) → ℂ))
          (ψ : (Fin (3 * g + n - 3) → ℂ) → Fin (3 * g + n - 3) → ℂ) (hU : U ⊆ ball 0 1),
          IsOpen U ∧ 0 ∈ U ∧ DifferentiableOn ℂ ψ U ∧
          MapsTo ψ U (chart (φ ⟨0, mem_ball_self one_pos⟩)).source ∧
          ∀ b (hb : b ∈ U), (chart (φ ⟨0, mem_ball_self one_pos⟩)).toFun (ψ b) =
            φ ⟨b, hU hb⟩ := by
  by_cases h : 2 < 2 * g + n
  · exact exists_isOrbifoldAtlas (hchart g n h)
  have := isEmpty_moduli_of_le_two (g := g) (n := n) (not_lt.1 h)
  exact ⟨fun _ => 0, isEmptyElim,
    ⟨isEmptyElim, isEmptyElim, isEmptyElim⟩,
    fun C => isEmptyElim (StableNodalCurve.Moduli.mk C),
    fun φ => isEmptyElim (φ ⟨0, mem_ball_self one_pos⟩)⟩

/-- **Intersection data of the Deligne–Mumford spaces from charts.** -/
theorem exists_isDeligneMumford_of_charts
    (ht2 : ∀ g n, T2Space (StableNodalCurve.Moduli g n))
    (hcompact : ∀ g n, CompactSpace (StableNodalCurve.Moduli g n))
    (hforget : ∀ g n (h : 2 < 2 * g + n), Continuous (forgetClass (g := g) (n := n) h))
    (hchart : ∀ g n, 2 < 2 * g + n → ∀ C : StableNodalCurve g n,
      ∃ c : OrbifoldChart (3 * g + n - 3) (StableNodalCurve.Moduli g n),
        c.toFun 0 = StableNodalCurve.Moduli.mk C ∧
        (∀ v ∈ c.source, ∀ C', StableNodalCurve.Moduli.mk C' = c.toFun v →
          Nat.card (automorphisms C') = c.stabilizerCard v) ∧
        HasFamilies c ∧ LiftsFamilies c) :
    ∃ M : ModuliIntersectionData.{1}, M.IsDeligneMumford := by
  choose weight chart hatlas hweight hlift using exists_isOrbifoldAtlas_moduli hchart
  refine exists_isDeligneMumford (fun g n h => ⟨_, hforget g n h⟩)
    (fun g n h C' C hC => forgetClass_eq h hC) (fun g n => (hatlas g n).integral)
    (fun g n _ k a hk => (hatlas g n).integral_of_ne hk a) (fun g n _ φ B hφ => ?_)
    (fun N gs ns => IsOrbifoldAtlas.exists_integratesCrossProducts_integral
      fun i => hatlas (gs i) (ns i))
    subsingleton_moduli_zero_three
    fun g m hs s => (hatlas g (m + 1)).exists_isPushforward (hatlas g (m + 2)) s (by omega)
      (by omega)
  obtain ⟨U, ψ, hU, hUo, h0, hd, hmaps, heq⟩ := hlift g n φ B hφ
  have hw : weight g n (φ ⟨0, mem_ball_self one_pos⟩) =
      (B ⟨0, mem_ball_self one_pos⟩).automorphismCount := by
    rw [hφ.2.1]
    exact hweight g n _ (hφ.2.2.1 _)
  exact hw ▸ (hatlas g n).countsPoint_integral hφ.1 hUo h0 hU hd hmaps heq

end StableMappingClass.Moduli
