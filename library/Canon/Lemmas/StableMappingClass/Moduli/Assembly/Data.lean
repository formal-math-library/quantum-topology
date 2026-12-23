/-
Intersection data of the spaces of stable curves.
-/
import Canon.AlgebraicGeometry.Moduli.StableCurve.DeligneMumford
import Canon.Lemmas.StableMappingClass.Moduli.Maps.GluingLaws
import Canon.Lemmas.StableMappingClass.Moduli.Maps.StableGraph

/-!
# The Deligne–Mumford intersection data

The spaces of stable curves with their relabelling and gluing maps, a forgetful map that is
stabilisation, integrals that count points of local families and push-forwards of the fundamental
classes along maps of codimension one form intersection data of the Deligne–Mumford spaces.  The
class `ψ_i` is minus the pullback of the dual class of the section along the section; it is
homogeneous of degree two and, the space of three-pointed spheres being a point, does not depend
on the sphere glued at the point.

## Main results

* `exists_isDeligneMumford`.
-/

open AlgebraicTopology ModuliIntersectionData

noncomputable section

namespace StableMappingClass.Moduli

/-- **The spaces of stable curves form Deligne–Mumford intersection data**, given the forgetful
maps, the integrals, their products and the classes of the sections. -/
theorem exists_isDeligneMumford
    (forget : ∀ g n, 2 < 2 * g + n →
      C(StableNodalCurve.Moduli g (n + 1), StableNodalCurve.Moduli g n))
    (hforget : ∀ g n (h : 2 < 2 * g + n) (C' : StableNodalCurve g (n + 1))
      (C : StableNodalCurve g n), C'.IsStabilisation C → forget g n h (.mk C') = .mk C)
    (I : ∀ g n, ComplexCohomology (StableNodalCurve.Moduli g n) →ₗ[ℂ] ℂ)
    (hIdeg : ∀ g n, 2 < 2 * g + n →
      ∀ k (a : singularCohomologyB ℂ (StableNodalCurve.Moduli g n) ℂ k),
        k ≠ 2 * (3 * g + n - 3) → I g n (ComplexCohomology.of k a) = 0)
    (hIpoint : ∀ g n, 2 < 2 * g + n →
      ∀ (φ : Metric.ball (0 : Fin (3 * g + n - 3) → ℂ) 1 → StableNodalCurve.Moduli g n)
        (C : Metric.ball (0 : Fin (3 * g + n - 3) → ℂ) 1 → StableNodalCurve g n),
        StableNodalCurve.IsLocalFamily (3 * g + n - 3) φ C →
          CountsPoint φ (C ⟨0, by simp⟩).automorphismCount (I g n))
    (hP : ∀ (N : ℕ) (gs ns : Fin N → ℕ),
      ∃ P, IntegratesCrossProducts (fun i => I (gs i) (ns i)) P)
    (h03 : Subsingleton (StableNodalCurve.Moduli 0 3))
    (hD : ∀ g m, 2 < 2 * g + (m + 1) →
      ∀ s : C(StableNodalCurve.Moduli g (m + 1), StableNodalCurve.Moduli g (m + 2)),
        ∃ D : singularCohomologyB ℂ (StableNodalCurve.Moduli g (m + 2)) ℂ 2,
          IsPushforward s (I g (m + 1)) (I g (m + 2)) 1 (ComplexCohomology.of 2 D)) :
    ∃ M : ModuliIntersectionData.{1}, M.IsDeligneMumford := by
  have hψ : ∀ g m (i : Fin (m + 1)),
      ∃ c : singularCohomologyB ℂ (StableNodalCurve.Moduli g (m + 1)) ℂ 2,
        ∀ (pt : StableNodalCurve.Moduli 0 3), 2 < 2 * g + (m + 1) →
          ∀ s : C(StableNodalCurve.Moduli g (m + 1), StableNodalCurve.Moduli g (m + 2)),
            (∀ x, s x = relabelMap g (Equiv.swap i.castSucc (Fin.last m).castSucc)
              (glueSepMap (g₁ := g) (n₁ := m) (g₂ := 0) (n₂ := 2) (Nat.add_zero g) rfl
                (relabelMap g (Equiv.swap i (Fin.last m)) x, pt))) →
              IsMinusNormalClass s (I g (m + 1)) (I g (m + 2)) (ComplexCohomology.of 2 c) := by
    intro g m i
    rcases isEmpty_or_nonempty (StableNodalCurve.Moduli 0 3) with h | ⟨⟨pt₀⟩⟩
    · exact ⟨0, fun pt => (h.false pt).elim⟩
    by_cases hs : 2 < 2 * g + (m + 1)
    swap
    · exact ⟨0, fun _ h => absurd h hs⟩
    let s₀ : C(StableNodalCurve.Moduli g (m + 1), StableNodalCurve.Moduli g (m + 2)) :=
      (relabelMap g (Equiv.swap i.castSucc (Fin.last m).castSucc)).comp
        ((glueSepMap (g₁ := g) (n₁ := m) (g₂ := 0) (n₂ := 2) (Nat.add_zero g) rfl).comp
          ((relabelMap g (Equiv.swap i (Fin.last m))).prodMk (ContinuousMap.const _ pt₀)))
    obtain ⟨D, hD⟩ := hD g m hs s₀
    refine ⟨-singularCohomologyB.map ℂ ℂ 2 s₀ D, fun pt _ s hs' => ?_⟩
    obtain rfl : pt = pt₀ := Subsingleton.elim _ _
    obtain rfl : s = s₀ := ContinuousMap.ext hs'
    refine ⟨_, hD, ?_⟩
    rw [map_neg]
    exact congrArg Neg.neg (singularCohomologyRingMap_of ℂ s₀ 2 D).symm
  choose ψ hψ using hψ
  choose P hP using hP
  have hglue : gluingData.GluesStableCurves fun _ _ => Homeomorph.refl _ :=
    ⟨fun g n σ C D h => relabelMap_eq h, fun gs ns g n h h' Cs C h'' => glueSepMap_eq h h' h'',
      fun g g' n h C₀ C h' => glueNonsepMap_eq h h'⟩
  refine ⟨{ toModularGluingData := gluingData
            forget := fun {g n} h => forget g n h
            glueGraph := fun {g n} Γ => glueGraphMap Γ
            psi := fun {g n} i => match n, i with
              | m + 1, i => ψ g m i
            integral := I
            productIntegral := fun {N} gs ns => P N gs ns
            exists_gluesStableCurves := fun _ => ⟨_, hglue⟩
            of_stableCurves := fun _ => ⟨_, hglue,
              fun g n Γ Cs C leg hleg hC => glueGraphMap_eq hleg hC, hforget,
              fun g n h => ⟨hIdeg g n h, hIpoint g n h⟩, fun gs ns => hP _ gs ns,
              fun g m i pt h => hψ g m i pt h _ fun _ => rfl⟩ },
    fun g n => Homeomorph.refl _, hglue.1, hglue.2.1, hglue.2.2,
    fun g n Γ Cs C leg hleg hC => glueGraphMap_eq hleg hC, hforget,
    fun g n h => ⟨hIdeg g n h, hIpoint g n h⟩, hP,
    fun g m i pt h s hs => hψ g m i pt h s hs⟩

end StableMappingClass.Moduli
