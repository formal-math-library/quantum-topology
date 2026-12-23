/-
A cotangent class vanishes where the point can be pushed off the section.
-/
import Canon.Lemmas.StableMappingClass.Recon.Bridge.SectionSupport
import Canon.Lemmas.StableMappingClass.Recon.Bridge.SmoothLocus
import Canon.Lemmas.StableMappingClass.Recon.Gysin.Transport
import Canon.Lemmas.SingularCohomology.RingMap

/-!
# Collision paths

The class `ψ_i` is minus the restriction of the class of the section at `i`, and that class is zero
on the smooth curves.  So `ψ_i` pulls back to zero on the space of the curves with a path from
their section to a smooth curve, and along every map with such a continuous family of paths.

## Main definitions

* `StableMappingClass.Recon.CollisionPath M i pt`: curves with a path from their section to the
  smooth curves.

## Main results

* `StableMappingClass.Recon.pullback_collisionPath_psiClass`: vanishing on collision paths.
* `StableMappingClass.Recon.transport_psiClass_eq_zero`: vanishing along families of paths.
-/

open AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli
open scoped unitInterval

noncomputable section

namespace StableMappingClass.Recon

variable {g m : ℕ}

/-- Smooth curves are off the boundary. -/
theorem symm_mk_notMem_boundary (M : ModuliIntersectionData.{1})
    (e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n)
    (hr : ∀ (g n : ℕ) (τ : Equiv.Perm (Fin n)) (x : M.space g n),
      e g n (M.relabel τ x) = relabelMap g τ (e g n x))
    (hs : ∀ (g₁ n₁ g₂ n₂ g n : ℕ) (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n)
      (x : M.space g₁ (n₁ + 1)) (y : M.space g₂ (n₂ + 1)),
      e g n (M.glueSep h h' (x, y)) = glueSepMap h h' (e g₁ (n₁ + 1) x, e g₂ (n₂ + 1) y))
    (hn : ∀ (g g' n : ℕ) (h : g' + 1 = g) (x : M.space g' (n + 2)),
      e g n (M.glueNonsep h x) = glueNonsepMap h (e g' (n + 2) x))
    {n : ℕ} {C : StableNodalCurve g n} (hC : C.nodes = 0) :
    (e g n).symm (.mk C) ∉ M.toModularGluingData.boundary g n := fun hmem => by
  refine nodes_ne_zero_of_mem_boundary M e (fun g n τ A D hD => ?_)
    (fun gs ns g n h h' Cs A hA => ?_) (fun g g' n h A D hD => ?_) hmem hC
  · rw [hr, Homeomorph.apply_symm_apply, relabelMap_eq hD]
  · rw [hs, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply, glueSepMap_eq h h' hA]
  · rw [hn, Homeomorph.apply_symm_apply, glueNonsepMap_eq h hD]

variable (M : ModuliIntersectionData.{1})

/-- A curve with a path from its section at `i` to the smooth curves with a further point. -/
abbrev CollisionPath (g : ℕ) (i : Fin (m + 1)) (pt : M.space 0 3) : Type 1 :=
  {p : M.space g (m + 1) × C(I, M.space g (m + 2)) //
    p.2 0 = sectionMap M i pt p.1 ∧ p.2 1 ∉ M.toModularGluingData.boundary g (m + 2)}

/-- The curve of a collision path. -/
def collisionBase (g : ℕ) (i : Fin (m + 1)) (pt : M.space 0 3) :
    C(CollisionPath M g i pt, M.space g (m + 1)) :=
  ⟨fun p => p.1.1, continuous_fst.comp continuous_subtype_val⟩

variable {M}

/-- **The cotangent class is zero on collision paths.** -/
theorem pullback_collisionPath_psiClass (hM : M.IsDeligneMumford) (h : 2 < 2 * g + (m + 1))
    (i : Fin (m + 1)) (pt : M.space 0 3) :
    ComplexCohomology.pullback (collisionBase M g i pt) (M.psiClass i) = 0 := by
  obtain ⟨D, hD, hψ⟩ := exists_sectionClass hM h i pt
  have hev : Continuous fun q : I × CollisionPath M g i pt => q.2.1.2 q.1 :=
    continuous_eval.comp ((continuous_snd.comp (continuous_subtype_val.comp continuous_snd)).prodMk
      continuous_fst)
  let last : C(CollisionPath M g i pt,
      ((M.toModularGluingData.boundary g (m + 2))ᶜ : Set (M.space g (m + 2)))) :=
    ⟨fun p => ⟨p.1.2 1, p.2.2⟩, (hev.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  have hh : ((sectionMap M i pt).comp (collisionBase M g i pt)).Homotopic
      ((smoothInclusion M g (m + 2)).comp last) :=
    ⟨{ toFun := fun q => q.2.1.2 q.1
       continuous_toFun := hev
       map_zero_left := fun p => p.2.1
       map_one_left := fun p => rfl }⟩
  rw [hψ, map_neg, neg_eq_zero]
  calc ComplexCohomology.pullback (collisionBase M g i pt)
        (ComplexCohomology.pullback (sectionMap M i pt) D)
      = ComplexCohomology.pullback ((sectionMap M i pt).comp (collisionBase M g i pt)) D :=
        singularCohomologyRingMap_map ℂ _ _ D
    _ = ComplexCohomology.pullback ((smoothInclusion M g (m + 2)).comp last) D := by
        rw [ComplexCohomology.pullback, singularCohomologyRingMap_eq_of_homotopic ℂ hh]
    _ = 0 := by
        rw [← singularCohomologyRingMap_map, pullback_smoothInclusion_sectionClass hM h i pt hD,
          map_zero]

universe w

/-- **The cotangent class vanishes along families of collision paths**: a continuous family of
paths from the section of `f` to the smooth curves kills `ψ_i`, over spaces in any universe. -/
theorem transport_psiClass_eq_zero (hM : M.IsDeligneMumford) (h : 2 < 2 * g + (m + 1))
    (i : Fin (m + 1)) (pt : M.space 0 3) {B : Type w} [TopologicalSpace B]
    (f : C(B, M.space g (m + 1))) (F : C(B × I, M.space g (m + 2)))
    (h₀ : ∀ b, F (b, 0) = sectionMap M i pt (f b))
    (h₁ : ∀ b, F (b, 1) ∉ M.toModularGluingData.boundary g (m + 2)) :
    cohomologyRingTransport ℂ f (M.psiClass i) = 0 := by
  let Φ : C(B, CollisionPath M g i pt) :=
    ⟨fun b => ⟨(f b, F.curry b), h₀ b, h₁ b⟩,
      (f.continuous.prodMk F.curry.continuous).subtype_mk _⟩
  refine DirectSum.ext_component ℂ fun k => ?_
  rw [← DirectSum.apply_eq_component, ← DirectSum.apply_eq_component, DirectSum.zero_apply,
    cohomologyRingTransport_apply,
    show f = (collisionBase M g i pt).comp Φ from rfl,
    ← cohomologyTransport_cohomologyTransport, cohomologyTransport_eq_map]
  refine (congrArg _ ?_).trans (map_zero _)
  rw [← ComplexCohomology.pullback_apply, pullback_collisionPath_psiClass hM h i pt,
    DirectSum.zero_apply]

end StableMappingClass.Recon
