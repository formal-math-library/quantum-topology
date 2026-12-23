/-
The glued Lagrangian subgroups along a glued diffeomorphism.
-/
import Canon.Bordism.MarkedMorphismComp
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.UniqueGlued

/-!
# Glued diffeomorphisms and the pinched surfaces

A diffeomorphism of glued surfaces which lies over a diffeomorphism of the surfaces which are
glued carries the seam to the seam, so the diffeomorphism below induces a homeomorphism of the
pinched surfaces which commutes with both projections.  Hence the glued Lagrangian subgroup
pulls back to the subgroup glued from the pull-back.

## Main results

* `BordismB.MarkedSurface.Glueing.push_symm_lagrangian_eq`: the pull-back of the glued subgroup.
-/

open AlgebraicTopology
open scoped Manifold

noncomputable section

namespace BordismB.MarkedSurface.Glueing

variable {S S' T T' : MarkedSurface} {p q : S.points} {p₂ q₂ : T.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {c₂ : Module.RaySpace (TangentSpace (𝓡 2) (p₂ : T.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q₂ : T.surface.carrier))}
  (G : S.Glueing p q c S') (G₂ : T.Glueing p₂ q₂ c₂ T')
  (h : Morphism.MarkedDiffeo S T) (h' : Morphism.MarkedDiffeo S' T')
  (hp : h.1 p = p₂) (hq : h.1 q = q₂)
  (hh : ∀ y ∉ Set.range G.seam, G₂.collapse (h'.1 y) = h.1 (G.collapse y))

include hp hq hh

/-- **The glued subgroup pulls back to the subgroup glued from the pull-back.** -/
theorem push_symm_lagrangian_eq :
    Morphism.push (Quot.mk _ (⟨h'.1.symm, h'.2.symm⟩ : Morphism.MarkedDiffeo T' S'))
        T'.lagrangian =
      ((Morphism.push (Quot.mk _ (⟨h.1.symm, h.2.symm⟩ : Morphism.MarkedDiffeo T S))
        T.lagrangian).comap
          (singularCohomologyB.map ℤ ℤ 1 (pinchMap (p : S.surface.carrier) q))).map
        (singularCohomologyB.map ℤ ℤ 1
          (⟨fun y => pinchMap (p : S.surface.carrier) q (G.collapse y), G.continuous_pinch⟩ :
            C(S'.surface.carrier, Pinch (p : S.surface.carrier) q))) := by
  have hf : ∀ a b : S.surface.carrier, (pinchSetoid (p : S.surface.carrier) q).r a b →
      (pinchSetoid (p₂ : T.surface.carrier) q₂).r (h.1 a) (h.1 b) := by
    rintro a b (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [Or.inl rfl, Or.inr (Or.inl ⟨hp, hq⟩), Or.inr (Or.inr ⟨hq, hp⟩)]
  have hp' : h.1.symm p₂ = p := by rw [← hp, h.1.symm_apply_apply]
  have hq' : h.1.symm q₂ = q := by rw [← hq, h.1.symm_apply_apply]
  have hb : ∀ a b : T.surface.carrier, (pinchSetoid (p₂ : T.surface.carrier) q₂).r a b →
      (pinchSetoid (p : S.surface.carrier) q).r (h.1.symm a) (h.1.symm b) := by
    rintro a b (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [Or.inl rfl, Or.inr (Or.inl ⟨hp', hq'⟩), Or.inr (Or.inr ⟨hq', hp'⟩)]
  let F : C(Pinch (p : S.surface.carrier) q, Pinch (p₂ : T.surface.carrier) q₂) :=
    ⟨Quotient.map h.1 hf, h.1.continuous.quotient_map' hf⟩
  let B : C(Pinch (p₂ : T.surface.carrier) q₂, Pinch (p : S.surface.carrier) q) :=
    ⟨Quotient.map h.1.symm hb, h.1.symm.continuous.quotient_map' hb⟩
  let Q : C(S'.surface.carrier, Pinch (p : S.surface.carrier) q) :=
    ⟨fun y => pinchMap (p : S.surface.carrier) q (G.collapse y), G.continuous_pinch⟩
  let Q₂ : C(T'.surface.carrier, Pinch (p₂ : T.surface.carrier) q₂) :=
    ⟨fun y => pinchMap (p₂ : T.surface.carrier) q₂ (G₂.collapse y), G₂.continuous_pinch⟩
  have hFQ : ∀ y, F (Q y) = Q₂ (h'.1 y) := fun y => by
    show pinchMap (p₂ : T.surface.carrier) q₂ (h.1 (G.collapse y)) =
      pinchMap (p₂ : T.surface.carrier) q₂ (G₂.collapse (h'.1 y))
    by_cases hy : y ∈ Set.range G.seam
    · obtain ⟨u, hu⟩ := (G.mem_range_seam_iff_of_glued G₂ h h' hp hq hh y).2 hy
      obtain ⟨v, rfl⟩ := hy
      rw [← hu, G.collapse_seam, G₂.collapse_seam, hp]
    · rw [hh y hy]
  have hBF : ∀ x, B (F x) = x := fun x =>
    Quotient.inductionOn x fun a => congrArg (Quotient.mk _) (h.1.symm_apply_apply a)
  have mmap : ∀ {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
      (f : C(X, Y)) (g : C(Y, Z)) (a : singularCohomologyB ℤ Z ℤ 1),
      singularCohomologyB.map ℤ ℤ 1 f (singularCohomologyB.map ℤ ℤ 1 g a) =
        singularCohomologyB.map ℤ ℤ 1 (g.comp f) a := fun f g a => by
    rw [singularCohomologyB.map_comp]
    rfl
  let h₁ : C(S'.surface.carrier, T'.surface.carrier) := ⟨h'.1, h'.1.continuous⟩
  let h₂ : C(T'.surface.carrier, S'.surface.carrier) := ⟨h'.1.symm, h'.1.symm.continuous⟩
  let k₂ : C(T.surface.carrier, S.surface.carrier) := ⟨h.1.symm, h.1.symm.continuous⟩
  ext x
  show singularCohomologyB.map ℤ ℤ 1 h₂ x ∈ T'.lagrangian ↔ _
  rw [G₂.lagrangian_eq]
  constructor
  · rintro ⟨b, hbL, hbx⟩
    refine ⟨singularCohomologyB.map ℤ ℤ 1 F b, ?_, ?_⟩
    · show singularCohomologyB.map ℤ ℤ 1 k₂
        (singularCohomologyB.map ℤ ℤ 1 (pinchMap (p : S.surface.carrier) q)
          (singularCohomologyB.map ℤ ℤ 1 F b)) ∈ T.lagrangian
      rw [mmap, mmap, show F.comp ((pinchMap (p : S.surface.carrier) q).comp k₂) =
        pinchMap (p₂ : T.surface.carrier) q₂ from ContinuousMap.ext fun a =>
          congrArg (Quotient.mk _) (h.1.apply_symm_apply a)]
      exact hbL
    · change singularCohomologyB.map ℤ ℤ 1 Q₂ b = _ at hbx
      show singularCohomologyB.map ℤ ℤ 1 Q (singularCohomologyB.map ℤ ℤ 1 F b) = x
      rw [mmap, show F.comp Q = Q₂.comp h₁ from ContinuousMap.ext hFQ, ← mmap, hbx, mmap,
        show h₂.comp h₁ = ContinuousMap.id _ from ContinuousMap.ext h'.1.symm_apply_apply,
        singularCohomologyB.map_id, LinearMap.id_apply]
  · rintro ⟨b, hbL, rfl⟩
    refine ⟨singularCohomologyB.map ℤ ℤ 1 B b, ?_, ?_⟩
    · change singularCohomologyB.map ℤ ℤ 1 k₂
        (singularCohomologyB.map ℤ ℤ 1 (pinchMap (p : S.surface.carrier) q) b) ∈
          T.lagrangian at hbL
      show singularCohomologyB.map ℤ ℤ 1 (pinchMap (p₂ : T.surface.carrier) q₂)
        (singularCohomologyB.map ℤ ℤ 1 B b) ∈ T.lagrangian
      rw [mmap] at hbL ⊢
      exact hbL
    · show singularCohomologyB.map ℤ ℤ 1 Q₂ (singularCohomologyB.map ℤ ℤ 1 B b) =
        singularCohomologyB.map ℤ ℤ 1 h₂ (singularCohomologyB.map ℤ ℤ 1 Q b)
      rw [mmap, mmap]
      refine congrArg (fun k => singularCohomologyB.map ℤ ℤ 1 k b) (ContinuousMap.ext fun y => ?_)
      show B (Q₂ y) = Q (h'.1.symm y)
      rw [← hBF (Q (h'.1.symm y)), hFQ, h'.1.apply_symm_apply]

end BordismB.MarkedSurface.Glueing

end
