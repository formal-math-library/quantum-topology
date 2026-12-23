/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.Defs

/-!
# Classes of relative links in the quotient module of the cylinder

The classes `qmk o ξ a x L` of the relative framed links of the cylinder in the quotient of the
relative Kauffman skein module by the relations removing a trivial component: isotopic links
have the same class, the classes satisfy the Kauffman skein relation, the framing relation and
the relation removing a trivial component, and they span the quotient module.

## Main results

* `Skein.RelKauffmanCylinder.qmk_eq_of_relIsotopic`, `qmk_quadruple`, `qmk_framingTwist`,
  `qmk_trivialUnion`: the relations.
* `Skein.RelKauffmanCylinder.span_range_qmk`: the classes span.
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

/-! ## The relations in the quotient module -/

section Relations

variable (o : Manifold.Orientation 𝓘(ℝ, E3) E3) {R : Type*} [CommRing R] (a x : Rˣ) {k : ℕ}
  {ξ : Fin k → ℝ → E3}

/-- Isotopic relative links have the same class in the quotient module. -/
theorem qmk_eq_of_relIsotopic {L L' : Directed.RelLink 𝓘(ℝ, E3) cyl ξ}
    (h : Directed.RelIsotopic 𝓘(ℝ, E3) cyl ξ L L') : qmk o ξ a x L = qmk o ξ a x L' :=
  congrArg (fun c : Directed.RelLinkClass 𝓘(ℝ, E3) cyl ξ =>
    (Directed.RelKauffmanSkeinModule.trivialComponentRelations o cyl ξ R a x).mkQ
      ((Submodule.span R (Directed.relKauffmanRelators o cyl ξ R a x)).mkQ
        (Finsupp.single c (1 : R))))
    (Quot.sound h)

/-- The Kauffman skein relation in the quotient module. -/
theorem qmk_quadruple {Lp Lm L0 Li : Directed.RelLink 𝓘(ℝ, E3) cyl ξ}
    (h : Directed.IsRelKauffmanQuadruple o cyl ξ Lp.1 Lm.1 L0.1 Li.1) :
    qmk o ξ a x Lp + qmk o ξ a x Lm = (x : R) • (qmk o ξ a x L0 + qmk o ξ a x Li) := by
  have h0 : Directed.RelKauffmanSkeinModule.mk o cyl ξ R a x Lp +
      Directed.RelKauffmanSkeinModule.mk o cyl ξ R a x Lm =
      (x : R) • (Directed.RelKauffmanSkeinModule.mk o cyl ξ R a x L0 +
        Directed.RelKauffmanSkeinModule.mk o cyl ξ R a x Li) := by
    have h0 : (Submodule.span R (Directed.relKauffmanRelators o cyl ξ R a x)).mkQ
        (Finsupp.single (Quot.mk _ Lp) 1 + Finsupp.single (Quot.mk _ Lm) 1 -
          (x : R) • (Finsupp.single (Quot.mk _ L0) 1 + Finsupp.single (Quot.mk _ Li) 1)) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr
        (Submodule.subset_span (Or.inl ⟨Lp, Lm, L0, Li, h, rfl⟩))
    rw [map_sub, map_add, map_smul, map_add, sub_eq_zero] at h0
    exact h0
  have h1 :=
    congrArg (Directed.RelKauffmanSkeinModule.trivialComponentRelations o cyl ξ R a x).mkQ h0
  rw [map_add, map_smul, map_add] at h1
  exact h1

/-- The framing relation in the quotient module. -/
theorem qmk_framingTwist {L L' : Directed.RelLink 𝓘(ℝ, E3) cyl ξ}
    (h : Directed.IsRelFramingTwist o cyl ξ L.1 L'.1) :
    qmk o ξ a x L' = (a : R) • qmk o ξ a x L := by
  have h0 : Directed.RelKauffmanSkeinModule.mk o cyl ξ R a x L' =
      (a : R) • Directed.RelKauffmanSkeinModule.mk o cyl ξ R a x L := by
    have h0 : (Submodule.span R (Directed.relKauffmanRelators o cyl ξ R a x)).mkQ
        (Finsupp.single (Quot.mk _ L') 1 - (a : R) • Finsupp.single (Quot.mk _ L) 1) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr
        (Submodule.subset_span (Or.inr (Or.inl ⟨L, L', h, rfl⟩)))
    rw [map_sub, map_smul, sub_eq_zero] at h0
    exact h0
  have h1 :=
    congrArg (Directed.RelKauffmanSkeinModule.trivialComponentRelations o cyl ξ R a x).mkQ h0
  rw [map_smul] at h1
  exact h1

/-- The relation removing a trivial component in the quotient module. -/
theorem qmk_trivialUnion {L L' : Directed.RelLink 𝓘(ℝ, E3) cyl ξ}
    (h : Directed.IsRelTrivialUnion o cyl ξ L.1 L'.1) :
    qmk o ξ a x L' = (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) • qmk o ξ a x L := by
  have h0 : (Directed.RelKauffmanSkeinModule.trivialComponentRelations o cyl ξ R a x).mkQ
      (Directed.RelKauffmanSkeinModule.mk o cyl ξ R a x L' -
        (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) •
          Directed.RelKauffmanSkeinModule.mk o cyl ξ R a x L) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨L, L', h, rfl⟩)
  rw [map_sub, map_smul, sub_eq_zero] at h0
  exact h0

end Relations

section Span

variable (o : Manifold.Orientation 𝓘(ℝ, E3) E3) {R : Type*} [CommRing R] (a x : Rˣ) {k : ℕ}
  (ξ : Fin k → ℝ → E3)

/-- The classes of the relative links span the quotient module. -/
theorem span_range_qmk : Submodule.span R (range (qmk o ξ a x)) = ⊤ := by
  let π : (Directed.RelLinkClass 𝓘(ℝ, E3) cyl ξ →₀ R) →ₗ[R]
      (Directed.RelKauffmanSkeinModule o cyl ξ R a x ⧸
        Directed.RelKauffmanSkeinModule.trivialComponentRelations o cyl ξ R a x) :=
    (Directed.RelKauffmanSkeinModule.trivialComponentRelations o cyl ξ R a x).mkQ ∘ₗ
      (Submodule.span R (Directed.relKauffmanRelators o cyl ξ R a x)).mkQ
  have hπ : Function.Surjective π :=
    (Submodule.mkQ_surjective _).comp (Submodule.mkQ_surjective _)
  rw [eq_top_iff]
  rintro y -
  obtain ⟨v, rfl⟩ := hπ y
  induction v using Finsupp.induction_linear with
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add v w hv hw =>
    rw [map_add]
    exact Submodule.add_mem _ hv hw
  | single c r =>
    obtain ⟨L⟩ := c
    have h : π (Finsupp.single (Quot.mk _ L) r) = r • qmk o ξ a x L := by
      change _ = r • π (Finsupp.single (Quot.mk _ L) 1)
      rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨L, rfl⟩)

end Span

end RelKauffmanCylinder

end Skein
