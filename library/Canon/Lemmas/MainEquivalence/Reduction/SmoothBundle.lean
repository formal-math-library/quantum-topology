import Canon.Lemmas.LanglandsStatement.Whittaker.InfinitesimalLifting
import Canon.Lemmas.MainEquivalence.Reduction.ThickeningLifts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.Families

/-!
# Bundles that are smooth over the stack of bundles, on two charts

A bundle over an algebra is formally smooth over the stack of bundles exactly when maps from its
family on the two charts of a cover lift along square-zero thickenings.

## Main results

* `SatakeTheory.CoarseFunctor.Presentation.Restriction.hasInfinitesimalLifting_iff`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open ClassicalLanglands ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCover)

namespace SatakeTheory.CoarseFunctor.Presentation

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}

variable (C) in
/-- Every family on the two charts is the family of a bundle. -/
theorem exists_restriction_family_eq {R : Type u} [CommRing R] [Algebra k R]
    (T : TwoChartTorsor H C.toTwoChartCurve R) :
    ∃ (E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) _)
      (W : Restriction C (⟨CommAlgCat.of k R, E⟩ : BunPoint X _)), W.family = T := by
  obtain ⟨E, q₀, q₁, h⟩ := exists_isRealisation_torsor T
  exact ⟨E, ⟨T, q₀, q₁, h⟩, rfl⟩

/-- Maps of bundles over one map of algebras with the same components on the charts are equal. -/
theorem Restriction.eq_of_maps_eq {a b : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    (A : Restriction C a) (B : Restriction C b) {m n : a ⟶ b} (h : m.map = n.map)
    (h' : (A.hom B m).maps = (A.hom B n).maps) : m = n := by
  obtain ⟨f, t⟩ := m
  obtain ⟨g, t'⟩ := n
  subst h
  refine A.eq_of_hom_eq B ?_
  simp only [TwoChartTorsor.Hom.maps, Prod.mk.injEq] at h'
  exact TwoChartTorsor.Hom.ext h'.1 h'.2.1 h'.2.2

/-- **Smooth bundles are smooth families.** -/
theorem Restriction.hasInfinitesimalLifting_iff
    {w : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))} (W : Restriction C w) :
    (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).HasInfinitesimalLifting w ↔
      W.family.HasThickeningLifts := by
  refine ⟨fun h B B₀ _ _ _ _ π hπ hsq E E₀ q φ₀ f ↦ ?_, fun h t t₀ p hs hz f ↦ ?_⟩
  · obtain ⟨t, T, rfl⟩ := exists_restriction_family_eq C E
    obtain ⟨t₀, T₀, rfl⟩ := exists_restriction_family_eq C E₀
    obtain ⟨p, hp⟩ := T.exists_hom_eq T₀ (f := CommAlgCat.ofHom π) q
    obtain ⟨f', hf'⟩ := W.exists_hom_eq T₀ (f := CommAlgCat.ofHom φ₀) f
    have hz (x y : B) (hx : π x = 0) (hy : π y = 0) : x * y = 0 := by
      have := Ideal.mul_mem_mul (I := RingHom.ker π.toRingHom) (J := RingHom.ker π.toRingHom) hx hy
      rwa [← pow_two, hsq, Ideal.mem_bot] at this
    obtain ⟨g, hg⟩ := h (t := ⟨CommAlgCat.of k B, t⟩) (t₀ := ⟨CommAlgCat.of k B₀, t₀⟩)
      ⟨CommAlgCat.ofHom π, p⟩ hπ hz ⟨CommAlgCat.ofHom φ₀, f'⟩
    refine ⟨g.map.hom, W.hom T g, congrArg (fun m ↦ m.map.hom) hg, ?_⟩
    rw [← hp, ← hf']
    refine (congrArg TwoChartTorsor.Hom.maps
      (W.hom_comp T T₀ g ⟨CommAlgCat.ofHom π, p⟩)).symm.trans ?_
    exact congrArg (fun m ↦ (W.hom T₀ m).maps) hg
  · replace hs : Function.Surjective p.map.hom := hs
    obtain ⟨T⟩ : Nonempty (Restriction C t) := ⟨restriction C t⟩
    obtain ⟨T₀⟩ : Nonempty (Restriction C t₀) := ⟨restriction C t₀⟩
    have hsq : RingHom.ker p.map.hom.toRingHom ^ 2 = ⊥ := by
      rw [pow_two, eq_bot_iff, Ideal.mul_le]
      exact fun x hx y hy ↦ hz x y hx hy
    obtain ⟨φ, F, hφ, hF⟩ := h p.map.hom hs hsq _ _ (T.hom T₀ p) _ (W.hom T₀ f)
    obtain ⟨g, hg⟩ := W.exists_hom_eq T (f := CommAlgCat.ofHom φ) F
    refine ⟨⟨CommAlgCat.ofHom φ, g⟩, W.eq_of_maps_eq T₀ (CommAlgCat.hom_ext hφ) ?_⟩
    exact (congrArg TwoChartTorsor.Hom.maps ((W.hom_comp T T₀ ⟨CommAlgCat.ofHom φ, g⟩ p).trans
      (congrArg (T.hom T₀ p).comp hg))).trans hF

end SatakeTheory.CoarseFunctor.Presentation

end
