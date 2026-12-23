import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.Thickenings

/-!
# Frames on discs lift along thickenings

A torsor under a smooth group has a section on a thickened affine scheme that extends a given one.
This applies to the discs over thickened parameters.

## Main results

* `SatakeTheory.CoarseFunctor.exists_section_lift`
* `SatakeTheory.CoarseFunctor.exists_disc_section_lift`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor ClassicalLanglands LanglandsStatement
open scoped MonObj PowerSeries

namespace SatakeTheory.CoarseFunctor

/-- The power series over a square-zero ideal have square zero. -/
theorem isNilpotent_ker_powerSeriesMap {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (h : ∀ x y, f x = 0 → f y = 0 → x * y = 0) : IsNilpotent (RingHom.ker (PowerSeries.map f)) := by
  refine ⟨2, ?_⟩
  rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
  intro a ha b hb
  rw [Ideal.mem_bot]
  ext n
  rw [PowerSeries.coeff_mul, map_zero]
  refine Finset.sum_eq_zero fun i _ => h _ _ ?_ ?_
  · rw [← PowerSeries.coeff_map, RingHom.mem_ker.1 ha, map_zero]
  · rw [← PowerSeries.coeff_map, RingHom.mem_ker.1 hb, map_zero]

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  {Y : Over (Spec (CommRingCat.of k))} {Q : SchemeTorsor (hopfGroup k H) Y}

/-- **Sections of torsors lift along thickenings** of affine schemes, for a smooth group. -/
theorem exists_section_lift {S S₀ : Type u} [CommRing S] [Algebra k S] [CommRing S₀] [Algebra k S₀]
    {p : S →ₐ[k] S₀} (hp : Function.Surjective p) (hker : IsNilpotent (RingHom.ker p.toRingHom))
    {d : (Spec (.of S)).asOver (Spec (.of k)) ⟶ Y}
    {s : (Spec (.of S₀)).asOver (Spec (.of k)) ⟶ Q.tot} (hs : s ≫ Q.proj = algHomEquivSpec p ≫ d) :
    ∃ s' : (Spec (.of S)).asOver (Spec (.of k)) ⟶ Q.tot,
      s' ≫ Q.proj = d ∧ algHomEquivSpec p ≫ s' = s := by
  have := DiscCover.flat_hopfGroup (k := k) (H := H)
  have := DiscCover.locallyOfFinitePresentation_hopfGroup (k := k) (H := H)
  let G := hopfGroup k H
  let i := algHomEquivSpec p
  obtain ⟨c, hc⟩ := exists_mapOver_lift_of_isIso (j := 𝟙 _) (j₀ := 𝟙 _) hp hker inferInstance
    inferInstance ((Category.comp_id _).trans (Category.id_comp _).symm) (i := i) (f := d) rfl
    (ofPoint (trivial G _) (i ≫ unitSection G _) (comp_unitSection_proj i)) (ofPoint Q s hs)
  refine ⟨unitSection G _ ≫ c.hom, ?_, ?_⟩
  · rw [Category.assoc, c.isPullback.w, ← Category.assoc]
    exact (congrArg (· ≫ d) (lift_fst _ _)).trans (Category.id_comp _)
  · have h := unitSection G _ ≫= hc
    rwa [← Category.assoc, unitSection_ofPoint, unitSection_ofPoint, Category.assoc] at h

/-- **Frames on discs lift along thickenings** of the parameters. -/
theorem exists_disc_section_lift {A B : CommAlgCat.{u} k} {p : B ⟶ A}
    (hp : Function.Surjective p.hom) (hp' : ∀ x y, p.hom x = 0 → p.hom y = 0 → x * y = 0)
    {d : discOver k B ⟶ Y} {s : discOver k A ⟶ Q.tot} (hs : s ≫ Q.proj = discOverMap p ≫ d) :
    ∃ s' : discOver k B ⟶ Q.tot, s' ≫ Q.proj = d ∧ discOverMap p ≫ s' = s :=
  exists_section_lift (PowerSeries.map_surjective p.hom.toRingHom hp)
    (isNilpotent_ker_powerSeriesMap p.hom.toRingHom hp') hs

end SatakeTheory.CoarseFunctor

end
