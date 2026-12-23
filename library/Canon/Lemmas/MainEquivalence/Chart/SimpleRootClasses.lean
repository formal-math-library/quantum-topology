import Canon.Lemmas.LanglandsStatement.Whittaker.ExtensionCharacter
import Canon.Lemmas.MainEquivalence.Chart.FrameTransition
import Canon.Lemmas.MainEquivalence.Chart.RootCoordinates
import Canon.Lemmas.MainEquivalence.VacuumFibre.SimpleRootSections
import Mathlib.RingTheory.OrderOfVanishing.Basic

/-!
# The first cohomology of the lines of the simple roots

For the torus bundle `ρ(ω)` the line of a simple root is the canonical bundle, so its first
cohomology is a line. In positive genus, the lines of sums of simple roots have sections, whose
products with the class of a simple root give the whole first cohomology of the product.

Original citation: Hartshorne, Algebraic Geometry.
See more: Stacks Project, Tag 0BS3.

## Main results

* `MainEquivalence.finrank_quotient_coboundaries`: the dimension.
* `MainEquivalence.exists_eq_section_mul_add`: products with sections.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement ClassicalLanglands
open PositiveGradedBialgebra
open ClassicalLanglands.Picard (TwoChartCurve)
open Multiplicative (ofAdd)
open SatakeTheory.MainEquivalence (curveGenus)

namespace MainEquivalence

/-- The functions on the overlap of two charts are those on the first chart, up to multiples of one
of these. -/
theorem exists_eq_restrict_add_mul {k : Type u} [Field k] (C : TwoChartCurve k) {a : C.A₀}
    (ha : a ≠ 0) (z : C.A) : ∃ (b : C.A₀) (g : C.A), z = C.i₀ b + C.i₀ a * g := by
  have : IsArtinian C.A₀ (C.A₀ ⧸ Ideal.span {a}) :=
    (isFiniteLength_iff_isNoetherian_isArtinian.1
      (isFiniteLength_quotient_span_singleton C.A₀ (mem_nonZeroDivisors_of_ne_zero ha))).2
  obtain ⟨n, hn⟩ := IsArtinian.range_smul_pow_stabilizes (C.A₀ ⧸ Ideal.span {a}) C.t
  obtain ⟨m, b, hb⟩ := C.exists_pow₀ z
  obtain ⟨c, hc⟩ := (hn (n + m) (Nat.le_add_right n m)).le ⟨1, rfl⟩
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {a}) c
  have h₁ : Ideal.Quotient.mk (Ideal.span {a}) (C.t ^ (n + m) * c) =
      Ideal.Quotient.mk _ (C.t ^ n * 1) := hc
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 h₁)
  have hd' := congrArg C.i₀ hd
  rw [map_sub, map_mul, map_mul, map_mul, map_one, map_pow, map_pow, mul_one] at hd'
  have hu : C.i₀ C.t ^ n * C.i₁ C.s ^ n = 1 := by rw [← mul_pow, C.mul_eq_one, one_pow]
  change C.i₀ b = _ at hb
  refine ⟨b * c, -C.i₀ d * C.i₁ C.s ^ n * z, ?_⟩
  rw [map_mul, hb]
  linear_combination -(C.i₁ C.s ^ n * z) * hd' + (C.i₀ C.t ^ m * C.i₀ c * z - z) * hu

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : Pinning k H Λ} {F : SchemeTorsor P.toBorelTorus.torusGroup X} (w : TorusFrame F)
  (hG : IsReductive k H) {θ : X.left.Modules}
  (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
  (hF : IsRhoTorsor P.toBorelTorus θ F)

include hG hθω hF in
/-- **The first cohomology of the line of a simple root** of `ρ(ω)` is a line. -/
theorem finrank_quotient_coboundaries {α : Λ} (hα : α ∈ P.simpleRoots) :
    Module.finrank k (w.curve.A ⧸ w.coboundaries α) = 1 := by
  classical
  obtain ⟨χ, hχ⟩ := exists_isExtensionCharacter hG P θ hθω F hF
  replace hχ := hχ.isRootCharacter
  obtain ⟨deg, hA, -⟩ := P.toBorelTorus.exists_isPositiveGrading_radical hG
  have hinj := P.productHom_injective (P.injective_torus_radical hG)
  obtain ⟨r, hr⟩ := P.exists_torusRetraction hinj hA
  obtain ⟨ξ, b, l, hl, -⟩ := hχ.exists_linearForm w.twoCharts hG hr
  obtain ⟨-, hl₀, hl'⟩ := hl ⟨α, hα⟩
  have hl (z : w.curve.A) : l ⟨α, hα⟩ z = 0 ↔
      ∃ a b, z = w.curve.i₀ a - w.point (ofAdd α) * w.curve.i₁ b := hl' z
  have h : w.coboundaries α = LinearMap.ker (l ⟨α, hα⟩) := by
    ext z
    rw [LinearMap.mem_ker, hl, TorusFrame.coboundaries, Submodule.mem_sup]
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
      exact ⟨a, -b, by simp [sub_eq_add_neg]⟩
    · rintro ⟨a, b, rfl⟩
      exact ⟨_, ⟨a, rfl⟩, _, ⟨-b, rfl⟩, by simp [sub_eq_add_neg]⟩
  rw [h, ((l ⟨α, hα⟩).quotKerEquivOfSurjective
    (LinearMap.surjective hl₀)).finrank_eq, Module.finrank_self]

include hG hθω hF in
/-- **Sections times the class of a simple root**: with coboundaries they are all functions on the
overlap. -/
theorem exists_eq_section_mul_add (hX : 1 ≤ curveGenus X) {s : Multiset Λ}
    (hs : ∀ β ∈ s, β ∈ P.simpleRoots) {α : Λ} (hα : α ∈ P.simpleRoots) {e : w.curve.A}
    (he : e ∉ w.coboundaries α) (h : w.curve.A) :
    ∃ (a a' : w.curve.A₀) (b b' : w.curve.A₁), w.curve.i₀ a = w.point (ofAdd s.sum) * w.curve.i₁ b ∧
      h = w.curve.i₀ a * e + w.curve.i₀ a' + w.point (ofAdd (s.sum + α)) * w.curve.i₁ b' := by
  obtain ⟨a, b, ha, hab⟩ : ∃ (a : w.curve.A₀) (b : w.curve.A₁), a ≠ 0 ∧
      w.curve.i₀ a = w.point (ofAdd s.sum) * w.curve.i₁ b := by
    induction s using Multiset.induction_on with
    | empty => exact ⟨1, 1, one_ne_zero, by simp⟩
    | cons β s ih =>
      obtain ⟨a, b, ha, hab⟩ := ih fun γ hγ => hs γ (Multiset.mem_cons_of_mem hγ)
      obtain ⟨a', b', ha', hab'⟩ :=
        exists_section_simpleRoot w hG hθω hF hX (hs β (Multiset.mem_cons_self β s))
      refine ⟨a' * a, b' * b, mul_ne_zero ha' ha, ?_⟩
      rw [map_mul, map_mul, hab, hab', Multiset.sum_cons, ofAdd_add, map_mul]
      ring
  obtain ⟨a', g, rfl⟩ := exists_eq_restrict_add_mul w.curve ha h
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (Submodule.Quotient.mk e)
    (mt (Submodule.Quotient.mk_eq_zero _).1 he)).1
    (finrank_quotient_coboundaries w hG hθω hF hα) (Submodule.Quotient.mk g)
  obtain ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, hxy⟩ := Submodule.mem_sup.1
    ((Submodule.Quotient.eq (w.coboundaries α)).1 hc.symm)
  replace hxy : w.curve.i₀ x + w.point (ofAdd α) * w.curve.i₁ y = g - algebraMap k _ c * e :=
    hxy.trans (congrArg (g - ·) (Algebra.smul_def c e))
  refine ⟨algebraMap k _ c * a, a' + a * x, algebraMap k _ c * b, b * y, ?_, ?_⟩
  · rw [map_mul, map_mul, AlgHom.commutes, AlgHom.commutes, hab]
    ring
  · rw [map_mul, map_add, map_mul, AlgHom.commutes, ofAdd_add, map_mul, map_mul]
    linear_combination w.point (ofAdd α) * w.curve.i₁ y * hab - w.curve.i₀ a * hxy

end MainEquivalence

end
