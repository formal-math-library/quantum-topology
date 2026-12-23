import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.CurveParameter
import Canon.Lemmas.ClassicalLanglands.FormalDiscAtPoint.Laurent
import Canon.Lemmas.LanglandsStatement.LocalSystems.Crystal.CloseMaps
import Canon.Lemmas.MainEquivalence.OpenCell.TorusCharts

/-!
# Charts of a torus bundle at a rational point

A torus bundle on a curve has sections on two affine charts of which only the second contains a
given rational point. The second chart can be so small that the uniformiser at the point is a
function on it without other zeros.

## Main definitions and results

* `BunUnipotent.PointParameter`: the uniformiser as a function on the second of two charts.
* `BunUnipotent.exists_pointTwoCharts`: the charts exist.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open TopologicalSpace ClassicalLanglands
open AlgebraicGeometry.SplitTorus ClassicalLanglands.CurveBridge

namespace BunUnipotent

open Cospan

variable {k : Type u} [Field k] {C : Over (Spec (CommRingCat.of k))}
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ C} {t : C.left.presheaf.stalk (ratPointImage x)}
  (ht : IsUniformizerAt x t)

/-- Of two charts only the second contains the point `x`, and the uniformiser at `x` is a function
on it that has no other zeros. -/
structure PointParameter {R₀ R₁ : CommAlgCat.{u} k} (c₀ : affineBase R₀ ⟶ C)
    (c₁ : affineBase R₁ ⟶ C) where
  /-- The uniformiser as a function on the second chart. -/
  parameter : R₁
  /-- The expansion of functions on the second chart at the point. -/
  expansion : R₁ →ₐ[k] PowerSeries k
  expansion_parameter : expansion parameter = PowerSeries.X
  discMap_eq : discMap ht = algHomEquivSpec expansion ≫ c₁
  ne_point (p) : c₀.left p ≠ ratPointImage x
  eq_point_iff (p : PrimeSpectrum R₁) : c₁.left p = ratPointImage x ↔ parameter ∈ p.asIdeal

variable {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M] [IsAlgClosed k]
  [IsSmoothProjectiveCurve C.hom] [IsIntegral C.left]

/-- **A torus bundle on two charts of which only the second contains a given point.** -/
theorem exists_pointTwoCharts (F : SchemeTorsor (scheme k M) C) :
    ∃ (U₀ U₁ : C.left.Opens) (h₀ : IsAffineOpen U₀) (h₁ : IsAffineOpen U₁),
      U₀ ⊔ U₁ = ⊤ ∧ IsAffineOpen (U₀ ⊓ U₁) ∧ Nonempty ↑(U₀ ⊓ U₁) ∧
      ∃ c : TwoCharts M C F (chartAlg C.hom U₀) (chartAlg C.hom U₁) (chartAlg C.hom (U₀ ⊓ U₁))
        (chartAlgRes C.hom inf_le_left) (chartAlgRes C.hom inf_le_right),
        c.chart₀ = chartι h₀ ∧ c.chart₁ = chartι h₁ ∧
          Nonempty (PointParameter ht c.chart₀ c.chart₁) := by
  have : C.left.IsSeparated := ⟨by rw [← terminal.comp_from C.hom]; infer_instance⟩
  obtain ⟨A, _, _, w, e, t₀, hw, -, he, hdisc, hxw, hzero⟩ := ht.exists_parameterChart
  have hcl := isClosed_singleton_ratPointImage x
  let y : closedPoints C.left := ⟨_, hcl⟩
  have hgen : ∀ U : C.left.Opens, Nonempty U → genericPoint C.left ∈ U := fun U hU =>
    ((genericPoint_spec C.left).mem_open_set_iff U.2).2 (by simpa using hU.elim fun w => ⟨w.1, w.2⟩)
  obtain ⟨U, hU, s, hs, -, hxU⟩ := exists_section_of_finite F {y}
  have hxU' : ratPointImage x ∈ U ⊓ w.left.opensRange :=
    ⟨hxU y (Finset.mem_singleton_self y), hxw⟩
  have : Nonempty ↑(U ⊓ w.left.opensRange) := ⟨⟨_, hxU'⟩⟩
  obtain ⟨U₁, h₁, hle, hx₁, hne₁⟩ := exists_isAffineOpen_le C.hom (U ⊓ w.left.opensRange)
    {ratPointImage x} (Set.finite_singleton _) (fun z hz => Set.mem_singleton_iff.1 hz ▸ hcl)
    (Set.singleton_subset_iff.2 hxU')
  have hfin : {z : closedPoints C.left | z.1 ∉ U₁}.Finite :=
    ((finite_compl_of_nonempty C.hom U₁ ⟨_, hgen U₁ hne₁⟩).preimage
      Subtype.val_injective.injOn).subset fun z hz => ⟨trivial, hz⟩
  obtain ⟨W, hW, s', hs', hneW, hSW⟩ := exists_section_of_finite F hfin.toFinset
  let S : Set C.left := Subtype.val '' {z : closedPoints C.left | z.1 ∉ U₁}
  let W' : C.left.Opens := W ⊓ ⟨{ratPointImage x}ᶜ, hcl.isOpen_compl⟩
  have hSW' : S ⊆ W' := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨hSW z (hfin.mem_toFinset.2 hz), fun h => hz (h ▸ hx₁ rfl)⟩
  have hne : Nonempty W' := by
    refine ⟨⟨genericPoint C.left, hgen W hneW, fun h => ?_⟩⟩
    have := CurveBridge.isDiscreteValuationRing_stalk C.hom hcl
    rw [← Set.mem_singleton_iff.1 h] at this
    exact IsDiscreteValuationRing.not_isField (C.left.presheaf.stalk (genericPoint C.left))
      (Field.toIsField C.left.functionField)
  obtain ⟨U₀, h₀, hle₀, hS₀, hne₀⟩ := exists_isAffineOpen_le C.hom W' S (hfin.image _)
    (by rintro _ ⟨z, -, rfl⟩; exact z.2) hSW'
  have hcov : U₀ ⊔ U₁ = ⊤ := top_le_iff.1 fun z _ => by
    rcases eq_genericPoint_or_isClosed C.hom z with rfl | hz
    · exact Or.inl (hgen U₀ hne₀)
    · by_cases h : z ∈ U₁
      · exact Or.inr h
      · exact Or.inl (hS₀ ⟨⟨z, hz⟩, h, rfl⟩)
  obtain ⟨c, hc₀, hc₁⟩ := exists_twoCharts_of_sections h₀ h₁ (h₀.inf h₁) hcov
    (s₀ := chartRes (hle₀.trans inf_le_left) ≫ s') (s₁ := chartRes (hle.trans inf_le_left) ≫ s)
    (by rw [Category.assoc, hs', chartRes_chartι hW h₀])
    (by rw [Category.assoc, hs, chartRes_chartι hU h₁])
  refine ⟨U₀, U₁, h₀, h₁, hcov, h₀.inf h₁, ⟨⟨_, hgen U₀ hne₀, hgen U₁ hne₁⟩⟩, c, hc₀, hc₁, ?_⟩
  rw [hc₀, hc₁]
  have hr : Set.range (chartι h₁).left ⊆ Set.range w.left :=
    h₁.range_fromSpec.le.trans (hle.trans inf_le_right)
  have hd : Set.range (discMap ht).left ⊆ Set.range (chartι h₁).left := by
    obtain ⟨d, hd⟩ := ht.exists_disc_lift (hx₁ rfl)
    rintro _ ⟨z, rfl⟩
    rw [← hd]
    exact h₁.range_fromSpec.ge (d.left z).2
  let R₁ := chartAlg C.hom U₁
  let c₁ : (Spec (.of R₁)).asOver (Spec (.of k)) ⟶ C := chartι h₁
  have : IsOpenImmersion c₁.left := h₁.isOpenImmersion_fromSpec
  obtain ⟨ρ, hρ⟩ := exists_algHom_comp_eq (T := R₁) w c₁ hr
  obtain ⟨ε, hε⟩ := exists_algHom_comp_eq (T := PowerSeries k) c₁ (discMap ht) hd
  have hερ : ε.comp ρ = e := by
    have : Mono w := Over.mono_of_mono_left w
    refine algHomEquivSpec.injective ((cancel_mono w).1 ?_)
    rw [algHomEquivSpec_comp, Category.assoc, hρ, hε, hdisc]
  exact ⟨{
    parameter := ρ t₀
    expansion := ε
    expansion_parameter := (DFunLike.congr_fun hερ t₀).trans he
    discMap_eq := hε.symm
    ne_point := fun p hp => by
      have : (chartι h₀).left p ∈ U₀ := h₀.range_fromSpec.le ⟨p, rfl⟩
      exact (hle₀ this).2 hp
    eq_point_iff := fun p => by
      show c₁.left p = _ ↔ _
      rw [← hρ]
      exact hzero _ }⟩

end BunUnipotent

end
