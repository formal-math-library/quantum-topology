import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.RelativeLifting
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.VersalPoints

/-!
# Frames on discs lift along thickenings

A thickening of algebras gives one of their power series.  As sections of torsors under a smooth
group lift along thickenings, so do frames of bundles on the disc at a point of a curve.

## Main results

* `SatakeTheory.HeckeSlices.exists_position_comp_eq`: points of a curve lift along thickenings.
* `SatakeTheory.HeckeSlices.DiscFrame.exists_lift`: frames lift along thickenings.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor HopfAlgebra ClassicalLanglands.CurveBridge
open ClassicalLanglands LanglandsStatement LanglandsStatement.PuncturedDiscData DerivedGeometry
open SatakeTheory.OneLabel SatakeTheory.CoarseFunctor

namespace DerivedGeometry.IsThickening

variable {k : Type u} [CommRing k] {S S₀ : CommAlgCat.{u} k} {f : S ⟶ S₀} (hf : IsThickening f)

include hf

theorem isNilpotent_ker : IsNilpotent (RingHom.ker f.hom) :=
  ⟨2, (pow_two _).trans (le_bot_iff.1 (Ideal.mul_le.2 fun a ha b hb => hf.2 a b ha hb))⟩

/-- Power series over a thickening. -/
theorem powerSeries : IsThickening (CommAlgCat.ofHom (PowerSeries.mapAlgHom f.hom)) := by
  refine ⟨PowerSeries.map_surjective f.hom.toRingHom hf.1, fun a b ha hb => PowerSeries.ext
    fun n => ?_⟩
  rw [PowerSeries.coeff_mul, map_zero]
  exact Finset.sum_eq_zero fun i _ => hf.2 _ _
    ((PowerSeries.coeff_map f.hom.toRingHom _ a).symm.trans (congrArg _ ha))
    ((PowerSeries.coeff_map f.hom.toRingHom _ b).symm.trans (congrArg _ hb))

end DerivedGeometry.IsThickening

namespace SatakeTheory.HeckeSlices

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  {S S₀ : CommAlgCat.{u} k} {f : S ⟶ S₀} (hf : IsThickening f)

include hf

/-- **Sections of torsors lift along thickenings.** -/
theorem exists_section_comp_eq (P : SchemeTorsor (hopfGroup k H) (specOver S))
    (s₀ : specOver S₀ ⟶ P.tot) (hs₀ : s₀ ≫ P.proj = algHomEquivSpec f.hom) :
    ∃ s : specOver S ⟶ P.tot, s ≫ P.proj = 𝟙 _ ∧ algHomEquivSpec f.hom ≫ s = s₀ := by
  obtain ⟨T, _, _, _, _, ρ, hρ, e, he⟩ := SchemeTorsor.exists_isModel (k := k) (H := H) (S := S) P
  have := he.isTorsor.smooth
  obtain ⟨φ₀, hφ₀⟩ := algHomEquivSpec.surjective (s₀ ≫ e.hom)
  have hφ : φ₀.comp (IsScalarTower.toAlgHom k S T) = f.hom := algHomEquivSpec.injective
    ((algHomEquivSpec_comp _ _).trans (by rw [hφ₀, ← he.inv_proj]; simpa using hs₀))
  let := f.hom.toAlgebra
  let ψ₀ : T →ₐ[S] S₀ := { φ₀ with commutes' := AlgHom.congr_fun hφ }
  have hker : IsNilpotent (RingHom.ker (Algebra.ofId S S₀ : S →+* S₀)) := hf.isNilpotent_ker
  let φ := Algebra.FormallySmooth.liftOfSurjective ψ₀ (Algebra.ofId S S₀) hf.1 hker
  have h1 : f.hom.comp (φ.restrictScalars k) = φ₀ := AlgHom.ext fun x =>
    Algebra.FormallySmooth.liftOfSurjective_apply ψ₀ (Algebra.ofId S S₀) hf.1 hker x
  refine ⟨algHomEquivSpec (φ.restrictScalars k) ≫ e.inv, ?_, ?_⟩
  · rw [Category.assoc, he.inv_proj, ← algHomEquivSpec_id]
    exact (algHomEquivSpec_comp _ _).symm.trans (congrArg algHomEquivSpec (AlgHom.ext φ.commutes))
  · rw [← Category.assoc]
    refine (congrArg (· ≫ e.inv) ((algHomEquivSpec_comp _ _).symm.trans
      ((congrArg algHomEquivSpec h1).trans hφ₀))).trans ?_
    simp

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {V : X.left.Opens} {s : Γ(X.left, V)} {hV : IsAffineOpen V} {hs : IsCoordinate X.hom s}

omit [IsAlgClosed k] in
/-- **Points of a curve lift along thickenings.** -/
theorem exists_position_comp_eq (hV : IsAffineOpen V) {q₀ : specOver S₀ ⟶ X}
    (hq₀ : ⊤ ≤ q₀.left ⁻¹ᵁ V) : ∃ q : specOver S ⟶ X, ⊤ ≤ q.left ⁻¹ᵁ V ∧
      algHomEquivSpec f.hom ≫ q = q₀ := by
  let _ : Algebra k Γ(X.left, V) := (constants X.hom V).toAlgebra
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 _
  have : Algebra.Smooth k Γ(X.left, V) := smooth_constants X.hom hV
  let φ₀ : Γ(X.left, V) →ₐ[k] S₀ :=
    { curveValue q₀ hq₀ with commutes' := curveValue_constants _ hq₀ }
  let φ := Algebra.FormallySmooth.liftOfSurjective φ₀ f.hom hf.1 hf.isNilpotent_ker
  obtain ⟨q, hq, h⟩ := exists_curveValue_eq (X := X) (K := S) hV φ.toRingHom φ.comp_algebraMap
  refine ⟨q, hq, eq_of_curveValue hV (top_le_preimage_comp hq _) hq₀ fun a => ?_⟩
  exact (map_curveValue rfl hq _ a).symm.trans ((congrArg f.hom (h a)).trans
    (Algebra.FormallySmooth.liftOfSurjective_apply φ₀ f.hom hf.1 hf.isNilpotent_ker a))

/-- **Frames lift along thickenings.** -/
theorem DiscFrame.exists_lift {q : specOver S ⟶ X} (hq : ⊤ ≤ q.left ⁻¹ᵁ V)
    {q₀ : specOver S₀ ⟶ X} {hq₀ : ⊤ ≤ q₀.left ⁻¹ᵁ V} (h : algHomEquivSpec f.hom ≫ q = q₀)
    {E : SchemeTorsor (hopfGroup k H) (X ⊗ specOver S)}
    {E₀ : SchemeTorsor (hopfGroup k H) (X ⊗ specOver S₀)}
    (e : MapOver (X ◁ algHomEquivSpec f.hom) E₀ E) (τ₀ : DiscFrame hV hs hq₀ E₀) :
    ∃ τ : DiscFrame hV hs hq E, τ₀.hom ≫ e.hom = discOverMap f ≫ τ.hom := by
  have h1 : (τ₀.hom ≫ e.hom) ≫ E.proj = discOverMap f ≫ seriesDisc hV hs hq := by
    rw [← seriesDisc_comp hV hs hq hq₀ f h, Category.assoc, e.isPullback.w, ← Category.assoc,
      τ₀.hom_proj]
  obtain ⟨t, ht, ht'⟩ : ∃ t : discOver k S ⟶ (E.pullback (seriesDisc hV hs hq)).tot,
      t ≫ (E.pullback (seriesDisc hV hs hq)).proj = 𝟙 _ ∧
        discOverMap f ≫ t = (E.isPullback_pullbackFst _).lift _ _ h1 :=
    exists_section_comp_eq hf.powerSeries (E.pullback (seriesDisc hV hs hq)) _
      (IsPullback.lift_snd _ _ _ _)
  refine ⟨⟨t ≫ E.pullbackFst _, ?_⟩, ?_⟩
  · rw [Category.assoc, (E.isPullback_pullbackFst _).w, ← Category.assoc, ht, Category.id_comp]
  · rw [← Category.assoc, ht', IsPullback.lift_fst]

end SatakeTheory.HeckeSlices

end
