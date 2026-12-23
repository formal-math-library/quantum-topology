/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.CentralCocharacter
import Canon.Lemmas.LanglandsStatement.Satake.CellAttractor
import Canon.Lemmas.LanglandsStatement.Satake.CellWindow
import Canon.Lemmas.LanglandsStatement.Satake.IntersectionCohomologyInvariant
import Canon.Lemmas.SatakeTheory.ConvolutionNotions.ClosedIntermediate
import Canon.Lemmas.SatakeTheory.ConvolutionNotions.PointConvolution
import Canon.Lemmas.SatakeCategory.PushforwardIntermediate

/-!
# Convolution with a central intersection cohomology module

A cocharacter `c` orthogonal to the roots is central on arcs, so `t^c` translates the orbit of `μ`
to that of `c + μ`, and `IC_c ⋆ IC_μ = IC_{c + μ}`, in degree zero. For a torus this is the
convolution of any two intersection cohomology modules.

## Main results

* `SatakeTheory.image_loopTranslation_schubertCell`
* `SatakeTheory.nonempty_iso_loopPointModule`: `IC_c` is the delta module at `t^c`.
* `SatakeTheory.exists_convolution_central_iso`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry DerivedCategory ClassicalLanglands
  LanglandsStatement LanglandsSatake Topology
open AlgebraicGeometry (LoopGroup ArcGroup JetAlgebra)

namespace SatakeTheory

attribute [local instance] MatrixRealisation.smooth_latticeAmbient zariskiTopologyPoints
  LanglandsSatake.smooth_rationalPoint

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H) {P : HopfAlgebra.BorelTorus k H X}
  {ρ : MatrixRealisation k H} {N : ℕ} {c μ : X →+ ℤ}
  (hc : ∀ α ∈ P.positiveRoots, c α = 0) (hb : ρ.IsBounded N (P.loopPoint c))

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
include hc hb in
/-- The inverse of a central translation is one. -/
theorem central_neg :
    (∀ α ∈ P.positiveRoots, (-c) α = 0) ∧ ρ.IsBounded N (P.loopPoint (-c)) := by
  refine ⟨fun α hα => by rw [AddMonoidHom.neg_apply, hc α hα, neg_zero], ?_⟩
  rw [P.loopPoint_neg]
  exact isBounded_inv ρ hb

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- A central translation of a closed point of a window. -/
theorem loopTranslation_loopClosedPoint {a : ℕ} {h : LoopGroup k H k} (hh : ρ.IsBounded a h) :
    (loopTranslation ρ a hb).left (ρ.loopClosedPoint a h) =
      ρ.loopClosedPoint (a + N) (P.loopPoint c * h) :=
  congrArg (fun p : baseOver k k ⟶ _ => p.left (IsLocalRing.closedPoint k))
    (loopPoint_loopTranslation ρ a hb hh)

include hG hc hb

/-- **Arcs pass a central translation.** -/
theorem exists_loopPoint_mul_arc (η : ArcGroup k H k) :
    ∃ η' : ArcGroup k H k, P.loopPoint c * ArcGroup.toLoopGroup k H k η =
      ArcGroup.toLoopGroup k H k η' * P.loopPoint c := by
  obtain ⟨hc', hb'⟩ := central_neg hc hb
  have h := subsingleton_closure_arcOrbit hG P ρ hc' hb'
  obtain ⟨η', hη'⟩ := loopQuotientPoint_ground_eq_iff.1
    (h (subset_closure ⟨η⁻¹, rfl⟩) (grassmannianPoint_mem_closure_arcOrbit P (-c)))
  refine ⟨η', ?_⟩
  rw [hη', P.loopPoint_neg, map_inv]
  group

/-- **A central translation adds to the orbit.** -/
theorem loopPoint_mul_mem_arcOrbit {h : LoopGroup k H k}
    (hh : loopQuotientPoint k H (CommAlgCat.of k k) h ∈ P.arcOrbit μ) :
    loopQuotientPoint k H (CommAlgCat.of k k) (P.loopPoint c * h) ∈ P.arcOrbit (c + μ) := by
  obtain ⟨η, hη⟩ := hh
  obtain ⟨η', hη'⟩ := exists_loopPoint_mul_arc hG hc hb η
  obtain ⟨θ, hθ⟩ := loopQuotientPoint_ground_eq_iff.1 hη
  have e : ArcGroup.toLoopGroup k H k η' * P.loopPoint (c + μ) =
      P.loopPoint c * (ArcGroup.toLoopGroup k H k η * P.loopPoint μ) := by
    rw [P.loopPoint_add, ← mul_assoc, ← hη', mul_assoc]
  refine ⟨η', loopQuotientPoint_ground_eq_iff.2 ⟨θ, ?_⟩⟩
  rw [hθ, e]
  group

/-- **A central translation carries the cell of `μ` to that of `c + μ`.** -/
theorem image_loopTranslation_schubertCell {a : ℕ} (hμ : P.IsDominant μ)
    (hbμ : ρ.IsBounded a (P.loopPoint μ)) :
    (loopTranslation ρ a hb).left '' ρ.schubertCell P a μ = ρ.schubertCell P (a + N) (c + μ) := by
  have hdom : P.IsDominant (c + μ) := fun α hα => by
    rw [AddMonoidHom.add_apply, hc α hα, zero_add]
    exact hμ α hα
  have := isClosedImmersion_loopTranslation ρ a hb
  have := jacobsonSpace_latticeAmbient ρ (N := a + N)
  have hτ := (loopTranslation ρ a hb).left.isClosedEmbedding
  have hA := (ρ.isLocallyClosed_schubertCell P (N := a) μ).image hτ.isInducing
    hτ.isClosed_range.isLocallyClosed
  have hB := ρ.isLocallyClosed_schubertCell P (N := a + N) (c + μ)
  refine subset_antisymm (hA.subset_of_closedPoints hB ?_) (hB.subset_of_closedPoints hA ?_)
  · rintro _ ⟨⟨y, hy, rfl⟩, hyc⟩
    have hyc' : IsClosed {y} := by
      rw [← hτ.injective.preimage_image {y}, Set.image_singleton]
      exact (mem_closedPoints_iff.1 hyc).preimage hτ.continuous
    obtain ⟨h, ⟨hh, hhμ⟩, rfl⟩ := (ρ.schubertCell_inter_closedPoints hG P hμ).subset ⟨hy, hyc'⟩
    refine ((ρ.schubertCell_inter_closedPoints hG P hdom).superset ⟨P.loopPoint c * h,
      ⟨?_, loopPoint_mul_mem_arcOrbit hG hc hb hhμ⟩, ?_⟩).1
    · exact Nat.add_comm N a ▸ isBounded_mul ρ hb hh
    · exact (loopTranslation_loopClosedPoint hb hh).symm
  · intro x hx
    obtain ⟨h, ⟨hh, hhμ⟩, rfl⟩ := (ρ.schubertCell_inter_closedPoints hG P hdom).subset hx
    obtain ⟨hc', hb'⟩ := central_neg hc hb
    have hh' := loopPoint_mul_mem_arcOrbit hG hc' hb' hhμ
    rw [neg_add_cancel_left] at hh'
    obtain ⟨η, hη⟩ := id hh'
    obtain ⟨θ, hθ⟩ := loopQuotientPoint_ground_eq_iff.1 hη
    have hha : ρ.IsBounded a (P.loopPoint (-c) * h) := by
      have := hbμ.arc_mul_mul_arc η θ
      rwa [hθ, mul_inv_cancel_left] at this
    refine ⟨_, ((ρ.schubertCell_inter_closedPoints hG P hμ).superset ⟨_, ⟨hha, hh'⟩, rfl⟩).1, ?_⟩
    rw [loopTranslation_loopClosedPoint hb hha, P.loopPoint_neg, mul_inv_cancel_left]

/-- **A central translation carries `IC_μ` to `IC_{c + μ}`.** -/
theorem isIntersectionCohomology_loopTranslation {a : ℕ} (hμ : P.IsDominant μ)
    {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))}
    (hB : ρ.IsIntersectionCohomology P a μ B) : ρ.IsIntersectionCohomology P (a + N) (c + μ)
      ((pushforwardDModule (loopTranslation ρ a hb)).obj B) := by
  have := isClosedImmersion_loopTranslation ρ a hb
  refine ⟨?_, ?_⟩
  · rw [P.loopPoint_add, Nat.add_comm a N]
    exact isBounded_mul ρ hb hB.1
  · rw [← image_loopTranslation_schubertCell hG hc hb hμ hB.1]
    exact hB.2.pushforwardDModule _ (ρ.isLocallyClosed_schubertCell P μ)

/-- The cell of a central cocharacter is a point. -/
theorem schubertCell_central : ρ.schubertCell P N c = {ρ.loopClosedPoint N (P.loopPoint c)} := by
  have hdom := (isDominant_neg_of_orthogonal P hc).1
  have hpts := ρ.schubertCell_inter_closedPoints hG P (N := N) hdom
  have := jacobsonSpace_latticeAmbient ρ (N := N)
  have hmem := grassmannianPoint_mem_closure_arcOrbit P c
  refine subset_antisymm ((ρ.isLocallyClosed_schubertCell P c).subset_of_closedPoints
    (ρ.isClosed_loopClosedPoint _).isLocallyClosed fun x hx => ?_) (Set.singleton_subset_iff.2
      (hpts.superset ⟨_, ⟨hb, 1, by simp⟩, rfl⟩).1)
  obtain ⟨h, ⟨hh, hhc⟩, rfl⟩ := hpts.subset hx
  exact (ρ.loopClosedPoint_eq_iff_class hG P hh hb).2
    (subsingleton_closure_arcOrbit hG P ρ hc hb (subset_closure hhc) hmem)

/-- **`IC_c` is the delta module at `t^c`**, `c` central. -/
theorem nonempty_iso_loopPointModule
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hA : ρ.IsIntersectionCohomology P N c A) :
    Nonempty (A ≅ loopPointModule ρ N (P.loopPoint c)) := by
  have := isClosedImmersion_loopPoint ρ N (P.loopPoint c)
  have : IrreducibleSpace (baseOver k k).left :=
    inferInstanceAs (IrreducibleSpace (PrimeSpectrum k))
  have h := hA.2
  rw [schubertCell_central hG hc hb, show {ρ.loopClosedPoint N (P.loopPoint c)} =
    Set.range (ρ.loopPoint (K := k) N (P.loopPoint c)).left from
      (Set.range_eq_singleton_iff.2 fun x => congrArg _ (Subsingleton.elim (α := PrimeSpectrum k)
        x _)).symm] at h
  exact h.nonempty_iso_pushforwardDModule _

/-- **Convolution with a central intersection cohomology module**: `IC_c ⋆ IC_μ = IC_{c + μ}`, in
degree zero. -/
theorem exists_convolution_central_iso {a : ℕ} (hμ : P.IsDominant μ)
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (a + N) k))}
    (hA : ρ.IsIntersectionCohomology P (a + N) c A)
    {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))}
    (hB : ρ.IsIntersectionCohomology P a μ B) :
    letI := HasDerivedCategory.standard
      (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (a + N) k)))
    ∃ C, ρ.IsIntersectionCohomology P (a + N) (c + μ) C ∧
      Nonempty (((convolution ρ a (a + N)).obj A).obj B ≅ (singleFunctor _ 0).obj C) := by
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (a + N) k)))
  obtain ⟨e⟩ := nonempty_iso_loopPointModule hG hc hA.1 hA
  obtain ⟨f⟩ := nonempty_convolution_loopPointModule_iso hG P ρ a hb hB.2.1
    (hB.isInvariantAlong hG P ρ hμ)
  exact ⟨_, isIntersectionCohomology_loopTranslation hG hc hb hμ hB,
    ⟨((convolution ρ a (a + N)).mapIso e).app B ≪≫ f⟩⟩

end SatakeTheory

end
