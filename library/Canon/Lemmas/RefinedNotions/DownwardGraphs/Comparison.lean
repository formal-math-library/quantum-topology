/-
The surgery invariant in the convention of its source, and with upward bands for the colours.
-/
import Canon.Lemmas.RefinedNotions.ColourDegeneration.Projective
import Canon.Lemmas.RefinedNotions.DownwardGraphs.Value

/-!
# The surgery invariant and the directions of the bands

Every value `N(M, T, ω)` of `CGP.IsSurgeryValue` is a value of the invariant of the source on a
graph with the same points, directions and framings.

## Main results

* `RefinedNotions.exists_isDownwardSurgeryValue_iff`: the comparison.
-/

open CategoryTheory Set RibbonGraphB QuantumGroup UnrolledSl2 AlgebraicTopology CGP
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {r : ℕ} [NeZero r]

/-- **The surgery invariant is that of the source.** For every ribbon graph `T` there is a ribbon
graph `S` of the source with the same points, directions and framings such that `N(M, S, ω)` and
`N(M, T, ω)` have the same values for all classes `ω`.  Where `T` has the colour `V`, the colour of
`S` is the module `c V` whose dual is the twist of `V` by the Cartan involution, and `V` itself when
it is projective.  The coupons of `S` are those of `T`, with the twists of their colours. -/
theorem exists_isDownwardSurgeryValue_iff [Nonempty M] (T : InManifold (WeightModuleB r) o) :
    ∃ (c : WeightModuleB r → WeightModuleB r) (S : DownwardGraph (WeightModuleB r) o)
      (ι : C(↥(S.shape.support)ᶜ, ↥(T.support)ᶜ)),
      S.strands = (fun z => ⟨z.1, z.2.1, z.2.2.1, c z.2.2.2⟩) '' T.strands ∧
      (∀ s f, (s, f) ∈ S.coupons → ∃ g, (s, g) ∈ T.coupons ∧
        Nonempty (f ≅ (WeightModuleB.cartan r).mapArrow.obj g)) ∧
      (∀ s g, (s, g) ∈ T.coupons → ∃ f, (s, f) ∈ S.coupons ∧
        Nonempty (f ≅ (WeightModuleB.cartan r).mapArrow.obj g)) ∧
      (∀ V, Nonempty ((WeightModuleB.cartan r).obj V ≅ (c V)ᘁ)) ∧
      (∀ V, Projective V → c V = V) ∧ (∀ y, (ι y : M) = y) ∧
      ∀ (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) (x : ℂ),
        IsDownwardSurgeryValue r S
            (singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι w) x ↔
          CGP.IsSurgeryValue r T w x := by
  obtain ⟨c, hc, ⟨i⟩⟩ := ReversedRibbons.exists_colour (r := r)
  obtain ⟨T', h⟩ :=
    ReversedRibbons.exists_isReversed (ReversedRibbons.isRibbon_twist r) (WeightModuleB.cartan r) i
      T
  obtain ⟨S, rfl⟩ : ∃ S : DownwardGraph (WeightModuleB r) o, S.reversed = T' :=
    ⟨_, DownwardGraph.reversed_ofReversed T'⟩
  have hS : S.shape.support = T.support := S.support_reversed.symm.trans h.support_eq
  have hs : S.strands = (fun z => ⟨z.1, z.2.1, z.2.2.1, c z.2.2.2⟩) '' T.strands := by
    have h1 := congrArg ((fun z : Σ x : M, TangentSpace I x × TangentSpace I x × WeightModuleB r =>
      (⟨z.1, -z.2.1, z.2.2⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × WeightModuleB r)) '' ·)
      h.strands_eq
    simpa only [DownwardGraph.reversed_strands, image_image, neg_neg, Prod.mk.eta, Sigma.eta,
      image_id'] using h1
  let ι : C(↥(S.shape.support)ᶜ, ↥(T.support)ᶜ) :=
    ⟨fun y => ⟨y, fun hy => y.2 (hS.ge hy)⟩, by fun_prop⟩
  let j : C(↥(S.reversed.support)ᶜ, ↥(S.shape.support)ᶜ) :=
    ⟨fun y => ⟨y, fun hy => y.2 (S.support_reversed.ge hy)⟩, by fun_prop⟩
  refine ⟨c, S, ι, hs, fun s f hf => h.exists_mem_coupons hf,
    fun s g hg => h.exists_mem_coupons_reversed hg, fun V => ⟨i V⟩,
    fun V hV => hc V (ColourDegeneration.isSelfDual_of_projective hV), fun _ => rfl,
    fun w x => (isDownwardSurgeryValue_iff_reversed S (ι := j) (fun _ => rfl) _ x).trans ?_⟩
  have h2 := h.isSurgeryValue_iff hc (j := ι.comp j) (fun _ => rfl) (w := w) (x := x)
  rwa [singularCohomologyB.map_comp] at h2

end RefinedNotions
