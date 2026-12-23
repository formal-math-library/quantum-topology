/-
The renormalised invariant computed from any gluing that reads the graph.
-/
import Canon.Lemmas.RibbonGraph.InManifold
import Canon.Lyubashenko.RenormalizedInvariant.Proofs

/-!
# The renormalised invariant of a reading

Whenever surgery on a framed link in space gives a model of a manifold and carries a graph in
space beside the link onto a drawing of a graph there, the renormalised invariant of the latter
graph is the normalised value of the graph in space with the link red.

## Main results

* `Lyubashenko.eq_redValue_of_reading`.
-/

open CategoryTheory MonoidalCategory Set
open Canon TensorCat Lyubashenko.Contraction Lyubashenko.Bichrome
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace Lyubashenko

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [BraidedCategory C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
  {m : F ⊗ F ⟶ F} {ε : F ⟶ 𝟙_ C} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- **The value of a reading.**  Let a graph `T` with a projective colour in a closed manifold `M`
be drawn by `Q` and let `e` be a model of `M`.  For every value `z` of `T` and all but finitely
many red colours `ρ`: if surgery on a framed link `L` gives the model and carries an admissible
graph `G` beside the link onto the drawn graph there, then `z` is the normalised value of `G`
with `L` in the colour `ρ`. -/
theorem eq_redValue_of_reading (hC : IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C))
    (hθ : IsRibbon θ) (hu : IsDistinguishedInvertible (𝟙_ C)) (hF : IsDualCoend (𝟭 C) F i)
    (hm : IsDualCoendMul (𝟭 C) hF m) (hε : IsCoendCounit (𝟭 C) F i ε) {θF : F ≅ F}
    (hθF : ∀ X : C, i X ≫ θF.hom = ((θ.hom.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X)
    (hΛ : Λ ≠ 0) (hΛi : IsTwoSidedIntegral m ε Λ) {dp dm : k}
    (hdp : Λ ≫ θF.hom ≫ ε = dp • 𝟙 (𝟙_ C)) (hdm : Λ ≫ θF.inv ≫ ε = dm • 𝟙 (𝟙_ C))
    (hd : dp * dm ≠ 0) {D : k} (hD : D ^ 2 = dp * dm)
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t) [T2Space M] [CompactSpace M]
    [ConnectedSpace M] (T : RibbonGraphB.InManifold C o)
    (hT : ∃ e ∈ T.strands, Projective e.2.2.2) (X : Canon.ClosedOrientedManifold 3)
    (e : X.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M)
    (he : Canon.IsOrientationPreserving X.orientation o.toOther e)
    (Q : RibbonGraphB.InManifold.Drawing C o) (hQ : Q.graph = T) (RQ : Q.diagram.Realisation)
    {V : C} {z : k} (hz : IsRenormalizedValueAt k θ hF Λ t D (D / dm) T V z) :
    letI := toOtherRibbonCategory θ hθ
    ∃ S : Set C, S.Finite ∧ ∀ ρ ∉ S, ∀ (L : Canon.SpatialFramedLink)
        (τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
        (ψ : Canon.SphereThree → X.carrier) (σ : Fin L.numComponents → ℝ × ℂ → X.carrier)
        (G : Canon.Skein.RibbonLevel.ClosedGraph C)
        (hd : Disjoint L.toFramedLink.image G.1.image),
      L.toLink.HasTubeFramings τ L.framingNumber →
      L.toLink.IsSurgeryGluing X.orientation τ ψ σ →
      Canon.EmbeddedRibbonGraph.IsCarriedBy (ψ ∘ Canon.toSphereThree) G.1
        (RQ.embedded Q.diagram.colourLabelling (Q.isEmbeddingOn_comp e.symm) Q.support_subset_nhd
          Q.diagram.not_isFree_empty).1 →
      IsAdmissibleGraph (fun W => W = ρ) (isProjective C) G →
      z = (D ^ (L.numComponents + 1))⁻¹ * (dm / D) ^ ((L.sigmaPos : ℤ) - L.sigmaNeg) *
        graphValue (toRightCoendLeg i) Λ (fun W => W = ρ) (fun P f => t P f)
          (Canon.RibbonValue.redLoops ρ G L hd) := by
  let _ := toOtherRibbonCategory θ hθ
  have : Nonempty M := inferInstance
  obtain ⟨a, ha, hP⟩ := hT
  obtain ⟨n, Lk, Tb, φ, D₀, κ, h⟩ := CGP.exists_isSurgeryPresentation T
  obtain ⟨r, hr, hcol⟩ := exists_ribbon_of_mem_strands h ha
  obtain ⟨x, hx⟩ := exists_isCutValueAt k hθ hF Λ t h.2.1 (fun j => (h.2.2.1 j).1) hr
    (show isProjective C (D₀.colouring.ribbon r) from hcol.symm ▸ hP)
    ⟨hΛ, m, ε, hm, hε, hΛi⟩ ht
  rw [hcol] at hx
  have hrefl : IsPairDiffeomorphism (Diffeomorph.refl (𝓡 3) M ∞) T T := by
    refine ⟨Manifold.Orientation.Preserves.id o, RibbonGraphB.InManifold.carries_iff.2 ⟨?_, ?_⟩⟩
    · refine (Eq.trans (image_congr fun p _ => ?_) (image_id T.strands)).symm
      simp only [Diffeomorph.coe_refl, mfderiv_id]
      rfl
    · exact (image_id T.coupons).symm
  have hz' := ((renormalized_invariant_proved hC h1 hθ hu).2 hF hm hε hθF hΛ hΛi hdp hdm hd hD ht
    T ⟨a, ha, hP⟩).2 M o T _ hrefl V _ z _ hz
    ⟨⟨dp, dm, ⟨ε, θF, hε, hθF, hdp, hdm, left_ne_zero_of_mul hd, right_ne_zero_of_mul hd⟩, hD,
      rfl⟩, n, Lk, Tb, φ, D₀, κ, x, h, hx, rfl⟩
  refine ⟨insert a.2.2.2 (range D₀.colouring.ribbon), (finite_range _).insert _,
    fun ρ hρ L τ ψ σ G hd' hτ hg hc hA => ?_⟩
  simp only [mem_insert_iff, mem_range, not_or, not_exists] at hρ
  obtain ⟨R⟩ := h.rest.exists_realisation
  obtain ⟨τ₀, σ₀, hτ₀, hg₀⟩ := h.exists_gluing_copy he
  have hc₀ : Canon.EmbeddedRibbonGraph.IsCarriedBy ((e.symm ∘ φ) ∘ Canon.toSphereThree)
      (restGraph h R).1 (RQ.embedded Q.diagram.colourLabelling (Q.isEmbeddingOn_comp e.symm)
        Q.support_subset_nhd Q.diagram.not_isFree_empty).1 :=
    h.isCarriedBy_embedded R Q hQ RQ e h.rest.colourLabelling Q.diagram.colourLabelling id
      (fun _ => rfl) (fun _ => rfl) fun c c' hl hb => Q.diagram.colourLabelling_lab_eq h.rest hl hb
  rw [hz', normalisation_eq h, cutValue_eq_graphValue hC h1 hθ hu hF hm hε hΛi ht h R ha hP hx
    hρ.1 fun r _ => hρ.2 r]
  exact ((redLaws_of_unimodular hC h1 hθ hu hF hm hε hθF hΛi hdp hdm hd ht
    (red := fun W => W = ρ) (ρ := ρ) rfl).normalised_eq_of_gluings hτ hg hτ₀ hg₀ hA hd'
      (disjoint_framedLink_restGraph h R) hc hc₀ ((sq D).symm.trans hD)).symm

end Lyubashenko

end
