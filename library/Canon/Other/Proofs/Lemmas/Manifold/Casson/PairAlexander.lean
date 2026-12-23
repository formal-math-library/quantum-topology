import Canon.Other.Proofs.Lemmas.Knot.DiagramLinkingMatrix
import Canon.Other.Proofs.Lemmas.Knot.ProjectionPlanar
import Canon.Other.Proofs.Lemmas.Knot.TameComplement
import Canon.Other.Proofs.Lemmas.KnotPolynomial.AlexanderTransport
import Canon.Other.Proofs.Lemmas.KnotPolynomial.SurgeredDiagram.Module
import Canon.Other.Proofs.Lemmas.KnotPolynomial.SurgeredDiagram.Normalization
import Canon.Other.Proofs.Lemmas.Manifold.Casson.ComplementGroup

/-!
# The Alexander polynomial of a pair presentation from a diagram

For a diagram without free circles of the link of a pair presentation, the determinant of the
surgered matrix of the diagram is, up to a unit, the normalised Alexander polynomial of the knot.

## Main results

* `Canon.IsPairPresentation.associated_det_surgeredMatrix`
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff LaurentPolynomial
open LaurentPolynomial (invert)

namespace Canon

namespace IsPairPresentation

variable {M : OrientedHomologySphere} {K : Set M.carrier} {L : Link} {k₀ : Fin L.numComponents}
  {f : Fin L.numComponents → ℤ}

/-- The complement of a presented knot is path connected. -/
theorem isPathConnected_compl (h : IsPairPresentation M K L k₀ f) : IsPathConnected Kᶜ := by
  obtain ⟨t, ht⟩ := h.exists_isSeifertFramedTube
  obtain ⟨ht, -⟩ := ht
  have := M.isIntegralHomologySphere.isClosedManifold.t2Space
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M.carrier
  have := M.isIntegralHomologySphere.connectedSpace
  set τ' : SolidTorus → M.carrier := fun p => t (p.1, p.2)
  have htube : IsTube τ' := ⟨t, ht.isOpenEmbedding, fun _ => rfl⟩
  obtain rfl : K = tubeCore τ' := ht.tubeCore_eq.symm
  exact htube.isPathConnected_compl_tubeCore

variable {D : LinkDiagram} {b : D.Component → Fin D.numCrossings × Bool}
  {κ : D.Component ≃ Fin L.numComponents}

/-- The determinant of the surgered matrix of a diagram of a pair presentation is associated to
the normalised Alexander polynomial of the knot. -/
theorem associated_det_surgeredMatrix (h : IsPairPresentation M K L k₀ f) (V : D.Visits L)
    (hfree : D.numFreeCircles = 0) (hκ : ∀ v, κ (D.componentAt v) = (V.strand v).1)
    (hb : ∀ v, D.componentAt (b (D.componentAt v)) = D.componentAt v) {Δ : ℤ[T;T⁻¹]}
    (hΔ : IsNormalizedAlexanderPolynomialIn M.carrier K Δ) :
    Associated (D.surgeredMatrix (κ.symm k₀) (f ∘ κ) b {κ.symm k₀}).det Δ := by
  set K₀ := κ.symm k₀
  set d := (D.surgeredMatrix K₀ (f ∘ κ) b {K₀}).det
  obtain ⟨v, hv⟩ : ∃ v, D.componentAt v = K₀ := by
    rcases K₀ with c | c
    · exact D.exists_componentAt_eq c
    · exact (hfree ▸ c).elim0
  have hbK : D.componentAt (b K₀) = K₀ := by rw [← hv, hb]
  have hD : D.IsPlanar := V.isProjectionOf.isPlanar
  have hlk : ∀ i j, i ≠ j → D.doubledLinkingMatrix i j = 0 := fun i j hij => by
    rw [V.doubledLinkingMatrix_eq κ hκ, mul_eq_zero]
    exact Or.inr ((dif_neg (κ.injective.ne hij)).trans (h.linking _ _ (κ.injective.ne hij)))
  have hf : ∀ v, D.componentAt v ≠ K₀ → IsUnit ((f ∘ κ) (D.componentAt v)) := fun v hv =>
    h.unit _ fun e => hv (κ.eq_symm_apply.2 e)
  obtain ⟨x, g, hG⟩ := h.exists_isSurgeredGroup V hfree (v₀ := v)
    (by rw [show V.comp v = (V.strand v).1 from rfl, ← hκ, hv, Equiv.apply_symm_apply]) (f ∘ κ)
    fun w => by rw [Function.comp_apply, hκ]
  rw [hv] at hG
  obtain ⟨φ, hφ, -⟩ := LinkDiagram.IsSurgeredGroup.exists_degree hD hlk hG hf hbK
  have hd := LinkDiagram.IsSurgeredGroup.fittingIdeal_alexanderModule hD hlk hG hf hb hbK
  set t₀ := g ((b K₀).1, D.outSlot (b K₀).1 (b K₀).2)
  have ht₀ : φ t₀ = Multiplicative.ofAdd 1 := by
    rw [hφ, LinkDiagram.edgeStart_outSlot, LinkDiagram.knotDegree, if_pos hbK]
  obtain ⟨⟨x', t, ht, hord⟩, hsym, -⟩ := hΔ
  have : PathConnectedSpace {y // y ∉ K} :=
    isPathConnected_iff_pathConnectedSpace.1 h.isPathConnected_compl
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath x' x)
  have ht' : Subgroup.zpowers (Abelianization.of (e t)) = ⊤ :=
    (Subgroup.eq_top_iff' _).2 fun a => by
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective _ a
      obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1
        (ht ▸ Subgroup.mem_top (Abelianization.of (e.symm y)) :
          Abelianization.of (e.symm y) ∈ Subgroup.zpowers (Abelianization.of t))
      refine ⟨i, ?_⟩
      have h' := congrArg (Abelianization.map e.toMonoidHom) hi
      rw [map_zpow, Abelianization.map_of, Abelianization.map_of] at h'
      show Abelianization.of (e t) ^ i = Abelianization.of y
      simpa using h'
  have hiso : ∀ {t' : FundamentalGroup ↥Kᶜ x}, Abelianization.of (e t) = Abelianization.of t' →
      fittingIdeal ℤ[T;T⁻¹] (AlexanderModule t) = fittingIdeal ℤ[T;T⁻¹] (AlexanderModule t') :=
    fun h' => (AlexanderModule.fittingIdeal_mulEquiv e t).symm.trans (le_antisymm
      (fittingIdeal_le_of_surjective _ (AlexanderModule.equivOfClassEq h').surjective)
      (fittingIdeal_le_of_surjective _ (AlexanderModule.equivOfClassEq h').symm.surjective))
  have key : ∀ {d' : ℤ[T;T⁻¹]},
      fittingIdeal ℤ[T;T⁻¹] (AlexanderModule t) = Ideal.span {d'} → Associated d' Δ := by
    intro d' hd'
    refine Ideal.span_singleton_eq_span_singleton.1 (le_antisymm ?_ (hord.2 d' hd'.le))
    exact hd' ▸ hord.1
  rcases AlexanderModule.abelianization_of_eq_or_eq_inv ht₀ ht' with h' | h'
  · exact key ((hiso h').trans hd)
  · have h'' := (key ((hiso h').trans (AlexanderModule.fittingIdeal_inv_eq_span hd))).map
      (invert (R := ℤ)).toRingHom.toMonoidHom
    have hinv : invert (invert d) = d := by
      conv_lhs => arg 1; rw [← LaurentPolynomial.invert_symm]
      exact invert.apply_symm_apply d
    simpa [d, hinv, hsym] using h''

end IsPairPresentation

end Canon

end
