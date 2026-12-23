import Canon.Other.Proofs.Lemmas.Knot.CompositeExterior.Glue
import Canon.Other.Proofs.Lemmas.Knot.ConnectedSumSurface.Model
import Canon.Other.Proofs.Lemmas.Knot.Exterior.CircleMap
import Canon.Other.Proofs.Lemmas.Knot.Tube.Uniqueness
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.KnotVolume
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Quotient

/-!
# Models for connected sums

By induction along a connected sum of hyperbolic knots, the exterior of a smooth, orientation
preserving, Seifert framed tube about the sum has a model whose copies are exteriors with the
volumes of the summands, since exteriors of sums split into the exteriors of the summands.

## Main results

* `Canon.CompositeExterior.exists_homeomorph_of_tubes`
* `Canon.CompositeExterior.exists_model_of_isConnectedSumList`
-/

noncomputable section

open Function Set Topology

namespace Canon.CompositeExterior

/-- Smooth, orientation preserving, Seifert framed tubes about the knot `K`. -/
def IsFramedTubeOf (K : Knot) (τ : SolidTorus → SphereThree) : Prop :=
  IsOrientationPreservingTube τ ∧ IsSeifertFramed τ ∧ IsSmoothTube τ ∧
    tubeCore τ = K.1.sphereImage

/-- Two framed tubes of one knot have exteriors identified on the boundary torus up to turning
both coordinates round. -/
theorem exists_homeomorph_of_tubes {K : Knot} {τ τ' : SolidTorus → SphereThree} (hτ : IsTube τ)
    (hτ' : IsTube τ') (h : IsFramedTubeOf K τ) (h' : IsFramedTubeOf K τ') :
    ∃ e : knotExterior τ ≃ₜ knotExterior τ',
      (∀ p, e (hτ.exteriorTorusMap p) = hτ'.exteriorTorusMap p) ∨
        ∀ p, e (hτ.exteriorTorusMap p) = hτ'.exteriorTorusMap p⁻¹ := by
  obtain ⟨e, ψ, hψ, he⟩ := exists_homeomorph_knotExterior_eq_of_smooth hτ hτ' h.1 h'.1 h.2.1 h'.2.1
    (h'.2.2.2.trans h.2.2.2.symm) h.2.2.1 h'.2.2.1
  refine ⟨e, ?_⟩
  rcases hψ with rfl | rfl
  · exact Or.inl fun p => (he p).symm
  · exact Or.inr fun p => (he p).symm

/-- Every framed tube about a connected sum of hyperbolic knots has a model with the volumes of
the summands. -/
theorem exists_model_of_isConnectedSumList
    {Ks : List Knot} {K : Knot} (hK : Knot.IsConnectedSumList Ks K) (hne : Ks ≠ [])
    {vol : Knot → ℝ} (hvol : ∀ P ∈ Ks, HasHyperbolicVolume ↥(P.1.sphereImage)ᶜ (vol P))
    {τ : SolidTorus → SphereThree} (hτ : IsTube τ) (hG : IsFramedTubeOf K τ) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (σ : ι → SolidTorus → SphereThree)
      (hσ : ∀ i, IsTube (σ i)) (v : ι → ℝ), Nonempty (Model hτ σ hσ) ∧
        (∀ i, HasHyperbolicVolume ↥(tubeCore (σ i))ᶜ (v i)) ∧ ∑ i, v i = (Ks.map vol).sum ∧
        (2 ≤ Ks.length → Nontrivial ι) := by
  have hsingle : ∀ {L : Knot} {t : SolidTorus → SphereThree} (ht : IsTube t), IsFramedTubeOf L t →
      Nonempty (Model ht (fun _ : Unit => t) fun _ => ht) := fun {L t} ht hL => by
    obtain ⟨h1, h2, -, h3⟩ := hL
    obtain ⟨ψ, hψ⟩ := h1.exists_meridianAngle L h2 h3
    exact Model.nonempty_single ht ψ hψ
  induction Ks generalizing K τ with
  | nil => exact absurd rfl hne
  | cons P Ps ih =>
    cases hK with
    | @cons _ K' _ _ hK' hsum =>
      rcases eq_or_ne Ps [] with rfl | hPs
      · obtain ⟨e⟩ := (Knot.IsConnectedSumList.cons hK' hsum).nonempty_compl_homeomorph_singleton
        refine ⟨Unit, inferInstance, inferInstance, fun _ => τ, fun _ => hτ, fun _ => vol P,
          hsingle hτ hG, fun _ => ?_, by simp, by simp⟩
        exact ((hvol P (by simp)).congr e).congr (Homeomorph.setCongr (by rw [hG.2.2.2]))
      obtain ⟨τ₁, τ₂, τ', hτ₁, hτ₂, hτ', hG₁, hG₂, hG', i₁, i₂, hs⟩ :=
        hsum.exists_exteriorSplitting
      obtain ⟨ι, _, _, σ, hσ, v, ⟨𝔑⟩, hv, hsumv, -⟩ :=
        ih hK' hPs (fun Q hQ => hvol Q (List.mem_cons_of_mem P hQ)) hτ₂ hG₂
      obtain ⟨𝔐⟩ := hsingle hτ₁ hG₁
      obtain ⟨𝔊⟩ := 𝔐.nonempty_glue 𝔑 ⟨i₁, hs.isClosedEmbedding_left.continuous⟩
        ⟨i₂, hs.isClosedEmbedding_right.continuous⟩ hs.isClosedEmbedding_left.injective
        hs.isClosedEmbedding_right.injective hs.range_union_range (fun x y => (hs.eq_iff x y).trans
          ⟨fun ⟨z, _, w, hz, hz', hx, hy⟩ => ⟨z, w, hz, hx, by
            obtain rfl : _ = mirror z := Circle.ext hz'
            exact hy⟩, fun ⟨z, w, hz, hx, hy⟩ => ⟨z, _, w, hz, rfl, hx, hy⟩⟩)
        hs.left_boundaryTorus hs.right_boundaryTorus
      refine ⟨Unit ⊕ ι, inferInstance, inferInstance, Sum.elim (fun _ => τ₁) σ,
        Sum.rec (fun _ => hτ₁) hσ, Sum.elim (fun _ => vol P) v, ?_, ?_, ?_, fun _ => ?_⟩
      · obtain ⟨e, he | he⟩ := exists_homeomorph_of_tubes hτ' hτ hG' hG
        · exact ⟨𝔊.map e he⟩
        · exact ⟨𝔊.flip e he⟩
      · rintro (_ | i)
        · exact (hvol P (by simp)).congr (Homeomorph.setCongr (congrArg compl hG₁.2.2.2.symm))
        · exact hv i
      · simp [Fintype.sum_sum_type, hsumv]
      · exact ⟨.inl (), .inr (Classical.arbitrary ι), Sum.inl_ne_inr⟩

end Canon.CompositeExterior

end
