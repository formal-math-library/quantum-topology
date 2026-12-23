import Canon.Bridge.Proofs.QuantumRep.NullSkeinMap
import Canon.Lemmas.Links3.Proofs.QuantumRep.DoubledSurface
import Canon.Lemmas.Links3.Proofs.QuantumRep.NullSkeins
import Canon.Lemmas.Links3.Proofs.Skein.MappingClassAction
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.FurtherNotions.ColouredCylinder.LinkLift
import Canon.Lemmas.FurtherNotions.ColouredCylinder.Proofs.PuncturedSurface
import Canon.Lemmas.QuantumRep.RadicalIdeal
import Canon.Lemmas.QuantumRep.RepTransport
import Canon.Lemmas.Skein.BallExistence
import Canon.Lemmas.Skein.StackIsotopy

/-!
# Null skeins of a punctured surface

Let `S` be a connected closed surface without finitely many points.  At a root of unity of order
`2p`, with `3 ≤ p`, the null skeins of the punctured surface, by which some proofs divide its skein
algebra, are the skeins of the radical, by which the official operator space divides it.

The punctured surface embeds in a closed surface, for which this is known, and the thickening of the
closed surface embeds back.  The composite induces a surjective map of skeins, because links can be
moved up.  So it induces an isomorphism of the quotients by the radical, which have finite
dimension.

## Main results

* `Published3.Links.PuncturedNullSkeins.mem_radical_of_map_mem_radical`: such a composite detects
  the radical.
* `Published3.Links.PuncturedNullSkeins.mem_nullSkeinIdeal_iff_of_punctured`: the null skeins.
-/

open Function Module Set
open scoped Manifold ContDiff
open FurtherNotions.ColouredCylinder Skein Skein.OtherBridge

noncomputable section

namespace Published3.Links.PuncturedNullSkeins

section Cover

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] (o : Manifold.Orientation (𝓡 2) F) (A : ℂˣ) {κ : F × ℝ → F × ℝ}
  (hκ : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ κ) (hκi : Injective κ)
  (hκo : (thickenedOrientation o).Preserves (thickenedOrientation o) κ)
include hκ hκi hκo

/-- An embedding of a thickened surface in itself that covers everything high enough over a compact
set is surjective on skeins, as links can be moved up. -/
theorem surjective_map (hcov : ∀ Q : Set F, IsCompact Q → ∃ c : ℝ, Q ×ˢ Ici c ⊆ range κ) :
    Surjective (SkeinModule.map (thickenedOrientation o) (thickenedOrientation o) ℂ A κ) := by
  refine LinearMap.range_eq_top.1 (top_le_iff.1 ?_)
  rw [← SkeinModule.span_range_mk, Submodule.span_le]
  rintro _ ⟨L, rfl⟩
  obtain ⟨c, hc⟩ := hcov _ (L.isCompact_coe.image continuous_fst)
  obtain ⟨b, hb⟩ := (L.isCompact_coe.image continuous_snd).bddBelow
  let h : ℝ → ℝ := fun t => t + (c - b)
  have hh : ContDiff ℝ ∞ h := contDiff_id.add contDiff_const
  have hhd : ∀ t, 0 < deriv h t := fun t => by simp [h]
  have hL := FramedLink.coe_map (Height.contMDiff_prodMap_id hh)
    (injective_id.prodMap (Height.injective_of_deriv_pos hhd))
    (thickenedOrientation_preserves_prodMap_id o (hh.differentiable (by simp)) hhd) L
  obtain ⟨K, -, hK⟩ := exists_image_eq (f := κ) isOpen_univ
    (fun x _ => hκo.isLocalDiffeomorph hκ x) hκi.injOn
    (L.map (Prod.map id h)) (by
      rw [hL, image_univ]
      rintro _ ⟨y, hy, rfl⟩
      refine hc ⟨⟨y, hy, rfl⟩, ?_⟩
      have h1 := hb (mem_image_of_mem Prod.snd hy)
      show c ≤ y.2 + (c - b)
      linarith)
  refine ⟨SkeinModule.mk _ ℂ A K, ?_⟩
  rw [SkeinModule.map_mk hκ hκi hκo]
  have h1 : K.map κ = L.map (Prod.map id h) :=
    FramedLink.ext ((FramedLink.coe_map hκ hκi hκo K).trans hK)
  rw [h1]
  exact SkeinModule.mk_eq_of_isotopic _ _ _ (FramedLink.BandIsotopic.isotopic
    (FramedLink.bandIsotopic_heightChange (L := L) hh hhd contDiff_id (fun t => by simp) hL
      (by simp)))

/-- Such an embedding detects the radical, if this has finite codimension. -/
theorem mem_radical_of_map_mem_radical
    (hcov : ∀ Q : Set F, IsCompact Q → ∃ c : ℝ, Q ×ˢ Ici c ⊆ range κ)
    [FiniteDimensional ℂ (SkeinModule (thickenedOrientation o) ℂ A ⧸
      QuantumRep.radical (thickenedOrientation o) A)]
    {x : SkeinModule (thickenedOrientation o) ℂ A}
    (hx : SkeinModule.map (thickenedOrientation o) (thickenedOrientation o) ℂ A κ x ∈
      QuantumRep.radical (thickenedOrientation o) A) :
    x ∈ QuantumRep.radical (thickenedOrientation o) A := by
  let φ := (QuantumRep.radical (thickenedOrientation o) A).mapQ
    (QuantumRep.radical (thickenedOrientation o) A)
    (SkeinModule.map (thickenedOrientation o) (thickenedOrientation o) ℂ A κ)
    fun y hy => QuantumRep.map_mem_radical hκ hκi hκo hy
  have hφ : Surjective φ := fun y => by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨x, rfl⟩ := surjective_map o A hκ hκi hκo hcov y
    exact ⟨Submodule.Quotient.mk x, rfl⟩
  have h := LinearMap.injective_iff_surjective.2 hφ (a₁ := Submodule.Quotient.mk x) (a₂ := 0)
    (((Submodule.Quotient.mk_eq_zero _).2 hx).trans (map_zero φ).symm)
  exact (Submodule.Quotient.mk_eq_zero _).1 h

end Cover

variable {p : ℕ} (hp : 3 ≤ p) {A : ℂˣ} (hA : orderOf A = 2 * p)
include hp hA

/-- **The null skeins of a punctured surface**, a connected closed surface without finitely many
points, are the skeins of the radical. -/
theorem mem_nullSkeinIdeal_iff_of_punctured (S : BordismB.ClosedOrientedManifold 2)
    [ConnectedSpace S.carrier] [SecondCountableTopology S.carrier] {M : Set S.carrier}
    (hM : M.Finite)
    {x : Canon.SkeinAlgebra (S.orientation.restrictOpens (QuantumRep.punctured M)).toOther ℂ A} :
    x ∈ Canon.QuantumRep.nullSkeinIdeal
        (S.orientation.restrictOpens (QuantumRep.punctured M)).toOther ℂ A ↔
      skeinAlgebraEquiv ℂ A (S.orientation.restrictOpens (QuantumRep.punctured M))
          finrank_euclideanSpace_fin x ∈ QuantumRep.radical (puncturedOrientation S M) A := by
  refine ⟨fun hx => ?_, NullSkeins.mem_nullSkeinIdeal_of_mem_radical _ A⟩
  -- embeddings in closed surfaces
  have key : ∀ (T : BordismB.ClosedOrientedManifold 2) [ConnectedSpace T.carrier]
      {e : QuantumRep.punctured M → T.carrier} (he : ContMDiff (𝓡 2) (𝓡 2) ∞ e) (hei : Injective e)
      (heo : (S.orientation.restrictOpens (QuantumRep.punctured M)).Preserves T.orientation e),
      SkeinModule.map (puncturedOrientation S M) (thickenedOrientation T.orientation) ℂ A
          (Prod.map e id) (skeinAlgebraEquiv ℂ A _ finrank_euclideanSpace_fin x) ∈
        QuantumRep.radical (thickenedOrientation T.orientation) A := fun T _ e he hei heo => by
    have : SecondCountableTopology T.carrier :=
      ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) T.carrier
    rw [← SkeinAction.skeinAlgebraEquiv_inducedMap _ finrank_euclideanSpace_fin ℂ A T.orientation
      finrank_euclideanSpace_fin he hei ((Manifold.Orientation.preserves_toOther_iff _ _ e).2 heo)]
    exact (NullSkeins.mem_nullSkeinIdeal_iff_of_closed hp hA T).1
      (QuantumRep.inducedMap_mem_nullSkeinIdeal he hei _ hx)
  rcases M.eq_empty_or_nonempty with rfl | hMn
  · exact (QuantumRep.map_mem_radical_iff
      (QuantumRep.forgetDiffeomorph (Diffeomorph.refl (𝓡 2) S.carrier ∞))
      (QuantumRep.preserves_forgetDiffeomorph _ (Manifold.Orientation.Preserves.id _))).1
      (key S contMDiff_subtype_val Subtype.val_injective (S.orientation.restrictOpens_preserves _))
  obtain ⟨T, e, k, hT, he, hei, heo, hk, hki, hko, hcov⟩ :=
    DoubledSurface.exists_closedSurface S hM hMn
  have he' := contMDiff_prodMap_id he
  have heo' := preserves_prodMap_id_of_contMDiff he heo
  have hei' : Injective (Prod.map e (id : ℝ → ℝ)) := hei.prodMap injective_id
  have h2 := QuantumRep.map_mem_radical hk hki hko (key T he hei heo)
  rw [← LinearMap.comp_apply, ← SkeinModule.map_comp hk hki hko he' hei' heo'] at h2
  obtain ⟨T', -, ⟨ψ⟩⟩ := exists_equiv_stateSpace S hM hMn hp hA
  have := (WRT.exists_tqft_proved p hp A hA).2.1 T'
  have := Module.Finite.equiv ψ.symm
  refine mem_radical_of_map_mem_radical _ A (hk.comp he') (hki.comp hei')
    (hko.comp heo' (hk.mdifferentiable (by simp)) (he'.mdifferentiable (by simp)))
    (fun Q hQ => (hcov Q hQ).imp fun c hc => hc.trans ?_) h2
  rintro _ ⟨⟨_, s⟩, ⟨⟨x, rfl⟩, -⟩, rfl⟩
  exact ⟨(x, s), rfl⟩

end Published3.Links.PuncturedNullSkeins
