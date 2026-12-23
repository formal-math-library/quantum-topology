/-
The topological effect of cutting along spheres and capping.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Riemannian.Elliptisation.Proofs.CutPieces
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.IrreducibleSurgery

/-!
# The topological effect of a surgery

A closed three-manifold `M` is cut along the middle spheres of finitely many shells and capped,
which gives the manifold `A` after a surgery (`Manifold.exists_cutCapped`).  If the fundamental
group of `M` is finite and every component of `A` is a spherical space form as soon as its
fundamental group is finite, then so is `M`; if `M` is irreducible, it is the three-sphere or a
component of `A`.

* `Riemannian.Surgery.isSphericalSpaceForm_of_cut`.
* `Riemannian.Surgery.exists_diffeomorph_component_of_cut`.
-/

open Set Metric Topology Function
open scoped Manifold ContDiff

noncomputable section

universe u w

namespace Riemannian.Surgery

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {A : Type u} [TopologicalSpace A] [T2Space A] [CompactSpace A]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) A] [IsManifold (𝓡 3) ∞ A]
  {ι : Type w} [Finite ι] {φ : ι → EuclideanSpace ℝ (Fin 3) → M} {R : ℝ}
  {j : A → M} {i : ι × Bool → EuclideanSpace ℝ (Fin 3) → A}

omit [ConnectedSpace M] [IsManifold (𝓡 3) ∞ M] [CompactSpace M] in
/-- The pieces of a cut and capped three-manifold, with models carrying smooth structures: closed
connected open parts of the capped manifold and three-spheres. -/
private theorem exists_pieces (hR : 1 < R)
    (hφc : ∀ a, ContinuousOn (φ a) {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R})
    (hφ : InjOn (fun p : ι × E3 => φ p.1 p.2) (univ ×ˢ {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R}))
    (hil : ∀ k, IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ (i k) (ball 0 R))
    (hi : InjOn (fun p : (ι × Bool) × E3 => i p.1 p.2) (univ ×ˢ ball 0 R))
    (hjl : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ j (⋃ k, i k '' closedBall 0 1)ᶜ)
    (hj : InjOn j (⋃ k, i k '' closedBall 0 1)ᶜ)
    (hjS : j '' (⋃ k, i k '' closedBall 0 1)ᶜ = (⋃ a, φ a '' sphere 0 1)ᶜ)
    (hjt : ∀ a x, 1 < ‖x‖ → ‖x‖ < R → j (i (a, true) x) = φ a x)
    (hjf : ∀ a x, 1 < ‖x‖ → ‖x‖ < R →
      j (i (a, false) x) = φ a (EuclideanGeometry.inversion 0 1 x)) :
    ∃ (κ : Type max u w) (Q : κ → Type u) (_ : ∀ k, TopologicalSpace (Q k))
      (_ : ∀ k, ChartedSpace E3 (Q k)) (t : Finset κ) (body : κ → Set M)
      (ends : κ → Set (Set M)),
      (∀ k, IsManifold (𝓡 3) ∞ (Q k)) ∧ (∀ k, T2Space (Q k)) ∧ (∀ k, CompactSpace (Q k)) ∧
      (∀ k, PathConnectedSpace (Q k)) ∧
      NecksCaps.IsPieceFamily (fun k => NecksCaps.IsPuncturedAt (Q k) E3) t body ends ∧
      ∀ k, (∃ U : TopologicalSpace.Opens A, IsClosed (U : Set A) ∧ IsConnected (U : Set A) ∧
          Nonempty (Q k ≃ₘ⟮𝓡 3, 𝓡 3⟯ U)) ∨
        Nonempty (Q k ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3) := by
  classical
  have := ChartedSpace.locallyPathConnectedSpace E3 A
  have : Fintype ι := Fintype.ofFinite ι
  have : Finite (ConnectedComponents A) :=
    finite_of_compact_of_discrete
  have : Fintype (ConnectedComponents A) := Fintype.ofFinite _
  -- the sphere in the universe of the manifold
  have hq : IsLocalHomeomorph (ULift.up.{u} : S3 → ULift.{u} S3) :=
    Homeomorph.ulift.symm.isLocalHomeomorph
  have hqs : Surjective (ULift.up.{u} : S3 → ULift.{u} S3) := ULift.up_surjective
  let _ : ChartedSpace E3 (ULift.{u} S3) := hq.chartedSpace hqs
  have htr : Manifold.HasContMDiffTransitions (𝓡 3) ∞ (ULift.up.{u} : S3 → ULift.{u} S3) :=
    Manifold.hasContMDiffTransitions_of_injective ULift.up_injective
  have : IsManifold (𝓡 3) ∞ (ULift.{u} S3) := Manifold.isManifold_chartedSpace hq hqs htr
  let dS : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ ULift.{u} S3 :=
    (Manifold.isLocalDiffeomorph_chartedSpace hq hqs htr).diffeomorphOfBijective
      ⟨ULift.up_injective, hqs⟩
  have : PathConnectedSpace S3 := isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  -- the components as open parts
  let comp : ConnectedComponents A → TopologicalSpace.Opens A := fun C =>
    ⟨ConnectedComponents.mk ⁻¹' {C}, by
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
      rw [connectedComponents_preimage_singleton]
      exact isOpen_connectedComponent⟩
  have hcomp : ∀ C, IsClosed (comp C : Set A) ∧ IsConnected (comp C : Set A) := fun C => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
    rw [show ((comp (ConnectedComponents.mk x) : TopologicalSpace.Opens A) : Set A) =
      connectedComponent x from connectedComponents_preimage_singleton]
    exact ⟨isClosed_connectedComponent, isConnected_connectedComponent⟩
  have hio : ∀ k, IsOpenEmbedding fun x : ball (0 : E3) R => i k x := fun k => by
    let B : TopologicalSpace.Opens E3 := ⟨ball 0 R, isOpen_ball⟩
    have hl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (fun x : B => i k x) := fun x =>
      (Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡 3) B x).comp (𝓡 3) _ (hil k ⟨x, x.2⟩)
    exact .of_continuous_injective_isOpenMap hl.contMDiff.continuous (fun x y h => Subtype.ext
      (Prod.mk.inj (hi (x₁ := (k, (x : E3))) (x₂ := (k, (y : E3))) ⟨trivial, x.2⟩
        ⟨trivial, y.2⟩ h)).2) hl.isOpenMap
  have hjc : ContinuousOn j (⋃ k, i k '' closedBall 0 1)ᶜ := fun x hx =>
    (hjl ⟨x, hx⟩).contMDiffAt.continuousAt.continuousWithinAt
  obtain ⟨r, hr, hrR⟩ := exists_between hR
  have hfam := NecksCaps.isPieceFamily_of_cut (S := ULift.{u} S3) Homeomorph.ulift hr hrR hφc hφ
    hio hi hjc hj hjS hjt hjf
  let Q : ConnectedComponents A ⊕ ι → Type u := Sum.elim (fun C => ↥(comp C)) fun _ => ULift.{u} S3
  let top : ∀ k, TopologicalSpace (Q k) :=
    fun k => Sum.rec (motive := fun k => TopologicalSpace (Q k))
      (fun C => (inferInstance : TopologicalSpace ↥(comp C)))
      (fun _ => (inferInstance : TopologicalSpace (ULift.{u} S3))) k
  let ch : ∀ k, ChartedSpace E3 (Q k) :=
    fun k => Sum.rec (motive := fun k => ChartedSpace E3 (Q k))
      (fun C => (inferInstance : ChartedSpace E3 ↥(comp C)))
      (fun _ => (inferInstance : ChartedSpace E3 (ULift.{u} S3))) k
  refine ⟨ConnectedComponents A ⊕ ι, Q, top, ch, _, _, _, ?_, ?_, ?_, ?_,
    ⟨fun k hk => ?_, hfam.cover, hfam.inter, hfam.mate⟩, ?_⟩
  · rintro (C | a)
    exacts [(inferInstance : IsManifold (𝓡 3) ∞ ↥(comp C)),
      (inferInstance : IsManifold (𝓡 3) ∞ (ULift.{u} S3))]
  · rintro (C | a)
    exacts [(inferInstance : T2Space ↥(comp C)), (inferInstance : T2Space (ULift.{u} S3))]
  · rintro (C | a)
    · exact (isCompact_iff_compactSpace.1 (hcomp C).1.isCompact : CompactSpace ↥(comp C))
    · exact (dS.toHomeomorph.compactSpace : CompactSpace (ULift.{u} S3))
  · rintro (C | a)
    · have : ConnectedSpace ↥(comp C) := isConnected_iff_connectedSpace.1 (hcomp C).2
      have := ChartedSpace.locallyPathConnectedSpace E3 ↥(comp C)
      exact (pathConnectedSpace_iff_connectedSpace.2 ‹_› : PathConnectedSpace ↥(comp C))
    · exact (dS.surjective.pathConnectedSpace dS.continuous : PathConnectedSpace (ULift.{u} S3))
  · rcases k with C | a
    exacts [hfam.kind _ hk, hfam.kind _ hk]
  · rintro (C | a)
    exacts [.inl ⟨comp C, (hcomp C).1, (hcomp C).2, ⟨Diffeomorph.refl _ _ _⟩⟩, .inr ⟨dS.symm⟩]

/-- **Elliptisation passes back over cutting and capping.**  A closed three-manifold with finite
fundamental group is a spherical space form, if the components of the manifold obtained by
cutting along spheres and capping are space forms as soon as their groups are finite. -/
theorem isSphericalSpaceForm_of_cut (hR : 1 < R)
    (hφc : ∀ a, ContinuousOn (φ a) {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R})
    (hφ : InjOn (fun p : ι × EuclideanSpace ℝ (Fin 3) => φ p.1 p.2)
      (univ ×ˢ {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R}))
    (hil : ∀ k, IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ (i k) (ball 0 R))
    (hi : InjOn (fun p : (ι × Bool) × EuclideanSpace ℝ (Fin 3) => i p.1 p.2) (univ ×ˢ ball 0 R))
    (hjl : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ j (⋃ k, i k '' closedBall 0 1)ᶜ)
    (hj : InjOn j (⋃ k, i k '' closedBall 0 1)ᶜ)
    (hjS : j '' (⋃ k, i k '' closedBall 0 1)ᶜ = (⋃ a, φ a '' sphere 0 1)ᶜ)
    (hjt : ∀ a x, 1 < ‖x‖ → ‖x‖ < R → j (i (a, true) x) = φ a x)
    (hjf : ∀ a x, 1 < ‖x‖ → ‖x‖ < R →
      j (i (a, false) x) = φ a (EuclideanGeometry.inversion 0 1 x))
    (hA : ∀ U : TopologicalSpace.Opens A, IsClosed (U : Set A) → IsConnected (U : Set A) →
      ∀ q : U, Finite (FundamentalGroup U q) → IsSphericalSpaceForm 3 U)
    (m : M) (hm : Finite (FundamentalGroup M m)) : IsSphericalSpaceForm 3 M := by
  obtain ⟨κ, Q, _, _, t, body, ends, _, _, _, _, h, hmodel⟩ :=
    exists_pieces hR hφc hφ hil hi hjl hj hjS hjt hjf
  refine NecksCaps.isSphericalSpaceForm_of_isPieceFamily h (fun k _ q hq => ?_) m hm
  rcases hmodel k with ⟨U, hU, hU', ⟨d⟩⟩ | hd
  · exact (hA U hU hU' (d q) (Finite.of_surjective _
      (FundamentalGroup.map_homeomorph_bijective d.toHomeomorph q).2)).of_diffeomorph d.symm
  · obtain ⟨d⟩ := hd
    have hS : IsSphericalSpaceForm 3 S3 :=
      ⟨⊥, inferInstance, fun γ hγ _ _ => Subgroup.mem_bot.1 hγ, id, surjective_id,
        (Diffeomorph.refl (𝓡 3) S3 ∞).isLocalDiffeomorph, fun p q =>
          ⟨fun h => ⟨1, Subgroup.one_mem _, congrArg Subtype.val h⟩, fun ⟨γ, hγ, h⟩ => by
            rw [Subgroup.mem_bot.1 hγ] at h
            exact Subtype.ext h⟩⟩
    exact hS.of_diffeomorph d.symm

omit [CompactSpace M] in
/-- **An irreducible manifold survives cutting and capping.**  It is the three-sphere or it is
diffeomorphic to a component of the capped manifold. -/
theorem exists_diffeomorph_component_of_cut (hR : 1 < R)
    (hφc : ∀ a, ContinuousOn (φ a) {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R})
    (hφ : InjOn (fun p : ι × EuclideanSpace ℝ (Fin 3) => φ p.1 p.2)
      (univ ×ˢ {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R}))
    (hil : ∀ k, IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ (i k) (ball 0 R))
    (hi : InjOn (fun p : (ι × Bool) × EuclideanSpace ℝ (Fin 3) => i p.1 p.2) (univ ×ˢ ball 0 R))
    (hjl : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ j (⋃ k, i k '' closedBall 0 1)ᶜ)
    (hj : InjOn j (⋃ k, i k '' closedBall 0 1)ᶜ)
    (hjS : j '' (⋃ k, i k '' closedBall 0 1)ᶜ = (⋃ a, φ a '' sphere 0 1)ᶜ)
    (hjt : ∀ a x, 1 < ‖x‖ → ‖x‖ < R → j (i (a, true) x) = φ a x)
    (hjf : ∀ a x, 1 < ‖x‖ → ‖x‖ < R →
      j (i (a, false) x) = φ a (EuclideanGeometry.inversion 0 1 x))
    (hM : Manifold3.IsIrreducible M) :
    Nonempty (M ≃ₘ⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∨
      ∃ U : TopologicalSpace.Opens A, IsClosed (U : Set A) ∧ IsConnected (U : Set A) ∧
        Nonempty (M ≃ₘ⟮𝓡 3, 𝓡 3⟯ U) := by
  obtain ⟨κ, Q, _, _, t, body, ends, _, _, _, _, h, hmodel⟩ :=
    exists_pieces hR hφc hφ hil hi hjl hj hjS hjt hjf
  obtain ⟨k, -, ⟨e⟩⟩ := NecksCaps.exists_diffeomorph_model_of_isIrreducible h hM
  rcases hmodel k with ⟨U, hU, hU', ⟨d⟩⟩ | hd
  exacts [.inr ⟨U, hU, hU', ⟨e.trans d⟩⟩, .inl (hd.map e.trans)]

end Riemannian.Surgery

end
