/-
A cover by sets with amenable images outside a tube with essential core.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Bridge.Proofs.Manifold3.CompressibleTorus.Exchange
import Canon.Lemmas.Riemannian.Geometrisation.CollapseCover.Scale
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.CoreCollapse
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Retraction

/-!
# The images seen outside a tube

A continuous map has amenable image if it carries every fundamental group onto a group with an
invariant mean; this passes to compositions on either side.  A cover of a manifold that is not
Seifert fibred and has no incompressible collared torus, no four sets meeting and all but one
missing a tube with essential core, cannot have amenable images outside the tube, given the
hyperbolisation of Haken manifolds bounded by tori.

## Main results

* `Geometrisation.HasAmenableImage.comp_left`, `HasAmenableImage.comp_right`.
* `Geometrisation.false_of_tube_cover`: there is no such cover.
* `Geometrisation.false_of_cover_near_tube`: nor one of which only one member meets the boundary
  torus, each member lying near the torus or in a larger connected set off the torus.
-/

noncomputable section

open Set Function Topology SingularSubdivision
open scoped Manifold ContDiff
open Canon (IsTube knotExterior)
open Manifold3 (IsIrreducible)
open Manifold3.CoreExterior (coreLoop)

namespace Geometrisation

/-- An invariant mean passes to a quotient. -/
theorem hasInvariantMean_of_surjective {G H : Type*} [Group G] [Group H] (φ : G →* H)
    (hφ : Surjective φ) (h : HasInvariantMean G) : HasInvariantMean H := by
  obtain ⟨L, hb, hc, hadd, hinv⟩ := h
  refine ⟨fun x => L (x ∘ φ), fun x C hC => hb _ C fun a => hC _, hc,
    fun x y hx hy => hadd _ _ (hx.comp φ) (hy.comp φ), fun g x hx => ?_⟩
  obtain ⟨k, rfl⟩ := hφ g
  simpa [Function.comp_def] using hinv k _ (hx.comp φ)

/-- A map has amenable image if its images of the fundamental groups carry invariant means. -/
def HasAmenableImage {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) :
    Prop :=
  ∀ u : A, HasInvariantMean ↥(FundamentalGroup.map f u).range

variable {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]

private theorem map_comp_apply (f : C(A, B)) (g : C(B, C)) (u : A) (q : FundamentalGroup A u) :
    FundamentalGroup.map (g.comp f) u q =
      FundamentalGroup.map g (f u) (FundamentalGroup.map f u q) := by
  induction q using Path.Homotopic.Quotient.ind with
  | mk γ => rfl

/-- Precomposition keeps an amenable image. -/
theorem HasAmenableImage.comp_right {g : C(B, C)} (h : HasAmenableImage g) (f : C(A, B)) :
    HasAmenableImage (g.comp f) := fun u => by
  refine (h (f u)).of_injective (Subgroup.inclusion ?_) (Subgroup.inclusion_injective _)
  rintro _ ⟨q, rfl⟩
  exact ⟨_, (map_comp_apply f g u q).symm⟩

/-- Postcomposition keeps an amenable image. -/
theorem HasAmenableImage.comp_left {f : C(A, B)} (h : HasAmenableImage f) (g : C(B, C)) :
    HasAmenableImage (g.comp f) := fun u => by
  refine hasInvariantMean_of_surjective
    (((FundamentalGroup.map g (f u)).comp (Subgroup.subtype _)).codRestrict _ ?_) ?_ (h u)
  · rintro ⟨_, q, rfl⟩
    exact ⟨q, map_comp_apply f g u q⟩
  · rintro ⟨_, q, rfl⟩
    exact ⟨⟨_, q, rfl⟩, Subtype.ext (map_comp_apply f g u q).symm⟩

/-- **No cover with amenable images outside a tube with essential core**, one set excepted from
missing the tube, no four sets meeting. -/
theorem false_of_tube_cover {X : Type} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    [IsManifold (𝓡 3) ∞ X] [CompactSpace X] [ConnectedSpace X]
    (hor : Manifold.IsOrientableB (𝓡 3) X) (hirr : IsIrreducible X) (x : X)
    [Infinite (FundamentalGroup X x)]
    (hsf : IsEmpty (Manifold3.SeifertFibration X))
    (hnt : ∀ (c : Canon.Torus × ℝ → X) (hc : IsOpenEmbedding c), ¬ Injective (FundamentalGroup.map
      (⟨fun p => c (p, 0), hc.continuous.comp (by fun_prop)⟩ : C(Canon.Torus, X)) (1, 1)))
    {τ : Canon.SolidTorus → X} (hτ : IsTube τ) (hess : ¬ (coreLoop hτ).Nullhomotopic)
    {κ : Type*} [LinearOrder κ] [Fintype κ] (U : κ → Set X) (hU : ∀ a, IsOpen (U a))
    (hcover : ∀ y, ∃ a, y ∈ U a)
    (four : ∀ a b c d, b < a → c < b → d < c → U a ∩ U b ∩ U c ∩ U d = ∅)
    (a₀ : κ) (hdisj : ∀ a, a ≠ a₀ → Disjoint (U a) (range τ))
    (hmean : ∀ a, ∃ (S T : Set X) (h : S ⊆ T), U a ∩ knotExterior τ ⊆ S ∧ T ⊆ knotExterior τ ∧
      HasAmenableImage (⟨Set.inclusion h, continuous_inclusion h⟩ : C(S, T)))
    (hhyp : ∀ (P : Type) [TopologicalSpace P],
      NormalSurfaces.TorusUniqueness.IsToralPiece P → Manifold3.IsOrientableManifold P →
      Manifold3.IsAtoroidal P → Nonempty (Manifold3.SeifertFibration P) ∨
        ∃ S : Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3 P)ᶜ, S.volume ≠ ⊤) : False := by
  have hint : Canon.manifoldInterior 3 X = univ :=
    Canon.manifoldInterior_eq_univ_of_chartedSpace
  refine false_of_amenable_cover_of_core hor hirr x hsf hnt hτ hess U hU
    (fun y _ => mem_iUnion.2 (hcover y)) (fun a => ?_)
    (fun a b c d h1 h2 h3 y hy => eq_empty_iff_forall_notMem.1 (four a b c d h1 h2 h3) y
      ⟨⟨⟨hy.1, hy.2.1⟩, hy.2.2.1⟩, hy.2.2.2⟩)
    (fun a b c hba hcb y hy hU' => ?_) hhyp
  · obtain ⟨S, T, hST, hS, hT, h⟩ := hmean a
    exact (h.comp_left ⟨Set.inclusion hT, continuous_inclusion hT⟩).comp_right
      ⟨fun z : ↥((Subtype.val : knotExterior τ → X) ⁻¹' U a) => ⟨z.1.1, hS ⟨z.2, z.1.2⟩⟩,
        by fun_prop⟩
  · have hrange : (y : X) ∈ range τ := by
      rw [TopManifold.boundary_eq_other_of_other
        (hτ.isTopologicalManifoldWithBoundary_knotExterior hint),
        hτ.manifoldBoundary_knotExterior hint] at hy
      obtain ⟨t, rfl⟩ := hy
      exact mem_range_self _
    have h0 : ∀ e, (y : X) ∈ U e → e = a₀ := fun e he =>
      by_contra fun hne => disjoint_left.1 (hdisj e hne) he hrange
    exact hba.ne ((h0 b hU'.2.1).trans (h0 a hU'.1).symm)

/-- **No collapse cover around a tube with essential core.**  Only the member `U 0` meets the
boundary torus; each member lies in the set `N` around the torus, whose image outside the tube is
amenable, or in a set `S` with amenable image in a connected set off the torus. -/
theorem false_of_cover_near_tube {X : Type} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    [IsManifold (𝓡 3) ∞ X] [CompactSpace X] [ConnectedSpace X]
    (hor : Manifold.IsOrientableB (𝓡 3) X) (hirr : IsIrreducible X) (x : X)
    [Infinite (FundamentalGroup X x)]
    (hsf : IsEmpty (Manifold3.SeifertFibration X))
    (hnt : ∀ (c : Canon.Torus × ℝ → X) (hc : IsOpenEmbedding c), ¬ Injective (FundamentalGroup.map
      (⟨fun p => c (p, 0), hc.continuous.comp (by fun_prop)⟩ : C(Canon.Torus, X)) (1, 1)))
    {τ : Canon.SolidTorus → X} (hτ : IsTube τ) (hess : ¬ (coreLoop hτ).Nullhomotopic)
    {n : ℕ} (U : Fin (n + 1) → Set X) (hU : ∀ i, IsOpen (U i)) (hcover : ∀ y, ∃ i, y ∈ U i)
    (four : ∀ a b c d, b < a → c < b → d < c → U a ∩ U b ∩ U c ∩ U d = ∅)
    (hmiss : ∀ i ≠ 0, Disjoint (U i) (τ '' range Canon.SolidTorus.boundaryMap))
    {N : Set X} (hN : U 0 ⊆ N)
    (himage : HasAmenableImage (⟨Set.inclusion (inter_subset_right : N ∩ knotExterior τ ⊆ _),
      continuous_inclusion _⟩ : C(↥(N ∩ knotExterior τ), ↥(knotExterior τ))))
    (hmember : ∀ i, U i ⊆ N ∨ ∃ (S T : Set X) (h : S ⊆ T), U i ⊆ S ∧ IsPreconnected T ∧
      Disjoint T (τ '' range Canon.SolidTorus.boundaryMap) ∧
      HasAmenableImage (⟨Set.inclusion h, continuous_inclusion h⟩ : C(S, T)))
    (hhyp : ∀ (P : Type) [TopologicalSpace P],
      NormalSurfaces.TorusUniqueness.IsToralPiece P → Manifold3.IsOrientableManifold P →
      Manifold3.IsAtoroidal P → Nonempty (Manifold3.SeifertFibration P) ∨
        ∃ S : Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3 P)ᶜ, S.volume ≠ ⊤) : False := by
  have : LocallyPathConnectedSpace X :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) X
  obtain ⟨m, W, idx, hWo, hWc, hWU, hW0, hWj, hW4⟩ :=
    CollapseCover.exists_connected_refinement U hU hcover four
  obtain ⟨hP, hcl, -⟩ := Manifold3.CompressibleTorus.tube_region hτ
  set P := τ '' Canon.SolidTorus.openPart
  have hPe : Disjoint P (knotExterior τ) := disjoint_left.2 fun y hy hy' => by
    simp only [Canon.tubeExterior, iUnion_const, mem_compl_iff] at hy'
    exact hy' hy
  have hside : ∀ T : Set X, IsPreconnected T →
      Disjoint T (τ '' range Canon.SolidTorus.boundaryMap) → T ⊆ P ∨ T ⊆ (range τ)ᶜ := by
    intro T hT hd
    refine hT.subset_or_subset hP hcl.isOpen_compl
      (disjoint_compl_right.mono_left (image_subset_range _ _)) fun y hy => ?_
    by_cases hr : y ∈ range τ
    · obtain ⟨q, rfl⟩ := hr
      rcases (Canon.openPart_union_range_boundaryMap ▸ mem_univ q :
        q ∈ Canon.SolidTorus.openPart ∪ range Canon.SolidTorus.boundaryMap) with hq | hq
      · exact Or.inl (mem_image_of_mem τ hq)
      · exact absurd (mem_image_of_mem τ hq) (disjoint_left.1 hd hy)
    · exact Or.inr hr
  have hWd : ∀ j ≠ 0, Disjoint (W j) (τ '' range Canon.SolidTorus.boundaryMap) := fun j hj =>
    (hmiss _ (hWj j hj).2).mono_left (hWU j)
  have hout : ∀ j ≠ 0, ¬ W j ⊆ P → W j ⊆ (range τ)ᶜ := fun j hj hne =>
    ((hside _ (hWj j hj).1 (hWd j hj))).resolve_left hne
  let κ := {j : Fin (m + 1) // j = 0 ∨ ¬ W j ⊆ P}
  have : Fintype κ := Fintype.ofFinite _
  let a₀ : κ := ⟨0, Or.inl rfl⟩
  let V : κ → Set X := fun a => if a = a₀ then W 0 ∪ P else W a.1
  have hV0 : V a₀ = W 0 ∪ P := if_pos rfl
  have hVa : ∀ a, a ≠ a₀ → V a = W a.1 ∧ W a.1 ⊆ (range τ)ᶜ ∧ a.1 ≠ 0 := fun a ha => by
    have h0 : a.1 ≠ 0 := fun h => ha (Subtype.ext h)
    exact ⟨if_neg ha, hout _ h0 (a.2.resolve_left h0), h0⟩
  refine false_of_tube_cover hor hirr x hsf hnt hτ hess V (fun a => ?_) (fun y => ?_)
    (fun a b c d hba hcb hdc => ?_) a₀ (fun a ha => ?_) (fun a => ?_) hhyp
  · by_cases h : a = a₀
    · rw [h, hV0]
      exact (hWo 0).union hP
    · rw [(hVa a h).1]
      exact hWo _
  · obtain ⟨j, hj⟩ := hWc y
    by_cases hjk : j = 0 ∨ ¬ W j ⊆ P
    · refine ⟨⟨j, hjk⟩, ?_⟩
      by_cases h : (⟨j, hjk⟩ : κ) = a₀
      · rw [h, hV0]
        have hj0 : j = 0 := congrArg Subtype.val h
        exact Or.inl (hj0 ▸ hj)
      · rw [(hVa _ h).1]
        exact hj
    · simp only [not_or, not_not] at hjk
      exact ⟨a₀, hV0 ▸ Or.inr (hjk.2 hj)⟩
  · refine eq_empty_of_forall_notMem fun y hy => ?_
    obtain ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩ := hy
    by_cases hyP : y ∈ P
    · have h0 : ∀ e : κ, y ∈ V e → e = a₀ := fun e he => by_contra fun h => by
        rw [(hVa e h).1] at he
        exact (hVa e h).2.1 he (image_subset_range _ _ hyP)
      exact hba.ne ((h0 b hb).trans (h0 a ha).symm)
    · have h0 : ∀ e : κ, y ∈ V e → y ∈ W e.1 := fun e he => by
        by_cases h : e = a₀
        · subst h
          rw [hV0] at he
          exact he.resolve_right hyP
        · rwa [← (hVa e h).1]
      exact eq_empty_iff_forall_notMem.1 (hW4 a.1 b.1 c.1 d.1 hba hcb hdc) y
        ⟨⟨⟨h0 a ha, h0 b hb⟩, h0 c hc⟩, h0 d hd⟩
  · rw [(hVa a ha).1]
    exact disjoint_left.2 fun y hy hy' => (hVa a ha).2.1 hy hy'
  · have hnear : ∀ {Z : Set X}, Z ⊆ N → ∃ (S T : Set X) (h : S ⊆ T), Z ∩ knotExterior τ ⊆ S ∧
        T ⊆ knotExterior τ ∧ HasAmenableImage
          (⟨Set.inclusion h, continuous_inclusion h⟩ : C(S, T)) := fun hZ =>
      ⟨N ∩ knotExterior τ, knotExterior τ, inter_subset_right,
        inter_subset_inter_left _ hZ, subset_rfl, himage⟩
    by_cases h : a = a₀
    · subst h
      refine ⟨N ∩ knotExterior τ, knotExterior τ, inter_subset_right, fun y hy => ?_,
        subset_rfl, himage⟩
      rw [hV0] at hy
      refine ⟨hN (hW0 ▸ hy.1.resolve_right fun hP' => ?_), hy.2⟩
      exact disjoint_left.1 hPe hP' hy.2
    · obtain ⟨e, hsub, h0⟩ := hVa a h
      rw [e]
      rcases hmember (idx a.1) with hi | ⟨S, T, hST, hS, hT, hd, hA⟩
      · exact hnear ((hWU _).trans hi)
      · rcases eq_empty_or_nonempty (W a.1) with hW | ⟨y, hy⟩
        · exact hnear (hW ▸ empty_subset _)
        refine ⟨S, T, hST, inter_subset_left.trans ((hWU _).trans hS), ?_, hA⟩
        have hTo : T ⊆ (range τ)ᶜ := (hside T hT hd).resolve_left fun hTP =>
          hsub hy (image_subset_range _ _ (hTP (hST (hS (hWU _ hy)))))
        exact fun z hz => ((hτ.knotExterior_union_range.symm ▸ mem_univ z :
          z ∈ knotExterior τ ∪ range τ)).resolve_right (hTo hz)

end Geometrisation

end
