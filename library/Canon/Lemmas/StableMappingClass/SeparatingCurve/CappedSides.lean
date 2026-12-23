/-
The sides of a separating annulus in a closed surface with an open disc removed.
-/
import Canon.Lemmas.Surface.ClosedTypes.Boundary
import Canon.Lemmas.Surface.ClosedTypes.Replace
import Canon.Lemmas.Surface.DiscShrink
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.FiniteOrderSimple.SeparatingSides

/-!
# Separating annuli in a surface with one hole

Let a closed oriented surface be cut by the core of an annulus and let an open disc be removed
off the core.  The remaining surface is cut into a piece of type `(h, 1, 0)` and a piece of type
`(k, 2, 0)`, the second holding the rim of the disc, and the closed surface has genus `h + k`.

## Main results

* `StableMappingClass.exists_sides_of_capped`: the two pieces.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

open Surface Surface.FiniteOrderSimple

variable {M : Type} [TopologicalSpace M] [T2Space M] {S : Type*} [TopologicalSpace S]

/-- A space embedded with the range `(d '' ball 0 1)ᶜ`, cut along closed sets `A` and `B` of the
surface, the disc lying off `A`: the preimage of `A` keeps its type and the preimage of `B` has
one circle more. -/
theorem isOfType_preimage_of_cap {ι : S → M} (hι : IsEmbedding ι)
    {d : EuclideanSpace ℝ (Fin 2) → M} (hd : IsOpenEmbedding d)
    (hr : range ι = (d '' ball 0 1)ᶜ) {A B : Set M}
    (hA : IsClosed A) (hcov : A ∪ B = univ) (hdA : d '' closedBall 0 1 ⊆ Aᶜ) {h k : ℕ}
    (hAt : IsOfType ↥A h 1 0) (hBt : IsOfType ↥B k 1 0) :
    IsOfType ↥(ι ⁻¹' A) h 1 0 ∧ IsOfType ↥(ι ⁻¹' B) k 2 0 ∧
      (∀ x : ↥(ι ⁻¹' A), ∀ y : ↥A, ι x = y → ¬ IsPlanarAt y → ¬ IsPlanarAt x) ∧
      (∀ x : ↥(ι ⁻¹' B), ∀ y : ↥B, ι x = y → ¬ IsPlanarAt y → ¬ IsPlanarAt x) ∧
      ∀ x : ↥(ι ⁻¹' B), ι x ∈ d '' sphere 0 1 → ¬ IsPlanarAt x := by
  have hAr : A ⊆ range ι := fun y hy => by
    rw [hr]
    exact fun hb => hdA (image_mono ball_subset_closedBall hb) hy
  obtain ⟨d₁, hd₁, hd₁A, -, hd₁b, -, hd₁s⟩ :=
    exists_isOpenEmbedding_range_subset hd hA.isOpen_compl hdA
  have hAB : Aᶜ ⊆ B := fun y hy => ((eq_univ_iff_forall.1 hcov) y).resolve_left hy
  let d₂ : EuclideanSpace ℝ (Fin 2) → ↥B := fun v => ⟨d₁ v, hAB (hd₁A ⟨v, rfl⟩)⟩
  have hd₂ : IsOpenEmbedding d₂ :=
    .of_continuous_injective_isOpenMap (hd₁.continuous.subtype_mk _)
      (fun v w e => hd₁.injective (congrArg Subtype.val e)) fun U hU => by
        have : d₂ '' U = Subtype.val ⁻¹' (d₁ '' U) := by
          ext y
          exact ⟨fun ⟨v, hv, e⟩ => ⟨v, hv, congrArg Subtype.val e⟩,
            fun ⟨v, hv, e⟩ => ⟨v, hv, Subtype.ext e⟩⟩
        rw [this]
        exact (hd₁.isOpenMap U hU).preimage continuous_subtype_val
  have hdp : ∀ v, IsPlanarAt (d₂ v) := fun v => (isPlanarAt_euclideanSpace v).map hd₂
  have hB2 := hBt.compl_image_ball hd₂ hdp
  -- the two homeomorphisms
  let fA : ↥(ι ⁻¹' A) → ↥A := fun x => ⟨ι x, x.2⟩
  have hfAe : IsEmbedding fA :=
    (IsEmbedding.subtypeVal.of_comp_iff).1 (hι.comp IsEmbedding.subtypeVal)
  have hfAs : Surjective fA := fun y => by
    obtain ⟨x, hx⟩ := hAr y.2
    exact ⟨⟨x, show ι x ∈ A from hx ▸ y.2⟩, Subtype.ext hx⟩
  let eA : ↥(ι ⁻¹' A) ≃ₜ ↥A := hfAe.toHomeomorphOfSurjective hfAs
  let fB : ↥(ι ⁻¹' B) → ↥(d₂ '' ball 0 1)ᶜ := fun x => ⟨⟨ι x, x.2⟩, fun ⟨v, hv, hvx⟩ => by
    have : ι x ∈ (d '' ball 0 1)ᶜ := hr ▸ mem_range_self _
    exact this (hd₁b ▸ ⟨v, hv, congrArg Subtype.val hvx⟩)⟩
  have hfBe : IsEmbedding fB :=
    ((IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).of_comp_iff).1
      (hι.comp IsEmbedding.subtypeVal)
  have hfBs : Surjective fB := fun y => by
    obtain ⟨x, hx⟩ : (y.1 : M) ∈ range ι := by
      rw [hr, ← hd₁b]
      exact fun ⟨v, hv, e⟩ => y.2 ⟨v, hv, Subtype.ext e⟩
    exact ⟨⟨x, show ι x ∈ B from hx ▸ y.1.2⟩, Subtype.ext (Subtype.ext hx)⟩
  let eB : ↥(ι ⁻¹' B) ≃ₜ ↥(d₂ '' ball 0 1)ᶜ := hfBe.toHomeomorphOfSurjective hfBs
  refine ⟨hAt.of_homeomorph eA.symm, hB2.of_homeomorph eB.symm, fun x y hxy hy hx => hy ?_,
    fun x y hxy hy hx => hy ?_, fun x hx hp => ?_⟩
  · obtain rfl : eA x = y := Subtype.ext hxy
    exact (isPlanarAt_homeomorph_iff eA).2 hx
  · have h1 : IsPlanarAt (eB x) := (isPlanarAt_homeomorph_iff eB).2 hx
    obtain rfl : (eB x).1 = y := Subtype.ext hxy
    by_cases hs : (eB x).1 ∈ d₂ '' closedBall 0 1
    · obtain ⟨v, -, hv⟩ := hs
      rw [← hv]
      exact hdp v
    · refine (isPlanarAt_coe_iff_of_mem_nhds (Filter.mem_of_superset
        (((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).image hd₂.continuous).isClosed
          |>.isOpen_compl.mem_nhds hs) ?_)).2 h1
      exact compl_subset_compl.2 (image_mono ball_subset_closedBall)
  · have h1 : IsPlanarAt (eB x) := (isPlanarAt_homeomorph_iff eB).2 hp
    rw [← hd₁s] at hx
    obtain ⟨v, hv, hvx⟩ := hx
    have h2 : (eB x).1 = d₂ v := Subtype.ext hvx.symm
    refine not_isPlanarAt_of_mem_closure_compl (eB x).2 (h2 ▸ hdp v) ?_ h1
    rw [compl_compl, h2]
    refine image_closure_subset_closure_image hd₂.continuous ⟨v, ?_, rfl⟩
    rw [closure_ball _ one_ne_zero]
    exact sphere_subset_closedBall hv

variable [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [BoundarylessManifold (𝓡∂ 2) M]
  {U : TopologicalSpace.Opens M} {Ψ : (Circle × ℝ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℝ), 𝓡∂ 2⟯ U}

/-- **The sides of a separating annulus in a surface with one hole.**  They are closed, cover,
meet in the core, one half of the annulus lies in each, they have the types `(h, 1, 0)` and
`(k, 2, 0)`, the second contains the rim, and the closed surface has genus `h + k`. -/
theorem exists_sides_of_capped (o : Manifold.Orientation (𝓡∂ 2) M)
    (hsep : ¬ IsPreconnected (core Ψ)ᶜ) {ι : S → M} (hι : IsEmbedding ι)
    {d : EuclideanSpace ℝ (Fin 2) → M} (hd : IsOpenEmbedding d)
    (hr : range ι = (d '' ball 0 1)ᶜ) (hcore : Disjoint (d '' closedBall 0 1) (core Ψ)) :
    ∃ (h k : ℕ) (A B : Set S) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧ IsOfType M (h + k) 0 0 ∧
      IsClosed A ∧ IsClosed B ∧ A ∪ B = univ ∧ A ∩ B = ι ⁻¹' core Ψ ∧
      (∀ x p, ι x = annulusMap Ψ p → ((x ∈ A ↔ σ * p.2 ≤ 0) ∧ (x ∈ B ↔ 0 ≤ σ * p.2))) ∧
      IsOfType ↥A h 1 0 ∧ IsOfType ↥B k 2 0 ∧
      (∀ x : ↥A, ι x ∈ core Ψ → ¬ IsPlanarAt x) ∧
      (∀ x : ↥B, ι x ∈ core Ψ ∪ d '' sphere 0 1 → ¬ IsPlanarAt x) ∧
      ∀ x, ι x ∈ d '' sphere 0 1 → x ∉ A := by
  obtain ⟨h, k, A, B, hA, hB, hcov, hAB, hAU, hBU, hAt, hBt, hpA, hpB, htype⟩ :=
    exists_sides Ψ o hsep
  have main : ∀ (h k : ℕ) (A B : Set M) (σ : ℝ), (σ = 1 ∨ σ = -1) → IsOfType M (h + k) 0 0 →
      IsClosed A → IsClosed B → A ∪ B = univ → A ∩ B = core Ψ →
      (∀ p, annulusMap Ψ p ∈ A ↔ σ * p.2 ≤ 0) → (∀ p, annulusMap Ψ p ∈ B ↔ 0 ≤ σ * p.2) →
      IsOfType ↥A h 1 0 → IsOfType ↥B k 1 0 →
      (∀ x : ↥A, (x : M) ∈ core Ψ → ¬ IsPlanarAt x) →
      (∀ x : ↥B, (x : M) ∈ core Ψ → ¬ IsPlanarAt x) → d '' closedBall 0 1 ⊆ Aᶜ →
      ∃ (h k : ℕ) (A B : Set S) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧ IsOfType M (h + k) 0 0 ∧
        IsClosed A ∧ IsClosed B ∧ A ∪ B = univ ∧ A ∩ B = ι ⁻¹' core Ψ ∧
        (∀ x p, ι x = annulusMap Ψ p → ((x ∈ A ↔ σ * p.2 ≤ 0) ∧ (x ∈ B ↔ 0 ≤ σ * p.2))) ∧
        IsOfType ↥A h 1 0 ∧ IsOfType ↥B k 2 0 ∧
        (∀ x : ↥A, ι x ∈ core Ψ → ¬ IsPlanarAt x) ∧
        (∀ x : ↥B, ι x ∈ core Ψ ∪ d '' sphere 0 1 → ¬ IsPlanarAt x) ∧
        ∀ x, ι x ∈ d '' sphere 0 1 → x ∉ A := by
    intro h k A B σ hσ htype hA hB hcov hAB hAU hBU hAt hBt hpA hpB hdA
    obtain ⟨hA', hB', hbA, hbB, hrim⟩ :=
      isOfType_preimage_of_cap hι hd hr hA hcov hdA hAt hBt
    refine ⟨h, k, ι ⁻¹' A, ι ⁻¹' B, σ, hσ, htype, hA.preimage hι.continuous,
      hB.preimage hι.continuous, by rw [← preimage_union, hcov, preimage_univ],
      by rw [← preimage_inter, hAB], fun x p hxp => ?_, hA', hB', fun x hx => ?_,
      fun x hx => ?_, fun x hx hxA => hdA (image_mono sphere_subset_closedBall hx) hxA⟩
    · simp only [mem_preimage, hxp, hAU p, hBU p, and_self]
    · exact hbA x ⟨ι x, x.2⟩ rfl (hpA _ hx)
    · rcases hx with hx | hx
      · exact hbB x ⟨ι x, x.2⟩ rfl (hpB _ hx)
      · exact hrim x hx
  -- the disc is on one side
  have hsub : d '' closedBall 0 1 ⊆ Aᶜ ∪ Bᶜ := by
    rw [← compl_inter, hAB]
    exact disjoint_left.1 hcore
  have hdisj : Disjoint Aᶜ Bᶜ := by
    rw [disjoint_iff_inter_eq_empty, ← compl_union, hcov, compl_univ]
  rcases ((convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).isPreconnected.image d
    hd.continuous.continuousOn).subset_or_subset hA.isOpen_compl hB.isOpen_compl hdisj hsub with
    hd' | hd'
  · exact main h k A B 1 (Or.inl rfl) htype hA hB hcov hAB
      (fun p => by rw [one_mul]; exact hAU p) (fun p => by rw [one_mul]; exact hBU p) hAt hBt
      hpA hpB hd'
  · exact main k h B A (-1) (Or.inr rfl) (by rwa [add_comm]) hB hA (by rwa [union_comm])
      (by rwa [inter_comm]) (fun p => by rw [hBU]; constructor <;> intro <;> linarith)
      (fun p => by rw [hAU]; constructor <;> intro <;> linarith) hBt hAt hpB hpA hd'

end StableMappingClass
