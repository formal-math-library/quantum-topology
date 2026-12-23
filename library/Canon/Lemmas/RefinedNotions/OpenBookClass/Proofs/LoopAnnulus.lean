/-
Twist annuli about closed curves in a page.
-/
import Canon.Lemmas.FloerApplications.Contact.Diagram.Proofs.PageSurface
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.BandRing
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.RingSign

/-!
# Annuli about loops in a page

The closed page of an open book is a bordered surface.  A smooth simple closed curve in its interior
is the core of a twist annulus, as thin as one likes, if every point off the curve reaches the
boundary off the curve.

## Main definitions

* `RefinedNotions.OpenBookClass.IsClosedPage L ρ j`: the surface that the map `j` embeds is the closed
  page.

## Main results

* `RefinedNotions.OpenBookClass.exists_isTwistAnnulus_of_loop`: the annulus.
-/

open Set Function Filter Topology FurtherProofs.ContactClass
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace RefinedNotions.OpenBookClass

/-- A component of an open set reaches a closed part of the boundary if one of its points does. -/
theorem nonempty_closure_component {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    {B Γ D : Set X} (hB : IsClosed B) (hΓ : IsClosed Γ) (hD : IsPreconnected D) {p : X} (hp : p ∈ D)
    (hpB : p ∉ B) (hDΓ : Disjoint D Γ) (hDB : (D ∩ B).Nonempty) :
    (closure (connectedComponentIn (B ∪ Γ)ᶜ p) ∩ B).Nonempty := by
  by_contra! h0
  have hpO : p ∈ (B ∪ Γ)ᶜ := fun h => h.elim hpB (Set.disjoint_left.1 hDΓ hp)
  have hO : IsOpen (connectedComponentIn (B ∪ Γ)ᶜ p) :=
    (hB.union hΓ).isOpen_compl.connectedComponentIn
  have hpC := mem_connectedComponentIn hpO
  obtain ⟨q, hqD, hqB⟩ := hDB
  have h1 := hD.subset_of_closure_inter_subset hO ⟨p, hp, hpC⟩ fun y ⟨hy, hyD⟩ => by
    have hyO : y ∈ (B ∪ Γ)ᶜ := fun h => h.elim (fun h => h0.le ⟨hy, h⟩)
      (Set.disjoint_left.1 hDΓ hyD)
    refine (isPreconnected_connectedComponentIn.subset_closure (t := insert y
      (connectedComponentIn (B ∪ Γ)ᶜ p)) (subset_insert _ _) (insert_subset hy
        subset_closure)).subset_connectedComponentIn (mem_insert_of_mem _ hpC) (insert_subset hyO
        (connectedComponentIn_subset _ _)) (mem_insert _ _)
  exact connectedComponentIn_subset _ _ (h1 hqD) (Or.inl hqB)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P] {n : ℕ}

/-- The map `j` embeds the bordered surface `P` smoothly as the closed page of angle `π` of the open
book with binding `L` and angle `ρ`. -/
structure IsClosedPage (L : Knot.Link (𝓡 3) M n) (ρ : M → ℂ) (j : P → M) : Prop where
  /-- The map is an embedding. -/
  isEmbedding : IsEmbedding j
  /-- It is smooth. -/
  contMDiff : ContMDiff (𝓡∂ 2) (𝓡 3) ∞ j
  /-- It is immersed. -/
  injective_mfderiv : ∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡 3) j x)
  /-- Its image is the binding with the page. -/
  range_eq : range j = L.carrier ∪ {q | ρ q = -1}
  /-- The boundary is the binding. -/
  boundary_eq : (𝓡∂ 2).boundary P = j ⁻¹' L.carrier

/-- The curve `g` in the bordered surface `P` is simple, closed and smooth, and the rest of the
surface reaches the boundary. -/
structure IsReachingLoop (g : ℝ → P) : Prop extends Skein.KCF.IsLoop (𝓡∂ 2) g where
  /-- The rest of the surface reaches the boundary. -/
  exists_reaching : ∀ p ∉ range g, ∃ D : Set P, IsPreconnected D ∧ p ∈ D ∧
    (D ∩ (𝓡∂ 2).boundary P).Nonempty ∧ Disjoint D (range g)

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {L : Knot.Link (𝓡 3) M n}
  {T : Knot.Tube L} {ρ : M → ℂ} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {j : P → M}

/-- **The annulus about a loop in a page.** -/
theorem exists_isTwistAnnulus_of_loop [IsManifold (𝓡∂ 2) ∞ P] [T2Space P] (h : IsTurnedBook o T ρ H)
    (hj : IsClosedPage L ρ j) (oP : Manifold.Orientation (𝓡∂ 2) P) {g : ℝ → P}
    (hg : IsReachingLoop g) {C : Set P} (hC : IsClosed C) (hgC : ∀ u, g u ∉ C) :
    ∃ A : ℂ → M, IsTwistAnnulus o L ρ A ∧ (∀ z ∈ ring, ∀ p ∈ C, A z ≠ j p) ∧
      ((∀ s : ℝ, A (3 / 2 * Circle.exp (2 * π * s)) = j (g s)) ∨
        ∀ s : ℝ, A (3 / 2 * Circle.exp (2 * π * s)) = j (g (-s))) := by
  have hB : IsClosed ((𝓡∂ 2).boundary P) :=
    ModelWithCorners.isClosed_boundary (n := ∞) (by simp)
  obtain ⟨τ, hτ, hτg, hτC⟩ := Surface.AnnulusExtension.exists_band_of_isLoop
    (by simp) oP hg.toIsLoop (hC.union hB) fun t h1 => h1.elim (hgC t) fun h2 =>
      Set.disjoint_left.1 ModelWithCorners.disjoint_interior_boundary (hg.isInteriorPoint t) h2
  -- the band as a ring
  let A : ℂ → M := (j ∘ τ) ∘ ringPoint
  have hper : ∀ s t, (j ∘ τ) (s + 1, t) = (j ∘ τ) (s, t) := fun s t => congrArg j (hτ.2.1 0 s t)
  have hring := fun z hz => contMDiffAt_ring (hj.contMDiff.comp (hτ.1 0)) hper (fun s t ht => by
    have h1 := ((hτ.1 0).mdifferentiable (by simp) (s, t)).hasMFDerivAt
    rw [((hj.contMDiff.mdifferentiable (by simp) _).hasMFDerivAt.comp _ h1).mfderiv]
    exact (hj.injective_mfderiv _).comp (hτ.2.2.1 0 s t ht)) (z := z) hz
  have hoff : ∀ z ∈ ring, τ (ringPoint z) ∉ C ∪ (𝓡∂ 2).boundary P := fun z hz =>
    hτC _ _ (abs_ringPoint_le hz).le
  have hcore : ∀ s : ℝ, A (3 / 2 * Circle.exp (2 * π * s)) = j (g s) := fun s => by
    have h1 : ‖(3 / 2 * Circle.exp (2 * π * s) : ℂ)‖ = 3 / 2 := by
      rw [norm_mul, Circle.norm_coe, mul_one]
      norm_num
    refine (apply_ringPoint hper (norm_ne_zero_iff.1 (by rw [h1]; norm_num)) (s := s) ?_).trans ?_
    · rw [h1, Circle.coe_exp]
      push_cast
      ring
    · rw [ringPoint_core h1]
      exact congrArg j (hτg s)
  have himage : A '' Metric.sphere 0 (3 / 2) = j '' range g := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hz
      exact ⟨_, ⟨_, (hτg _).symm.trans (congrArg (fun r => τ (_, r)) (ringPoint_core hz).symm)⟩,
        rfl⟩
    · rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
      exact ⟨_, mem_sphere_zero_iff_norm.2 (by
        rw [norm_mul, Circle.norm_coe, mul_one]
        norm_num), hcore s⟩
  have hK : ∀ p, j p ∈ L.carrier ↔ p ∈ (𝓡∂ 2).boundary P := fun p => by rw [hj.boundary_eq]; rfl
  rcases isTwistAnnulus_or h (A := A) (fun z hz => (hring z hz).1.contMDiffWithinAt)
    (injOn_ring fun s t s' t' ht ht' he =>
      (hτ.2.2.2.1 0 0 s t s' t' ht ht' (hj.isEmbedding.injective he)).2)
    (fun z hz => ⟨(hj.range_eq.le (mem_range_self _)).resolve_left fun h1 =>
      hoff z hz (Or.inr ((hK _).1 h1)), fun h1 => hoff z hz (Or.inr ((hK _).1 h1))⟩)
    (fun z hz => (hring z hz).2) (by
      rw [himage]
      rintro q ⟨⟨hq, hqK⟩, hqγ⟩
      obtain ⟨p, rfl⟩ := hj.range_eq.ge (Or.inr hq)
      have hpg : p ∉ range g := fun h1 => hqγ (mem_image_of_mem j h1)
      obtain ⟨D, hD, hpD, hDB, hDg⟩ := hg.exists_reaching p hpg
      have : LocallyConnectedSpace P := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) P
      obtain ⟨y, hy, hyB⟩ := nonempty_closure_component hB
        (hg.periodic.compact_of_continuous one_ne_zero hg.contMDiff.continuous).isClosed hD hpD
        (fun h1 => hqK ((hK p).2 h1)) hDg hDB
      refine ⟨j y, closure_mono ?_ (image_closure_subset_closure_image hj.isEmbedding.continuous
        (mem_image_of_mem j hy)), (hK y).2 hyB⟩
      refine (isPreconnected_connectedComponentIn.image j
        hj.isEmbedding.continuous.continuousOn).subset_connectedComponentIn (mem_image_of_mem j
          (mem_connectedComponentIn fun h1 => h1.elim (fun h2 => hqK ((hK p).2 h2)) hpg)) ?_
      rintro _ ⟨z, hz, rfl⟩
      have h1 := connectedComponentIn_subset _ _ hz
      have h2 : j z ∉ L.carrier := fun h2 => h1 (Or.inl ((hK z).1 h2))
      refine ⟨⟨(hj.range_eq.le (mem_range_self z)).resolve_left h2, h2⟩, ?_⟩
      rintro ⟨x, hx, he⟩
      exact h1 (Or.inr (hj.isEmbedding.injective he ▸ hx))) with hA | hA
  · exact ⟨A, hA, fun z hz p hp h1 => hoff z hz (Or.inl (hj.isEmbedding.injective h1 ▸ hp)),
      Or.inl hcore⟩
  · refine ⟨A ∘ conj, hA, fun z hz p hp h1 => hoff (conj z) ?_ (Or.inl
      (hj.isEmbedding.injective h1 ▸ hp)), Or.inr fun s => ?_⟩
    · rwa [ring, mem_ofPred_eq, Complex.norm_conj]
    · refine (congrArg A ?_).trans (hcore (-s))
      rw [map_mul, mul_neg, Circle.exp_neg, Circle.coe_inv_eq_conj,
        Complex.conj_eq_iff_im.2 (by norm_num : (3 / 2 : ℂ).im = 0)]

end RefinedNotions.OpenBookClass
