/-
Two-handles on one side of a balanced diagram as handles attached along annuli in a surface.
-/
import Canon.Lemmas.Checks.Sutured.Handles.Attached
import Canon.Lemmas.Sutured.TwoHandles.Basic

/-!
# The attaching regions in the surface

The two-handles on one side of a balanced diagram are attached to an end of a product.  Their
attaching regions are annuli in the surface, and what the handles make of the end is its boundary
after attaching the handles.

## Main results

* `Checks.Handles.AreTwoHandles.exists_tubes`
-/

open Function Metric Published2 Set Sutured Topology
open scoped ContDiff Manifold unitInterval

noncomputable section

namespace Checks.Handles

/-- The unit ball of the line is the interval from `-1` to `1`. -/
def lineBall : closedBall (0 : ℝ) 1 ≃ₜ Icc (-1 : ℝ) 1 :=
  Homeomorph.setCongr (by rw [Real.closedBall_eq_Icc, zero_sub, zero_add])

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {M : Type*} [TopologicalSpace M] {C : Set M} {m d : ℕ} {Φ : C × Icc (-1 : ℝ) 1 → M}
  {s : Icc (-1 : ℝ) 1} {A : Fin d → Set M} {R : Set M}
  {f : Fin d → closedBall (0 : Plane) 1 × Icc (-1 : ℝ) 1 → M}

/-- **The attaching regions.** -/
theorem AreTwoHandles.exists_tubes (hf : AreTwoHandles Φ s A R f) {b : S × I → M}
    (hb : IsClosedEmbedding b) (hr : range b = range Φ) {E : S ≃ₜ C} {τ : I}
    (hbτ : ∀ x, b (x, τ) = Φ (E x, s)) {α : Fin m → Circle → S} {π : Fin m → Fin d}
    (hπ : Bijective π) (hα : ∀ i x, x ∈ range (α i) ↔ (E x : M) ∈ A (π i))
    (hi : ∀ j p x, b (x, τ) = f j p → x ∈ (𝓡∂ 2).interior S) :
    ∃ tube : Fin m → AttachingRegion → S, (∀ i, IsTube (α i) (tube i)) ∧
      (∀ i (x : sphere (0 : Plane) 1) (y : closedBall (0 : ℝ) 1),
        f (π i) (⟨x, sphere_subset_closedBall x.2⟩, lineBall y) = b (tube i (x, y), τ)) ∧
      R = HandleAttachment.newBoundary (fun i p => (tube i p, τ)) b
        (fun i (p : TwoHandle) => f (π i) (p.1, lineBall p.2)) {p | p.2 = τ} := by
  let c : AttachingRegion → closedBall (0 : Plane) 1 × Icc (-1 : ℝ) 1 :=
    fun p => (⟨p.1, sphere_subset_closedBall p.1.2⟩, lineBall p.2)
  have hc : IsEmbedding c :=
    (IsEmbedding.inclusion sphere_subset_closedBall).prodMap lineBall.isEmbedding
  have h1 : ∀ p : AttachingRegion, ‖((c p).1 : Plane)‖ = 1 := fun p =>
    mem_sphere_zero_iff_norm.1 p.1.2
  choose tube' ht' using fun (i : Fin m) (p : AttachingRegion) => hf.attached (π i) (c p) (h1 p)
  let tube : Fin m → AttachingRegion → S := fun i p => E.symm (tube' i p)
  have ht : ∀ i p, b (tube i p, τ) = f (π i) (c p) := fun i p => by
    rw [hbτ, E.apply_symm_apply, ht']
  have hsurj : ∀ q : closedBall (0 : Plane) 1 × Icc (-1 : ℝ) 1, ‖(q.1 : Plane)‖ = 1 →
      ∃ p : AttachingRegion, c p = q ∧ (p.2 : ℝ) = q.2 := fun q hq =>
    ⟨(⟨q.1, mem_sphere_zero_iff_norm.2 hq⟩, lineBall.symm q.2),
      Prod.ext rfl (lineBall.apply_symm_apply _), rfl⟩
  have htube : ∀ {i p x}, f (π i) (c p) = b (x, τ) → tube i p = x := fun {i p x} he =>
    congrArg Prod.fst (hb.injective ((ht i p).trans he))
  refine ⟨tube, fun i => ⟨?_, fun p => hi _ _ _ (ht i p), ?_⟩, fun i x y => (ht i (x, y)).symm, ?_⟩
  · have h2 : IsEmbedding fun x : S => b (x, τ) := hb.isEmbedding.comp (isEmbedding_prodMkLeft τ)
    refine (h2.of_comp_iff (f := tube i)).1 ?_
    rw [show (fun x : S => b (x, τ)) ∘ tube i = f (π i) ∘ c from funext (ht i)]
    exact (hf.isClosedEmbedding _).isEmbedding.comp hc
  · ext x
    rw [hα, hf.circle]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨c p, h1 p, hp, by rw [← ht, hbτ]⟩
    · rintro ⟨q, hq, hq0, he⟩
      obtain ⟨p, rfl, hp⟩ := hsurj q hq
      exact ⟨p, hp.trans hq0, htube (he.trans (hbτ x).symm)⟩
  · rw [hf.result]
    ext y
    constructor
    · rintro ⟨⟨x, rfl⟩ | ⟨j, p, hp, rfl⟩, hno⟩
      · refine Or.inl ⟨(E.symm x, τ), ⟨rfl, fun hx => ?_⟩, by rw [hbτ, E.apply_symm_apply]⟩
        obtain ⟨i, p, hp, he⟩ := mem_iUnion.1 hx
        refine hno (π i) (c p) hp ?_
        rw [← ht, show tube i p = E.symm x from congrArg Prod.fst he, hbτ, E.apply_symm_apply]
      · obtain ⟨i, rfl⟩ := hπ.2 j
        exact Or.inr (mem_iUnion.2 ⟨i, (p.1, lineBall.symm p.2), hp, rfl⟩)
    · rintro (⟨⟨x, t⟩, ⟨rfl, hno⟩, rfl⟩ | hy)
      · refine ⟨Or.inl ⟨E x, (hbτ x).symm⟩, fun j q hq he => hno ?_⟩
        obtain ⟨i, rfl⟩ := hπ.2 j
        obtain ⟨p, rfl, hp⟩ := hsurj q ((hf.mem_range_iff _ q).1 (hr.le ⟨_, he.symm⟩))
        refine mem_iUnion.2 ⟨i, p, ?_, Prod.ext (htube he) rfl⟩
        rw [mem_ofPred_eq, Real.norm_eq_abs, hp]
        exact hq
      · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hy
        refine ⟨Or.inr ⟨π i, (p.1, lineBall p.2), hp, rfl⟩, fun j q hq he => ?_⟩
        by_cases hj : j = π i
        · subst hj
          rw [(hf.isClosedEmbedding _).injective he] at hq
          exact hq.ne hp
        · exact disjoint_left.1 (hf.disjoint hj) ⟨q, rfl⟩ ⟨_, he.symm⟩

end Checks.Handles
