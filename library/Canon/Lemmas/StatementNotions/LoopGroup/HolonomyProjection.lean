/-
The quotient by the based loops, presented by a projection.
-/
import Canon.Geometry.Manifold.LoopGroup.Correspondence

/-!
# Projections onto the quotient by the based loops

A continuous open surjection whose fibres are the orbits of the based loops identifies its target
with the quotient by the based loops.

## Main results

* `StatementNotions.LoopGroup.exists_homeomorph_holonomyQuotient`.
* `StatementNotions.LoopGroup.exists_homeomorph_sigma`: disjoint unions with one nonempty piece.
-/

noncomputable section

open Set Function LieGroup Topology
open scoped Manifold ContDiff

namespace StatementNotions.LoopGroup

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G]
  [T2Space G] {s : ℝ} [Fact (1 / 2 < s)] {N : Type*} [MulAction (SobolevLoop E G s) N]

/-- Points have one class modulo the based loops exactly when a based loop carries one to the
other. -/
theorem mk_eq_mk_iff {x y : N} :
    (Quotient.mk _ x : HolonomyQuotient E G s N) = Quotient.mk _ y ↔
      ∃ γ ∈ SobolevLoop.basedSubgroup E G s, γ • x = y := by
  rw [eq_comm, Quotient.eq]
  exact ⟨fun ⟨γ, hγ⟩ => ⟨γ, γ.2, hγ⟩, fun ⟨γ, hγ, h⟩ => ⟨⟨γ, hγ⟩, h⟩⟩

/-- A continuous open surjection whose fibres are the orbits of the based loops presents its target
as the quotient. -/
theorem exists_homeomorph_holonomyQuotient [TopologicalSpace N] {X : Type*} [TopologicalSpace X]
    {q : N → X} (hq : Continuous q) (ho : IsOpenMap q) (hsurj : Surjective q)
    (heq : ∀ x y, q x = q y ↔ ∃ γ ∈ SobolevLoop.basedSubgroup E G s, γ • x = y) :
    ∃ e : HolonomyQuotient E G s N ≃ₜ X, ∀ x, e (Quotient.mk _ x) = q x := by
  let g : HolonomyQuotient E G s N → X :=
    Quotient.lift q fun x y h => (heq x y).2 (mk_eq_mk_iff.1 (Quotient.sound h))
  have hbij : Bijective g :=
    ⟨fun a b => Quotient.inductionOn₂ a b fun x y h => mk_eq_mk_iff.2 ((heq x y).1 h),
      fun p => (hsurj p).elim fun x hx => ⟨Quotient.mk _ x, hx⟩⟩
  have hg : IsOpenMap g := fun U hU => by
    have h := ho (Quotient.mk _ ⁻¹' U) (hU.preimage continuous_quotient_mk')
    rwa [show q = g ∘ Quotient.mk _ from rfl, image_comp,
      image_preimage_eq _ Quotient.mk_surjective] at h
  exact ⟨(Equiv.ofBijective g hbij).toHomeomorphOfContinuousOpen (hq.quotient_lift _) hg,
    fun _ => rfl⟩

/-- The quotient of a disjoint union with one nonempty piece is that of the piece. -/
theorem exists_homeomorph_sigma {A B : ℕ → Type*} [∀ i, TopologicalSpace (A i)]
    [∀ d, TopologicalSpace (B d)] [∀ i, MulAction (SobolevLoop E G s) (A i)] {i d : ℕ}
    (hA : ∀ j, j ≠ i → IsEmpty (A j)) (hB : ∀ k, k ≠ d → IsEmpty (B k)) {q : A i → B d}
    (hq : Continuous q) (ho : IsOpenMap q) (hsurj : Surjective q)
    (heq : ∀ x y, q x = q y ↔ ∃ γ ∈ SobolevLoop.basedSubgroup E G s, γ • x = y) :
    ∃ e : HolonomyQuotient E G s (Σ i, A i) ≃ₜ Σ d, B d,
      ∀ x, e (Quotient.mk _ ⟨i, x⟩) = ⟨d, q x⟩ := by
  have ha : Surjective (Sigma.mk i : A i → Σ i, A i) := fun ⟨j, x⟩ => by
    obtain rfl : j = i := not_not.1 fun h => (hA j h).elim x
    exact ⟨x, rfl⟩
  let a := IsEmbedding.sigmaMk.toHomeomorphOfSurjective ha
  let Q : (Σ i, A i) → Σ d, B d := fun x => ⟨d, q (a.symm x)⟩
  have hQ : ∀ x, Q ⟨i, x⟩ = ⟨d, q x⟩ := fun x =>
    congrArg (fun x => (⟨d, q x⟩ : Σ d, B d)) (a.symm_apply_apply x)
  have hQs : Surjective Q := fun ⟨k, y⟩ => by
    obtain rfl : k = d := not_not.1 fun h => (hB k h).elim y
    obtain ⟨x, rfl⟩ := hsurj y
    exact ⟨⟨i, x⟩, hQ x⟩
  obtain ⟨e, he⟩ := exists_homeomorph_holonomyQuotient (q := Q)
    (continuous_sigmaMk.comp (hq.comp a.symm.continuous))
    (isOpenMap_sigmaMk.comp (ho.comp a.symm.isOpenMap)) hQs (ha.forall₂.2 fun x y => by
      rw [hQ, hQ, sigma_mk_injective.eq_iff, heq]
      exact exists_congr fun γ => and_congr_right fun _ =>
        (sigma_mk_injective.eq_iff (a := γ • x)).symm)
  exact ⟨e, fun x => (he _).trans (hQ x)⟩

end StatementNotions.LoopGroup

end
