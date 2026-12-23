import Canon.Other.Proofs.Manifold.ThreeManifold.Incompressible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Injectivity on fundamental groups
-/

noncomputable section

open Topology

namespace Canon

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- A subset onto which the space retracts is π₁-injective. -/
theorem IsPi1Injective.of_retraction (r : C(M, S)) (hr : ∀ x : S, r x = x) : IsPi1Injective S := by
  intro x p q h
  induction p using Path.Homotopic.Quotient.ind with
  | mk γ =>
  induction q using Path.Homotopic.Quotient.ind with
  | mk δ =>
  have h' : (γ.map continuous_subtype_val).Homotopic (δ.map continuous_subtype_val) :=
    Path.Homotopic.Quotient.eq.1 h
  obtain ⟨H⟩ := h'
  refine Path.Homotopic.Quotient.eq.2 ⟨{
    toFun := fun q => r (H q)
    continuous_toFun := r.continuous.comp (map_continuous H)
    map_zero_left := fun t => (congr_arg r (H.apply_zero t)).trans (hr _)
    map_one_left := fun t => (congr_arg r (H.apply_one t)).trans (hr _)
    prop' := fun s t ht => (congr_arg r (H.prop' s t ht)).trans (hr _) }⟩

/-- A subset whose image under an embedding is π₁-injective is π₁-injective. -/
theorem IsPi1Injective.of_image {N : Type*} [TopologicalSpace N] {f : M → N} (hf : IsEmbedding f)
    (hi : IsPi1Injective (f '' S)) : IsPi1Injective S := fun x p q hpq => by
  let e : S ≃ₜ (f '' S) := hf.homeomorphImage S
  induction p using Path.Homotopic.Quotient.ind with
  | mk γ =>
  induction q using Path.Homotopic.Quotient.ind with
  | mk δ =>
  have h1 : (γ.map continuous_subtype_val).Homotopic (δ.map continuous_subtype_val) :=
    Path.Homotopic.Quotient.eq.1 hpq
  have h2 : (γ.map e.continuous).Homotopic (δ.map e.continuous) :=
    Path.Homotopic.Quotient.eq.1 (@hi (e x) (Path.Homotopic.Quotient.mk (γ.map e.continuous))
      (Path.Homotopic.Quotient.mk (δ.map e.continuous))
      (Path.Homotopic.Quotient.eq.2 (h1.map ⟨f, hf.continuous⟩)))
  refine Path.Homotopic.Quotient.eq.2 ?_
  convert ((h2.map ⟨e.symm, e.symm.continuous⟩).pathCast (e.symm_apply_apply x).symm
    (e.symm_apply_apply x).symm) using 1 <;> ext t <;>
    exact congrArg Subtype.val (e.symm_apply_apply _).symm

/-- A simply connected subset is π₁-injective. -/
theorem IsPi1Injective.of_simplyConnected [SimplyConnectedSpace S] : IsPi1Injective S :=
  fun _ p q _ => Path.Homotopic.Quotient.ind₂
    (fun γ δ => Path.Homotopic.Quotient.eq.2 (SimplyConnectedSpace.paths_homotopic γ δ)) p q

/-- In a simply connected space a π₁-injective subset has trivial fundamental groups, so any two
of its loops at a point are homotopic. -/
theorem IsPi1Injective.homotopic_of_simplyConnected [SimplyConnectedSpace M]
    (h : IsPi1Injective S) {x : S} (γ δ : Path x x) : γ.Homotopic δ :=
  Path.Homotopic.Quotient.eq.1 (@h x (Path.Homotopic.Quotient.mk γ)
    (Path.Homotopic.Quotient.mk δ)
    (Path.Homotopic.Quotient.eq.2 (SimplyConnectedSpace.paths_homotopic _ _)))

end Canon
