/-
A compact subset of the interior of a bordered surface that no homeomorphism moves off itself.
-/
import Canon.Lemmas.FundamentalGroup.Commute
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Manifold.InteriorPush
import Canon.Lemmas.StatementNotions.OpenModuli.Automorphisms.Proofs.BoundaryLoops
import Canon.Lemmas.TopManifold.BoundaryCollar

/-!
# The core of a bordered surface

Loops in a collar of the boundary of a compact surface commute.  So on a surface which is neither a
disc nor an annulus the complement of a collar together with two loops that do not commute is not
moved off itself by any homeomorphism.

## Main results

* `StatementNotions.OpenModuli.exists_core`: the compact subset of the interior.
-/

open Set Function Metric Topology Surface
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace StatementNotions.OpenModuli

/-- Loops on an embedded annulus commute in the surface. -/
theorem homotopic_trans_comm_of_annulus {S : Type*} [TopologicalSpace S] [T2Space S]
    {κ : C(Circle × I, S)} (hκ : Injective κ) {x : S} {p q : Path x x} (hp : ∀ t, p t ∈ range κ)
    (hq : ∀ t, q t ∈ range κ) : (p.trans q).Homotopic (q.trans p) := by
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have hx : x ∈ range κ := by simpa using hp 0
  refine FundamentalGroup.homotopic_trans_comm_of_forall_mem hx
    (FundamentalGroup.mul_comm_of_homeomorph
      (κ.continuous.isClosedEmbedding hκ).isEmbedding.toHomeomorph.symm
      (fun y a b => (FundamentalGroup.circleProdEquiv y.1 y.2).injective ?_) _) p q hp hq
  rw [map_mul, map_mul, mul_comm]

variable {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S] [ConnectedSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

/-- **A compact core**: a compact part of the interior of a bordered surface, neither a disc nor an
annulus, which no homeomorphism moves off itself. -/
theorem exists_core (o : Manifold.Orientation (𝓡∂ 2) S)
    (hb : ((𝓡∂ 2).boundary S).Nonempty) (hdisc : IsEmpty (S ≃ₜ closedBall (0 : ℂ) 1))
    (hann : IsEmpty (S ≃ₜ Circle × I)) :
    ∃ K : Set S, IsCompact K ∧ K ⊆ (𝓡∂ 2).interior S ∧ ∀ f : S ≃ₜ S, ∃ x ∈ K, f x ∈ K := by
  obtain ⟨x₀, hx₀⟩ := ((𝓡∂ 2).dense_interior (M := S)).nonempty
  -- two loops in the interior which do not commute
  obtain ⟨p, q, hp, hq, hpq⟩ : ∃ p q : Path x₀ x₀, (∀ t, p t ∈ (𝓡∂ 2).interior S) ∧
      (∀ t, q t ∈ (𝓡∂ 2).interior S) ∧ ¬ (p.trans q).Homotopic (q.trans p) := by
    by_contra! h
    obtain ⟨a, b, hab⟩ := exists_not_commute o hb hdisc hann x₀
    refine hab (FundamentalGroup.mul_comm_iff_homotopic.2 (fun u v => ?_) a b)
    obtain ⟨p, hpu, hp⟩ := Manifold.exists_path_homotopic_isInteriorPoint hx₀ u
    obtain ⟨q, hqv, hq⟩ := Manifold.exists_path_homotopic_isInteriorPoint hx₀ v
    exact ((hpu.symm.hcomp hqv.symm).trans (h p q hp hq)).trans (hqv.hcomp hpu)
  -- disjoint closed annuli round the boundary circles
  obtain ⟨g, m, hS⟩ := exists_isOfType_succ o hb
  obtain ⟨c, hcinj, hcdisj, hcb, -⟩ := exists_boundary_circles_basis hS
  have : SecondCountableTopology (EuclideanHalfSpace 2) := (𝓡∂ 2).secondCountableTopology
  have : SecondCountableTopology S :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) S
  obtain ⟨k, hk, hk0, -, hko⟩ := TopManifold.exists_boundaryCollar
    (TopManifold.IsTopologicalManifold.of_chartedSpace (n := 2) (X := S))
  have hbd : TopManifold.boundary 2 S = ⋃ j, range (c j) :=
    TopManifold.boundary_eq_modelBoundary.trans (boundary_eq.trans hcb.symm)
  have hc : ∀ j z, c j z ∈ TopManifold.boundary 2 S := fun j z =>
    hbd ▸ mem_iUnion.2 ⟨j, mem_range_self z⟩
  let κ : Fin (m + 1) → C(Circle × I, S) := fun j =>
    ⟨fun y => k (⟨c j y.1, hc j y.1⟩, y.2), by fun_prop⟩
  have hκ : ∀ j, Injective (κ j) := fun j y y' h => by
    have h1 := Prod.mk_inj.1 (hk.injective h)
    exact Prod.ext (hcinj j (Subtype.ext_iff.1 h1.1)) h1.2
  have hκd : ∀ i j, i ≠ j → Disjoint (range (κ i)) (range (κ j)) := fun i j hij => by
    refine disjoint_left.2 ?_
    rintro _ ⟨y, rfl⟩ ⟨y', h⟩
    have h1 := Subtype.ext_iff.1 (Prod.mk_inj.1 (hk.injective h)).1
    exact disjoint_left.1 (hcdisj hij) (mem_range_self y.1) ⟨y'.1, h1⟩
  set N : Set S := k '' {y | (y.2 : ℝ) < 1}
  have hN : N ⊆ ⋃ j, range (κ j) := by
    rintro _ ⟨⟨y, t⟩, -, rfl⟩
    obtain ⟨j, z, hz⟩ := mem_iUnion.1 (hbd.subset y.2)
    exact mem_iUnion.2 ⟨j, (z, t), congrArg k (Prod.ext (Subtype.ext hz) rfl)⟩
  refine ⟨Nᶜ ∪ (range p ∪ range q), hko.isClosed_compl.isCompact.union
    ((isCompact_range p.continuous).union (isCompact_range q.continuous)), ?_, fun f => ?_⟩
  · refine union_subset (fun x hx => ?_) (union_subset (range_subset_iff.2 hp)
      (range_subset_iff.2 hq))
    by_contra hxi
    have hxb : x ∈ TopManifold.boundary 2 S := by
      rw [TopManifold.boundary_eq_modelBoundary, ← ModelWithCorners.compl_interior]
      exact hxi
    exact hx ⟨(⟨x, hxb⟩, 0), by simp, hk0 _⟩
  · by_contra! h
    have hNf : ∀ x ∈ range p ∪ range q, f x ∈ N := fun x hx =>
      not_not.1 fun hn => h x (Or.inr hx) (Or.inl hn)
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hN (hNf x₀ (Or.inl ⟨0, p.source⟩)))
    -- a loop that stays in the collar stays on one annulus
    have hstay : ∀ γ : Path x₀ x₀, (∀ t, f (γ t) ∈ N) → ∀ t, f (γ t) ∈ range (κ j) := fun γ hγ => by
      have hcl : ∀ i, IsClosed {t | f (γ t) ∈ range (κ i)} := fun i =>
        (isCompact_range (κ i).continuous).isClosed.preimage (f.continuous.comp γ.continuous)
      have h1 : {t | f (γ t) ∈ range (κ j)}ᶜ =
          ⋃ i ∈ ({j}ᶜ : Set (Fin (m + 1))), {t | f (γ t) ∈ range (κ i)} := by
        ext t
        simp only [mem_compl_iff, mem_ofPred_eq, mem_iUnion, mem_singleton_iff, exists_prop]
        constructor
        · intro ht
          obtain ⟨i, hi⟩ := mem_iUnion.1 (hN (hγ t))
          exact ⟨i, fun hij => ht (hij ▸ hi), hi⟩
        · rintro ⟨i, hij, hi⟩ ht
          exact disjoint_left.1 (hκd i j hij) hi ht
      have h2 : IsClopen {t | f (γ t) ∈ range (κ j)} := ⟨hcl j, by
        rw [← isClosed_compl_iff, h1]
        exact (toFinite _).isClosed_biUnion fun i _ => hcl i⟩
      exact fun t => (h2.eq_univ ⟨0, by simpa using hj⟩).symm.subset (mem_univ t)
    have h1 := homotopic_trans_comm_of_annulus (hκ j) (p := p.map f.continuous)
      (q := q.map f.continuous) (hstay p fun t => hNf _ (Or.inl (mem_range_self t)))
      (hstay q fun t => hNf _ (Or.inr (mem_range_self t)))
    rw [← Path.map_trans, ← Path.map_trans] at h1
    have h2 := (h1.map (f.symm : C(S, S))).pathCast (f.symm_apply_apply x₀).symm
      (f.symm_apply_apply x₀).symm
    have h3 : ∀ γ : Path x₀ x₀, γ = ((γ.map f.continuous).map f.symm.continuous).cast
        (f.symm_apply_apply x₀).symm (f.symm_apply_apply x₀).symm := fun γ => by
      ext t
      simp
    rw [h3 (p.trans q), h3 (q.trans p)] at hpq
    exact hpq h2

end StatementNotions.OpenModuli

end
