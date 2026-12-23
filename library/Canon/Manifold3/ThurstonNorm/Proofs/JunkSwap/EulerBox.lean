/-
Euler characteristics of sets cut out of the box over parts of the crossing.
-/
import Canon.Manifold3.ThurstonNorm.Proofs.CrossingCurve
import Canon.Manifold3.ThurstonNorm.Proofs.CrossingEuler
import Canon.Manifold3.ThurstonNorm.Proofs.JunkSwap.CrossingBox
import Canon.Manifold3.ThurstonNorm.Proofs.JunkSwap.Rise
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerComponents

/-!
# Euler characteristics in the box

An open and closed part of the crossing has an Euler characteristic.  Over such a part a set cut
out of the box by a contractible set of phases has the same, and a set cut out by an arc has it
and, off the square of the window, twice it.

## Main definitions

* `Manifold3.JunkSwap.boxPart`, `Manifold3.JunkSwap.IsCrossingPart`

## Main results

* `Manifold3.JunkSwap.IsCrossingPart.exists_hasEulerChar`
* `Manifold3.JunkSwap.hasEulerChar_boxPart`
-/

noncomputable section

open Set Filter Topology Real Metric
open scoped Manifold ContDiff
open Circle (phase CrossingFlows crossingBox crossingSet angularSpeed realDifferential)

namespace Manifold3.JunkSwap

open Canon

/-- A finite disjoint union of parts closed in it has the sum of their Euler characteristics. -/
theorem hasEulerChar_iUnion_of_isClosed {M : Type} [TopologicalSpace M] {ι : Type*} [Fintype ι]
    {Z : Set M} (A : ι → Set M) (hZ : Z = ⋃ k, A k)
    (hA : ∀ k, IsClosed (Subtype.val ⁻¹' A k : Set Z))
    (hd : Pairwise fun k l => Disjoint (A k) (A l)) (c : ι → ℤ)
    (h : ∀ k, HasEulerChar (A k) (c k)) : HasEulerChar Z (∑ k, c k) := by
  classical
  set B : ι → Set Z := fun k => Subtype.val ⁻¹' A k with hB
  have hopen : ∀ k, IsOpen (B k) := fun k => by
    have e : (B k)ᶜ = ⋃ l ∈ {l | l ≠ k}, B l := by
      ext x
      simp only [mem_compl_iff, mem_iUnion, exists_prop, mem_ofPred_eq]
      refine ⟨fun hx => ?_, fun ⟨l, hl, hx⟩ hx' => (hd hl).le_bot ⟨hx, hx'⟩⟩
      obtain ⟨l, hl⟩ := mem_iUnion.1 (hZ.subset x.2)
      exact ⟨l, fun e => hx (e ▸ hl), hl⟩
    exact isClosed_compl_iff.1 (e ▸ (Set.toFinite _).isClosed_biUnion fun l _ => hA l)
  have hsub : ∀ k, A k ⊆ Z := fun k => hZ ▸ subset_iUnion A k
  have hu := HasEulerChar.iUnion_sum B hopen Finset.univ
    (fun k _ l _ hne => (hd hne).preimage _) c fun k _ => (h k).of_homeomorph
      ((Homeomorph.setCongr (inter_eq_right.2 (hsub k)).symm).trans
        (interSubtypeHomeomorph Z (A k)).symm)
  refine hu.of_homeomorph ((Homeomorph.setCongr (eq_univ_of_forall fun x => ?_)).trans
    (Homeomorph.Set.univ Z))
  obtain ⟨l, hl⟩ := mem_iUnion.1 (hZ.subset x.2)
  exact mem_iUnion₂.2 ⟨l, Finset.mem_univ l, hl⟩

/-- A set open and closed in a subspace with an Euler characteristic has one. -/
theorem exists_hasEulerChar_of_isClopen {M : Type} [TopologicalSpace M] {Y X : Set M} (hXY : X ⊆ Y)
    (hX : IsClopen (Subtype.val ⁻¹' X : Set Y)) {y : ℤ} (hy : HasEulerChar Y y) :
    ∃ x, HasEulerChar X x := by
  set U : Set Y := Subtype.val ⁻¹' X
  have : IsEmpty ↥(U ∩ Uᶜ) := (isEmpty_subtype _).2 fun x hx => hx.2 hx.1
  obtain ⟨x, hx⟩ := hy.exists_of_cover hX.isOpen hX.compl.isOpen (union_compl_self U)
    hasEulerChar_of_isEmpty
  exact ⟨x, hx.of_homeomorph ((interSubtypeHomeomorph Y X).trans
    (Homeomorph.setCongr (inter_eq_right.2 hXY)))⟩

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  {f g : C(N, Circle)} {r w δ : ℝ}

/-- An open and closed part of the crossing. -/
structure IsCrossingPart (f g : C(N, Circle)) (K : Set N) : Prop where
  subset : K ⊆ crossingSet f g
  isClopen : IsClopen (Subtype.val ⁻¹' K : Set (crossingSet f g))

/-- The points of the box about the phase `δ` over `K` with phases in `Q`. -/
def boxPart (D : CrossingFlows f g r) (δ : ℝ) (K : Set N) (Q : Set (ℝ × ℝ)) : Set N :=
  {x | x ∈ {y : N | |phase f y - δ| < r / 2 ∧ |phase g y| < r / 2} ∧ D.foot x ∈ K ∧
    (phase f x - δ, phase g x) ∈ Q}

omit [ChartedSpace (EuclideanHalfSpace 3) N] in
theorem isClosed_crossingSet (f g : C(N, Circle)) : IsClosed (crossingSet f g) :=
  (isClosed_eq f.continuous continuous_const).inter (isClosed_eq g.continuous continuous_const)

omit [ChartedSpace (EuclideanHalfSpace 3) N] in
theorem IsCrossingPart.isClosed {K : Set N} (hK : IsCrossingPart f g K) : IsClosed K := by
  have h :=
    (isClosed_crossingSet f g).isClosedEmbedding_subtypeVal.isClosedMap _ hK.isClopen.isClosed
  rwa [Subtype.image_preimage_coe, inter_eq_right.2 hK.subset] at h

omit [ChartedSpace (EuclideanHalfSpace 3) N] in
theorem isCrossingPart_crossingSet (f g : C(N, Circle)) :
    IsCrossingPart f g (crossingSet f g) :=
  ⟨Subset.rfl, by rw [Subtype.coe_preimage_self]; exact isClopen_univ⟩

variable [T2Space N] [CompactSpace N] [IsManifold (𝓡∂ 3) ∞ N]

/-- An open and closed part of the crossing has an Euler characteristic. -/
theorem IsCrossingPart.exists_hasEulerChar (D : CrossingFlows f g r)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (f y : ℂ))
    (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (g y : ℂ)) {K : Set N}
    (hK : IsCrossingPart f g K) : ∃ k, HasEulerChar K k := by
  have : LocallyCompactSpace (EuclideanHalfSpace 3) := (𝓡∂ 3).locallyCompactSpace
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0})
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) N
  have hC : IsClosed (crossingSet f g \ K) := by
    have h := (isClosed_crossingSet f g).isClosedEmbedding_subtypeVal.isClosedMap _
      hK.isClopen.compl.isClosed
    rwa [← preimage_compl, Subtype.image_preimage_coe, ← sdiff_eq] at h
  set U : Set N := crossingBox f g r ∩ (crossingSet f g \ K)ᶜ with hU
  have hfu : ∀ x ∈ U, |phase f x| < 1 / 2 := fun x hx => D.abs_lt_half hx.1.1
  have hgu : ∀ x ∈ U, |phase g x| < 1 / 2 := fun x hx => D.abs_lt_half hx.1.2
  refine exists_hasEulerChar_pairLevel (U := U) (f := phase f) (g := phase g)
    ((Circle.isOpen_crossingBox f g r).inter hC.isOpen_compl)
    (fun x hx => (Circle.contMDiffAt_phase hf (hfu x hx)).contMDiffWithinAt)
    (fun x hx => (Circle.contMDiffAt_phase hg (hgu x hx)).contMDiffWithinAt)
    (C := K) ?_ hK.isClosed.isCompact fun x hx s t => ?_
  · ext x
    simp only [hU, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, Circle.phase_eq_zero_iff,
      Set.mem_sdiff, crossingSet, crossingBox]
    constructor
    · intro hx
      obtain ⟨h1, h2⟩ := hK.subset hx
      rw [Circle.phase_eq_zero_iff.2 h1, Circle.phase_eq_zero_iff.2 h2, abs_zero]
      exact ⟨⟨⟨D.pos, D.pos⟩, fun h => h.2 hx⟩, h1, h2⟩
    · rintro ⟨⟨-, h⟩, h1, h2⟩
      by_contra hx
      exact h ⟨⟨h1, h2⟩, hx⟩
  · obtain ⟨h1, h2⟩ := hK.subset hx
    have hu : |phase f x| < r := by rw [Circle.phase_eq_zero_iff.2 h1, abs_zero]; exact D.pos
    have hv : |phase g x| < r := by rw [Circle.phase_eq_zero_iff.2 h2, abs_zero]; exact D.pos
    refine ⟨(2 * π * s) • D.left.field x + (2 * π * t) • D.right.field x, fun hb => ?_, ?_, ?_⟩
    · have hb' : (𝓡∂ 3).IsBoundaryPoint x := hb
      simp [D.left.tangent x hb', D.right.tangent x hb']
    · show realDifferential (𝓡∂ 3) (phase f) x _ = s
      rw [Circle.realDifferential_phase hf (D.abs_lt_half hu), Circle.angularSpeed_add,
        Circle.angularSpeed_smul, Circle.angularSpeed_smul, D.left.speed_fst x hu,
        D.right.speed_snd x ⟨hv, hu⟩]
      field_simp
      ring
    · show realDifferential (𝓡∂ 3) (phase g) x _ = t
      rw [Circle.realDifferential_phase hg (D.abs_lt_half hv), Circle.angularSpeed_add,
        Circle.angularSpeed_smul, Circle.angularSpeed_smul, D.left.speed_snd x ⟨hu, hv⟩,
        D.right.speed_fst x hv]
      field_simp
      ring

omit [T2Space N] [CompactSpace N] [IsManifold (𝓡∂ 3) ∞ N] in
/-- A set cut out of the box over a part of the crossing is the part times the phases. -/
theorem hasEulerChar_boxPart (D : CrossingFlows f g r) (hδ : |δ| ≤ r / 2) {K : Set N}
    (hK : K ⊆ crossingSet f g) {Q : Set (ℝ × ℝ)} {k : ℤ}
    (hk : HasEulerChar (K × ↥(Q ∩ ball (0 : ℝ × ℝ) (r / 2))) k) :
    HasEulerChar (boxPart D δ K Q) k := by
  obtain ⟨e, he2, he1⟩ := D.exists_shiftBox (δ := δ) (R := r / 2) (by linarith)
  have hball : ∀ q : ↥(Q ∩ ball (0 : ℝ × ℝ) (r / 2)), (q : ℝ × ℝ) ∈ ball (0 : ℝ × ℝ) (r / 2) :=
    fun q => q.2.2
  have hpt : ∀ (c : K) (q : ↥(Q ∩ ball (0 : ℝ × ℝ) (r / 2))),
      D.foot (e.symm (⟨c, hK c.2⟩, ⟨q, hball q⟩)) = c ∧
        (phase f (e.symm (⟨c, hK c.2⟩, ⟨q, hball q⟩) : N) - δ,
          phase g (e.symm (⟨c, hK c.2⟩, ⟨q, hball q⟩) : N)) = (q : ℝ × ℝ) := fun c q => by
    rw [← he1, ← he2, e.apply_symm_apply]
    exact ⟨rfl, rfl⟩
  refine hk.of_homeomorph
    { toFun := fun p => ⟨e.symm (⟨p.1, hK p.1.2⟩, ⟨p.2, hball p.2⟩),
        (e.symm (⟨p.1, hK p.1.2⟩, ⟨p.2, hball p.2⟩)).2,
        (hpt p.1 p.2).1.symm ▸ p.1.2, (hpt p.1 p.2).2.symm ▸ p.2.2.1⟩
      invFun := fun x => (⟨(e ⟨x, x.2.1⟩).1, by rw [he1]; exact x.2.2.1⟩,
        ⟨(e ⟨x, x.2.1⟩).2, by rw [he2]; exact x.2.2.2, (e ⟨x, x.2.1⟩).2.2⟩)
      left_inv := fun p => by simp
      right_inv := fun x => Subtype.ext (by simp)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

end Manifold3.JunkSwap

end
