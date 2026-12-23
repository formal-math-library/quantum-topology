import Canon.Lemmas.VonNeumann.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# Suprema of projections in a von Neumann algebra

A set of projections of a von Neumann algebra has a least projection above it in the algebra, and
the finite partial sums of an orthogonal family converge strongly to it.

## Main results

* `VonNeumannAlgebra.exists_supProjection`: the least projection above a set of projections.
* `VonNeumannAlgebra.exists_finset_norm_apply_sub_sum_lt`: strong convergence of the partial
  sums of an orthogonal family.
* `VonNeumannAlgebra.exists_isStarProjection_maximal`: maximal orthogonal families.
-/

open scoped InnerProductSpace

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A least projection above a set `P` of operators: it fixes their ranges, and every projection
that does fixes its range. -/
structure IsSupProjection (P : Set (H →L[ℂ] H)) (e : H →L[ℂ] H) : Prop where
  /-- It is a projection. -/
  isStarProjection : IsStarProjection e
  /-- It fixes the ranges. -/
  mul_eq : ∀ p ∈ P, e * p = p
  /-- Its range is the closed span of the ranges. -/
  apply_mem : ∀ v, e v ∈ (Submodule.span ℂ {w : H | ∃ p ∈ P, ∃ u, w = p u}).topologicalClosure

/-- An operator fixing all the ranges fixes the range of the supremum. -/
theorem IsSupProjection.mul_eq_of_forall {P : Set (H →L[ℂ] H)} {e : H →L[ℂ] H}
    (he : IsSupProjection P e) {f : H →L[ℂ] H} (hf : ∀ p ∈ P, f * p = p) : f * e = e := by
  refine ContinuousLinearMap.ext fun v => ?_
  refine Set.EqOn.closure (f := f) (g := id) (fun d hd => ?_) f.continuous continuous_id
    (he.apply_mem v)
  refine LinearMap.eqOn_span (f := f.toLinearMap) (g := LinearMap.id) ?_ hd
  rintro _ ⟨p, hp, u, rfl⟩
  exact congrArg (fun T : H →L[ℂ] H => T u) (hf p hp)

/-- A set of projections of a von Neumann algebra has a supremum in the algebra. -/
theorem exists_supProjection (M : VonNeumannAlgebra H) {P : Set (H →L[ℂ] H)}
    (hP : ∀ p ∈ P, p ∈ M) : ∃ e ∈ M, IsSupProjection P e := by
  set S := {w : H | ∃ p ∈ P, ∃ u, w = p u}
  set W := (Submodule.span ℂ S).topologicalClosure
  have : CompleteSpace W := (Submodule.span ℂ S).isClosed_topologicalClosure.completeSpace_coe
  refine ⟨W.starProjection, ?_, ⟨isStarProjection_starProjection, fun p hp =>
    ContinuousLinearMap.ext fun u => Submodule.starProjection_eq_self_iff.2
      ((Submodule.span ℂ S).le_topologicalClosure (Submodule.subset_span ⟨p, hp, u, rfl⟩)),
    W.starProjection_apply_mem⟩⟩
  rw [← M.commutant_commutant, mem_commutant_iff]
  have hinv : ∀ y ∈ M.commutant, y * W.starProjection = W.starProjection * y * W.starProjection :=
    fun y hy => ContinuousLinearMap.ext fun v => by
      refine (Submodule.starProjection_eq_self_iff.2 ?_).symm
      have h2 : Set.MapsTo y (Submodule.span ℂ S : Set H) (Submodule.span ℂ S : Set H) :=
        fun w hw => (Submodule.span_le.2 (by
          rintro _ ⟨p, hp, u, rfl⟩
          exact Submodule.subset_span ⟨p, hp, y u,
            congrArg (fun T : H →L[ℂ] H => T u) (mem_commutant_iff.1 hy p (hP p hp)).symm⟩) :
          Submodule.span ℂ S ≤ (Submodule.span ℂ S).comap y.toLinearMap) hw
      exact h2.closure y.continuous (W.starProjection_apply_mem v)
  intro y hy
  have h3 := congrArg star (hinv _ (star_mem hy))
  simp only [star_mul, star_star, (isSelfAdjoint_starProjection W).star_eq, ← mul_assoc] at h3
  rw [hinv y hy, ← h3]

/-- A finite sum of orthogonal projections is a projection, which fixes each of them. -/
theorem isStarProjection_sum {F : Finset (H →L[ℂ] H)} (hp : ∀ p ∈ F, IsStarProjection p)
    (horth : ∀ p ∈ F, ∀ q ∈ F, p ≠ q → p * q = 0) :
    IsStarProjection (∑ p ∈ F, p) ∧ ∀ p ∈ F, (∑ q ∈ F, q) * p = p := by
  have hfix : ∀ p ∈ F, (∑ q ∈ F, q) * p = p := fun p hpF => by
    rw [Finset.sum_mul, Finset.sum_eq_single p (fun q hq hne => horth q hq p hpF hne)
      (fun h => absurd hpF h), (hp p hpF).isIdempotentElem.eq]
  refine ⟨⟨?_, ?_⟩, hfix⟩
  · show (∑ p ∈ F, p) * (∑ p ∈ F, p) = _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl hfix
  · rw [IsSelfAdjoint, star_sum]
    exact Finset.sum_congr rfl fun p hpF => (hp p hpF).isSelfAdjoint.star_eq

/-- The supremum absorbs the finite partial sums. -/
theorem IsSupProjection.mul_sum_eq {P : Set (H →L[ℂ] H)} {e : H →L[ℂ] H}
    (he : IsSupProjection P e) {F : Finset (H →L[ℂ] H)} (hF : ↑F ⊆ P) :
    e * (∑ p ∈ F, p) = ∑ p ∈ F, p := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun p hp => he.mul_eq p (hF hp)

/-- The difference of the supremum and a finite partial sum is a projection. -/
theorem IsSupProjection.isStarProjection_sub_sum {P : Set (H →L[ℂ] H)} {e : H →L[ℂ] H}
    (he : IsSupProjection P e) (hp : ∀ p ∈ P, IsStarProjection p)
    (horth : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → p * q = 0) {F : Finset (H →L[ℂ] H)} (hF : ↑F ⊆ P) :
    IsStarProjection (e - ∑ p ∈ F, p) :=
  (isStarProjection_sum (fun p hpF => hp p (hF hpF))
    (fun p hpF q hqF => horth p (hF hpF) q (hF hqF))).1.sub_of_mul_eq_right he.isStarProjection
    (he.mul_sum_eq hF)

/-- **The partial sums of an orthogonal family converge strongly to its supremum.** -/
theorem exists_finset_norm_apply_sub_sum_lt {P : Set (H →L[ℂ] H)} {e : H →L[ℂ] H}
    (he : IsSupProjection P e) (hp : ∀ p ∈ P, IsStarProjection p)
    (horth : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → p * q = 0) (v : H) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset (H →L[ℂ] H), ↑F ⊆ P ∧
      ∀ G : Finset (H →L[ℂ] H), ↑G ⊆ P → F ⊆ G → ‖e v - (∑ p ∈ G, p) v‖ < ε := by
  classical
  obtain ⟨d, hd, hdist⟩ := Metric.mem_closure_iff.1 (he.apply_mem v) ε hε
  obtain ⟨F, hFP, hFd⟩ : ∃ F : Finset (H →L[ℂ] H), ↑F ⊆ P ∧
      ∀ G : Finset (H →L[ℂ] H), ↑G ⊆ P → F ⊆ G → (∑ p ∈ G, p) d = d := by
    change d ∈ Submodule.span ℂ _ at hd
    clear hdist
    induction hd using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨p, hpP, u, rfl⟩ := hw
      refine ⟨{p}, by simpa using hpP, fun G hGP hG => ?_⟩
      exact congrArg (fun T : H →L[ℂ] H => T u) ((isStarProjection_sum
        (fun q hq => hp q (hGP hq)) (fun q hq r hr => horth q (hGP hq) r (hGP hr))).2 p
          (hG (Finset.mem_singleton_self p)))
    | zero => exact ⟨∅, by simp, fun G _ _ => map_zero _⟩
    | add a b _ _ ha hb =>
      obtain ⟨F₁, h₁, ha⟩ := ha
      obtain ⟨F₂, h₂, hb⟩ := hb
      refine ⟨F₁ ∪ F₂, by simpa using ⟨h₁, h₂⟩, fun G hGP hG => ?_⟩
      rw [map_add, ha G hGP (Finset.union_subset_left hG),
        hb G hGP (Finset.union_subset_right hG)]
    | smul c a _ ha =>
      obtain ⟨F₁, h₁, ha⟩ := ha
      exact ⟨F₁, h₁, fun G hGP hG => by rw [map_smul, ha G hGP hG]⟩
  refine ⟨F, hFP, fun G hGP hG => ?_⟩
  set q := ∑ p ∈ G, p
  have hq : IsStarProjection q := (isStarProjection_sum (fun p hpG => hp p (hGP hpG))
    (fun p hpG r hrG => horth p (hGP hpG) r (hGP hrG))).1
  have hqe : q * e = q := by
    have := congrArg star (he.mul_sum_eq hGP)
    rwa [star_mul, he.isStarProjection.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq] at this
  have heq : e v - q v = (1 - q) (e v - d) := by
    rw [sub_apply, one_apply_eq_self, map_sub, hFd G hGP hG, ← mul_apply_eq_comp, hqe]
    abel
  rw [heq]
  refine lt_of_le_of_lt (((1 - q).le_opNorm _).trans ?_) (dist_eq_norm (e v) d ▸ hdist)
  exact mul_le_of_le_one_left (norm_nonneg _) (IsStarProjection.norm_le _ hq.one_sub)

/-- There is a maximal orthogonal family of nonzero projections with a given property. -/
theorem exists_isStarProjection_maximal (R : (H →L[ℂ] H) → Prop) :
    ∃ P : Set (H →L[ℂ] H), (∀ p ∈ P, IsStarProjection p ∧ R p) ∧
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → p * q = 0) ∧
      ∀ g, IsStarProjection g → R g → (∀ p ∈ P, g * p = 0) → g = 0 := by
  obtain ⟨P, hP⟩ := zorn_subset {P : Set (H →L[ℂ] H) | (∀ p ∈ P, IsStarProjection p ∧ R p) ∧
      ∀ p ∈ P, ∀ q ∈ P, p ≠ q → p * q = 0} fun c hc hch => by
    refine ⟨⋃₀ c, ⟨fun p ⟨s, hs, hps⟩ => (hc hs).1 p hps, ?_⟩, fun s hs =>
      Set.subset_sUnion_of_mem hs⟩
    rintro p ⟨s, hs, hps⟩ q ⟨t, ht, hqt⟩ hne
    rcases hch.total hs ht with h | h
    · exact (hc ht).2 p (h hps) q hqt hne
    · exact (hc hs).2 p hps q (h hqt) hne
  refine ⟨P, hP.prop.1, hP.prop.2, fun g hg hR horth => ?_⟩
  have horth' : ∀ p ∈ P, p * g = 0 := fun p hp => by
    have := congrArg star (horth p hp)
    rwa [star_mul, star_zero, hg.isSelfAdjoint.star_eq,
      (hP.prop.1 p hp).1.isSelfAdjoint.star_eq] at this
  have hmem : insert g P ⊆ P := hP.2 ⟨fun p hp => by
      rcases hp with rfl | hp
      · exact ⟨hg, hR⟩
      · exact hP.prop.1 p hp, fun p hp q hq hne => by
      rcases hp with rfl | hp <;> rcases hq with rfl | hq
      · exact absurd rfl hne
      · exact horth q hq
      · exact horth' p hp
      · exact hP.prop.2 p hp q hq hne⟩ (Set.subset_insert g P)
  exact hg.isIdempotentElem.eq.symm.trans (horth g (hmem (Set.mem_insert g P)))

end VonNeumannAlgebra
