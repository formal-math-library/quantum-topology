/-
The open handles of a link trace and the complement of their cocores.
-/
import Canon.Lemmas.RelativeCohomology.DisjointUnion
import Canon.Lemmas.RelativeCohomology.Excision
import Canon.Lemmas.RelativeCohomology.Forget
import Canon.Lemmas.RelativeCohomology.TripleExact
import Canon.Lemmas.SingularCohomology.SphereClass
import Canon.Manifold.SurgeryTrace.Link

/-!
# The cohomology of a link trace relative to its incoming end

In the trace of a surgery along framed `k`-spheres the complement of the cocores of the handles
deforms onto the cylinder, and the cylinder onto the incoming end.  By excision the cohomology
relative to the incoming end is that of the handles relative to their punctured parts, which
vanishes off the degree `k + 1`.

## Main results

* `Manifold.FramedSphere.IsLinkTraceWith.subsingleton_relativeCohomology`.
-/

open scoped Manifold ContDiff unitInterval
open Metric Set Topology AlgebraicTopology

noncomputable section

namespace Manifold.FramedSphere

section Push

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A point of the handle off the cocore pushed towards the attaching region. -/
def pushOut (t : ℝ) (q : E × F) : E × F :=
  (((1 - t) + t * ‖q.1‖⁻¹) • q.1, q.2)

theorem norm_pushOut (t : I) {q : E × F} (h0 : q.1 ≠ 0) :
    ‖(pushOut t q).1‖ = (1 - (t : ℝ)) * ‖q.1‖ + t := by
  have hn : 0 < ‖q.1‖ := norm_pos_iff.2 h0
  rw [pushOut, norm_smul, Real.norm_of_nonneg (add_nonneg (sub_nonneg.2 t.2.2)
    (mul_nonneg t.2.1 (inv_nonneg.2 hn.le))), add_mul, mul_assoc, inv_mul_cancel₀ hn.ne', mul_one]

theorem pushOut_of_norm_eq_one (t : ℝ) {q : E × F} (h1 : ‖q.1‖ = 1) : pushOut t q = q := by
  simp [pushOut, h1]

theorem pushOut_mem [SeminormedAddCommGroup F] (t : I) {q : E × F} (h0 : q.1 ≠ 0)
    (hq : q ∈ closedBall (0 : E) 1 ×ˢ closedBall (0 : F) 1) :
    pushOut t q ∈ closedBall (0 : E) 1 ×ˢ closedBall (0 : F) 1 ∧ (pushOut t q).1 ≠ 0 := by
  have hn : 0 < ‖q.1‖ := norm_pos_iff.2 h0
  have h1 := mem_closedBall_zero_iff.1 hq.1
  refine ⟨⟨mem_closedBall_zero_iff.2 ?_, hq.2⟩, fun h' => ?_⟩
  · rw [norm_pushOut t h0]
    nlinarith [t.2.1, t.2.2]
  · have h2 := norm_pushOut t h0
    rw [h', norm_zero] at h2
    rcases eq_or_lt_of_le t.2.1 with h3 | h3 <;> nlinarith [t.2.2]

end Push

/-- The model of a handle. -/
abbrev closedHandle (k m : ℕ) : Set (EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin m)) :=
  closedBall 0 1 ×ˢ closedBall 0 1

/-- The model of an open handle, which does not meet the attaching region. -/
abbrev openHandle (k m : ℕ) : Set (EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin m)) :=
  ball 0 1 ×ˢ closedBall 0 1

theorem openHandle_subset (k m : ℕ) : openHandle k m ⊆ closedHandle k m :=
  prod_mono ball_subset_closedBall subset_rfl

variable {n : ℕ}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {W : Type} [TopologicalSpace W] [T2Space W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  [IsManifold (𝓡∂ (n + 1)) ∞ W]
  {o : Orientation (𝓡 n) M} {k m r : ℕ} {S : Fin r → FramedSphere.Embedding o k m}
  {oN : Orientation (𝓡 n) N} {oW : Orientation (𝓡∂ (n + 1)) W} {j : M ⊕ N → W}
  {c : M × unitInterval → W}
  {h : Fin r → EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin m) → W}

/-- The complement of the cocores of the handles. -/
def cocoreCompl (h : Fin r → EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin m) → W) :
    Set W :=
  {x | ∀ a, ∀ q ∈ closedHandle k m, h a q = x → q.1 ≠ 0}

namespace IsLinkTraceWith

/-- The handles are disjoint and embedded. -/
theorem handle_injective (hS : IsLinkTraceWith S oN oW j c h) {a b : Fin r}
    {p q : EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin m)} (hp : p ∈ closedHandle k m)
    (hq : q ∈ closedHandle k m) (hpq : h a p = h b q) : a = b ∧ p = q := by
  obtain rfl : a = b := by
    by_contra hab
    exact disjoint_left.1 (hS.2.2.2.1 hab) ⟨p, hp, rfl⟩ ⟨q, hq, hpq.symm⟩
  exact ⟨rfl, hS.2.2.1 a hp hq hpq⟩

/-- A point off the cylinder lies in a handle. -/
theorem exists_handle_eq (hS : IsLinkTraceWith S oN oW j c h) {x : W} (hx : x ∉ range c) :
    ∃ a, ∃ q ∈ closedHandle k m, h a q = x := by
  obtain ⟨a, q, hq, hqx⟩ := mem_iUnion.1
    ((hS.2.2.2.2.1.symm ▸ mem_univ x : x ∈ range c ∪ ⋃ a, h a '' closedHandle k m).resolve_left hx)
  exact ⟨a, q, hq, hqx⟩

/-- A point of a handle lies in the cylinder if it is in the attaching region. -/
theorem handle_mem_range_iff (hS : IsLinkTraceWith S oN oW j c h) (a : Fin r)
    {q : EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin m)} (hq : q ∈ closedHandle k m) :
    h a q ∈ range c ↔ ‖q.1‖ = 1 := by
  refine ⟨fun ⟨z, hz⟩ => hS.2.2.2.2.2.2.1 a z q hq hz, fun h1 => ?_⟩
  exact ⟨_, (hS.2.2.2.2.2.1 a (⟨q.1, mem_sphere_zero_iff_norm.2 h1⟩, ⟨q.2, hq.2⟩)).symm⟩

/-- The cylinder misses the cocores. -/
theorem range_subset_cocoreCompl (hS : IsLinkTraceWith S oN oW j c h) :
    range c ⊆ cocoreCompl h := by
  rintro x hx a q hq rfl h0
  have := (hS.handle_mem_range_iff a hq).1 hx
  rw [h0, norm_zero] at this
  exact zero_ne_one this

/-- A handle is closed and embedded. -/
theorem isClosedEmbedding_handle (hS : IsLinkTraceWith S oN oW j c h) (a : Fin r) :
    IsClosedEmbedding fun q : ↥(closedHandle k m) => h a q := by
  have : CompactSpace ↥(closedHandle k m) := isCompact_iff_compactSpace.1
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  exact (hS.2.1 a).domRestrict.isClosedEmbedding (hS.2.2.1 a).injective

/-- The complement of the cocores is open. -/
theorem isOpen_cocoreCompl (hS : IsLinkTraceWith S oN oW j c h) : IsOpen (cocoreCompl h) := by
  have he : cocoreCompl h =
      (⋃ a, (fun q : ↥(closedHandle k m) => h a q) '' {q | q.1.1 = 0})ᶜ := by
    ext x
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    refine ⟨fun hx a ⟨q, hq, hqx⟩ => hx a q q.2 hqx hq, fun hx a q hq hqx h0 => ?_⟩
    exact hx a ⟨⟨q, hq⟩, h0, hqx⟩
  rw [he]
  exact (isClosed_iUnion_of_finite fun a => (hS.isClosedEmbedding_handle a).isClosedMap _
    (isClosed_eq (by fun_prop) continuous_const)).isOpen_compl

/-- **The complement of the cocores deforms onto the cylinder.** -/
theorem exists_deformation (hS : IsLinkTraceWith S oN oW j c h) :
    ∃ H : C(I × ↥(cocoreCompl h), ↥(cocoreCompl h)), (∀ x, H (0, x) = x) ∧
      (∀ t, ∀ x : ↥(cocoreCompl h), (x : W) ∈ range c → H (t, x) = x) ∧
      ∀ x, (H (1, x) : W) ∈ range c := by
  classical
  let F : I × ↥(cocoreCompl h) → W := fun p =>
    if hp : ∃ aq : Fin r × ↥(closedHandle k m), h aq.1 aq.2 = p.2 then
      h hp.choose.1 (pushOut p.1 (hp.choose.2 : _ × _)) else p.2
  have hFe : ∀ (a : Fin r) (q : ↥(closedHandle k m)) (p : I × ↥(cocoreCompl h)), h a q = p.2 →
      F p = h a (pushOut p.1 (q : _ × _)) := fun a q p hq => by
    have hp : ∃ aq : Fin r × ↥(closedHandle k m), h aq.1 aq.2 = p.2 := ⟨(a, q), hq⟩
    obtain ⟨h1, h2⟩ := hS.handle_injective hp.choose.2.2 q.2 (hp.choose_spec.trans hq.symm)
    simp only [F, dif_pos hp]
    rw [h1, h2]
  have hFc : ∀ p : I × ↥(cocoreCompl h), (p.2 : W) ∈ range c → F p = p.2 := fun p hp => by
    by_cases hq : ∃ aq : Fin r × ↥(closedHandle k m), h aq.1 aq.2 = p.2
    · obtain ⟨⟨a, q⟩, hq⟩ := hq
      rw [hFe a q p hq, pushOut_of_norm_eq_one _ ((hS.handle_mem_range_iff a q.2).1 (hq ▸ hp)), hq]
    · simp only [F, dif_neg hq]
  have hcov : ∀ x : ↥(cocoreCompl h), (x : W) ∈ range c ∨
      ∃ (a : Fin r) (q : ↥(closedHandle k m)), h a q = x := fun x =>
    or_iff_not_imp_left.2 fun hx => by
      obtain ⟨a, q, hq, hqx⟩ := hS.exists_handle_eq hx
      exact ⟨a, ⟨q, hq⟩, hqx⟩
  have hF : Continuous F := by
    let P : Option (Fin r) → Set (I × ↥(cocoreCompl h)) := fun o =>
      o.elim {p | (p.2 : W) ∈ range c}
        fun a => {p | (p.2 : W) ∈ range fun q : ↥(closedHandle k m) => h a q}
    have hv : Continuous fun p : I × ↥(cocoreCompl h) => (p.2 : W) :=
      continuous_subtype_val.comp continuous_snd
    refine (locallyFinite_of_finite P).continuous (eq_univ_of_forall fun p => ?_) ?_ ?_
    · rcases hcov p.2 with hp | ⟨a, q, hq⟩
      · exact mem_iUnion.2 ⟨none, hp⟩
      · exact mem_iUnion.2 ⟨some a, q, hq⟩
    · rintro (_ | a)
      · exact hS.1.isClosed_range.preimage hv
      · exact (hS.isClosedEmbedding_handle a).isClosed_range.preimage hv
    rintro (_ | a)
    · exact hv.continuousOn.congr fun p hp => hFc p hp
    rw [continuousOn_iff_continuous_domRestrict]
    let e := (hS.isClosedEmbedding_handle a).isEmbedding.toHomeomorph
    let z : P (some a) → ↥(closedHandle k m) := fun p => e.symm ⟨p.1.2, p.2⟩
    have hz : ∀ p, h a (z p) = (p.1.2 : W) := fun p =>
      congrArg Subtype.val (e.apply_symm_apply ⟨p.1.2, p.2⟩)
    have hzc : Continuous fun p : P (some a) =>
        (z p : EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin m)) :=
      continuous_subtype_val.comp
        (e.symm.continuous.comp ((hv.comp continuous_subtype_val).subtype_mk _))
    have hz0 : ∀ p, (z p).1.1 ≠ 0 := fun p => p.1.2.2 a _ (z p).2 (hz p)
    have ht : Continuous fun p : P (some a) => ((p.1.1 : I) : ℝ) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    have hn : Continuous fun p : P (some a) => ‖(z p).1.1‖⁻¹ :=
      hzc.fst.norm.inv₀ fun p => norm_ne_zero_iff.2 (hz0 p)
    refine ((hS.2.1 a).comp_continuous
      ((((continuous_const.sub ht).add (ht.mul hn)).smul hzc.fst).prodMk hzc.snd)
      fun p => (pushOut_mem p.1.1 (hz0 p) (z p).2).1).congr fun p => ?_
    exact (hFe a (z p) p.1 (hz p)).symm
  have hFV : ∀ p, F p ∈ cocoreCompl h := fun p => by
    rcases hcov p.2 with hp | ⟨a, q, hq⟩
    · rw [hFc p hp]
      exact p.2.2
    · have hm := pushOut_mem p.1 (p.2.2 a q q.2 hq) q.2
      rw [hFe a q p hq]
      rintro b q' hq' hb
      rw [(hS.handle_injective hq' hm.1 hb).2]
      exact hm.2
  refine ⟨⟨fun p => ⟨F p, hFV p⟩, hF.subtype_mk _⟩, fun x => Subtype.ext ?_,
    fun t x hx => Subtype.ext (hFc (t, x) hx), fun x => ?_⟩
  · rcases hcov x with hx | ⟨a, q, hq⟩
    · exact hFc (0, x) hx
    · refine (hFe a q (0, x) hq).trans ?_
      rw [← hq]
      simp [pushOut]
  · rcases hcov x with hx | ⟨a, q, hq⟩
    · show F (1, x) ∈ range c
      rw [hFc (1, x) hx]
      exact hx
    · have h0 := x.2 a q q.2 hq
      show F (1, x) ∈ range c
      rw [hFe a q (1, x) hq, hS.handle_mem_range_iff a (pushOut_mem 1 h0 q.2).1, norm_pushOut 1 h0]
      simp

/-- The cylinder has no cohomology relative to its bottom. -/
theorem subsingleton_cylinder (hS : IsLinkTraceWith S oN oW j c h) (R : Type*) [CommRing R]
    (A : Type*) [AddCommGroup A] [Module R A] (q : ℕ) :
    Subsingleton (relativeCohomology R ↥(range c) A
      (Subtype.val ⁻¹' range fun x : M => c (x, 0)) q) := by
  let d := hS.1.isEmbedding.toHomeomorph
  have hm : ∀ (t : I) (s : I), (1 - (t : ℝ)) * s ∈ I := fun t s =>
    unitInterval.mul_mem ⟨sub_nonneg.2 t.2.2, sub_le_self 1 t.2.1⟩ s.2
  let H : C(I × ↥(range c), ↥(range c)) :=
    ⟨fun p => d ((d.symm p.2).1, ⟨_, hm p.1 (d.symm p.2).2⟩), by fun_prop⟩
  have hbot : ∀ p : ↥(range c), (p : W) ∈ (range fun x : M => c (x, 0)) ↔ (d.symm p).2 = 0 := by
    intro p
    obtain ⟨z, rfl⟩ := d.surjective p
    rw [d.symm_apply_apply]
    refine ⟨fun ⟨x, hx⟩ => ?_, fun hz => ⟨z.1, congrArg c (Prod.ext rfl hz.symm)⟩⟩
    exact congrArg Prod.snd (hS.1.injective hx).symm
  refine relativeCohomology.subsingleton_of_homotopy R A q H (fun x => ?_) (fun t x hx => ?_)
    fun x => (hbot _).2 ?_
  · simp [H]
  · refine (hbot _).2 ?_
    have h0 := (hbot x).1 hx
    simp [H, h0]
  · simp [H]

end IsLinkTraceWith

/-- The open handle off its cocore. -/
abbrev puncturedHandle (k m : ℕ) : Set ↥(openHandle k m) := {p | p.1.1 ≠ 0}

/-- The punctured open handle deforms onto a sphere. -/
theorem exists_homotopic_sphere (k m : ℕ) :
    ∃ (ρ : C(↥(puncturedHandle k m),
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1))
      (l : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1,
        ↥(puncturedHandle k m))),
      (l.comp ρ).Homotopic (ContinuousMap.id _) ∧ ρ.comp l = ContinuousMap.id _ := by
  have hn : ∀ p : ↥(puncturedHandle k m), 0 < ‖p.1.1.1‖ := fun p => norm_pos_iff.2 p.2
  have hc : Continuous fun p : ↥(puncturedHandle k m) => p.1.1.1 := by fun_prop
  let ρ : C(↥(puncturedHandle k m), Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
    ⟨fun p => ⟨‖p.1.1.1‖⁻¹ • p.1.1.1, mem_sphere_zero_iff_norm.2 (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hn p).ne'])⟩,
      ((hc.norm.inv₀ fun p => (hn p).ne').smul hc).subtype_mk _⟩
  have hu : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1,
      ‖(1 / 2 : ℝ) • (u : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1 / 2 := fun u => by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 u.2, mul_one, Real.norm_of_nonneg (by norm_num)]
  let l : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, ↥(puncturedHandle k m)) :=
    ⟨fun u => ⟨⟨((1 / 2 : ℝ) • (u : EuclideanSpace ℝ (Fin (k + 1))), 0),
        mem_ball_zero_iff.2 ((hu u).trans_lt (by norm_num)), mem_closedBall_self zero_le_one⟩,
        norm_ne_zero_iff.1 ((hu u).trans_ne (by norm_num))⟩, by fun_prop⟩
  have hpos : ∀ (s : I) (p : ↥(puncturedHandle k m)),
      0 < (s : ℝ) + (1 - s) / 2 * ‖p.1.1.1‖⁻¹ := fun s p => by
    rcases eq_or_lt_of_le s.2.1 with hs | hs
    · rw [← hs]; simpa using hn p
    · exact add_pos_of_pos_of_nonneg hs
        (mul_nonneg (div_nonneg (sub_nonneg.2 s.2.2) zero_le_two) (inv_nonneg.2 (hn p).le))
  have hmem : ∀ (s : I) (p : ↥(puncturedHandle k m)),
      (((s : ℝ) + (1 - s) / 2 * ‖p.1.1.1‖⁻¹) • p.1.1.1, (s : ℝ) • p.1.1.2) ∈ openHandle k m :=
      fun s p => by
    refine ⟨mem_ball_zero_iff.2 ?_, mem_closedBall_zero_iff.2 ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (hpos s p).le, add_mul, mul_assoc,
        inv_mul_cancel₀ (hn p).ne', mul_one]
      have h1 := mem_ball_zero_iff.1 p.1.2.1
      rcases eq_or_lt_of_le s.2.1 with hs | hs
      · rw [← hs]; norm_num
      · nlinarith [mul_pos hs (sub_pos.2 h1), s.2.2]
    · rw [norm_smul, Real.norm_of_nonneg s.2.1]
      exact mul_le_one₀ s.2.2 (norm_nonneg _) (mem_closedBall_zero_iff.1 p.1.2.2)
  have hs : Continuous fun q : I × ↥(puncturedHandle k m) => (q.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hK : Continuous fun q : I × ↥(puncturedHandle k m) =>
      (((q.1 : ℝ) + (1 - q.1) / 2 * ‖q.2.1.1.1‖⁻¹) • q.2.1.1.1, (q.1 : ℝ) • q.2.1.1.2) :=
    ((hs.add (((continuous_const.sub hs).div_const 2).mul
      ((hc.comp continuous_snd).norm.inv₀ fun q => (hn q.2).ne'))).smul
      (hc.comp continuous_snd)).prodMk (hs.smul (by fun_prop))
  refine ⟨ρ, l, ⟨⟨⟨fun q => ⟨⟨_, hmem q.1 q.2⟩, smul_ne_zero (hpos q.1 q.2).ne' q.2.2⟩,
    (hK.subtype_mk _).subtype_mk _⟩, fun p => Subtype.ext (Subtype.ext ?_),
    fun p => Subtype.ext (Subtype.ext ?_)⟩⟩, ContinuousMap.ext fun u => Subtype.ext ?_⟩
  · show ((((0 : I) : ℝ) + (1 - ((0 : I) : ℝ)) / 2 * ‖p.1.1.1‖⁻¹) • p.1.1.1,
      ((0 : I) : ℝ) • p.1.1.2) = ((1 / 2 : ℝ) • (‖p.1.1.1‖⁻¹ • p.1.1.1), 0)
    rw [smul_smul, Set.Icc.coe_zero, zero_smul, zero_add, sub_zero]
  · simp
  · show ‖(1 / 2 : ℝ) • (u : EuclideanSpace ℝ (Fin (k + 1)))‖⁻¹ •
      ((1 / 2 : ℝ) • (u : EuclideanSpace ℝ (Fin (k + 1)))) = u
    rw [hu, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]

/-- The punctured open handle has the cohomology of the sphere. -/
theorem subsingleton_puncturedHandle (R : Type*) [CommRing R] {k m q : ℕ} (hq : q ≠ 0)
    (hqk : q ≠ k) : Subsingleton (singularCohomologyB R
      ↥(puncturedHandle k m) R q) := by
  obtain ⟨ρ, l, hl, -⟩ := exists_homotopic_sphere k m
  obtain ⟨x, e, hx⟩ := exists_isSphereClass_sphere R k
  have := hx.subsingleton hq hqk
  refine subsingleton_of_forall_eq 0 fun β => ?_
  rw [← LinearMap.id_apply (R := R) β, ← singularCohomologyB.map_id R R q,
    ← singularCohomologyB.map_eq_of_homotopic R R q hl, ← singularCohomologyB.map_map,
    Subsingleton.elim (singularCohomologyB.map R R q l β) 0, map_zero]

/-- The open handle has no cohomology relative to its punctured part off the degree `k + 1`. -/
theorem subsingleton_relativeCohomology_handle (R : Type*) [CommRing R] {k m q : ℕ}
    (hqk : q + 1 ≠ k) : Subsingleton (relativeCohomology R ↥(openHandle k m) R
      (puncturedHandle k m) (q + 2)) := by
  have hconv : Convex ℝ (openHandle k m) := (convex_ball _ 1).prod (convex_closedBall 0 1)
  have : ContractibleSpace ↥(openHandle k m) :=
    hconv.contractibleSpace ⟨0, mem_ball_self one_pos, mem_closedBall_self zero_le_one⟩
  have := subsingleton_singularCohomology_of_contractibleSpace (R := R) (A := R)
    (X := ↥(openHandle k m)) (n := q + 2) (by omega)
  have := subsingleton_puncturedHandle R (m := m) (Nat.succ_ne_zero q) hqk
  have hid : MapsTo (ContinuousMap.id ↥(openHandle k m)) ∅ (puncturedHandle k m) :=
    mapsTo_empty _ _
  have : Subsingleton (relativeCohomology R ↥(puncturedHandle k m) R
      (Subtype.val ⁻¹' (∅ : Set ↥(openHandle k m))) (q + 1)) :=
    (relativeCohomology.forget_injective_of_eq_empty R R preimage_empty _).subsingleton
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨y, rfl⟩ := relativeCohomology.exists_connecting_eq_of_map_id_eq_zero R R (q + 1) hid x
    ((relativeCohomology.forget_injective_of_eq_empty R R rfl _) (Subsingleton.elim _ _))
  rw [Subsingleton.elim y 0, map_zero]

variable {n : ℕ}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {W : Type} [TopologicalSpace W] [T2Space W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  [IsManifold (𝓡∂ (n + 1)) ∞ W]
  {o : Orientation (𝓡 n) M} {k m r : ℕ} {S : Fin r → FramedSphere.Embedding o k m}
  {oN : Orientation (𝓡 n) N} {oW : Orientation (𝓡∂ (n + 1)) W} {j : M ⊕ N → W}
  {c : M × unitInterval → W}
  {h : Fin r → EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin m) → W}

namespace IsLinkTraceWith

/-- The open handles inside the trace. -/
def handles (hS : IsLinkTraceWith S oN oW j c h) : C((_ : Fin r) × ↥(openHandle k m), W) :=
  ⟨fun p => h p.1 p.2, continuous_sigma fun a =>
    ((hS.2.1 a).mono (openHandle_subset k m)).domRestrict⟩

/-- The open handles are the complement of the cylinder. -/
theorem range_handles (hS : IsLinkTraceWith S oN oW j c h) : range hS.handles = (range c)ᶜ := by
  ext x
  constructor
  · rintro ⟨⟨a, q⟩, rfl⟩ hx
    exact (mem_ball_zero_iff.1 q.2.1).ne
      ((hS.handle_mem_range_iff a (openHandle_subset k m q.2)).1 hx)
  · intro hx
    obtain ⟨a, q, hq, rfl⟩ := hS.exists_handle_eq hx
    exact ⟨⟨a, q, mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hq.1)
      fun h1 => hx ((hS.handle_mem_range_iff a hq).2 h1)), hq.2⟩, rfl⟩

/-- The open handles are embedded openly. -/
theorem isOpenEmbedding_handles (hS : IsLinkTraceWith S oN oW j c h) :
    IsOpenEmbedding hS.handles := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap hS.handles.continuous ?_
    (isOpenMap_sigma.2 fun a => ?_)
  · rintro ⟨a, p⟩ ⟨b, q⟩ hpq
    obtain ⟨rfl, hq⟩ := hS.handle_injective (openHandle_subset k m p.2)
      (openHandle_subset k m q.2) hpq
    rw [Subtype.ext hq]
  · have he : IsEmbedding fun q : ↥(openHandle k m) => h a q :=
      (hS.isClosedEmbedding_handle a).isEmbedding.comp
        (IsEmbedding.inclusion (openHandle_subset k m))
    refine (IsOpenEmbedding.mk he ?_).isOpenMap
    have heq : range (fun q : ↥(openHandle k m) => h a q) = (range c ∪
        ⋃ b ∈ {b | b ≠ a}, range fun q : ↥(closedHandle k m) => h b q)ᶜ := by
      ext x
      constructor
      · rintro ⟨q, rfl⟩ (hx | hx)
        · exact hS.range_handles.subset ⟨⟨a, q⟩, rfl⟩ hx
        · obtain ⟨b, hb, p, hp⟩ := mem_iUnion₂.1 hx
          exact hb (hS.handle_injective p.2 (openHandle_subset k m q.2) hp).1
      · intro hx
        obtain ⟨⟨b, q⟩, rfl⟩ := hS.range_handles.ge fun h' => hx (Or.inl h')
        obtain rfl : b = a := by
          by_contra hb
          exact hx (Or.inr (mem_iUnion₂.2 ⟨b, hb, ⟨q, openHandle_subset k m q.2⟩, rfl⟩))
        exact ⟨q, rfl⟩
    rw [heq]
    exact (hS.1.isClosed_range.union ((Set.toFinite _).isClosed_biUnion fun b _ =>
      (hS.isClosedEmbedding_handle b).isClosed_range)).isOpen_compl

/-- A point of an open handle lies off the cocores if it lies off its own. -/
theorem handles_mem_cocoreCompl_iff (hS : IsLinkTraceWith S oN oW j c h) (a : Fin r)
    (q : ↥(openHandle k m)) :
    hS.handles ⟨a, q⟩ ∈ cocoreCompl h ↔ q ∈ puncturedHandle k m := by
  refine ⟨fun hq => hq a q (openHandle_subset k m q.2) rfl, fun h0 b p hp hpq => ?_⟩
  rw [(hS.handle_injective hp (openHandle_subset k m q.2) hpq).2]
  exact h0

/-- **The cohomology of a link trace relative to its incoming end** vanishes in the degrees two
and more, except in the dimension of the cores if there are any. -/
theorem subsingleton_relativeCohomology (hS : IsLinkTraceWith S oN oW j c h) (R : Type*)
    [CommRing R] {q : ℕ} (hqk : r ≠ 0 → q + 1 ≠ k) :
    Subsingleton (relativeCohomology R W R (range fun x : M => c (x, 0)) (q + 2)) := by
  have hbot : MapsTo (ContinuousMap.id W) (range fun x : M => c (x, 0)) (range c) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, rfl⟩
  have : Subsingleton (relativeCohomology R W R (cocoreCompl h) (q + 2)) := by
    have hUV : interior (range hS.handles) ∪ interior (cocoreCompl h) = univ := by
      rw [hS.isOpenEmbedding_handles.isOpen_range.interior_eq,
        hS.isOpen_cocoreCompl.interior_eq, hS.range_handles]
      exact eq_univ_of_forall fun x =>
        (em (x ∈ range c)).symm.imp_right fun hx => hS.range_subset_cocoreCompl hx
    refine subsingleton_of_forall_eq 0 fun x => ?_
    refine (relativeCohomology.bijective_map_excision R R hS.handles
      hS.isOpenEmbedding_handles.isEmbedding _ hUV (q + 2) (mapsTo_preimage _ _)).1 ?_
    rw [map_zero]
    refine relativeCohomology.eq_zero_of_forall_map_sigmaMk_eq_zero fun a => ?_
    have := subsingleton_relativeCohomology_handle R (m := m) (hqk a.pos.ne')
    have he : Sigma.mk a ⁻¹' (hS.handles ⁻¹' cocoreCompl h) = puncturedHandle k m :=
      ext fun p => hS.handles_mem_cocoreCompl_iff a p
    rw [← he] at this
    exact Subsingleton.elim _ _
  obtain ⟨H, h0, hc, h1⟩ := hS.exists_deformation
  have : Subsingleton (relativeCohomology R W R (range c) (q + 2)) :=
    (relativeCohomology.bijective_map_id_of_subsingleton R R (fun p =>
      relativeCohomology.subsingleton_of_homotopy R R (S := Subtype.val ⁻¹' range c) p H h0
        (fun t x hx => by
          rw [hc t x hx]
          exact hx) h1) (q + 2) hS.range_subset_cocoreCompl).surjective.subsingleton
  exact (relativeCohomology.bijective_map_id_of_subsingleton R R
    (fun q => hS.subsingleton_cylinder R R q) (q + 2) hbot).surjective.subsingleton

end IsLinkTraceWith

end Manifold.FramedSphere
