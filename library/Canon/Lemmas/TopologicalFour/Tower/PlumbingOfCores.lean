/-
Thin copies of pieces whose cores meet at centres of exchanged discs are plumbed.
-/
import Canon.Lemmas.TopologicalFour.Tower.ParallelCopy
import Canon.Lemmas.TopologicalFour.Tower.PlumbingLocalInjective
import Canon.Lemmas.TopologicalFour.Tower.PlumbingRadius

/-!
# Plumbings from cores

To plumb finitely many tubes it suffices to control their cores: if the cores meet only at the
centres of pairs of discs over which base and fibre are exchanged, then the copies of every small
radius about the cores form a plumbed family, with the discs scaled by that radius, and their
blocks lie in any prescribed neighbourhoods of the cores.

## Main results

* `TopologicalFour.eventually_exists_plumbing`: thin copies are plumbed.
* `TopologicalFour.FramedPiece.eventually_block_copy_subset`: thin blocks are close to the core.
-/

open scoped Manifold ContDiff
open Set Metric Topology Filter

noncomputable section

namespace TopologicalFour

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M]

/-- The thin blocks of a piece lie in any given neighbourhood of its core. -/
theorem FramedPiece.eventually_block_copy_subset (P : FramedPiece M) {U : Set M}
    (hU : ∀ s, U ∈ 𝓝 (P.core s)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ hr : 0 < r, (P.copy 0 r hr).block ⊆ U := by
  have := P.surface.isOfType.compactSpace
  filter_upwards [eventually_image_subset (S := fun _ : Unit => P.carrier) (t := fun _ => P.tube)
    (i := ()) P.contMDiff_tube.continuous hU] with r hrU hr
  rintro _ ⟨⟨s, a⟩, ⟨-, ha⟩, rfl⟩
  exact hrU ⟨(s, offsetMap 0 r a), ⟨mem_univ s, offsetMap_mem_closedBall 0 hr ha⟩, rfl⟩

variable [T2Space M] {ι : Type*} [Finite ι] {S : ι → Type*} [∀ i, TopologicalSpace (S i)]
  [∀ i, ChartedSpace (EuclideanHalfSpace 2) (S i)]
  [∀ i, CompactSpace (S i)] [∀ i, T2Space (S i)]
  {t : ∀ i, S i × EuclideanSpace ℝ (Fin 2) → M}
  {n : ℕ} {sheet : Fin n → Bool → ι}
  {chart : ∀ k b, EuclideanSpace ℝ (Fin 2) → S (sheet k b)}

omit [IsManifold (𝓡∂ 4) ∞ M] in
/-- **Thin copies are plumbed.**  If the cores of finitely many immersed tubes of compact
surfaces meet only at the centres of pairs of exchanged discs with distinct centres, then for
every small radius `r` the copies of radius `r` about the cores are plumbed along these discs
scaled by `r`. -/
theorem eventually_exists_plumbing
    (ht : ∀ i, ContMDiff ((𝓡∂ 2).prod (𝓡 2)) (𝓡∂ 4) ∞ (t i))
    (ht' : ∀ i p, Function.Injective (mfderiv ((𝓡∂ 2).prod (𝓡 2)) (𝓡∂ 4) (t i) p))
    (hopen : ∀ k b, IsOpenEmbedding (chart k b))
    (hsmooth : ∀ k b, ContMDiff (𝓡 2) (𝓡∂ 2) ∞ (chart k b))
    (hreg : ∀ k b a, Function.Injective (mfderiv (𝓡 2) (𝓡∂ 2) (chart k b) a))
    (hcentre : Function.Injective fun p : Fin n × Bool =>
      (⟨sheet p.1 p.2, chart p.1 p.2 0⟩ : Σ i, S i))
    (hswap : ∀ k, ∀ a ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∀ b ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      t (sheet k false) (chart k false a, b) = t (sheet k true) (chart k true b, a))
    (hcore : ∀ x y : Σ i, S i, t x.1 (x.2, 0) = t y.1 (y.2, 0) →
      x = y ∨ ∃ k b,
      x = ⟨sheet k b, chart k b 0⟩ ∧ y = ⟨sheet k (!b), chart k (!b) 0⟩) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ Q : Plumbing
        fun i (p : S i × EuclideanSpace ℝ (Fin 2)) => t i (p.1, offsetMap 0 r p.2),
      ∀ m b a, ∃ k, (⟨Q.sheet m b, Q.chart m b a⟩ : Σ i, S i) =
        ⟨sheet k b, chart k b (r • a)⟩ := by
  let f : Fin n × Bool → EuclideanSpace ℝ (Fin 2) → Σ i, S i :=
    fun p a => ⟨sheet p.1 p.2, chart p.1 p.2 a⟩
  have hf : ∀ p, Continuous (f p) := fun p =>
    continuous_sigmaMk.comp (hopen p.1 p.2).continuous
  have hdis : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ p q : Fin n × Bool, p ≠ q →
      Disjoint (f p '' closedBall 0 r) (f q '' closedBall 0 r) := by
    refine eventually_all.2 fun p => eventually_all.2 fun q => ?_
    by_cases hpq : p = q
    · exact .of_forall fun r h => absurd hpq h
    obtain ⟨u, v, hu, hv, hpu, hqv, huv⟩ := t2_separation (hcentre.ne hpq)
    obtain ⟨ε, hε, hεU⟩ := Metric.eventually_nhds_iff.1
      (((hf p).continuousAt.eventually_mem (hu.mem_nhds hpu)).and
        ((hf q).continuousAt.eventually_mem (hv.mem_nhds hqv)))
    filter_upwards [Ioo_mem_nhdsGT hε] with r hr _
    refine huv.mono ?_ ?_ <;> rintro _ ⟨a, ha, rfl⟩
    · exact (hεU ((mem_closedBall.1 ha).trans_lt hr.2)).1
    · exact (hεU ((mem_closedBall.1 ha).trans_lt hr.2)).2
  have hloc : ∀ i s, ∃ U ∈ 𝓝 (s, (0 : EuclideanSpace ℝ (Fin 2))), InjOn (t i) U :=
    fun i s => exists_nhds_injOn_of_injective_mfderiv
      ((ht i).contMDiffAt.of_le (by simp)) (ht' i _)
  filter_upwards [hdis, Ioo_mem_nhdsGT one_pos,
    eventually_eq_or_plumbed (fun i => (ht i).continuous) hloc hopen hswap hcore]
    with r hrdis hr1 hrplumb
  have hr : 0 < r := hr1.1
  have hball : ∀ a ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      r • a ∈ closedBall 0 r :=
    fun a ha => by simpa [offsetMap] using offsetMap_mem_closedBall 0 hr ha
  have hinv : ∀ a ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) r,
      ∃ a' ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, r • a' = a := fun a ha => by
    refine ⟨r⁻¹ • a, ?_, smul_inv_smul₀ hr.ne' a⟩
    rw [mem_closedBall_zero_iff] at ha ⊢
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr, mul_one]
    exact ha
  refine ⟨{ count := n
            sheet := sheet
            chart := fun k b a => chart k b (r • a)
            isOpenEmbedding_chart := fun k b =>
              (hopen k b).comp (Homeomorph.smulOfNeZero r hr.ne').isOpenEmbedding
            contMDiff_chart := fun k b =>
              (hsmooth k b).comp (contDiff_id.const_smul r).contMDiff
            injective_mfderiv_chart := fun k b a => injective_mfderiv_comp_of_leftInverse
              (ψ := fun a => r⁻¹ • a)
              ((hsmooth k b).contMDiffAt.mdifferentiableAt (by simp)) (hreg k b _)
              ((contDiff_id.const_smul r).contMDiff.contMDiffAt.mdifferentiableAt
                (n := ∞) (by simp))
              ((contDiff_id.const_smul r⁻¹).contMDiff.contMDiffAt.mdifferentiableAt
                (n := ∞) (by simp))
              fun x => inv_smul_smul₀ hr.ne' x
            disjoint_chart := ?_
            tube_eq := ?_
            eq_or_plumbed := ?_ }, fun m b a => ⟨m, rfl⟩⟩
  · intro p q hpq
    refine (hrdis p q hpq).mono ?_ ?_ <;> rintro _ ⟨a, ha, rfl⟩ <;>
      exact ⟨r • a, hball a ha, rfl⟩
  · intro k a ha b hb
    change t _ (_, 0 + r • b) = t _ (_, 0 + r • a)
    simpa only [zero_add] using hswap k (r • a)
      (closedBall_subset_closedBall hr1.2.le (hball a ha)) (r • b)
      (closedBall_subset_closedBall hr1.2.le (hball b hb))
  · rintro ⟨i, s, u⟩ ⟨j, s', v⟩ hu hv h
    rcases hrplumb ⟨i, s, r • u⟩ ⟨j, s', r • v⟩ (hball u hu) (hball v hv)
        (by
          change t i (s, 0 + r • u) = t j (s', 0 + r • v) at h
          simpa only [zero_add] using h) with hxy | ⟨k, b, a, ha, a', ha', hx, hy⟩
    · left
      obtain ⟨rfl, hxy⟩ := Sigma.mk.inj hxy
      obtain ⟨rfl, huv⟩ := Prod.mk.inj (eq_of_heq hxy)
      obtain rfl : u = v := smul_right_injective _ hr.ne' huv
      rfl
    · right
      obtain ⟨a, ha₁, rfl⟩ := hinv a ha
      obtain ⟨a', ha₁', rfl⟩ := hinv a' ha'
      obtain ⟨rfl, hx⟩ := Sigma.mk.inj hx
      obtain ⟨rfl, hy⟩ := Sigma.mk.inj hy
      obtain ⟨rfl, hu'⟩ := Prod.mk.inj (eq_of_heq hx)
      obtain ⟨rfl, hv'⟩ := Prod.mk.inj (eq_of_heq hy)
      obtain rfl : u = a' := smul_right_injective _ hr.ne' hu'
      obtain rfl : v = a := smul_right_injective _ hr.ne' hv'
      exact ⟨k, b, v, ha₁, u, ha₁', rfl, rfl⟩

end TopologicalFour
