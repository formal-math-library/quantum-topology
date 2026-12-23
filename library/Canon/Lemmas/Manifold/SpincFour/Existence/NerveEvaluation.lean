/-
The integral of the form of a top cocycle on the nerve of any partition of unity.
-/
import Canon.Lemmas.Manifold.CechDeRham.Evaluation
import Canon.Lemmas.Manifold.SpincFour.Existence.SmallTuples
import Canon.Lemmas.SingularCohomology.IntegralClasses

/-!
# Evaluation on the nerve

For a finite partition of unity `σ` a point chooses the member which is largest there; nearby
points then choose members with a common point of their supports.  So an integral top cocycle on
the nerve gives one on nearby tuples, and the integral of its form is the value of that cocycle
on a fundamental cycle of small simplices: both forms are read on the product with a fine
partition, where they differ by the form of a coboundary.

## Main results

* `CechDeRham.IsPartition.prod`: the product of two partitions.
* `CechDeRham.Retract.exists_integral_cochainForm_eq`: the evaluation.
-/

open Set Finset Metric AlgebraicTopology
open scoped Manifold ContDiff Topology

noncomputable section

namespace CechDeRham

/-- The coboundary commutes with homomorphisms of the rings of values. -/
theorem map_coboundary {X R S : Type*} [CommRing R] [CommRing S] {n : ℕ} (φ : R →+* S)
    (c : (Fin n → X) → R) (a : Fin (n + 1) → X) :
    φ (coboundary c a) = coboundary (fun v => φ (c v)) a := by
  simp [coboundary]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {A B : Type*} [Fintype A] [Fintype B] {ρ : A → M → ℝ} {σ : B → M → ℝ}

/-- The product of two partitions. -/
theorem IsPartition.prod (hσ : IsPartition I σ) (hρ : IsPartition I ρ) :
    IsPartition I fun (q : B × A) x => σ q.1 x * ρ q.2 x :=
  ⟨fun q => (hσ.smooth q.1).mul (hρ.smooth q.2), fun x => by
    rw [Fintype.sum_prod_type]
    simp [← Finset.mul_sum, hρ.sum_eq, hσ.sum_eq]⟩

/-- The product refines the first partition. -/
theorem IsPartition.sum_prod_fst [DecidableEq B] (hρ : IsPartition I ρ) (b : B) (x : M) :
    ∑ q ∈ univ.filter (fun q : B × A => q.1 = b), σ q.1 x * ρ q.2 x = σ b x := by
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single b (fun c _ hc => by simp [hc])
    (by simp)]
  simp [← Finset.mul_sum, hρ.sum_eq]

/-- The product refines the second partition. -/
theorem IsPartition.sum_prod_snd [DecidableEq A] (hσ : IsPartition I σ) (a : A) (x : M) :
    ∑ q ∈ univ.filter (fun q : B × A => q.2 = a), σ q.1 x * ρ q.2 x = ρ a x := by
  rw [Finset.sum_filter, Fintype.sum_prod_type_right, Finset.sum_eq_single a
    (fun c _ hc => by simp [hc]) (by simp)]
  simp [← Finset.sum_mul, hσ.sum_eq]

namespace Retract

variable {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M] {m : ℕ}
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M] [IsManifold (𝓡 (m + 1)) ∞ M]

open Manifold in
/-- The integral is additive on smooth forms of top degree. -/
private theorem integral_add_top [Nonempty M] (o : Manifold.Orientation (𝓡 (m + 1)) M)
    {α β : (x : M) → TangentSpace (𝓡 (m + 1)) x [⋀^Fin (m + 1)]→L[ℝ] ℝ}
    (hα : IsSmoothForm (𝓡 (m + 1)) α) (hβ : IsSmoothForm (𝓡 (m + 1)) β) :
    Manifold.integral (𝓡 (m + 1)) o (α + β) =
      Manifold.integral (𝓡 (m + 1)) o α + Manifold.integral (𝓡 (m + 1)) o β := by
  have key : ∀ c : SmoothSimplex (𝓡 (m + 1)) M (m + 1) →₀ ℤ,
      chainIntegral (𝓡 (m + 1)) (α + β) c =
        chainIntegral (𝓡 (m + 1)) α c + chainIntegral (𝓡 (m + 1)) β c := by
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp only [map_zero, add_zero]
    | add f g hf hg =>
      rw [map_add, map_add, map_add, hf, hg]
      exact add_add_add_comm _ _ _ _
    | single σ k =>
      have hσ := σ.integral_add hα hβ
      first
        | rw [chainIntegral_single, chainIntegral_single, chainIntegral_single, hσ, mul_add]
        | rw [chainIntegral_single, chainIntegral_single, chainIntegral_single, hσ, smul_add]
        | simp [chainIntegral, hσ, mul_add]
  have hadd : IsSmoothForm (𝓡 (m + 1)) (α + β) := by
    first
      | exact hα.add hβ
      | exact fun x₀ => (hα x₀).add (hβ x₀)
  obtain ⟨c, -, -, hint⟩ := exists_isFundamentalCycle_integral_eq o
  rw [hint _ hadd, hint _ hα, hint _ hβ, key]

/-- **Evaluation on the nerve.**  For an integral top cochain `Φ` on the index set of a partition
which is a cocycle on the tuples with a common point of their supports there are a choice `u` of
indices and an `η` such that nearby points choose indices with a common point of their supports
and the form of `Φ` integrates to the value of `Φ ∘ u` on fundamental cycles of small
simplices. -/
theorem exists_integral_cochainForm_eq (R : Retract (m + 1) M)
    (o : Manifold.Orientation (𝓡 (m + 1)) M) {B : Type*} [Fintype B] {σ : B → M → ℝ}
    (hσ : IsPartition (𝓡 (m + 1)) σ) (Φ : (Fin (m + 2) → B) → ℤ)
    (hΦ : ∀ v : Fin (m + 3) → B, (∃ x, ∀ i, x ∈ tsupport (σ (v i))) → coboundary Φ v = 0) :
    ∃ η, 0 < η ∧ ∃ u : M → B, (∀ p, p ∈ tsupport (σ (u p))) ∧
      (∀ (k : ℕ) (v : Fin k → M), R.Near η v → ∃ x, ∀ i, x ∈ tsupport (σ (u (v i)))) ∧
      ∀ z : singularChain M (m + 1), Manifold.IsFundamentalCycle o z →
        (∀ τ ∈ z.support, R.IsSmallSimplex η τ) →
          Manifold.integral (𝓡 (m + 1)) o (cochainForm (𝓡 (m + 1)) σ (m + 1) fun v => (Φ v : ℝ)) =
            ((Finsupp.linearCombination ℤ (toSingular (k := m + 1) fun v => Φ (u ∘ v)) z : ℤ) :
              ℝ) := by
  classical
  have : Nonempty M := ⟨R.proj 0⟩
  obtain ⟨x₀⟩ := this
  have hB : Nonempty B := by
    by_contra h
    rw [not_nonempty_iff] at h
    simpa using hσ.sum_eq x₀
  -- the largest member at a point
  have hmax : ∀ p, ∃ b, (Fintype.card B : ℝ)⁻¹ ≤ σ b p := fun p => by
    obtain ⟨b, -, hb⟩ := Finset.exists_max_image univ (fun b => σ b p) univ_nonempty
    refine ⟨b, (inv_le_iff_one_le_mul₀' (by exact_mod_cast Fintype.card_pos)).2 ?_⟩
    calc (1 : ℝ) = ∑ c, σ c p := (hσ.sum_eq p).symm
      _ ≤ ∑ _c : B, σ b p := Finset.sum_le_sum fun c hc => hb c hc
      _ = Fintype.card B * σ b p := by simp
  choose u hu using hmax
  -- nearby points see it in its support
  have hc : ∀ w ∈ range R.emb,
      ContinuousAt (fun q => fun b => σ b (R.proj q)) w := fun w hw =>
    continuousAt_pi.2 fun b => (hσ.smooth b).continuous.continuousAt.comp
      (R.smooth_proj.continuousOn.continuousAt
        (isOpen_thickening.mem_nhds (self_subset_thickening R.radius_pos _ hw)))
  have hcard : (0 : ℝ) < (Fintype.card B : ℝ)⁻¹ := by
    have : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
    positivity
  obtain ⟨η, hη, hηc⟩ := mem_uniformity_dist.1
    ((isCompact_range R.smooth_emb.continuous).uniformContinuousAt_of_continuousAt _ hc
      (dist_mem_uniformity hcard))
  have hmem : ∀ p x, dist (R.emb p) (R.emb x) < η → x ∈ tsupport (σ (u p)) := fun p x hpx => by
    have h := (dist_le_pi_dist _ _ (u p)).trans_lt
      (hηc (a := R.emb p) (b := R.emb x) hpx (mem_range_self p))
    rw [Real.dist_eq, R.proj_emb, R.proj_emb] at h
    refine subset_tsupport _ (Function.mem_support.2 fun h0 => ?_)
    simp only [h0, sub_zero] at h
    exact absurd (hu p) (not_le.2 ((le_abs_self _).trans_lt h))
  have hself : ∀ p, p ∈ tsupport (σ (u p)) := fun p => hmem p p (by rw [dist_self]; exact hη)
  have hcommon : ∀ (k : ℕ) (v : Fin k → M), R.Near η v →
      ∃ x, ∀ i, x ∈ tsupport (σ (u (v i))) := fun k v hv => by
    cases k with
    | zero => exact ⟨x₀, fun i => i.elim0⟩
    | succ k => exact ⟨v 0, fun i => hmem _ _ (hv i 0)⟩
  refine ⟨η, hη, u, hself, hcommon, fun z hz hzs => ?_⟩
  -- the singular cocycle of `Φ ∘ u`
  have hcoc : ∀ v : Fin (m + 3) → M, R.Near η v → coboundary (fun w => Φ (u ∘ w)) v = 0 :=
    fun v hv => by
      rw [coboundary_comp]
      exact hΦ _ (hcommon _ v hv)
  obtain ⟨e, he, hea⟩ := R.exists_cocycle_eq_toSingular (k := m + 1) hη (fun w => Φ (u ∘ w)) hcoc
  obtain ⟨η', hη', hη'R, hstr⟩ := R.exists_isSmallSimplex_straight hη
  set r := min η η' / 2 with hr
  have hrpos : 0 < r := half_pos (lt_min hη hη')
  have hrη : r ≤ η := by rw [hr]; linarith [min_le_left η η']
  have hrη' : 2 * r ≤ η' := by rw [hr]; linarith [min_le_right η η']
  obtain ⟨A, _, q, τ, hτ, hq⟩ := R.exists_isPartition hrpos
  have hreal : singularCoboundary ℝ M ℝ (m + 1) (intCochain e) = 0 :=
    mem_singularCocycles_iff.1 (intCochain_mem_singularCocycles he)
  have hval : Manifold.integral (𝓡 (m + 1)) o (R.form τ q (intCochain e)) =
      ((Finsupp.linearCombination ℤ (toSingular (k := m + 1) fun v => Φ (u ∘ v)) z : ℤ) : ℝ) := by
    have : Nonempty M := ⟨x₀⟩
    rw [R.integral_form o hτ hq (hrη'.trans hη'R) hreal hz, linearCombination_intCochain,
      R.linearCombination_congr_small hea hzs]
  rw [← hval]
  -- both forms on the product partition
  set P : B × A → M → ℝ := fun p x => σ p.1 x * τ p.2 x with hPdef
  have hP := hσ.prod hτ
  set Φr : (Fin (m + 2) → B) → ℝ := fun v => (Φ v : ℝ) with hΦr
  let f : B × A → B := Prod.fst
  let g : B × A → B := fun p => u (q p.2)
  have hg' : R.form τ q (intCochain e) = cochainForm (𝓡 (m + 1)) P (m + 1) fun v => Φr (g ∘ v) := by
    refine Eq.trans ?_
      (cochainForm_comp hP hσ.sum_prod_snd fun a : Fin (m + 2) → A => Φr ((u ∘ q) ∘ a)).symm
    refine funext fun x => cochainForm_congr fun a ha => ?_
    have hnear : R.Near η' (q ∘ a) := (near_of_mem_tsupport R hq ha).mono hrη'
    show ((e (R.straight (q ∘ a)) : ℤ) : ℝ) = (Φ ((u ∘ q) ∘ a) : ℝ)
    rw [hea _ (hstr _ _ hnear)]
    exact congrArg _ (R.pull_toSingular (fun w => Φ (u ∘ w)) (hnear.mono hη'R))
  have hf' : cochainForm (𝓡 (m + 1)) σ (m + 1) Φr =
      cochainForm (𝓡 (m + 1)) P (m + 1) fun v => Φr (f ∘ v) :=
    (cochainForm_comp hP hτ.sum_prod_fst Φr).symm
  have hdiff : cochainForm (𝓡 (m + 1)) P (m + 1) (fun v => Φr (g ∘ v)) =
      cochainForm (𝓡 (m + 1)) P (m + 1) (fun v => Φr (f ∘ v)) +
        Manifold.extDeriv (𝓡 (m + 1)) (cochainForm (𝓡 (m + 1)) P m (prism f g (m + 1) Φr)) := by
    rw [hP.extDeriv_cochainForm, ← cochainForm_add]
    refine funext fun x => cochainForm_congr fun a ha => ?_
    have hs : ∀ i, x ∈ tsupport (σ (a i).1) ∧ x ∈ tsupport (τ (a i).2) := fun i =>
      ⟨tsupport_mul_subset_left (ha i), tsupport_mul_subset_right (ha i)⟩
    have h0 : prism f g (m + 1 + 1) (coboundary Φr) a = 0 := by
      refine prism_eq_zero f g fun w hw => ?_
      refine (map_coboundary (Int.castRingHom ℝ) Φ w).symm.trans ?_
      refine (congrArg _ (hΦ w ⟨x, fun i => ?_⟩)).trans (map_zero _)
      obtain ⟨j, hj | hj⟩ := hw i
      · rw [hj]; exact (hs j).1
      · rw [hj]
        refine hmem _ _ ?_
        rw [dist_comm]
        exact (hq _ x (hs j).2).trans_le hrη
    have hp := coboundary_prism f g Φr a
    rw [h0, add_zero] at hp
    rw [Pi.add_apply, hp, add_sub_cancel]
  have : Nonempty M := ⟨x₀⟩
  show Manifold.integral (𝓡 (m + 1)) o (cochainForm (𝓡 (m + 1)) σ (m + 1) Φr) = _
  rw [hg', hdiff, hf', integral_add_top o (hP.isSmoothForm_cochainForm _)
      (hP.isSmoothForm_cochainForm _).extDeriv,
    Manifold.integral_extDeriv_eq_zero o finrank_euclideanSpace_fin.symm
      (hP.isSmoothForm_cochainForm _), add_zero]

end Retract

end CechDeRham
