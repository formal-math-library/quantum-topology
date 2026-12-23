/-
The complexes of monopole Floer theory at near times.
-/
import Canon.Lemmas.MonopoleFloer.Levels.IntegralMaps
import Canon.Lemmas.MonopoleFloer.Levels.LowDegreeMaps
import Canon.Lemmas.MonopoleFloer.Levels.NearbyValues
import Canon.Lemmas.MonopoleFloer.Levels.PeriodInvariance
import Canon.Lemmas.MonopoleFloer.Levels.TorsionPeriod

/-!
# Complexes at near times

Along a path of data the continuation maps between the complexes at near times hardly raise the
levels, so the complexes are close. If the first Chern class is torsion, they are close in low
degrees only, since the maps are known there.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_forall_isClose`
-/

open Filter Manifold MonopoleFloer MonopoleFloer.LevelComplex Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot

private theorem abs_value_sub_le {D : SliceDatum} {x : MonopoleFloer.Field D.Slice} {k l : ℤ}
    {C M : ℝ} (h : |D.value x k| ≤ C) (hl : |2 * Real.pi ^ 2 * l| ≤ M) :
    |D.value x (k - l)| ≤ C + M := by
  have h1 : D.value x (k - l) = D.value x k - 2 * Real.pi ^ 2 * l := by
    simp only [SliceDatum.value, Int.cast_sub]
    ring
  rw [h1]
  exact (abs_sub _ _).trans (add_le_add h hl)

/-- The generators of low degree have representatives of low degree. -/
private theorem single_mem_chainsUpTo {D : SliceDatum} {m k l : ℤ} {N : ℕ} {κ c : ℝ}
    {K : LevelComplex N ℤ} {d : (D.upTo m).OrientationData} {p : (D.upTo m).Slice} {σ}
    {i : K.Generator ≃ (D.upTo m).CriticalClass} (h : (D.upTo m).IsComplex (p := p) d σ κ c K i)
    (hf : HasFlatConnection D.isLocalFrameOn D.field → N = 0 ∧ l ≤ k) (a : K.Generator)
    (ha : K.degree a = l) : Finsupp.single (i a) 1 ∈ (D.upTo m).chainsUpTo k := by
  obtain ⟨x, hx⟩ := (i a).exists_isRepresentedBy
  refine Finsupp.single_mem_supported ℤ _ ?_
  by_cases hD : HasFlatConnection D.isLocalFrameOn D.field
  · obtain ⟨rfl, hl⟩ := hf hD
    obtain ⟨j, hj⟩ := D.exists_hasFlow (SliceDatum.zeroPart_mem_symmOps hx.isMonopole.smooth)
    refine ⟨x, j, hx, hj, ?_⟩
    have h1 := (h.degree_eq hx hj).symm.trans ha
    exact (show j = l from h1).trans_le hl
  · obtain ⟨g, hg, j, hj, h1⟩ := SliceDatum.mem_allowed_upTo hD hx.isMonopole.smooth k
    exact ⟨_, j, hx.gaugeField hg, h1, hj⟩

/-- **Complexes of two data are close** if there are maps between the integral chains of their
perturbations which are inverse to each other in low degrees and hardly raise the values. -/
private theorem isClose_of_mem_complexes {D D' : SliceDatum} {κ κ' c₀ c₀' ρ η η₀ C B a : ℝ}
    {m m' M : ℤ} {N : ℕ} {S : Set ℤ} {K K' : LevelComplex N ℤ}
    (hη : 0 ≤ η) (hη₀ : 0 ≤ η₀) (hκ : 0 ≤ κ) (hκ' : 0 ≤ κ') (hCB : 0 ≤ C + B)
    (h : |κ' - κ| * (C + B) + |c₀' - c₀| + max κ κ' * η₀ ≤ η)
    (hC : ∀ {q} {hq : IsTame D.isLocalFrameOn D.field q}, D.IsSmallChange ρ q → ∀ x,
      IsStationary D.isLocalFrameOn D.field q x → ∀ k, (D.perturb hq).HasDegree x k →
        |(D.perturb hq).value x k| ≤ C)
    (hC' : ∀ {q} {hq : IsTame D'.isLocalFrameOn D'.field q}, D'.IsSmallChange ρ q → ∀ x,
      IsStationary D'.isLocalFrameOn D'.field q x → ∀ k, (D'.perturb hq).HasDegree x k →
        |(D'.perturb hq).value x k| ≤ C)
    (hB : ∀ l ∈ S, |2 * Real.pi ^ 2 * l| ≤ B)
    (hf : HasFlatConnection D.isLocalFrameOn D.field → N = 0 ∧ ∀ k ∈ S, k < M)
    (hf' : HasFlatConnection D'.isLocalFrameOn D'.field → N = 0 ∧ ∀ k ∈ S, k < M)
    (hmaps : ∀ {q q'} {hq : IsTame D.isLocalFrameOn D.field q}
      {hq' : IsTame D'.isLocalFrameOn D'.field q'}, D.IsSmallChange ρ q → D'.IsSmallChange ρ q' →
      IsAdmissiblePerturbation D.isLocalFrameOn D.field q →
      IsAdmissiblePerturbation D'.isLocalFrameOn D'.field q' →
      ∀ (hr : ((D.perturb hq).upTo m).IsRegular) d (hr' : ((D'.perturb hq').upTo m').IsRegular) d',
        ∃ F G H H', (hr.counted d).IsInvertibleOn (hr'.counted d') SliceDatum.IsNext η₀
          ((hr.counted d).chainsUpTo (M - 1)) F G H ∧
          (hr'.counted d').IsInvertibleOn (hr.counted d) SliceDatum.IsNext η₀
            ((hr'.counted d').chainsUpTo (M - 1)) G F H')
    (hK : K ∈ D.complexes κ c₀ m N ℤ ρ) (hK' : K' ∈ D'.complexes κ' c₀' m' N ℤ ρ) :
    IsClose S a η K K' := by
  obtain ⟨q, hq, hqs, ha, hr, d, p, σ, i, hi⟩ := hK
  obtain ⟨q', hq', hqs', ha', hr', d', p', σ', i', hi'⟩ := hK'
  obtain ⟨F, G, H, H', hF, hG⟩ := hmaps hqs hqs' ha ha' hr d hr' d'
  exact hi.isClose (N := hr.counted d) (N' := hr'.counted d') hi' hη hκ hκ'
    (fun x k hx hk l hl => abs_value_sub_le (D := D.perturb hq) (hC hqs x hx k hk) (hB l hl))
    (fun x k hx hk l hl => abs_value_sub_le (D := D'.perturb hq') (hC' hqs' x hx k hk) (hB l hl))
    hCB h hη₀ (fun k hk b hb => single_mem_chainsUpTo (D := D.perturb hq) hi
      (fun h => (hf h).imp_right fun h => Int.le_sub_one_of_lt (h k hk)) b hb)
    (fun k hk b hb => single_mem_chainsUpTo (D := D'.perturb hq') hi'
      (fun h => (hf' h).imp_right fun h => Int.le_sub_one_of_lt (h k hk)) b hb) hF hG

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y}
  {κ c₀ : ℝ → ℝ} {ν : ℝ → ℤ} {N : ℕ} {S : Set ℤ} {t : ℝ} {M : ℤ}

/-- **The complexes at near times** are close. -/
theorem exists_forall_isClose (hκ : Continuous κ) (hκ0 : ∀ t, 0 < κ t) (hc₀ : Continuous c₀)
    (hM : ∀ᶠ s in 𝓝 t, M ≤ ν s) (hS : S.Finite)
    (hSM : HasFlatConnection (P.datum t).isLocalFrameOn (P.datum t).field → N = 0 ∧ ∀ k ∈ S, k < M)
    (c : ℝ) {η : ℝ} (hη : 0 < η) : ∃ ρ > 0, ∀ s, |s - t| < ρ →
      ∀ K ∈ P.complexes κ c₀ ν N ℤ s ρ, ∀ K' ∈ P.complexes κ c₀ ν N ℤ t ρ,
        IsClose S c η K K' := by
  have hSM' {s} (h : HasFlatConnection (P.datum s).isLocalFrameOn (P.datum s).field) :=
    hSM <| SliceDatum.hasDegreePeriod_zero_iff.1 <|
      SeibergWitten.VortexSurface.hasPeriod_of_conjugate (P := P) (P' := P) (s := s) (t := t)
        (h := fun _ => 1) contMDiff_const (by simp) (by simp)
        (SliceDatum.hasDegreePeriod_zero_iff.2 h)
  obtain ⟨ρ₁, hρ₁, C, hC⟩ := P.exists_forall_abs_value_le t
  obtain ⟨B, hB⟩ := (hS.image fun l : ℤ => |2 * Real.pi ^ 2 * l|).bddAbove
  have hη₀ : 0 < η / (2 * κ t) := div_pos hη (mul_pos two_pos (hκ0 t))
  obtain ⟨ρ₂, hρ₂, hcont⟩ := P.exists_continuation_upTo t hη₀
  obtain ⟨ρ₃, hρ₃, h3⟩ : ∃ ρ > 0, ∀ s, |s - t| < ρ → M ≤ ν s ∧ |κ t - κ s| * (|C| + |B|) +
      |c₀ t - c₀ s| + max (κ s) (κ t) * (η / (2 * κ t)) < η := by
    refine Metric.eventually_nhds_iff.1 (hM.and
      ((Continuous.tendsto (by fun_prop) t).eventually_lt_const ?_))
    have := (hκ0 t).ne'
    simp only [sub_self, abs_zero, zero_mul, zero_add, max_self]
    field_simp
    linarith
  refine ⟨min ρ₁ (min ρ₂ ρ₃), lt_min hρ₁ (lt_min hρ₂ hρ₃), fun s hs K hK K' hK' => ?_⟩
  obtain ⟨hs1, hs2, hs3⟩ : |s - t| < ρ₁ ∧ |s - t| < ρ₂ ∧ |s - t| < ρ₃ := by simpa using hs
  have hρ : min ρ₁ (min ρ₂ ρ₃) ≤ ρ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have ht3 : M ≤ ν t := (h3 t (by simpa using hρ₃)).1
  exact isClose_of_mem_complexes hη.le hη₀.le (hκ0 s).le (hκ0 t).le
    (by positivity) (h3 s hs3).2.le
    (fun hq x hx k hk => (hC hs1 (hq.mono (min_le_left _ _)) x hx k hk).trans (le_abs_self C))
    (fun hq x hx k hk => (hC (by simpa using hρ₁) (hq.mono (min_le_left _ _)) x hx k hk).trans
      (le_abs_self C)) (fun l hl => (hB ⟨l, hl, rfl⟩).trans (le_abs_self B)) hSM' hSM
    (fun hq hq' ha ha' hr d hr' d' => hcont hs2 (by simpa using hρ₂) (hq.mono hρ) (hq'.mono hρ) ha
      ha' (by linarith [(h3 s hs3).1]) (by linarith) hr d hr' d') hK hK'

end DataPath

end FurtherProofs.MonopoleKnot
