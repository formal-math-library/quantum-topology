import Canon.Models.PrincipalSeparation.TorusLift
import Mathlib.Topology.MetricSpace.HausdorffDistance

open Set Metric

namespace PrincipalSeparation

/-- Sperner's lemma on the grid `{0, …, m}ⁿ` (Kuhn's cubical form, as an existence statement):
a labelling by `n + 1` labels, where the label `i < n` is given only to grid points off the face
`xᵢ = m` and the last label only to grid points off every face `xᵢ = 0`, has a unit cell of the
grid whose corners carry every label. -/
def KuhnSperner (n : ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ lab : (Fin n → ℕ) → Fin (n + 1),
    (∀ v : Fin n → ℕ, (∀ i, v i ≤ m) → ∀ i : Fin n, lab v = i.castSucc → v i < m) →
    (∀ v : Fin n → ℕ, (∀ i, v i ≤ m) → lab v = Fin.last n → ∀ i, 0 < v i) →
    ∃ v : Fin n → ℕ, (∀ i, v i < m) ∧
      ∀ g : Fin (n + 1), ∃ w : Fin n → ℕ, (∀ i, v i ≤ w i ∧ w i ≤ v i + 1) ∧ lab w = g

/-- The Knaster–Kuratowski–Mazurkiewicz lemma for the cube `[0, N]ⁿ`, as a statement: closed
sets `A₀, …, Aₙ` covering the cube, where `Aᵢ` (for `i < n`) misses the face `xᵢ = N` and `Aₙ`
misses every face `xᵢ = 0`, have a common point in the cube. -/
def CubeKKM (n : ℕ) : Prop :=
  ∀ N : ℝ, 0 < N → ∀ A : Fin (n + 1) → Set (Fin n → ℝ), (∀ g, IsClosed (A g)) →
    Icc 0 (fun _ ↦ N) ⊆ ⋃ g, A g →
    (∀ i : Fin n, ∀ x ∈ A i.castSucc ∩ Icc 0 (fun _ ↦ N), x i ≠ N) →
    (∀ x ∈ A (Fin.last n) ∩ Icc 0 (fun _ ↦ N), ∀ i, x i ≠ 0) →
    ∃ x ∈ Icc (0 : Fin n → ℝ) (fun _ ↦ N), ∀ g, x ∈ A g

/-- The grid point `w` of `{0, …, m}ⁿ`, scaled into the cube `[0, N]ⁿ`. -/
noncomputable def gridPoint {n : ℕ} (N : ℝ) (m : ℕ) (w : Fin n → ℕ) : Fin n → ℝ :=
  fun i ↦ N / m * w i

/-- A grid point of `{0, …, m}ⁿ` lands in the cube `[0, N]ⁿ`. -/
theorem gridPoint_mem_Icc {n : ℕ} {N : ℝ} (hN : 0 < N) {m : ℕ} (hm : 0 < m) {w : Fin n → ℕ}
    (hw : ∀ i, w i ≤ m) : gridPoint N m w ∈ Icc (0 : Fin n → ℝ) (fun _ ↦ N) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · show 0 ≤ N / m * w i
    positivity
  · show N / m * w i ≤ N
    have h1 : (w i : ℝ) ≤ m := Nat.cast_le.2 (hw i)
    calc N / m * w i ≤ N / m * m := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = N := div_mul_cancel₀ N hm'.ne'

/-- A grid point `v` and a grid point `w` of the unit cell with lower corner `v` are at most `N / m`
apart once scaled into `[0, N]ⁿ`. -/
theorem dist_gridPoint_le {n : ℕ} {N : ℝ} (hN : 0 < N) {m : ℕ} (hm : 0 < m)
    {v w : Fin n → ℕ} (hw : ∀ i, v i ≤ w i ∧ w i ≤ v i + 1) :
    dist (gridPoint N m v) (gridPoint N m w) ≤ N / m := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hc : 0 < N / m := div_pos hN hm'
  refine (dist_pi_le_iff hc.le).2 fun i ↦ ?_
  have h1 : (v i : ℝ) ≤ w i := Nat.cast_le.2 (hw i).1
  have h2 : (w i : ℝ) ≤ v i + 1 := by exact_mod_cast (hw i).2
  rw [Real.dist_eq, abs_le]
  simp only [gridPoint]
  constructor <;> nlinarith

/-- The limit step: the cubical Sperner lemma in dimension `n` gives the
Knaster–Kuratowski–Mazurkiewicz lemma for the `n`-cube. -/
theorem cubeKKM_of_kuhnSperner {n : ℕ} (hS : KuhnSperner n) : CubeKKM n := by
  classical
  intro N hN A hAc hcov hface hlast
  set Q := Icc (0 : Fin n → ℝ) (fun _ ↦ N) with hQ
  have key : ∀ m : ℕ, 0 < m → ∃ v : Fin n → ℕ, (∀ i, v i < m) ∧
      ∀ g, ∃ w : Fin n → ℕ, (∀ i, v i ≤ w i ∧ w i ≤ v i + 1) ∧ gridPoint N m w ∈ A g := by
    intro m hm
    have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
    have hex : ∀ w : Fin n → ℕ, ∃ g, (∀ i, w i ≤ m) → gridPoint N m w ∈ A g := fun w ↦ by
      by_cases hw : ∀ i, w i ≤ m
      · obtain ⟨g, hg⟩ := mem_iUnion.1 (hcov (gridPoint_mem_Icc hN hm hw))
        exact ⟨g, fun _ ↦ hg⟩
      · exact ⟨0, fun h ↦ absurd h hw⟩
    choose lab hlab using hex
    obtain ⟨v, hv, hvg⟩ := hS m hm lab
      (fun w hw i hi ↦ by
        have h1 := hface i (gridPoint N m w) ⟨hi ▸ hlab w hw, gridPoint_mem_Icc hN hm hw⟩
        refine lt_of_le_of_ne (hw i) fun h ↦ h1 ?_
        show N / m * w i = N
        rw [h]
        exact div_mul_cancel₀ N hm'.ne')
      (fun w hw hi i ↦ by
        have h1 := hlast (gridPoint N m w) ⟨hi ▸ hlab w hw, gridPoint_mem_Icc hN hm hw⟩ i
        refine Nat.pos_of_ne_zero fun h ↦ h1 ?_
        show N / m * w i = 0
        rw [h, Nat.cast_zero, mul_zero])
    refine ⟨v, hv, fun g ↦ ?_⟩
    obtain ⟨w, hw, hwg⟩ := hvg g
    refine ⟨w, hw, hwg ▸ hlab w fun i ↦ ?_⟩
    exact (hw i).2.trans (Nat.succ_le_of_lt (hv i))
  have hne : ∀ g, (A g).Nonempty := fun g ↦ by
    obtain ⟨v, -, h⟩ := key 1 one_pos
    obtain ⟨w, -, hw⟩ := h g
    exact ⟨_, hw⟩
  by_contra hno
  have hmiss : ∀ x ∈ Q, ∃ g, x ∉ A g := fun x hx ↦ by
    by_contra h
    exact hno ⟨x, hx, fun g ↦ by_contra fun hg ↦ h ⟨g, hg⟩⟩
  let φ : (Fin n → ℝ) → ℝ := fun x ↦ ∑ g, infDist x (A g)
  have hφc : Continuous φ := continuous_finsetSum _ fun g _ ↦ continuous_infDist_pt (A g)
  have hφpos : ∀ x ∈ Q, 0 < φ x := fun x hx ↦ by
    obtain ⟨g, hg⟩ := hmiss x hx
    refine Finset.sum_pos' (fun g _ ↦ infDist_nonneg) ⟨g, Finset.mem_univ g, ?_⟩
    exact ((hAc g).notMem_iff_infDist_pos (hne g)).1 hg
  have hQne : Q.Nonempty := ⟨0, le_rfl, fun _ ↦ hN.le⟩
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn hQne hφc.continuousOn
  set δ := φ x₀ with hδ
  have hδpos : 0 < δ := hφpos x₀ hx₀
  obtain ⟨m, hm⟩ := exists_nat_gt (N * (n + 1) / δ)
  have hm' : (0 : ℝ) < m := lt_trans (by positivity) hm
  have hm0 : 0 < m := Nat.cast_pos.1 hm'
  obtain ⟨v, hv, hvg⟩ := key m hm0
  have hvQ : gridPoint N m v ∈ Q := gridPoint_mem_Icc hN hm0 fun i ↦ (hv i).le
  have hle : φ (gridPoint N m v) ≤ ∑ _g : Fin (n + 1), N / m := by
    refine Finset.sum_le_sum fun g _ ↦ ?_
    obtain ⟨w, hw, hwg⟩ := hvg g
    exact (infDist_le_dist_of_mem hwg).trans (dist_gridPoint_le hN hm0 hw)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  have hlt : ((n + 1 : ℕ) : ℝ) * (N / m) < δ := by
    have h1 := (div_lt_iff₀ hδpos).1 hm
    rw [← mul_div_assoc, div_lt_iff₀ hm']
    push_cast
    linarith
  have h2 : φ x₀ ≤ φ (gridPoint N m v) := hmin hvQ
  linarith

/-- The grouping step: the Knaster–Kuratowski–Mazurkiewicz lemma for the `n`-cube gives the
Lebesgue covering theorem in dimension `n`. -/
theorem lebesgueCovering_of_cubeKKM {n : ℕ} (hK : CubeKKM n) : LebesgueCovering n := by
  classical
  intro N hN ι F hF hfin hcov hfaces
  set Q := Icc (0 : Fin n → ℝ) (fun _ ↦ N) with hQ
  let S := hfin.toFinset
  let grp : ι → Fin (n + 1) := fun i ↦
    if h : ∃ j : Fin n, ∃ x ∈ F i ∩ Q, x j = 0 then (Classical.choose h).castSucc
    else Fin.last n
  let A : Fin (n + 1) → Set (Fin n → ℝ) := fun g ↦ ⋃ i ∈ S.filter (grp · = g), F i ∩ Q
  have hAc : ∀ g, IsClosed (A g) := fun g ↦
    isClosed_biUnion_finset fun i _ ↦ (hF i).inter isClosed_Icc
  have hAcov : Q ⊆ ⋃ g, A g := fun x hx ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hx)
    refine mem_iUnion.2 ⟨grp i, mem_iUnion₂.2 ⟨i, ?_, hi, hx⟩⟩
    exact Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 ⟨x, hi, hx⟩, rfl⟩
  have hAface : ∀ j : Fin n, ∀ x ∈ A j.castSucc ∩ Q, x j ≠ N := by
    rintro j x ⟨hxA, -⟩
    obtain ⟨i, hiS, hxi, hxQ⟩ := mem_iUnion₂.1 hxA
    have hg : grp i = j.castSucc := (Finset.mem_filter.1 hiS).2
    by_cases h : ∃ j : Fin n, ∃ x ∈ F i ∩ Q, x j = 0
    · have hg' : (Classical.choose h).castSucc = j.castSucc := by
        rw [← hg]
        exact (dif_pos h : grp i = (Classical.choose h).castSucc).symm
      have hj := Fin.castSucc_injective _ hg'
      obtain ⟨y, hy, hy0⟩ := Classical.choose_spec h
      rw [hj] at hy0
      exact hfaces i j y hy x ⟨hxi, hxQ⟩ hy0
    · have hl : Fin.last n = j.castSucc := by
        rw [← hg]
        exact (dif_neg h : grp i = Fin.last n).symm
      exact absurd hl.symm (Fin.castSucc_lt_last j).ne
  have hAlast : ∀ x ∈ A (Fin.last n) ∩ Q, ∀ j, x j ≠ 0 := by
    rintro x ⟨hxA, -⟩ j hxj
    obtain ⟨i, hiS, hxi, hxQ⟩ := mem_iUnion₂.1 hxA
    have hg : grp i = Fin.last n := (Finset.mem_filter.1 hiS).2
    have h : ∃ j : Fin n, ∃ x ∈ F i ∩ Q, x j = 0 := ⟨j, x, ⟨hxi, hxQ⟩, hxj⟩
    have hl : (Classical.choose h).castSucc = Fin.last n := by
      rw [← hg]
      exact (dif_pos h : grp i = (Classical.choose h).castSucc).symm
    exact (Fin.castSucc_lt_last _).ne hl
  obtain ⟨x, hxQ, hxA⟩ := hK N hN A hAc hAcov hAface hAlast
  have hpick : ∀ g, ∃ i ∈ S.filter (grp · = g), x ∈ F i := fun g ↦ by
    obtain ⟨i, hiS, hxi, -⟩ := mem_iUnion₂.1 (hxA g)
    exact ⟨i, hiS, hxi⟩
  choose f hfS hfx using hpick
  have hinj : Function.Injective f := fun g g' h ↦ by
    have h1 : grp (f g) = g := (Finset.mem_filter.1 (hfS g)).2
    have h2 : grp (f g') = g' := (Finset.mem_filter.1 (hfS g')).2
    rw [← h1, ← h2, h]
  refine ⟨x, hxQ, Finset.univ.image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · intro i hi
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hi
    exact hfx g

/-- The cubical Sperner lemma in dimension `n` gives the Lebesgue covering theorem in
dimension `n`. -/
theorem lebesgueCovering_of_kuhnSperner {n : ℕ} (hS : KuhnSperner n) : LebesgueCovering n :=
  lebesgueCovering_of_cubeKKM (cubeKKM_of_kuhnSperner hS)

end PrincipalSeparation
