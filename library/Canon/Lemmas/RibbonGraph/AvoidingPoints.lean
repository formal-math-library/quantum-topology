/-
Moving finitely many framed points of the square to any others without collisions.
-/
import Canon.Lemmas.RibbonGraph.MovingIso
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Paths of framed points of the square

Finitely many distinct framed points of the open square can be moved to any others, indexed in
the same way, without collisions: the straight paths are bent by a small generic vector, as a
smooth curve of the plane misses most vectors.

## Main results

* `RibbonGraphB.MovingPoints.exists_of_ends`: moving points with prescribed ends.
-/

open Set MeasureTheory
open scoped ContDiff Topology

universe u

namespace RibbonGraphB

/-- Segments which do not vanish at their ends avoid zero after bending by most vectors. -/
theorem dense_bend_ne_zero {ι : Type*} [Finite ι] (x y : ι → ℝ × ℝ) (c : ι → ℝ)
    (hc : ∀ i, x i = 0 ∨ y i = 0 → False) (hc' : ∀ i, c i ≠ 0) :
    Dense {μ : ℝ × ℝ | ∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
      (1 - s) • x i + s • y i + (s * (1 - s) * c i) • μ ≠ 0} := by
  classical
  have hf : ∀ i, ∀ s ∈ Ioo (0 : ℝ) 1, s * (1 - s) * c i ≠ 0 := fun i s hs =>
    mul_ne_zero (mul_ne_zero hs.1.ne' (sub_pos.2 hs.2).ne') (hc' i)
  set bad : ι → Set (ℝ × ℝ) := fun i =>
    (fun s : ℝ => -(s * (1 - s) * c i)⁻¹ • ((1 - s) • x i + s • y i)) '' Ioo (0 : ℝ) 1 with hbad
  have hdim : dimH (⋃ i, bad i) < (Module.finrank ℝ (ℝ × ℝ) : ℕ) := by
    rw [dimH_iUnion]
    refine lt_of_le_of_lt (iSup_le fun i => ?_) (by simp : (1 : ENNReal) < _)
    have hcd : ContDiffOn ℝ 1
        (fun s : ℝ => -(s * (1 - s) * c i)⁻¹ • ((1 - s) • x i + s • y i)) (Ioo 0 1) := by
      refine (ContDiffOn.inv (by fun_prop) (hf i)).neg.smul ?_
      fun_prop
    exact (hcd.dimH_image_le (convex_Ioo 0 1) Subset.rfl).trans
      ((dimH_mono (subset_univ _)).trans_eq (by rw [Real.dimH_univ]))
  refine (dense_compl_of_dimH_lt_finrank hdim).mono fun μ hμ i s hs h0 => ?_
  rcases eq_or_lt_of_le hs.1 with rfl | h1
  · exact hc i (Or.inl (by simpa using h0))
  rcases eq_or_lt_of_le hs.2 with rfl | h2
  · exact hc i (Or.inr (by simpa using h0))
  refine hμ (mem_iUnion.2 ⟨i, s, ⟨h1, h2⟩, ?_⟩)
  have e : (1 - s) • x i + s • y i = -((s * (1 - s) * c i) • μ) := eq_neg_of_add_eq_zero_left h0
  simp only [e, neg_smul, smul_neg, neg_neg]
  exact inv_smul_smul₀ (hf i s ⟨h1, h2⟩) μ

namespace MovingPoints

variable {C : Type u} {ι : Type*}

/-- Moving points with prescribed ends. -/
theorem exists_of_ends [Finite ι] {p q v w : ι → ℝ × ℝ} (hp : ∀ i, p i ∈ openSquare)
    (hq : ∀ i, q i ∈ openSquare) (hpi : Function.Injective p) (hqi : Function.Injective q)
    (hv : ∀ i, v i ≠ 0) (hw : ∀ i, w i ≠ 0) (X : ι → C) (d : ι → Bool) :
    ∃ W : MovingPoints ι C, W.colour = X ∧ W.dir = d ∧ ∀ i,
      W.pos i 0 = p i ∧ W.pos i 1 = q i ∧ W.frame i 0 = v i ∧ W.frame i 1 = w i := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  -- the bending of the positions
  set c : {z : ι × ι // z.1 ≠ z.2} → ℝ := fun z => ((e z.1.1 : ℕ) : ℝ) - (e z.1.2 : ℕ) with hc
  have hc0 : ∀ z, c z ≠ 0 := fun z h => z.2 (e.injective (Fin.ext (by
    exact_mod_cast sub_eq_zero.1 h)))
  have hd := dense_bend_ne_zero (fun z : {z : ι × ι // z.1 ≠ z.2} => p z.1.1 - p z.1.2)
    (fun z => q z.1.1 - q z.1.2) c
    (fun z h => h.elim (fun h => z.2 (hpi (sub_eq_zero.1 h)))
      fun h => z.2 (hqi (sub_eq_zero.1 h))) hc0
  -- bendings small enough to stay in the square
  have hopen : IsOpen {μ : ℝ × ℝ | ∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
      (1 - s) • p i + s • q i + (s * (1 - s) * (e i : ℕ)) • μ ∈ openSquare} := by
    rw [show {μ : ℝ × ℝ | ∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
        (1 - s) • p i + s • q i + (s * (1 - s) * (e i : ℕ)) • μ ∈ openSquare} =
      ⋂ i, {μ : ℝ × ℝ | ∀ s ∈ Icc (0 : ℝ) 1,
        (1 - s) • p i + s • q i + (s * (1 - s) * (e i : ℕ)) • μ ∈ openSquare} by ext μ; simp]
    refine isOpen_iInter_of_finite fun i => ?_
    have hO : IsOpen {x : ℝ × (ℝ × ℝ) |
        (1 - x.1) • p i + x.1 • q i + (x.1 * (1 - x.1) * (e i : ℕ)) • x.2 ∈ openSquare} :=
      (isOpen_Ioo.prod isOpen_Ioo).preimage (by fun_prop)
    refine isOpen_iff_mem_nhds.2 fun μ hμ => ?_
    have := generalized_tube_lemma isCompact_Icc isCompact_singleton hO (s := Icc (0 : ℝ) 1)
      (t := {μ}) (by rintro ⟨s, μ'⟩ ⟨hs, rfl⟩; exact hμ s hs)
    obtain ⟨U, V, -, hV, hU, hμV, hUV⟩ := this
    exact Filter.mem_of_superset (hV.mem_nhds (hμV rfl))
      fun μ' hμ' s hs => hUV (show (s, μ') ∈ U ×ˢ V from ⟨hU hs, hμ'⟩)
  obtain ⟨μ, hμ₁, hμ₂⟩ := hd.inter_open_nonempty _ hopen ⟨0, fun i s hs => by
    simpa using combo_mem_openSquare (hp i) (hq i) hs.1 hs.2⟩
  -- the bending of the framings
  obtain ⟨ν, hν⟩ := (dense_bend_ne_zero v w (fun _ => (1 : ℝ))
    (fun i h => h.elim (hv i) (hw i)) fun _ => one_ne_zero).nonempty
  set σ : ℝ → ℝ := smoothStep (1 / 4) (3 / 4) with hσ
  have hσs : ContDiff ℝ ∞ σ := contDiff_smoothStep _ _
  have hσI : ∀ t, σ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩
  have hσ0 : ∀ t, t ≤ 1 / 4 → σ t = 0 := fun t ht => smoothStep_of_le (by norm_num) ht
  have hσ1 : ∀ t, 3 / 4 ≤ t → σ t = 1 := fun t ht => smoothStep_of_ge (by norm_num) ht
  refine ⟨{
    pos := fun i t => (1 - σ t) • p i + σ t • q i + (σ t * (1 - σ t) * (e i : ℕ)) • μ
    frame := fun i t => (1 - σ t) • v i + σ t • w i + (σ t * (1 - σ t) * 1) • ν
    colour := X
    dir := d
    pos_contDiff := fun i => by fun_prop
    frame_contDiff := fun i => by fun_prop
    pos_mem := fun i t => hμ₁ i _ (hσI t)
    frame_ne_zero := fun i t => hν i _ (hσI t)
    pos_injective := fun i j t h => by
      by_contra hij
      refine hμ₂ ⟨(i, j), hij⟩ _ (hσI t) ?_
      simp only [hc]
      linear_combination (norm := module) h
    const_near := ⟨1 / 4, by norm_num, fun i t => ⟨fun ht => ?_, fun ht => ?_⟩⟩ }, rfl, rfl,
    fun i => ?_⟩
  · simp [hσ0 t ht, hσ0 0 (by norm_num)]
  · simp [hσ1 t (by linarith), hσ1 1 (by norm_num)]
  · simp [hσ0 0 (by norm_num), hσ1 1 (by norm_num)]

end MovingPoints

end RibbonGraphB
