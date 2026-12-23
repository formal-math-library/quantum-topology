/-
The degrees of the critical classes near a hill which turns the lowest boundary stable class.
-/
import Canon.Lemmas.Supplements.Monopole.CrossingHill

/-!
# The degrees of the classes near a crossing

Over a single reducible zero a hill makes the lowest boundary stable class unstable, and one
irreducible class appears.  If it has degree zero, the boundary stable classes have the degrees two,
four and so on, and the boundary unstable ones one, minus one, minus three and so on.

## Main definition

* `Supplements.Monopole.IsCrossed he u q b M deg`: the critical classes and their degrees.

## Main result

* `Supplements.Monopole.IsCrossing.eventually_isCrossed`: such data exist.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter MonopoleFloer UniformSpace SemilinearFlow
open FurtherProofs.MonopoleKnot
open FurtherProofs.InstantonKnot (HasGap)
open FarTopology.InstantonClosed (FrameFields)
open SeibergWitten (direction contMDiff_direction)

noncomputable section

set_option maxSynthPendingDepth 3

namespace Supplements.Monopole

/-- The critical classes are an irreducible one, `b`, the boundary stable ones `M 1`, `M 2`, … and the
boundary unstable ones `M 0`, `M (-1)`, …; the dimensions of the moduli spaces are differences of the
degrees `deg`. -/
structure IsCrossed {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
    {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : Y) → TangentSpace (𝓡 3) x) (q : MonopoleFloer.Field Y → MonopoleFloer.Field Y)
    (b : CriticalClass he u q) (M : ℤ → CriticalClass he u q) (deg : CriticalClass he u q → ℤ) :
    Prop where
  injective : Function.Injective M
  irreducibleClasses_eq : irreducibleClasses he u q = {b}
  stableClasses_eq : stableClasses he u q = M '' Ioi 0
  unstableClasses_eq : unstableClasses he u q = M '' Iic 0
  deg_irreducible : deg b = 0
  deg_stable (j : ℤ) : 0 < j → deg (M j) = 2 * j
  deg_unstable (j : ℤ) : j ≤ 0 → deg (M j) = 2 * j + 1
  sub_eq {x y : CriticalClass he u q} {γ : ℝ → BlownUp Y} {m : ℕ} : IsTrajectory he u q x y γ →
    ¬ (x ∈ stableClasses he u q ∧ y ∈ unstableClasses he u q) → HasDimension he u q γ m →
      deg x - deg y = m
  sub_eq_of_radius_eq_zero {x y : CriticalClass he u q} {γ : ℝ → BlownUp Y} {m : ℕ} :
    IsTrajectory he u q x y γ → (∀ t, (γ t).radius = 0) → HasReducibleDimension he u q γ m →
      deg x - deg y = m + boundaryShift he u q x - boundaryShift he u q y

variable {D : SliceDatum} {a : D.Slice → Fin 3 → ℝ}
  {F : DiracBasis D.isLocalFrameOn D.field D.perturbation a} {k : ℝ → ℝ}

/-- **One irreducible class** appears near a hill which turns the lowest boundary stable class. -/
theorem IsCrossing.eventually_isCrossed
    (h : HasOneZero D.isLocalFrameOn D.field D.perturbation a) (hk : IsCrossing F k) {p : D.Slice}
    {σ : BlownUp D.Slice → ℂ} {P : D.Push p σ k} (hP : IsFlat P) : ∀ᶠ n in atTop, ∃ b M deg,
      IsCrossed (P.datum n).isLocalFrameOn (P.datum n).field (P.datum n).perturbation b M deg := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hn := contMDiff_direction D.isLocalFrameOn D.field hu hu0
  have hf : HasFlatConnection D.isLocalFrameOn D.field :=
    ⟨a, h.contMDiff, h.starCurvature_eq_zero⟩
  obtain ⟨N, hN⟩ := h.exists_equiv F
  obtain ⟨C, K, hk'⟩ := hk.exists_isHillProfile
  obtain ⟨x, hx, hx'⟩ := hk.exists_irreducibleClass h hN P
  have hS : N 0 ∈ stableClasses _ _ _ := (h.mem_stableClasses_iff hN 0).2 le_rfl
  have hS' : N 0 ∉ unstableClasses _ _ _ := fun h' => ((h.mem_unstableClasses_iff hN 0).1 h').false
  obtain ⟨c, c₀, h₀, hc⟩ := hx.exists_relativeIndex_eq (hk.isHillFor h hN)
    h.isAdmissiblePerturbation (.inl rfl) hn
  obtain ⟨B₀, hB₀⟩ := exists_isPointTerm hn hu hu0 D.isTame h₀.1.1
  have hg := hB₀.hasGap hu hu0 D.isTame (h.isAdmissiblePerturbation.1 _ h₀.1)
  obtain ⟨deg₀, hdeg₀⟩ := exists_isRelativeDegree hu hu0 D.isTame hg hf h.isAdmissiblePerturbation.1
  have hT := (solvable_freeOperator hn hu hu0).toRegularOperator
  have h0 : deg₀ (N 0) = 0 := by rw [← hdeg₀ h₀ hB₀, relativeIndex_self hT hg]
  filter_upwards [hx', hc] with n hxn hcn
  obtain ⟨hcn, hcr, hcB⟩ := hcn
  have hA := P.isAdmissiblePerturbation n
  obtain ⟨deg, hdeg⟩ := exists_isRelativeDegree (q := (P.datum n).perturbation) hu hu0 (P.isTame n)
    hg hf hA.1
  -- the critical points on the boundary
  have hcrit {c : BlownUp D.Slice} (hr : c.radius = 0) :
      IsCriticalPoint D.isLocalFrameOn D.field (P.datum n).perturbation c ↔
        IsCriticalPoint D.isLocalFrameOn D.field D.perturbation c :=
    (P.isCriticalPoint_iff n c).trans (P.isCriticalPoint_hill_iff hk' (.inl hr))
  let M : ℤ → (P.datum n).BlownUpClass := fun j => Quot.mk _ ⟨_, (hcrit rfl).2 (hN j).1⟩
  have hM (j : ℤ) : (M j).IsRepresentedBy D.isLocalFrameOn D.field (P.datum n).perturbation
      ⟨a, 0, F.vector j⟩ := ⟨_, rfl⟩
  have hrate (j : ℤ) : rate D.isLocalFrameOn D.field (P.datum n).perturbation ⟨a, 0, F.vector j⟩ =
      F.value j + k 0 := by
    rw [hP.rate_eq hk' (hN j).1 rfl, (h.isCriticalPoint_vector F j).2]
  have hk0 := hk'.strictMonoOn (by norm_num : (0 : ℝ) ∈ Iic (1 / 2))
    (by norm_num : (1 / 4 : ℝ) ∈ Iic (1 / 2)) (by norm_num)
  have hv (j : ℤ) : (0 < j → 0 < F.value j + k 0) ∧ (j ≤ 0 → F.value j + k 0 < 0) :=
    ⟨fun hj => by linarith [hk.lt_zero, F.strictMono_value.monotone (show 1 ≤ j by omega)],
      fun hj => by linarith [hk.quarter_lt, F.strictMono_value.monotone hj]⟩
  have hstable (j : ℤ) : M j ∈ stableClasses _ _ _ ↔ 0 < j := by
    rw [mem_stableClasses_iff hu hu0 (P.isTame n) (hM j), hrate]
    exact ⟨fun h1 => not_le.1 fun h2 => h1.2.not_gt ((hv j).2 h2), fun h1 => ⟨rfl, (hv j).1 h1⟩⟩
  have hunstable (j : ℤ) : M j ∈ unstableClasses _ _ _ ↔ j ≤ 0 := by
    rw [mem_unstableClasses_iff hu hu0 (P.isTame n) (hM j), hrate]
    exact ⟨fun h1 => not_lt.1 fun h2 => h1.2.not_gt ((hv j).1 h2), fun h1 => ⟨rfl, (hv j).2 h1⟩⟩
  have hall (y : (P.datum n).BlownUpClass) : y ∈ irreducibleClasses _ _ _ ∨ ∃ j, M j = y := by
    obtain ⟨⟨c, hc⟩, rfl⟩ := Quot.exists_rep y
    refine hc.1.2.1.lt_or_eq.imp (fun h1 => ⟨c, ⟨hc, rfl⟩, h1⟩) fun h1 => ?_
    obtain ⟨j, hj⟩ := N.surjective (Quot.mk _ ⟨c, (hcrit h1.symm).1 hc⟩)
    exact ⟨j, Quot.sound ((hN j).areGaugeEquivalent hu0 ⟨(hcrit h1.symm).1 hc, hj.symm⟩)⟩
  have hd := disjoint_classes (q := (P.datum n).perturbation) hu hu0 (P.isTame n)
  have hdeg' (j : ℤ) : deg (M j) = 2 * j + if j ≤ 0 then 1 else 0 := by
    obtain ⟨B, hB⟩ := exists_isPointTerm hn hu hu0 D.isTame (hN j).1.1
    have hj := h.isAdmissiblePerturbation.1 _ (hN j).1
    let φ : FrameFields D.isLocalFrameOn SpinorPair := .mk _ _ (contMDiff_extendedSection
      (w := (0, 0, F.vector j)) ⟨contMDiff_const, contMDiff_const, F.contMDiff_vector j⟩)
    have h1 := (h.isCriticalPoint_vector F j).2
    obtain ⟨h2, h3⟩ := hB.relativeIndex_lineTerm hu hu0 D.isTame hj rfl (φ := φ) rfl (m := k 0) (by
      rw [h1]
      obtain h2 | h2 := le_or_gt j 0
      exacts [((hv j).2 h2).ne, ((hv j).1 h2).ne'])
    have h4 := hdeg₀.sub_eq_two_mul hu hu0 D.isTame hg h F hN 0 j
    rw [← hdeg (hM j) (hP.isPointTerm hk' (hN j).1 rfl hB (φ := φ) rfl), ← relativeIndex_add hT h2
      (hB.hasGap hu hu0 D.isTame hj) hg, h3, hdeg₀ (hN j) hB]
    have h5 : deg₀ (N j) = 2 * j + if j < 0 then 1 else 0 := by
      rw [h0, boundaryShift, boundaryShift, if_neg hS'] at h4
      simpa [h.mem_unstableClasses_iff hN] using h4
    have h6 : F.value j < 0 ↔ j < 0 :=
      ⟨fun h7 => not_le.1 fun h8 => (F.value_pos j h8).not_gt h7, F.value_neg j⟩
    have h7 : F.value j + k 0 < 0 ↔ j ≤ 0 :=
      ⟨fun h7 => not_lt.1 fun h8 => ((hv j).1 h8).not_gt h7, (hv j).2⟩
    simp only [h1, h5, h6, h7]
    ring
  refine ⟨x n, M, deg, ⟨fun i j hij => ?_, ?_, ?_, ?_, ?_, fun j hj => ?_, fun j hj => ?_,
    fun {x y γ m} hγ hxy hm => hdeg.eq_of_hasDimension hu hu0 (P.isTame n) hg hA hγ hxy hm,
    fun {x y γ m} hγ hr hm =>
      hdeg.eq_of_hasReducibleDimension hu hu0 (P.isTame n) hg hA hγ hr hm⟩⟩
  · have h1 := CriticalClass.areGaugeEquivalent hu0 (hM i) (hij ▸ hM j)
    refine N.injective ?_
    rw [← (hN i).2, ← (hN j).2]
    exact Quot.sound h1
  · exact eq_singleton_iff_unique_mem.2 ⟨⟨c n, hcn, hcn.1.1.2.1.lt_of_ne' hcr⟩, hxn⟩
  · ext y
    refine ⟨fun hy => ?_, ?_⟩
    · obtain hy' | ⟨j, rfl⟩ := hall y
      · exact absurd hy (disjoint_left.1 hd.1 hy')
      · exact ⟨j, (hstable j).1 hy, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact (hstable j).2 hj
  · ext y
    refine ⟨fun hy => ?_, ?_⟩
    · obtain hy' | ⟨j, rfl⟩ := hall y
      · exact absurd hy (disjoint_left.1 hd.2.1 hy')
      · exact ⟨j, (hunstable j).1 hy, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact (hunstable j).2 hj
  · obtain ⟨B, hB⟩ := exists_isPointTerm hn hu hu0 (P.isTame n) hcn.1.1
    rw [← hdeg hcn hB, hcB B B₀ hB hB₀, if_neg fun h => hS' h.2]
  · rw [hdeg', if_neg hj.not_ge, add_zero]
  · rw [hdeg', if_pos hj]

end Supplements.Monopole
