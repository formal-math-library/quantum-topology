/-
Spin-c structures on a square-root double and the difference of their Chern squares.
-/
import Canon.Lemmas.Manifold.HermitianLineConnection.ChernSquare
import Canon.Lemmas.Manifold.SpincFour.Existence.ChernNumbers
import Canon.Lemmas.Manifold.SpincFour.Existence.DoubleTransition
import Canon.Lemmas.Manifold.SquareRootDouble.Forms
import Canon.Lemmas.Manifold.WedgeAlgebra.Leibniz

/-!
# Chern squares on a square-root double

Let the cochains `n` and `n + 2 x` lift the sign of frame lifts over a region containing `0 ≤ f`,
with forms `ω` and `ω + 2 ξ`, and let `x` vanish where `f < c`.  The double of `0 ≤ f` has for
each a spin-c structure with connection; their Chern forms are the pull-back of `ω` and that plus
twice the form `ξ` on the upper sheet.  So their Chern squares differ by
`4 ∫ ω ∧ ξ + 4 ∫ ξ ∧ ξ`.

## Main results

* `Manifold.SpincStructureFour.Existence.FoldData.exists_connection`: structure and connection.
* `Manifold.SpincStructureFour.Existence.exists_double_chernSquares`: the two Chern squares.
-/

open Bundle Matrix Module Set Function
open Complex (I)
open scoped Manifold ContDiff Matrix Topology

noncomputable section

namespace Manifold.SpincStructureFour.Existence

open CechDeRham

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡
    4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4)) (fun x : M => TangentSpace (𝓡 4)
      x)}
  {o : Orientation (𝓡 4) M} {ι : Type} [Fintype ι] {L : FrameLifts g o ι} {ρ : ι → M → ℝ}
  {W : Set M} {n x : ι → ι → ι → ℤ} {f : M → ℝ} {c : ℝ}

/-- The determinant of a negative transition matrix. -/
theorem det_coordMinus {m : ι → ι → ι → ℤ} {i j : ι} {p : M}
    (hp : p ∈ L.baseSet i ∩ L.baseSet j) :
    (Existence.coordMinus L ρ m i j p).det = phase ρ m i j p ^ 2 := by
  rw [Existence.coordMinus, Matrix.det_smul, (L.minus_mem i j p hp).2, Fintype.card_fin, mul_one]

/-- The determinant of a positive transition matrix is differentiable. -/
theorem mdifferentiableAt_det_coordPlus (hn : IsLift L ρ W n) {i j : ι} {p : M}
    (hi : p ∈ L.baseSet i) (hj : p ∈ L.baseSet j) :
    MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) (fun q => (Existence.coordPlus L ρ n i j q).det) p := by
  have h : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun q => (Existence.coordPlus L ρ n i j q).det)
      (L.baseSet i ∩ L.baseSet j) := by
    refine (((ContinuousLinearMap.mul ℝ ℂ).isBoundedBilinearMap.contDiff
      (n := ∞)).contMDiff.comp_contMDiffOn ((contMDiff_phase (n := n)
        hn.partition i j).contMDiffOn.prodMk_space
        (contMDiff_phase (n := n) hn.partition i j).contMDiffOn)).congr fun q hq => ?_
    rw [IsLift.det_coordPlus hq, pow_two]
    rfl
  exact (h.contMDiffAt (((L.isOpen_baseSet i).inter (L.isOpen_baseSet j)).mem_nhds
    ⟨hi, hj⟩)).mdifferentiableAt (by simp)

namespace FoldData

variable {D : FoldData g f c} {h : RegularZero 4 f}

variable (L ρ n x h) in
/-- The connection forms on the double. -/
def doubleForm : ι × Bool → (y : h.Double) → TangentSpace (𝓡 4) y [⋀^Fin 1]→L[ℝ] ℝ
  | (i, false) => pullback (𝓡 4) (𝓡 4) h.proj (theta ρ (twist n x) i)
  | (i, true) => pullback (𝓡 4) (𝓡 4) h.proj (theta ρ n i)

variable (hn : IsLift L ρ W n) (hn' : IsLift L ρ W (twist n x))
  (hW : ∀ p, 0 ≤ f p → p ∈ W)
  (hx : ∀ i j k p, p ∈ L.baseSet i → p ∈ L.baseSet j → p ∈ L.baseSet k → f p < c → x i j k = 0)
include hn hn' hW hx

/-- The connection forms fit the transition matrices. -/
theorem mfderiv_det_doublePlus {a b : ι × Bool} {y : h.Double} (ha : y ∈ D.doubleBase L h a)
    (hb : y ∈ D.doubleBase L h b) (v : TangentSpace (𝓡 4) y) :
    (mfderiv (𝓡 4) 𝓘(ℝ, ℂ) (fun z => (D.doublePlus L ρ n x h a b z).det) y v : ℂ) =
      I * ((doubleForm ρ n x h b y ![v] - doubleForm ρ n x h a y ![v] : ℝ) : ℂ) *
        (D.doublePlus L ρ n x h a b y).det := by
  have hi := proj_mem ha
  have hj := proj_mem hb
  have hw := hW _ (proj_nonneg y)
  -- in every case it is the pull-back of the identity on the base for one cochain
  obtain ⟨m, hm, hev, hfa, hfb⟩ : ∃ m, IsLift L ρ W m ∧
      (∀ z ∈ D.doubleBase L h a ∩ D.doubleBase L h b,
        (D.doublePlus L ρ n x h a b z).det =
          (Existence.coordPlus L ρ m a.1 b.1 (h.proj z)).det) ∧
      doubleForm ρ n x h a y ![v] = theta ρ m a.1 (h.proj y) ![mfderiv (𝓡 4) (𝓡 4) h.proj y v] ∧
      doubleForm ρ n x h b y ![v] =
        theta ρ m b.1 (h.proj y) ![mfderiv (𝓡 4) (𝓡 4) h.proj y v] := by
    have hpb : ∀ (α : (p : M) → TangentSpace (𝓡 4) p [⋀^Fin 1]→L[ℝ] ℝ),
        pullback (𝓡 4) (𝓡 4) h.proj α y ![v] =
          α (h.proj y) ![mfderiv (𝓡 4) (𝓡 4) h.proj y v] := fun α => by
      rw [pullback_apply]
      exact congrArg _ (funext fun k => by fin_cases k; rfl)
    have hsame : ∀ {i : ι}, h.proj y ∈ L.baseSet i → |h.height y| < D.width →
        theta ρ (twist n x) i (h.proj y) = theta ρ n i (h.proj y) := fun hi hy =>
      theta_twist hn hx (lt_level hy) hi
    rcases a with ⟨i, _ | _⟩ <;> rcases b with ⟨j, _ | _⟩
    · exact ⟨twist n x, hn', fun z _ => rfl, hpb _, hpb _⟩
    · refine ⟨n, hn, fun z hz => ?_, ?_, hpb _⟩
      · show (_ * (D.foldUnit h L j z)ᴴ).det = _
        rw [Matrix.det_mul, Matrix.det_conjTranspose,
          (D.foldUnit_mem h L (proj_mem hz.2) (abs_lt_of_mixed hz.1 hz.2 (by simp))).2, star_one,
          mul_one]
      · show pullback (𝓡 4) (𝓡 4) h.proj (theta ρ (twist n x) i) y ![v] = _
        rw [hpb, hsame hi (abs_lt_of_mixed ha hb (by simp))]
    · refine ⟨n, hn, fun z hz => ?_, hpb _, ?_⟩
      · show (D.foldUnit h L i z * _).det = _
        rw [Matrix.det_mul,
          (D.foldUnit_mem h L (proj_mem hz.1) (abs_lt_of_mixed hz.1 hz.2 (by simp))).2, one_mul]
      · show pullback (𝓡 4) (𝓡 4) h.proj (theta ρ (twist n x) j) y ![v] = _
        rw [hpb, hsame hj (abs_lt_of_mixed ha hb (by simp))]
    · refine ⟨n, hn, fun z hz => ?_, hpb _, hpb _⟩
      show (Existence.coordMinus L ρ n i j (h.proj z)).det = _
      have hp : h.proj z ∈ L.baseSet i ∩ L.baseSet j := ⟨proj_mem hz.1, proj_mem hz.2⟩
      rw [det_coordMinus hp, IsLift.det_coordPlus hp]
  have he : (fun z => (D.doublePlus L ρ n x h a b z).det) =ᶠ[𝓝 y]
      (fun q => (Existence.coordPlus L ρ m a.1 b.1 q).det) ∘ h.proj :=
    Filter.eventually_of_mem
      (((isOpen_doubleBase a).inter (isOpen_doubleBase b)).mem_nhds ⟨ha, hb⟩) hev
  rw [he.mfderiv_eq, hev y ⟨ha, hb⟩, hfa, hfb,
    mfderiv_comp y (mdifferentiableAt_det_coordPlus hm hi hj)
      (h.contMDiff_proj.mdifferentiableAt (by simp))]
  exact hm.mfderiv_det hw hi hj _

omit hn' hW in
/-- The form of `x` vanishes below the level. -/
theorem cochainForm_eq_zero_of_lt {p : M} (hp : f p < c) :
    cochainForm (𝓡 4) ρ 2 (realCochain x) p = 0 := by
  refine cochainForm_eq_zero fun t ht => ?_
  simp [realCochain, hx (t 0) (t 1) (t 2) p (hn.tsupport_subset _ (ht 0))
    (hn.tsupport_subset _ (ht 1)) (hn.tsupport_subset _ (ht 2)) hp]

/-- **The spin-c structure of a twist and its connection.** -/
theorem exists_connection {g' : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun y : h.Double => TangentSpace (𝓡 4) y)}
    (hg' : ∀ y v w, g'.inner y v w = D.foldForm h y v w) {R : Orientation (𝓡 4) h.Double}
    (hup : ∀ y, 0 < h.height y → R.PreservesAt o h.proj y)
    (hdown : ∀ y, h.height y < 0 → R.PreservesAt (-o) h.proj y) :
    ∃ (S : SpincStructureFour g' R) (A : DeterminantConnection S),
      A.lineConnection.HasCurvature
        (pullback (𝓡 4) (𝓡 4) h.proj (cochainForm (𝓡 4) ρ 2 (realCochain n)) +
          (2 : ℝ) • h.upperPullback (cochainForm (𝓡 4) ρ 2 (realCochain x))) := by
  have hidx : ∀ y, ∃ a, y ∈ D.doubleBase L h a := by
    intro y
    obtain ⟨i, hi⟩ : ∃ i, h.proj y ∈ L.baseSet i := by
      by_contra hne
      rw [not_exists] at hne
      have h0 : ∀ i, ρ i (h.proj y) = 0 := fun i =>
        image_eq_zero_of_notMem_tsupport fun hi => hne i (hn.tsupport_subset i hi)
      simpa [h0] using hn.partition.sum_eq (h.proj y)
    by_cases hy : -D.width < h.height y
    · exact ⟨(i, false), hi, hy⟩
    · exact ⟨(i, true), hi, show h.height y < -(D.width / 2) by linarith [D.width_pos]⟩
  choose idx hidx using hidx
  let S : SpincStructureFour g' R := {
    Index := ι × Bool
    baseSet := D.doubleBase L h
    isOpen_baseSet := isOpen_doubleBase
    indexAt := idx
    mem_baseSet_at := hidx
    coordPlus := D.doublePlus L ρ n x h
    coordMinus := D.doubleMinus L ρ n x h
    coordPlus_mem_unitaryGroup := fun a b y hy => doublePlus_mem hn hn' hx hy.1 hy.2
    coordMinus_mem_unitaryGroup := fun a b y hy => doubleMinus_mem hn hn' hx hy.1 hy.2
    coordPlus_mul := fun a b d y hy => doublePlus_mul hn hn' hW hx hy.1.1 hy.1.2 hy.2
    coordMinus_mul := fun a b d y hy => doubleMinus_mul hn hn' hW hx hy.1.1 hy.1.2 hy.2
    contMDiffOn_coordPlus := fun a b r s => (contMDiffOn_double hn hn' a b r s).1
    contMDiffOn_coordMinus := fun a b r s => (contMDiffOn_double hn hn' a b r s).2
    clifford := D.doubleClifford L h
    contMDiffOn_clifford := fun a r s => by
      rcases a with ⟨i, _ | _⟩
      · exact D.contMDiffOn_bandClifford h L i r s
      · exact (contMDiffOn_mirrorClifford h L i r s).mono fun p hp => hp.1
    clifford_coordChange := fun a b y hy v => doubleClifford_change hn hy.1 hy.2 v
    conjTranspose_clifford_mul := fun a y hy v => by
      rw [hg']
      rcases a with ⟨i, _ | _⟩
      · exact D.conjTranspose_bandClifford_mul h L hy.1 v
      · exact D.conjTranspose_mirrorClifford_mul h L hy.1 (le_of_lt hy.2) v
    clifford_orientation := fun a y hy b hb hp => by
      rcases a with ⟨i, _ | _⟩
      · exact bandClifford_orientation hg' hup hdown hy b hb hp
      · exact mirrorClifford_orientation hg' hdown hy.1 (le_of_lt hy.2) b hb hp }
  let A : DeterminantConnection S := {
    form := doubleForm ρ n x h
    contDiffOn_form := fun a y₀ => by
      rcases a with ⟨i, _ | _⟩
      · exact (((isSmoothForm_theta hn.partition i).pullback h.contMDiff_proj) y₀).mono
          inter_subset_left
      · exact (((isSmoothForm_theta hn.partition i).pullback h.contMDiff_proj) y₀).mono
          inter_subset_left
    mfderiv_det_coordPlus := fun a b y hy v =>
      mfderiv_det_doublePlus hn hn' hW hx hy.1 hy.2 v }
  refine ⟨S, A, ?_⟩
  rintro ⟨i, _ | _⟩ y hy
  · have hw := hW _ (proj_nonneg y)
    show extDeriv (𝓡 4) (pullback (𝓡 4) (𝓡 4) h.proj (theta ρ (twist n x) i)) y = _
    rw [extDeriv_pullback (isSmoothForm_theta hn.partition i) h.contMDiff_proj]
    have htw : realCochain (twist n x) = realCochain n + (2 : ℝ) • realCochain x := by
      funext t
      simp [realCochain, twist]
    have hθ := hn'.extDeriv_theta hw hy.1
    rw [htw, cochainForm_add, cochainForm_smul] at hθ
    have hup' : h.upperPullback (cochainForm (𝓡 4) ρ 2 (realCochain x)) y =
        pullback (𝓡 4) (𝓡 4) h.proj (cochainForm (𝓡 4) ρ 2 (realCochain x)) y := by
      by_cases ht : 0 < h.height y
      · exact RegularZero.upperPullback_of_pos ht
      · have hlow : -D.width < h.height y := hy.2
        have h0 := cochainForm_eq_zero_of_lt hn hx (p := h.proj y)
          (lt_level (D := D) (abs_lt.2 ⟨hlow, by linarith [D.width_pos]⟩))
        rw [RegularZero.upperPullback_of_not_pos ht, pullback, h0]
        ext v
        rfl
    rw [Pi.add_apply, Pi.smul_apply, hup']
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [pullback_apply, hθ]
    rfl
  · have hneg : ¬0 < h.height y := fun ht => by
      have hlow : h.height y < -(D.width / 2) := hy.2
      linarith [D.width_pos]
    show extDeriv (𝓡 4) (pullback (𝓡 4) (𝓡 4) h.proj (theta ρ n i)) y = _
    rw [extDeriv_pullback (isSmoothForm_theta hn.partition i) h.contMDiff_proj, Pi.add_apply,
      Pi.smul_apply, RegularZero.upperPullback_of_not_pos hneg, smul_zero, add_zero]
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [pullback_apply, hn.extDeriv_theta (hW _ (proj_nonneg y)) hy.1]
    rfl

end FoldData

set_option maxSynthPendingDepth 3 in
/-- **Two Chern squares on the double**, with difference `4 ∫ ω ∧ ξ + 4 ∫ ξ ∧ ξ`. -/
theorem exists_double_chernSquares [T2Space M] [CompactSpace M] (hn : IsLift L ρ W n)
    (hn' : IsLift L ρ W (twist n x)) (h : RegularZero 4 f) (hc : 0 < c)
    (hW : ∀ p, 0 ≤ f p → p ∈ W)
    (hx : ∀ i j k p, p ∈ L.baseSet i → p ∈ L.baseSet j → p ∈ L.baseSet k → f p < c →
      x i j k = 0) :
    ∃ (g' : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4)) (fun y : h.Double =>
        TangentSpace (𝓡 4) y))
      (R : Orientation (𝓡 4) h.Double) (S S' : SpincStructureFour g' R)
      (A : DeterminantConnection S) (A' : DeterminantConnection S') (q q' : ℝ),
      A.lineConnection.IsChernSquare R q ∧ A'.lineConnection.IsChernSquare R q' ∧
        q' - q = 4 * integral (𝓡 4) o (wedgeForms (cochainForm (𝓡 4) ρ 2 (realCochain n))
            (cochainForm (𝓡 4) ρ 2 (realCochain x))) +
          4 * integral (𝓡 4) o (wedgeForms (cochainForm (𝓡 4) ρ 2 (realCochain x))
            (cochainForm (𝓡 4) ρ 2 (realCochain x))) := by
  obtain ⟨D⟩ := exists_foldData g o h.contMDiff h.mvfderiv_ne_zero hc
  obtain ⟨g', hg'⟩ := D.exists_metric h
  obtain ⟨R, hup, hdown, -⟩ := h.exists_orientation o
  obtain ⟨S', A', hA'⟩ := FoldData.exists_connection hn hn' hW hx hg' hup hdown
  have hzero : twist n (0 : ι → ι → ι → ℤ) = n := by
    funext i j k
    simp [twist]
  obtain ⟨S, A, hA⟩ := FoldData.exists_connection (x := 0) hn (hzero.symm ▸ hn) hW
    (fun _ _ _ _ _ _ _ _ => rfl) hg' hup hdown
  have h0 : h.upperPullback (cochainForm (𝓡 4) ρ 2 (realCochain (0 : ι → ι → ι → ℤ))) = 0 := by
    rw [show realCochain (0 : ι → ι → ι → ℤ) = 0 by funext t; simp [realCochain],
      cochainForm_zero]
    funext y
    by_cases hy : 0 < h.height y
    · rw [RegularZero.upperPullback_of_pos hy, pullback_zero]
    · exact RegularZero.upperPullback_of_not_pos hy
  rw [h0, smul_zero, add_zero] at hA
  set w₁ := cochainForm (𝓡 4) ρ 2 (realCochain n)
  set e₁ := cochainForm (𝓡 4) ρ 2 (realCochain x)
  refine ⟨g', R, S, S', A, A', _, _, (hA.isChernSquare_iff R _).2 rfl,
    (hA'.isChernSquare_iff R _).2 rfl, ?_⟩
  have hC : IsCompact {p : M | c ≤ f p} :=
    (isClosed_le continuous_const h.contMDiff.continuous).isCompact
  have hCf : {p : M | c ≤ f p} ⊆ {p | 0 < f p} := fun p hp => lt_of_lt_of_le hc hp
  have hw₁ : IsSmoothForm (𝓡 4) w₁ := hn.partition.isSmoothForm_cochainForm _
  have he₁ : IsSmoothForm (𝓡 4) e₁ := hn.partition.isSmoothForm_cochainForm _
  have he₁0 : ∀ p ∉ {p : M | c ≤ f p}, e₁ p = 0 := fun p hp =>
    FoldData.cochainForm_eq_zero_of_lt hn hx (not_le.1 hp)
  have hwedge : ∀ α : (p : M) → TangentSpace (𝓡 4) p [⋀^Fin 2]→L[ℝ] ℝ,
      ∀ p ∉ {p : M | c ≤ f p}, wedgeForms α e₁ p = 0 := fun α p hp => by
    show wedgeAt (E := (EuclideanSpace ℝ (Fin 4))) (α p) (e₁ p) = 0
    rw [he₁0 p hp]
    exact RegularZero.wedgeAt_zero_right _
  rw [integral_wedgeForms_add_two_smul R (hw₁.pullback h.contMDiff_proj)
      (RegularZero.isSmoothForm_upperPullback hC hCf he₁ he₁0),
    RegularZero.wedgeForms_upperPullback_right e₁ (a' := w₁) (fun _ _ => rfl),
    RegularZero.wedgeForms_upperPullback,
    RegularZero.integral_upperPullback o R hup hC hCf
      (WedgeAlgebra.isSmoothForm_wedgeForms hw₁ he₁) (hwedge w₁),
    RegularZero.integral_upperPullback o R hup hC hCf
      (WedgeAlgebra.isSmoothForm_wedgeForms he₁ he₁) (hwedge e₁)]
  ring

end Manifold.SpincStructureFour.Existence
