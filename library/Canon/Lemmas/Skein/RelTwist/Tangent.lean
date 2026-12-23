/-
Germs of bands with the same cores and the same tangent half-planes along them.
-/
import Canon.Lemmas.Skein.RelTwist.Family

/-!
# Bands with the same tangent half-planes along their cores

Two germs of families of annuli and Möbius bands with the same cores, the same types, and the
same tangent half-planes along the cores have thin bands which are carried one to the other by
ambient isotopies (`Skein.thinCarries_of_tangent`).  In the coordinates of thickenings of the
bands of the first germ, the second germ is the plane of the first two coordinates displaced by
a field which vanishes on the first axis; the tangency says that along the axis the displaced
plane leaves the axis on the same side as the plane, so that the displacements by the multiples
`l • D`, `0 ≤ l ≤ 1`, of the field are a family of germs from the first germ to the second.

* `Skein.IsTwistedBandGerm.not_periodic_of_antiperiodic`: a band of a germ is not both an
  annulus and a Möbius band.
* `Skein.IsTwistedBandGerm.apply_add_of_sameType`: germs of the same types have the same signs.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

open BallStandard RelTwist

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}

omit [IsManifold I ∞ M] in
/-- A band of a germ of a family of annuli and Möbius bands is not both an annulus and a Möbius
band. -/
theorem IsTwistedBandGerm.not_periodic_of_antiperiodic {b : Fin n → ℝ × ℝ → M}
    (hb : IsTwistedBandGerm I b) {i : Fin n}
    (h : ∀ s u, b i (s + 2 * Real.pi, u) = b i (s, -u)) :
    ¬ ∀ s u, b i (s + 2 * Real.pi, u) = b i (s, u) := by
  intro h'
  set R : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ) with hR
  have hbR : b i = fun q => b i (R q) := by
    funext q
    rw [← h' q.1 q.2, h q.1 q.2]
    rfl
  have hR0 : R (0, 0) = (0, 0) := by simp [hR]
  have hRd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) R (0, 0) :=
    R.differentiableAt.mdifferentiableAt
  have hbd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (b i) (R (0, 0)) :=
    (hb.1 i).mdifferentiableAt (by simp)
  have hcomp : mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q => b i (R q)) (0, 0) =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (R (0, 0))).comp
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) R (0, 0)) := mfderiv_comp (0, 0) hbd hRd
  have hpt : ∀ x y : ℝ × ℝ, x = y → ∀ w : ℝ × ℝ,
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) x w : E) = mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) y w := by
    rintro x _ rfl w
    rfl
  have h1 : (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (0, 0) ((0, 1) : ℝ × ℝ) : E) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (0, 0) (R (0, 1)) := by
    conv_lhs => rw [hbR]
    rw [hcomp, mfderiv_eq_fderiv, R.fderiv]
    exact hpt _ _ hR0 _
  have h2 := hb.2.2.1 i 0 h1
  have h3 : (1 : ℝ) = -1 := by simpa [hR] using congrArg Prod.snd h2
  norm_num at h3

omit [IsManifold I ∞ M] in
/-- Two germs of families of annuli and Möbius bands of the same types have the same signs: if
the `i`-th band of the first is an annulus (`ε = 1`) or a Möbius band (`ε = -1`), so is the
`i`-th band of the second. -/
theorem IsTwistedBandGerm.apply_add_of_sameType {g g' : Fin n → ℝ × ℝ → M}
    (hg : IsTwistedBandGerm I g) (hg' : IsTwistedBandGerm I g')
    (htype : Diagram.MarkedDiagram.SameType g' g) {i : Fin n} {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hper : ∀ s u, g i (s + 2 * Real.pi, u) = g i (s, ε * u)) (s u : ℝ) :
    g' i (s + 2 * Real.pi, u) = g' i (s, ε * u) := by
  rcases hε with rfl | rfl
  · rw [one_mul]
    exact (htype i).2 (fun s u => by rw [hper, one_mul]) s u
  · rw [neg_one_mul]
    rcases hg'.2.1 i with h | h
    · exact absurd ((htype i).1 h)
        (hg.not_periodic_of_antiperiodic fun s u => by rw [hper, neg_one_mul])
    · exact h s u

/-- The turn of a sum. -/
theorem RelTwist.turn_add (ε : ℝ) (x y : E3) : turn ε (x + y) = turn ε x + turnL ε y := by
  have h := turn_sub_turn ε (x + y) x
  rw [add_sub_cancel_left] at h
  rw [← h]
  abel

/-- A positive lower bound of finitely many positive numbers. -/
theorem RelTwist.exists_pos_forall_le_fin {δ : Fin n → ℝ} (h : ∀ i, 0 < δ i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε ≤ δ i := by
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min δ
    exact ⟨δ i₀, h i₀, hi₀⟩

variable [T2Space M]

/-- **Bands with the same tangent half-planes.**  Let `g` and `g'` be germs of families of
annuli and Möbius bands in an oriented Hausdorff three-manifold with the same cores and the same
types, such that at every point of the cores the bands of `g'` leave the core into the same
half-plane as the bands of `g`: the derivative of `g' i` across the core is a positive multiple
of that of `g i`, up to a multiple of the direction of the core.  Then the thin bands of `g` are
carried to the thin bands of `g'` by ambient isotopies. -/
theorem thinCarries_of_tangent (hE : Module.finrank ℝ E = 3) (o : Manifold.Orientation I M)
    {g g' : Fin n → ℝ × ℝ → M} (hg : IsTwistedBandGerm I g) (hg' : IsTwistedBandGerm I g')
    (hcore : ∀ i s, g' i (s, 0) = g i (s, 0)) (htype : Diagram.MarkedDiagram.SameType g' g)
    (htan : ∀ i s, ∃ a r : ℝ, 0 < r ∧
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g' i) (s, 0) ((0, 1) : ℝ × ℝ) : E) =
        a • (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g i) (s, 0) ((1, 0) : ℝ × ℝ) : E) +
          r • (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g i) (s, 0) ((0, 1) : ℝ × ℝ) : E)) :
    ThinCarries I g g' := by
  -- thickenings of the bands of `g`
  have hex := fun i => hg.exists_isCoreThickening o hE i
  choose ε N hε hper hN using hex
  have hper' : ∀ i s u, g' i (s + 2 * Real.pi, u) = g' i (s, ε i * u) := fun i =>
    hg.apply_add_of_sameType hg' htype (hε i) (hper i)
  -- the displacements of the bands of `g'` against the thickenings
  have hex2 : ∀ i, ∃ (δ : ℝ) (D : ℝ × ℝ → E3), 0 < δ ∧ ContDiff ℝ ∞ D ∧ (∀ s, D (s, 0) = 0) ∧
      (∀ s u, |u| ≤ δ → N i (planeIncl (s, u) + D (s, u)) = g' i (s, u)) ∧
      ∀ s u, D (s + 2 * Real.pi, u) = turnL (ε i) (D (s, ε i * u)) := fun i =>
    exists_displacement (hε i) (hN i).apply_turn (hN i).isLocalDiffeomorphAt (hg'.1 i)
      (fun s => by rw [hcore, (hN i).apply_planeIncl]) (hper' i)
  choose δ D hδ hD hD0 hDlift hDturn using hex2
  obtain ⟨δ₀, hδ₀, hδ₀le⟩ := exists_pos_forall_le_fin hδ
  -- the derivative of the displacement across the axis
  have hDu : ∀ i s, ∃ a r : ℝ, 0 < r ∧
      fderiv ℝ (D i) (s, 0) (0, 1) = planeIncl (a, r - 1) := by
    intro i s
    obtain ⟨a, r, hr, hEq⟩ := htan i s
    refine ⟨a, r, hr, ?_⟩
    have hℓ : ContDiff ℝ ∞ fun p : ℝ × ℝ => planeIncl p + D i p :=
      planeIncl.contDiff.add (hD i)
    have h1 := (hN i).mfderiv_eq_of_lift hℓ (fun s => by rw [hD0, add_zero]) (hδ i)
      (hDlift i) s (0, 1)
    have h2 : fderiv ℝ (fun p : ℝ × ℝ => planeIncl p + D i p) (s, 0) =
        planeIncl + fderiv ℝ (D i) (s, 0) :=
      (planeIncl.hasFDerivAt.add ((hD i).differentiable (by simp) _).hasFDerivAt).fderiv
    rw [h2, add_apply] at h1
    obtain ⟨L, hL⟩ : ∃ L : E3 →L[ℝ] E, L = mfderiv (𝓡 3) I (N i) (planeIncl (s, 0)) :=
      ⟨_, rfl⟩
    have hLinj : Injective L := by
      rw [hL]
      exact ((hN i).bijective_mfderiv s).1
    have hEq' : L (planeIncl (0, 1) + fderiv ℝ (D i) (s, 0) (0, 1)) =
        a • L (planeIncl (1, 0)) + r • L (planeIncl (0, 1)) := by
      rw [hL]
      rw [(hN i).mfderiv_eq s (1, 0), (hN i).mfderiv_eq s (0, 1), h1] at hEq
      exact hEq
    have hpl : planeIncl (a, r) =
        a • planeIncl ((1 : ℝ), (0 : ℝ)) + r • planeIncl ((0 : ℝ), (1 : ℝ)) := by
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      ext <;> simp
    have hEq'' : L (planeIncl (0, 1) + fderiv ℝ (D i) (s, 0) (0, 1)) = L (planeIncl (a, r)) := by
      rw [hEq', hpl, map_add, map_smul, map_smul]
    have h3 := hLinj hEq''
    rw [← eq_sub_iff_add_eq'] at h3
    rw [h3, ← map_sub]
    congr 1
    ext <;> simp
  -- the family of germs
  set Γ : Fin n → ℝ × ℝ × ℝ → E3 := fun i x => planeIncl x.2 + x.1 • D i x.2 with hΓdef
  have hΓ : ∀ i, ContDiff ℝ ∞ (Γ i) := fun i =>
    (planeIncl.contDiff.comp contDiff_snd).add (contDiff_fst.smul ((hD i).comp contDiff_snd))
  have hgerm : ∀ i, ∀ l ∈ Icc (0 : ℝ) 1, IsLiftGerm (ε i) fun q => Γ i (l, q) := by
    intro i l hl
    have hε2 : ε i * ε i = 1 := by rcases hε i with h | h <;> rw [h] <;> norm_num
    refine ⟨(hΓ i).comp (contDiff_const.prodMk contDiff_id), fun s => ?_, fun s u => ?_,
      fun s => Or.inl ?_⟩
    · simp only [hΓdef]
      rw [hD0, smul_zero, add_zero]
    · simp only [hΓdef]
      rw [turn_add, turn_planeIncl, ← mul_assoc, hε2, one_mul, hDturn, turnL_smul]
    · obtain ⟨a, r, hr, hEq⟩ := hDu i s
      have h2 : fderiv ℝ (fun q : ℝ × ℝ => Γ i (l, q)) (s, 0) =
          planeIncl + l • fderiv ℝ (D i) (s, 0) :=
        (planeIncl.hasFDerivAt.add
          (((hD i).differentiable (by simp) _).hasFDerivAt.const_smul l)).fderiv
      rw [h2, add_apply, smul_apply, hEq]
      have h3 : (planeIncl ((0 : ℝ), (1 : ℝ)) + l • planeIncl (a, r - 1)) 1 =
          (1 - l) + l * r := by
        simp
        ring
      rw [h3]
      have h4 : 0 < (1 - l) + l * r := by
        rcases eq_or_lt_of_le hl.1 with h0 | h0
        · rw [← h0]
          norm_num
        · have := mul_pos h0 hr
          linarith [hl.2]
      exact h4.ne'
  have key := thinCarries_of_isLiftGerm_family hE hg hε hN hΓ hgerm
  have e0 : (fun i q => N i (Γ i (0, q))) = g := by
    funext i q
    simp only [hΓdef]
    rw [zero_smul, add_zero, (hN i).apply_planeIncl]
  rw [e0] at key
  refine key.trans (thinCarries_of_eqOn hδ₀ fun i s t ht => ?_)
  simp only [hΓdef]
  rw [one_smul]
  exact hDlift i s t (ht.trans (hδ₀le i))

end Skein
