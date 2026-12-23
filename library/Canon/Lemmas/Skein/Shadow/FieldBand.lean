/-
Thin bands along a horizontal field over the cores of a family of bands modulo the lattice.
-/
import Canon.Lemmas.Skein.Shadow.FlatBand

/-!
# Thin bands along a horizontal field

Let `b` be a family of bands of `ℝ³` modulo the lattice `ℤ² × 0` and `W i` smooth horizontal
vector fields along its cores, with period `1`.  The *field band* `Skein.Shadow.fieldBand b W w`
is the straight band of half-width `w` along the cores in the direction of the fields.  If the
cores project regularly and the fields are nowhere tangent to the shadows of the cores, the field
bands of small width are diagrams (`Skein.Shadow.IsDiagram`); and a diagram is isotopic,
downstairs, to the field band over its cores along a field which leaves the cores to the same
side as its own bands.

## Main definitions and results

* `Skein.Shadow.IsBandFamilyMod.add_one_sub_eq`: the period vector of a band modulo the lattice
  does not depend on the point.
* `Skein.Shadow.fieldBand`: the band along a horizontal field.
* `Skein.Shadow.exists_pos_forall_isDiagram_fieldBand`: thin bands along a field transverse to
  the shadows of regularly projecting cores are diagrams.
* `Skein.Shadow.isotopic_fieldBand`: a diagram is isotopic to the thin band over its cores along
  a field on the same side.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein

namespace Shadow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The band of half-width `w` along the cores of the maps `b i` in the direction of the
horizontal fields `W i`: the points `b i (s, 0) + w t (W i s, 0)`. -/
def fieldBand {n : ℕ} (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (W : Fin n → ℝ → ℝ × ℝ)
    (w : ℝ) (i : Fin n) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  b i (q.1, 0) + (w * q.2) • !₂[(W i q.1).1, (W i q.1).2, 0]

/-- The determinant of two vectors of the plane is linear in the second vector. -/
theorem det_smul_right (a b : ℝ × ℝ) (c : ℝ) : det a (c • b) = c * det a b := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- The shadow of a horizontal vector. -/
theorem shadow_horizontal (x : ℝ × ℝ) :
    shadow (!₂[x.1, x.2, 0] : EuclideanSpace ℝ (Fin 3)) = x := by
  simp [shadow_apply]

/-- **The period vector of a band.**  The period vector of a band modulo the lattice does not
depend on the point. -/
theorem IsBandFamilyMod.add_one_sub_eq {n : ℕ} {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb : IsBandFamilyMod gridLattice b) (i : Fin n) (s t : ℝ) :
    b i (s + 1, t) - b i (s, t) = b i (1, 0) - b i (0, 0) := by
  obtain ⟨γ, -, hγ⟩ := RibbonGrid.isLatticeCover_torusCover.exists_period (hb.1 i).continuous
    (hb.2.1 i)
  have h1 := hγ (s, t)
  have h2 := hγ (0, 0)
  simp only [zero_add] at h2
  rw [h1, h2]
  abel

section Field

variable {n : ℕ} {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {W : Fin n → ℝ → ℝ × ℝ}
  {i : Fin n}

/-- The core of a field band is the core of the band. -/
theorem fieldBand_zero_right (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (W : Fin n → ℝ → ℝ × ℝ) (w : ℝ) (i : Fin n) (s : ℝ) :
    fieldBand b W w i (s, 0) = b i (s, 0) := by
  simp [fieldBand]

/-- The field band of half-width `w` is the field band of half-width `1` made thinner. -/
theorem thinBand_fieldBand (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (W : Fin n → ℝ → ℝ × ℝ) (w : ℝ) : thinBand w (fieldBand b W 1) = fieldBand b W w := by
  funext i p
  obtain ⟨s, t⟩ := p
  rw [thinBand_apply]
  simp [fieldBand]

/-- A field band along a smooth field over a smooth band is smooth. -/
theorem contDiff_fieldBand (hb : ContDiff ℝ ∞ (b i)) (hW : ContDiff ℝ ∞ (W i)) (w : ℝ) :
    ContDiff ℝ ∞ (fieldBand b W w i) := by
  have hvec : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      (!₂[(W i q.1).1, (W i q.1).2, 0] : EuclideanSpace ℝ (Fin 3)) := by
    rw [contDiff_euclidean]
    intro j
    fin_cases j
    · simpa using (hW.comp contDiff_fst).fst
    · simpa using (hW.comp contDiff_fst).snd
    · simpa using (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ × ℝ => (0 : ℝ))
  exact (hb.comp (contDiff_fst.prodMk contDiff_const)).add
    ((contDiff_const.mul contDiff_snd).smul hvec)

/-- The derivative of a field band along its core is the velocity of the core. -/
theorem fderiv_fieldBand_fst (hb : ContDiff ℝ ∞ (b i)) {w s : ℝ}
    (hf : DifferentiableAt ℝ (fieldBand b W w i) (s, 0)) :
    fderiv ℝ (fieldBand b W w i) (s, 0) (1, 0) = fderiv ℝ (b i) (s, 0) (1, 0) :=
  fderiv_apply_one_zero_eq hf (hasDerivAt_fst_of_contDiff hb s 0)
    (fun r => fieldBand_zero_right b W w i r)

/-- The derivative of a field band across its core is the field, scaled by the half-width. -/
theorem fderiv_fieldBand_snd {w s : ℝ} (hf : DifferentiableAt ℝ (fieldBand b W w i) (s, 0)) :
    fderiv ℝ (fieldBand b W w i) (s, 0) (0, 1) =
      w • (!₂[(W i s).1, (W i s).2, 0] : EuclideanSpace ℝ (Fin 3)) := by
  refine fderiv_apply_zero_one_eq (g := fun r : ℝ =>
    b i (s, 0) + (w * r) • (!₂[(W i s).1, (W i s).2, 0] : EuclideanSpace ℝ (Fin 3))) hf ?_
    (fun r => rfl)
  have h1 : HasDerivAt (fun r : ℝ => w * r) w 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul w
  simpa using (h1.smul_const
    (!₂[(W i s).1, (W i s).2, 0] : EuclideanSpace ℝ (Fin 3))).const_add (b i (s, 0))

end Field

/-- **Thin bands along a field.**  Over the cores of a family of bands modulo the lattice which
project regularly, the bands of small half-width along smooth periodic horizontal fields whose
shadows are nowhere tangent to the shadows of the cores form a diagram. -/
theorem exists_pos_forall_isDiagram_fieldBand {n : ℕ}
    {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hb : IsBandFamilyMod gridLattice b)
    (hreg : IsRegularCores fun i s => b i (s, 0)) {W : Fin n → ℝ → ℝ × ℝ}
    (hW : ∀ i, ContDiff ℝ ∞ (W i)) (hper : ∀ i s, W i (s + 1) = W i s)
    (hdet : ∀ i s, det (shadow (fderiv ℝ (b i) (s, 0) (1, 0))) (W i s) ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : ℝ, 0 < w → w ≤ ε → IsDiagram (fieldBand b W w) := by
  have hF : ∀ (w : ℝ) (i : Fin n), ContDiff ℝ ∞ (fieldBand b W w i) := fun w i =>
    contDiff_fieldBand (hb.1 i) (hW i) w
  have hFd : ∀ (w : ℝ) (i : Fin n) (s : ℝ), DifferentiableAt ℝ (fieldBand b W w i) (s, 0) :=
    fun w i s => ((hF w i).differentiable (by simp)).differentiableAt
  have hFdet : ∀ (w : ℝ), w ≠ 0 → ∀ (i : Fin n) (s : ℝ),
      det (shadow (fderiv ℝ (fieldBand b W w i) (s, 0) (1, 0)))
        (shadow (fderiv ℝ (fieldBand b W w i) (s, 0) (0, 1))) ≠ 0 := by
    intro w hw i s
    rw [fderiv_fieldBand_fst (hb.1 i) (hFd w i s), fderiv_fieldBand_snd (hFd w i s), map_smul,
      shadow_horizontal, det_smul_right]
    exact mul_ne_zero hw (hdet i s)
  have hgerm : IsBandGermMod gridLattice (fieldBand b W 1) := by
    refine ⟨hF 1, fun i s t => ?_, fun i s => injective_of_det_shadow_ne_zero
      (hFdet 1 one_ne_zero i s), fun i j s s' h => ?_⟩
    · have e : fieldBand b W 1 i (s + 1, t) - fieldBand b W 1 i (s, t) =
          b i (s + 1, 0) - b i (s, 0) := by
        simp only [fieldBand, hper]
        abel
      rw [e]
      exact hb.2.1 i s 0
    · rw [fieldBand_zero_right, fieldBand_zero_right] at h
      obtain ⟨hij, -, hk⟩ := hb.2.2.2 i j s 0 s' 0 (by simp) (by simp) h
      exact ⟨hij, hk⟩
  obtain ⟨ε, hε, hthin⟩ :=
    RibbonGrid.isLatticeCover_torusCover.exists_pos_forall_isBandFamilyMod_thinBand
      (F := fun _ => fieldBand b W 1) (fun i => (hF 1 i).comp contDiff_snd) (fun _ _ => hgerm)
  refine ⟨ε, hε, fun w hw hwε => ⟨?_, hFdet w hw.ne', ?_⟩⟩
  · have := hthin 0 (by simp) w hw hwε
    rwa [thinBand_fieldBand] at this
  · have e : (fun i s => fieldBand b W w i (s, 0)) = fun i s => b i (s, 0) := by
      funext i s
      exact fieldBand_zero_right b W w i s
    rw [e]
    exact hreg

/-- **A diagram and its field band.**  A diagram is isotopic to the thin bands over its cores
along a field which leaves the cores to the same side as the bands of the diagram. -/
theorem isotopic_fieldBand [T2Space M] {π : EuclideanSpace ℝ (Fin 3) → M}
    (hπ : IsLatticeCover I π gridLattice) {n : ℕ}
    {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hb : IsDiagram b) {W : Fin n → ℝ → ℝ × ℝ}
    (hper : ∀ i s, W i (s + 1) = W i s)
    (hside : ∀ i s, 0 < det (shadow (fderiv ℝ (b i) (s, 0) (1, 0))) (W i s) *
      det (shadow (fderiv ℝ (b i) (s, 0) (1, 0))) (shadow (fderiv ℝ (b i) (s, 0) (0, 1))))
    {w : ℝ} (hw : 0 < w) (hb' : IsDiagram (fieldBand b W w)) :
    (hπ.link hb.isBandFamilyMod).IsotopicB (hπ.link hb'.isBandFamilyMod) := by
  have hB := hb.isBandFamilyMod
  have hB' := hb'.isBandFamilyMod
  refine hπ.isotopic_of_core_eq hB hB' (fun i s t => ?_)
    (fun i s => fieldBand_zero_right b W w i s) (fun i s u hu x y h => ?_) (hπ.coe_link hB)
    (hπ.coe_link hB')
  · rw [IsBandFamilyMod.add_one_sub_eq hB i s t]
    have e : fieldBand b W w i (s + 1, t) - fieldBand b W w i (s, t) =
        b i (s + 1, 0) - b i (s, 0) := by
      simp only [fieldBand, hper]
      abel
    rw [e, IsBandFamilyMod.add_one_sub_eq hB i s 0]
  · have hf : DifferentiableAt ℝ (fieldBand b W w i) (s, 0) :=
      ((hB'.1 i).differentiable (by simp)).differentiableAt
    rw [fderiv_fieldBand_snd hf] at h
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hs := hside i s
    simp only [det, shadow_apply] at hs
    set T := fderiv ℝ (b i) (s, 0) (1, 0) with hT
    set N := fderiv ℝ (b i) (s, 0) (0, 1) with hN
    have key : y * ((1 - u) * (T 0 * N 1 - T 1 * N 0) +
        u * w * (T 0 * (W i s).2 - T 1 * (W i s).1)) = 0 := by
      linear_combination T 0 * h1 - T 1 * h0
    have hne : (1 - u) * (T 0 * N 1 - T 1 * N 0) +
        u * w * (T 0 * (W i s).2 - T 1 * (W i s).1) ≠ 0 := by
      have hu0 := hu.1
      have hu1 := hu.2
      rcases lt_or_gt_of_ne (show T 0 * N 1 - T 1 * N 0 ≠ 0 from fun h0 => by
        rw [h0, mul_zero] at hs
        exact lt_irrefl _ hs) with hneg | hpos
      · have hWneg : T 0 * (W i s).2 - T 1 * (W i s).1 < 0 := by
          by_contra hcon
          have := mul_nonpos_of_nonneg_of_nonpos (not_lt.1 hcon) hneg.le
          linarith
        have h1' : (1 - u) * (T 0 * N 1 - T 1 * N 0) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) hneg.le
        have h2' : u * w * (T 0 * (W i s).2 - T 1 * (W i s).1) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hWneg.le
        rcases hu0.eq_or_lt with hz | hz
        · rw [← hz]
          simp only [sub_zero, one_mul, zero_mul, add_zero]
          exact hneg.ne
        · have : u * w * (T 0 * (W i s).2 - T 1 * (W i s).1) < 0 :=
            mul_neg_of_pos_of_neg (by positivity) hWneg
          linarith
      · have hWpos : 0 < T 0 * (W i s).2 - T 1 * (W i s).1 := by
          by_contra hcon
          have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hcon) hpos.le
          linarith
        have h1' : 0 ≤ (1 - u) * (T 0 * N 1 - T 1 * N 0) :=
          mul_nonneg (by linarith) hpos.le
        rcases hu0.eq_or_lt with hz | hz
        · rw [← hz]
          simp only [sub_zero, one_mul, zero_mul, add_zero]
          exact hpos.ne'
        · have : 0 < u * w * (T 0 * (W i s).2 - T 1 * (W i s).1) :=
            mul_pos (by positivity) hWpos
          linarith
    exact (mul_eq_zero.1 key).resolve_right hne

end Shadow

end Skein
