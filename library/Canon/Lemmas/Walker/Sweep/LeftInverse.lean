/-
The side of a bent slope has a smooth left inverse.
-/
import Canon.Lemmas.Walker.Sweep.Path
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Reading off an element from its slides

Let `A` be an element of `SU(2)` and slide it by `p c` and by `q c`, where `c` is half the trace of
`A` and `p`, `q` are smooth monotone functions.  If one of the two numbers has absolute value less
than `1`, then `A` is a smooth function of the two results.

So the representations of a surface group on the side of a bent slope determine, smoothly, those of
the free group from which they come.

## Main results

* `ComparisonTheorems.Walker.Sweep.halfTrace_slide_lt`: sliding preserves the order of the traces.
* `ComparisonTheorems.Walker.Sweep.exists_contDiff_leftInverse_slide`: the smooth function.
* `ComparisonTheorems.Walker.Sweep.exists_contDiff_leftInverse_sideRep`: the case of a bent slope.
-/

open Matrix SU2Rep Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace ComparisonTheorems.Walker.Sweep

/-- A map to a vector space with closed image has a smooth left inverse if it has one locally. -/
theorem exists_contDiff_of_local {X E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] {k : X → E} {e : X → E'}
    (hk : IsClosed (range k)) (h : ∀ x₀, ∃ U ∈ 𝓝 (k x₀), ∃ L : E → E', ContDiffOn ℝ ∞ L U ∧
      ∀ x, k x ∈ U → L (k x) = e x) :
    ∃ L : E → E', ContDiff ℝ ∞ L ∧ ∀ x, L (k x) = e x := by
  obtain ⟨L, hL⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, E) (n := ⊤)
    (t := fun z => {v | ∀ x, k x = z → v = e x}) (fun z u hu v hv a b _ _ hab x hx => by
      rw [hu x hx, hv x hx, ← add_smul, hab, one_smul]) fun z => by
    by_cases hz : z ∈ range k
    · obtain ⟨x₀, rfl⟩ := hz
      obtain ⟨U, hU, L, hL, hLe⟩ := h x₀
      exact ⟨U, hU, L, hL.contMDiffOn, fun y hy x hx => by subst hx; exact hLe x hy⟩
    · exact ⟨(range k)ᶜ, hk.isOpen_compl.mem_nhds hz, fun _ => 0, contMDiffOn_const,
        fun y hy x hx => absurd ⟨x, hx⟩ hy⟩
  exact ⟨L, L.contMDiff.contDiff, fun x => hL _ x rfl⟩

variable {t u : ℝ} {p q : ℝ → ℝ} {A B : specialUnitaryGroup (Fin 2) ℂ}

/-- The determinant in terms of `1 + c` and `1 - c`, where `c` is half the trace. -/
theorem two_mul_slideDet (t : ℝ) (A : specialUnitaryGroup (Fin 2) ℂ) : 2 * slideDet t A =
    (1 + t) ^ 2 * (1 + halfTrace A) + (1 - t) ^ 2 * (1 - halfTrace A) := by
  unfold slideDet
  ring

/-- **Sliding preserves the order of the traces.** -/
theorem halfTrace_slide_lt (h : halfTrace A < halfTrace B) (htu : t ≤ u) (ht : -1 ≤ t) (hu : u ≤ 1)
    (ht' : t < 1) (hu' : -1 < u) : halfTrace (slide t A) < halfTrace (slide u B) := by
  have hA := neg_one_le_halfTrace A
  have hB := halfTrace_le_one B
  have h1 : 0 < (1 - t) ^ 2 * (1 - halfTrace A) :=
    mul_pos (pow_pos (by linarith) 2) (by linarith)
  have h2 : 0 < (1 + u) ^ 2 * (1 + halfTrace B) :=
    mul_pos (pow_pos (by linarith) 2) (by linarith)
  have h1' : 0 ≤ (1 + t) ^ 2 * (1 + halfTrace A) := mul_nonneg (sq_nonneg _) (by linarith)
  have h2' : 0 ≤ (1 - u) ^ 2 * (1 - halfTrace B) := mul_nonneg (sq_nonneg _) (by linarith)
  have dA : 0 < slideDet t A := by linarith [two_mul_slideDet t A]
  have dB : 0 < slideDet u B := by linarith [two_mul_slideDet u B]
  rw [halfTrace_slide dA.ne', halfTrace_slide dB.ne', div_lt_div_iff₀ dA dB]
  have h3 : ((1 + t) * (1 - u)) ^ 2 ≤ ((1 - t) * (1 + u)) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) (by linarith) 2
  have h4 : (1 + halfTrace A) * (1 - halfTrace B) < (1 - halfTrace A) * (1 + halfTrace B) := by
    linarith
  have h5 := mul_lt_mul' h3 h4 (mul_nonneg (by linarith) (by linarith))
    (pow_pos (mul_pos (by linarith) (by linarith)) 2)
  unfold slideDet
  linarith

/-- Half the trace of the result of sliding by `p c`, as a function of half the trace `c`. -/
def slideTrace (p : ℝ → ℝ) (c : ℝ) : ℝ :=
  (2 * p c + (1 + p c ^ 2) * c) / (1 + 2 * p c * c + p c ^ 2)

/-- The derivative of this function. -/
theorem hasDerivAt_slideTrace {c : ℝ} (hp : DifferentiableAt ℝ p c)
    (hD : 1 + 2 * p c * c + p c ^ 2 ≠ 0) : HasDerivAt (slideTrace p)
      (((1 - p c ^ 2) ^ 2 + 2 * (1 - p c ^ 2) * (1 - c ^ 2) * deriv p c) /
        (1 + 2 * p c * c + p c ^ 2) ^ 2) c := by
  have hd := hp.hasDerivAt
  have h := (((hd.const_mul 2).add (((hd.pow 2).const_add 1).mul (hasDerivAt_id c)))).div
    ((((hd.const_mul 2).mul (hasDerivAt_id c)).const_add 1).add (hd.pow 2)) hD
  refine h.congr_deriv (congrArg (· / _) ?_)
  simp
  ring

/-- Near an element that it moves by a number of absolute value less than `1`, sliding has a smooth
left inverse. -/
theorem exists_leftInverse_near (hp : ContDiff ℝ ∞ p) (hpm : Monotone p) (hp1 : ∀ c, |p c| ≤ 1)
    (hcont : Continuous fun A : specialUnitaryGroup (Fin 2) ℂ => slide (p (halfTrace A)) A)
    (h0 : |p (halfTrace A)| < 1) :
    ∃ U ∈ 𝓝 fun i j => (slide (p (halfTrace A)) A).1 i j,
      ∃ L : (Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ, ContDiffOn ℝ ∞ L U ∧
        ∀ B : specialUnitaryGroup (Fin 2) ℂ, (fun i j => (slide (p (halfTrace B)) B).1 i j) ∈ U →
          L (fun i j => (slide (p (halfTrace B)) B).1 i j) = fun i j => B.1 i j := by
  have := compactSpace_su2
  have hpc := hp.continuous
  have hpd : Continuous (deriv p) := hp.continuous_deriv (by simp)
  let S : Set ℝ := {c | |p c| < 1 ∧ 0 < 1 + 2 * p c * c + p c ^ 2 ∧
    0 < (1 - p c ^ 2) ^ 2 + 2 * (1 - p c ^ 2) * (1 - c ^ 2) * deriv p c}
  have hS : IsOpen S := by
    refine IsOpen.and (isOpen_lt ?_ ?_) (IsOpen.and (isOpen_lt ?_ ?_) (isOpen_lt ?_ ?_)) <;>
      fun_prop
  have hSp : ∀ c ∈ S, p c ^ 2 < 1 := fun c hc => (sq_lt_one_iff_abs_lt_one _).2 hc.1
  have hAS : halfTrace A ∈ S := by
    have h1 : halfTrace A ^ 2 ≤ 1 := re_sq_le_one A
    have h2 := (sq_lt_one_iff_abs_lt_one _).2 h0
    refine ⟨h0, slideDet_pos h0 A, add_pos_of_pos_of_nonneg (pow_pos (by linarith) 2) ?_⟩
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) hpm.deriv_nonneg
  have hφ : ∀ c ∈ S, ContDiffAt ℝ ∞ (slideTrace p) c := fun c hc =>
    ContDiffAt.div (by fun_prop) (by fun_prop) hc.2.1.ne'
  have hφd : ∀ c ∈ S, ∃ d, d ≠ 0 ∧ HasDerivAt (slideTrace p) d c := fun c hc =>
    ⟨_, (div_pos hc.2.2 (pow_pos hc.2.1 2)).ne',
      hasDerivAt_slideTrace (hp.differentiable (by simp) c) hc.2.1.ne'⟩
  obtain ⟨d, hd, hd'⟩ := hφd _ hAS
  let e := (hφ _ hAS).toOpenPartialHomeomorph (slideTrace p) (hd'.hasFDerivAt_equiv hd) (by simp)
  have hAe : halfTrace A ∈ e.source :=
    (hφ _ hAS).mem_toOpenPartialHomeomorph_source (hd'.hasFDerivAt_equiv hd) (by simp)
  have hφA : ∀ B : specialUnitaryGroup (Fin 2) ℂ, halfTrace B ∈ S →
      halfTrace (slide (p (halfTrace B)) B) = e (halfTrace B) := fun B hB =>
    halfTrace_slide hB.2.1.ne'
  -- elements with other traces are not slid near to the image of `A`
  let h : specialUnitaryGroup (Fin 2) ℂ → ℝ := fun B => halfTrace (slide (p (halfTrace B)) B)
  have htr : Continuous (halfTrace : specialUnitaryGroup (Fin 2) ℂ → ℝ) :=
    Complex.continuous_re.comp (continuous_subtype_val.matrix_elem 0 0)
  have hK : IsClosed (h '' {B | halfTrace B ∈ e.source ∩ S}ᶜ) :=
    (((e.open_source.inter hS).preimage htr).isClosed_compl.isCompact.image
      (htr.comp hcont)).isClosed
  have hAK : h A ∉ h '' {B | halfTrace B ∈ e.source ∩ S}ᶜ := by
    rintro ⟨B, hB, hBA⟩
    have hA := abs_lt.1 h0
    have hB' := abs_le.1 (hp1 (halfTrace B))
    rcases lt_trichotomy (halfTrace B) (halfTrace A) with hlt | heq | hlt
    · exact (halfTrace_slide_lt hlt (hpm hlt.le) hB'.1 hA.2.le ((hpm hlt.le).trans_lt hA.2)
        hA.1).ne hBA
    · exact hB (by rw [mem_ofPred_eq, heq]; exact ⟨hAe, hAS⟩)
    · exact (halfTrace_slide_lt hlt (hpm hlt.le) hA.1.le hB'.2 hA.2
        (hA.1.trans_le (hpm hlt.le))).ne' hBA
  let V : Set ℝ := (e.target ∩ e.symm ⁻¹' S) ∩ (h '' {B | halfTrace B ∈ e.source ∩ S}ᶜ)ᶜ
  have hV : IsOpen V := (e.isOpen_inter_preimage_symm hS).inter hK.isOpen_compl
  have hAV : h A ∈ V := by
    refine ⟨?_, hAK⟩
    rw [show h A = e (halfTrace A) from hφA A hAS]
    exact ⟨e.map_source hAe, by rwa [mem_preimage, e.left_inv hAe]⟩
  let U : Set (Fin 2 → Fin 2 → ℂ) := {z | (z 0 0).re ∈ V}
  have hU : IsOpen U := hV.preimage (by fun_prop)
  let c : (Fin 2 → Fin 2 → ℂ) → ℝ := fun z => e.symm (z 0 0).re
  refine ⟨U, hU.mem_nhds hAV, fun z i j =>
    ((1 + 2 * p (c z) * c z + p (c z) ^ 2) / (1 - p (c z) ^ 2)) • z i j -
      (2 * p (c z) * (1 + p (c z) * c z) / (1 - p (c z) ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) i j,
    fun z hz => ContDiffAt.contDiffWithinAt ?_, fun B hB => ?_⟩
  · obtain ⟨d, hd, hd'⟩ := hφd _ hz.1.2
    have hz0 : ContDiff ℝ ∞ fun z : Fin 2 → Fin 2 → ℂ => (z 0 0).re :=
      Complex.reCLM.contDiff.comp (contDiff_apply_apply ℝ ℂ 0 0)
    have hc : ContDiffAt ℝ ∞ c z :=
      (e.contDiffAt_symm_deriv hd hz.1.1 hd' (hφ _ hz.1.2)).comp z hz0.contDiffAt
    have hpz : ContDiffAt ℝ ∞ (fun z => p (c z)) z := hp.contDiffAt.comp z hc
    have h1 : 1 - p (c z) ^ 2 ≠ 0 := (sub_pos.2 (hSp _ hz.1.2)).ne'
    have h2 : ContDiffAt ℝ ∞ (fun z => (1 + 2 * p (c z) * c z + p (c z) ^ 2) /
        (1 - p (c z) ^ 2)) z := ContDiffAt.div (by fun_prop) (by fun_prop) h1
    have h3 : ContDiffAt ℝ ∞ (fun z => 2 * p (c z) * (1 + p (c z) * c z) / (1 - p (c z) ^ 2)) z :=
      ContDiffAt.div (by fun_prop) (by fun_prop) h1
    exact contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun j =>
      (h2.smul (contDiff_apply_apply ℝ ℂ i j).contDiffAt).sub (h3.smul contDiffAt_const)
  · have hBS : halfTrace B ∈ e.source ∩ S := by
      by_contra hcon
      exact hB.2 ⟨B, hcon, rfl⟩
    have hcB : c (fun i j => (slide (p (halfTrace B)) B).1 i j) = halfTrace B := by
      refine (congrArg e.symm (hφA B hBS.2)).trans (e.left_inv hBS.1)
    have h1 : 1 - p (halfTrace B) ^ 2 ≠ 0 := (sub_pos.2 (hSp _ hBS.2)).ne'
    have h2 : slideDet (p (halfTrace B)) B ≠ 0 := hBS.2.2.1.ne'
    simp only [hcB]
    funext i j
    rw [coe_slide h2]
    have h3 : slideDet (p (halfTrace B)) B =
      1 + 2 * p (halfTrace B) * halfTrace B + p (halfTrace B) ^ 2 := rfl
    rw [← h3]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
    push_cast
    have h1' : (1 : ℂ) - (p (halfTrace B) : ℂ) ^ 2 ≠ 0 := by exact_mod_cast h1
    have h2' : (slideDet (p (halfTrace B)) B : ℂ) ≠ 0 := by exact_mod_cast h2
    field_simp
    ring

/-- **Reading off an element from its slides.**  If `p` or `q` has absolute value less than `1` at
every number between `-1` and `1`, an element is a smooth function of the results of sliding it by
`p` and by `q` of half its trace. -/
theorem exists_contDiff_leftInverse_slide (hp : ContDiff ℝ ∞ p) (hpm : Monotone p)
    (hp1 : ∀ c, |p c| ≤ 1) (hq : ContDiff ℝ ∞ q) (hqm : Monotone q) (hq1 : ∀ c, |q c| ≤ 1)
    (hpc : Continuous fun A : specialUnitaryGroup (Fin 2) ℂ => slide (p (halfTrace A)) A)
    (hqc : Continuous fun A : specialUnitaryGroup (Fin 2) ℂ => slide (q (halfTrace A)) A)
    (h : ∀ c, |p c| < 1 ∨ |q c| < 1) :
    ∃ L : (Fin 2 → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ, ContDiff ℝ ∞ L ∧
      ∀ A : specialUnitaryGroup (Fin 2) ℂ, L ![fun i j => (slide (p (halfTrace A)) A).1 i j,
        fun i j => (slide (q (halfTrace A)) A).1 i j] = fun i j => A.1 i j := by
  have := compactSpace_su2
  have hpc' : Continuous fun (A : specialUnitaryGroup (Fin 2) ℂ) i j =>
    (slide (p (halfTrace A)) A).1 i j := continuous_induced_rng.1 hpc
  have hqc' : Continuous fun (A : specialUnitaryGroup (Fin 2) ℂ) i j =>
    (slide (q (halfTrace A)) A).1 i j := continuous_induced_rng.1 hqc
  refine exists_contDiff_of_local (k := fun A : specialUnitaryGroup (Fin 2) ℂ =>
    ![fun i j => (slide (p (halfTrace A)) A).1 i j,
      fun i j => (slide (q (halfTrace A)) A).1 i j]) (isCompact_range ?_).isClosed fun A => ?_
  · refine continuous_pi fun l => ?_
    fin_cases l
    · exact hpc'
    · exact hqc'
  · rcases h (halfTrace A) with h0 | h0
    · obtain ⟨U, hU, L, hL, hLB⟩ := exists_leftInverse_near hp hpm hp1 hpc h0
      exact ⟨(fun z => z 0) ⁻¹' U, (continuous_apply 0).continuousAt.preimage_mem_nhds hU,
        fun z => L (z 0), hL.comp (contDiff_apply ℝ _ 0).contDiffOn fun z hz => hz, hLB⟩
    · obtain ⟨U, hU, L, hL, hLB⟩ := exists_leftInverse_near hq hqm hq1 hqc h0
      exact ⟨(fun z => z 1) ⁻¹' U, (continuous_apply 1).continuousAt.preimage_mem_nhds hU,
        fun z => L (z 1), hL.comp (contDiff_apply ℝ _ 1).contDiffOn fun z hz => hz, hLB⟩

variable {δ e : ℝ}

/-- The amount by which bending slides an element is a smooth function of half its trace. -/
theorem contDiff_neg_mul_bendTime (δ e s : ℝ) : ContDiff ℝ ∞ fun c => -(e * bendTime δ s (e * c)) :=
  (contDiff_const.mul (contDiff_const.mul
    ((contDiff_bend δ).comp (contDiff_const.mul contDiff_id)))).neg

/-- The amount by which bending slides an element is a monotone function of half its trace. -/
theorem monotone_neg_mul_bendTime (hδ : 0 ≤ δ) (he : |e| = 1) (s : ℝ) :
    Monotone fun c => -(e * bendTime δ s (e * c)) := by
  have h : Antitone (bendTime δ s) := fun c d hcd =>
    mul_le_mul_of_nonneg_left (sub_le_sub_left (mul_le_mul_of_nonneg_left
      (Real.smoothTransition.monotone (by linarith)) hδ) 1) (Real.smoothTransition.nonneg s)
  rcases eq_or_eq_neg_of_abs_eq he with rfl | rfl <;> intro c d hcd
  · simpa using h hcd
  · simpa using h (neg_le_neg hcd)

/-- **Bending has a smooth left inverse.** -/
theorem exists_contDiff_leftInverse_bendBy (hδ : 0 < δ) (hδ' : δ ≤ 1) (he : |e| = 1) (s : ℝ) :
    ∃ L : (Fin 2 → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ, ContDiff ℝ ∞ L ∧
      ∀ A : specialUnitaryGroup (Fin 2) ℂ, L ![fun i j => (bendBy δ e s A).1 i j,
        fun i j => (bendBy δ (-e) s A).1 i j] = fun i j => A.1 i j := by
  have hc : ∀ {e : ℝ}, |e| = 1 → Continuous (bendBy δ e s) := fun {e} he => by
    obtain ⟨F, hF, h⟩ := exists_contDiff_bendBy hδ hδ' he
    have h1 : Continuous fun A : specialUnitaryGroup (Fin 2) ℂ => F (s, fun p q => A.1 p q) :=
      hF.continuous.comp (continuous_const.prodMk continuous_subtype_val)
    simp only [h] at h1
    exact continuous_induced_rng.2 h1
  have habs : ∀ {e : ℝ}, |e| = 1 → ∀ c, |-(e * bendTime δ s (e * c))| = bendTime δ s (e * c) :=
    fun he c => by
      rw [abs_neg, abs_mul, he, one_mul, abs_of_nonneg (bendTime_nonneg hδ.le hδ' s _)]
  have he' : |-e| = 1 := by rwa [abs_neg]
  refine exists_contDiff_leftInverse_slide (contDiff_neg_mul_bendTime δ e s)
    (monotone_neg_mul_bendTime hδ.le he s)
    (fun c => (habs he c).trans_le (bendTime_le_one hδ.le hδ' s _))
    (contDiff_neg_mul_bendTime δ (-e) s) (monotone_neg_mul_bendTime hδ.le he' s)
    (fun c => (habs he' c).trans_le (bendTime_le_one hδ.le hδ' s _)) (hc he) (hc he') fun c => ?_
  rw [habs he, habs he']
  rcases lt_or_ge (-1 / 2) (e * c) with h | h
  · exact Or.inl (bendTime_lt_one hδ hδ' s h)
  · exact Or.inr (bendTime_lt_one hδ hδ' s (by linarith))

open WittenVolume Function in
/-- **The side of a bent slope has a smooth left inverse.**  The values of a representation of a
free group on a basis are smooth functions of the values of the bent representation of the surface
group. -/
theorem exists_contDiff_leftInverse_sideRep {Γ G : Type*} [Group Γ] [Group G] {g : ℕ}
    {a b : Fin g → Γ} (hab : IsStandardGenerators a b) (i : Fin g) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (he : |e| = 1) (s : ℝ) (x : FreeGroupBasis (Fin g) G) (k : Fin g) :
    ∃ (n : ℕ) (γ : Fin n → Γ) (L : (Fin n → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ),
      ContDiff ℝ ∞ L ∧ ∀ σ : G →* specialUnitaryGroup (Fin 2) ℂ,
        L (fun l p q => (sideRep hab i (bendBy δ e s) (fun A => (bendBy δ (-e) s A)⁻¹)
          (σ ∘ x) (γ l)).1 p q) = fun p q => (σ (x k)).1 p q := by
  let Q : specialUnitaryGroup (Fin 2) ℂ → specialUnitaryGroup (Fin 2) ℂ :=
    fun A => (bendBy δ (-e) s A)⁻¹
  have hfst := fun (σ : G →* specialUnitaryGroup (Fin 2) ℂ) k => sideRep_fst hab (i := i)
    (P := bendBy δ e s) (Q := Q) (y := σ ∘ x) ((isCommutingPair_bendBy hδ hδ' he s).commute _) k
  have hsnd := fun (σ : G →* specialUnitaryGroup (Fin 2) ℂ) k => sideRep_snd hab (i := i)
    (P := bendBy δ e s) (Q := Q) (y := σ ∘ x) ((isCommutingPair_bendBy hδ hδ' he s).commute _) k
  rcases eq_or_ne k i with rfl | hk
  · obtain ⟨L, hL, h⟩ := exists_contDiff_leftInverse_bendBy hδ hδ' he s
    refine ⟨2, ![a k, (b k)⁻¹], L, hL, fun σ => (congrArg L (funext fun l => ?_)).trans (h _)⟩
    have h1 := hfst σ k
    have h2 := hsnd σ k
    rw [update_self] at h1 h2
    rw [← inv_eq_iff_eq_inv, ← map_inv] at h2
    refine Fin.cases ?_ (fun l => ?_) l
    · exact congrArg (fun A : specialUnitaryGroup (Fin 2) ℂ => fun p q => A.1 p q) h1
    · rw [Subsingleton.elim l 0]
      exact congrArg (fun A : specialUnitaryGroup (Fin 2) ℂ => fun p q => A.1 p q) h2
  · refine ⟨1, ![a k], fun z => z 0, contDiff_apply ℝ _ 0, fun σ => ?_⟩
    have h1 := hfst σ k
    rw [update_of_ne hk] at h1
    exact congrArg (fun A : specialUnitaryGroup (Fin 2) ℂ => fun p q => A.1 p q) h1

end ComparisonTheorems.Walker.Sweep
