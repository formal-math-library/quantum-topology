/-
The differential inequalities between two Ricci flows in one chart.
-/
import Canon.Lemmas.RicciFlow.Uniqueness.DifferenceTransform
import Canon.Lemmas.Riemannian.Coordinate.Comp
import Canon.Lemmas.Riemannian.Coordinate.RicciEvolution
import Canon.Lemmas.Riemannian.Coordinate.TimeFamily
import Canon.Lemmas.Riemannian.Coordinate.PartialDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Two Ricci flows in one chart

Suppose that along every Ricci flow the curvature evolves by an equation
`∂R = ∂_p (g^pq ∂_q R + Φ^p(g, ∂g, R)) + Ψ(g, ∂g, R, ∂R)` with `Φ`, `Ψ` continuously
differentiable where `g` is invertible.  Then the differences of two flows satisfy the
hypotheses of the energy inequality on compact parts of a chart.

* `Riemannian.RicciFlowUniqueness.curvState`, `curvGradState`: the values that `Φ`, `Ψ` see.
* `Riemannian.RicciFlowUniqueness.HasDivergenceEvolution`: the evolution equation of that form.
* `Riemannian.RicciFlowUniqueness.exists_energy_diff_deriv_le`: the energy inequality for two
  flows.
-/

open Set Filter Matrix
open scoped ContDiff Topology

noncomputable section

namespace Riemannian

namespace RicciFlowUniqueness

open Coord

variable {n : ℕ}

/-- The values of a metric, its first derivatives and its curvature at a point. -/
abbrev JetState (n : ℕ) := (JetIndex n → ℝ) × (CurvIndex n → ℝ)

/-- The values at a point together with the first derivatives of the curvature. -/
abbrev GradState (n : ℕ) := JetState n × (Fin n → CurvIndex n → ℝ)

/-- The state of a metric at a point. -/
def curvState (m : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (y : Space n) : JetState n :=
  (fun i => metricJet m i y, fun x => curvComp m x y)

/-- The state with the first derivatives of the curvature. -/
def curvGradState (m : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (y : Space n) : GradState n :=
  (curvState m y, fun q x => pd q (curvComp m x) y)

/-- The matrix of the metric in a state. -/
def stateGram (z : JetState n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => z.1 (.inl (i, j))

/-- The states with invertible metric. -/
def stateDomain (n : ℕ) : Set (JetState n) :=
  {z | (stateGram z).det ≠ 0}

/-- The flux of the curvature: `g^pq ∂_q R + Φ^p`. -/
def flux (Φ : CurvIndex n → Fin n → JetState n → ℝ) (x : CurvIndex n) (p : Fin n)
    (w : GradState n) : ℝ :=
  (∑ q, (stateGram w.1)⁻¹ p q * w.2 q x) + Φ x p w.1

/-- Along every Ricci flow in coordinates the curvature satisfies
`∂R = ∂_p (g^pq ∂_q R + Φ^p) + Ψ`. -/
def HasDivergenceEvolution (Φ : CurvIndex n → Fin n → JetState n → ℝ)
    (Ψ : CurvIndex n → GradState n → ℝ) : Prop :=
  ∀ (G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (I : Set ℝ) (U : Set (Space n)),
    I.OrdConnected → I.Nontrivial → IsFlowOn G I U → ∀ t ∈ I, ∀ y ∈ U, ∀ x,
      HasDerivWithinAt (fun s => curvComp (G s) x y)
        ((∑ p, pd p (fun z => flux Φ x p (curvGradState (G t) z)) y) +
          Ψ x (curvGradState (G t) y)) I t

/-- The states with invertible metric form an open set. -/
theorem isOpen_stateDomain : IsOpen (stateDomain n) := by
  refine isOpen_ne.preimage (Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_))
  exact (continuous_apply (.inl (i, j) : JetIndex n)).comp continuous_fst

/-- The inverse metric depends smoothly on the state. -/
theorem contDiffOn_stateGram_inv (p q : Fin n) :
    ContDiffOn ℝ ∞ (fun z : JetState n => (stateGram z)⁻¹ p q) (stateDomain n) := by
  have he : ∀ i j : Fin n, ContDiff ℝ ∞ fun z : JetState n => stateGram z i j := fun i j =>
    (contDiff_apply ℝ ℝ (.inl (i, j) : JetIndex n)).comp contDiff_fst
  have hdet : ContDiff ℝ ∞ fun z : JetState n => (stateGram z).det := by
    simp only [Matrix.det_apply']
    exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => he _ _)
  have hadj : ContDiff ℝ ∞ fun z : JetState n => (stateGram z).adjugate p q := by
    simp only [Matrix.adjugate_apply, Matrix.det_apply']
    refine ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun a _ => ?_)
    simp only [Matrix.updateRow_apply]
    split_ifs
    · exact contDiff_const
    · exact he _ _
  refine (hadj.contDiffOn.div hdet.contDiffOn fun z hz => hz).congr fun z _ => ?_
  simp only [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, Pi.div_apply]
  ring

/-- The flux depends differentiably on the state. -/
theorem contDiffOn_flux {Φ : CurvIndex n → Fin n → JetState n → ℝ}
    (hΦ : ∀ x p, ContDiffOn ℝ 1 (Φ x p) (stateDomain n)) (x : CurvIndex n) (p : Fin n) :
    ContDiffOn ℝ 1 (flux Φ x p) (stateDomain n ×ˢ univ) :=
  (ContDiffOn.sum fun q _ =>
    (((contDiffOn_stateGram_inv p q).of_le (WithTop.coe_le_coe.2 le_top)).comp contDiffOn_fst
      fun _ hw => hw.1).mul
      ((contDiff_apply_apply ℝ ℝ q x).comp contDiff_snd).contDiffOn).add
    ((hΦ x p).comp contDiffOn_fst fun _ hw => hw.1)

/-- A continuously differentiable function is Lipschitz on compact subsets of an open set. -/
theorem exists_lipschitz_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {U S : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hS : IsCompact S)
    (hSU : S ⊆ U) : ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ S, ∀ b ∈ S, |f a - f b| ≤ C * ‖a - b‖ := by
  have h : LocallyLipschitzOn S f := fun a ha => by
    obtain ⟨K, t, ht, hK⟩ := (hf.contDiffAt (hU.mem_nhds (hSU ha))).exists_lipschitzOnWith
    exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hK⟩
  obtain ⟨K, hK⟩ := h.exists_lipschitzOnWith_of_compact hS
  exact ⟨K, K.2, fun a ha b hb => by simpa [Real.norm_eq_abs] using hK.norm_sub_le ha hb⟩

variable {G G₁ G₂ : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {T b : ℝ}
  {I : Set ℝ} {U : Set (Space n)}

/-- The components of the state are smooth in time and place. -/
theorem contDiffOn_metricJet (h : IsMetricFamilyOn G I U) (i : JetIndex n) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Space n => metricJet (G p.1) i p.2) (I ×ˢ U) := by
  rcases i with ⟨i, j⟩ | ⟨a, i, j⟩
  · exact h.contDiffOn_gram i j
  · exact h.contDiffOn_pd_gram a i j

/-- The curvature components are smooth in time and place. -/
theorem contDiffOn_curvComp (h : IsMetricFamilyOn G I U) (x : CurvIndex n) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Space n => curvComp (G p.1) x p.2) (I ×ˢ U) :=
  h.contDiffOn_riem _ _ _ _

/-- The state with the derivatives of the curvature is smooth in time and place. -/
theorem contDiffOn_curvGradState (h : IsMetricFamilyOn G I U) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Space n => curvGradState (G p.1) p.2) (I ×ˢ U) :=
  ((contDiffOn_pi.2 fun i => contDiffOn_metricJet h i).prodMk
    (contDiffOn_pi.2 fun x => contDiffOn_curvComp h x)).prodMk
      (contDiffOn_pi.2 fun q => contDiffOn_pi.2 fun x =>
        h.contDiffOn_pd (F := fun s => curvComp (G s) x) (contDiffOn_curvComp h x) q)

/-- The states of a metric have invertible metric. -/
theorem curvState_mem {m : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} (hm : IsMetricOn m U)
    {y : Space n} (hy : y ∈ U) : curvState m y ∈ stateDomain n :=
  (det_gram_pos hm hy).ne'

/-- The inverse metric is uniformly positive on compact sets of times and places. -/
theorem exists_ellipticity (h : IsMetricFamilyOn G I U) {S : Set (ℝ × Space n)} (hS : IsCompact S)
    (hSI : S ⊆ I ×ˢ U) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ p ∈ S, ∀ x : Fin n → ℝ,
      lam * ∑ i, x i ^ 2 ≤ ∑ i, ∑ j, ginv (G p.1) i j p.2 * (x i * x j) := by
  have hpos : ∀ p ∈ S, ∀ v : Space n, v ≠ 0 →
      0 < ∑ i, ∑ j, ginv (G p.1) i j p.2 * (v i * v j) := fun p hp v hv => by
    have hP := (posDef_gram (h.isMetricOn _ (hSI hp).1) (hSI hp).2).inv
    have h1 := (Matrix.posDef_iff_dotProduct_mulVec.1 hP).2 (x := WithLp.ofLp v)
      fun h0 => hv (WithLp.ofLp_injective 2 h0)
    simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum] at h1
    refine lt_of_lt_of_eq h1 (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    rw [ginv]
    ring
  have hc : ContinuousOn
      (fun w : (ℝ × Space n) × Space n => ∑ i, ∑ j, ginv (G w.1.1) i j w.1.2 * (w.2 i * w.2 j))
      (S ×ˢ Metric.sphere 0 1) :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      (((h.contDiffOn_ginv i j).continuousOn.mono hSI).comp continuousOn_fst fun w hw => hw.1).mul
        (by fun_prop)
  obtain ⟨lam, hlam, hle⟩ := (hS.prod (isCompact_sphere (0 : Space n) 1)).exists_forall_le' hc
    (a := 0) fun w hw => hpos _ hw.1 _ fun h0 => by simpa [h0] using hw.2
  refine ⟨lam, hlam, fun p hp x => ?_⟩
  set v : Space n := WithLp.toLp 2 x with hv
  have hn : ‖v‖ ^ 2 = ∑ i, x i ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [hv]
  rcases eq_or_ne v 0 with h0 | h0
  · have hx : x = 0 := by simpa [hv] using congrArg WithLp.ofLp h0
    simp [hx]
  · have hmem : (p, ‖v‖⁻¹ • v) ∈ S ×ˢ Metric.sphere (0 : Space n) 1 :=
      ⟨hp, by simp [norm_smul, h0]⟩
    have h1 := hle _ hmem
    simp only [PiLp.smul_apply, smul_eq_mul] at h1
    have e : ∑ i, ∑ j, ginv (G p.1) i j p.2 * (‖v‖⁻¹ * v i * (‖v‖⁻¹ * v j)) =
        ‖v‖⁻¹ ^ 2 * ∑ i, ∑ j, ginv (G p.1) i j p.2 * (x i * x j) := by
      simp only [Finset.mul_sum, hv]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [e] at h1
    have hn0 : 0 < ‖v‖ := norm_pos_iff.2 h0
    rw [← hn]
    calc lam * ‖v‖ ^ 2 ≤ ‖v‖⁻¹ ^ 2 * (∑ i, ∑ j, ginv (G p.1) i j p.2 * (x i * x j)) * ‖v‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = _ := by field_simp

/-- The differences of the metrics and first derivatives of two flows. -/
def jetDiff (G₁ G₂ : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) :
    JetIndex n → ℝ → Space n → ℝ :=
  fun i t y => metricJet (G₁ t) i y - metricJet (G₂ t) i y

/-- The differences of the curvatures of two flows. -/
def curvDiff (G₁ G₂ : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) :
    CurvIndex n → ℝ → Space n → ℝ :=
  fun x t y => curvComp (G₁ t) x y - curvComp (G₂ t) x y

/-- The integrand of the energy of two flows is their squared difference. -/
theorem density_diff (t : ℝ) (y : Space n) :
    density (jetDiff G₁ G₂) (curvDiff G₁ G₂) t y = sqDiff (G₁ t) (G₂ t) y :=
  rfl

/-- The distance of two states is at most the sum of the absolute differences. -/
theorem norm_curvState_sub_le (m₁ m₂ : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (y : Space n) :
    ‖curvState m₁ y - curvState m₂ y‖ ≤ absDiff m₁ m₂ y := by
  have h1 : 0 ≤ ∑ j, |curvComp m₁ j y - curvComp m₂ j y| := by positivity
  have h2 : 0 ≤ ∑ i, |metricJet m₁ i y - metricJet m₂ i y| := by positivity
  rw [Prod.norm_def, max_le_iff]
  constructor <;> refine (pi_norm_le_iff_of_nonneg (absDiff_nonneg _ _ _)).2 fun i => ?_
  · exact le_add_of_le_of_nonneg (Finset.single_le_sum
      (f := fun i => |metricJet m₁ i y - metricJet m₂ i y|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)) h1
  · exact le_add_of_nonneg_of_le h2 (Finset.single_le_sum
      (f := fun j => |curvComp m₁ j y - curvComp m₂ j y|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i))

/-- The difference of the Ricci tensors is bounded by the differences of the curvatures. -/
theorem abs_sum_diag_le (f : CurvIndex n → ℝ) (i j : Fin n) :
    |∑ k, f (k, i, j, k)| ≤ n * ∑ x, |f x| :=
  ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun k _ =>
    Finset.single_le_sum (f := fun x => |f x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _))).trans
    (le_of_eq (by simp))

variable {ψ : Space n → ℝ} {K : Set (Space n)}
  {Φ : CurvIndex n → Fin n → JetState n → ℝ} {Ψ : CurvIndex n → GradState n → ℝ}

/-- **The energy inequality for two Ricci flows in a chart.** -/
theorem exists_energy_diff_deriv_le (hev : HasDivergenceEvolution Φ Ψ)
    (hΦ : ∀ x p, ContDiffOn ℝ 1 (Φ x p) (stateDomain n))
    (hΨ : ∀ x, ContDiffOn ℝ 1 (Ψ x) (stateDomain n ×ˢ univ))
    (h₁ : IsFlowOn G₁ (Ico 0 T) U) (h₂ : IsFlowOn G₂ (Ico 0 T) U) (hb : 0 < b) (hbT : b < T)
    (hK : IsCompact K) (hKU : K ⊆ U) (hψ : ContDiff ℝ 1 ψ) (hsupp : tsupport ψ ⊆ K) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Ioo 0 b, ∃ e : ℝ,
      HasDerivAt (energy ψ (jetDiff G₁ G₂) (curvDiff G₁ G₂)) e t ∧
        e ≤ L * ∫ y in K, density (jetDiff G₁ G₂) (curvDiff G₁ G₂) t y := by
  have hI : (Ico (0 : ℝ) T).OrdConnected := ordConnected_Ico
  have hI' : (Ico (0 : ℝ) T).Nontrivial :=
    ⟨0, ⟨le_rfl, hb.trans hbT⟩, b, ⟨hb.le, hbT⟩, hb.ne⟩
  have hM₁ := h₁.isMetricFamilyOn hI hI'
  have hM₂ := h₂.isMetricFamilyOn hI hI'
  have hU : IsOpen U := hM₁.isOpen
  have hsub : Icc 0 b ×ˢ K ⊆ Ico 0 T ×ˢ U := fun p hp => ⟨⟨hp.1.1, hp.1.2.trans_lt hbT⟩, hKU hp.2⟩
  have hIoo : Ioo 0 b ×ˢ U ⊆ Ico 0 T ×ˢ U := fun p hp => ⟨⟨hp.1.1.le, hp.1.2.trans hbT⟩, hp.2⟩
  have hmem : ∀ t ∈ Ioo 0 b, Ico (0 : ℝ) T ∈ 𝓝 t := fun t ht =>
    mem_of_superset (isOpen_Ioo.mem_nhds ht) fun s hs => ⟨hs.1.le, hs.2.trans hbT⟩
  have hS : IsCompact (Icc (0 : ℝ) b ×ˢ K) := isCompact_Icc.prod hK
  -- the values that occur
  set w₁ : ℝ × Space n → GradState n := fun p => curvGradState (G₁ p.1) p.2 with hw₁
  set w₂ : ℝ × Space n → GradState n := fun p => curvGradState (G₂ p.1) p.2 with hw₂
  set w₃ : ℝ × Space n → GradState n := fun p => ((w₁ p).1, (w₂ p).2) with hw₃
  have hc₁ : ContinuousOn w₁ (Icc 0 b ×ˢ K) :=
    (contDiffOn_curvGradState hM₁).continuousOn.mono hsub
  have hc₂ : ContinuousOn w₂ (Icc 0 b ×ˢ K) :=
    (contDiffOn_curvGradState hM₂).continuousOn.mono hsub
  have hc₃ : ContinuousOn w₃ (Icc 0 b ×ˢ K) := hc₁.fst.prodMk hc₂.snd
  set W : Set (GradState n) :=
    w₁ '' (Icc 0 b ×ˢ K) ∪ w₂ '' (Icc 0 b ×ˢ K) ∪ w₃ '' (Icc 0 b ×ˢ K) with hW
  have hWc : IsCompact W :=
    ((hS.image_of_continuousOn hc₁).union (hS.image_of_continuousOn hc₂)).union
      (hS.image_of_continuousOn hc₃)
  have hWD : W ⊆ stateDomain n ×ˢ univ := by
    rintro _ ((⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩)
    exacts [⟨curvState_mem (h₁.isMetricOn _) (hKU hp.2), trivial⟩,
      ⟨curvState_mem (h₂.isMetricOn _) (hKU hp.2), trivial⟩,
      ⟨curvState_mem (h₁.isMetricOn _) (hKU hp.2), trivial⟩]
  have hopen : IsOpen (stateDomain n ×ˢ (univ : Set (Fin n → CurvIndex n → ℝ))) :=
    isOpen_stateDomain.prod isOpen_univ
  choose LF hLF0 hLF using fun x p => exists_lipschitz_bound hopen (contDiffOn_flux hΦ x p) hWc hWD
  choose LG hLG0 hLG using fun x => exists_lipschitz_bound hopen (hΨ x) hWc hWD
  have hgc : ∀ i j, ∃ c, ∀ p ∈ Icc 0 b ×ˢ K, ‖ginv (G₁ p.1) i j p.2‖ ≤ c := fun i j =>
    hS.exists_bound_of_continuousOn ((hM₁.contDiffOn_ginv i j).continuousOn.mono hsub)
  choose cg hcg using hgc
  obtain ⟨lam, hlam, hell⟩ := exists_ellipticity hM₁ hS hsub
  set C : ℝ := (∑ x, ∑ p, LF x p) + (∑ x, LG x) + (∑ i, ∑ j, |cg i j|) + 2 * n with hC
  have hF0 : 0 ≤ ∑ x, ∑ p, LF x p := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun p _ => hLF0 x p
  have hG0 : 0 ≤ ∑ x, LG x := Finset.sum_nonneg fun x _ => hLG0 x
  have hg0 : 0 ≤ ∑ i, ∑ j, |cg i j| := by positivity
  have hC0 : 0 ≤ C := by positivity
  have hdiffU : ∀ {G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ},
      IsMetricFamilyOn G (Ico 0 T) U → ∀ t ∈ Ico 0 T, ∀ x, ∀ y ∈ U,
        DifferentiableAt ℝ (curvComp (G t) x) y := fun hM t ht x y hy =>
    differentiableAt_of_contDiffOn hU (contDiffOn_riem (hM.isMetricOn t ht) _ _ _ _) hy
  have htime : ∀ {G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ},
      IsFlowOn G (Ico 0 T) U → ∀ t ∈ Ioo 0 b, ∀ y ∈ U, ∀ i : JetIndex n,
        HasDerivAt (fun r => metricJet (G r) i y)
          (Sum.elim (fun c => -2 * ∑ k, curvComp (G t) (k, c.1, c.2, k) y)
            (fun c => -2 * ∑ k, pd c.1 (curvComp (G t) (k, c.2.1, c.2.2, k)) y) i) t := by
    intro G hflow t ht y hy i
    have hM := hflow.isMetricFamilyOn hI hI'
    have htI : t ∈ Ico 0 T := ⟨ht.1.le, ht.2.trans hbT⟩
    rcases i with ⟨i, j⟩ | ⟨a, i, j⟩
    · exact (hflow.hasDerivWithinAt t htI y hy i j).hasDerivAt (hmem t ht)
    · have h := (hasDerivWithinAt_pd (F := fun s z => gram (G s) z i j) hI hI' hU
        (hM.contDiffOn_gram i j) htI hy (fun z hz => hflow.hasDerivWithinAt t htI z hz i j)
        a).hasDerivAt (hmem t ht)
      refine h.congr_deriv ?_
      have hd : ∀ k, DifferentiableAt ℝ (riem (G t) k i j k) y := fun k =>
        hdiffU hM t htI (k, i, j, k) y hy
      have e : pd a (fun z => ∑ k, riem (G t) k i j k z) y =
          ∑ k, pd a (riem (G t) k i j k) y :=
        pd_sum Finset.univ (fun k _ => hd k) a
      show pd a (fun z => -2 * ∑ k, riem (G t) k i j k z) y = _
      rw [pd_const_mul (DifferentiableAt.fun_sum fun k _ => hd k) (-2) a, e]
      rfl
  refine exists_energy_deriv_le (u := jetDiff G₁ G₂) (s := curvDiff G₁ G₂) hU hK hKU hψ hsupp
    (fun i => (((contDiffOn_metricJet hM₁ i).sub (contDiffOn_metricJet hM₂ i)).mono hIoo).of_le
      (WithTop.coe_le_coe.2 le_top))
    (fun x => (((contDiffOn_curvComp hM₁ x).sub (contDiffOn_curvComp hM₂ x)).mono hIoo).of_le
      (WithTop.coe_le_coe.2 le_top))
    (fun p q t y => ginv (G₁ t) p q y)
    (fun x p t y => flux Φ x p (curvGradState (G₁ t) y) - flux Φ x p (curvGradState (G₂ t) y))
    (fun x t y => Ψ x (curvGradState (G₁ t) y) - Ψ x (curvGradState (G₂ t) y))
    C lam hlam ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro t ht x p
    have htI : t ∈ Ico 0 T := ⟨ht.1.le, ht.2.trans hbT⟩
    have hcomp : ∀ {G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ},
        IsMetricFamilyOn G (Ico 0 T) U →
          ContDiffOn ℝ 1 (fun y => flux Φ x p (curvGradState (G t) y)) U := fun hM =>
      (contDiffOn_flux hΦ x p).comp
        (((contDiffOn_curvGradState hM).comp (contDiffOn_const.prodMk contDiffOn_id)
          fun _ hy => ⟨htI, hy⟩).of_le (WithTop.coe_le_coe.2 le_top))
        fun y hy => ⟨curvState_mem (hM.isMetricOn t htI) hy, trivial⟩
    exact (hcomp hM₁).sub (hcomp hM₂)
  · intro t ht y hy x
    have htI : t ∈ Ico 0 T := ⟨ht.1.le, ht.2.trans hbT⟩
    refine (((hev G₁ _ U hI hI' h₁ t htI y hy x).hasDerivAt (hmem t ht)).sub
      ((hev G₂ _ U hI hI' h₂ t htI y hy x).hasDerivAt (hmem t ht))).congr_deriv ?_
    have hd : ∀ {G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ},
        IsMetricFamilyOn G (Ico 0 T) U → ∀ p,
          DifferentiableAt ℝ (fun z => flux Φ x p (curvGradState (G t) z)) y := fun hM p => by
      exact ((contDiffOn_flux hΦ x p).comp
        (((contDiffOn_curvGradState hM).comp (contDiffOn_const.prodMk contDiffOn_id)
          fun _ hz => ⟨htI, hz⟩).of_le (WithTop.coe_le_coe.2 le_top))
        fun z hz => ⟨curvState_mem (hM.isMetricOn t htI) hz, trivial⟩).contDiffAt
          (hU.mem_nhds hy) |>.differentiableAt (by simp)
    simp only [pd_sub (hd hM₁ _) (hd hM₂ _), Finset.sum_sub_distrib]
    ring
  · intro t ht y hy i
    have htI : t ∈ Ico 0 T := ⟨ht.1.le, ht.2.trans hbT⟩
    have hA : 0 ≤ ∑ i, |jetDiff G₁ G₂ i t y| := by positivity
    have hB : 0 ≤ ∑ x, |curvDiff G₁ G₂ x t y| := by positivity
    have hD : 0 ≤ ∑ x, ∑ p, |pd p (curvDiff G₁ G₂ x t) y| := by positivity
    have hn : 2 * (n : ℝ) ≤ C := by linarith
    have hder := (htime h₁ t ht y (hKU hy) i).sub (htime h₂ t ht y (hKU hy) i)
    have hder' : deriv (fun r => jetDiff G₁ G₂ i r y) t = _ := hder.deriv
    rw [hder']
    rcases i with ⟨i, j⟩ | ⟨a, i, j⟩
    · simp only [Sum.elim_inl, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul]
      calc |(-2 : ℝ)| * |∑ k, curvDiff G₁ G₂ (k, i, j, k) t y|
          ≤ 2 * (n * ∑ x, |curvDiff G₁ G₂ x t y|) := by
            rw [abs_neg, abs_two]
            exact mul_le_mul_of_nonneg_left (abs_sum_diag_le (fun x => curvDiff G₁ G₂ x t y) i j)
              two_pos.le
        _ ≤ C * ∑ x, |curvDiff G₁ G₂ x t y| := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right hn hB
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hC0
    · simp only [Sum.elim_inr, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul]
      have e : ∀ k, pd a (curvComp (G₁ t) (k, i, j, k)) y - pd a (curvComp (G₂ t) (k, i, j, k)) y =
          pd a (curvDiff G₁ G₂ (k, i, j, k) t) y := fun k =>
        (pd_sub (hdiffU hM₁ t htI _ y (hKU hy)) (hdiffU hM₂ t htI _ y (hKU hy)) a).symm
      simp only [e]
      calc |(-2 : ℝ)| * |∑ k, pd a (curvDiff G₁ G₂ (k, i, j, k) t) y|
          ≤ 2 * (n * ∑ x, |pd a (curvDiff G₁ G₂ x t) y|) := by
            rw [abs_neg, abs_two]
            exact mul_le_mul_of_nonneg_left
              (abs_sum_diag_le (fun x => pd a (curvDiff G₁ G₂ x t) y) i j) two_pos.le
        _ ≤ C * ∑ x, ∑ p, |pd p (curvDiff G₁ G₂ x t) y| := by
            rw [← mul_assoc]
            exact mul_le_mul hn (Finset.sum_le_sum fun x _ =>
              Finset.single_le_sum (f := fun p => |pd p (curvDiff G₁ G₂ x t) y|)
                (fun _ _ => abs_nonneg _) (Finset.mem_univ a)) (by positivity) hC0
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hC0
  · intro t ht y hy x p
    have htI : t ∈ Ico 0 T := ⟨ht.1.le, ht.2.trans hbT⟩
    have hp : (t, y) ∈ Icc 0 b ×ˢ K := ⟨⟨ht.1.le, ht.2.le⟩, hy⟩
    have e : (flux Φ x p (curvGradState (G₁ t) y) - flux Φ x p (curvGradState (G₂ t) y)) -
        ∑ q, ginv (G₁ t) p q y * pd q (curvDiff G₁ G₂ x t) y =
        flux Φ x p (w₃ (t, y)) - flux Φ x p (w₂ (t, y)) := by
      have e1 : ∀ q, pd q (curvDiff G₁ G₂ x t) y =
          pd q (curvComp (G₁ t) x) y - pd q (curvComp (G₂ t) x) y := fun q =>
        pd_sub (hdiffU hM₁ t htI x y (hKU hy)) (hdiffU hM₂ t htI x y (hKU hy)) q
      have e2 : ∀ q, ginv (G₁ t) p q y = (stateGram (curvState (G₁ t) y))⁻¹ p q := fun q => rfl
      simp only [flux, hw₃, hw₁, hw₂, curvGradState, e1, e2, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [e]
    calc _ ≤ LF x p * ‖w₃ (t, y) - w₂ (t, y)‖ :=
          hLF x p _ (Or.inr ⟨_, hp, rfl⟩) _ (Or.inl (Or.inr ⟨_, hp, rfl⟩))
      _ ≤ LF x p * absDiff (G₁ t) (G₂ t) y := by
          refine mul_le_mul_of_nonneg_left ?_ (hLF0 x p)
          simp only [hw₃, hw₁, hw₂, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero]
          exact max_le (by simpa [curvGradState, Prod.norm_def] using
            norm_curvState_sub_le (G₁ t) (G₂ t) y)
            (absDiff_nonneg _ _ _)
      _ ≤ C * absDiff (G₁ t) (G₂ t) y := by
          refine mul_le_mul_of_nonneg_right ?_ (absDiff_nonneg _ _ _)
          have := (Finset.single_le_sum (f := fun p => LF x p) (fun p _ => hLF0 x p)
            (Finset.mem_univ p)).trans (Finset.single_le_sum (f := fun x => ∑ p, LF x p)
              (fun x _ => Finset.sum_nonneg fun p _ => hLF0 x p) (Finset.mem_univ x))
          linarith
  · intro t ht y hy x
    have htI : t ∈ Ico 0 T := ⟨ht.1.le, ht.2.trans hbT⟩
    have hp : (t, y) ∈ Icc 0 b ×ˢ K := ⟨⟨ht.1.le, ht.2.le⟩, hy⟩
    have e1 : ∀ x q, pd q (curvComp (G₁ t) x) y - pd q (curvComp (G₂ t) x) y =
        pd q (curvDiff G₁ G₂ x t) y := fun x q =>
      (pd_sub (hdiffU hM₁ t htI x y (hKU hy)) (hdiffU hM₂ t htI x y (hKU hy)) q).symm
    have hA : 0 ≤ absDiff (G₁ t) (G₂ t) y := absDiff_nonneg _ _ _
    have hD : 0 ≤ ∑ x, ∑ p, |pd p (curvDiff G₁ G₂ x t) y| := by positivity
    calc _ ≤ LG x * ‖w₁ (t, y) - w₂ (t, y)‖ :=
          hLG x _ (Or.inl (Or.inl ⟨_, hp, rfl⟩)) _ (Or.inl (Or.inr ⟨_, hp, rfl⟩))
      _ ≤ LG x * (absDiff (G₁ t) (G₂ t) y + ∑ x, ∑ p, |pd p (curvDiff G₁ G₂ x t) y|) := by
          refine mul_le_mul_of_nonneg_left ?_ (hLG0 x)
          rw [Prod.norm_def]
          refine max_le ((norm_curvState_sub_le (G₁ t) (G₂ t) y).trans (le_add_of_nonneg_right hD))
            ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun q =>
              (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x' => ?_)
          refine le_trans (le_of_eq ?_) (le_add_of_nonneg_of_le hA
            ((Finset.single_le_sum (f := fun p => |pd p (curvDiff G₁ G₂ x' t) y|)
              (fun _ _ => abs_nonneg _) (Finset.mem_univ q)).trans
              (Finset.single_le_sum (f := fun x => ∑ p, |pd p (curvDiff G₁ G₂ x t) y|)
                (fun _ _ => by positivity) (Finset.mem_univ x'))))
          simp only [hw₁, hw₂, curvGradState, Prod.snd_sub, Pi.sub_apply, Real.norm_eq_abs, e1]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have := Finset.single_le_sum (f := LG) (fun x _ => hLG0 x) (Finset.mem_univ x)
          linarith
  · exact fun t ht y hy x => hell (t, y) ⟨⟨ht.1.le, ht.2.le⟩, hy⟩ x
  · intro t ht y hy p q
    have h := hcg p q (t, y) ⟨⟨ht.1.le, ht.2.le⟩, hy⟩
    rw [Real.norm_eq_abs] at h
    have := (Finset.single_le_sum (f := fun q => |cg p q|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ q)).trans (Finset.single_le_sum (f := fun p => ∑ q, |cg p q|)
        (fun _ _ => by positivity) (Finset.mem_univ p))
    linarith [le_abs_self (cg p q)]

end RicciFlowUniqueness

end Riemannian
