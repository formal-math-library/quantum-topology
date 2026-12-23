/-
Expressions in the metric, its first derivatives and the curvature with its first derivatives.
-/
import Canon.Lemmas.Riemannian.Coordinate.MetricCompatibility

/-!
# Calculus modulo lower order terms in the curvature

A field assigns to each metric in coordinates a function on the coordinate space. Three classes
of fields are used to compute the evolution of curvature modulo terms of lower order:

* `Riemannian.Coord.IsJet0`: a smooth function of `(g, ∂g, R)`;
* `Riemannian.Coord.IsJet1`: a smooth function of `(g, ∂g, R, ∂R)`;
* `Riemannian.Coord.IsDivJet`: a divergence `∑_p ∂_p Φ^p(g, ∂g, R)` plus an `IsJet1` field.

The functions are the same for all metrics and all open sets, and are smooth wherever the matrix
`g_ij` is invertible.
-/

open scoped ContDiff Topology
open Set Filter

set_option maxSynthPendingDepth 3

namespace Riemannian

namespace Coord

variable {n : ℕ}

/-- The fields: a function on the coordinate space for each metric in coordinates. -/
abbrev Field (n : ℕ) := (Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) → Space n → ℝ

/-- The values of `(g_ij, ∂_i g_jk, R_ijk^l)` at a point. -/
abbrev Jet0 (n : ℕ) :=
  (Fin n → Fin n → ℝ) × (Fin n → Fin n → Fin n → ℝ) × (Fin n → Fin n → Fin n → Fin n → ℝ)

/-- The values of `(g_ij, ∂_i g_jk, R_ijk^l)` and of `∂_a R_ijk^l` at a point. -/
abbrev Jet1 (n : ℕ) := Jet0 n × (Fin n → Fin n → Fin n → Fin n → Fin n → ℝ)

/-- The points with invertible matrix `g_ij`. -/
def jet0Domain (n : ℕ) : Set (Jet0 n) := {J | (Matrix.of J.1).det ≠ 0}

/-- The points with invertible matrix `g_ij`. -/
def jet1Domain (n : ℕ) : Set (Jet1 n) := {J | J.1 ∈ jet0Domain n}

/-- The jet `(g, ∂g, R)` of a metric. -/
noncomputable def jet0 (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (y : Space n) : Jet0 n :=
  (fun i j => gram g y i j, fun a i j => pd a (fun z => gram g z i j) y,
    fun i j k l => riem g i j k l y)

/-- The jet `(g, ∂g, R, ∂R)` of a metric. -/
noncomputable def jet1 (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (y : Space n) : Jet1 n :=
  (jet0 g y, fun a i j k l => pd a (riem g i j k l) y)

/-- A field given by a smooth function of `(g, ∂g, R)`. -/
def IsJet0 (F : Field n) : Prop :=
  ∃ Φ : Jet0 n → ℝ, ContDiffOn ℝ ∞ Φ (jet0Domain n) ∧
    ∀ g U, IsMetricOn g U → ∀ y ∈ U, F g y = Φ (jet0 g y)

/-- A field given by a smooth function of `(g, ∂g, R, ∂R)`. -/
def IsJet1 (F : Field n) : Prop :=
  ∃ Ψ : Jet1 n → ℝ, ContDiffOn ℝ ∞ Ψ (jet1Domain n) ∧
    ∀ g U, IsMetricOn g U → ∀ y ∈ U, F g y = Ψ (jet1 g y)

/-- A field that is the divergence of smooth functions of `(g, ∂g, R)` plus a smooth function of
`(g, ∂g, R, ∂R)`. -/
def IsDivJet (F : Field n) : Prop :=
  ∃ (Φ : Fin n → Jet0 n → ℝ) (Ψ : Jet1 n → ℝ), (∀ p, ContDiffOn ℝ ∞ (Φ p) (jet0Domain n)) ∧
    ContDiffOn ℝ ∞ Ψ (jet1Domain n) ∧ ∀ g U, IsMetricOn g U → ∀ y ∈ U,
      F g y = ∑ p, pd p (fun z => Φ p (jet0 g z)) y + Ψ (jet1 g y)

variable {F G : Field n} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)}
  {y : Space n}

/-- The jet of a metric lies in the domain. -/
theorem jet0_mem_domain (hg : IsMetricOn g U) (hy : y ∈ U) : jet0 g y ∈ jet0Domain n :=
  (det_gram_pos hg hy).ne'

/-- The domain of jets is open. -/
theorem isOpen_jet0Domain (n : ℕ) : IsOpen (jet0Domain n) := by
  refine isOpen_ne.preimage (Continuous.matrix_det ?_)
  exact continuous_matrix fun i j =>
    (continuous_apply_apply i j).comp continuous_fst

/-- The domain of jets with derivative of curvature is open. -/
theorem isOpen_jet1Domain (n : ℕ) : IsOpen (jet1Domain n) :=
  (isOpen_jet0Domain n).preimage continuous_fst

/-- The jet `(g, ∂g, R)` of a metric is smooth. -/
theorem contDiffOn_jet0 (hg : IsMetricOn g U) : ContDiffOn ℝ ∞ (jet0 g) U := by
  refine ContDiffOn.prodMk ?_ (ContDiffOn.prodMk ?_ ?_)
  · exact contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => contDiffOn_gram hg i j
  · exact contDiffOn_pi.2 fun a => contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j =>
      contDiffOn_pd hg.isOpen (contDiffOn_gram hg i j) a
  · exact contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => contDiffOn_pi.2 fun k =>
      contDiffOn_pi.2 fun l => contDiffOn_riem hg i j k l

/-- A smooth function of the jet is smooth on the domain of the metric. -/
theorem contDiffOn_comp_jet0 (hg : IsMetricOn g U) {Φ : Jet0 n → ℝ}
    (hΦ : ContDiffOn ℝ ∞ Φ (jet0Domain n)) : ContDiffOn ℝ ∞ (fun z => Φ (jet0 g z)) U :=
  hΦ.comp (contDiffOn_jet0 hg) fun _ hz => jet0_mem_domain hg hz

/-- A smooth function of the jet is differentiable on the domain of the metric. -/
theorem differentiableAt_comp_jet0 (hg : IsMetricOn g U) (hy : y ∈ U) {Φ : Jet0 n → ℝ}
    (hΦ : ContDiffOn ℝ ∞ Φ (jet0Domain n)) : DifferentiableAt ℝ (fun z => Φ (jet0 g z)) y :=
  differentiableAt_of_contDiffOn hg.isOpen (contDiffOn_comp_jet0 hg hΦ) hy

namespace IsJet0

/-- A field equal to a field of the class on the domain of every metric is in the class. -/
theorem congr (hG : IsJet0 G) (h : ∀ g U, IsMetricOn g U → ∀ y ∈ U, F g y = G g y) : IsJet0 F := by
  obtain ⟨Φ, hΦ, hGΦ⟩ := hG
  exact ⟨Φ, hΦ, fun g U hg y hy => (h g U hg y hy).trans (hGΦ g U hg y hy)⟩

/-- Constants. -/
theorem const (c : ℝ) : IsJet0 (n := n) fun _ _ => c :=
  ⟨fun _ => c, contDiffOn_const, fun _ _ _ _ _ => rfl⟩

/-- Sums. -/
theorem add (hF : IsJet0 F) (hG : IsJet0 G) : IsJet0 fun g y => F g y + G g y := by
  obtain ⟨Φ, hΦ, h⟩ := hF
  obtain ⟨Φ', hΦ', h'⟩ := hG
  exact ⟨fun J => Φ J + Φ' J, hΦ.add hΦ', fun g U hg y hy => by simp only [h g U hg y hy, h' g U hg y hy]⟩

/-- Differences. -/
theorem sub (hF : IsJet0 F) (hG : IsJet0 G) : IsJet0 fun g y => F g y - G g y := by
  obtain ⟨Φ, hΦ, h⟩ := hF
  obtain ⟨Φ', hΦ', h'⟩ := hG
  exact ⟨fun J => Φ J - Φ' J, hΦ.sub hΦ', fun g U hg y hy => by simp only [h g U hg y hy, h' g U hg y hy]⟩

/-- Products. -/
theorem mul (hF : IsJet0 F) (hG : IsJet0 G) : IsJet0 fun g y => F g y * G g y := by
  obtain ⟨Φ, hΦ, h⟩ := hF
  obtain ⟨Φ', hΦ', h'⟩ := hG
  exact ⟨fun J => Φ J * Φ' J, hΦ.mul hΦ', fun g U hg y hy => by simp only [h g U hg y hy, h' g U hg y hy]⟩

/-- Negatives. -/
theorem neg (hF : IsJet0 F) : IsJet0 fun g y => -F g y := by
  obtain ⟨Φ, hΦ, h⟩ := hF
  exact ⟨fun J => -Φ J, hΦ.neg, fun g U hg y hy => by simp only [h g U hg y hy]⟩

/-- Finite sums. -/
theorem sum {ι : Type*} (s : Finset ι) {F : ι → Field n} (hF : ∀ a ∈ s, IsJet0 (F a)) :
    IsJet0 fun g y => ∑ a ∈ s, F a g y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (const 0).congr fun g U _ y _ => Finset.sum_empty
  | insert a s ha ih =>
    exact ((hF a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hF b (Finset.mem_insert_of_mem hb))).congr
      fun g U _ y _ => Finset.sum_insert ha

/-- A field of the class is smooth on the domain of each metric. -/
theorem contDiffOn (hF : IsJet0 F) (hg : IsMetricOn g U) : ContDiffOn ℝ ∞ (F g) U := by
  obtain ⟨Φ, hΦ, h⟩ := hF
  exact (contDiffOn_comp_jet0 hg hΦ).congr fun z hz => h g U hg z hz

/-- A field of the class is differentiable on the domain of each metric. -/
theorem differentiableAt (hF : IsJet0 F) (hg : IsMetricOn g U) (hy : y ∈ U) :
    DifferentiableAt ℝ (F g) y :=
  differentiableAt_of_contDiffOn hg.isOpen (hF.contDiffOn hg) hy

/-- A field of the class is one that may also use `∂R`. -/
theorem toJet1 (hF : IsJet0 F) : IsJet1 F := by
  obtain ⟨Φ, hΦ, h⟩ := hF
  exact ⟨fun J => Φ J.1, hΦ.comp contDiffOn_fst fun _ hJ => hJ,
    fun g U hg y hy => h g U hg y hy⟩

end IsJet0

namespace IsJet1

/-- A field equal to a field of the class on the domain of every metric is in the class. -/
theorem congr (hG : IsJet1 G) (h : ∀ g U, IsMetricOn g U → ∀ y ∈ U, F g y = G g y) : IsJet1 F := by
  obtain ⟨Φ, hΦ, hGΦ⟩ := hG
  exact ⟨Φ, hΦ, fun g U hg y hy => (h g U hg y hy).trans (hGΦ g U hg y hy)⟩

/-- Sums. -/
theorem add (hF : IsJet1 F) (hG : IsJet1 G) : IsJet1 fun g y => F g y + G g y := by
  obtain ⟨Φ, hΦ, h⟩ := hF
  obtain ⟨Φ', hΦ', h'⟩ := hG
  exact ⟨fun J => Φ J + Φ' J, hΦ.add hΦ', fun g U hg y hy => by simp only [h g U hg y hy, h' g U hg y hy]⟩

/-- Differences. -/
theorem sub (hF : IsJet1 F) (hG : IsJet1 G) : IsJet1 fun g y => F g y - G g y := by
  obtain ⟨Φ, hΦ, h⟩ := hF
  obtain ⟨Φ', hΦ', h'⟩ := hG
  exact ⟨fun J => Φ J - Φ' J, hΦ.sub hΦ', fun g U hg y hy => by simp only [h g U hg y hy, h' g U hg y hy]⟩

/-- Products. -/
theorem mul (hF : IsJet1 F) (hG : IsJet1 G) : IsJet1 fun g y => F g y * G g y := by
  obtain ⟨Φ, hΦ, h⟩ := hF
  obtain ⟨Φ', hΦ', h'⟩ := hG
  exact ⟨fun J => Φ J * Φ' J, hΦ.mul hΦ', fun g U hg y hy => by simp only [h g U hg y hy, h' g U hg y hy]⟩

/-- Negatives. -/
theorem neg (hF : IsJet1 F) : IsJet1 fun g y => -F g y := by
  obtain ⟨Φ, hΦ, h⟩ := hF
  exact ⟨fun J => -Φ J, hΦ.neg, fun g U hg y hy => by simp only [h g U hg y hy]⟩

/-- Finite sums. -/
theorem sum {ι : Type*} (s : Finset ι) {F : ι → Field n} (hF : ∀ a ∈ s, IsJet1 (F a)) :
    IsJet1 fun g y => ∑ a ∈ s, F a g y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (IsJet0.const 0).toJet1.congr fun g U _ y _ => Finset.sum_empty
  | insert a s ha ih =>
    exact ((hF a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hF b (Finset.mem_insert_of_mem hb))).congr
      fun g U _ y _ => Finset.sum_insert ha

end IsJet1

namespace IsDivJet

/-- A field equal to a field of the class on the domain of every metric is in the class. -/
theorem congr (hG : IsDivJet G) (h : ∀ g U, IsMetricOn g U → ∀ y ∈ U, F g y = G g y) :
    IsDivJet F := by
  obtain ⟨Φ, Ψ, hΦ, hΨ, hGΦ⟩ := hG
  exact ⟨Φ, Ψ, hΦ, hΨ, fun g U hg y hy => (h g U hg y hy).trans (hGΦ g U hg y hy)⟩

/-- A field without second order part. -/
theorem of_jet1 (hF : IsJet1 F) : IsDivJet F := by
  obtain ⟨Ψ, hΨ, h⟩ := hF
  refine ⟨fun _ _ => 0, Ψ, fun _ => contDiffOn_const, hΨ, fun g U hg y hy => ?_⟩
  simp [pd_const, h g U hg y hy]

/-- A derivative of a field in `(g, ∂g, R)`. -/
theorem pd_jet0 (hF : IsJet0 F) (a : Fin n) : IsDivJet fun g y => pd a (F g) y := by
  obtain ⟨Φ, hΦ, h⟩ := hF
  refine ⟨fun p J => if p = a then Φ J else 0, fun _ => 0, fun p => ?_, contDiffOn_const,
    fun g U hg y hy => ?_⟩
  · by_cases hp : p = a
    · simpa [hp] using hΦ
    · simpa [hp] using contDiffOn_const
  · rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb, pd_const])
      (fun hna => absurd (Finset.mem_univ a) hna)]
    simpa using pd_congr (Filter.eventually_of_mem (hg.isOpen.mem_nhds hy) (h g U hg)) a

/-- Sums. -/
theorem add (hF : IsDivJet F) (hG : IsDivJet G) : IsDivJet fun g y => F g y + G g y := by
  obtain ⟨Φ, Ψ, hΦ, hΨ, h⟩ := hF
  obtain ⟨Φ', Ψ', hΦ', hΨ', h'⟩ := hG
  refine ⟨fun p J => Φ p J + Φ' p J, fun J => Ψ J + Ψ' J, fun p => (hΦ p).add (hΦ' p),
    hΨ.add hΨ', fun g U hg y hy => ?_⟩
  simp only [h g U hg y hy, h' g U hg y hy]
  rw [Finset.sum_congr rfl fun p _ => pd_add
    (differentiableAt_comp_jet0 hg hy (hΦ p)) (differentiableAt_comp_jet0 hg hy (hΦ' p)) p,
    Finset.sum_add_distrib]
  ring

/-- Negatives. -/
theorem neg (hF : IsDivJet F) : IsDivJet fun g y => -F g y := by
  obtain ⟨Φ, Ψ, hΦ, hΨ, h⟩ := hF
  refine ⟨fun p J => -Φ p J, fun J => -Ψ J, fun p => (hΦ p).neg, hΨ.neg, fun g U hg y hy => ?_⟩
  simp only [h g U hg y hy]
  rw [Finset.sum_congr rfl fun p _ => pd_neg p (fun z => Φ p (jet0 g z)) y,
    Finset.sum_neg_distrib]
  ring

/-- Differences. -/
theorem sub (hF : IsDivJet F) (hG : IsDivJet G) : IsDivJet fun g y => F g y - G g y :=
  (hF.add hG.neg).congr fun _ _ _ _ _ => sub_eq_add_neg _ _

/-- Finite sums. -/
theorem sum {ι : Type*} (s : Finset ι) {F : ι → Field n} (hF : ∀ a ∈ s, IsDivJet (F a)) :
    IsDivJet fun g y => ∑ a ∈ s, F a g y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (of_jet1 (IsJet0.const 0).toJet1).congr fun g U _ y _ => Finset.sum_empty
  | insert a s ha ih =>
    exact ((hF a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hF b (Finset.mem_insert_of_mem hb))).congr
      fun g U _ y _ => Finset.sum_insert ha

end IsDivJet

/-- The components of the metric are fields in the jet. -/
theorem isJet0_gram (i j : Fin n) : IsJet0 fun g y => gram g y i j :=
  ⟨fun J => J.1 i j, (contDiff_apply_apply ℝ ℝ i j).comp_contDiffOn contDiffOn_fst,
    fun _ _ _ _ _ => rfl⟩

/-- The first derivatives of the metric are fields in the jet. -/
theorem isJet0_pd_gram (a i j : Fin n) : IsJet0 fun g y => pd a (fun z => gram g z i j) y :=
  ⟨fun J => J.2.1 a i j,
    (((contDiff_apply ℝ ℝ j).comp (contDiff_apply_apply ℝ (Fin n → ℝ) a i)).comp
      (contDiff_fst.comp contDiff_snd)).contDiffOn, fun _ _ _ _ _ => rfl⟩

/-- The curvature components are fields in the jet. -/
theorem isJet0_riem (i j k l : Fin n) : IsJet0 fun g y => riem g i j k l y :=
  ⟨fun J => J.2.2 i j k l,
    (((contDiff_apply_apply ℝ ℝ k l).comp
      (contDiff_apply_apply ℝ (Fin n → Fin n → ℝ) i j)).comp
      (contDiff_snd.comp contDiff_snd)).contDiffOn, fun _ _ _ _ _ => rfl⟩

/-- The first derivatives of the curvature components are fields in the larger jet. -/
theorem isJet1_pd_riem (a i j k l : Fin n) : IsJet1 fun g y => pd a (riem g i j k l) y :=
  ⟨fun J => J.2 a i j k l,
    (((contDiff_apply ℝ ℝ l).comp ((contDiff_apply_apply ℝ (Fin n → ℝ) j k).comp
      (contDiff_apply_apply ℝ (Fin n → Fin n → Fin n → ℝ) a i))).comp
      contDiff_snd).contDiffOn, fun _ _ _ _ _ => rfl⟩

/-- The inverse metric is a field in the jet. -/
theorem isJet0_ginv (i j : Fin n) : IsJet0 fun g y => ginv g i j y := by
  have he : ∀ a b : Fin n, ContDiffOn ℝ ∞ (fun J : Jet0 n => Matrix.of J.1 a b) (jet0Domain n) :=
    fun a b => (contDiff_apply_apply ℝ ℝ a b).comp_contDiffOn contDiffOn_fst
  refine ⟨fun J => (Matrix.of J.1)⁻¹ i j, ?_, fun _ _ _ _ _ => rfl⟩
  have hd : ContDiffOn ℝ ∞ (fun J : Jet0 n => (Matrix.of J.1).det) (jet0Domain n) := by
    simp only [Matrix.det_apply']
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun a _ => he _ _)
  refine ContDiffOn.congr (f := fun J : Jet0 n =>
    (Matrix.of J.1).adjugate i j / (Matrix.of J.1).det)
    (ContDiffOn.div ?_ hd fun J hJ => hJ) fun J _ => ?_
  · simp only [Matrix.adjugate_apply, Matrix.det_apply']
    refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun a _ => ?_)
    simp only [Matrix.updateRow_apply]
    split_ifs with hc
    · exact contDiffOn_const
    · exact he _ _
  · rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
    ring

/-- The Christoffel symbols are fields in the jet. -/
theorem isJet0_gamma (k i j : Fin n) : IsJet0 fun g y => gamma g k i j y := by
  refine IsJet0.congr (IsJet0.sum Finset.univ fun l _ => (isJet0_ginv l k).mul
    ((((isJet0_pd_gram i j l).add (isJet0_pd_gram j i l)).sub (isJet0_pd_gram l i j)).mul
      (IsJet0.const (1 / 2)))) fun g U hg y hy => ?_
  rw [gamma_eq hg hy]
  exact Finset.sum_congr rfl fun l _ => by ring

/-- The derivatives of the inverse metric are fields in the jet. -/
theorem isJet0_pd_ginv (a i j : Fin n) : IsJet0 fun g y => pd a (ginv g i j) y :=
  ((IsJet0.sum Finset.univ fun m _ => (isJet0_gamma i a m).mul (isJet0_ginv m j)).neg.sub
    (IsJet0.sum Finset.univ fun m _ => (isJet0_gamma j a m).mul (isJet0_ginv i m))).congr
    fun _ _ hg _ hy => pd_ginv hg hy a i j

/-- The Ricci tensor is a field in the jet. -/
theorem isJet0_ric (j k : Fin n) : IsJet0 fun g y => ric g j k y :=
  IsJet0.sum Finset.univ fun i _ => isJet0_riem i j k i

/-- The derivatives of the Ricci tensor are fields in the larger jet. -/
theorem isJet1_pd_ric (a j k : Fin n) : IsJet1 fun g y => pd a (ric g j k) y :=
  (IsJet1.sum Finset.univ fun i _ => isJet1_pd_riem a i j k i).congr fun g _ hg _ hy =>
    pd_sum (F := fun i => riem g i j k i) _
      (fun i _ => differentiableAt_of_contDiffOn hg.isOpen (contDiffOn_riem hg i j k i) hy) a

end Coord

end Riemannian
