/-
Bilinearity, symmetry and smooth dependence on a parameter of the DeTurck operator.
-/
import Canon.Lemmas.RicciFlow.DeTurck.Naturality
import Canon.Lemmas.Riemannian.Coordinate.Bianchi

/-!
# The DeTurck operator with a parameter

* `Riemannian.DeTurck.operator_eq_sum`, `Riemannian.DeTurck.operator_symm`: the operator is a
  symmetric bilinear form.
* `Riemannian.DeTurck.contDiffOn_operator`: if the metric depends smoothly on a parameter, so
  does the operator, jointly with the point and the two vectors.
-/

open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

namespace Riemannian.DeTurck

open Coord

variable {n : ℕ}

section Bilinear

variable {G B : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {y : Space n}

/-- The DeTurck operator is the form given by its components. -/
theorem operator_eq_sum (hG : IsMetricOn G U) (hy : y ∈ U) (u v : Space n) :
    operator G B y u v = ∑ i, ∑ j, u i * v j * operator G B y (vec i) (vec j) := by
  let T : Space n →ₗ[ℝ] Space n →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (operator G B y)
    (fun a a' b => by
      simp only [operator, lieDeriv, ricci_eq_trace hG hy, map_add, add_apply]
      have : ((curvatureLM hG hy).flip (a + a')).flip b =
          ((curvatureLM hG hy).flip a).flip b + ((curvatureLM hG hy).flip a').flip b := by
        ext; simp
      simp only [map_add] at this ⊢
      rw [this, map_add]
      ring)
    (fun s a b => by
      simp only [operator, lieDeriv, ricci_eq_trace hG hy, map_smul, smul_apply, smul_eq_mul]
      have : ((curvatureLM hG hy).flip (s • a)).flip b =
          s • ((curvatureLM hG hy).flip a).flip b := by
        ext; simp
      simp only [map_smul] at this ⊢
      rw [this, map_smul, smul_eq_mul]
      ring)
    (fun a b b' => by
      simp only [operator, lieDeriv, ricci_eq_trace hG hy, map_add]
      ring)
    (fun s a b => by
      simp only [operator, lieDeriv, ricci_eq_trace hG hy, map_smul, smul_eq_mul]
      ring)
  calc operator G B y u v = T (∑ i, u i • vec i) (∑ j, v j • vec j) := by
        simp only [sum_smul_vec]; rfl
    _ = _ := by
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        simp [T]; ring

/-- The Lie derivative of a symmetric form is symmetric. -/
theorem lieDeriv_symm (hs : ∀ z u v, G z u v = G z v u) (W : Space n → Space n) (y u v : Space n) :
    lieDeriv W G y u v = lieDeriv W G y v u := by
  rw [lieDeriv, lieDeriv, fderiv_bilin_symm hs y (W y) u v, hs y (fderiv ℝ W y u) v,
    hs y u (fderiv ℝ W y v)]
  ring

/-- **The DeTurck operator is symmetric.** -/
theorem operator_symm (hG : IsMetricOn G U) (hy : y ∈ U) (u v : Space n) :
    operator G B y u v = operator G B y v u := by
  rw [operator_eq_sum hG hy u v, operator_eq_sum hG hy v u, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : operator G B y (vec j) (vec i) = operator G B y (vec i) (vec j) := by
    rw [operator, operator, ricci, ricci,
      lieDeriv_symm hG.symm _ y (vec j) (vec i)]
    exact congrArg (fun r => -2 * r + lieDeriv (field G B) G y (vec i) (vec j))
      (ric_symm hG hy j i)
  rw [h]
  ring

end Bilinear

section Parameter

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {O : Set (P × Space n)}

/-- The partial derivatives in space of a function smooth in a parameter and a point. -/
theorem contDiffOn_pd_param (hO : IsOpen O) {f : P → Space n → ℝ}
    (hf : ContDiffOn ℝ ∞ (fun p : P × Space n => f p.1 p.2) O) (i : Fin n) :
    ContDiffOn ℝ ∞ (fun p : P × Space n => pd i (f p.1) p.2) O := by
  refine (((hf.fderiv_of_isOpen hO (m := ∞) (by simp)).clm_apply
    (contDiffOn_const (c := ((0 : P), vec i))))).congr fun p hp => ?_
  have h := ((hf.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp p.2
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
  show fderiv ℝ (f p.1) p.2 (vec i) = _
  rw [show f p.1 = (fun q : P × Space n => f q.1 q.2) ∘ Prod.mk p.1 from rfl, h.fderiv]
  rfl

variable {G : P → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ}

/-- The members of a smooth family of metrics are metrics on the slices of its domain. -/
theorem isMetricOn_slice (hO : IsOpen O)
    (hG : ContDiffOn ℝ ∞ (fun p : P × Space n => G p.1 p.2) O)
    (hs : ∀ q z u v, G q z u v = G q z v u) (hp : ∀ p ∈ O, ∀ u, u ≠ 0 → 0 < G p.1 p.2 u u)
    (q : P) : IsMetricOn (G q) {z | (q, z) ∈ O} where
  isOpen := hO.preimage (Continuous.prodMk_right q)
  contDiffOn := hG.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hz => hz
  symm z u v := hs q z u v
  pos _ hz u hu := hp _ hz u hu

/-- **The DeTurck operator depends smoothly on parameters.** -/
theorem contDiffOn_operator {B : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)}
    (hO : IsOpen O) (hG : ContDiffOn ℝ ∞ (fun p : P × Space n => G p.1 p.2) O)
    (hs : ∀ q z u v, G q z u v = G q z v u) (hp : ∀ p ∈ O, ∀ u, u ≠ 0 → 0 < G p.1 p.2 u u)
    (hB : IsMetricOn B U) (hOU : ∀ p ∈ O, p.2 ∈ U) {u v : P × Space n → Space n}
    (hu : ContDiffOn ℝ ∞ u O) (hv : ContDiffOn ℝ ∞ v O) :
    ContDiffOn ℝ ∞ (fun p : P × Space n => operator (G p.1) B p.2 (u p) (v p)) O := by
  have hM : ∀ q, IsMetricOn (G q) {z | (q, z) ∈ O} := isMetricOn_slice hO hG hs hp
  have hgr : ∀ i j, ContDiffOn ℝ ∞ (fun p : P × Space n => gram (G p.1) p.2 i j) O := fun i j =>
    (hG.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have hdg : ∀ a i j,
      ContDiffOn ℝ ∞ (fun p : P × Space n => pd a (fun z => gram (G p.1) z i j) p.2) O :=
    fun a i j => contDiffOn_pd_param hO (f := fun q z => gram (G q) z i j) (hgr i j) a
  have hdet : ∀ A : P × Space n → Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, ContDiffOn ℝ ∞ (fun p => A p i j) O) → ContDiffOn ℝ ∞ (fun p => (A p).det) O :=
    fun A hA => by
      simp only [Matrix.det_apply']
      exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun i _ => hA _ _)
  have hgi : ∀ i j, ContDiffOn ℝ ∞ (fun p : P × Space n => ginv (G p.1) i j p.2) O := fun i j => by
    simp only [ginv, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    refine ((hdet _ hgr).inv fun p hp' => (det_gram_pos (hM p.1) hp').ne').mul ?_
    simp only [Matrix.adjugate_apply]
    refine hdet _ fun a b => ?_
    simp only [Matrix.updateRow_apply]
    split_ifs
    exacts [contDiffOn_const, hgr a b]
  have hga : ∀ k i j, ContDiffOn ℝ ∞ (fun p : P × Space n => gamma (G p.1) k i j p.2) O :=
    fun k i j => (ContDiffOn.sum fun l _ => (hgi l k).mul
      ((((hdg i j l).add (hdg j i l)).sub (hdg l i j)).div_const 2)).congr
      fun p hp' => gamma_eq (hM p.1) hp' k i j
  have hdga : ∀ a k i j,
      ContDiffOn ℝ ∞ (fun p : P × Space n => pd a (gamma (G p.1) k i j) p.2) O :=
    fun a k i j => contDiffOn_pd_param hO (f := fun q => gamma (G q) k i j) (hga k i j) a
  have hri : ∀ i j, ContDiffOn ℝ ∞ (fun p : P × Space n => ric (G p.1) i j p.2) O := fun i j => by
    refine ContDiffOn.sum fun l _ => ?_
    exact ((((hdga l l i j).sub (hdga i l l j)).add
      (ContDiffOn.sum fun m _ => (hga l l m).mul (hga m i j))).sub
      (ContDiffOn.sum fun m _ => (hga l i m).mul (hga m l j))).congr
      fun p hp' => riem_eq (hM p.1) hp' l i j l
  have hgB : ∀ k i j, ContDiffOn ℝ ∞ (fun p : P × Space n => gamma B k i j p.2) O := fun k i j =>
    (contDiffOn_gamma hB k i j).comp contDiff_snd.contDiffOn fun p hp' => hOU p hp'
  have hW : ∀ k, ContDiffOn ℝ ∞ (fun p : P × Space n => field (G p.1) B p.2 k) O := fun k => by
    simp only [field_apply]
    exact ContDiffOn.sum fun p _ => ContDiffOn.sum fun q _ =>
      (hgi p q).mul ((hga k p q).sub (hgB k p q))
  have hdW : ∀ a k,
      ContDiffOn ℝ ∞ (fun p : P × Space n => pd a (fun z => field (G p.1) B z k) p.2) O :=
    fun a k => contDiffOn_pd_param hO (f := fun q z => field (G q) B z k) (hW k) a
  have hop : ∀ i j,
      ContDiffOn ℝ ∞ (fun p : P × Space n => operator (G p.1) B p.2 (vec i) (vec j)) O :=
    fun i j => by
      refine (((contDiffOn_const (c := (-2 : ℝ))).mul (hri i j)).add
        (((ContDiffOn.sum (s := Finset.univ) fun k _ => (hW k).mul (hdg k i j)).add
          (ContDiffOn.sum (s := Finset.univ) fun k _ => (hdW i k).mul (hgr k j))).add
          (ContDiffOn.sum (s := Finset.univ) fun k _ => (hdW j k).mul (hgr i k)))).congr
        fun p hp' => ?_
      exact operator_vec (U := {z | (p.1, z) ∈ O} ∩ U)
        ⟨(hM p.1).isOpen.inter hB.isOpen, (hM p.1).contDiffOn.mono Set.inter_subset_left,
          (hM p.1).symm, fun z hz => (hM p.1).pos z hz.1⟩
        ⟨(hM p.1).isOpen.inter hB.isOpen, hB.contDiffOn.mono Set.inter_subset_right, hB.symm,
          fun z hz => hB.pos z hz.2⟩ ⟨hp', hOU p hp'⟩ i j
  exact (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    (((contDiffOn_euclidean.1 hu i).mul (contDiffOn_euclidean.1 hv j)).mul (hop i j))).congr
    fun p hp' => operator_eq_sum (hM p.1) hp' (u p) (v p)

end Parameter

end Riemannian.DeTurck
