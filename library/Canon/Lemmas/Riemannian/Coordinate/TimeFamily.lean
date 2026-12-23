/-
Families of metrics in coordinates depending smoothly on time.
-/
import Canon.Lemmas.Riemannian.Coordinate.VolumeForm
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Time derivatives for a family of metrics in coordinates

* `Riemannian.Coord.hasDerivWithinAt_pd`: for a function smooth in time and space, the derivative
  in time commutes with the partial derivatives in space, also at the ends of the time interval.
* `Riemannian.Coord.IsMetricFamilyOn G I U`: the metrics `G t`, `t ∈ I`, on `U` are smooth in time
  and space together; so are their index quantities.
* First variations: if `∂g_ij = h_ij` then the inverse metric, the Christoffel symbols and the
  volume density vary by the usual formulas.
-/

open scoped ContDiff Topology
open Set Matrix

namespace Riemannian

namespace Coord

variable {n : ℕ} {I : Set ℝ} {U : Set (Space n)} {F : ℝ → Space n → ℝ} {t : ℝ} {y : Space n}

section Calculus

/-- An interval of times times an open set has unique derivatives. -/
theorem uniqueDiffOn_interval_prod (hI : I.OrdConnected) (hI' : I.Nontrivial) (hU : IsOpen U) :
    UniqueDiffOn ℝ (I ×ˢ U) := by
  refine UniqueDiffOn.prod (uniqueDiffOn_convex hI.convex ?_) hU.uniqueDiffOn
  obtain ⟨a, ha, b, hb, hab⟩ := hI'.exists_lt
  exact ((nonempty_Ioo.2 hab).mono (interior_maximal
    (Ioo_subset_Icc_self.trans (hI.out ha hb)) isOpen_Ioo))

/-- Every point of an interval of times times an open set is a limit of interior points. -/
theorem interval_prod_subset_closure_interior (hI : I.OrdConnected) (hI' : I.Nontrivial)
    (hU : IsOpen U) : I ×ˢ U ⊆ closure (interior (I ×ˢ U)) := by
  obtain ⟨a, ha, b, hb, hab⟩ := hI'.exists_lt
  have hne : (interior I).Nonempty := (nonempty_Ioo.2 hab).mono (interior_maximal
    (Ioo_subset_Icc_self.trans (hI.out ha hb)) isOpen_Ioo)
  rw [interior_prod_eq, hU.interior_eq, closure_prod_eq,
    (hI.convex (𝕜 := ℝ)).closure_interior_eq_closure_of_nonempty_interior hne]
  exact prod_mono subset_closure subset_closure

/-- A function smooth in time and space is smooth in space at each time. -/
theorem contDiffOn_slice (hF : ContDiffOn ℝ ∞ (fun p : ℝ × Space n => F p.1 p.2) (I ×ˢ U))
    (ht : t ∈ I) : ContDiffOn ℝ ∞ (F t) U :=
  hF.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hz => ⟨ht, hz⟩

/-- A function smooth in time and space is differentiable in time at each point. -/
theorem differentiableWithinAt_time
    (hF : ContDiffOn ℝ ∞ (fun p : ℝ × Space n => F p.1 p.2) (I ×ˢ U)) (ht : t ∈ I) (hy : y ∈ U) :
    DifferentiableWithinAt ℝ (fun s => F s y) I t :=
  ((hF.comp (contDiffOn_id.prodMk contDiffOn_const) fun _ hs => ⟨hs, hy⟩).differentiableOn
    (by simp)) t ht

/-- The partial derivative in space, by the derivative in time and space. -/
theorem pd_eq_fderivWithin (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ (fun p : ℝ × Space n => F p.1 p.2) (I ×ˢ U)) (ht : t ∈ I) (hy : y ∈ U)
    (i : Fin n) :
    pd i (F t) y =
      fderivWithin ℝ (fun p : ℝ × Space n => F p.1 p.2) (I ×ˢ U) (t, y) (0, vec i) := by
  have h := ((hF.differentiableOn (by simp)) (t, y) ⟨ht, hy⟩).hasFDerivWithinAt
  have h' := h.comp (f := fun z : Space n => (t, z)) y
    ((hasFDerivWithinAt_const t y U).prodMk (hasFDerivWithinAt_id y U)) fun _ hz => ⟨ht, hz⟩
  have h'' : HasFDerivAt (F t) _ y := h'.hasFDerivAt (hU.mem_nhds hy)
  rw [pd, h''.fderiv]
  rfl

/-- The partial derivatives in space of a function smooth in time and space are such functions. -/
theorem contDiffOn_pd_time (hI : I.OrdConnected) (hI' : I.Nontrivial) (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ (fun p : ℝ × Space n => F p.1 p.2) (I ×ˢ U)) (i : Fin n) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Space n => pd i (F p.1) p.2) (I ×ˢ U) :=
  ((hF.fderivWithin (uniqueDiffOn_interval_prod hI hI' hU) (by simp)).clm_apply
    contDiffOn_const).congr fun p hp => pd_eq_fderivWithin hU hF hp.1 hp.2 i

/-- The derivative in time commutes with the partial derivatives in space. -/
theorem hasDerivWithinAt_pd (hI : I.OrdConnected) (hI' : I.Nontrivial) (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ (fun p : ℝ × Space n => F p.1 p.2) (I ×ˢ U)) {F' : Space n → ℝ}
    (ht : t ∈ I) (hy : y ∈ U) (hF' : ∀ z ∈ U, HasDerivWithinAt (fun s => F s z) (F' z) I t)
    (i : Fin n) : HasDerivWithinAt (fun s => pd i (F s) y) (pd i F' y) I t := by
  set Φ : ℝ × Space n → ℝ := fun p => F p.1 p.2
  set S : Set (ℝ × Space n) := I ×ˢ U
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_interval_prod hI hI' hU
  have hI1 : UniqueDiffWithinAt ℝ I t := by
    obtain ⟨a, ha, b, hb, hab⟩ := hI'.exists_lt
    exact uniqueDiffOn_convex hI.convex ((nonempty_Ioo.2 hab).mono (interior_maximal
      (Ioo_subset_Icc_self.trans (hI.out ha hb)) isOpen_Ioo)) t ht
  have hD := (((hF.fderivWithin (m := ∞) hS (by simp)).differentiableOn (by simp)) (t, y)
    ⟨ht, hy⟩).hasFDerivWithinAt
  have hsym : IsSymmSndFDerivWithinAt ℝ Φ S (t, y) :=
    (hF (t, y) ⟨ht, hy⟩).isSymmSndFDerivWithinAt
      (by simpa using (WithTop.coe_le_coe.2 le_top : (2 : ℕ∞ω) ≤ ∞)) hS
      (interval_prod_subset_closure_interior hI hI' hU ⟨ht, hy⟩) ⟨ht, hy⟩
  -- the derivative in time, as a value of the derivative in time and space
  have hT : ∀ z ∈ U, F' z = fderivWithin ℝ Φ S (t, z) (1, 0) := fun z hz => by
    have h := ((hF.differentiableOn (by simp))
      (t, z) ⟨ht, hz⟩).hasFDerivWithinAt.comp_hasDerivWithinAt (f := fun s : ℝ => (s, z)) t
      ((hasDerivWithinAt_id t I).prodMk (hasDerivWithinAt_const t I z)) fun _ hs => ⟨hs, hz⟩
    exact hI1.eq_deriv _ (hF' z hz) h
  -- differentiate the space derivative in time
  have h1 : HasDerivWithinAt (fun s => fderivWithin ℝ Φ S (s, y) (0, vec i))
      (fderivWithin ℝ (fderivWithin ℝ Φ S) S (t, y) (1, 0) (0, vec i)) I t :=
    ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), vec i)).hasFDerivAt.comp_hasFDerivWithinAt (t, y)
      hD).comp_hasDerivWithinAt (f := fun s : ℝ => (s, y)) t
      ((hasDerivWithinAt_id t I).prodMk (hasDerivWithinAt_const t I y)) fun _ hs => ⟨hs, hy⟩
  -- differentiate the time derivative in space
  have h2 : pd i F' y = fderivWithin ℝ (fderivWithin ℝ Φ S) S (t, y) (0, vec i) (1, 0) := by
    have h := ((ContinuousLinearMap.apply ℝ ℝ
        ((1 : ℝ), (0 : Space n))).hasFDerivAt.comp_hasFDerivWithinAt (t, y) hD).comp
      (f := fun z : Space n => (t, z)) y
      ((hasFDerivWithinAt_const t y U).prodMk (hasFDerivWithinAt_id y U)) fun _ hz => ⟨ht, hz⟩
    have h' := ((h.congr hT (hT y hy)).hasFDerivAt (hU.mem_nhds hy)).fderiv
    rw [pd, h']
    rfl
  rw [h2, ← hsym.eq]
  exact h1.congr (fun s hs => pd_eq_fderivWithin hU hF hs hy i)
    (pd_eq_fderivWithin hU hF ht hy i)

end Calculus

/-- The metrics `G t`, `t ∈ I`, in coordinates on `U` depend smoothly on time and space together;
`I` is an interval of more than one time. -/
structure IsMetricFamilyOn (G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (I : Set ℝ)
    (U : Set (Space n)) : Prop where
  /-- The times form an interval. -/
  ordConnected : I.OrdConnected
  /-- The interval has more than one point. -/
  nontrivial : I.Nontrivial
  /-- Each member is a metric on `U`. -/
  isMetricOn : ∀ t ∈ I, IsMetricOn (G t) U
  /-- The family is smooth in time and space. -/
  contDiffOn : ContDiffOn ℝ ∞ (fun p : ℝ × Space n => G p.1 p.2) (I ×ˢ U)

namespace IsMetricFamilyOn

variable {G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ}

/-- The set of positions is open. -/
theorem isOpen (hG : IsMetricFamilyOn G I U) : IsOpen U := by
  obtain ⟨t, ht⟩ := hG.nontrivial.nonempty
  exact (hG.isMetricOn t ht).isOpen

/-- The interval has unique derivatives at its times. -/
theorem uniqueDiffWithinAt (hG : IsMetricFamilyOn G I U) (ht : t ∈ I) :
    UniqueDiffWithinAt ℝ I t := by
  obtain ⟨a, ha, b, hb, hab⟩ := hG.nontrivial.exists_lt
  exact uniqueDiffOn_convex hG.ordConnected.convex ((nonempty_Ioo.2 hab).mono (interior_maximal
    (Ioo_subset_Icc_self.trans (hG.ordConnected.out ha hb)) isOpen_Ioo)) t ht

/-- The components of the metric are smooth in time and space. -/
theorem contDiffOn_gram (hG : IsMetricFamilyOn G I U) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Space n => gram (G p.1) p.2 i j) (I ×ˢ U) :=
  (hG.contDiffOn.clm_apply contDiffOn_const).clm_apply contDiffOn_const

/-- The determinant of the metric is smooth in time and space. -/
theorem contDiffOn_det_gram (hG : IsMetricFamilyOn G I U) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Space n => (gram (G p.1) p.2).det) (I ×ˢ U) := by
  simp only [Matrix.det_apply']
  exact ContDiffOn.sum fun σ _ =>
    contDiffOn_const.mul (contDiffOn_prod fun i _ => hG.contDiffOn_gram _ _)

/-- The volume density is smooth in time and space. -/
theorem contDiffOn_volDensity (hG : IsMetricFamilyOn G I U) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Space n => volDensity (G p.1) p.2) (I ×ˢ U) :=
  hG.contDiffOn_det_gram.sqrt fun _ hp => (det_gram_pos (hG.isMetricOn _ hp.1) hp.2).ne'

/-- The inverse metric is smooth in time and space. -/
theorem contDiffOn_ginv (hG : IsMetricFamilyOn G I U) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Space n => ginv (G p.1) i j p.2) (I ×ˢ U) := by
  have h : ∀ p ∈ I ×ˢ U, ginv (G p.1) i j p.2 =
      (gram (G p.1) p.2).adjugate i j / (gram (G p.1) p.2).det := fun p _ => by
    rw [ginv, Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
    ring
  refine ContDiffOn.congr ((?_ : ContDiffOn ℝ ∞
    (fun p : ℝ × Space n => (gram (G p.1) p.2).adjugate i j) (I ×ˢ U)).div
    hG.contDiffOn_det_gram fun p hp => (det_gram_pos (hG.isMetricOn _ hp.1) hp.2).ne') h
  simp only [Matrix.adjugate_apply, Matrix.det_apply']
  refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun a _ => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs with hc
  · exact contDiffOn_const
  · exact hG.contDiffOn_gram _ _

/-- The partial derivatives of a function smooth in time and space are such functions. -/
theorem contDiffOn_pd (hG : IsMetricFamilyOn G I U)
    (hF : ContDiffOn ℝ ∞ (fun p : ℝ × Space n => F p.1 p.2) (I ×ˢ U)) (i : Fin n) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Space n => pd i (F p.1) p.2) (I ×ˢ U) :=
  contDiffOn_pd_time hG.ordConnected hG.nontrivial hG.isOpen hF i

/-- The derivatives of the metric are smooth in time and space. -/
theorem contDiffOn_pd_gram (hG : IsMetricFamilyOn G I U) (a i j : Fin n) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Space n => pd a (fun z => gram (G p.1) z i j) p.2) (I ×ˢ U) :=
  hG.contDiffOn_pd (F := fun s z => gram (G s) z i j) (hG.contDiffOn_gram i j) a

/-- The Christoffel symbols are smooth in time and space. -/
theorem contDiffOn_gamma (hG : IsMetricFamilyOn G I U) (k i j : Fin n) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Space n => gamma (G p.1) k i j p.2) (I ×ˢ U) := by
  refine ContDiffOn.congr ?_ fun p hp => gamma_eq (hG.isMetricOn _ hp.1) hp.2 k i j
  exact ContDiffOn.sum fun l _ => (hG.contDiffOn_ginv _ _).mul
    ((((hG.contDiffOn_pd_gram _ _ _).add (hG.contDiffOn_pd_gram _ _ _)).sub
      (hG.contDiffOn_pd_gram _ _ _)).div_const 2)

/-- The derivatives of the Christoffel symbols are smooth in time and space. -/
theorem contDiffOn_pd_gamma (hG : IsMetricFamilyOn G I U) (a k i j : Fin n) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Space n => pd a (gamma (G p.1) k i j) p.2) (I ×ˢ U) :=
  hG.contDiffOn_pd (F := fun s => gamma (G s) k i j) (hG.contDiffOn_gamma k i j) a

/-- The curvature components are smooth in time and space. -/
theorem contDiffOn_riem (hG : IsMetricFamilyOn G I U) (i j k l : Fin n) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Space n => riem (G p.1) i j k l p.2) (I ×ˢ U) := by
  refine ContDiffOn.congr ?_ fun p hp => riem_eq (hG.isMetricOn _ hp.1) hp.2 i j k l
  exact (((hG.contDiffOn_pd_gamma _ _ _ _).sub (hG.contDiffOn_pd_gamma _ _ _ _)).add
    (ContDiffOn.sum fun m _ => (hG.contDiffOn_gamma _ _ _).mul (hG.contDiffOn_gamma _ _ _))).sub
    (ContDiffOn.sum fun m _ => (hG.contDiffOn_gamma _ _ _).mul (hG.contDiffOn_gamma _ _ _))

/-- The Ricci tensor is smooth in time and space. -/
theorem contDiffOn_ric (hG : IsMetricFamilyOn G I U) (j k : Fin n) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Space n => ric (G p.1) j k p.2) (I ×ˢ U) :=
  ContDiffOn.sum fun _ _ => hG.contDiffOn_riem _ _ _ _

/-- The scalar curvature is smooth in time and space. -/
theorem contDiffOn_scal (hG : IsMetricFamilyOn G I U) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Space n => scal (G p.1) p.2) (I ×ˢ U) :=
  ContDiffOn.sum fun _ _ => ContDiffOn.sum fun _ _ =>
    (hG.contDiffOn_ginv _ _).mul (hG.contDiffOn_ric _ _)

/-- The Laplacian of a function smooth in time and space is such a function. -/
theorem contDiffOn_lap (hG : IsMetricFamilyOn G I U)
    (hF : ContDiffOn ℝ ∞ (fun p : ℝ × Space n => F p.1 p.2) (I ×ˢ U)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Space n => lap (G p.1) (F p.1) p.2) (I ×ˢ U) :=
  ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => (hG.contDiffOn_ginv i j).mul
    ((hG.contDiffOn_pd (F := fun s => pd j (F s)) (hG.contDiffOn_pd hF j) i).sub
      (ContDiffOn.sum fun k _ => (hG.contDiffOn_gamma _ _ _).mul (hG.contDiffOn_pd hF k)))

/-- The inner product of differentials is smooth in time and space. -/
theorem contDiffOn_gradInner (hG : IsMetricFamilyOn G I U) {H : ℝ → Space n → ℝ}
    (hF : ContDiffOn ℝ ∞ (fun p : ℝ × Space n => F p.1 p.2) (I ×ˢ U))
    (hH : ContDiffOn ℝ ∞ (fun p : ℝ × Space n => H p.1 p.2) (I ×ˢ U)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Space n => gradInner (G p.1) (F p.1) (H p.1) p.2) (I ×ˢ U) :=
  ContDiffOn.sum fun _ _ => ContDiffOn.sum fun _ _ =>
    (hG.contDiffOn_ginv _ _).mul ((hG.contDiffOn_pd hF _).mul (hG.contDiffOn_pd hH _))

variable {h : Fin n → Fin n → Space n → ℝ}

/-- The variation of a metric is symmetric. -/
theorem variation_symm (hG : IsMetricFamilyOn G I U) (ht : t ∈ I)
    (hh : ∀ z ∈ U, ∀ i j, HasDerivWithinAt (fun s => gram (G s) z i j) (h i j z) I t)
    (hy : y ∈ U) (i j : Fin n) : h i j y = h j i y :=
  (hG.uniqueDiffWithinAt ht).eq_deriv _ (hh y hy i j)
    ((hh y hy j i).congr (fun s hs => gram_symm (hG.isMetricOn s hs) y i j)
      (gram_symm (hG.isMetricOn t ht) y i j))

/-- First variation of the inverse metric: `∂g^ij = -g^ia h_ab g^bj`. -/
theorem hasDerivWithinAt_ginv (hG : IsMetricFamilyOn G I U) (ht : t ∈ I)
    (hh : ∀ z ∈ U, ∀ i j, HasDerivWithinAt (fun s => gram (G s) z i j) (h i j z) I t)
    (hy : y ∈ U) (i j : Fin n) :
    HasDerivWithinAt (fun s => ginv (G s) i j y)
      (-∑ a, ∑ b, ginv (G t) i a y * h a b y * ginv (G t) b j y) I t := by
  have hd : ∀ a b, HasDerivWithinAt (fun s => ginv (G s) a b y)
      (derivWithin (fun s => ginv (G s) a b y) I t) I t := fun a b =>
    (differentiableWithinAt_time (F := fun s z => ginv (G s) a b z) (hG.contDiffOn_ginv a b) ht
      hy).hasDerivWithinAt
  set D := fun a b => derivWithin (fun s => ginv (G s) a b y) I t
  have h0 : ∀ b, ∑ k, (D i k * gram (G t) y k b + ginv (G t) i k y * h k b y) = 0 := fun b => by
    have h1 : HasDerivWithinAt (fun s => ∑ k, ginv (G s) i k y * gram (G s) y k b)
        (∑ k, (D i k * gram (G t) y k b + ginv (G t) i k y * h k b y)) I t :=
      HasDerivWithinAt.fun_sum fun k _ => (hd i k).mul (hh y hy k b)
    have h2 : HasDerivWithinAt (fun s => ∑ k, ginv (G s) i k y * gram (G s) y k b) 0 I t :=
      (hasDerivWithinAt_const t I (if i = b then (1 : ℝ) else 0)).congr
        (fun s hs => sum_ginv_mul_gram (hG.isMetricOn s hs) hy i b)
        (sum_ginv_mul_gram (hG.isMetricOn t ht) hy i b)
    exact (hG.uniqueDiffWithinAt ht).eq_deriv _ h1 h2
  suffices D i j = -∑ a, ∑ b, ginv (G t) i a y * h a b y * ginv (G t) b j y by
    rw [← this]; exact hd i j
  calc D i j = ∑ k, D i k * ∑ b, gram (G t) y k b * ginv (G t) b j y := by
        simp [sum_gram_mul_ginv (hG.isMetricOn t ht) hy]
    _ = ∑ b, (∑ k, D i k * gram (G t) y k b) * ginv (G t) b j y := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        simp only [mul_assoc]
    _ = ∑ b, (-∑ k, ginv (G t) i k y * h k b y) * ginv (G t) b j y := by
        refine Finset.sum_congr rfl fun b _ => ?_
        congr 1
        have := h0 b
        rw [Finset.sum_add_distrib] at this
        linarith
    _ = _ := by
        simp only [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
        rw [Finset.sum_comm]

/-- First variation of the Christoffel symbols:
`∂Γ^k_ij = g^lk (∇_i h_jl + ∇_j h_il - ∇_l h_ij) / 2`. -/
theorem hasDerivWithinAt_gamma (hG : IsMetricFamilyOn G I U) (ht : t ∈ I)
    (hh : ∀ z ∈ U, ∀ i j, HasDerivWithinAt (fun s => gram (G s) z i j) (h i j z) I t)
    (hy : y ∈ U) (k i j : Fin n) :
    HasDerivWithinAt (fun s => gamma (G s) k i j y)
      (∑ l, ginv (G t) l k y *
        ((cov2 (G t) h i j l y + cov2 (G t) h j i l y - cov2 (G t) h l i j y) / 2)) I t := by
  have hm := hG.isMetricOn t ht
  have hpd : ∀ a b c, HasDerivWithinAt (fun s => pd a (fun z => gram (G s) z b c) y)
      (pd a (h b c) y) I t := fun a b c =>
    hasDerivWithinAt_pd (F := fun s z => gram (G s) z b c) hG.ordConnected hG.nontrivial
      hG.isOpen (hG.contDiffOn_gram b c) ht hy (fun z hz => hh z hz b c) a
  set C := fun l => pd i (fun z => gram (G t) z j l) y + pd j (fun z => gram (G t) z i l) y -
    pd l (fun z => gram (G t) z i j) y
  have hder : HasDerivWithinAt
      (fun s => ∑ l, ginv (G s) l k y * ((pd i (fun z => gram (G s) z j l) y +
        pd j (fun z => gram (G s) z i l) y - pd l (fun z => gram (G s) z i j) y) / 2))
      (∑ l, ((-∑ a, ∑ b, ginv (G t) l a y * h a b y * ginv (G t) b k y) * (C l / 2) +
        ginv (G t) l k y * ((pd i (h j l) y + pd j (h i l) y - pd l (h i j) y) / 2))) I t :=
    HasDerivWithinAt.fun_sum fun l _ => (hG.hasDerivWithinAt_ginv ht hh hy l k).mul
      ((((hpd i j l).add (hpd j i l)).sub (hpd l i j)).div_const 2)
  refine (hder.congr (fun s hs => gamma_eq (hG.isMetricOn s hs) hy k i j)
    (gamma_eq hm hy k i j)).congr_deriv ?_
  -- the terms without derivatives of `h` are `Γ^m_ij h_ml g^lk`
  have hC : ∀ a, ∑ l, ginv (G t) l a y * (C l / 2) = gamma (G t) a i j y := fun a =>
    (gamma_eq hm hy a i j).symm
  have h1 : ∑ l, (-∑ a, ∑ b, ginv (G t) l a y * h a b y * ginv (G t) b k y) * (C l / 2) =
      -∑ l, ginv (G t) l k y * ∑ m, gamma (G t) m i j y * h m l y := by
    simp only [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul, Finset.mul_sum, ← hC]
    congr 1
    rw [Finset.sum_comm (γ := Fin n)]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have h2 : ∀ l, cov2 (G t) h i j l y + cov2 (G t) h j i l y - cov2 (G t) h l i j y =
      pd i (h j l) y + pd j (h i l) y - pd l (h i j) y -
        2 * ∑ m, gamma (G t) m i j y * h m l y := fun l => by
    have hs : ∀ a b, h a b y = h b a y := hG.variation_symm ht hh hy
    simp only [cov2, gamma_symm hm y _ j i, gamma_symm hm y _ i l, gamma_symm hm y _ j l,
      hs _ j, hs i _]
    ring
  rw [Finset.sum_add_distrib, h1]
  simp only [h2, mul_div_assoc', sub_div, mul_sub, Finset.sum_sub_distrib]
  rw [neg_add_eq_sub]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by ring

/-- First variation of the volume density: `∂√(det g) = (g^ij h_ij / 2) √(det g)`. -/
theorem hasDerivWithinAt_volDensity (hG : IsMetricFamilyOn G I U) (ht : t ∈ I)
    (hh : ∀ z ∈ U, ∀ i j, HasDerivWithinAt (fun s => gram (G s) z i j) (h i j z) I t)
    (hy : y ∈ U) :
    HasDerivWithinAt (fun s => volDensity (G s) y)
      ((∑ i, ∑ j, ginv (G t) i j y * h i j y) / 2 * volDensity (G t) y) I t := by
  have hpos := det_gram_pos (hG.isMetricOn t ht) hy
  have hd : HasDerivWithinAt (fun s => (gram (G s) y).det)
      (∑ i, ∑ j, (gram (G t) y).adjugate i j * h j i y) I t := by
    refine (hasFDerivWithinAt_det
      fun i j => (hh y hy i j).hasFDerivWithinAt).hasDerivWithinAt.congr_deriv ?_
    rw [Finset.sum_comm]
    simp [ContinuousLinearMap.toSpanSingleton_apply]
  refine (hd.sqrt hpos.ne').congr_deriv ?_
  have e : ∀ i j, (gram (G t) y).adjugate i j * h j i y =
      (gram (G t) y).det * (ginv (G t) i j y * h i j y) := fun i j => by
    rw [hG.variation_symm ht hh hy j i, ginv, Matrix.inv_def, Matrix.smul_apply,
      Ring.inverse_eq_inv', smul_eq_mul]
    field_simp
  simp only [e, ← Finset.mul_sum, volDensity]
  field_simp
  rw [Real.sq_sqrt hpos.le]
  ring

end IsMetricFamilyOn

end Coord

end Riemannian
