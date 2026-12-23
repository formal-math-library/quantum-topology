/-
On the manifold the torus system is the Ricci–DeTurck equation.
-/
import Canon.Lemmas.RicciFlow.Ambient.Coefficients

/-!
# The torus system on the manifold

* `Riemannian.Ambient.operator_form_sub_eq`: two matrix fields with the same one-jet at a point
  have DeTurck operators that differ by the forms of `g^pq` times the difference of their second
  derivatives.
* `Riemannian.Ambient.formAt_rhs_eq_operator`: where the weight is one, the form of the right
  hand side of the system on the torus is the DeTurck operator.
-/

open scoped Manifold ContDiff Topology
open Set Filter

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian

namespace Ambient

open Coord

variable {n d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] (A : Ambient n d M)
  {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)}

/-- Two products with a common factor, whose other factors have the same one-jet, differ in their
second derivatives by the common factor times the difference of the second derivatives. -/
theorem pd_pd_mul_sub {U : Set (Space n)} (hU : IsOpen U) {f₁ f₂ φ : Space n → ℝ}
    (h₁ : ContDiffOn ℝ ∞ f₁ U) (h₂ : ContDiffOn ℝ ∞ f₂ U) (hφ : ContDiffOn ℝ ∞ φ U) (hy : y ∈ U)
    (h0 : f₁ y = f₂ y) (hd : ∀ q, pd q f₁ y = pd q f₂ y) (p q : Fin n) :
    pd p (pd q fun z => f₁ z * φ z) y - pd p (pd q fun z => f₂ z * φ z) y =
      φ y * (pd p (pd q f₁) y - pd p (pd q f₂) y) := by
  have key : ∀ f : Space n → ℝ, ContDiffOn ℝ ∞ f U → pd p (pd q fun z => f z * φ z) y =
      pd p (pd q f) y * φ y + pd q f y * pd p φ y +
        (pd p f y * pd q φ y + f y * pd p (pd q φ) y) := fun f hf => by
    have d : ∀ {k : Space n → ℝ}, ContDiffOn ℝ ∞ k U → DifferentiableAt ℝ k y :=
      fun hk => differentiableAt_of_contDiffOn hU hk hy
    rw [pd_congr (h := fun z => pd q f z * φ z + f z * pd q φ z)
      ((hU.eventually_mem hy).mono fun z hz => pd_mul (differentiableAt_of_contDiffOn hU hf hz)
        (differentiableAt_of_contDiffOn hU hφ hz) q)]
    rw [pd_add ((d (contDiffOn_pd hU hf q)).fun_mul (d hφ))
      ((d hf).fun_mul (d (contDiffOn_pd hU hφ q))), pd_mul (d (contDiffOn_pd hU hf q)) (d hφ),
      pd_mul (d hf) (d (contDiffOn_pd hU hφ q))]
  rw [key f₁ h₁, key f₂ h₂, h0, hd p, hd q]
  ring

/-- The form of a sum of matrices. -/
theorem formAt_add (U V : Fin d → Fin d → ℝ)
    (D : EuclideanSpace ℝ (Fin n) →L[ℝ] Fin d → ℝ) (v w : EuclideanSpace ℝ (Fin n)) :
    formAt (fun a b => U a b + V a b) D v w = formAt U D v w + formAt V D v w := by
  simp only [formAt_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- The form of a difference of matrices. -/
theorem formAt_sub (U V : Fin d → Fin d → ℝ)
    (D : EuclideanSpace ℝ (Fin n) →L[ℝ] Fin d → ℝ) (v w : EuclideanSpace ℝ (Fin n)) :
    formAt (fun a b => U a b - V a b) D v w = formAt U D v w - formAt V D v w := by
  simp only [formAt_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- A form is given by its components. -/
theorem formAt_eq_sum (U : Fin d → Fin d → ℝ)
    (D : EuclideanSpace ℝ (Fin n) →L[ℝ] Fin d → ℝ) (v w : EuclideanSpace ℝ (Fin n)) :
    formAt U D v w = ∑ i, ∑ j, v i * w j * formAt U D (vec i) (vec j) := by
  conv_lhs => rw [← sum_smul_vec v, ← sum_smul_vec w]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The partial derivative of a component of a field of matrices. -/
theorem pd_component {u : Space n → Fin d → Fin d → ℝ} (hu : DifferentiableAt ℝ u y)
    (q : Fin n) (a b : Fin d) : pd q (fun z => u z a b) y = fderiv ℝ u y (vec q) a b := by
  have h := ((ContinuousLinearMap.proj (R := ℝ) b).hasFDerivAt.comp y
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => Fin d → ℝ) a).hasFDerivAt.comp y
      hu.hasFDerivAt)).fderiv
  exact congrArg (fun L : Space n →L[ℝ] ℝ => L (vec q)) h

/-- **The principal part of the DeTurck operator on fields of matrices.** -/
theorem operator_form_sub_eq (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M)
    {U : Set (Space n)} (hUo : IsOpen U) (hUe : U ⊆ e.target)
    {u₁ u₂ : Space n → Fin d → Fin d → ℝ} (h₁ : ContDiffOn ℝ ∞ u₁ U) (h₂ : ContDiffOn ℝ ∞ u₂ U)
    (hp₁ : ∀ z ∈ U, IsPosForm (u₁ z)) (hp₂ : ∀ z ∈ U, IsPosForm (u₂ z)) (hy : y ∈ U)
    (h0 : u₁ y = u₂ y) (hd : fderiv ℝ u₁ y = fderiv ℝ u₂ y) (v w : Space n) :
    DeTurck.operator (A.form e u₁) (A.form e fun _ => unitMat) y v w -
      DeTurck.operator (A.form e u₂) (A.form e fun _ => unitMat) y v w =
      formAt (fun a b => ∑ p, ∑ q, ginv (A.form e u₁) p q y *
        (pd p (pd q fun z => u₁ z a b) y - pd p (pd q fun z => u₂ z a b) y))
        (fderiv ℝ (A.coord e) y) v w := by
  set B := A.form e fun _ => unitMat (d := d)
  have hG₁ := A.isMetricOn_form he hUo hUe h₁ hp₁
  have hG₂ := A.isMetricOn_form he hUo hUe h₂ hp₂
  have hB : IsMetricOn B U :=
    A.isMetricOn_form he hUo hUe contDiffOn_const fun _ _ => isPosForm_unitMat
  have hD : ContDiffOn ℝ ∞ (fun z => fderiv ℝ (A.coord e) z) U :=
    ((A.contDiffOn_coord he).fderiv_of_isOpen e.open_target (m := ∞) (by simp)).mono hUe
  have dz : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Space n → F},
      ContDiffOn ℝ ∞ f U → DifferentiableAt ℝ f y :=
    fun hf => (hf.contDiffAt (hUo.mem_nhds hy)).differentiableAt (by simp)
  have hjet : A.form e u₁ y = A.form e u₂ y ∧
      fderiv ℝ (A.form e u₁) y = fderiv ℝ (A.form e u₂) y := by
    refine ⟨by simp only [form, h0], ?_⟩
    set Φ : (Fin d → Fin d → ℝ) × (Space n →L[ℝ] Fin d → ℝ) → Space n →L[ℝ] Space n →L[ℝ] ℝ :=
      fun p => formAt p.1 p.2
    have hΦ : ∀ p, HasFDerivAt Φ (fderiv ℝ Φ p) p := fun p =>
      ((contDiff_formAt (n := n) (d := d)).differentiable (by simp)).differentiableAt.hasFDerivAt
    have key : ∀ u : Space n → Fin d → Fin d → ℝ, ContDiffOn ℝ ∞ u U → fderiv ℝ (A.form e u) y =
        (fderiv ℝ Φ (u y, fderiv ℝ (A.coord e) y)).comp
          ((fderiv ℝ u y).prod (fderiv ℝ (fun z => fderiv ℝ (A.coord e) z) y)) := fun u hu =>
      ((hΦ _).comp y ((dz hu).hasFDerivAt.prodMk (dz hD).hasFDerivAt)).fderiv
    rw [key u₁ h₁, key u₂ h₂, h0, hd]
  have hφ : ∀ (i j : Fin n) (a b : Fin d), ContDiffOn ℝ ∞ (fun z => (fderiv ℝ (A.coord e) z (vec i) a)
      * (fderiv ℝ (A.coord e) z (vec j) b)) U := fun i j a b =>
    (contDiffOn_pi.1 (hD.clm_apply contDiffOn_const) a).mul
      (contDiffOn_pi.1 (hD.clm_apply contDiffOn_const) b)
  have hu : ∀ u : Space n → Fin d → Fin d → ℝ, ContDiffOn ℝ ∞ u U → ∀ a b : Fin d,
      ContDiffOn ℝ ∞ (fun z => ((u z a b : ℝ) + u z b a) / 2) U := fun u hu a b =>
    ((contDiffOn_pi.1 (contDiffOn_pi.1 hu a) b).add
      (contDiffOn_pi.1 (contDiffOn_pi.1 hu b) a)).div_const 2
  have hpd : ∀ (a b : Fin d) q, pd q (fun z => u₁ z a b) y = pd q (fun z => u₂ z a b) y :=
    fun a b q => by rw [pd_component (dz h₁), pd_component (dz h₂), hd]
  have hsym : ∀ u : Space n → Fin d → Fin d → ℝ, ContDiffOn ℝ ∞ u U → ∀ (a b : Fin d) q,
      pd q (fun z => ((u z a b : ℝ) + u z b a) / 2) y =
        (pd q (fun z => u z a b) y + pd q (fun z => u z b a) y) / 2 := fun u hu a b q => by
    have hab := dz (contDiffOn_pi.1 (contDiffOn_pi.1 hu a) b)
    have hba := dz (contDiffOn_pi.1 (contDiffOn_pi.1 hu b) a)
    simp only [div_eq_inv_mul]
    rw [pd_const_mul (hab.fun_add hba), pd_add hab hba]
  have hsym2 : ∀ u : Space n → Fin d → Fin d → ℝ, ContDiffOn ℝ ∞ u U → ∀ (a b : Fin d) p q,
      pd p (pd q fun z => ((u z a b : ℝ) + u z b a) / 2) y =
        (pd p (pd q fun z => u z a b) y + pd p (pd q fun z => u z b a) y) / 2 := by
    intro u hu a b p q
    have hab := contDiffOn_pi.1 (contDiffOn_pi.1 hu a) b
    have hba := contDiffOn_pi.1 (contDiffOn_pi.1 hu b) a
    have d' := fun {k : Space n → ℝ} (hk : ContDiffOn ℝ ∞ k U) {z} (hz : z ∈ U) =>
      differentiableAt_of_contDiffOn hUo hk hz
    rw [pd_congr (h := fun z => (2⁻¹ : ℝ) *
        (pd q (fun w => u w a b) z + pd q (fun w => u w b a) z))
      ((hUo.eventually_mem hy).mono fun z hz => by
        simp only [div_eq_inv_mul]
        rw [pd_const_mul ((d' hab hz).fun_add (d' hba hz)), pd_add (d' hab hz) (d' hba hz)])]
    rw [pd_const_mul ((d' (contDiffOn_pd hUo hab q) hy).fun_add
      (d' (contDiffOn_pd hUo hba q) hy)), pd_add (d' (contDiffOn_pd hUo hab q) hy)
      (d' (contDiffOn_pd hUo hba q) hy)]
    ring
  have hhess : ∀ p q i j, DeTurck.hessGram (A.form e u₁) y p q i j -
      DeTurck.hessGram (A.form e u₂) y p q i j =
      formAt (fun a b => pd p (pd q fun z => u₁ z a b) y - pd p (pd q fun z => u₂ z a b) y)
        (fderiv ℝ (A.coord e) y) (vec i) (vec j) := by
    intro p q i j
    have key : ∀ u : Space n → Fin d → Fin d → ℝ, ContDiffOn ℝ ∞ u U → DeTurck.hessGram (A.form e u) y p q i j =
        ∑ a, ∑ b, pd p (pd q fun z => ((u z a b : ℝ) + u z b a) / 2 *
          ((fderiv ℝ (A.coord e) z (vec i) a) * (fderiv ℝ (A.coord e) z (vec j) b))) y :=
      fun u hu' => by
      have hc := fun a b => (hu u hu' a b).mul (hφ i j a b)
      have d' := fun {k : Space n → ℝ} (hk : ContDiffOn ℝ ∞ k U) {z} (hz : z ∈ U) =>
        differentiableAt_of_contDiffOn hUo hk hz
      simp only [DeTurck.hessGram, gram, Matrix.of_apply, form, formAt_apply]
      rw [pd_congr (h := fun z => ∑ a, ∑ b, pd q (fun w => ((u w a b : ℝ) + u w b a) / 2 *
          ((fderiv ℝ (A.coord e) w (vec i) a) * (fderiv ℝ (A.coord e) w (vec j) b))) z)
        ((hUo.eventually_mem hy).mono fun z hz => by
          rw [pd_sum _ fun a _ => DifferentiableAt.fun_sum fun b _ => d' (hc a b) hz]
          exact Finset.sum_congr rfl fun a _ => pd_sum _ (fun b _ => d' (hc a b) hz) q)]
      rw [pd_sum _ fun a _ => DifferentiableAt.fun_sum fun b _ =>
        d' (contDiffOn_pd hUo (hc a b) q) hy]
      exact Finset.sum_congr rfl fun a _ =>
        pd_sum _ (fun b _ => d' (contDiffOn_pd hUo (hc a b) q) hy) p
    rw [key u₁ h₁, key u₂ h₂, formAt_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [pd_pd_mul_sub hUo (hu u₁ h₁ a b) (hu u₂ h₂ a b) (hφ i j a b) hy (by rw [h0])
      (fun q => by rw [hsym u₁ h₁, hsym u₂ h₂, hpd a b, hpd b a]) p q, hsym2 u₁ h₁, hsym2 u₂ h₂]
    ring
  rw [DeTurck.operator_eq_sum hG₁ hy, DeTurck.operator_eq_sum hG₂ hy, formAt_eq_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_sub, DeTurck.operator_sub_eq hG₁ hG₂ hB hy hjet.1 hjet.2]
  simp only [hhess, formAt_apply]
  congr 1
  calc _ = ∑ p, ∑ q, ∑ a, ∑ b, ginv (A.form e u₁) p q y *
        ((pd p (pd q fun z => u₁ z a b) y - pd p (pd q fun z => u₂ z a b) y +
          (pd p (pd q fun z => u₁ z b a) y - pd p (pd q fun z => u₂ z b a) y)) / 2 *
          (fderiv ℝ (A.coord e) y (vec i) a * fderiv ℝ (A.coord e) y (vec j) b)) := by
        simp only [Finset.mul_sum]
    _ = ∑ a, ∑ b, ∑ p, ∑ q, ginv (A.form e u₁) p q y *
        ((pd p (pd q fun z => u₁ z a b) y - pd p (pd q fun z => u₂ z a b) y +
          (pd p (pd q fun z => u₁ z b a) y - pd p (pd q fun z => u₂ z b a) y)) / 2 *
          (fderiv ℝ (A.coord e) y (vec i) a * fderiv ℝ (A.coord e) y (vec j) b)) := by
        rw [Finset.sum_congr rfl fun p _ => Finset.sum_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_congr rfl fun p _ => Finset.sum_comm, Finset.sum_comm]
    _ = _ := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp only [← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_mul]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

/-! ### The right hand side on the manifold -/

variable {V : (Fin d → ℝ) → ℝ}

/-- A derivative along a field at a point of the manifold, in a chart. -/
theorem alongField_coord (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) (hy : y ∈ e.target)
    (hV : ContDiff ℝ ∞ V) (c : Fin d) :
    Parabolic.alongField (A.projField c) V (A.coord e y) =
      fderiv ℝ (V ∘ A.coord e) y (A.lift e y c) := by
  rw [Parabolic.alongField, A.projField_coord he hy, fderiv_comp y
    (hV.differentiable (by simp)).differentiableAt
    (((A.contDiffOn_coord he).contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp))]
  rfl

/-- A second derivative along fields at a point of the manifold, in a chart. -/
theorem alongFields_coord (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) (hy : y ∈ e.target)
    (hV : ContDiff ℝ ∞ V) (c c' : Fin d) :
    Parabolic.alongFields (A.projField c) (A.projField c') V (A.coord e y) =
      ∑ k, ∑ l, A.lift e y c k * (pd k (fun z => A.lift e z c' l) y * pd l (V ∘ A.coord e) y +
        A.lift e y c' l * pd k (pd l (V ∘ A.coord e)) y) := by
  have h1 : ContDiff ℝ ∞ (Parabolic.alongField (A.projField c') V) :=
    (hV.fderiv_right (m := ∞) (by simp)).clm_apply (A.contDiff_projField c')
  have hev : Parabolic.alongField (A.projField c') V ∘ A.coord e =ᶠ[𝓝 y]
      fun z => ∑ l, A.lift e z c' l * pd l (V ∘ A.coord e) z :=
    (e.open_target.eventually_mem hy).mono fun z hz => by
      show Parabolic.alongField (A.projField c') V (A.coord e z) = _
      rw [A.alongField_coord he hz hV, fderiv_apply_eq_sum (V ∘ A.coord e)]
  have hR : ∀ l, DifferentiableAt ℝ (fun z => A.lift e z c' l) y := fun l =>
    differentiableAt_of_contDiffOn e.open_target
      (contDiffOn_euclidean.1 (A.contDiffOn_lift he c') l) hy
  have hP : ∀ l, DifferentiableAt ℝ (pd l (V ∘ A.coord e)) y := fun l =>
    differentiableAt_of_contDiffOn e.open_target
      (contDiffOn_pd e.open_target (hV.comp_contDiffOn (A.contDiffOn_coord he)) l) hy
  rw [Parabolic.alongFields, A.alongField_coord he hy h1,
    fderiv_apply_eq_sum (Parabolic.alongField (A.projField c') V ∘ A.coord e)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pd_congr hev, pd_sum _ fun l _ => (hR l).fun_mul (hP l), Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [pd_mul (hR l) (hP l)]

/-- A bilinear form is the sum of its values on the lifts, weighted by the coordinates of the
images of the two vectors. -/
theorem sum_lift_eq (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) (hy : y ∈ e.target)
    {Φ : Space n → Space n → ℝ}
    (hΦ : ∀ v w, Φ v w = ∑ i, ∑ j, v i * w j * Φ (vec i) (vec j)) (v w : Space n) :
    ∑ a, ∑ b, Φ (A.lift e y a) (A.lift e y b) *
      (fderiv ℝ (A.coord e) y v a * fderiv ℝ (A.coord e) y w b) = Φ v w := by
  set D := fderiv ℝ (A.coord e) y with hD
  have e1 : ∀ (v : Space n) i, ∑ a, D v a * A.lift e y a i = v i := fun v i => by
    have h := congrArg (fun x : Space n => x i) (A.sum_smul_lift he hy v)
    simpa [hD] using h
  calc _ = ∑ a, ∑ b, ∑ i, ∑ j, (D v a * A.lift e y a i) * (D w b * A.lift e y b j) *
        Φ (vec i) (vec j) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [hΦ (A.lift e y a) (A.lift e y b)]
        simp only [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i, ∑ j, ∑ a, ∑ b, (D v a * A.lift e y a i) * (D w b * A.lift e y b j) *
        Φ (vec i) (vec j) := by
        rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
    _ = Φ v w := by simp only [← Finset.sum_mul, ← Finset.mul_sum, e1, ← hΦ]

/-- The lower order term at a point of the manifold, in any chart. -/
theorem lowerTerm_coord {θ : (Fin d → Fin d → ℝ) → ℝ}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) (hy : y ∈ e.target) {U : Fin d → Fin d → ℝ}
    (h1 : θ U = 1) (hU : IsPosForm U) (p : Fin d → Fin d → Fin d → ℝ) (a b : Fin d) :
    A.lowerTerm θ (A.coord e y) U p a b = A.remainder θ e y U p a b := by
  set x := e.symm y with hx
  have hzc : A.emb x ∈ Parabolic.openCube d := A.nhd_subset (A.emb_mem x)
  have hc := (chartAt (EuclideanSpace ℝ (Fin n)) x).left_inv (mem_chart_source _ x)
  rw [lowerTerm, show A.coord e y = A.emb x from rfl, Parabolic.periodize_of_mem_openCube hzc,
    A.cutoff_emb, A.retr_emb, h1, one_mul, one_mul,
    A.remainder_transition θ (chart_mem_atlas _ x) he
      ((chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x))
      (by rw [hc]; exact e.map_target hy) hU, hc, hx, e.right_inv hy]

/-- The principal parts on two functions with the same derivatives along the manifold at a point
differ by the inverse metric times the second derivatives. -/
theorem sum_principal_alongFields_sub {θ : (Fin d → Fin d → ℝ) → ℝ} (hθ : IsWeight θ)
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) (hy : y ∈ e.target)
    {u : Space n → Fin d → Fin d → ℝ} (h1 : θ (u y) = 1)
    {f₁ f₂ : (Fin d → ℝ) → ℝ} (hf₁ : ContDiff ℝ ∞ f₁) (hf₂ : ContDiff ℝ ∞ f₂)
    (hpd : ∀ l, pd l (f₁ ∘ A.coord e) y = pd l (f₂ ∘ A.coord e) y) :
    ∑ c, ∑ c', A.principal θ (A.coord e y) (u y) c c' *
        (Parabolic.alongFields (A.projField c) (A.projField c') f₁ (A.coord e y) -
          Parabolic.alongFields (A.projField c) (A.projField c') f₂ (A.coord e y)) =
      ∑ k, ∑ l, ginv (A.form e u) k l y *
        (pd k (pd l (f₁ ∘ A.coord e)) y - pd k (pd l (f₂ ∘ A.coord e)) y) := by
  simp only [← A.sum_principal_lift hθ he hy h1, Finset.sum_mul]
  calc _ = ∑ c, ∑ c', ∑ k, ∑ l, A.principal θ (A.coord e y) (u y) c c' *
        (A.lift e y c k * A.lift e y c' l) *
        (pd k (pd l (f₁ ∘ A.coord e)) y - pd k (pd l (f₂ ∘ A.coord e)) y) := by
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
        rw [A.alongFields_coord he hy hf₁, A.alongFields_coord he hy hf₂,
          ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hpd l]
        ring
    _ = _ := by
        rw [Finset.sum_congr rfl fun c _ => Finset.sum_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_congr rfl fun c _ => Finset.sum_comm, Finset.sum_comm]

omit [IsManifold (𝓡 n) ∞ M] in
/-- The right hand side at a point, as a matrix. -/
theorem toMat_rhs (θ : (Fin d → Fin d → ℝ) → ℝ) (t : ℝ)
    (W : Fin (d * d) → (Fin d → ℝ) → ℝ) (z : Fin d → ℝ) :
    (toMat fun i => (A.deTurckSystem θ).rhs t W i z) = fun a b =>
      (∑ c, ∑ c', A.principal θ z (toMat fun i => W i z) c c' *
        Parabolic.alongFields (A.projField c) (A.projField c') (W (finProdFinEquiv (a, b))) z) +
      A.lowerTerm θ z (toMat fun i => W i z)
        (fun c => toMat fun i => Parabolic.alongField (A.projField c) (W i) z) a b := by
  funext a b
  simp only [toMat, Parabolic.QuasilinearSystem.rhs, deTurckSystem, Equiv.symm_apply_apply]

/-- **On the manifold the system is the DeTurck equation.** -/
theorem formAt_rhs_eq_operator {θ : (Fin d → Fin d → ℝ) → ℝ} (hθ : IsWeight θ)
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) (hy : y ∈ e.target)
    {W : Fin (d * d) → (Fin d → ℝ) → ℝ} (hW : ∀ i, ContDiff ℝ ∞ (W i)) (t : ℝ)
    (h1 : θ (toMat fun i => W i (A.coord e y)) = 1) (v w : EuclideanSpace ℝ (Fin n)) :
    formAt (toMat fun i => (A.deTurckSystem θ).rhs t W i (A.coord e y))
        (fderiv ℝ (A.coord e) y) v w =
      DeTurck.operator (A.form e fun z => toMat fun i => W i (A.coord e z))
        (A.form e fun _ => unitMat) y v w := by
  rw [A.toMat_rhs]
  set U : Fin d → Fin d → ℝ := toMat fun i => W i (A.coord e y) with hU
  set p : Fin d → Fin d → Fin d → ℝ := fun c =>
    toMat fun i => Parabolic.alongField (A.projField c) (W i) (A.coord e y) with hp
  set u₁ : Space n → Fin d → Fin d → ℝ := fun z => toMat fun i => W i (A.coord e z) with hu₁
  set u₂ : Space n → Fin d → Fin d → ℝ :=
    fun z => testField (A.coord e y) U p (A.coord e z) with hu₂
  have hUp : IsPosForm U := hθ.isPosForm U (subset_tsupport θ (h1.trans_ne one_ne_zero))
  have hc₁ : ContDiffOn ℝ ∞ u₁ e.target := contDiff_toMat.comp_contDiffOn
    (f := fun z i => W i (A.coord e z))
    (contDiffOn_pi.2 fun i => (hW i).comp_contDiffOn (A.contDiffOn_coord he))
  have hc₂ : ContDiffOn ℝ ∞ u₂ e.target :=
    contDiff_testField contDiffOn_const (A.contDiffOn_coord he) contDiffOn_const contDiffOn_const
  have hu0 : u₁ y = u₂ y := (testField_self (A.coord e y) U p).symm
  set O := (e.target ∩ u₁ ⁻¹' {V | IsPosForm V}) ∩ (e.target ∩ u₂ ⁻¹' {V | IsPosForm V}) with hO
  have hOo : IsOpen O :=
    (hc₁.continuousOn.isOpen_inter_preimage e.open_target isOpen_isPosForm).inter
      (hc₂.continuousOn.isOpen_inter_preimage e.open_target isOpen_isPosForm)
  have hOe : O ⊆ e.target := fun z hz => hz.1.1
  have hyO : y ∈ O := ⟨⟨hy, hUp⟩, hy, show IsPosForm (u₂ y) from hu0 ▸ hUp⟩
  have dd : ∀ {u : Space n → Fin d → Fin d → ℝ}, ContDiffOn ℝ ∞ u e.target →
      DifferentiableAt ℝ u y := fun hu =>
    (hu.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp)
  have hdc : HasFDerivAt (A.coord e) (fderiv ℝ (A.coord e) y) y :=
    (((A.contDiffOn_coord he).contDiffAt (e.open_target.mem_nhds hy)).differentiableAt
      (by simp)).hasFDerivAt
  have hpd : ∀ a b l, pd l (fun z => u₁ z a b) y = pd l (fun z => u₂ z a b) y := fun a b l => by
    have h2 := ((hasFDerivAt_testField (A.coord e y) U p a b (A.coord e y)).comp y hdc).fderiv
    show fderiv ℝ (W (finProdFinEquiv (a, b)) ∘ A.coord e) y (vec l) =
      fderiv ℝ ((fun z => testField (A.coord e y) U p z a b) ∘ A.coord e) y (vec l)
    rw [h2]
    conv_lhs => rw [← A.sum_smul_lift he hy (vec l)]
    simp only [map_sum, map_smul, smul_eq_mul, ← A.alongField_coord he hy (hW _)]
    simp [hp, toMat, mul_comm]
  have hd : fderiv ℝ u₁ y = fderiv ℝ u₂ y := by
    refine ContinuousLinearMap.ext fun x => ?_
    rw [← sum_smul_vec x]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun l _ => congrArg _ (funext fun a => funext fun b => ?_)
    rw [← pd_component (dd hc₁), ← pd_component (dd hc₂), hpd]
  have hkey := A.operator_form_sub_eq he hOo hOe (hc₁.mono hOe) (hc₂.mono hOe)
    (fun z hz => hz.1.2) (fun z hz => hz.2.2) hyO hu0 hd v w
  have hG₂ : IsMetricOn (A.form e u₂) O :=
    A.isMetricOn_form he hOo hOe (hc₂.mono hOe) fun z hz => hz.2.2
  set D := fderiv ℝ (A.coord e) y with hD
  set Φ := fun v w : Space n => DeTurck.operator (A.form e u₂) (A.form e fun _ => unitMat) y v w -
    formAt (A.secondPart θ (A.coord e y) U p) D v w with hΦ
  have hΦl : ∀ v w, Φ v w = ∑ i, ∑ j, v i * w j * Φ (vec i) (vec j) := fun v w => by
    simp only [hΦ, mul_sub, Finset.sum_sub_distrib]
    rw [← DeTurck.operator_eq_sum hG₂ hyO v w, ← formAt_eq_sum]
  have hΦs : ∀ v w, Φ v w = Φ w v := fun v w => by
    simp only [hΦ]
    rw [DeTurck.operator_symm hG₂ hyO v w, formAt_symm _ D v w]
  have hLow : formAt (A.lowerTerm θ (A.coord e y) U p) D v w = Φ v w := by
    rw [formAt_apply, ← A.sum_lift_eq he hy hΦl v w]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    congr 1
    rw [A.lowerTerm_coord he hy h1 hUp, A.lowerTerm_coord he hy h1 hUp]
    show (Φ (A.lift e y a) (A.lift e y b) + Φ (A.lift e y b) (A.lift e y a)) / 2 = _
    rw [hΦs (A.lift e y b)]
    ring
  have hdiff : (fun a b => (∑ c, ∑ c', A.principal θ (A.coord e y) U c c' *
        Parabolic.alongFields (A.projField c) (A.projField c') (W (finProdFinEquiv (a, b)))
          (A.coord e y)) - A.secondPart θ (A.coord e y) U p a b) = fun a b => ∑ k, ∑ l,
      ginv (A.form e u₁) k l y *
        (pd k (pd l fun z => u₁ z a b) y - pd k (pd l fun z => u₂ z a b) y) := by
    funext a b
    have hV₂ : ContDiff ℝ ∞ (fun z => testField (A.coord e y) U p z a b) := by
      unfold testField
      fun_prop
    have h := A.sum_principal_alongFields_sub hθ he hy (u := u₁) h1 (hW (finProdFinEquiv (a, b)))
      hV₂ fun l => hpd a b l
    simp only [secondPart, ← Finset.sum_sub_distrib, ← mul_sub]
    exact h
  rw [← hdiff, formAt_sub] at hkey
  rw [formAt_add, show formAt (fun a b => A.lowerTerm θ (A.coord e y) U p a b) D v w = Φ v w from
    hLow]
  simp only [hΦ]
  linarith

end Ambient

end Riemannian
