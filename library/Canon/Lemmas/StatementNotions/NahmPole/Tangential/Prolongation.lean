/-
The system satisfied by a solution and its derivatives along the boundary.
-/
import Canon.Lemmas.Analysis.NahmPole.CollarEstimate
import Canon.Lemmas.StatementNotions.NahmPole.Tangential.Bounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Prolongation of a system at a pole along the boundary

A solution `u` of `P u + R u = 0`, with its derivatives along the boundary as further components,
solves a system of the same kind: the pole and the symbol act componentwise, and the derivatives
of `R` and of the symbol enter the remainder.  Thus estimates for first derivatives reach all of
them.

## Main definitions

* `NahmPole.RegularPole`: data of a system at a pole with a remainder, regular along the boundary.
* `NahmPole.prolongField`: a function with its derivatives along the boundary.
* `NahmPole.prolongRemainder`: the remainder of the prolonged system.

## Main results

* `NahmPole.RegularPole.prolong`: the prolonged data.
* `NahmPole.RegularPole.prolong_eq_zero`: the prolonged equation.
-/

open Filter Topology Set
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace NahmPole

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {ι κ : Type*} [Fintype κ]

/-- The inclusion of a component. -/
def embedComponent [DecidableEq κ] (o : κ) : F →L[ℝ] PiLp 2 (fun _ : κ => F) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : κ => F).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.single ℝ (fun _ : κ => F) o

/-- An operator from the component `o'` to the component `o`. -/
def componentSlot [DecidableEq κ] (o o' : κ) :
    (F →L[ℝ] F) →L[ℝ] PiLp 2 (fun _ : κ => F) →L[ℝ] PiLp 2 (fun _ : κ => F) :=
  (ContinuousLinearMap.compL ℝ _ F _ (embedComponent o)).comp
    ((ContinuousLinearMap.compL ℝ _ F F).flip (PiLp.proj 2 (fun _ : κ => F) o'))

/-- An operator applied to every component. -/
def componentwise [DecidableEq κ] :
    (F →L[ℝ] F) →L[ℝ] PiLp 2 (fun _ : κ => F) →L[ℝ] PiLp 2 (fun _ : κ => F) :=
  ∑ o, componentSlot o o

omit [Fintype κ] in
/-- The components of an included vector. -/
theorem embedComponent_apply [DecidableEq κ] (o o'' : κ) (p : F) :
    embedComponent o p o'' = if o'' = o then p else 0 := by
  simp [embedComponent]

/-- The components of the image of an operator between two components. -/
theorem componentSlot_apply [DecidableEq κ] (o o' o'' : κ) (T : F →L[ℝ] F)
    (U : PiLp 2 fun _ : κ => F) :
    componentSlot o o' T U o'' = if o'' = o then T (U o') else 0 := by
  simp [componentSlot, embedComponent_apply]

/-- The components of an operator applied componentwise. -/
theorem componentwise_apply [DecidableEq κ] (T : F →L[ℝ] F) (U : PiLp 2 fun _ : κ => F) (o : κ) :
    componentwise T U o = T (U o) := by
  simp [componentwise, componentSlot_apply]

variable [Fintype ι] [DecidableEq ι] {t : E →L[ℝ] ℝ} {e : E} {v : ι → E} {A : F →L[ℝ] F}
  {a : ι → E → F →L[ℝ] F} {G : ι → ι → E → ℝ} {m c ε : ℝ} {W : Set E} {R : E → F →L[ℝ] F}

/-- A system with a simple pole and a remainder on an open set, regular along the boundary: the
data of the pole with uniformly positive form, and a symbol and a remainder whose derivatives
along the boundary are all `O(t ^ (ε - 1))`. -/
structure RegularPole (t : E →L[ℝ] ℝ) (e : E) (v : ι → E) (A : F →L[ℝ] F)
    (a : ι → E → F →L[ℝ] F) (G : ι → ι → E → ℝ) (m c ε : ℝ) (W : Set E)
    (R : E → F →L[ℝ] F) : Prop where
  data : PoleData t e v A a G m
  pos_gap : 0 ≤ m
  isOpen : IsOpen W
  pos_form : 0 < c
  form : ∀ x ∈ W, ∀ p : ι → F, c * ∑ i, ‖p i‖ ^ 2 ≤ ∑ i, ∑ j, G i j x * ⟪p i, p j⟫
  pos_exponent : 0 < ε
  symbol : ∀ i, IsPoleBound t v ε W (a i)
  remainder : IsPoleBound t v ε W R

/-- A function with its derivatives along the boundary as further components. -/
def prolongField (v : ι → E) (u : E → F) (x : E) : PiLp 2 fun _ : Option ι => F :=
  embedComponent none (u x) + ∑ j, embedComponent (some j) (fderiv ℝ u x (v j))

/-- The remainder of the prolonged system. -/
def prolongRemainder (v : ι → E) (a : ι → E → F →L[ℝ] F) (R : E → F →L[ℝ] F) (x : E) :
    PiLp 2 (fun _ : Option ι => F) →L[ℝ] PiLp 2 (fun _ : Option ι => F) :=
  componentwise (R x) + ∑ j, (componentSlot (some j) none (fderiv ℝ R x (v j)) +
    ∑ i, componentSlot (some j) (some i) (fderiv ℝ (a i) x (v j)))

/-- The components of the prolongation of a function. -/
theorem prolongField_apply (u : E → F) (x : E) (o : Option ι) :
    prolongField v u x o = o.elim (u x) fun j => fderiv ℝ u x (v j) := by
  cases o <;> simp [prolongField, embedComponent_apply]

/-- The prolongation of a smooth function is smooth. -/
theorem contDiffAt_prolongField {u : E → F} {x : E} (hu : ContDiffAt ℝ ∞ u x) :
    ContDiffAt ℝ ∞ (prolongField v u) x :=
  ((embedComponent (none : Option ι)).contDiff.contDiffAt.comp x hu).add
    (ContDiffAt.sum fun j _ => (embedComponent (some j)).contDiff.contDiffAt.comp x
      ((hu.fderiv_right le_rfl).clm_apply contDiffAt_const))

/-- The derivatives along two vectors commute. -/
theorem fderiv_fderiv_apply_comm {u : E → F} {x : E} (hu : ContDiffAt ℝ ∞ u x) (p q : E) :
    fderiv ℝ (fun y => fderiv ℝ u y p) x q = fderiv ℝ (fun y => fderiv ℝ u y q) x p := by
  have hd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := ∞) le_rfl).differentiableAt (by simp)
  rw [fderiv_clm_apply hd (differentiableAt_const p),
    fderiv_clm_apply hd (differentiableAt_const q)]
  simpa using
    (hu.isSymmSndFDerivAt (by simpa using WithTop.coe_le_coe.2 (le_top (a := (2 : ℕ∞))))).eq q p

namespace RegularPole

/-- The prolonged relations of the pole. -/
theorem prolongData (h : RegularPole t e v A a G m c ε W R) :
    PoleData t e v (componentwise A : PiLp 2 (fun _ : Option ι => F) →L[ℝ] _)
      (fun i x => componentwise (a i x)) G m where
  normal := h.data.normal
  tangential := h.data.tangential
  symm := fun p q => by simp [PiLp.inner_apply, componentwise_apply, h.data.symm]
  le_pole := fun p => by
    have hsq : (m * ‖p‖) ^ 2 ≤ ‖componentwise A p‖ ^ 2 := by
      rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_le_sum fun o _ => ?_
      rw [componentwise_apply, ← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg h.pos_gap (norm_nonneg _)) (h.data.le_pole _) 2
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq
  contDiff_symbol := fun i => contDiff_comp_op (componentwise (κ := Option ι) (F := F))
    (h.data.contDiff_symbol i)
  contDiff_form := h.data.contDiff_form
  skew := fun i x p q => by
    simp [PiLp.inner_apply, componentwise_apply, h.data.skew, Finset.sum_neg_distrib]
  anticomm := fun i x p => PiLp.ext fun o => by simp [componentwise_apply, h.data.anticomm]
  clifford := fun i j x p => PiLp.ext fun o => by
    simpa [componentwise_apply] using h.data.clifford i j x (p o)

/-- The prolonged data. -/
theorem prolong (h : RegularPole t e v A a G m c ε W R) :
    RegularPole t e v (componentwise A : PiLp 2 (fun _ : Option ι => F) →L[ℝ] _)
      (fun i x => componentwise (a i x)) G m c ε W (prolongRemainder v a R) where
  data := h.prolongData
  pos_gap := h.pos_gap
  isOpen := h.isOpen
  pos_form := h.pos_form
  form x hx p := by
    calc c * ∑ i, ‖p i‖ ^ 2 = ∑ o, c * ∑ i, ‖p i o‖ ^ 2 := by
          simp only [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
          exact Finset.sum_comm
      _ ≤ ∑ o, ∑ i, ∑ j, G i j x * ⟪p i o, p j o⟫ :=
          Finset.sum_le_sum fun o _ => h.form x hx fun i => p i o
      _ = _ := by
          simp only [PiLp.inner_apply, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  pos_exponent := h.pos_exponent
  symbol i := (h.symbol i).comp_op h.isOpen (componentwise (κ := Option ι) (F := F))
  remainder :=
    (h.remainder.comp_op h.isOpen (componentwise (κ := Option ι) (F := F))).add h.isOpen
      (IsPoleBound.sum h.isOpen _ fun j _ =>
        ((h.remainder.fderiv j).comp_op h.isOpen (componentSlot (some j) none)).add h.isOpen
          (IsPoleBound.sum h.isOpen _ fun i _ =>
            ((h.symbol i).fderiv j).comp_op h.isOpen (componentSlot (some j) (some i))))

/-- **The prolonged equation.** -/
theorem prolong_eq_zero (h : RegularPole t e v A a G m c ε W R) {u : E → F}
    (hu : ∀ x ∈ W, 0 < t x → ContDiffAt ℝ ∞ u x)
    (heq : ∀ x ∈ W, 0 < t x → poleSystem t e v A a u x + R x (u x) = 0) {x : E} (hx : x ∈ W)
    (hx' : 0 < t x) :
    poleSystem t e v (componentwise A) (fun i y => componentwise (a i y)) (prolongField v u) x +
      prolongRemainder v a R x (prolongField v u x) = 0 := by
  have hU : DifferentiableAt ℝ (prolongField v u) x :=
    (contDiffAt_prolongField (hu x hx hx')).differentiableAt (by simp)
  have hc : ∀ o z, fderiv ℝ (prolongField v u) x z o =
      fderiv ℝ (fun y => prolongField v u y o) x z := fun o z => by
    have hcomp : HasFDerivAt (fun y => prolongField v u y o)
        ((PiLp.proj 2 (fun _ : Option ι => F) o).comp (fderiv ℝ (prolongField v u) x)) x :=
      HasFDerivAt.comp (g := fun U : PiLp 2 (fun _ : Option ι => F) => U o) x
        (PiLp.proj 2 (fun _ : Option ι => F) o).hasFDerivAt hU.hasFDerivAt
    rw [hcomp.fderiv]
    rfl
  refine PiLp.ext fun o => ?_
  cases o with
  | none =>
    simpa [poleSystem, prolongRemainder, componentwise_apply, componentSlot_apply, hc,
      prolongField_apply] using heq x hx hx'
  | some j =>
    have hux := hu x hx hx'
    have hdu : ∀ z, DifferentiableAt ℝ (fun y => fderiv ℝ u y z) x := fun z =>
      ((hux.fderiv_right le_rfl).clm_apply contDiffAt_const).differentiableAt (n := ∞) (by simp)
    have hu1 := hux.differentiableAt (by simp)
    have hR1 := (h.remainder.1 x hx hx').differentiableAt (by simp)
    have hs : HasFDerivAt (fun y => (t y)⁻¹) ((-(t x ^ 2)⁻¹) • t) x :=
      (hasDerivAt_inv hx'.ne').comp_hasFDerivAt x t.hasFDerivAt
    have hD : HasFDerivAt (fun y => poleSystem t e v A a u y + R y (u y))
        ((fderiv ℝ (fun y => fderiv ℝ u y e) x +
          ((t x)⁻¹ • A.comp (fderiv ℝ u x) + ((-(t x ^ 2)⁻¹) • t).smulRight (A (u x))) +
          ∑ i, ((a i x).comp (fderiv ℝ (fun y => fderiv ℝ u y (v i)) x) +
            (fderiv ℝ (a i) x).flip (fderiv ℝ u x (v i)))) +
          ((R x).comp (fderiv ℝ u x) + (fderiv ℝ R x).flip (u x))) x :=
      (((hdu e).hasFDerivAt.add (hs.smul (A.hasFDerivAt.comp x hu1.hasFDerivAt))).add
        (HasFDerivAt.fun_sum fun i _ => (((h.data.contDiff_symbol i).differentiable one_ne_zero
          x).hasFDerivAt.clm_apply (hdu (v i)).hasFDerivAt))).add
        (hR1.hasFDerivAt.clm_apply hu1.hasFDerivAt)
    have h0 : fderiv ℝ (fun y => poleSystem t e v A a u y + R y (u y)) x = 0 := by
      have hev : (fun y => poleSystem t e v A a u y + R y (u y)) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [h.isOpen.mem_nhds hx,
          (isOpen_lt continuous_const t.continuous).mem_nhds hx'] with y hy hy'
        exact heq y hy hy'
      rw [hev.fderiv_eq]
      simp
    have key := congrArg (fun T => T (v j)) (hD.fderiv.symm.trans h0)
    simp [h.data.tangential, Finset.sum_add_distrib,
      fun p => fderiv_fderiv_apply_comm hux p (v j)] at key
    simp [poleSystem, prolongRemainder, componentwise_apply, componentSlot_apply, hc,
      prolongField_apply, Finset.sum_add_distrib]
    linear_combination (norm := abel) key

end RegularPole

end NahmPole
