/-
The transgression of the trace form along a segment of projections is a Chern–Simons form.
-/
import Canon.Lemmas.FurtherTheory.ChernSimons.SegmentForm
import Canon.Lemmas.Gauge.FamilyCurvature
import Canon.Lemmas.Gauge.HyperplaneFlat
import Canon.Lemmas.Gauge.TrivialUnitsBundle
import Canon.Lemmas.LinearAlgebra.AlternatizationPairs
import Canon.Lemmas.Manifold.Pontryagin.Transform
import Canon.Lemmas.Manifold.Pontryagin.UniversalForm

/-!
# The transgression of projections and the Chern–Simons form

`Manifold.transgression` is a three-form on the pairs of projections of a vector space `F`.  A
smooth family of projections with the kernels of `L : F → V` is `w ∘ L` for a smooth family of
sections `w` of `L`, and it induces the connection `L dw` on the trivial bundle with fibre `V`.
For two such families `w₀` and `w₁` the transgression, pulled back by the pair of projections, is
the official `LieGroup.chernSimonsForm` of the two connections for the trace form on `GL(V)`.  The
library uses `Manifold.transgression` in this case only.

## Main definitions

* `Published3.Links.Transgression.traceForm V`: the trace form on the Lie algebra of `GL(V)`.
* `Published3.Links.Transgression.connection L w`: the one-form `L dw`.

## Main results

* `Published3.Links.Transgression.transgression_eq_chernSimonsForm`: the agreement.
-/

open Module Set MeasureTheory Manifold
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Published3.Links.Transgression

section Algebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] (T : A →L[ℝ] ℝ)

/-- The form `(h₀, h₁, h₂, h₃) ↦ T (a h₀ h₁ a h₂ h₃)`. -/
def pairForm (a : A) : MultilinearMap ℝ (fun _ : Fin 4 => A) ℝ :=
  (T : A →ₗ[ℝ] ℝ).compMultilinearMap ((MultilinearMap.mkPiAlgebraFin ℝ 4 A).compLinearMap
    ![LinearMap.mulLeft ℝ a, LinearMap.mulRight ℝ a, LinearMap.id, LinearMap.id])

/-- The value of the form. -/
theorem pairForm_apply (a : A) (h : Fin 4 → A) :
    pairForm T a h = T (a * (h 0 * h 1) * (a * (h 2 * h 3))) := by
  simp [pairForm, List.ofFn_succ, mul_assoc]

/-- Exchanging two arguments of a multilinear form changes the sign of its alternation. -/
theorem alternatization_swap (m : MultilinearMap ℝ (fun _ : Fin 4 => A) ℝ) {i j : Fin 4}
    (hij : i ≠ j) (h : Fin 4 → A) :
    MultilinearMap.alternatization (m.domDomCongr (Equiv.swap i j)) h =
      -MultilinearMap.alternatization m h := by
  rw [MultilinearMap.alternatization_apply, MultilinearMap.alternatization_apply,
    ← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i j)) _ _ fun ρ => ?_
  rw [Equiv.coe_mulRight, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hij, mul_neg_one,
    Units.neg_smul, neg_neg]
  rfl

/-- The universal form on four vectors tangent to the idempotents, in terms of the commutators. -/
theorem idemForm_eq_commutator [FiniteDimensional ℝ A] (hT : ∀ x y, T (x * y) = T (y * x)) {a : A}
    (ha : a * a = a) {h : Fin 4 → A} (hh : ∀ i, a * h i + h i * a = h i) :
    idemForm T a h = 2 * (T (a * ⁅h 0, h 1⁆ * (a * ⁅h 2, h 3⁆)) -
      T (a * ⁅h 0, h 2⁆ * (a * ⁅h 1, h 3⁆)) + T (a * ⁅h 0, h 3⁆ * (a * ⁅h 1, h 2⁆))) := by
  have hc : ∀ i j, a * (h i * h j) = h i * h j * a := fun i j => by
    rw [← mul_assoc, mul_eq_mul_one_sub (hh i), mul_assoc, sub_mul, one_mul,
      mul_eq_mul_one_sub (hh j), mul_sub (h j), mul_one, sub_sub_cancel, mul_assoc]
  have h1 : idemForm T a h = MultilinearMap.alternatization (pairForm T a) h := by
    rw [idemForm_apply, MultilinearMap.alternatization_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul, MultilinearMap.domDomCongr_apply, pairForm_apply, hc,
      mul_assoc (h (σ 0) * h (σ 1)), ← mul_assoc a a, ha, ← mul_assoc, ← hc]
    simp only [mul_assoc]
  have hd : ∀ (m : MultilinearMap ℝ (fun _ : Fin 4 => A) ℝ) {i j : Fin 4}, i ≠ j →
      MultilinearMap.alternatization (m - m.domDomCongr (Equiv.swap i j)) h =
        2 * MultilinearMap.alternatization m h := fun m i j hij => by
    rw [map_sub, AlternatingMap.sub_apply, alternatization_swap m hij, sub_neg_eq_add, two_mul]
  set m := pairForm T a - (pairForm T a).domDomCongr (Equiv.swap 0 1)
  have e₁ : ∀ w : Fin 4 → A, m w = T (a * ⁅w 0, w 1⁆ * (a * (w 2 * w 3))) := fun w => by
    change pairForm T a w - pairForm T a (fun i => w (Equiv.swap 0 1 i)) = _
    rw [pairForm_apply, pairForm_apply, ← map_sub]
    refine congrArg T (Eq.trans ?_ (sub_mul _ _ _)).symm
    rw [← mul_sub]
    rfl
  have e₂ : ∀ w : Fin 4 → A, (m - m.domDomCongr (Equiv.swap 2 3)) w =
      T (a * ⁅w 0, w 1⁆ * (a * ⁅w 2, w 3⁆)) := fun w => by
    change m w - m (fun i => w (Equiv.swap 2 3 i)) = _
    rw [e₁, e₁, ← map_sub]
    refine congrArg T (Eq.trans ?_ (mul_sub _ _ _)).symm
    rw [← mul_sub]
    rfl
  have h2 := MultilinearMap.alternatization_bilinear_pairs (m - m.domDomCongr (Equiv.swap 2 3))
    (fun x y => a * ⁅x, y⁆) (fun x y => T (x * y))
    (fun x y => by rw [Ring.lie_def, Ring.lie_def, ← mul_neg, neg_sub]) hT
    (fun x y => by rw [neg_mul, map_neg]) e₂ h
  rw [hd _ (by decide), hd _ (by decide), ← h1] at h2
  linarith

end Algebra

section Point

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The trace of a product of two endomorphisms of `F` with values in the image of a section `w` of
`L` is the trace of the product of the endomorphisms of `V` which they induce. -/
theorem clmTrace_section (L : F →L[ℝ] V) (w : V →L[ℝ] F) (X Y : F →L[ℝ] F) :
    clmTrace F (w.comp L * X * (w.comp L * Y)) =
      clmTrace V ((L.comp (X.comp w)).comp (L.comp (Y.comp w))) :=
  LinearMap.trace_comp_comm' ((L.comp (X.comp (w.comp (L.comp Y))) : F →L[ℝ] V) : F →ₗ[ℝ] V)
    (w : V →ₗ[ℝ] F)

/-- The trace form of an idempotent `w L` on the difference `d L` and three tangent vectors. -/
theorem idemForm_section {L : F →L[ℝ] V} {w d : V →L[ℝ] F} (hw : ∀ x, L (w x) = x)
    (hd : ∀ x, L (d x) = 0) {l : Fin 3 → F →L[ℝ] V} {m e : Fin 3 → V →L[ℝ] F}
    (hm : ∀ i x, l i (w x) = -L (m i x)) (he : ∀ i x, l i (d x) = -L (e i x)) :
    idemForm (clmTrace F) (w.comp L)
      (Matrix.vecCons (d.comp L) fun i => (m i).comp L + w.comp (l i)) =
      2 * (clmTrace V ((L.comp (e 0)) * ((l 1).comp (m 2) - (l 2).comp (m 1) +
          ⁅L.comp (m 1), L.comp (m 2)⁆)) -
        clmTrace V ((L.comp (e 1)) * ((l 0).comp (m 2) - (l 2).comp (m 0) +
          ⁅L.comp (m 0), L.comp (m 2)⁆)) +
        clmTrace V ((L.comp (e 2)) * ((l 0).comp (m 1) - (l 1).comp (m 0) +
          ⁅L.comp (m 0), L.comp (m 1)⁆))) := by
  set h : Fin 3 → F →L[ℝ] F := fun i => (m i).comp L + w.comp (l i)
  have h1 : ∀ i, L.comp (⁅d.comp L, h i⁆.comp w) = L.comp (e i) := fun i => by
    ext x
    change L (d (L (m i (L (w x)) + w (l i (w x)))) - (m i (L (d (L (w x)))) +
      w (l i (d (L (w x)))))) = _
    simp [hw, hd, he]
  have h2 : ∀ i j, L.comp (⁅h i, h j⁆.comp w) = (l i).comp (m j) - (l j).comp (m i) +
      ⁅L.comp (m i), L.comp (m j)⁆ := fun i j => by
    ext x
    change L ((m i (L (m j (L (w x)) + w (l j (w x)))) + w (l i (m j (L (w x)) + w (l j (w x))))) -
      (m j (L (m i (L (w x)) + w (l i (w x)))) + w (l j (m i (L (w x)) + w (l i (w x)))))) =
      l i (m j x) - l j (m i x) + (L (m i (L (m j x))) - L (m j (L (m i x))))
    simp only [map_add, map_sub, hw, hm, map_neg, add_neg_cancel, map_zero]
    abel
  rw [idemForm_eq_commutator (clmTrace F) clmTrace_mul_comm
    (ContinuousLinearMap.ext fun x => congrArg w (hw (L x)))
    (Fin.cases (ContinuousLinearMap.ext fun x => ?_) fun i => ContinuousLinearMap.ext fun x => ?_),
    clmTrace_section, clmTrace_section, clmTrace_section]
  · change 2 * (clmTrace V ((L.comp (⁅d.comp L, h 0⁆.comp w)).comp (L.comp (⁅h 1, h 2⁆.comp w))) -
      clmTrace V ((L.comp (⁅d.comp L, h 1⁆.comp w)).comp (L.comp (⁅h 0, h 2⁆.comp w))) +
      clmTrace V ((L.comp (⁅d.comp L, h 2⁆.comp w)).comp (L.comp (⁅h 0, h 1⁆.comp w)))) = _
    rw [h1, h1, h1, h2, h2, h2]
    rfl
  · change w (L (d (L x))) + d (L (w (L x))) = d (L x)
    rw [hd, map_zero, zero_add, hw]
  · change w (L (m i (L x) + w (l i x))) + (m i (L (w (L x))) + w (l i (w (L x)))) =
      m i (L x) + w (l i x)
    simp only [map_add, hw, hm, map_neg]
    abel

/-- The curvature `dL dw + [L dw, L dw]` on two of three vectors, for the derivatives `l` and `m` of
`L` and `w` along them. -/
def curvature (L : F →L[ℝ] V) (l : Fin 3 → F →L[ℝ] V) (m : Fin 3 → V →L[ℝ] F) (i j : Fin 3) :
    V →L[ℝ] V :=
  (l i).comp (m j) - (l j).comp (m i) + ⁅L.comp (m i), L.comp (m j)⁆

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ F] in
/-- The curvature along a segment. -/
theorem curvature_segment (L : F →L[ℝ] V) (l : Fin 3 → F →L[ℝ] V) (m₀ m₁ : Fin 3 → V →L[ℝ] F)
    (s : ℝ) (i j : Fin 3) :
    curvature L l (fun i => m₀ i + s • (m₁ i - m₀ i)) i j =
      (1 - s) • curvature L l m₀ i j + s • curvature L l m₁ i j +
        (s ^ 2 - s) • ⁅L.comp (m₁ i - m₀ i), L.comp (m₁ j - m₀ j)⁆ := by
  simp only [curvature, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.comp_sub, Ring.lie_def, mul_add, add_mul, mul_sub, sub_mul,
    smul_mul_assoc, mul_smul_comm]
  module

/-- The trace `tr (a ∧ R)` on three vectors. -/
def wedgeTrace (a : Fin 3 → V →L[ℝ] V) (R : Fin 3 → Fin 3 → V →L[ℝ] V) : ℝ :=
  clmTrace V (a 0 * R 1 2) - clmTrace V (a 1 * R 0 2) + clmTrace V (a 2 * R 0 1)

/-- The trace `tr (a ∧ R)` is additive in `R`. -/
theorem wedgeTrace_add (a : Fin 3 → V →L[ℝ] V) (R₀ R₁ : Fin 3 → Fin 3 → V →L[ℝ] V) :
    clmTrace V (a 0 * (R₀ 1 2 + R₁ 1 2)) - clmTrace V (a 1 * (R₀ 0 2 + R₁ 0 2)) +
      clmTrace V (a 2 * (R₀ 0 1 + R₁ 0 1)) = wedgeTrace a R₀ + wedgeTrace a R₁ := by
  simp only [mul_add, map_add, wedgeTrace]
  ring

/-- The three-form at a parameter, for two families of projections with the same kernels. -/
theorem segmentForm_section {L : F →L[ℝ] V} {w₀ w₁ : V →L[ℝ] F} (h₀ : ∀ x, L (w₀ x) = x)
    (h₁ : ∀ x, L (w₁ x) = x) {l : Fin 3 → F →L[ℝ] V} {m₀ m₁ : Fin 3 → V →L[ℝ] F}
    (hm₀ : ∀ i x, l i (w₀ x) = -L (m₀ i x)) (hm₁ : ∀ i x, l i (w₁ x) = -L (m₁ i x)) (s : ℝ) :
    segmentForm (clmTrace F) s (w₀.comp L, w₁.comp L)
        (fun i => (w₀.comp (l i) + (m₀ i).comp L, w₁.comp (l i) + (m₁ i).comp L)) =
      2 * ((1 - s) * wedgeTrace (fun i => L.comp (m₁ i - m₀ i)) (curvature L l m₀) +
        s * wedgeTrace (fun i => L.comp (m₁ i - m₀ i)) (curvature L l m₁) +
        (s ^ 2 - s) * wedgeTrace (fun i => L.comp (m₁ i - m₀ i))
          fun i j => ⁅L.comp (m₁ i - m₀ i), L.comp (m₁ j - m₀ j)⁆) := by
  have h := idemForm_section (L := L) (w := w₀ + s • (w₁ - w₀)) (d := w₁ - w₀)
    (l := l) (m := fun i => m₀ i + s • (m₁ i - m₀ i)) (e := fun i => m₁ i - m₀ i)
    (fun x => by simp [h₀, h₁]) (fun x => by simp [h₀, h₁])
    (fun i x => by
      simp only [add_apply, smul_apply, sub_apply, map_add, map_smul, map_sub, hm₀, hm₁]
      module)
    (fun i x => by
      simp only [sub_apply, map_sub, hm₀, hm₁]
      abel)
  rw [segmentForm_apply]
  refine Eq.trans ?_ (h.trans ?_)
  · refine congrArg₂ (fun (X : F →L[ℝ] F) (Y : Fin 3 → F →L[ℝ] F) =>
      idemForm (clmTrace F) X (Matrix.vecCons ((w₁ - w₀).comp L) Y)) ?_ (funext fun i => ?_)
    · rw [segmentAt_apply, ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp,
        ContinuousLinearMap.sub_comp]
    · rw [segmentAt_apply, ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp,
        ContinuousLinearMap.sub_comp, ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp,
        ContinuousLinearMap.sub_comp]
      module
  · change 2 * wedgeTrace (fun i => L.comp (m₁ i - m₀ i))
      (curvature L l fun i => m₀ i + s • (m₁ i - m₀ i)) = _
    simp only [wedgeTrace, curvature_segment, mul_add, mul_smul_comm, map_add, map_smul,
      smul_eq_mul]
    ring

end Point

section Forms

variable (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The trace form `(X, Y) ↦ tr (XY)` on the endomorphisms of `V`. -/
def traceProduct : MultilinearMap ℝ (fun _ : Fin 2 => V →L[ℝ] V) ℝ :=
  (clmTrace V : (V →L[ℝ] V) →ₗ[ℝ] ℝ).compMultilinearMap
    (MultilinearMap.mkPiAlgebraFin ℝ 2 (V →L[ℝ] V))

variable {V} in
/-- The value of the trace form. -/
theorem traceProduct_apply (x : Fin 2 → V →L[ℝ] V) :
    traceProduct V x = clmTrace V (x 0 * x 1) := by
  simp [traceProduct, List.ofFn_succ]

/-- The trace form is symmetric and invariant under conjugation. -/
theorem traceProduct_mem :
    traceProduct V ∈ LieGroup.invariantForms 𝓘(ℝ, V →L[ℝ] V) (V →L[ℝ] V)ˣ 2 := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  constructor
  · change ∀ (σ : Equiv.Perm (Fin 2)) (x : Fin 2 → V →L[ℝ] V),
      traceProduct V (x ∘ σ) = traceProduct V x
    intro σ x
    rcases (by decide : ∀ σ : Equiv.Perm (Fin 2), σ = 1 ∨ σ = Equiv.swap 0 1) σ with rfl | rfl
    · rfl
    · rw [traceProduct_apply, traceProduct_apply]
      exact clmTrace_mul_comm _ _
  · change ∀ (g : (V →L[ℝ] V)ˣ) (x : Fin 2 → V →L[ℝ] V),
      traceProduct V (fun i => @id (V →L[ℝ] V)
        (LieGroup.adjoint 𝓘(ℝ, V →L[ℝ] V) (V →L[ℝ] V)ˣ g (x i))) = traceProduct V x
    intro g x
    rw [traceProduct_apply, traceProduct_apply, LieGroup.adjoint_units_apply,
      LieGroup.adjoint_units_apply]
    rw [show (g : V →L[ℝ] V) * x 0 * ((g⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) *
        ((g : V →L[ℝ] V) * x 1 * ((g⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V)) =
      (g : V →L[ℝ] V) * (x 0 * x 1 * ((g⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V)) by simp [mul_assoc],
      clmTrace_mul_comm, mul_assoc, Units.inv_mul, mul_one]

/-- The trace form on the Lie algebra of `GL(V)`. -/
def traceForm : LieGroup.invariantForms 𝓘(ℝ, V →L[ℝ] V) (V →L[ℝ] V)ˣ 2 :=
  ⟨traceProduct V, traceProduct_mem V⟩

variable {V}

variable {B F : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The connection `L dw` on the trivial bundle with fibre `V` which a smooth family of projections
`w L` induces. -/
def connection (L : B → F →L[ℝ] V) (w : B → V →L[ℝ] F) (b : B) :
    TangentSpace 𝓘(ℝ, B) b →L[ℝ] GroupLieAlgebra 𝓘(ℝ, V →L[ℝ] V) (V →L[ℝ] V)ˣ :=
  (ContinuousLinearMap.compL ℝ V F V (L b)).comp (fderiv ℝ w b)

/-- The connection of smooth families is smooth. -/
theorem contMDiff_connection {L : B → F →L[ℝ] V} {w : B → V →L[ℝ] F} (hL : ContDiff ℝ ∞ L)
    (hw : ContDiff ℝ ∞ w) : ContMDiff 𝓘(ℝ, B).tangent 𝓘(ℝ, V →L[ℝ] V) ∞
      fun v : TangentBundle 𝓘(ℝ, B) B => @id (V →L[ℝ] V) (connection L w v.1 v.2) := by
  have h1 : ContDiff ℝ ∞ fun b => ContinuousLinearMap.compL ℝ V F V (L b) :=
    (ContinuousLinearMap.compL ℝ V F V).contDiff.comp hL
  have h : ContDiff ℝ ∞ fun b => (ContinuousLinearMap.compL ℝ V F V (L b)).comp (fderiv ℝ w b) :=
    h1.clm_comp (hw.fderiv_right (by simp))
  exact (h.contMDiff.comp (Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, B)))).clm_apply
    (contMDiff_snd_tangentBundle_modelSpace B 𝓘(ℝ, B))

/-- The curvature `dA + [A, A]` of a one-form `A` on a vector space. -/
theorem curvatureForm_of_hasFDerivAt {A : B → B →L[ℝ] V →L[ℝ] V} {b : B}
    {A' : B →L[ℝ] B →L[ℝ] V →L[ℝ] V} (hA : HasFDerivAt A A' b) (u v : B) :
    @id (V →L[ℝ] V) (LieGroup.curvatureForm (G := (V →L[ℝ] V)ˣ) 𝓘(ℝ, V →L[ℝ] V) 𝓘(ℝ, B) A b u v) =
      A' u v - A' v u + ⁅A b u, A b v⁆ := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  let e := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := B) (F := V →L[ℝ] V)
    (0 : Fin 1)).toContinuousLinearEquiv
  have h : LieGroup.formInChart (G := (V →L[ℝ] V)ˣ) 𝓘(ℝ, V →L[ℝ] V) 𝓘(ℝ, B) A b =
      fun y => e (A y) := by
    funext y
    ext1 u
    simp only [LieGroup.formInChart]
    rw [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
      modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ, mfderiv_id]
    rfl
  have hd := e.hasFDerivAt.comp b hA
  have h1 : _root_.extDeriv (fun y => e (A y)) b ![u, v] = A' u v - A' v u := by
    rw [_root_.extDeriv, ← Function.comp_def e A, hd.fderiv,
      ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two]
    simp [e, sub_eq_add_neg, Fin.removeNth]
  refine congrArg₂ (fun X Y : V →L[ℝ] V => X + Y) ?_ (Units.lie_eq_mul_sub_mul (R := V →L[ℝ] V) _ _)
  rw [h, extChartAt_model_space_eq_id, modelWithCornersSelf_coe, Set.range_id, extDerivWithin_univ]
  exact h1

/-- The curvature of the connection `L dw` is `dL dw + [L dw, L dw]`. -/
theorem curvatureForm_connection {L : B → F →L[ℝ] V} {w : B → V →L[ℝ] F} (hL : ContDiff ℝ ∞ L)
    (hw : ContDiff ℝ ∞ w) (b u v : B) :
    @id (V →L[ℝ] V) (LieGroup.curvatureForm 𝓘(ℝ, V →L[ℝ] V) 𝓘(ℝ, B) (connection L w) b u v) =
      (fderiv ℝ L b u).comp (fderiv ℝ w b v) - (fderiv ℝ L b v).comp (fderiv ℝ w b u) +
        ⁅(L b).comp (fderiv ℝ w b u), (L b).comp (fderiv ℝ w b v)⁆ := by
  have hL' : HasFDerivAt L (fderiv ℝ L b) b := (hL.differentiable (by simp) b).hasFDerivAt
  have hw' : HasFDerivAt (fderiv ℝ w) (fderiv ℝ (fderiv ℝ w) b) b :=
    ((hw.fderiv_right (m := ∞) (by simp)).differentiable (by simp) b).hasFDerivAt
  have h0 : HasFDerivAt (fun b => ContinuousLinearMap.compL ℝ V F V (L b))
      ((ContinuousLinearMap.compL ℝ V F V).comp (fderiv ℝ L b)) b :=
    (ContinuousLinearMap.compL ℝ V F V).hasFDerivAt.comp b hL'
  refine (curvatureForm_of_hasFDerivAt (h0.clm_comp hw') u v).trans ?_
  refine congrArg (· + _) ?_
  have h3 : fderiv ℝ (fderiv ℝ w) b u v = fderiv ℝ (fderiv ℝ w) b v u :=
    (hw.contDiffAt.isSymmSndFDerivAt (by simpa using ENat.LEInfty.out)).eq u v
  change (L b).comp (fderiv ℝ (fderiv ℝ w) b u v) + (fderiv ℝ L b u).comp (fderiv ℝ w b v) -
    ((L b).comp (fderiv ℝ (fderiv ℝ w) b v u) + (fderiv ℝ L b v).comp (fderiv ℝ w b u)) = _
  rw [h3, add_sub_add_left_eq_sub]

/-- The quadrature of a polynomial of degree two. -/
theorem sum_quadWeight_segment (x y z : ℝ) :
    ∑ k, quadWeight k * (2 * ((1 - quadNode k) * x + quadNode k * y +
      (quadNode k ^ 2 - quadNode k) * z)) = x + y - 1 / 3 * z := by
  rw [Fin.sum_univ_five]
  simp only [quadWeight, quadNode, Matrix.cons_val]
  norm_num
  ring

omit [FiniteDimensional ℝ V] in
/-- The derivative of `L w = 1`. -/
theorem fderiv_apply_section {L : B → F →L[ℝ] V} {w : B → V →L[ℝ] F} {b : B}
    (hL : DifferentiableAt ℝ L b) (hw : DifferentiableAt ℝ w b) (h : ∀ b x, L b (w b x) = x) (u : B)
    (x : V) : fderiv ℝ L b u (w b x) = -L b (fderiv ℝ w b u x) := by
  have h0 : (fun y => (L y).comp (w y)) = fun _ => ContinuousLinearMap.id ℝ V :=
    funext fun y => ContinuousLinearMap.ext (h y)
  have h1 := hL.hasFDerivAt.clm_comp hw.hasFDerivAt
  rw [h0] at h1
  have h2 : L b (fderiv ℝ w b u x) + fderiv ℝ L b u (w b x) = 0 :=
    congrArg (fun T : B →L[ℝ] V →L[ℝ] V => T u x) (h1.unique (hasFDerivAt_const _ _))
  exact eq_neg_of_add_eq_zero_right h2

/-- The integral over the segment of a polynomial of degree two. -/
theorem integral_segment (x y z : ℝ) :
    ∫ s in (0 : ℝ)..1, 2 * ((1 - s) * x + s * y + (s ^ 2 - s) * z) = x + y - 1 / 3 * z := by
  have h : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
      (fun s : ℝ => 2 * s * x + s ^ 2 * (y - x - z) + s ^ 3 * (2 / 3 * z))
      (2 * ((1 - s) * x + s * y + (s ^ 2 - s) * z)) s := fun s _ =>
    ((((hasDerivAt_id s).const_mul 2).mul_const x).add
      (((hasDerivAt_pow 2 s).mul_const (y - x - z)))).add
        ((hasDerivAt_pow 3 s).mul_const (2 / 3 * z)) |>.congr_deriv (by push_cast; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  ring

set_option maxRecDepth 4000 in
/-- The Chern–Simons form of two such connections. -/
theorem chernSimonsForm_connection {L : B → F →L[ℝ] V} {w₀ w₁ : B → V →L[ℝ] F}
    (hL : ContDiff ℝ ∞ L) (hw₀ : ContDiff ℝ ∞ w₀) (hw₁ : ContDiff ℝ ∞ w₁) (b : B) (v : Fin 3 → B)
    {a : Fin 3 → V →L[ℝ] V}
    (ha : ∀ i, a i = (L b).comp (fderiv ℝ w₁ b (v i) - fderiv ℝ w₀ b (v i))) :
    LieGroup.chernSimonsForm (k := 1) (𝒜 := ⊤) (J := 𝓘(ℝ, B)) (traceForm V)
        ⟨connection L w₀, trivial⟩ ⟨connection L w₁, trivial⟩ b v =
      wedgeTrace a (curvature (L b) (fun i => fderiv ℝ L b (v i)) fun i => fderiv ℝ w₀ b (v i)) +
        wedgeTrace a (curvature (L b) (fun i => fderiv ℝ L b (v i)) fun i => fderiv ℝ w₁ b (v i)) -
        1 / 3 * wedgeTrace a fun i j => ⁅a i, a j⁆ := by
  let w : ℝ → B → V →L[ℝ] F := fun s => w₀ + s • (w₁ - w₀)
  have hw : ∀ s, ContDiff ℝ ∞ (w s) := fun s => hw₀.add ((hw₁.sub hw₀).const_smul s)
  have hfw : ∀ (s : ℝ) (b u : B), (fderiv ℝ (w s) b : B →L[ℝ] V →L[ℝ] F) u =
      fderiv ℝ w₀ b u + s • (fderiv ℝ w₁ b u - fderiv ℝ w₀ b u) := fun s b u => by
    have h₀ := (hw₀.differentiable (by simp) b).hasFDerivAt
    have h₁ := (hw₁.differentiable (by simp) b).hasFDerivAt
    exact congrArg (fun T : B →L[ℝ] V →L[ℝ] F => T u) (h₀.add ((h₁.sub h₀).const_smul s)).fderiv
  let θ : ℝ → ∀ b : B, TangentSpace 𝓘(ℝ, B) b →L[ℝ]
    GroupLieAlgebra 𝓘(ℝ, V →L[ℝ] V) (V →L[ℝ] V)ˣ := fun s => connection L (w s)
  have hθ : ∀ (s : ℝ) (b u : B), @id (V →L[ℝ] V) (θ s b u) =
      @id (V →L[ℝ] V) (connection L w₀ b u) + s • (@id (V →L[ℝ] V) (connection L w₁ b u) -
        @id (V →L[ℝ] V) (connection L w₀ b u)) := fun s b u =>
    (congrArg (L b).comp (hfw s b u)).trans (by
      rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul,
        ContinuousLinearMap.comp_sub]
      rfl)
  have hseg : FurtherTheory.Transgression.segment (connection L w₀) (connection L w₁) =
      LieGroup.familyForm θ := by
    funext q
    refine ContinuousLinearMap.ext fun u => Eq.trans ?_ (LieGroup.familyForm_apply θ q u).symm
    refine Eq.trans ?_ (hθ q.1 q.2 u.2).symm
    exact congrArg (fun T : ∀ b : B, TangentSpace 𝓘(ℝ, B) b →L[ℝ]
      GroupLieAlgebra 𝓘(ℝ, V →L[ℝ] V) (V →L[ℝ] V)ˣ => T q.2 u.2)
      ((AffineMap.lineMap_apply_module' (connection L w₀) (connection L w₁) q.1).trans
        (add_comm _ _))
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, B)).tangent 𝓘(ℝ, V →L[ℝ] V) ∞
      fun v : TangentBundle (𝓘(ℝ, ℝ).prod 𝓘(ℝ, B)) (ℝ × B) =>
        @id (V →L[ℝ] V) (LieGroup.familyForm θ v.1 v.2) := by
    have c₀ := (contMDiff_connection hL hw₀).comp
      (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (M := ℝ))
    have c₁ := (contMDiff_connection hL hw₁).comp
      (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (M := ℝ))
    exact LieGroup.contMDiff_familyForm θ
      ((c₀.add (contMDiff_fst.smul (c₁.sub c₀))).congr fun z => hθ z.1 z.2.1 z.2.2)
  have hd := LieGroup.differentiableWithinAt_formInChart hsm
  have hmix : ∀ (s : ℝ) (i : Fin 3), @id (V →L[ℝ] V) (LieGroup.curvatureForm 𝓘(ℝ, V →L[ℝ] V)
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, B)) (LieGroup.familyForm θ) (s, b) ((1, 0) : ℝ × B)
        ((0, v i) : ℝ × B)) = a i := fun s i => by
    refine LieGroup.curvatureForm_family_mixed θ (hd (s, b)) 1 (v i) ?_
    have h1 : ∀ x y : V →L[ℝ] V, HasDerivAt (fun t : ℝ => x + (s + t • (1 : ℝ)) • y) y 0 :=
      fun x y => by
        have h2 : HasDerivAt (fun t : ℝ => s + t • (1 : ℝ)) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add s
        simpa using (h2.smul_const y).const_add x
    refine ((h1 ((L b).comp (fderiv ℝ w₀ b (v i))) (a i)).congr_deriv rfl).congr_of_eventuallyEq
      (.of_forall fun t => (hθ _ b (v i)).trans ?_)
    rw [ha, ContinuousLinearMap.comp_sub]
    rfl
  have hslice : ∀ (s : ℝ) (i j : Fin 3), @id (V →L[ℝ] V) (LieGroup.curvatureForm
      𝓘(ℝ, V →L[ℝ] V) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, B)) (LieGroup.familyForm θ) (s, b) ((0, v i) : ℝ × B)
        ((0, v j) : ℝ × B)) = curvature (L b) (fun i => fderiv ℝ L b (v i))
          (fun i => fderiv ℝ w₀ b (v i) + s • (fderiv ℝ w₁ b (v i) - fderiv ℝ w₀ b (v i))) i j :=
      fun s i j => by
    have hι : ContMDiff 𝓘(ℝ, B) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, B)) ∞ fun m : B => (s, m) :=
      contMDiff_const.prodMk contMDiff_id
    have hm : ∀ m u : B, mfderiv 𝓘(ℝ, B) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, B)) (fun m : B => (s, m)) m u =
        ((0, u) : ℝ × B) := fun m u => by
      rw [mfderiv_prod_right]
      rfl
    have e : (fun m : B => LieGroup.familyForm θ (s, m) ∘L
        mfderiv 𝓘(ℝ, B) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, B)) (fun m : B => (s, m)) m) = connection L (w s) := by
      funext m
      refine ContinuousLinearMap.ext fun u => (LieGroup.familyForm_apply θ (s, m) _).trans ?_
      exact congrArg (fun z : ℝ × B => θ s m z.2) (hm m u)
    have h := LieGroup.curvatureForm_comp_mfderiv hι hd b (v i) (v j)
    rw [e] at h
    refine Eq.trans ?_ (h.symm.trans ((curvatureForm_connection hL (hw s) b (v i) (v j)).trans ?_))
    · exact (congrArg₂ (fun x y : ℝ × B => LieGroup.curvatureForm 𝓘(ℝ, V →L[ℝ] V)
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, B)) (LieGroup.familyForm θ) (s, b) x y) (hm b (v i)) (hm b (v j))).symm
    · rw [hfw, hfw]
      rfl
  have key : ∀ s : ℝ, (show (ℝ × B) [⋀^Fin 4]→L[ℝ] ℝ from LieGroup.invariantForms.chernWeilForm
      𝓘(ℝ, V →L[ℝ] V) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, B)) (traceForm V)
        (FurtherTheory.Transgression.segment (connection L w₀) (connection L w₁)) (s, b))
          (Matrix.vecCons ((1, 0) : ℝ × B) fun i => (0, v i)) =
      2 * ((1 - s) * wedgeTrace a (curvature (L b) (fun i => fderiv ℝ L b (v i))
          fun i => fderiv ℝ w₀ b (v i)) +
        s * wedgeTrace a (curvature (L b) (fun i => fderiv ℝ L b (v i))
          fun i => fderiv ℝ w₁ b (v i)) +
        (s ^ 2 - s) * wedgeTrace a fun i j => ⁅a i, a j⁆) := fun s => by
    rw [hseg]
    have hpair : ∀ i j k : Fin 3, (traceForm V).1 ![LieGroup.curvatureForm 𝓘(ℝ, V →L[ℝ] V)
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, B)) (LieGroup.familyForm θ) (s, b) ((1, 0) : ℝ × B)
          ((0, v i) : ℝ × B), LieGroup.curvatureForm 𝓘(ℝ, V →L[ℝ] V) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, B))
            (LieGroup.familyForm θ) (s, b) ((0, v j) : ℝ × B) ((0, v k) : ℝ × B)] = _ :=
      fun i j k => (traceProduct_apply _).trans
        (congrArg₂ (fun X Y : V →L[ℝ] V => clmTrace V (X * Y)) (hmix s i) (hslice s j k))
    refine (LieGroup.chernWeilForm_apply_four (traceForm V) _ (s, b) _).trans
      ((congrArg (2 * ·) (congrArg₂ (· + ·) (congrArg₂ (· - ·) (hpair 0 1 2) (hpair 1 0 2))
        (hpair 2 0 1))).trans ?_)
    simp only [wedgeTrace, curvature_segment, ← ha, mul_add, mul_smul_comm, map_add, map_smul,
      smul_eq_mul]
    ring
  have h := FurtherTheory.Transgression.chernSimonsForm_apply_eq_integral (k := 1)
    (A₀ := connection L w₀) (A₁ := connection L w₁) (traceForm V)
    (hseg ▸ LieGroup.isSmoothForm_oneForm hsm) b v
  exact h.trans ((intervalIntegral.integral_congr fun s _ => key s).trans (integral_segment _ _ _))

variable [FiniteDimensional ℝ F]

/-- **Agreement.**  For smooth sections `w₀` and `w₁` of a smooth family of maps `L : F → V`, the
transgression, pulled back by the pair of projections `w₀ L` and `w₁ L`, is the Chern–Simons form
of the connections `L dw₀` and `L dw₁` for the trace form. -/
theorem transgression_eq_chernSimonsForm {L : B → F →L[ℝ] V} {w₀ w₁ : B → V →L[ℝ] F}
    (hL : ContDiff ℝ ∞ L) (hw₀ : ContDiff ℝ ∞ w₀) (hw₁ : ContDiff ℝ ∞ w₁)
    (h₀ : ∀ b x, L b (w₀ b x) = x) (h₁ : ∀ b x, L b (w₁ b x) = x) (b : B) (v : Fin 3 → B) :
    transgression (clmTrace F) ((w₀ b).comp (L b), (w₁ b).comp (L b))
        (fun i => fderiv ℝ (fun y => ((w₀ y).comp (L y), (w₁ y).comp (L y))) b (v i)) =
      LieGroup.chernSimonsForm (k := 1) (𝒜 := ⊤) (J := 𝓘(ℝ, B)) (traceForm V)
        ⟨connection L w₀, trivial⟩ ⟨connection L w₁, trivial⟩ b v := by
  have hL' : DifferentiableAt ℝ L b := hL.differentiable (by simp) b
  have hw₀' : DifferentiableAt ℝ w₀ b := hw₀.differentiable (by simp) b
  have hw₁' : DifferentiableAt ℝ w₁ b := hw₁.differentiable (by simp) b
  have hu : ∀ i, fderiv ℝ (fun y => ((w₀ y).comp (L y), (w₁ y).comp (L y))) b (v i) =
      ((w₀ b).comp (fderiv ℝ L b (v i)) + (fderiv ℝ w₀ b (v i)).comp (L b),
        (w₁ b).comp (fderiv ℝ L b (v i)) + (fderiv ℝ w₁ b (v i)).comp (L b)) := fun i =>
    congrArg (fun T : B →L[ℝ] (F →L[ℝ] F) × (F →L[ℝ] F) => T (v i))
      ((hw₀'.hasFDerivAt.clm_comp hL'.hasFDerivAt).prodMk
        (hw₁'.hasFDerivAt.clm_comp hL'.hasFDerivAt)).fderiv
  rw [funext hu, chernSimonsForm_connection hL hw₀ hw₁ b v fun i => rfl, ← sum_quadWeight_segment]
  simp only [transgression, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ => congrArg (quadWeight k * ·)
    (segmentForm_section (h₀ b) (h₁ b) (fun i => fderiv_apply_section hL' hw₀' h₀ (v i))
      (fun i => fderiv_apply_section hL' hw₁' h₁ (v i)) (quadNode k))

end Forms

end Published3.Links.Transgression

end
