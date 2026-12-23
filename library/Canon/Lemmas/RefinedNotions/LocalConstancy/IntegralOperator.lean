/-
Contractions of complexes of fields on the line from explicit formulas.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.ChartComplex
import Canon.Lemmas.RefinedNotions.LocalConstancy.LineCutoff

/-!
# Contractions from explicit formulas

On the line a matrix and finitely many integrals from a base point against smooth functions make an
operator that takes smooth families of fields to smooth families, and whose value at a point depends
on the field between the base point and the point only.  When such an operator contracts the fields
that vanish near the base point, then so does its part of degree `-1`.

## Main definitions

* `BVTheory.integralOperator`: a matrix and finitely many integrals from a base point.
* `BVTheory.lowerPart`: the part of degree `-1` of an operator.

## Main results

* `BVTheory.exists_isLineContraction`: a contraction of this kind has a part of degree `-1` which
  is a contraction too.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Function MeasureTheory

noncomputable section

namespace BVTheory

variable {E : FieldBundle 1 (EuclideanSpace ℝ (Fin 1))} {Q : FieldOp E} {a : ℝ}
  {B : ℝ → Matrix (Fin E.size) (Fin E.size) ℝ} {k : ℕ} {c β : Fin k → ℝ → Fin E.size → ℝ}
  {u v : EuclideanSpace ℝ (Fin 1) → Fin E.size → ℝ}

/-- The operator given by the matrix `B` and by the integrals from `a` against the functions `β i`,
times the functions `c i`. -/
def integralOperator (a : ℝ) (B : ℝ → Matrix (Fin E.size) (Fin E.size) ℝ) {k : ℕ}
    (c β : Fin k → ℝ → Fin E.size → ℝ) : FieldOp E :=
  fun u x => B (x 0) *ᵥ u x + ∑ i, (∫ s in a..x 0, β i s ⬝ᵥ u (linePoint s)) • c i (x 0)

/-- A point depends smoothly on its coordinate. -/
theorem contDiff_linePoint : ContDiff ℝ ∞ linePoint :=
  (contDiff_piLp 2).2 fun i => by
    simp only [linePoint_apply]
    exact contDiff_id

/-- The integrals exist. -/
theorem intervalIntegrable_dotProduct {f : ℝ → Fin E.size → ℝ} (hf : ContDiff ℝ ∞ f)
    (hu : ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ u) (s t : ℝ) :
    IntervalIntegrable (fun r => f r ⬝ᵥ u (linePoint r)) volume s t :=
  (hf.continuous.dotProduct (hu.continuous.comp contDiff_linePoint.continuous)).intervalIntegrable
    s t

/-- The operator is additive. -/
theorem integralOperator_add (hβ : ∀ i, ContDiff ℝ ∞ (β i))
    (hu : ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ u)
    (hv : ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ v) :
    integralOperator a B c β (u + v) = integralOperator a B c β u + integralOperator a B c β v := by
  funext x
  have h : ∀ i, ∫ s in a..x 0, β i s ⬝ᵥ (u (linePoint s) + v (linePoint s)) =
      (∫ s in a..x 0, β i s ⬝ᵥ u (linePoint s)) + ∫ s in a..x 0, β i s ⬝ᵥ v (linePoint s) :=
    fun i => by
      simp only [dotProduct_add]
      exact intervalIntegral.integral_add (intervalIntegrable_dotProduct (hβ i) hu _ _)
        (intervalIntegrable_dotProduct (hβ i) hv _ _)
  simp only [integralOperator, Pi.add_apply, h, Matrix.mulVec_add, add_smul, Finset.sum_add_distrib]
  exact add_add_add_comm _ _ _ _

/-- The operator commutes with scalars. -/
theorem integralOperator_smul (r : ℝ) (u : EuclideanSpace ℝ (Fin 1) → Fin E.size → ℝ) :
    integralOperator a B c β (r • u) = r • integralOperator a B c β u := by
  funext x
  simp only [integralOperator, Pi.smul_apply, Matrix.mulVec_smul, dotProduct_smul,
    intervalIntegral.integral_smul, smul_assoc, smul_add, Finset.smul_sum]

/-- The value at a point depends on the field between the base point and the point only. -/
theorem integralOperator_eq_zero {x : EuclideanSpace ℝ (Fin 1)}
    (h : ∀ t ∈ uIcc a (x 0), u (linePoint t) = 0) : integralOperator a B c β u x = 0 := by
  have hx : u x = 0 := by
    rw [← linePoint_self x]
    exact h _ right_mem_uIcc
  have hi : ∀ i, ∫ s in a..x 0, β i s ⬝ᵥ u (linePoint s) = 0 := fun i =>
    (intervalIntegral.integral_congr fun s hs => by
      simp only [h s hs, dotProduct_zero]).trans intervalIntegral.integral_zero
  simp [integralOperator, hx, hi]

/-- The operator takes smooth families to smooth families. -/
theorem contMDiff_integralOperator (hB : ∀ i j, ContDiff ℝ ∞ fun t => B t i j)
    (hc : ∀ i, ContDiff ℝ ∞ (c i)) (hβ : ∀ i, ContDiff ℝ ∞ (β i)) {m : ℕ}
    {Φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin 1) → Fin E.size → ℝ}
    (hΦ : ContMDiff ((𝓡 m).prod (𝓡 1)) 𝓘(ℝ, Fin E.size → ℝ) ∞
      fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin 1) => Φ q.1 q.2) :
    ContMDiff ((𝓡 m).prod (𝓡 1)) 𝓘(ℝ, Fin E.size → ℝ) ∞
      fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin 1) =>
        integralOperator a B c β (Φ q.1) q.2 := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hΦ ⊢
  replace hΦ := contMDiff_iff_contDiff.1 hΦ
  refine contMDiff_iff_contDiff.2 ?_
  have h0 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin 1) => q.2 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp contDiff_snd
  refine ContDiff.add (contDiff_pi.2 fun i => ?_) (ContDiff.sum fun i _ => ContDiff.fun_smul ?_
    ((hc i).comp h0))
  · simp only [Matrix.mulVec, dotProduct]
    exact ContDiff.sum fun j _ => ((hB i j).comp h0).mul (contDiff_pi.1 hΦ j)
  · have e : ∀ q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin 1),
        ∫ s in a..q.2 0, β i s ⬝ᵥ Φ q.1 (linePoint s) = (q.2 0 - a) * ∫ s in (0 : ℝ)..1,
          β i (a + (q.2 0 - a) * s) ⬝ᵥ Φ q.1 (linePoint (a + (q.2 0 - a) * s)) := fun q => by
      rw [← smul_eq_mul, intervalIntegral.smul_integral_comp_add_mul
        (fun s => β i s ⬝ᵥ Φ q.1 (linePoint s))]
      simp
    simp only [e]
    refine (h0.sub contDiff_const).mul (contDiff_intervalIntegral_of_contDiff ?_)
    have h1 : ContDiff ℝ ∞ fun p : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin 1)) × ℝ =>
        a + (p.1.2 0 - a) * p.2 :=
      contDiff_const.add (((h0.comp contDiff_fst).sub contDiff_const).mul contDiff_snd)
    simp only [uncurry_def, dotProduct]
    exact ContDiff.sum fun j _ => (contDiff_pi.1 ((hβ i).comp h1) j).mul (contDiff_pi.1
      (hΦ.comp ((contDiff_fst.comp contDiff_fst).prodMk (contDiff_linePoint.comp h1))) j)

/-- The part of degree `-1` of an operator, from fields to fields. -/
def lowerPart (T : FieldOp E) : FieldOp E := fun u x b =>
  E.projectField (T fun y => degreeMatrix E (E.degree b + 1) *ᵥ E.projectField u y) x b

/-- A component of the projection at a point depends on the components of its degree only. -/
theorem projectField_apply_congr {x : EuclideanSpace ℝ (Fin 1)} {b : Fin E.size}
    (h : ∀ j, E.degree j = E.degree b → u x j = v x j) :
    E.projectField u x b = E.projectField v x b := by
  simp only [FieldBundle.projectField, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases eq_or_ne (E.degree j) (E.degree b) with hj | hj
  · rw [h j hj]
  · rw [E.proj_eq_zero x b j hj.symm, zero_mul, zero_mul]

/-- **An explicit contraction gives a contraction of degree `-1`.** -/
theorem exists_isLineContraction (hQ : IsFieldOperator 1 Q)
    (hB : ∀ i j, ContDiff ℝ ∞ fun t => B t i j) (hc : ∀ i, ContDiff ℝ ∞ (c i))
    (hβ : ∀ i, ContDiff ℝ ∞ (β i))
    (h : ∀ u, ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → u =ᶠ[𝓝 (linePoint a)] 0 →
      Q (integralOperator a B c β u) + integralOperator a B c β (Q u) = E.projectField u) :
    ∃ h, IsLineContraction Q a h := by
  have hsm : ∀ (p : ℤ) u, ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ u →
      ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ fun y => degreeMatrix E p *ᵥ E.projectField u y :=
    fun p u hu => contMDiff_degreeMatrix_mulVec p (contMDiff_projectField hu)
  have hfam : ∀ (m : ℕ) (Φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin 1) →
        Fin E.size → ℝ),
      ContMDiff ((𝓡 m).prod (𝓡 1)) 𝓘(ℝ, Fin E.size → ℝ) ∞
        (fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin 1) => Φ q.1 q.2) →
      ContMDiff ((𝓡 m).prod (𝓡 1)) 𝓘(ℝ, Fin E.size → ℝ) ∞
        fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin 1) =>
          lowerPart (integralOperator a B c β) (Φ q.1) q.2 := by
    have hP : ∀ (m : ℕ) (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin 1) →
          Fin E.size → ℝ), ContMDiff ((𝓡 m).prod (𝓡 1)) 𝓘(ℝ, Fin E.size → ℝ) ∞ f →
        ContMDiff ((𝓡 m).prod (𝓡 1)) 𝓘(ℝ, Fin E.size → ℝ) ∞ fun q => E.proj q.2 *ᵥ f q :=
      fun m f hf => contMDiff_pi_space.2 fun i => by
        simp only [Matrix.mulVec, dotProduct]
        exact contMDiff_finsetSum fun j _ =>
          ((E.contMDiff_proj i j).comp contMDiff_snd).mul (contMDiff_pi_space.1 hf j)
    intro m Φ hΦ
    refine contMDiff_pi_space.2 fun b => contMDiff_pi_space.1 (hP m _ ?_) b
    refine contMDiff_integralOperator hB hc hβ (Φ := fun s y =>
      degreeMatrix E (E.degree b + 1) *ᵥ E.projectField (Φ s) y) (contMDiff_pi_space.2 fun i => ?_)
    simp only [degreeMatrix_mulVec]
    split_ifs
    exacts [contMDiff_pi_space.1 (hP m _ hΦ) i, contMDiff_const]
  refine ⟨lowerPart (integralOperator a B c β), fun u v hu hv => ?_, fun r u hu => ?_, hfam,
    fun u hu => ?_, fun u hu => ?_, fun u hu b x hx => ?_, fun u hu x hx => ?_,
    fun u hu h0 => ?_⟩
  · have e : ∀ p, (fun y => degreeMatrix E p *ᵥ E.projectField (u + v) y) =
        (fun y => degreeMatrix E p *ᵥ E.projectField u y) +
          fun y => degreeMatrix E p *ᵥ E.projectField v y := fun p => funext fun y => by
      simp only [FieldBundle.projectField, Pi.add_apply, Matrix.mulVec_add]
    funext x b
    simp only [lowerPart]
    rw [e, integralOperator_add hβ (hsm _ u hu) (hsm _ v hv), FieldBundle.projectField,
      Pi.add_apply, Matrix.mulVec_add]
    rfl
  · have e : ∀ p, (fun y => degreeMatrix E p *ᵥ E.projectField (r • u) y) =
        r • fun y => degreeMatrix E p *ᵥ E.projectField u y := fun p => funext fun y => by
      simp only [FieldBundle.projectField, Pi.smul_apply, Matrix.mulVec_smul]
    funext x b
    simp only [lowerPart]
    rw [e, integralOperator_smul, FieldBundle.projectField, Pi.smul_apply, Matrix.mulVec_smul]
    rfl
  · funext x b
    simp only [lowerPart, projectField_idem]
  · funext x b
    refine (projectField_apply_congr (v := E.projectField _) fun j hj => ?_).trans
      (congrFun (congrFun (projectField_idem _) x) b)
    simp only [lowerPart, hj]
  · have hz : ∀ y, degreeMatrix E (E.degree b + 1) *ᵥ E.projectField u y = 0 := fun y =>
      funext fun j => by
        rw [degreeMatrix_mulVec]
        refine ite_eq_right_iff.2 fun hj => (projectField_apply_congr (v := 0) fun l hl =>
          hx y l (by omega)).trans ?_
        simp [FieldBundle.projectField]
    rw [lowerPart, FieldBundle.projectField, integralOperator_eq_zero fun t _ => hz _,
      Matrix.mulVec_zero]
    rfl
  · funext b
    simp only [lowerPart, FieldBundle.projectField]
    rw [integralOperator_eq_zero fun t ht => ?_, Matrix.mulVec_zero]
    rw [(hx t ht).self_of_nhds, Pi.zero_apply, Matrix.mulVec_zero, Matrix.mulVec_zero]
  · funext x b
    have hQp := hQ.isProperFieldMap
    have hT : ∀ {w}, ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ w →
        ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ (integralOperator a B c β w) := fun {w} hw =>
      (contMDiff_integralOperator hB hc hβ (m := 0) (Φ := fun _ => w) (hw.comp contMDiff_snd)).comp
        ((contMDiff_const (c := (0 : EuclideanSpace ℝ (Fin 0)))).prodMk contMDiff_id)
    have hL : ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ (lowerPart (integralOperator a B c β) u) :=
      (hfam 0 (fun _ => u) (hu.comp contMDiff_snd)).comp
        ((contMDiff_const (c := (0 : EuclideanSpace ℝ (Fin 0)))).prodMk contMDiff_id)
    obtain ⟨v, hv⟩ : ∃ v, v = fun y => degreeMatrix E (E.degree b) *ᵥ E.projectField u y := ⟨_, rfl⟩
    have hvs : ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ v := hv ▸ hsm _ u hu
    have hvd : ∀ y j, E.degree j = E.degree b → v y j = E.projectField u y j := fun y j hj => by
      simp only [hv, degreeMatrix_mulVec, if_pos hj]
    have h1 : Q (lowerPart (integralOperator a B c β) u) x b =
        Q (integralOperator a B c β v) x b := by
      rw [← hQ.apply_projectField _ (hT hvs), ← sub_eq_zero]
      refine Eq.trans ?_ (hQ.apply_eq_zero (lowerPart (integralOperator a B c β) u -
        E.projectField (integralOperator a B c β v)) (hL.sub (contMDiff_projectField (hT hvs))) b x
        fun y j hj => ?_)
      · rw [hQp.map_sub hL (contMDiff_projectField (hT hvs))]
        rfl
      · simp only [Pi.sub_apply, lowerPart, hj, hv, sub_self]
    have h2 : (fun y => degreeMatrix E (E.degree b + 1) *ᵥ E.projectField (Q u) y) = Q v := by
      funext y j
      rw [hQ.projectField_apply u hu, degreeMatrix_mulVec]
      split_ifs with hj
      · rw [← hQ.apply_projectField u hu, ← sub_eq_zero]
        refine Eq.trans ?_ (hQ.apply_eq_zero (E.projectField u - v)
          ((contMDiff_projectField hu).sub hvs) j y fun z l hl => ?_)
        · rw [hQp.map_sub (contMDiff_projectField hu) hvs]
          rfl
        · rw [Pi.sub_apply, Pi.sub_apply, hvd z l (by omega), sub_self]
      · refine (hQ.apply_eq_zero v hvs j y fun z l hl => ?_).symm
        simp only [hv, degreeMatrix_mulVec, if_neg (show ¬E.degree l = E.degree b by omega)]
    have h3 := h v hvs (h0.mono fun y hy => by
      simp only [hv, FieldBundle.projectField, hy, Pi.zero_apply, Matrix.mulVec_zero])
    rw [Pi.add_apply, Pi.add_apply, h1, lowerPart, h2, ← hQ.projectField_apply _ (hT hvs)]
    calc _ = E.projectField
            (Q (integralOperator a B c β v) + integralOperator a B c β (Q v)) x b := by
          simp only [FieldBundle.projectField, Pi.add_apply, Matrix.mulVec_add]
      _ = E.projectField u x b := by
          rw [h3, projectField_idem, projectField_apply_congr (hvd x), projectField_idem]

end BVTheory
