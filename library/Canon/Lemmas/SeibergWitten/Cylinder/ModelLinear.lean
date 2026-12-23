/-
The linearisation at the translation invariant solution on the flat cylinder.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.Model
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The gap at the translation invariant solution

At the solution `(2 h, 0)`, `h = √r`, the linearised equations with the gauge slice form an
operator `P` with constant coefficients on pairs (spinor, one-form), and `Pᵀ P = -Δ + h²`.  Hence
`|P u|²` is `|∇u|² + h² |u|²` up to a divergence, which gives the gap after integration over a
torus or a cylinder.

## Main results

* `SeibergWitten.Cylinder.pairingValue_linearised_eq`: the gap in divergence form.
-/

open scoped Manifold ContDiff Quaternion
open Set Quaternion Manifold Filter Topology

noncomputable section

namespace SeibergWitten.Cylinder

/-- The linearised equations at `(2 h, 0)` on the value `u = (φ, b)` and the derivatives `du` of a
variation: first the Dirac equation, then the gauge slice and the three curvature equations. -/
def linearised (h : ℝ) (u : ℍ[ℝ] × (Fin 3 → ℝ)) (du : Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ)) :
    ℍ[ℝ] × ℍ[ℝ] :=
  (⟨-(du 0).1.imI - (du 1).1.imJ - (du 2).1.imK + h * u.2 0,
      (du 0).1.re + (du 1).1.imK - (du 2).1.imJ,
      -(du 0).1.imK + (du 1).1.re + (du 2).1.imI - h * u.2 2,
      (du 0).1.imJ - (du 1).1.imI + (du 2).1.re + h * u.2 1⟩,
    ⟨(du 0).2 0 + (du 1).2 1 + (du 2).2 2 - h * u.1.imI,
      (du 1).2 2 - (du 2).2 1 - h * u.1.re,
      (du 2).2 0 - (du 0).2 2 - h * u.1.imK,
      (du 0).2 1 - (du 1).2 0 + h * u.1.imJ⟩)

/-- The scalar product of two variations. -/
def pairing (u v : ℍ[ℝ] × (Fin 3 → ℝ)) : ℝ :=
  u.1.re * v.1.re + u.1.imI * v.1.imI + u.1.imJ * v.1.imJ + u.1.imK * v.1.imK +
    ∑ k, u.2 k * v.2 k

/-- The scalar product of two values of the linearised equations. -/
def pairingValue (u v : ℍ[ℝ] × ℍ[ℝ]) : ℝ :=
  u.1.re * v.1.re + u.1.imI * v.1.imI + u.1.imJ * v.1.imJ + u.1.imK * v.1.imK +
    (u.2.re * v.2.re + u.2.imI * v.2.imI + u.2.imJ * v.2.imJ + u.2.imK * v.2.imK)

/-- The symbol of the linearised equations at the `k`-th coordinate covector. -/
def symbolAt (k : Fin 3) (u : ℍ[ℝ] × (Fin 3 → ℝ)) : ℍ[ℝ] × ℍ[ℝ] :=
  linearised 0 0 (Pi.single k u)

variable {h : ℝ} {u : ℍ[ℝ] × (Fin 3 → ℝ)} {du : Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ)}
  {S : Fin 3 → Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ)}

/-- `Pᵀ P = -Δ + h²`, paired with `u`; `S k j` is the second derivative along `e k`, `e j`. -/
theorem pairing_adjoint_linearised (hS : ∀ k l, S k l = S l k) :
    ∑ k, pairingValue (symbolAt k u) (linearised h (du k) (S k)) -
        pairingValue (linearised h u 0) (linearised h u du) =
      ∑ k, pairing u (S k k) - h ^ 2 * pairing u u := by
  simp [pairingValue, pairing, symbolAt, linearised, Fin.sum_univ_three, hS 1 0, hS 2 0, hS 2 1]
  ring

/-- The square of the linearised equations, split into symbol and zeroth order part. -/
theorem pairingValue_linearised_self :
    ∑ k, pairingValue (symbolAt k (du k)) (linearised h u du) +
        pairingValue (linearised h u 0) (linearised h u du) =
      pairingValue (linearised h u du) (linearised h u du) := by
  simp [pairingValue, symbolAt, linearised, Fin.sum_univ_three]
  ring

section Fields

variable {w : (Fin 3 → ℝ) → ℍ[ℝ] × (Fin 3 → ℝ)}

/-- The derivative of the linearised equations along a line. -/
theorem hasDerivAt_linearised {a : ℝ → ℍ[ℝ] × (Fin 3 → ℝ)} {b : ℍ[ℝ] × (Fin 3 → ℝ)}
    {A : ℝ → Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ)} {B : Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ)} {t : ℝ}
    (ha : HasDerivAt a b t) (hA : ∀ j, HasDerivAt (fun s => A s j) (B j) t) :
    HasDerivAt (fun s => linearised h (a s) (A s)) (linearised h b B) t := by
  let T : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ)) →ₗ[ℝ] ℍ[ℝ] × ℍ[ℝ] :=
    { toFun := fun z => linearised h z.1 z.2
      map_add' := fun z z' => by
        refine Prod.ext ?_ ?_ <;> ext <;>
          simp only [Prod.fst_add, Prod.snd_add, Quaternion.re_add, Quaternion.imI_add,
            Quaternion.imJ_add, Quaternion.imK_add] <;>
          simp [linearised] <;> ring
      map_smul' := fun c z => by
        refine Prod.ext ?_ ?_ <;> ext <;>
          simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, Quaternion.re_smul,
            Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul] <;>
          simp [linearised] <;> ring }
  exact (LinearMap.toContinuousLinearMap T).hasFDerivAt.comp_hasDerivAt t
    (ha.prodMk (hasDerivAt_pi.2 hA))

/-- The scalar product of values is differentiated by the product rule. -/
theorem hasDerivAt_pairingValue {a b : ℝ → ℍ[ℝ] × ℍ[ℝ]} {a' b' : ℍ[ℝ] × ℍ[ℝ]} {t : ℝ}
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun s => pairingValue (a s) (b s))
      (pairingValue a' (b t) + pairingValue (a t) b') t := by
  have p : ∀ p q : ℍ[ℝ], inner ℝ p q =
      p.re * q.re + p.imI * q.imI + p.imJ * q.imJ + p.imK * q.imK := fun p q => by
    rw [Quaternion.inner_def]
    simp
  have e : ∀ z z' : ℍ[ℝ] × ℍ[ℝ], pairingValue z z' = inner ℝ z.1 z'.1 + inner ℝ z.2 z'.2 :=
    fun z z' => by rw [p, p]; rfl
  simp only [e]
  have hf : ∀ {c : ℝ → ℍ[ℝ] × ℍ[ℝ]} {c' : ℍ[ℝ] × ℍ[ℝ]}, HasDerivAt c c' t →
      HasDerivAt (fun s => (c s).1) c'.1 t ∧ HasDerivAt (fun s => (c s).2) c'.2 t := fun hc =>
    ⟨(ContinuousLinearMap.fst ℝ ℍ[ℝ] ℍ[ℝ]).hasFDerivAt.comp_hasDerivAt t hc,
      (ContinuousLinearMap.snd ℝ ℍ[ℝ] ℍ[ℝ]).hasFDerivAt.comp_hasDerivAt t hc⟩
  exact (((hf ha).1.inner ℝ (hf hb).1).add ((hf ha).2.inner ℝ (hf hb).2)).congr_deriv (by ring)

/-- The scalar product of variations is differentiated by the product rule. -/
theorem hasDerivAt_pairing {a b : ℝ → ℍ[ℝ] × (Fin 3 → ℝ)} {a' b' : ℍ[ℝ] × (Fin 3 → ℝ)} {t : ℝ}
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun s => pairing (a s) (b s)) (pairing a' (b t) + pairing (a t) b') t := by
  have p : ∀ p q : ℍ[ℝ], inner ℝ p q =
      p.re * q.re + p.imI * q.imI + p.imJ * q.imJ + p.imK * q.imK := fun p q => by
    rw [Quaternion.inner_def]
    simp
  have e : ∀ z z' : ℍ[ℝ] × (Fin 3 → ℝ), pairing z z' = inner ℝ z.1 z'.1 + ∑ k, z.2 k * z'.2 k :=
    fun z z' => by rw [p]; rfl
  simp only [e]
  have hf := fun {c : ℝ → ℍ[ℝ] × (Fin 3 → ℝ)} {c' : ℍ[ℝ] × (Fin 3 → ℝ)}
      (hc : HasDerivAt c c' t) =>
    And.intro ((ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).hasFDerivAt.comp_hasDerivAt t hc)
      (fun k => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).comp
        (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))).hasFDerivAt.comp_hasDerivAt t hc)
  exact (((hf ha).1.inner ℝ (hf hb).1).add (HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) =>
    ((hf ha).2 k).mul ((hf hb).2 k))).congr_deriv (by
      simp only [Finset.sum_add_distrib]
      exact add_add_add_comm _ _ _ _ |>.trans (by simp; ring))

variable (w) in
/-- The derivative of the field along a coordinate. -/
private def der (k : Fin 3) (x : Fin 3 → ℝ) : ℍ[ℝ] × (Fin 3 → ℝ) :=
  fderiv ℝ w x (Pi.single k 1)

variable (w) in
/-- The second derivative of the field along two coordinates. -/
private def sec (x : Fin 3 → ℝ) (k j : Fin 3) : ℍ[ℝ] × (Fin 3 → ℝ) :=
  fderiv ℝ (der w j) x (Pi.single k 1)

/-- The derivatives of a twice differentiable field along a coordinate line. -/
private theorem hasDerivAt_field (hw : ContDiff ℝ 2 w) (x : Fin 3 → ℝ) (k j : Fin 3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => w (x + s • (Pi.single k 1 : Fin 3 → ℝ)))
        (der w k (x + t • (Pi.single k 1 : Fin 3 → ℝ))) t ∧
      HasDerivAt (fun s : ℝ => der w j (x + s • (Pi.single k 1 : Fin 3 → ℝ)))
        (sec w (x + t • (Pi.single k 1 : Fin 3 → ℝ)) k j) t ∧ sec w x k j = sec w x j k := by
  have hD : Differentiable ℝ (fderiv ℝ w) :=
    (hw.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hl : ∀ {f : (Fin 3 → ℝ) → ℍ[ℝ] × (Fin 3 → ℝ)}, Differentiable ℝ f →
      HasDerivAt (fun s : ℝ => f (x + s • (Pi.single k 1 : Fin 3 → ℝ)))
        (fderiv ℝ f (x + t • (Pi.single k 1 : Fin 3 → ℝ)) (Pi.single k 1)) t := fun {f} hf => by
    have := (hf (x + t • (Pi.single k 1 : Fin 3 → ℝ))).hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id t).smul_const (Pi.single k 1 : Fin 3 → ℝ)).const_add x)
    simpa [Function.comp_def] using this
  refine ⟨hl (hw.differentiable (by norm_num)),
    hl (hD.clm_apply (differentiable_const _)), ?_⟩
  have h1 : ∀ u v : Fin 3 → ℝ,
      fderiv ℝ (fun z => fderiv ℝ w z u) x v = fderiv ℝ (fderiv ℝ w) x v u := fun u v => by
    rw [fderiv_clm_apply (hD x) (differentiableAt_const u)]
    simp
  simp only [sec, show ∀ i, der w i = fun z => fderiv ℝ w z (Pi.single i 1) from fun _ => rfl, h1]
  exact (hw.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

/-- The flux of the gap identity along the `k`-th coordinate. -/
def flux (h : ℝ) (w : (Fin 3 → ℝ) → ℍ[ℝ] × (Fin 3 → ℝ)) (k : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  pairingValue (symbolAt k (w x)) (linearised h (w x) fun j => fderiv ℝ w x (Pi.single j 1)) -
    pairing (w x) (fderiv ℝ w x (Pi.single k 1))

/-- **The gap in divergence form**: `|P w|² = |∇w|² + h² |w|² + div`.  Integrated over a torus, or
over the cylinder, it bounds the `L²` norm of `P w` below by `h` times that of `w`. -/
theorem pairingValue_linearised_eq (hw : ContDiff ℝ 2 w) (x : Fin 3 → ℝ) :
    pairingValue (linearised h (w x) fun j => fderiv ℝ w x (Pi.single j 1))
        (linearised h (w x) fun j => fderiv ℝ w x (Pi.single j 1)) =
      ∑ k, pairing (fderiv ℝ w x (Pi.single k 1)) (fderiv ℝ w x (Pi.single k 1)) +
        h ^ 2 * pairing (w x) (w x) +
        ∑ k, deriv (fun t : ℝ => flux h w k (x + t • (Pi.single k 1 : Fin 3 → ℝ))) 0 := by
  have hk : ∀ k, deriv (fun t : ℝ => flux h w k (x + t • (Pi.single k 1 : Fin 3 → ℝ))) 0 =
      pairingValue (symbolAt k (der w k x)) (linearised h (w x) fun j => der w j x) +
        pairingValue (symbolAt k (w x)) (linearised h (der w k x) (sec w x k)) -
        (pairing (der w k x) (der w k x) + pairing (w x) (sec w x k k)) := fun k => by
    refine HasDerivAt.deriv ?_
    have h1 := fun j => hasDerivAt_field hw x k j 0
    have ha := (h1 0).1
    have hs : HasDerivAt (fun s : ℝ => symbolAt k (w (x + s • (Pi.single k 1 : Fin 3 → ℝ))))
        (symbolAt k (der w k (x + (0 : ℝ) • (Pi.single k 1 : Fin 3 → ℝ)))) 0 := by
      refine hasDerivAt_linearised (hasDerivAt_const 0 0) fun j => ?_
      rcases eq_or_ne j k with rfl | hj
      · simpa using ha
      · simp only [Pi.single_eq_of_ne hj]
        exact hasDerivAt_const 0 0
    have := (hasDerivAt_pairingValue hs (hasDerivAt_linearised (h := h) ha fun j => (h1 j).2.1)).sub
      (hasDerivAt_pairing ha (h1 k).2.1)
    simp only [zero_smul, add_zero] at this
    exact this
  rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  have e1 := pairing_adjoint_linearised (h := h) (u := w x) (du := fun j => der w j x)
    (S := sec w x) fun k l => (hasDerivAt_field hw x k l 0).2.2
  have e2 := pairingValue_linearised_self (h := h) (u := w x) (du := fun j => der w j x)
  simp only [der] at e1 e2 ⊢
  linarith

end Fields

end SeibergWitten.Cylinder
