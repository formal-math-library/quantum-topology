/-
The plane and the double of the group of affine motions of the line, as Lie groups.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# The plane and the double of the affine motions of the line

Translation groups, the group `Aff` of the motions `t ↦ exp a * t + b` and its double
`Aff ⋉ aff*`, with the homomorphisms and forms of two Manin triples on them and the derivatives
of these homomorphisms and of the conjugations.
-/

namespace PoissonLie.Examples

open scoped Manifold ContDiff

/-- The differential of a map of vector spaces, read on a group on one of them, is its
derivative. -/
theorem differential_eq {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : V → W} {L : V →L[ℝ] W} {z : V}
    (h : HasFDerivAt f L z) : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, W) f z : V →L[ℝ] W) = L :=
  h.hasMFDerivAt.mfderiv

/-! ### Real vector spaces as Lie groups -/

/-- The group of translations of a space `V`. -/
def Trans (V : Type*) : Type _ := V

namespace Trans

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

noncomputable instance : CommGroup (Trans V) :=
  inferInstanceAs (CommGroup (Multiplicative V))

instance : TopologicalSpace (Trans V) :=
  inferInstanceAs (TopologicalSpace V)

instance : ChartedSpace V (Trans V) :=
  inferInstanceAs (ChartedSpace V V)

instance : IsManifold 𝓘(ℝ, V) ∞ (Trans V) :=
  inferInstanceAs (IsManifold 𝓘(ℝ, V) ∞ V)

instance : LieGroup 𝓘(ℝ, V) ∞ (Trans V) where
  contMDiff_mul := by
    have h : ContDiff ℝ ∞ fun z : V × V => z.1 + z.2 := by fun_prop
    exact h.contMDiff.comp ((contMDiff_fst (M := V) (N := V)).prodMk_space contMDiff_snd)
  contMDiff_inv := by
    have h : ContDiff ℝ ∞ fun v : V => -v := by fun_prop
    exact h.contMDiff

instance : SimplyConnectedSpace (Trans V) :=
  inferInstanceAs (SimplyConnectedSpace V)

end Trans

/-- The hyperbolic form of the plane. -/
noncomputable def hyperbolic : LinearMap.BilinForm ℝ (ℝ × ℝ) :=
  LinearMap.mk₂ ℝ (fun p q => p.1 * q.2 + p.2 * q.1)
    (fun p p' q => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun c p q => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun p q q' => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun c p q => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

theorem hyperbolic_nondegenerate : hyperbolic.Nondegenerate := by
  refine ⟨fun x hx => Prod.ext ?_ ?_, fun x hx => Prod.ext ?_ ?_⟩
  · simpa [hyperbolic] using hx (0, 1)
  · simpa [hyperbolic] using hx (1, 0)
  · simpa [hyperbolic] using hx (0, 1)
  · simpa [hyperbolic] using hx (1, 0)

/-- The inclusion of the first axis in the plane. -/
def axis₁ : Trans ℝ →* Trans (ℝ × ℝ) :=
  AddMonoidHom.toMultiplicative (AddMonoidHom.inl ℝ ℝ)

/-- The inclusion of the second axis in the plane. -/
def axis₂ : Trans ℝ →* Trans (ℝ × ℝ) :=
  AddMonoidHom.toMultiplicative (AddMonoidHom.inr ℝ ℝ)

theorem differential_axis₁ :
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) axis₁ 1 :
    ℝ →L[ℝ] (ℝ × ℝ)) = ContinuousLinearMap.inl ℝ ℝ ℝ :=
  differential_eq (ContinuousLinearMap.inl ℝ ℝ ℝ).hasFDerivAt

theorem differential_axis₂ :
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) axis₂ 1 :
    ℝ →L[ℝ] (ℝ × ℝ)) = ContinuousLinearMap.inr ℝ ℝ ℝ :=
  differential_eq (ContinuousLinearMap.inr ℝ ℝ ℝ).hasFDerivAt

/-! ### The group of affine motions of the line -/

/-- The affine motions `t ↦ exp a * t + b` of the line, as pairs `(a, b)`. -/
def Aff : Type := ℝ × ℝ

namespace Aff

noncomputable instance : Group Aff where
  mul p q := ((p.1 + q.1, p.2 + Real.exp p.1 * q.2) : ℝ × ℝ)
  one := ((0, 0) : ℝ × ℝ)
  inv p := ((-p.1, -(Real.exp (-p.1) * p.2)) : ℝ × ℝ)
  mul_assoc p q r := by
    refine Prod.ext (add_assoc p.1 q.1 r.1) ?_
    show p.2 + Real.exp p.1 * q.2 + Real.exp (p.1 + q.1) * r.2 =
      p.2 + Real.exp p.1 * (q.2 + Real.exp q.1 * r.2)
    rw [Real.exp_add]
    ring
  one_mul p := by
    refine Prod.ext (zero_add p.1) ?_
    show 0 + Real.exp 0 * p.2 = p.2
    simp
  mul_one p := by
    refine Prod.ext (add_zero p.1) ?_
    show p.2 + Real.exp p.1 * 0 = p.2
    simp
  inv_mul_cancel p := by
    refine Prod.ext (neg_add_cancel p.1) ?_
    show -(Real.exp (-p.1) * p.2) + Real.exp (-p.1) * p.2 = 0
    simp

instance : TopologicalSpace Aff :=
  inferInstanceAs (TopologicalSpace (ℝ × ℝ))

instance : ChartedSpace (ℝ × ℝ) Aff :=
  inferInstanceAs (ChartedSpace (ℝ × ℝ) (ℝ × ℝ))

instance : IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ Aff :=
  inferInstanceAs (IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ (ℝ × ℝ))

instance : SimplyConnectedSpace Aff :=
  inferInstanceAs (SimplyConnectedSpace (ℝ × ℝ))

instance : LieGroup 𝓘(ℝ, ℝ × ℝ) ∞ Aff where
  contMDiff_mul := by
    have h : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
        (z.1.1 + z.2.1, z.1.2 + Real.exp z.1.1 * z.2.2) := by fun_prop
    exact h.contMDiff.comp ((contMDiff_fst (M := ℝ × ℝ) (N := ℝ × ℝ)).prodMk_space contMDiff_snd)
  contMDiff_inv := by
    have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => (-p.1, -(Real.exp (-p.1) * p.2)) := by fun_prop
    exact h.contMDiff

/-- The translation by `1`. -/
def shift : Aff := ((0, 1) : ℝ × ℝ)

/-- The differential at the neutral element of the conjugation by the translation by `1`. -/
theorem differential_conj (x : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun h : Aff => shift * h * shift⁻¹) 1 :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) x =
      (x.1, x.2 - x.1) := by
  have hd := (hasFDerivAt_fst (𝕜 := ℝ) (p := ((0, 0) : ℝ × ℝ))).prodMk
    (((hasFDerivAt_snd (𝕜 := ℝ) (p := ((0, 0) : ℝ × ℝ))).const_add (1 : ℝ)).sub
      (hasFDerivAt_fst (𝕜 := ℝ) (p := ((0, 0) : ℝ × ℝ))).exp)
  have he : (fun p : ℝ × ℝ => (((0 + p.1 + -0, 1 + Real.exp 0 * p.2 +
      Real.exp (0 + p.1) * -(Real.exp (-0) * 1)) : ℝ × ℝ))) =
      fun p => (p.1, 1 + p.2 - Real.exp p.1) := by
    funext p
    simp [sub_eq_add_neg]
  refine (DFunLike.congr_fun (differential_eq
    (f := fun p : ℝ × ℝ => (((0 + p.1 + -0, 1 + Real.exp 0 * p.2 +
      Real.exp (0 + p.1) * -(Real.exp (-0) * 1)) : ℝ × ℝ))) (he ▸ hd)) x).trans ?_
  simp
  try rfl

end Aff

/-! ### The double of the group of affine motions -/

/-- The double `Aff ⋉ aff*`: a motion `(a, b)` and a linear form `(u, v)` on the Lie algebra, in
the coordinates `(a, b, u, v)`. -/
def AffDouble : Type := ℝ × ℝ × ℝ × ℝ

namespace AffDouble

/-- The product of the double, on coordinates. -/
noncomputable def mulFun (p q : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (p.1 + q.1, p.2.1 + Real.exp p.1 * q.2.1,
    p.2.2.1 + (q.2.2.1 + Real.exp (-p.1) * p.2.1 * q.2.2.2),
    p.2.2.2 + Real.exp (-p.1) * q.2.2.2)

/-- The inverse of the double, on coordinates. -/
noncomputable def invFun (p : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (-p.1, -(Real.exp (-p.1) * p.2.1), -p.2.2.1 + p.2.1 * p.2.2.2,
    -(Real.exp p.1 * p.2.2.2))

noncomputable instance : Group AffDouble where
  mul p q := mulFun p q
  one := ((0, 0, 0, 0) : ℝ × ℝ × ℝ × ℝ)
  inv p := invFun p
  mul_assoc p q r := by
    show mulFun (mulFun p q) r = mulFun p (mulFun q r)
    simp only [mulFun, neg_add_rev, Real.exp_add, Real.exp_neg, Prod.mk.injEq]
    refine ⟨add_assoc _ _ _, ?_, ?_, ?_⟩ <;> field_simp <;> ring
  one_mul p := by
    show mulFun (0, 0, 0, 0) p = p
    simp [mulFun]
    rfl
  mul_one p := by
    show mulFun p (0, 0, 0, 0) = p
    simp [mulFun]
    rfl
  inv_mul_cancel p := by
    show mulFun (invFun p) p = (0, 0, 0, 0)
    simp only [mulFun, invFun, neg_neg, Prod.mk.injEq]
    refine ⟨neg_add_cancel _, by ring, ?_, by ring⟩
    have : Real.exp p.1 * Real.exp (-p.1) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination -(p.2.1 * p.2.2.2) * this

instance : TopologicalSpace AffDouble :=
  inferInstanceAs (TopologicalSpace (ℝ × ℝ × ℝ × ℝ))

instance : ChartedSpace (ℝ × ℝ × ℝ × ℝ) AffDouble :=
  inferInstanceAs (ChartedSpace (ℝ × ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ × ℝ))

instance : IsManifold 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) ∞ AffDouble :=
  inferInstanceAs (IsManifold 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) ∞ (ℝ × ℝ × ℝ × ℝ))

instance : SimplyConnectedSpace AffDouble :=
  inferInstanceAs (SimplyConnectedSpace (ℝ × ℝ × ℝ × ℝ))

instance : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) ∞ AffDouble where
  contMDiff_mul := by
    have h : ContDiff ℝ ∞ fun z : (ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) => mulFun z.1 z.2 := by
      unfold mulFun; fun_prop
    exact h.contMDiff.comp ((contMDiff_fst (M := ℝ × ℝ × ℝ × ℝ)
      (N := ℝ × ℝ × ℝ × ℝ)).prodMk_space contMDiff_snd)
  contMDiff_inv := by
    have h : ContDiff ℝ ∞ invFun := by unfold invFun; fun_prop
    exact h.contMDiff

/-- The conjugation by `g`, on coordinates. -/
theorem conj_eq (g p : ℝ × ℝ × ℝ × ℝ) :
    mulFun (mulFun g p) (invFun g) =
      (p.1, g.2.1 + Real.exp g.1 * p.2.1 - Real.exp p.1 * g.2.1,
        g.2.2.1 + (p.2.2.1 + Real.exp (-g.1) * g.2.1 * p.2.2.2) +
          (-g.2.2.1 - (g.2.1 + Real.exp g.1 * p.2.1 - Real.exp p.1 * g.2.1) *
            (Real.exp (-p.1) * g.2.2.2)),
        g.2.2.2 + Real.exp (-g.1) * p.2.2.2 - Real.exp (-p.1) * g.2.2.2) := by
  simp only [mulFun, invFun, neg_add_rev, Real.exp_add, Real.exp_neg, Prod.mk.injEq]
  refine ⟨by ring, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- The differential of the conjugation by `g` at the neutral element. -/
theorem differential_conj (g : AffDouble) (x : ℝ × ℝ × ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) (fun h : AffDouble => g * h * g⁻¹) 1 :
    (ℝ × ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ × ℝ)) x =
      (x.1, Real.exp g.1 * x.2.1 - g.2.1 * x.1,
        x.2.2.1 + Real.exp (-g.1) * g.2.1 * x.2.2.2 -
          g.2.2.2 * (Real.exp g.1 * x.2.1 - g.2.1 * x.1),
        Real.exp (-g.1) * x.2.2.2 + g.2.2.2 * x.1) := by
  obtain ⟨a, b, u, v⟩ := g
  have h0 := hasFDerivAt_fst (𝕜 := ℝ) (p := ((0, 0, 0, 0) : ℝ × ℝ × ℝ × ℝ))
  have h1 := hasFDerivAt_fst.comp ((0, 0, 0, 0) : ℝ × ℝ × ℝ × ℝ) (hasFDerivAt_snd (𝕜 := ℝ))
  have h23 := hasFDerivAt_snd.comp ((0, 0, 0, 0) : ℝ × ℝ × ℝ × ℝ) (hasFDerivAt_snd (𝕜 := ℝ))
  have h2 := hasFDerivAt_fst.comp ((0, 0, 0, 0) : ℝ × ℝ × ℝ × ℝ) h23
  have h3 := hasFDerivAt_snd.comp ((0, 0, 0, 0) : ℝ × ℝ × ℝ × ℝ) h23
  have hc := ((h1.const_mul (Real.exp a)).const_add b).sub (h0.exp.mul_const b)
  have hu := ((h2.add (h3.const_mul (Real.exp (-a) * b))).const_add u).add
    ((hc.mul (h0.neg.exp.mul_const v)).const_sub (-u))
  have hv := ((h3.const_mul (Real.exp (-a))).const_add v).sub (h0.neg.exp.mul_const v)
  have hd : HasFDerivAt (fun p : ℝ × ℝ × ℝ × ℝ =>
      mulFun (mulFun (a, b, u, v) p) (invFun (a, b, u, v))) _ (0, 0, 0, 0) :=
    (h0.prodMk (hc.prodMk (hu.prodMk hv))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p => conj_eq _ p)
  refine (DFunLike.congr_fun (differential_eq hd) x).trans ?_
  dsimp
  simp
  refine (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · rfl
  · exact (sub_eq_add_neg _ _).symm
  · rfl

/-- The pairing of `aff` with its dual, as a form on the Lie algebra of the double. -/
noncomputable def form : LinearMap.BilinForm ℝ (ℝ × ℝ × ℝ × ℝ) :=
  LinearMap.mk₂ ℝ (fun p q => p.1 * q.2.2.1 + p.2.1 * q.2.2.2 + p.2.2.1 * q.1 + p.2.2.2 * q.2.1)
    (fun p p' q => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun c p q => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun p q q' => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun c p q => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

/-- The homomorphism of `Aff` onto the motions. -/
noncomputable def incl : Aff →* AffDouble :=
  MonoidHom.mk' (fun p => ((p.1, p.2, 0, 0) : ℝ × ℝ × ℝ × ℝ)) fun p q => by
    show (p.1 + q.1, p.2 + Real.exp p.1 * q.2, (0 : ℝ), (0 : ℝ)) =
      mulFun (p.1, p.2, 0, 0) (q.1, q.2, 0, 0)
    simp [mulFun]

/-- The homomorphism of `Aff` onto the graph of the cocycle of the form `(0, 1)`. -/
noncomputable def incl' : Aff →* AffDouble :=
  MonoidHom.mk' (fun p =>
    ((p.1, p.2, Real.exp (-p.1) * p.2, Real.exp (-p.1) - 1) : ℝ × ℝ × ℝ × ℝ)) fun p q => by
    show (p.1 + q.1, p.2 + Real.exp p.1 * q.2,
      Real.exp (-(p.1 + q.1)) * (p.2 + Real.exp p.1 * q.2), Real.exp (-(p.1 + q.1)) - 1) =
      mulFun (p.1, p.2, Real.exp (-p.1) * p.2, Real.exp (-p.1) - 1)
        (q.1, q.2, Real.exp (-q.1) * q.2, Real.exp (-q.1) - 1)
    simp only [mulFun, neg_add_rev, Real.exp_add, Real.exp_neg, Prod.mk.injEq]
    refine ⟨trivial, trivial, ?_, ?_⟩ <;> field_simp <;> ring

theorem differential_incl (x : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) incl 1 :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ × ℝ)) x = (x.1, x.2, 0, 0) := by
  refine (DFunLike.congr_fun (differential_eq (f := fun p : ℝ × ℝ => (p.1, p.2, (0 : ℝ), (0 : ℝ)))
    (z := (0, 0)) (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk
      ((hasFDerivAt_const (0 : ℝ) _).prodMk (hasFDerivAt_const (0 : ℝ) _))))) x).trans ?_
  simp
  try rfl

theorem differential_incl' (x : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) incl' 1 :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ × ℝ)) x = (x.1, x.2, x.2, -x.1) := by
  have he := (hasFDerivAt_fst (𝕜 := ℝ) (p := ((0, 0) : ℝ × ℝ))).neg.exp
  refine (DFunLike.congr_fun (differential_eq
    (f := fun p : ℝ × ℝ => (p.1, p.2, Real.exp (-p.1) * p.2, Real.exp (-p.1) - 1))
    (z := (0, 0)) (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk
      ((he.mul hasFDerivAt_snd).prodMk (he.sub_const 1))))) x).trans ?_
  simp
  try rfl

end AffDouble

end PoissonLie.Examples
