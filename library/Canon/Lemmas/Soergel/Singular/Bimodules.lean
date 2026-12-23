/-
Complexes of graded bimodules as complexes of modules over two polynomial rings.
-/
import Canon.Lemmas.Soergel.Singular.PolynomialAction

/-!
# Complexes of graded bimodules over polynomial rings

A `Soergel.GradedBimoduleComplex` is given by the operators of the variables.  It is the same as a
complex of graded bimodules over the two polynomial rings, in the sense of Mathlib's modules, and
the tensor product over the middle ring is Mathlib's.

## Main results

* `Soergel.GradedBimoduleComplex.exists_module`: the two polynomial rings act.
* `Soergel.GradedBimoduleComplex.exists_equiv_iff`: the data that arise are the complexes of graded
  bimodules.
* `Soergel.GradedBimoduleComplex.exists_equiv_tensor`: the tensor product.
-/

open MvPolynomial

noncomputable section

namespace Soergel.GradedBimoduleComplex

variable {k : Type} [CommRing k] {ι κ μ : Type} {wl : ι → ℤ} {wm : κ → ℤ} {wr : μ → ℤ}

/-- The two polynomial rings act on a complex of graded bimodules, the variables by their
operators. -/
theorem exists_module (M : GradedBimoduleComplex k wl wm) :
    ∃ (_ : Module (MvPolynomial ι k) M.carrier) (_ : Module (MvPolynomial κ k) M.carrier),
      IsScalarTower k (MvPolynomial ι k) M.carrier ∧
      IsScalarTower k (MvPolynomial κ k) M.carrier ∧
      (∀ i m, (X i : MvPolynomial ι k) • m = M.xl i m) ∧
      ∀ j m, (X j : MvPolynomial κ k) • m = M.xr j m := by
  refine ⟨Module.compHom M.carrier M.leftAct.toRingHom, Module.compHom M.carrier
    M.rightAct.toRingHom, ?_, ?_, fun i m => LinearMap.congr_fun (M.leftAct_X i) m,
    fun j m => LinearMap.congr_fun (M.rightAct_X j) m⟩
  · let _ : Module (MvPolynomial ι k) M.carrier := Module.compHom M.carrier M.leftAct.toRingHom
    exact ⟨fun c p m => LinearMap.congr_fun (map_smul M.leftAct c p) m⟩
  · let _ : Module (MvPolynomial κ k) M.carrier := Module.compHom M.carrier M.rightAct.toRingHom
    exact ⟨fun c p m => LinearMap.congr_fun (map_smul M.rightAct c p) m⟩

variable {V : Type} [AddCommGroup V] [Module k V] [Module (MvPolynomial ι k) V]
  [IsScalarTower k (MvPolynomial ι k) V] [Module (MvPolynomial κ k) V]
  [IsScalarTower k (MvPolynomial κ k) V]

/-- **Complexes of graded bimodules.**  A module over two polynomial rings with a bigrading and an
endomorphism comes from a `GradedBimoduleComplex` exactly when it is a complex of graded bimodules:
the two actions commute, homogeneous polynomials raise the internal degree by their own, and the
endomorphism is linear over both rings, keeps the internal degree, raises the homological degree by
one and squares to zero. -/
theorem exists_equiv_iff (P : ℤ × ℤ → Submodule k V) (D : V →ₗ[k] V) :
    (∃ (M : GradedBimoduleComplex k wl wm) (e : M.carrier ≃ₗ[k] V),
      (∀ i m, e (M.xl i m) = (X i : MvPolynomial ι k) • e m) ∧
      (∀ j m, e (M.xr j m) = (X j : MvPolynomial κ k) • e m) ∧
      (∀ a b m, e m ∈ P (a, b) ↔ m ∈ M.piece a b) ∧ ∀ m, e (M.d m) = D (e m)) ↔
    (∀ (p : MvPolynomial ι k) (q : MvPolynomial κ k) (v : V), p • q • v = q • p • v) ∧
      DirectSum.IsInternal P ∧
      (∀ (p : MvPolynomial ι k) c, IsWeightedHomogeneous wl p c →
        ∀ a b, ∀ v ∈ P (a, b), p • v ∈ P (a + c, b)) ∧
      (∀ (q : MvPolynomial κ k) c, IsWeightedHomogeneous wm q c →
        ∀ a b, ∀ v ∈ P (a, b), q • v ∈ P (a + c, b)) ∧
      (∀ (p : MvPolynomial ι k) v, D (p • v) = p • D v) ∧
      (∀ (q : MvPolynomial κ k) v, D (q • v) = q • D v) ∧
      (∀ a b, ∀ v ∈ P (a, b), D v ∈ P (a, b + 1)) ∧ ∀ v, D (D v) = 0 := by
  constructor
  · rintro ⟨M, e, hl, hr, hP, hD⟩
    have hL : ∀ (p : MvPolynomial ι k) m, e (M.leftAct p m) = p • e m := fun p => by
      induction p using MvPolynomial.induction_on with
      | C c => exact fun m => by rw [leftAct, varAct_C, map_smul, ← algebraMap_eq, algebraMap_smul]
      | add p q hp hq =>
        exact fun m => by rw [map_add, LinearMap.add_apply, map_add, hp, hq, add_smul]
      | mul_X p i hp =>
        exact fun m => by rw [map_mul, leftAct_X, Module.End.mul_apply, hp, hl, mul_smul]
    have hR : ∀ (p : MvPolynomial κ k) m, e (M.rightAct p m) = p • e m := fun p => by
      induction p using MvPolynomial.induction_on with
      | C c =>
        exact fun m => by rw [rightAct, varAct_C, map_smul, ← algebraMap_eq, algebraMap_smul]
      | add p q hp hq =>
        exact fun m => by rw [map_add, LinearMap.add_apply, map_add, hp, hq, add_smul]
      | mul_X p j hp =>
        exact fun m => by rw [map_mul, rightAct_X, Module.End.mul_apply, hp, hr, mul_smul]
    refine ⟨fun p q v => ?_, ?_, fun p c hp a b v hv => ?_, fun q c hq a b v hv => ?_,
      fun p v => ?_, fun q v => ?_, fun a b v hv => ?_, fun v => ?_⟩
    · obtain ⟨m, rfl⟩ := e.surjective v
      rw [← hR, ← hL, leftAct_rightAct, hR, hL]
    · convert! Internal.isInternal_map _ M.isInternal e.toLinearMap e.surjective fun i v hv => ?_
        using 1
      · refine funext fun s => Submodule.ext fun v => ?_
        obtain ⟨m, rfl⟩ := e.surjective v
        exact (hP s.1 s.2 m).trans (e.injective.mem_set_image (s := (M.piece s.1 s.2 : Set _))).symm
      · rw [(map_eq_zero_iff e.toLinearMap e.injective).1 hv, map_zero]
        exact zero_mem _
    all_goals obtain ⟨m, rfl⟩ := e.surjective v
    · rw [← hL, hP]
      exact M.leftAct_mem hp ((hP a b m).1 hv)
    · rw [← hR, hP]
      exact M.rightAct_mem hq ((hP a b m).1 hv)
    · rw [← hL, ← hD, d_leftAct, hL, hD]
    · rw [← hR, ← hD, d_rightAct, hR, hD]
    · rw [← hD, hP]
      exact M.d_mem a b m ((hP a b m).1 hv)
    · rw [← hD, ← hD, ← LinearMap.comp_apply, M.d_comp_d, LinearMap.zero_apply, map_zero]
  · rintro ⟨hc, hi, hl, hr, hDl, hDr, hD, hDD⟩
    exact ⟨{
      carrier := V
      xl := fun i => Algebra.lsmul k k V (X i : MvPolynomial ι k)
      xr := fun j => Algebra.lsmul k k V (X j : MvPolynomial κ k)
      xl_comm := fun i j => LinearMap.ext fun v => smul_comm (X i : MvPolynomial ι k) (X j) v
      xr_comm := fun i j => LinearMap.ext fun v => smul_comm (X i : MvPolynomial κ k) (X j) v
      xl_xr_comm := fun i j => LinearMap.ext (hc (X i) (X j))
      piece := fun a b => P (a, b)
      isInternal := hi
      xl_mem := fun i => hl _ _ (isWeightedHomogeneous_X k wl i)
      xr_mem := fun j => hr _ _ (isWeightedHomogeneous_X k wm j)
      d := D
      d_xl := fun i => LinearMap.ext (hDl (X i))
      d_xr := fun j => LinearMap.ext (hDr (X j))
      d_mem := hD
      d_comp_d := LinearMap.ext hDD }, LinearEquiv.refl k V, fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ _ => Iff.rfl, fun _ => rfl⟩

/-- **The tensor product** of two complexes of graded bimodules is Mathlib's tensor product over the
polynomial ring in the middle variables. -/
theorem exists_equiv_tensor (M : GradedBimoduleComplex k wl wm)
    (N : GradedBimoduleComplex k wm wr) :
    letI := Module.compHom M.carrier M.rightAct.toRingHom
    letI := Module.compHom N.carrier N.leftAct.toRingHom
    ∃ e : (M.tensor N).carrier ≃+ TensorProduct (MvPolynomial κ k) M.carrier N.carrier,
      ∀ m n, e (tmul M N m n) = TensorProduct.tmul _ m n := by
  let A := MvPolynomial κ k
  let _ : Module A M.carrier := Module.compHom M.carrier M.rightAct.toRingHom
  let _ : Module A N.carrier := Module.compHom N.carrier N.leftAct.toRingHom
  have hM : ∀ (c : k) (m : M.carrier), (C c : A) • m = c • m := fun c m => varAct_C _ M.xr_comm c m
  have hN : ∀ (c : k) (n : N.carrier), (C c : A) • n = c • n := fun c n => varAct_C _ N.xl_comm c n
  let g : TensorProduct A M.carrier N.carrier →+ (M.tensor N).carrier :=
    TensorProduct.liftAddHom
      (AddMonoidHom.mk' (fun m => (tmulₗ M N m).toAddMonoidHom) fun m m' => by
        rw [map_add]
        rfl) fun p m n => M.tmul_rightAct N p m n
  let f₀ : TensorProduct k M.carrier N.carrier →+ TensorProduct A M.carrier N.carrier :=
    TensorProduct.liftAddHom
      (AddMonoidHom.mk' (fun m => (TensorProduct.mk A M.carrier N.carrier m).toAddMonoidHom)
        fun m m' => by
          rw [map_add]
          rfl) fun c m n => by
      change TensorProduct.tmul A (c • m) n = TensorProduct.tmul A m (c • n)
      rw [← hM, ← hN, TensorProduct.smul_tmul]
  have hf₀ : ∀ t ∈ tensorKer M N, ∀ c : k, f₀ (c • t) = 0 := fun t ht => by
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨j, m, n, rfl⟩ := ht
      intro c
      rw [smul_sub, TensorProduct.smul_tmul', TensorProduct.smul_tmul', map_sub, sub_eq_zero,
        ← map_smul]
      change TensorProduct.tmul A (M.xr j (c • m)) n = TensorProduct.tmul A (c • m) (N.xl j n)
      rw [← rightAct_X, ← leftAct_X]
      exact TensorProduct.smul_tmul (X j : A) (c • m) n
    | zero => exact fun c => by rw [smul_zero, map_zero]
    | add s t _ _ hs ht => exact fun c => by rw [smul_add, map_add, hs, ht, add_zero]
    | smul r t _ ht => exact fun c => by rw [smul_smul, ht]
  let f : (M.tensor N).carrier →+ TensorProduct A M.carrier N.carrier :=
    QuotientAddGroup.lift (tensorKer M N).toAddSubgroup f₀ fun t ht => by
      rw [AddMonoidHom.mem_ker, ← one_smul k t, hf₀ t ht]
  refine ⟨⟨⟨f, g, fun t => ?_, fun t => ?_⟩, f.map_add⟩, fun m n => rfl⟩
  · let π : TensorProduct k M.carrier N.carrier →+ (M.tensor N).carrier :=
      (tensorKer M N).mkQ.toAddMonoidHom
    obtain ⟨t, rfl⟩ : ∃ s, π s = t := (tensorKer M N).mkQ_surjective t
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero]
    | tmul m n => rfl
    | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]
  · induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul m n => rfl
    | add s t hs ht => rw [map_add, map_add, hs, ht]

end Soergel.GradedBimoduleComplex

end
