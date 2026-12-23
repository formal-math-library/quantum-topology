/-
The orientation of a determinant line that is given by a basis of solutions of the extended
equation.
-/
import Canon.Lemmas.Supplements.DeterminantLine.Transport
import Canon.Lemmas.FurtherProofs.SingularSigns.ReadBorders

/-!
# Orientations given by solutions of an extended equation

Let the vectors `ψ₁, …, ψₘ` span the cokernel of the linear map `D`.  The solutions `(u, v)` of the
equation `D u + ∑ vⱼ ψⱼ = 0` form a space `W` with the exact sequence
`0 → ker D → W → ℝᵐ → coker D → 0`.  So a basis of `W` orients the determinant line
`det (ker D) ⊗ (det (coker D))^*`.

## Main definitions

* `Supplements.DeterminantLine.extendedKernel`: the space `W`.
* `Supplements.DeterminantLine.IsGivenBy`: the orientation given by a basis of `W`.

## Main results

* `Supplements.DeterminantLine.isGivenBy_iff`: equations induce the orientation that is given by
  solutions on which they are positive.
* `Supplements.DeterminantLine.isInducedBy_gen`: equations alone orient the determinant line of a
  map that is onto by a basis of the kernel on which they are positive.
-/

open SingularInstanton Module Set
open FloerAnalysis.Orientation (relSign_eq_sign_lastMap)
open FurtherNotions.OrientationTransport (gen)

noncomputable section

namespace Supplements.DeterminantLine

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {D : U → T} {m n : ℕ}
  {hD : IsLinearMap ℝ fun u : U0 => D u} {ψ : Fin m → T} {Q : U → Fin n → ℝ}
  {M : Matrix (Fin n) (Fin m) ℝ}

variable (hD ψ) in
/-- The solutions `(u, v)` of the equation `D u + ∑ vⱼ ψⱼ = 0`. -/
def extendedKernel : Submodule ℝ (U0 × (Fin m → ℝ)) :=
  LinearMap.ker ((IsLinearMap.mk' _ hD).coprod (Fintype.linearCombination ℝ ψ))

theorem mem_extendedKernel {x : U0 × (Fin m → ℝ)} :
    x ∈ extendedKernel hD ψ ↔ D x.1 + ∑ j, x.2 j • ψ j = 0 :=
  Iff.rfl

/-- The equations of a framing are coordinates of the solutions. -/
theorem exists_equiv_extendedKernel
    (hf : Border.IsFraming (⟨m, n, ψ, Q, M⟩ : Border U T) D U0 T0 Q0) :
    ∃ E : extendedKernel hD ψ ≃ₗ[ℝ] (Fin n → ℝ), ∀ x, E x = Q x.1.1 + M.mulVec x.1.2 := by
  let E : extendedKernel hD ψ →ₗ[ℝ] Fin n → ℝ :=
    (LinearMap.coprod { toFun := fun u : U0 => Q u
                        map_add' := fun u v => hf.2.2.1 u u.2 v v.2
                        map_smul' := fun c u => hf.2.2.2.1 c u u.2 } M.mulVecLin) ∘ₗ
      (extendedKernel hD ψ).subtype
  refine ⟨.ofBijective E ((Function.bijective_iff_existsUnique E).2 fun y => ?_), fun x => rfl⟩
  obtain ⟨⟨u, p⟩, ⟨hu, hx⟩, h⟩ := ((Border.isFraming_mk_iff _ _ _).1 hf).2.2.2.2 0 T0.zero_mem y
  refine ⟨⟨(⟨u, hu⟩, p), congrArg Prod.fst hx⟩, congrArg Prod.snd hx, fun x hxy => ?_⟩
  have h1 := h (x.1.1, x.1.2) ⟨x.1.1.2, Prod.ext x.2 hxy⟩
  exact Subtype.ext (Prod.ext (Subtype.ext (congrArg Prod.fst h1)) (congrArg Prod.snd h1 :))

/-- **The orientation given by solutions** `e₁, …, eₙ` of the equation `D u + ∑ vⱼ ψⱼ = 0` that are
a basis of the space `W` of its solutions.  The line `det (ker D) ⊗ (det (coker D))^*` is
`det W ⊗ (det ℝᵐ)^*`, and `o` is the orientation of this basis and the standard basis of `ℝᵐ`: it is
induced by equations that have a positive determinant on `e₁, …, eₙ`. -/
def IsGivenBy (ψ : Fin m → T) (e : Fin n → U0 × (Fin m → ℝ)) (o : Ray ℝ (Line hD T0)) : Prop :=
  (∀ i, D (e i).1 + ∑ j, (e i).2 j • ψ j = 0) ∧
    ∃ (Q : U → Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ),
      Border.IsFraming (⟨m, n, ψ, Q, M⟩ : Border U T) D U0 T0 univ ∧
        0 < (Matrix.of fun i j => (Q (e j).1 + M.mulVec (e j).2) i).det ∧
          IsInducedBy ⟨m, n, ψ, Q, M⟩ o

/-- **Equations induce the orientation** that is given by solutions on which they have a positive
determinant. -/
theorem isGivenBy_iff (hf : Border.IsFraming (⟨m, n, ψ, Q, M⟩ : Border U T) D U0 T0 Q0)
    {e : Fin n → U0 × (Fin m → ℝ)} (he : ∀ i, D (e i).1 + ∑ j, (e i).2 j • ψ j = 0)
    (h : 0 < (Matrix.of fun i j => (Q (e j).1 + M.mulVec (e j).2) i).det)
    {o : Ray ℝ (Line hD T0)} : IsGivenBy ψ e o ↔ IsInducedBy ⟨m, n, ψ, Q, M⟩ o := by
  replace hf : Border.IsFraming (⟨m, n, ψ, Q, M⟩ : Border U T) D U0 T0 univ :=
    ⟨hf.1, fun _ => trivial, hf.2.2⟩
  refine ⟨fun ⟨_, Q', M', hf', h', ho⟩ => ?_, fun ho => ⟨he, Q, M, hf, h, ho⟩⟩
  obtain ⟨E, hE⟩ := exists_equiv_extendedKernel (hD := hD) hf
  obtain ⟨E', hE'⟩ := exists_equiv_extendedKernel (hD := hD) hf'
  set X := Matrix.of fun i j => (Q (e j).1 + M.mulVec (e j).2) i
  let A := (E.symm.trans E').toLinearMap
  have h1 : A.toMatrix' * X = Matrix.of fun i j => (Q' (e j).1 + M'.mulVec (e j).2) i := by
    ext i j
    have h2 : X.col j = E ⟨e j, he j⟩ := (hE ⟨e j, he j⟩).symm
    change A.toMatrix'.mulVec (X.col j) i = _
    rw [h2, LinearMap.toMatrix'_mulVec]
    exact (congrFun (congrArg E' (E.symm_apply_apply _)) i).trans (congrFun (hE' _) i)
  rw [← h1, Matrix.det_mul, LinearMap.det_toMatrix'] at h'
  have h2 : relSign D (U0 : Set U) T0 univ (⟨m, n, ψ, Q', M'⟩ : Border U T)
      ⟨m, n, ψ, Q, M⟩ = 1 := by
    refine (relSign_eq_sign_lastMap (b := ⟨m, n, ψ, Q', M'⟩) hD
      (A := LinearMap.toContinuousLinearMap A) hf' hf fun u p hu => ?_).trans ?_
    · exact (hE' ⟨(u, p), hu⟩).symm.trans ((congrArg E' (E.symm_apply_apply _)).symm.trans
        (congrArg A (hE ⟨(u, p), hu⟩)))
    · rw [ContinuousLinearMap.det, LinearMap.coe_toContinuousLinearMap,
        sign_pos (pos_of_mul_pos_left h' h.le)]
      rfl
  simpa using (isInducedBy_smul_iff hf' hf ho 1).2 (by simpa using h2)

/-- **Equations without added vectors** give the determinant line of a map that is onto the
orientation `k₁ ∧ ⋯ ∧ kₙ` for each basis `k` of the kernel on which they have a positive
determinant.  The cokernel has the empty basis `c`. -/
theorem isInducedBy_gen {ψ : Fin 0 → T} {M : Matrix (Fin n) (Fin 0) ℝ}
    {k : Basis (Fin n) ℝ (kernel hD)} {c : Basis (Fin 0) ℝ (T0 ⧸ image hD T0)}
    (h : 0 < (Matrix.of fun i j => Q (k j : U0) i).det) (h0 : gen k c ≠ 0) :
    IsInducedBy (⟨0, n, ψ, Q, M⟩ : Border U T) (rayOfNeZero ℝ (gen k c) h0) := by
  have e {m : ℕ} (u : Fin m → Fin m → ℝ) (v : Fin 0 → Fin m → ℝ) : Fin.append u v = u :=
    funext fun i => Fin.append_left u v i
  have h1 (u : Fin 0 → Fin 0 → ℝ) (v : Fin 0 → Fin 0 → ℝ) (w : Fin 0 → Fin n → ℝ) :
      0 < (Matrix.of (Fin.append u v)).det *
        (Matrix.of (Fin.append (fun l => Q (k l : U0)) w)).det := by
    rw [e, e, Matrix.det_fin_zero, one_mul, ← Matrix.det_transpose]
    exact h
  exact ⟨n, 0, 0, ψ, Q, M, k, c, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, rfl,
    fun i => i.elim0, fun i => i.elim0, smul_ne_zero (h1 _ _ _).ne' h0,
    (ray_eq_iff _ _).2 (SameRay.sameRay_pos_smul_right _ (h1 _ _ _))⟩

end Supplements.DeterminantLine

end
