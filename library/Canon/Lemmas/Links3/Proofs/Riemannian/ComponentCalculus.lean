import Canon.Lemmas.Riemannian.Coordinate.Defs
import Canon.Lemmas.Riemannian.Tensor.SmoothAlgebra
import Canon.Lemmas.Riemannian.Tensor.Symbols
import Canon.Published3.Riemannian.ConnectionCurvature
import Canon.Published3.Riemannian.ConnectionDerivative

/-!
# Curvature and covariant derivatives in components

The proofs compute with the components of a connection and of tensors in any commutative algebra
with derivations `d i`, so that the same formulas serve for families of metrics too. For the algebra
of smooth functions on an open subset `U` of `ℝⁿ` and the partial derivatives these are the official
notions in coordinates.

## Main results

* `Published3.Links.ComponentCalculus.curv_eq`: the curvature `TensorCalc.curv` is
  `Published3.Riemannian.connectionCurvature`.
* `Published3.Links.ComponentCalculus.covCurv_eq`: its covariant derivative `TensorCalc.covCurv` is
  `Published3.Riemannian.connectionCurvatureDeriv`.
* `Published3.Links.ComponentCalculus.cov_eq`: the covariant derivative `TensorCalc.cov` of a tensor
  is `Published3.Riemannian.connectionDerivative`.
* `Published3.Links.ComponentCalculus.exists_sameSymbols`, `sameSymbols_smoothFun`: every connection
  of the proofs is given by symbols of the official form, and every smooth official one by symbols
  of the proofs.
-/

open Riemannian.Coord TensorCalc
open scoped ContDiff

namespace Published3.Links.ComponentCalculus

variable {n : ℕ} {U : Set (Space n)} (hU : IsOpen U)

/-- The partial derivatives of the smooth functions on an open set. -/
noncomputable abbrev partials (i : Fin n) : Derivation ℝ (smoothAlgebra U) (smoothAlgebra U) :=
  dirDeriv hU.uniqueDiffOn (vec i)

/-- Symbols that are smooth functions on `U` and symbols in coordinates have the same components:
`Γ i j l` is the component `l` of `Γ'(e_i, e_j)`. -/
def SameSymbols (Γ : Fin n → Fin n → Fin n → smoothAlgebra U)
    (Γ' : Space n → Space n →ₗ[ℝ] Space n →ₗ[ℝ] Space n) : Prop :=
  ∀ (p : U) (i j l : Fin n), evalAt p (Γ i j l) = Γ' p (vec i) (vec j) l

/-- The value of a partial derivative. -/
theorem evalAt_partials {f : smoothAlgebra U} {F : Space n → ℝ} (h : ∀ p : U, evalAt p f = F p)
    (p : U) (i : Fin n) : evalAt p (partials hU i f) = fderiv ℝ F p (vec i) := by
  rw [evalAt_dirDeriv, fderivWithin_of_isOpen hU p.2]
  exact pd_congr (Filter.eventually_of_mem (hU.mem_nhds p.2) fun w hw =>
    (extendZero_of_mem f.1 hw).trans (h ⟨w, hw⟩)) i

include hU in
/-- A function whose values on `U` are those of an element of the algebra is differentiable. -/
theorem differentiableAt_of_evalAt {f : smoothAlgebra U} {F : Space n → ℝ}
    (h : ∀ p : U, evalAt p f = F p) (p : U) : DifferentiableAt ℝ F p :=
  differentiableAt_of_contDiffOn hU ((contDiffOn_extendZero f).congr fun w hw =>
    ((extendZero_of_mem f.1 hw).trans (h ⟨w, hw⟩)).symm) p.2

/-- A component of the derivative of a map to `ℝⁿ`. -/
theorem fderiv_component {F : Space n → Space n} {y : Space n} (hF : DifferentiableAt ℝ F y)
    (v : Space n) (l : Fin n) : fderiv ℝ F y v l = fderiv ℝ (fun z => F z l) y v := by
  have h := ((EuclideanSpace.proj l : Space n →L[ℝ] ℝ).hasFDerivAt.comp y hF.hasFDerivAt).fderiv
  exact (congrArg (· v) h).symm

/-- A linear map in components. -/
theorem linear_component {L : Space n → Space n} (hL : IsLinearMap ℝ L) (x : Space n) (l : Fin n) :
    L x l = ∑ m, x m * L (vec m) l := by
  have h : L x = ∑ m, x m • L (vec m) := by
    conv_lhs => rw [← sum_smul_vec x]
    exact (map_sum (hL.mk' L) _ _).trans (Finset.sum_congr rfl fun m _ => hL.map_smul _ _)
  rw [h]
  simp

variable {Γ : Fin n → Fin n → Fin n → smoothAlgebra U}
  {Γ' : Space n → Space n →ₗ[ℝ] Space n →ₗ[ℝ] Space n}

include hU in
/-- The symbols in coordinates are differentiable on `U`. -/
theorem SameSymbols.differentiableAt (h : SameSymbols Γ Γ') (p : U) (u v : Space n) :
    DifferentiableAt ℝ (fun z => Γ' z u v) p := by
  refine differentiableAt_euclidean.2 fun l => ?_
  have e : (fun z => Γ' z u v l) = fun z => ∑ i, ∑ j, u i * (v j * Γ' z (vec i) (vec j) l) := by
    funext z
    rw [linear_component (L := fun u => Γ' z u v) ⟨by simp, by simp⟩]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [linear_component (Γ' z (vec i)).isLinear, Finset.mul_sum]
  rw [e]
  exact .fun_sum fun i _ => .fun_sum fun j _ =>
    ((differentiableAt_of_evalAt hU (fun q => h q i j l) p).const_mul _).const_mul _

/-- The derivatives of the symbols agree. -/
theorem SameSymbols.evalAt_partials (h : SameSymbols Γ Γ') (p : U) (a i j l : Fin n) :
    evalAt p (partials hU a (Γ i j l)) =
      fderiv ℝ (fun z => Γ' z (vec i) (vec j) l) p (vec a) :=
  ComponentCalculus.evalAt_partials hU (F := fun z => Γ' z (vec i) (vec j) l) (fun q => h q i j l)
    p a

/-- **Curvature.** The two curvature tensors of a connection have the same components. -/
theorem curv_eq (h : SameSymbols Γ Γ') (p : U) (i j k l : Fin n) :
    evalAt p (curv (partials hU) Γ i j k l) =
      Riemannian.connectionCurvature (fun y u v => Γ' y u v) p (vec i) (vec j) (vec k) l := by
  have h0 : ∀ a b, Γ' p (vec a) (Γ' p (vec b) (vec k)) l =
      ∑ m, Γ' p (vec a) (vec m) l * Γ' p (vec b) (vec k) m := fun a b => by
    rw [linear_component (Γ' p (vec a)).isLinear]
    exact Finset.sum_congr rfl fun m _ => mul_comm _ _
  simp only [curv, Riemannian.connectionCurvature, map_add, map_sub, map_sum, map_mul,
    h.evalAt_partials hU, h p, PiLp.add_apply, PiLp.sub_apply,
    fderiv_component (h.differentiableAt hU p _ _), h0, Finset.sum_sub_distrib]
  ring

include hU in
/-- The curvature is linear in each vector. -/
theorem isLinearMap_curvature (h : SameSymbols Γ Γ') (p : U) (u v w : Space n) :
    IsLinearMap ℝ (fun x => Riemannian.connectionCurvature (fun y a b => Γ' y a b) p x v w) ∧
    IsLinearMap ℝ (fun x => Riemannian.connectionCurvature (fun y a b => Γ' y a b) p u x w) ∧
    IsLinearMap ℝ (fun x => Riemannian.connectionCurvature (fun y a b => Γ' y a b) p u v x) := by
  have hd := h.differentiableAt hU p
  refine ⟨⟨fun x x' => ?_, fun c x => ?_⟩, ⟨fun x x' => ?_, fun c x => ?_⟩,
    ⟨fun x x' => ?_, fun c x => ?_⟩⟩ <;>
  simp only [Riemannian.connectionCurvature, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, fderiv_fun_add (hd _ _) (hd _ _), fderiv_fun_const_smul (hd _ _),
    _root_.add_apply, _root_.smul_apply, smul_add, smul_sub] <;>
  abel

/-- **Covariant derivative of the curvature.** The two have the same components. -/
theorem covCurv_eq (h : SameSymbols Γ Γ') (p : U) (a i j k l : Fin n) :
    evalAt p (covCurv (partials hU) Γ a i j k l) =
      Riemannian.connectionCurvatureDeriv (fun y u v => Γ' y u v) p (vec a) (vec i) (vec j) (vec k)
        l := by
  set R := Riemannian.connectionCurvature fun y u v => Γ' y u v with hR
  have hc : ∀ b c d m, evalAt p (curv (partials hU) Γ b c d m) = R p (vec b) (vec c) (vec d) m :=
    curv_eq hU h p
  have hd : DifferentiableAt ℝ (fun z => R z (vec i) (vec j) (vec k)) p :=
    differentiableAt_euclidean.2 fun m =>
      differentiableAt_of_evalAt hU (fun q => curv_eq hU h q i j k m) p
  have h0 : evalAt p (partials hU a (curv (partials hU) Γ i j k l)) =
      fderiv ℝ (fun z => R z (vec i) (vec j) (vec k)) p (vec a) l := by
    rw [fderiv_component hd]
    exact evalAt_partials hU (F := fun z => R z (vec i) (vec j) (vec k) l)
      (fun q => curv_eq hU h q i j k l) p a
  have h1 : R p (Γ' p (vec a) (vec i)) (vec j) (vec k) l =
      ∑ m, Γ' p (vec a) (vec i) m * R p (vec m) (vec j) (vec k) l :=
    linear_component (isLinearMap_curvature hU h p 0 (vec j) (vec k)).1 _ l
  have h2 : R p (vec i) (Γ' p (vec a) (vec j)) (vec k) l =
      ∑ m, Γ' p (vec a) (vec j) m * R p (vec i) (vec m) (vec k) l :=
    linear_component (isLinearMap_curvature hU h p (vec i) 0 (vec k)).2.1 _ l
  have h3 : R p (vec i) (vec j) (Γ' p (vec a) (vec k)) l =
      ∑ m, Γ' p (vec a) (vec k) m * R p (vec i) (vec j) (vec m) l :=
    linear_component (isLinearMap_curvature hU h p (vec i) (vec j) 0).2.2 _ l
  simp only [covCurv, Riemannian.connectionCurvatureDeriv, map_add, map_sub, map_sum, map_mul, h0,
    h p, PiLp.add_apply, PiLp.sub_apply, hc, ← hR, h1, h2, h3,
    linear_component (Γ' p (vec a)).isLinear (R p (vec i) (vec j) (vec k)),
    mul_comm (R p (vec i) (vec j) (vec k) _)]
  ring

/-- **Covariant derivative of a tensor.** If a tensor of the proofs has the components `S` on `U`,
then its covariant derivative has those of the covariant derivative of `S`. -/
theorem cov_eq (h : SameSymbols Γ Γ') {m : ℕ} {T : (Fin m → Fin n) → smoothAlgebra U}
    {S : Riemannian.CovariantTensor n m} (hS : ∀ (q : U) I, evalAt q (T I) = S I q) (p : U)
    (i : Fin n) (I : Fin m → Fin n) :
    evalAt p (cov (partials hU) Γ T (cons i I)) =
      Riemannian.connectionDerivative (fun y u v => Γ' y u v) S (Fin.cons i I) p := by
  simp only [cov_cons, Riemannian.connectionDerivative, map_sub, map_sum, map_mul, h p, hS p,
    evalAt_partials hU (fun q => hS q I), Fin.cons_zero, Fin.tail_cons]

/-- **Existence.** Every connection of the proofs is given by symbols of the official form. -/
theorem exists_sameSymbols (Γ : Fin n → Fin n → Fin n → smoothAlgebra U) :
    ∃ Γ' : Space n → Space n →ₗ[ℝ] Space n →ₗ[ℝ] Space n, SameSymbols Γ Γ' := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  refine ⟨fun y => b.constr ℝ fun i => b.constr ℝ fun j =>
    WithLp.toLp 2 fun l => extendZero (Γ i j l).1 y, fun p i j l => ?_⟩
  have hb : ∀ i, vec i = b i := fun i => by simp [b]
  rw [hb, hb, b.constr_basis, b.constr_basis]
  exact (extendZero_coe _ p).symm

/-- Official symbols with smooth components are symbols of the proofs. -/
theorem sameSymbols_smoothFun
    (hΓ' : ∀ i j l, ContDiffOn ℝ ∞ (fun y => Γ' y (vec i) (vec j) l) U) :
    SameSymbols (fun i j l => smoothFun _ (hΓ' i j l)) Γ' :=
  fun _ _ _ _ => rfl

end Published3.Links.ComponentCalculus
