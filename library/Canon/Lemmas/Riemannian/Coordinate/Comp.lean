/-
Tensors of arbitrary rank in coordinates, by their components.
-/
import Canon.Lemmas.Riemannian.Coordinate.PartialDeriv

/-!
# Covariant tensors of any rank in index notation

* `Riemannian.Coord.Comp n m`: the components of a covariant `m`-tensor on a domain of `ℝⁿ`.
* `Riemannian.Coord.cov`, `covIter`: the covariant derivative, new index first, and its iterates.
* `Riemannian.Coord.compInner`, `compSq`: the inner product and squared norm given by the metric.
* `Riemannian.Coord.rmComp`, `ricComp`, `tfRic`: curvature, Ricci and traceless Ricci tensor.
* `Riemannian.Coord.derivSq g k`, `tfSq g`: `|∇^k Rm|²` and `|Ric - (R/n) g|²`.
* `Riemannian.Coord.IsFlowOn G I U`: a Ricci flow of metrics in coordinates on `U`.
-/

open scoped ContDiff Topology
open Set

namespace Riemannian

namespace Coord

variable {n m : ℕ}

/-- The components of a covariant `m`-tensor in coordinates. -/
abbrev Comp (n m : ℕ) := (Fin m → Fin n) → Space n → ℝ

variable (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ)

/-- The covariant derivative of an `m`-tensor; the first index is the direction. -/
noncomputable def cov (S : Comp n m) : Comp n (m + 1) := fun a y =>
  pd (a 0) (S (Fin.tail a)) y -
    ∑ s, ∑ l, gamma g l (a 0) (Fin.tail a s) y * S (Function.update (Fin.tail a) s l) y

/-- The iterated covariant derivative `∇^k S`. -/
noncomputable def covIter : (k : ℕ) → Comp n m → Comp n (m + k)
  | 0, S => S
  | k + 1, S => cov g (covIter k S)

/-- The inner product of two tensors of the same rank. -/
noncomputable def compInner (S S' : Comp n m) (y : Space n) : ℝ :=
  ∑ a, ∑ b, (∏ s, ginv g (a s) (b s) y) * (S a y * S' b y)

/-- The squared norm of a tensor. -/
noncomputable def compSq (S : Comp n m) (y : Space n) : ℝ := compInner g S S y

/-- The curvature tensor with all indices down, `R_ijkl = R_ijk^p g_pl`. -/
noncomputable def rmComp : Comp n 4 := fun a y =>
  ∑ p, riem g (a 0) (a 1) (a 2) p y * gram g y p (a 3)

/-- The Ricci tensor as a two-tensor in components. -/
noncomputable def ricComp : Comp n 2 := fun a y => ric g (a 0) (a 1) y

/-- The traceless part `Ric - (R/n) g` of the Ricci tensor. -/
noncomputable def tfRic : Comp n 2 := fun a y =>
  ric g (a 0) (a 1) y - scal g y / n * gram g y (a 0) (a 1)

/-- The function `|∇^k Rm|²`. -/
noncomputable def derivSq (k : ℕ) : Space n → ℝ := compSq g (covIter g k (rmComp g))

/-- The function `|Ric - (R/n) g|²`. -/
noncomputable def tfSq : Space n → ℝ := compSq g (tfRic g)

/-- A Ricci flow of metrics in coordinates: metrics on `U`, smooth in time and space together,
with `∂g/∂t = -2 Ric` in components. -/
structure IsFlowOn (G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (I : Set ℝ)
    (U : Set (Space n)) : Prop where
  /-- Each time gives a metric. -/
  isMetricOn : ∀ t, IsMetricOn (G t) U
  /-- The coefficients are smooth in time and space together. -/
  contDiffOn : ContDiffOn ℝ ∞ (fun p : ℝ × Space n => G p.1 p.2) (I ×ˢ U)
  /-- The equation of the flow. -/
  hasDerivWithinAt : ∀ t ∈ I, ∀ y ∈ U, ∀ i j,
    HasDerivWithinAt (fun s => gram (G s) y i j) (-2 * ric (G t) i j y) I t

variable {g} {U : Set (Space n)} {S S' : Comp n m}

/-- One step of the iteration. -/
theorem covIter_succ (k : ℕ) (S : Comp n m) : covIter g (k + 1) S = cov g (covIter g k S) := rfl

/-- The covariant derivative of smooth components is smooth. -/
theorem contDiffOn_cov (hg : IsMetricOn g U) (hS : ∀ a, ContDiffOn ℝ ∞ (S a) U)
    (a : Fin (m + 1) → Fin n) : ContDiffOn ℝ ∞ (cov g S a) U :=
  (contDiffOn_pd hg.isOpen (hS _) _).sub <| ContDiffOn.sum fun _ _ => ContDiffOn.sum fun _ _ =>
    (contDiffOn_gamma hg _ _ _).mul (hS _)

/-- The iterated covariant derivatives of smooth components are smooth. -/
theorem contDiffOn_covIter (hg : IsMetricOn g U) (hS : ∀ a, ContDiffOn ℝ ∞ (S a) U) :
    ∀ (k : ℕ) (a : Fin (m + k) → Fin n), ContDiffOn ℝ ∞ (covIter g k S a) U
  | 0, a => hS a
  | k + 1, a => contDiffOn_cov hg (contDiffOn_covIter hg hS k) a

/-- The inner product of smooth components is smooth. -/
theorem contDiffOn_compInner (hg : IsMetricOn g U) (hS : ∀ a, ContDiffOn ℝ ∞ (S a) U)
    (hS' : ∀ a, ContDiffOn ℝ ∞ (S' a) U) : ContDiffOn ℝ ∞ (compInner g S S') U :=
  ContDiffOn.sum fun _ _ => ContDiffOn.sum fun _ _ =>
    (contDiffOn_prod fun _ _ => contDiffOn_ginv hg _ _).mul ((hS _).mul (hS' _))

/-- The lowered curvature tensor is smooth. -/
theorem contDiffOn_rmComp (hg : IsMetricOn g U) (a : Fin 4 → Fin n) :
    ContDiffOn ℝ ∞ (rmComp g a) U :=
  ContDiffOn.sum fun _ _ => (contDiffOn_riem hg _ _ _ _).mul (contDiffOn_gram hg _ _)

/-- The Ricci components are smooth. -/
theorem contDiffOn_ricComp (hg : IsMetricOn g U) (a : Fin 2 → Fin n) :
    ContDiffOn ℝ ∞ (ricComp g a) U :=
  contDiffOn_ric hg _ _

/-- The traceless Ricci components are smooth. -/
theorem contDiffOn_tfRic (hg : IsMetricOn g U) (a : Fin 2 → Fin n) :
    ContDiffOn ℝ ∞ (tfRic g a) U :=
  (contDiffOn_ric hg _ _).sub (((contDiffOn_scal hg).div_const _).mul (contDiffOn_gram hg _ _))

/-- The function `|∇^k Rm|²` is smooth. -/
theorem contDiffOn_derivSq (hg : IsMetricOn g U) (k : ℕ) : ContDiffOn ℝ ∞ (derivSq g k) U :=
  contDiffOn_compInner hg (contDiffOn_covIter hg (contDiffOn_rmComp hg) k)
    (contDiffOn_covIter hg (contDiffOn_rmComp hg) k)

/-- The function `|Ric - (R/n) g|²` is smooth. -/
theorem contDiffOn_tfSq (hg : IsMetricOn g U) : ContDiffOn ℝ ∞ (tfSq g) U :=
  contDiffOn_compInner hg (contDiffOn_tfRic hg) (contDiffOn_tfRic hg)

end Coord

end Riemannian
