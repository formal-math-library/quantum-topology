/-
Curvature tensors of a limit of metrics.
-/
import Canon.Lemmas.Gauge.Patching.GaugeLimit
import Canon.Lemmas.Riemannian.Surgery.Compactness.RicciJet

/-!
# Convergence of curvature tensors

When metrics in coordinates converge with all derivatives near a point, so do their inverses,
their Christoffel symbols, the components of every iterated covariant derivative of the curvature
tensor, and hence the functions `R` and `|∇^k Rm|²`.

* `Riemannian.Coord.tendstoNear_scal`
* `Riemannian.Coord.tendstoNear_derivSq`
-/

open Set Filter
open scoped Topology ContDiff
open SmoothConvergence (TendstoNear tendstoNear_const)

set_option maxSynthPendingDepth 4

noncomputable section

namespace Riemannian.Coord

variable {ι : Type*} {l : Filter ι} {n : ℕ} {x : Space n}

section Real

variable {f h : ι → Space n → ℝ} {f₀ h₀ : Space n → ℝ}

/-- A constant function is its own limit. -/
theorem tendstoNear_const_real (c : ℝ) : TendstoNear l (fun _ _ => c) (fun _ => c) x :=
  tendstoNear_const isOpen_univ (mem_univ x) contDiffOn_const

/-- Sums converge. -/
theorem tendstoNear_add (hf : TendstoNear l f f₀ x) (hh : TendstoNear l h h₀ x) :
    TendstoNear l (fun i y => f i y + h i y) (fun y => f₀ y + h₀ y) x :=
  (hf.prodMk hh).comp isOpen_univ (Φ := fun p : ℝ × ℝ => p.1 + p.2)
    (contDiff_fst.add contDiff_snd).contDiffOn (mem_univ _)

/-- Differences converge. -/
theorem tendstoNear_sub (hf : TendstoNear l f f₀ x) (hh : TendstoNear l h h₀ x) :
    TendstoNear l (fun i y => f i y - h i y) (fun y => f₀ y - h₀ y) x :=
  (hf.prodMk hh).comp isOpen_univ (Φ := fun p : ℝ × ℝ => p.1 - p.2)
    (contDiff_fst.sub contDiff_snd).contDiffOn (mem_univ _)

/-- Products converge. -/
theorem tendstoNear_mul (hf : TendstoNear l f f₀ x) (hh : TendstoNear l h h₀ x) :
    TendstoNear l (fun i y => f i y * h i y) (fun y => f₀ y * h₀ y) x :=
  (hf.prodMk hh).comp isOpen_univ (Φ := fun p : ℝ × ℝ => p.1 * p.2)
    (contDiff_fst.mul contDiff_snd).contDiffOn (mem_univ _)

/-- Finite sums converge. -/
theorem tendstoNear_sum {α : Type*} (s : Finset α) {F : α → ι → Space n → ℝ}
    {F₀ : α → Space n → ℝ} (hF : ∀ a ∈ s, TendstoNear l (F a) (F₀ a) x) :
    TendstoNear l (fun i y => ∑ a ∈ s, F a i y) (fun y => ∑ a ∈ s, F₀ a y) x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using tendstoNear_const_real 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact tendstoNear_add (hF a (Finset.mem_insert_self a s))
      (ih fun b hb => hF b (Finset.mem_insert_of_mem hb))

/-- Finite products converge. -/
theorem tendstoNear_prod {α : Type*} (s : Finset α) {F : α → ι → Space n → ℝ}
    {F₀ : α → Space n → ℝ} (hF : ∀ a ∈ s, TendstoNear l (F a) (F₀ a) x) :
    TendstoNear l (fun i y => ∏ a ∈ s, F a i y) (fun y => ∏ a ∈ s, F₀ a y) x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using tendstoNear_const_real 1
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact tendstoNear_mul (hF a (Finset.mem_insert_self a s))
      (ih fun b hb => hF b (Finset.mem_insert_of_mem hb))

/-- Partial derivatives converge. -/
theorem tendstoNear_pd (a : Fin n) (hf : TendstoNear l f f₀ x) :
    TendstoNear l (fun i => pd a (f i)) (pd a f₀) x :=
  hf.fderiv.comp isOpen_univ (Φ := fun L : Space n →L[ℝ] ℝ => L (vec a))
    (contDiff_id.clm_apply contDiff_const).contDiffOn (mem_univ _)

end Real

section Metric

variable {G : ι → Space n → Form n} {g : Space n → Form n} {U : Set (Space n)}
  (h : TendstoNear l G g x) (hG : ∀ᶠ i in l, IsMetricOn (G i) U) (hg : IsMetricOn g U) (hx : x ∈ U)
include h

/-- The components of the metrics converge. -/
theorem tendstoNear_gram (p q : Fin n) :
    TendstoNear l (fun i y => gram (G i) y p q) (fun y => gram g y p q) x :=
  h.comp isOpen_univ (Φ := fun A : Form n => formMatrix A p q) (contDiff_formMatrix p q).contDiffOn
    (mem_univ _)

include hg hx

/-- The components of the inverses converge. -/
theorem tendstoNear_ginv (p q : Fin n) :
    TendstoNear l (fun i => ginv (G i) p q) (ginv g p q) x :=
  h.comp (isOpen_formDomain n) (Φ := fun A : Form n => (formMatrix A)⁻¹ p q)
    (contDiffOn_inv_formMatrix p q) (det_gram_pos hg hx).ne'

include hG

/-- The Christoffel symbols converge. -/
theorem tendstoNear_gamma (k a b : Fin n) :
    TendstoNear l (fun i => gamma (G i) k a b) (gamma g k a b) x := by
  have h1 := (h.prodMk h.fderiv).comp ((isOpen_formDomain n).prod isOpen_univ)
    (Φ := fun J : Form n × (Space n →L[ℝ] Form n) => gammaOfJet J k a b)
    (contDiffOn_pi.1 (contDiffOn_pi.1 (contDiffOn_pi.1 contDiffOn_gammaOfJet k) a) b)
    ⟨(det_gram_pos hg hx).ne', mem_univ _⟩
  exact h1.congr (hg.isOpen.mem_nhds hx)
    (hG.mono fun i hi y hy => congrFun (congrFun (congrFun (gammaVal_eq hi hy) k) a) b)
    fun y hy => congrFun (congrFun (congrFun (gammaVal_eq hg hy) k) a) b

/-- The components of the curvature converge. -/
theorem tendstoNear_riem (a b c d : Fin n) :
    TendstoNear l (fun i => riem (G i) a b c d) (riem g a b c d) x := by
  have hΓ := tendstoNear_gamma h hG hg hx
  refine (tendstoNear_sub (tendstoNear_add (tendstoNear_sub (tendstoNear_pd a (hΓ d b c))
      (tendstoNear_pd b (hΓ d a c)))
    (tendstoNear_sum Finset.univ fun m _ => tendstoNear_mul (hΓ d a m) (hΓ m b c)))
    (tendstoNear_sum Finset.univ fun m _ => tendstoNear_mul (hΓ d b m) (hΓ m a c))).congr
      (hg.isOpen.mem_nhds hx) (hG.mono fun i hi y hy => riem_eq hi hy a b c d)
      fun y hy => riem_eq hg hy a b c d

/-- The scalar curvatures converge with all derivatives. -/
theorem tendstoNear_scal : TendstoNear l (fun i => scal (G i)) (scal g) x :=
  tendstoNear_sum Finset.univ fun p _ => tendstoNear_sum Finset.univ fun q _ =>
    tendstoNear_mul (tendstoNear_ginv h hg hx p q)
      (tendstoNear_sum Finset.univ fun m _ => tendstoNear_riem h hG hg hx m p q m)

/-- Covariant derivatives of convergent tensors converge. -/
theorem tendstoNear_covIter {m : ℕ} {S : ι → Comp n m} {S₀ : Comp n m}
    (hS : ∀ a, TendstoNear l (fun i => S i a) (S₀ a) x) :
    ∀ (k : ℕ) (a : Fin (m + k) → Fin n),
      TendstoNear l (fun i => covIter (G i) k (S i) a) (covIter g k S₀ a) x
  | 0, a => hS a
  | k + 1, a => tendstoNear_sub (tendstoNear_pd _ (tendstoNear_covIter hS k _))
      (tendstoNear_sum Finset.univ fun s _ => tendstoNear_sum Finset.univ fun p _ =>
        tendstoNear_mul (tendstoNear_gamma h hG hg hx p _ _) (tendstoNear_covIter hS k _))

/-- The functions `|∇^k Rm|²` converge. -/
theorem tendstoNear_derivSq (k : ℕ) :
    TendstoNear l (fun i => derivSq (G i) k) (derivSq g k) x := by
  have hS : ∀ a : Fin (4 + k) → Fin n, TendstoNear l
      (fun i => covIter (G i) k (rmComp (G i)) a) (covIter g k (rmComp g) a) x :=
    tendstoNear_covIter h hG hg hx (fun a => tendstoNear_sum Finset.univ fun p _ =>
      tendstoNear_mul (tendstoNear_riem h hG hg hx _ _ _ p) (tendstoNear_gram h p _)) k
  exact tendstoNear_sum Finset.univ fun a _ => tendstoNear_sum Finset.univ fun b _ =>
    tendstoNear_mul (tendstoNear_prod Finset.univ fun s _ => tendstoNear_ginv h hg hx _ _)
      (tendstoNear_mul (hS a) (hS b))

end Metric

end Riemannian.Coord

end
