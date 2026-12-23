/-
Generic perturbations of curves by cubic polynomials: the transversality toolkit.
-/
import Canon.Lemmas.Reidemeister.ParametricTransversality
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Generic perturbations by cubic polynomials

A family of curves `(p, s) ↦ m (p, s)` in a finite-dimensional space `V`, depending on a
parameter `p`, is perturbed to `(p, s) ↦ m (p, s) + ω (p, s) • (w₀ + s w₁ + s² w₂ + s³ w₃)` with a
weight function `ω` and four vectors `w₀, …, w₃` of `V`.  Since a cubic polynomial takes arbitrary
values at four different points, the values of the perturbed family at up to four points with
different curve parameters, where the weight does not vanish, can be moved independently by the
choice of `w`.  Parametric transversality then shows that for almost every `w` a system of
equations on such values of the perturbed family with more equations than unknowns has no
solution.

## Main results

* `Skein.Homotopy.Generic.ae_ne_zero_of_affine`: parametric transversality for families
  depending affinely on the parameter.
* `Skein.Homotopy.Generic.exists_poly_eq`: cubic interpolation at up to four points.
* `Skein.Homotopy.Generic.ae_nodes_ne`: the values of the perturbed family at up to four points
  in general position.
* `Skein.Homotopy.Generic.ae_deriv_ne_zero`: the perturbed curves are immersed.
-/

open MeasureTheory Set Filter Topology Module

noncomputable section

namespace Skein.Homotopy.Generic

section Affine

variable {W X Y : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
/-- The family `(w, x) ↦ B x + G (w, x)`, where `G` is linear in `w`, is differentiable at the
points over the open set `Ω` on which `B` is continuously differentiable. -/
theorem differentiableAt_affine {Ω : Set X} (hΩ : IsOpen Ω) {B : X → Y}
    (hB : ContDiffOn ℝ 1 B Ω) {G : W × X → Y} (hG : ContDiff ℝ 1 G) {w : W} {x : X}
    (hx : x ∈ Ω) : DifferentiableAt ℝ (fun z : W × X => B z.2 + G z) (w, x) := by
  have h1 : DifferentiableAt ℝ B x :=
    (hB.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hx)
  have h2 : DifferentiableAt ℝ (fun z : W × X => B z.2) (w, x) :=
    DifferentiableAt.comp (w, x) (g := B) (f := Prod.snd) h1 differentiableAt_snd
  exact h2.add (hG.differentiable one_ne_zero).differentiableAt

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
/-- The derivative in the parameter direction of a family `(w, x) ↦ B x + G (w, x)` with `G`
linear in `w` is `G` itself. -/
theorem fderiv_affine_inl {Ω : Set X} (hΩ : IsOpen Ω) {B : X → Y} (hB : ContDiffOn ℝ 1 B Ω)
    {G : W × X → Y} (hG : ContDiff ℝ 1 G) (hlin : ∀ x, IsLinearMap ℝ fun w => G (w, x))
    {w : W} {x : X} (hx : x ∈ Ω) (δ : W) :
    fderiv ℝ (fun z : W × X => B z.2 + G z) (w, x) (δ, 0) = G (δ, x) := by
  have hd := (differentiableAt_affine hΩ hB hG (w := w) hx).hasFDerivAt
  have h1 : HasDerivAt (fun τ : ℝ => ((w + τ • δ, x) : W × X)) (δ, 0) 0 := by
    have h2 : HasDerivAt (fun τ : ℝ => w + τ • δ) δ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const δ).const_add w
    exact h2.prodMk (hasDerivAt_const 0 x)
  have h3 : HasDerivAt (fun τ : ℝ => B x + G (w + τ • δ, x))
      (fderiv ℝ (fun z : W × X => B z.2 + G z) (w, x) (δ, 0)) 0 := by
    have h4 := HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) (f := fun τ : ℝ => ((w + τ • δ, x) : W × X))
      (l := fun z : W × X => B z.2 + G z) (by simpa using hd) h1
    exact h4
  have h5 : HasDerivAt (fun τ : ℝ => B x + G (w + τ • δ, x)) (G (δ, x)) 0 := by
    have h6 : (fun τ : ℝ => B x + G (w + τ • δ, x)) = fun τ : ℝ => (B x + G (w, x)) + τ • G (δ, x) := by
      funext τ
      rw [(hlin x).map_add, (hlin x).map_smul, add_assoc]
    rw [h6]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (G (δ, x))).const_add (B x + G (w, x))
  exact h3.unique h5

variable [MeasurableSpace W] [BorelSpace W]

/-- **Parametric transversality for affine families, excess of equations.**  Let
`g (w, x) = B x + G (w, x)` with `G` linear and onto in the parameter `w`, for all `x` in the open
set `Ω`.  If `x` has fewer coordinates than the target, then for almost every `w` the map
`g (w, ·)` has no zero in `Ω`. -/
theorem ae_ne_zero_of_affine (μ : Measure W) [μ.IsAddHaarMeasure] {Ω : Set X} (hΩ : IsOpen Ω)
    {B : X → Y} (hB : ContDiffOn ℝ 1 B Ω) {G : W × X → Y} (hG : ContDiff ℝ 1 G)
    (hlin : ∀ x, IsLinearMap ℝ fun w => G (w, x))
    (hsurj : ∀ x ∈ Ω, Function.Surjective fun w => G (w, x))
    (hXY : finrank ℝ X < finrank ℝ Y) : ∀ᵐ w ∂μ, ∀ x ∈ Ω, B x + G (w, x) ≠ 0 := by
  have hg : ContDiffOn ℝ 1 (fun z : W × X => B z.2 + G z) (univ ×ˢ Ω) :=
    (hB.comp contDiff_snd.contDiffOn fun z hz => hz.2).add hG.contDiffOn
  have h := ParamTransversality.ae_ne_zero μ (isOpen_univ.prod hΩ) hg hXY (by
    rintro ⟨w, x⟩ hz -
    intro y
    obtain ⟨δ, hδ⟩ := hsurj x hz.2 y
    refine ⟨δ, ?_⟩
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      fderiv_affine_inl hΩ hB hG hlin hz.2]
    exact hδ)
  filter_upwards [h] with w hw x hx
  exact hw x ⟨mem_univ _, hx⟩

end Affine

/-! ### Cubic polynomial curves -/

section Poly

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The cubic polynomial curve `s ↦ w₀ + s w₁ + s² w₂ + s³ w₃` with vector coefficients `w`. -/
def poly (w : Fin 4 → V) (s : ℝ) : V :=
  ∑ k : Fin 4, s ^ (k : ℕ) • w k

/-- The derivative `s ↦ w₁ + 2 s w₂ + 3 s² w₃` of the cubic polynomial curve with coefficients
`w`. -/
def dpoly (w : Fin 4 → V) (s : ℝ) : V :=
  ∑ k : Fin 4, ((k : ℕ) * s ^ ((k : ℕ) - 1)) • w k

/-- The polynomial curve is additive in its coefficients. -/
theorem poly_add (w w' : Fin 4 → V) (s : ℝ) : poly (w + w') s = poly w s + poly w' s := by
  simp only [poly, Pi.add_apply, smul_add, Finset.sum_add_distrib]

/-- The polynomial curve is homogeneous in its coefficients. -/
theorem poly_smul (c : ℝ) (w : Fin 4 → V) (s : ℝ) : poly (c • w) s = c • poly w s := by
  simp only [poly, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _

/-- The derivative of the polynomial curve is additive in its coefficients. -/
theorem dpoly_add (w w' : Fin 4 → V) (s : ℝ) : dpoly (w + w') s = dpoly w s + dpoly w' s := by
  simp only [dpoly, Pi.add_apply, smul_add, Finset.sum_add_distrib]

/-- The derivative of the polynomial curve is homogeneous in its coefficients. -/
theorem dpoly_smul (c : ℝ) (w : Fin 4 → V) (s : ℝ) : dpoly (c • w) s = c • dpoly w s := by
  simp only [dpoly, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _

/-- The polynomial curve is smooth in its coefficients and its parameter together. -/
theorem contDiff_poly {n : WithTop ℕ∞} :
    ContDiff ℝ n fun z : (Fin 4 → V) × ℝ => poly z.1 z.2 := by
  unfold poly
  refine ContDiff.sum fun k _ => ?_
  exact (contDiff_snd.pow _).smul ((contDiff_apply ℝ V k).comp contDiff_fst)

/-- The derivative of the polynomial curve is smooth in its coefficients and its parameter
together. -/
theorem contDiff_dpoly {n : WithTop ℕ∞} :
    ContDiff ℝ n fun z : (Fin 4 → V) × ℝ => dpoly z.1 z.2 := by
  unfold dpoly
  refine ContDiff.sum fun k _ => ?_
  exact (contDiff_const.mul (contDiff_snd.pow _)).smul ((contDiff_apply ℝ V k).comp contDiff_fst)

/-- The derivative of the polynomial curve. -/
theorem hasDerivAt_poly (w : Fin 4 → V) (s : ℝ) : HasDerivAt (poly w) (dpoly w s) s := by
  unfold poly dpoly
  have h : ∀ k ∈ (Finset.univ : Finset (Fin 4)), HasDerivAt (fun t : ℝ => t ^ (k : ℕ) • w k)
      (((k : ℕ) * s ^ ((k : ℕ) - 1)) • w k) s := fun k _ =>
    (hasDerivAt_pow (k : ℕ) s).smul_const (w k)
  have h2 := HasDerivAt.fun_sum h
  exact h2

/-- **Cubic interpolation.**  A cubic polynomial curve takes prescribed values at up to four
different parameters. -/
theorem exists_poly_eq {k : ℕ} (hk : k ≤ 4) {s : Fin k → ℝ} (hs : Function.Injective s)
    (z : Fin k → V) : ∃ w : Fin 4 → V, ∀ i, poly w (s i) = z i := by
  classical
  refine ⟨fun j => ∑ i, (Lagrange.basis Finset.univ s i).coeff (j : ℕ) • z i, fun i₀ => ?_⟩
  have hdeg : ∀ i, (Lagrange.basis Finset.univ s i).natDegree < 4 := by
    intro i
    rw [Lagrange.natDegree_basis hs.injOn (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin]
    have := i.2
    omega
  have h1 : ∀ t : ℝ, poly (fun j : Fin 4 => ∑ i, (Lagrange.basis Finset.univ s i).coeff (j : ℕ) • z i)
      t = ∑ i, (Lagrange.basis Finset.univ s i).eval t • z i := by
    intro t
    unfold poly
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_smul, Polynomial.eval_eq_sum_range' (hdeg i) t,
      ← Fin.sum_univ_eq_sum_range (fun j => (Lagrange.basis Finset.univ s i).coeff j * t ^ j) 4]
    congr 1
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [h1, Finset.sum_eq_single i₀]
  · rw [Lagrange.eval_basis_self hs.injOn (Finset.mem_univ i₀), one_smul]
  · intro i _ hi
    rw [Lagrange.eval_basis_of_ne hi (Finset.mem_univ i₀), zero_smul]
  · intro h
    exact absurd (Finset.mem_univ i₀) h

end Poly

/-! ### Values at several nodes -/

section Nodes

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {U X' Y : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The family of curves `(p, s) ↦ m (p, s)` perturbed by the weight `ω` times the cubic
polynomial curve with coefficients `w`. -/
def pert (m : U × ℝ → V) (ω : U × ℝ → ℝ) (w : Fin 4 → V) (q : U × ℝ) : V :=
  m q + ω q • poly w q.2

/-- The set of configurations `(p, s, x')` of a parameter `p`, nodes `s i` with nonvanishing
weights `ω (p, s i)` and different from each other, and a point `x'` of `Ω'`. -/
def nodeSet (k : ℕ) (ω : U × ℝ → ℝ) (Ω' : Set X') : Set (U × (Fin k → ℝ) × X') :=
  {x | (∀ i, ω (x.1, x.2.1 i) ≠ 0) ∧ Function.Injective x.2.1 ∧ x.2.2 ∈ Ω'}

/-- The unperturbed part of the system of equations `Λ (values at the nodes) = B' x'`. -/
def nodeBase {k : ℕ} (m : U × ℝ → V) (B' : X' → Y) (Λ : (Fin k → V) →L[ℝ] Y)
    (x : U × (Fin k → ℝ) × X') : Y :=
  Λ (fun i => m (x.1, x.2.1 i)) - B' x.2.2

/-- The part of the system of equations `Λ (values at the nodes) = B' x'` coming from the
perturbation. -/
def nodePert {k : ℕ} (ω : U × ℝ → ℝ) (Λ : (Fin k → V) →L[ℝ] Y)
    (z : (Fin 4 → V) × (U × (Fin k → ℝ) × X')) : Y :=
  Λ (fun i => ω (z.2.1, z.2.2.1 i) • poly z.1 (z.2.2.1 i))

omit [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup X'] [NormedSpace ℝ X'] in
/-- The system of equations at the nodes splits into its unperturbed part and the part coming
from the perturbation. -/
theorem nodeBase_add_nodePert {k : ℕ} (m : U × ℝ → V) (ω : U × ℝ → ℝ) (B' : X' → Y)
    (Λ : (Fin k → V) →L[ℝ] Y) (w : Fin 4 → V) (x : U × (Fin k → ℝ) × X') :
    nodeBase m B' Λ x + nodePert ω Λ (w, x) =
      Λ (fun i => pert m ω w (x.1, x.2.1 i)) - B' x.2.2 := by
  unfold nodeBase nodePert pert
  rw [sub_add_eq_add_sub, ← map_add]
  rfl

omit [NormedSpace ℝ U] [NormedSpace ℝ X'] in
/-- The set of node configurations is open. -/
theorem isOpen_nodeSet (k : ℕ) {ω : U × ℝ → ℝ} (hω : Continuous ω) {Ω' : Set X'}
    (hΩ' : IsOpen Ω') : IsOpen (nodeSet k ω Ω') := by
  have h1 : IsOpen {x : U × (Fin k → ℝ) × X' | ∀ i, ω (x.1, x.2.1 i) ≠ 0} := by
    simp only [ofPred_forall]
    refine isOpen_iInter_of_finite fun i => ?_
    exact isOpen_ne_fun (by fun_prop) continuous_const
  have h2 : IsOpen {x : U × (Fin k → ℝ) × X' | Function.Injective x.2.1} := by
    have h3 : {x : U × (Fin k → ℝ) × X' | Function.Injective x.2.1} =
        ⋂ i, ⋂ j, {x | i ≠ j → x.2.1 i ≠ x.2.1 j} := by
      ext x
      simp only [mem_ofPred_eq, mem_iInter]
      exact ⟨fun h i j hij e => hij (h e), fun h i j e => by_contra fun hij => h i j hij e⟩
    rw [h3]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    by_cases hij : i = j
    · simp [hij]
    · simp only [ne_eq, hij, not_false_eq_true, forall_const]
      exact isOpen_ne_fun (by fun_prop) (by fun_prop)
  have h4 : IsOpen {x : U × (Fin k → ℝ) × X' | x.2.2 ∈ Ω'} :=
    hΩ'.preimage (continuous_snd.comp continuous_snd)
  exact h1.inter (h2.inter h4)

/-- The unperturbed part of the system is continuously differentiable. -/
theorem contDiffOn_nodeBase {k : ℕ} {m : U × ℝ → V} (hm : ContDiff ℝ 1 m) {ω : U × ℝ → ℝ}
    {Ω' : Set X'} {B' : X' → Y} (hB' : ContDiffOn ℝ 1 B' Ω') (Λ : (Fin k → V) →L[ℝ] Y) :
    ContDiffOn ℝ 1 (nodeBase m B' Λ) (nodeSet k ω Ω') := by
  refine ContDiffOn.sub ?_
    (hB'.comp (contDiff_snd.comp contDiff_snd).contDiffOn fun x hx => hx.2.2)
  refine (Λ.contDiff.comp (contDiff_pi.2 fun i => hm.comp ?_)).contDiffOn
  exact contDiff_fst.prodMk ((contDiff_apply ℝ ℝ i).comp (contDiff_fst.comp contDiff_snd))

/-- The part of the system coming from the perturbation is continuously differentiable. -/
theorem contDiff_nodePert {k : ℕ} {ω : U × ℝ → ℝ} (hω : ContDiff ℝ 1 ω)
    (Λ : (Fin k → V) →L[ℝ] Y) :
    ContDiff ℝ 1 (nodePert (X' := X') ω Λ) := by
  refine Λ.contDiff.comp (contDiff_pi.2 fun i => ContDiff.smul (hω.comp ?_) ?_)
  · exact (contDiff_fst.comp contDiff_snd).prodMk
      ((contDiff_apply ℝ ℝ i).comp (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)))
  · exact (contDiff_poly (V := V)).comp
      (f := fun z : (Fin 4 → V) × (U × (Fin k → ℝ) × X') => (z.1, z.2.2.1 i))
      (contDiff_fst.prodMk
        ((contDiff_apply ℝ ℝ i).comp (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))))

omit [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup X'] [NormedSpace ℝ X'] in
/-- The part of the system coming from the perturbation is linear in the coefficients of the
perturbation. -/
theorem isLinearMap_nodePert {k : ℕ} (ω : U × ℝ → ℝ) (Λ : (Fin k → V) →L[ℝ] Y)
    (x : U × (Fin k → ℝ) × X') : IsLinearMap ℝ fun w => nodePert ω Λ (w, x) := by
  constructor
  · intro w w'
    simp only [nodePert, poly_add, smul_add]
    rw [← map_add]
    rfl
  · intro c w
    simp only [nodePert, poly_smul]
    rw [← map_smul]
    congr 1
    funext i
    exact smul_comm _ _ _

omit [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup X'] [NormedSpace ℝ X'] in
/-- At a node configuration the perturbation moves the left hand sides of the equations
arbitrarily. -/
theorem surjective_nodePert {k : ℕ} (hk : k ≤ 4) (ω : U × ℝ → ℝ) {Ω' : Set X'}
    (Λ : (Fin k → V) →L[ℝ] Y) (hΛ : Function.Surjective Λ) {x : U × (Fin k → ℝ) × X'}
    (hx : x ∈ nodeSet k ω Ω') : Function.Surjective fun w => nodePert ω Λ (w, x) := by
  intro y
  obtain ⟨z, rfl⟩ := hΛ y
  obtain ⟨w, hw⟩ := exists_poly_eq hk hx.2.1 (fun i => (ω (x.1, x.2.1 i))⁻¹ • z i)
  refine ⟨w, ?_⟩
  simp only [nodePert]
  congr 1
  funext i
  rw [hw, smul_inv_smul₀ (hx.1 i)]

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ U]
  [FiniteDimensional ℝ X'] [FiniteDimensional ℝ Y]

/-- **Excess of equations at the nodes.**  For almost every choice of the coefficients `w` of the
perturbation, a system of equations `Λ (values of the perturbed family at the nodes) = B' x'`, in
a parameter `p`, up to four nodes and a further unknown `x'`, with more equations than unknowns,
has no solution with different nodes at which the weight does not vanish. -/
theorem ae_nodes_ne {k : ℕ} (hk : k ≤ 4) (μ : Measure (Fin 4 → V)) [μ.IsAddHaarMeasure]
    {m : U × ℝ → V} (hm : ContDiff ℝ 1 m) {ω : U × ℝ → ℝ} (hω : ContDiff ℝ 1 ω)
    {Ω' : Set X'} (hΩ' : IsOpen Ω') {B' : X' → Y} (hB' : ContDiffOn ℝ 1 B' Ω')
    (Λ : (Fin k → V) →L[ℝ] Y) (hΛ : Function.Surjective Λ)
    (hdim : finrank ℝ U + k + finrank ℝ X' < finrank ℝ Y) :
    ∀ᵐ w ∂μ, ∀ (p : U) (s : Fin k → ℝ) (x' : X'), (∀ i, ω (p, s i) ≠ 0) →
      Function.Injective s → x' ∈ Ω' → Λ (fun i => pert m ω w (p, s i)) ≠ B' x' := by
  have hXY : finrank ℝ (U × (Fin k → ℝ) × X') < finrank ℝ Y := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_fin_fun]
    omega
  filter_upwards [ae_ne_zero_of_affine μ (isOpen_nodeSet k hω.continuous hΩ')
    (contDiffOn_nodeBase hm hB' Λ) (contDiff_nodePert hω Λ) (isLinearMap_nodePert ω Λ)
    (fun x hx => surjective_nodePert hk ω Λ hΛ hx) hXY] with w hw p s x' h1 h2 h3 h4
  refine hw (p, s, x') ⟨h1, h2, h3⟩ ?_
  rw [nodeBase_add_nodePert, sub_eq_zero]
  exact h4

end Nodes

/-! ### Immersions -/

section Immersion

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- The velocity of the curves of the perturbed family. -/
theorem hasDerivAt_pert {m : U × ℝ → V} (hm : Differentiable ℝ m) {ω : U × ℝ → ℝ}
    (hω : Differentiable ℝ ω) (w : Fin 4 → V) (p : U) (s : ℝ) :
    HasDerivAt (fun s' => pert m ω w (p, s'))
      (fderiv ℝ m (p, s) (0, 1) +
        (ω (p, s) • dpoly w s + fderiv ℝ ω (p, s) (0, 1) • poly w s)) s := by
  have hι : HasDerivAt (fun s' : ℝ => ((p, s') : U × ℝ)) (0, 1) s :=
    (hasDerivAt_const s p).prodMk (hasDerivAt_id s)
  have h1 : HasDerivAt (fun s' => m (p, s')) (fderiv ℝ m (p, s) (0, 1)) s :=
    (hm (p, s)).hasFDerivAt.comp_hasDerivAt s hι
  have h2 : HasDerivAt (fun s' => ω (p, s')) (fderiv ℝ ω (p, s) (0, 1)) s :=
    (hω (p, s)).hasFDerivAt.comp_hasDerivAt s hι
  exact h1.add (h2.smul (hasDerivAt_poly w s))

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ U]

/-- **The perturbed curves are immersed.**  If the parameter `p` has fewer coordinates than the
dimension of `V` minus one, then for almost every choice of the coefficients `w` of the
perturbation the velocity of the perturbed curves does not vanish where the weight does not
vanish. -/
theorem ae_deriv_ne_zero (μ : Measure (Fin 4 → V)) [μ.IsAddHaarMeasure] {m : U × ℝ → V}
    (hm : ContDiff ℝ 2 m) {ω : U × ℝ → ℝ} (hω : ContDiff ℝ 2 ω)
    (hdim : finrank ℝ U + 1 < finrank ℝ V) :
    ∀ᵐ w ∂μ, ∀ (p : U) (s : ℝ), ω (p, s) ≠ 0 → deriv (fun s' => pert m ω w (p, s')) s ≠ 0 := by
  have hm1 : ContDiff ℝ 1 fun x : U × ℝ => fderiv ℝ m x (0, 1) :=
    (hm.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hω1 : ContDiff ℝ 1 fun x : U × ℝ => fderiv ℝ ω x (0, 1) :=
    (hω.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hω0 : ContDiff ℝ 1 ω := hω.of_le (by norm_num)
  set G : (Fin 4 → V) × (U × ℝ) → V := fun z =>
    ω z.2 • dpoly z.1 z.2.2 + fderiv ℝ ω z.2 (0, 1) • poly z.1 z.2.2 with hGdef
  have hG : ContDiff ℝ 1 G := by
    refine ContDiff.add (ContDiff.smul (hω0.comp contDiff_snd) ?_)
      (ContDiff.smul (hω1.comp contDiff_snd) ?_)
    · exact (contDiff_dpoly (V := V)).comp (f := fun z : (Fin 4 → V) × (U × ℝ) => (z.1, z.2.2))
        (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))
    · exact (contDiff_poly (V := V)).comp (f := fun z : (Fin 4 → V) × (U × ℝ) => (z.1, z.2.2))
        (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))
  have hlin : ∀ x, IsLinearMap ℝ fun w => G (w, x) := by
    intro x
    constructor
    · intro w w'
      simp only [hGdef, poly_add, dpoly_add, smul_add]
      abel
    · intro c w
      simp only [hGdef, poly_smul, dpoly_smul, smul_add]
      rw [smul_comm c, smul_comm c]
  have hsurj : ∀ x ∈ {x : U × ℝ | ω x ≠ 0}, Function.Surjective fun w => G (w, x) := by
    intro x hx y
    refine ⟨![-(x.2 / ω x) • y, (1 / ω x) • y, 0, 0], ?_⟩
    have h1 : poly ![-(x.2 / ω x) • y, (1 / ω x) • y, 0, 0] x.2 = 0 := by
      simp only [poly, Fin.sum_univ_four]
      simp [smul_smul]
      rw [← neg_smul, ← add_smul]
      have : -(x.2 / ω x) + x.2 * (ω x)⁻¹ = 0 := by ring
      rw [this, zero_smul]
    have h2 : dpoly ![-(x.2 / ω x) • y, (1 / ω x) • y, 0, 0] x.2 = (1 / ω x) • y := by
      simp only [dpoly, Fin.sum_univ_four]
      simp
    simp only [hGdef]
    rw [h1, h2, smul_zero, add_zero, smul_smul, mul_one_div_cancel hx, one_smul]
  have hΩ : IsOpen {x : U × ℝ | ω x ≠ 0} := isOpen_ne_fun hω0.continuous continuous_const
  have hXY : finrank ℝ (U × ℝ) < finrank ℝ V := by
    rw [Module.finrank_prod, Module.finrank_self]
    exact hdim
  filter_upwards [ae_ne_zero_of_affine μ hΩ hm1.contDiffOn hG hlin hsurj hXY] with w hw p s hs
  rw [(hasDerivAt_pert (hm.differentiable (by norm_num)) (hω.differentiable (by norm_num))
    w p s).deriv]
  exact hw (p, s) hs

end Immersion

/-! ### A single curve -/

section Curve

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **A generic perturbation of a curve is immersed.**  In a space of dimension at least two, for
almost every choice of the coefficients `w` the velocity of the curve
`s ↦ a s + ρ s • (w₀ + s w₁ + s² w₂ + s³ w₃)` does not vanish where `ρ` does not vanish. -/
theorem ae_deriv_curve_ne_zero (μ : Measure (Fin 4 → V)) [μ.IsAddHaarMeasure] {a : ℝ → V}
    (ha : ContDiff ℝ 2 a) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 2 ρ) (hdim : 1 < finrank ℝ V) :
    ∀ᵐ w ∂μ, ∀ s : ℝ, ρ s ≠ 0 → deriv (fun s' => a s' + ρ s' • poly w s') s ≠ 0 := by
  have h := ae_deriv_ne_zero (U := PUnit.{1}) μ (m := fun q => a q.2) (ω := fun q => ρ q.2)
    (ha.comp contDiff_snd) (hρ.comp contDiff_snd) (by
      rw [Module.finrank_zero_of_subsingleton]
      omega)
  filter_upwards [h] with w hw s hs
  exact hw PUnit.unit s hs

/-- **A generic perturbation of a curve is injective.**  In a space of dimension at least three,
for almost every choice of the coefficients `w` the curve
`s ↦ a s + ρ s • (w₀ + s w₁ + s² w₂ + s³ w₃)` takes different values at different parameters at
which `ρ` does not vanish. -/
theorem ae_curve_ne (μ : Measure (Fin 4 → V)) [μ.IsAddHaarMeasure] {a : ℝ → V}
    (ha : ContDiff ℝ 1 a) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 1 ρ) (hdim : 2 < finrank ℝ V) :
    ∀ᵐ w ∂μ, ∀ s s' : ℝ, ρ s ≠ 0 → ρ s' ≠ 0 → s ≠ s' →
      a s + ρ s • poly w s ≠ a s' + ρ s' • poly w s' := by
  have hΛ : Function.Surjective
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => V) 0 -
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => V) 1) := fun y => ⟨![y, 0], by
    change (![y, 0] : Fin 2 → V) 0 - (![y, 0] : Fin 2 → V) 1 = y
    simp⟩
  have h := ae_nodes_ne (U := PUnit.{1}) (X' := PUnit.{1}) (k := 2) (by norm_num) μ
    (m := fun q => a q.2) (ω := fun q => ρ q.2) (ha.comp contDiff_snd) (hρ.comp contDiff_snd)
    isOpen_univ (B' := fun _ => (0 : V)) contDiffOn_const _ hΛ (by
      rw [Module.finrank_zero_of_subsingleton]
      omega)
  filter_upwards [h] with w hw s s' hs hs' hss'
  have h1 := hw PUnit.unit ![s, s'] PUnit.unit (by
    intro i
    fin_cases i
    · exact hs
    · exact hs') (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all) (mem_univ _)
  intro h2
  apply h1
  simp only [pert, FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.proj_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [h2, sub_self]

/-- **A generic perturbation of a curve misses a given curve.**  In a space of dimension at least
three, for almost every choice of the coefficients `w` the curve
`s ↦ a s + ρ s • (w₀ + s w₁ + s² w₂ + s³ w₃)`, at the parameters at which `ρ` does not vanish,
does not meet the curve `Y` restricted to the open set `O`. -/
theorem ae_curve_ne_curve (μ : Measure (Fin 4 → V)) [μ.IsAddHaarMeasure] {a : ℝ → V}
    (ha : ContDiff ℝ 1 a) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 1 ρ) {O : Set ℝ} (hO : IsOpen O)
    {Y : ℝ → V} (hY : ContDiffOn ℝ 1 Y O) (hdim : 2 < finrank ℝ V) :
    ∀ᵐ w ∂μ, ∀ s t : ℝ, ρ s ≠ 0 → t ∈ O → a s + ρ s • poly w s ≠ Y t := by
  have hΛ : Function.Surjective
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => V) 0) :=
    fun y => ⟨![y], by
      change (![y] : Fin 1 → V) 0 = y
      simp⟩
  have h := ae_nodes_ne (U := PUnit.{1}) (X' := ℝ) (k := 1) (by norm_num) μ
    (m := fun q => a q.2) (ω := fun q => ρ q.2) (ha.comp contDiff_snd) (hρ.comp contDiff_snd)
    hO hY _ hΛ (by
      rw [Module.finrank_zero_of_subsingleton, Module.finrank_self]
      omega)
  filter_upwards [h] with w hw s t hs ht
  have h1 := hw PUnit.unit ![s] t (by
    intro i
    fin_cases i
    exact hs) (Function.injective_of_subsingleton _) ht
  simpa [pert] using h1

end Curve

end Skein.Homotopy.Generic
