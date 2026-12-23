import Canon.Lemmas.Links3.Proofs.Riemannian.ComponentCalculus
import Canon.Lemmas.Links3.Proofs.Riemannian.HarnackTensor
import Canon.Lemmas.Links3.Proofs.Riemannian.SpaceTimeSymbols
import Canon.Lemmas.Riemannian.Geometrisation.TraceFree

/-!
# The space-time of a Ricci flow

The proof of the Harnack inequality attaches to Levi-Civita data that evolve by the flow of Ricci a
space-time: symbols of a connection, a degenerate inverse metric and a curvature tensor, in an
algebra of functions.  When the elements of the algebra are functions on a part of `ℝⁿ⁺¹` and the
derivations are the partial derivatives, this is an official space-time structure.

## Main results

* `Published3.Links.SpaceTimeStructure.isSpaceTimeStructure_iff`: the space-times of the proofs are
  official ones if the inverse metric is non-negative and degenerate in the direction of time alone.
* `Published3.Links.SpaceTimeStructure.spaceTime_flow`: the space-time of a Ricci flow `g` has the
  official connection, inverse metric and curvature of the solution `e^{-s} g(e^s)`.
-/

open TensorCalc Riemannian.Coord
open Riemannian (IsMetricOn christoffelCLM_apply christoffel_comm)
open Published3.Riemannian (IsSpaceTimeStructure spaceTimeConnection spaceTimeInverseMetric
  spacePart)

namespace Published3.Links.SpaceTimeStructure

open ComponentCalculus

section General

variable {κ A : Type*} [Fintype κ] [DecidableEq κ] [CommRing A] [Algebra ℝ A] {n : ℕ}
  (P : SpaceTime κ A) {e : κ ≃ Fin (n + 1)} {U : Set (Space (n + 1))} {φ : U → A →ₐ[ℝ] ℝ}
  {Γ' : Space (n + 1) → Space (n + 1) → Space (n + 1) → Space (n + 1)}
  {H' : Space (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {S : Riemannian.CovariantTensor (n + 1) 4}
  (h : SymbolLaplacian.IsRealised P.d P.Γ P.H e U φ Γ' H')
  (hd : ∀ (f : A) (F : Space (n + 1) → ℝ), (∀ z : U, φ z f = F z) → ∀ z : U,
    DifferentiableAt ℝ F z)
  (hl : ∀ (z : U) u, IsLinearMap ℝ (Γ' z u)) (hl' : ∀ (z : U) v, IsLinearMap ℝ (Γ' z · v))
  (hS : ∀ (z : U) i j k l, φ z (P.T i j k l) = S ![e i, e j, e k, e l] z)

include h hl hl' in
/-- The components of the connection. -/
theorem symbols_apply (z : U) (u v : Space (n + 1)) (l : κ) :
    Γ' z u v (e l) = ∑ i, ∑ j, u (e i) * (v (e j) * φ z (P.Γ i j l)) := by
  rw [linear_component (hl' z v), ← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [linear_component (hl z _), Finset.mul_sum, ← e.sum_comp]
  exact Finset.sum_congr rfl fun j _ => by rw [h.symbols]

include h hd hl in
/-- The curvature of the connection. -/
theorem curvature_apply (z : U) (a b c d : κ) :
    Riemannian.connectionCurvature Γ' z (vec (e a)) (vec (e b)) (vec (e c)) (e d) =
      φ z (curv P.d P.Γ a b c d) := by
  have h0 (a b) : Γ' z (vec (e a)) (Γ' z (vec (e b)) (vec (e c))) (e d) =
      ∑ m, φ z (P.Γ a m d) * φ z (P.Γ b c m) := by
    rw [linear_component (hl z _), ← e.sum_comp]
    exact Finset.sum_congr rfl fun m _ => by rw [h.symbols, h.symbols, mul_comm]
  have h1 (a b) : fderiv ℝ (fun z => Γ' z (vec (e b)) (vec (e c))) z (vec (e a)) (e d) =
      φ z (P.d a (P.Γ b c d)) := by
    rw [fderiv_component (differentiableAt_euclidean.2 fun l => hd (P.Γ b c (e.symm l))
      (fun z => Γ' z (vec (e b)) (vec (e c)) l)
      (fun z => by rw [h.symbols, e.apply_symm_apply]) z)]
    exact (h.deriv _ (fun z => Γ' z (vec (e b)) (vec (e c)) (e d)) (fun z => h.symbols z b c d) a
      z).symm
  simp only [curv, Riemannian.connectionCurvature, PiLp.add_apply, PiLp.sub_apply, h0, h1, map_add,
    map_sub, map_sum, map_mul, Finset.sum_sub_distrib]
  ring

include h hl hl' in
/-- The inverse metric is parallel. -/
theorem contravariantDerivative_eq_zero (z : U) (u : Space (n + 1)) :
    Riemannian.contravariantDerivative Γ' H' z u = 0 := by
  ext b c
  obtain ⟨b, rfl⟩ := e.surjective b
  obtain ⟨c, rfl⟩ := e.surjective c
  have h1 : fderiv ℝ (fun z => H' z (e b) (e c)) z u =
      ∑ a, u (e a) * φ z (P.d a (P.H b c)) := by
    conv_lhs => rw [← sum_smul_vec u]
    rw [map_sum, ← e.sum_comp]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, smul_eq_mul,
      h.deriv _ (fun z => H' z (e b) (e c)) (fun z => h.inverse z b c) a z]
  have h2 (d b) : Γ' z u (vec (e d)) (e b) = ∑ a, u (e a) * φ z (P.Γ a d b) := by
    rw [symbols_apply P h hl hl']
    simp
  have h3 : Riemannian.contravariantDerivative Γ' H' z u (e b) (e c) =
      ∑ a, u (e a) * φ z (P.d a (P.H b c) +
        ∑ l, (P.Γ a l b * P.H l c + P.Γ a l c * P.H b l)) := by
    change fderiv ℝ (fun z => H' z (e b) (e c)) z u + ∑ d, Γ' z u (vec d) (e b) * H' z d (e c) +
      ∑ d, Γ' z u (vec d) (e c) * H' z (e b) d = _
    rw [h1, ← e.sum_comp, ← e.sum_comp]
    simp only [h2, ← h.inverse, map_add, map_sum, map_mul, mul_add, Finset.sum_add_distrib,
      Finset.sum_mul, Finset.mul_sum, mul_assoc, add_assoc]
    rw [Finset.sum_comm (γ := κ) (f := fun d a => u (e a) * (φ z (P.Γ a d b) * φ z (P.H d c))),
      Finset.sum_comm (γ := κ) (f := fun d a => u (e a) * (φ z (P.Γ a d c) * φ z (P.H b d)))]
  simp [h3, P.parallel_H]

include h hd hl hl' hS in
/-- **Space-time structures.**  A space-time of the proofs that is realised by functions on a part
of `ℝⁿ⁺¹`, with the time as the coordinate `0`, is an official space-time structure if and only if
its inverse metric is non-negative and degenerate in the direction of time alone. -/
theorem isSpaceTimeStructure_iff (he : e P.o = 0) :
    IsSpaceTimeStructure (1 / 2) Γ' H' S U ↔
      ∀ z ∈ U, (H' z).PosSemidef ∧ ∀ ω, (H' z).mulVec ω = 0 ↔ ∀ i : Fin n, ω i.succ = 0 := by
  refine ⟨fun h z hz => ⟨h.posSemidef z hz, h.mulVec_eq_zero_iff z hz⟩, fun h' => ?_⟩
  refine ⟨fun z hz u v => ?_, fun z hz => (h' z hz).1, fun z hz => (h' z hz).2,
    fun z hz => contravariantDerivative_eq_zero P h hl hl' ⟨z, hz⟩,
    fun z hz => ⟨fun i j k l => ?_, fun i j k l => ?_⟩, fun z hz a b c d => ?_, fun z hz a b => ?_⟩
  · ext l
    obtain ⟨l, rfl⟩ := e.surjective l
    rw [symbols_apply P h hl hl' ⟨z, hz⟩, symbols_apply P h hl hl' ⟨z, hz⟩, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [P.Γ_symm]
    ring
  · obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    obtain ⟨k, rfl⟩ := e.surjective k
    obtain ⟨l, rfl⟩ := e.surjective l
    rw [← hS ⟨z, hz⟩, ← hS ⟨z, hz⟩, P.antisymm, map_neg]
  · obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    obtain ⟨k, rfl⟩ := e.surjective k
    obtain ⟨l, rfl⟩ := e.surjective l
    rw [← hS ⟨z, hz⟩, ← hS ⟨z, hz⟩, P.pair]
  · obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    obtain ⟨c, rfl⟩ := e.surjective c
    obtain ⟨d, rfl⟩ := e.surjective d
    refine (curvature_apply P h hd hl ⟨z, hz⟩ a b c d).trans ?_
    rw [P.curv_eq, map_sum, ← e.sum_comp]
    exact Finset.sum_congr rfl fun m _ => by rw [map_mul, hS, h.inverse, mul_comm]
  · obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    have h1 := h.symbols ⟨z, hz⟩ a P.o b
    rw [he] at h1
    have h2 (p : κ) : Riemannian.ricciContraction (H' z) (fun I => S I z) (e a) (e p) =
        φ ⟨z, hz⟩ (ricContr P.H P.T a p) := by
      simp only [Riemannian.ricciContraction, ricContr, Matrix.of_apply, ← e.sum_comp, map_sum,
        map_mul, hS, h.inverse]
    rw [← h1, P.Γ_time, Matrix.mul_apply, ← e.sum_comp]
    simp only [h2, ← h.inverse ⟨z, hz⟩, map_sub, map_neg, map_sum, map_mul, mul_comm,
      e.injective.eq_iff]
    split_ifs <;> simp

end General

section Flow

variable {n : ℕ}

/-- Functions of time and position are differentiable in the coordinates. -/
theorem differentiableAt_flow (α : FlowData n) (f : smoothAlgebra α.dom) (F : Space (n + 1) → ℝ)
    (hF : ∀ z : SymbolLaplacian.flowDomain α, evalAt (SymbolLaplacian.flowPoint α z) f = F z)
    (z : SymbolLaplacian.flowDomain α) : DifferentiableAt ℝ F z := by
  have hO : IsOpen (interior α.I ×ˢ α.U) := isOpen_interior.prod α.family.isOpen
  have hz := SymbolLaplacian.hasFDerivAt_timePosition (z : Space (n + 1))
  have hn : α.dom ∈ nhds (SymbolLaplacian.timePosition (z : Space (n + 1))) :=
    Filter.mem_of_superset (hO.mem_nhds z.2) (Set.prod_mono interior_subset subset_rfl)
  have he : F =ᶠ[nhds (z : Space (n + 1))] extendZero f.1 ∘ SymbolLaplacian.timePosition := by
    filter_upwards [hz.continuousAt.preimage_mem_nhds (hO.mem_nhds z.2)] with w hw
    exact (hF ⟨w, hw⟩).symm.trans
      (extendZero_coe f.1 (SymbolLaplacian.flowPoint α ⟨w, hw⟩)).symm
  exact he.differentiableAt_iff.2 ((((contDiffOn_extendZero f).contDiffAt hn).differentiableAt
    (by simp)).comp _ hz.differentiableAt)

/-- The Ricci endomorphism is linear. -/
theorem isLinearMap_ricciEndomorphism {m : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ}
    {U : Set (Space n)} (hm : IsMetricOn m U) {x : Space n} (hx : x ∈ U) :
    IsLinearMap ℝ (Riemannian.ricciEndomorphism m x) := by
  have h (v w : Space n) := ricci_eq_sum_ric hm hx v w
  refine ⟨fun v w => ?_, fun c v => ?_⟩
  · simp only [Riemannian.ricciEndomorphism, ← map_add, ← Finset.sum_add_distrib, ← add_smul, h,
      PiLp.add_apply, add_mul]
  · simp only [Riemannian.ricciEndomorphism, ← map_smul, Finset.smul_sum, smul_smul, h,
      PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- The space-time connection is linear in each vector. -/
theorem isLinearMap_spaceTimeConnection {μ : ℝ} {g : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ}
    {z : Space (n + 1)} {U : Set (Space n)} (hm : IsMetricOn (g (z 0)) U) (hx : spacePart z ∈ U)
    (u : Space (n + 1)) : IsLinearMap ℝ (spaceTimeConnection μ g z u) ∧
      IsLinearMap ℝ (spaceTimeConnection μ g z · u) := by
  have h (u v) : spaceTimeConnection μ g z u v = spaceTimeConnection μ g z v u := by
    simp only [spaceTimeConnection]
    rw [christoffel_comm hm.symm, mul_comm (u 0) (v 0), sub_right_comm _ (u 0 • _)]
  have hA := isLinearMap_ricciEndomorphism hm hx
  have hl : IsLinearMap ℝ (spaceTimeConnection μ g z u) := by
    have h1 (v w : Space (n + 1)) : spacePart (v + w) = spacePart v + spacePart w := rfl
    have h2 (c : ℝ) (w : Space (n + 1)) : spacePart (c • w) = c • spacePart w := rfl
    refine ⟨fun v w => ?_, fun c v => ?_⟩
    · ext i
      induction i using Fin.cases <;>
        simp [spaceTimeConnection, h1, ← christoffelCLM_apply, hA.map_add] <;> ring
    · ext i
      induction i using Fin.cases <;>
        simp [spaceTimeConnection, h2, ← christoffelCLM_apply, hA.map_smul] <;> ring
  exact ⟨hl, by simpa only [h _ u] using hl⟩

/-- The extension of a positive matrix by zero to the direction of time is non-negative, and it is
degenerate in this direction alone. -/
theorem posSemidef_extend {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    {H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hH : H = .of (Fin.cons 0 fun i => Fin.cons 0 (G i))) :
    H.PosSemidef ∧ ∀ ω, H.mulVec ω = 0 ↔ ∀ i : Fin n, ω i.succ = 0 := by
  have h (ω : Fin (n + 1) → ℝ) : H.mulVec ω = Fin.cons 0 (G.mulVec (Fin.tail ω)) := by
    funext i
    induction i using Fin.cases <;>
      simp [hH, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.tail]
  refine ⟨.of_dotProduct_mulVec_nonneg ?_ fun ω => ?_, fun ω => ?_⟩
  · ext i j
    induction i using Fin.cases <;> induction j using Fin.cases <;> simp [hH]
    exact hG.isHermitian.apply _ _
  · rw [h, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, mul_zero, zero_add]
    exact hG.posSemidef.dotProduct_mulVec_nonneg (Fin.tail ω)
  · have h1 : H.mulVec ω = 0 ↔ G.mulVec (Fin.tail ω) = 0 := by
      rw [h]
      simp [funext_iff, Fin.forall_fin_succ]
    rw [h1, (Matrix.mulVec_injective_iff_isUnit.2 hG.isUnit).eq_iff' (Matrix.mulVec_zero _),
      funext_iff]
    rfl

/-- **The space-time of a Ricci flow** `α.G` at times that are not zero, as the proofs construct it.
In the coordinates `(log t, x)` it has the official connection for `μ = 1 / 2` and the official
inverse metric of the solution `e^{-s} α.G (e^s)`, and these are a space-time structure with the
curvature tensor of the proofs, which is Hamilton's Harnack tensor up to a factor. -/
theorem spaceTime_flow (α : FlowData n) {σ : smoothAlgebra α.dom} (hσ : α.time * σ = 1) :
    let P := α.leviCivita.spaceTime α.isFlow α.d_time α.timeDeriv_time hσ α.scal_eq
    let U := SymbolLaplacian.flowDomain α
    let φ (z : U) := evalAt (SymbolLaplacian.flowPoint α z)
    let e := (finSuccEquiv n).symm
    let g (s : ℝ) (y : Space n) := Real.exp (-s) • α.G (Real.exp s) y
    let S : Riemannian.CovariantTensor (n + 1) 4 := fun I z => Real.exp (-z 0) *
      Riemannian.harnackTensor (α.G (Real.exp (z 0))) (Real.exp (z 0)) (spacePart z) I
    SymbolLaplacian.IsRealised P.d P.Γ P.H e U φ (spaceTimeConnection (1 / 2) g)
      (spaceTimeInverseMetric g) ∧
    (∀ z i j k l, φ z (P.T i j k l) = S ![e i, e j, e k, e l] z) ∧
    IsSpaceTimeStructure (1 / 2) (spaceTimeConnection (1 / 2) g) (spaceTimeInverseMetric g) S
      U := by
  intro P U φ e g S
  have hr (z : U) := SpaceTimeSymbols.isRealised_scale
    (LeviCivitaData.isRealised_flow α (interior_subset z.2.1)) (Real.exp_pos (-z.1 0))
  have hl (z : U) (u : Space (n + 1)) := isLinearMap_spaceTimeConnection (μ := 1 / 2) (g := g)
    (hr z).isMetricOn z.2.2 u
  have h1 : SymbolLaplacian.IsRealised P.d P.Γ P.H e U φ (spaceTimeConnection (1 / 2) g)
      (spaceTimeInverseMetric g) := by
    obtain ⟨_, _, h⟩ := SymbolLaplacian.exists_isRealised_flow α
    refine ⟨h.deriv, SpaceTimeSymbols.evalAt_spaceTimeΓ α, fun z i j => ?_⟩
    rcases i with _ | i <;> rcases j with _ | j
    · exact (congrArg (φ z) (mul_zero _)).trans (map_zero _)
    · exact (congrArg (φ z) (mul_zero _)).trans (map_zero _)
    · exact (congrArg (φ z) (mul_zero _)).trans (map_zero _)
    · refine Eq.trans ?_ (LeviCivitaData.eval_G (hr z) ⟨_, z.2.2⟩ i j)
      refine (map_mul (φ z) _ _).trans (Eq.trans ?_ (map_smul (φ z) _ _).symm)
      rw [← Real.exp_neg, neg_neg]
      rfl
  have h2 (z i j k l) : φ z (P.T i j k l) = S ![e i, e j, e k, e l] z := by
    have h3 : Real.exp (z.1 0) * φ z σ = 1 := by
      rw [← map_one (φ z), ← hσ, map_mul]
      rfl
    have h4 : φ z σ = Real.exp (-z.1 0) :=
      (eq_inv_of_mul_eq_one_right h3).trans (Real.exp_neg _).symm
    refine (map_mul (φ z) _ _).trans (congrArg₂ (· * ·) h4
      ((HarnackTensor.harnackTensor_eq α (SymbolLaplacian.flowPoint α z) i j k l).trans ?_))
    refine congrArg _ (funext fun s => ?_)
    fin_cases s <;> rfl
  refine ⟨h1, h2, (isSpaceTimeStructure_iff P h1 (differentiableAt_flow α) (fun z u => (hl z u).1)
    (fun z u => (hl z u).2) h2 finSuccEquiv_symm_none).2 fun z hz => ?_⟩
  exact posSemidef_extend (posDef_gram (hr ⟨z, hz⟩).isMetricOn hz.2).inv rfl

end Flow

end Published3.Links.SpaceTimeStructure
