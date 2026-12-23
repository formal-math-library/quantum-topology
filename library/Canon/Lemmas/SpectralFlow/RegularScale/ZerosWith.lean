/-
Solutions of a semilinear equation with a property, and their quotient by phases.
-/
import Canon.Lemmas.SpectralFlow.RegularScale.PhaseFibres
import Canon.Lemmas.SpectralFlow.RegularScale.SmoothSolutions

/-!
# Zeros with a property

For a property of sections the zeros in order four whose smooth solutions have it form a space.
If an operator `J` that generates rotations detects the property on solutions, all these solutions
are regular and the index is `n + 1`, an open quotient of that space that identifies the solutions
related by rotations and affine deck maps is a smooth manifold of dimension `n`.

## Main definitions

* `SpectralFlow.SemilinearEquation.ZerosWith`: the zeros whose solutions have a property.
* `SpectralFlow.SemilinearEquation.zerosWithEquiv`: zeros moved by an operator as zeros with a
  property.

## Main results

* `SpectralFlow.SemilinearEquation.exists_lift_of_deck`: deck maps as maps of zeros with a property.
* `SpectralFlow.SemilinearEquation.exists_isManifold_zerosWith`: the manifold.
-/

open Module Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace SpectralFlow.SemilinearEquation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {T : Module.End ℝ V}
  {hT : SolvableOperator T} (D : SemilinearEquation hT)

/-- The zeros in order four whose smooth solutions have a property. -/
abbrev ZerosWith (Q : V → Prop) : Type _ :=
  {x : {x : D.dom 3 // D.eqMap le_rfl x = 0} // Q (D.solution x)}

variable {D} {Q : V → Prop}

/-- The smooth solution of a zero. -/
def ZerosWith.point (x : D.ZerosWith Q) : V := D.solution x.1

/-- It is a solution. -/
theorem ZerosWith.isSolution_point (x : D.ZerosWith Q) : D.IsSolution x.point :=
  (D.solution_spec x.1).1

/-- It has the property. -/
theorem ZerosWith.property_point (x : D.ZerosWith Q) : Q x.point := x.2

/-- Zeros that converge in order four give solutions that converge in every order. -/
theorem ZerosWith.tendsto_embed_point (x : D.ZerosWith Q) (k : ℕ) :
    Tendsto (fun y : D.ZerosWith Q => hT.embed k y.point) (𝓝 x) (𝓝 (hT.embed k x.point)) :=
  D.tendsto_embed_solution (continuous_subtype_val.tendsto x) k

/-- A solution with the property as a zero. -/
def ZerosWith.ofSolution {p : V} (hp : D.IsSolution p) (hQ : Q p) : D.ZerosWith Q :=
  ⟨D.solutionPoint hp, (D.solution_solutionPoint hp).symm ▸ hQ⟩

/-- The solution of the zero of a solution. -/
@[simp]
theorem ZerosWith.point_ofSolution {p : V} (hp : D.IsSolution p) (hQ : Q p) :
    (ofSolution hp hQ).point = p :=
  D.solution_solutionPoint hp

/-- Zeros converge when their solutions do in order four. -/
theorem ZerosWith.tendsto_iff {α : Type*} {l : Filter α} {y : α → D.ZerosWith Q}
    {y₀ : D.ZerosWith Q} :
    Tendsto y l (𝓝 y₀) ↔
      Tendsto (fun a => hT.embed 4 (y a).point) l (𝓝 (hT.embed 4 y₀.point)) := by
  simp only [point, (D.solution_spec _).2, tendsto_subtype_rng]

/-- Zeros moved by `J` are the zeros with a property, when `J` detects it. -/
def zerosWithEquiv (J : D.dom 3 → D.dom 3)
    (hJ : ∀ x : {x : D.dom 3 // D.eqMap le_rfl x = 0}, J x ≠ 0 ↔ Q (D.solution x)) :
    {x : D.dom 3 // J x ≠ 0 ∧ D.eqMap le_rfl x = 0} ≃ₜ D.ZerosWith Q where
  toFun x := ⟨⟨x.1, x.2.2⟩, (hJ ⟨x.1, x.2.2⟩).1 x.2.1⟩
  invFun x := ⟨x.1.1, (hJ x.1).2 x.2, x.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- A map of the ambient space that locally carries moved zeros to moved zeros in their class
gives a map of the zeros with the property. -/
theorem exists_lift_of_deck {N : Type*} (J : D.dom 3 → D.dom 3)
    (hJ : ∀ x : {x : D.dom 3 // D.eqMap le_rfl x = 0}, J x ≠ 0 ↔ Q (D.solution x))
    (q : D.ZerosWith Q → N)
    (hdeck : ∀ y z, q (zerosWithEquiv J hJ y) = q (zerosWithEquiv J hJ z) →
      ∃ F : D.dom 3 → D.dom 3, ContinuousAt F y.1 ∧ F y.1 = z.1 ∧
        ∀ᶠ w in 𝓝 y, ∃ h : J (F w.1) ≠ 0 ∧ D.eqMap le_rfl (F w.1) = 0,
          q (zerosWithEquiv J hJ ⟨F w.1, h⟩) = q (zerosWithEquiv J hJ w))
    (y z : D.ZerosWith Q) (h : q y = q z) :
    ∃ s : D.ZerosWith Q → D.ZerosWith Q,
      ContinuousAt s y ∧ s y = z ∧ ∀ᶠ w in 𝓝 y, q (s w) = q w := by
  classical
  set e := zerosWithEquiv J hJ
  obtain ⟨F, hF, hFy, hev⟩ := hdeck (e.symm y) (e.symm z) (by simpa using h)
  replace hev : ∀ᶠ w in 𝓝 y, ∃ hw : J (F w.1.1) ≠ 0 ∧ D.eqMap le_rfl (F w.1.1) = 0,
      q (e ⟨F w.1.1, hw⟩) = q w :=
    ((e.symm.continuous.tendsto y).eventually hev).mono fun w ⟨hw, hq⟩ =>
      ⟨hw, hq.trans (congrArg q (e.apply_symm_apply w))⟩
  replace hF : ContinuousAt F y.1.1 := hF
  have hy : J (F y.1.1) ≠ 0 ∧ D.eqMap le_rfl (F y.1.1) = 0 := by
    rw [show F y.1.1 = z.1.1 from hFy]
    exact (e.symm z).2
  refine ⟨fun w => if hw : J (F w.1.1) ≠ 0 ∧ D.eqMap le_rfl (F w.1.1) = 0 then e ⟨F w.1.1, hw⟩
    else z, ?_, ?_, hev.mono fun w ⟨hw, hq⟩ => by simp only [dif_pos hw]; exact hq⟩
  · refine IsInducing.subtypeVal.continuousAt_iff.2
      (IsInducing.subtypeVal.continuousAt_iff.2 ?_)
    have hFc : ContinuousAt (fun w : D.ZerosWith Q => F w.1.1) y :=
      Tendsto.comp hF ((continuous_subtype_val.comp continuous_subtype_val).tendsto y)
    refine hFc.congr_of_eventuallyEq (hev.mono fun w ⟨hw, _⟩ => ?_)
    simp [dif_pos hw, e, zerosWithEquiv]
  · simp only [dif_pos hy]
    exact Subtype.ext (Subtype.ext hFy)

variable {J : V →ₗ[ℝ] V} (hJb : hT.IsScaleBounded (3 + 1) (3 + 1) J) (hPJ : ∀ u, D.P (J u) = J u)

/-- On zeros the operator detects the property of the solution when it does so on solutions. -/
theorem domMap_ne_zero_iff (hJQ : ∀ p, D.IsSolution p → (J p ≠ 0 ↔ Q p))
    (x : {x : D.dom 3 // D.eqMap le_rfl x = 0}) :
    D.domMap hJb hPJ x.1 ≠ 0 ↔ Q (D.solution x) :=
  (D.domMap_eq_zero_iff hJb hPJ (D.solution_spec x).2).not.trans (hJQ _ (D.solution_spec x).1)

include hJb hPJ in
/-- **The manifold of solutions with a property.**  Let `J` detect the property, let its rotations
keep the zeros, let the solutions with the property be regular and let the index be `n + 1`.  If
`q` identifies exactly the related ones, related solutions with nearby fixed parts differ by a
rotation, related solutions are exchanged by affine deck maps and `q` is open and onto once it has
local lifts, its target is a manifold of dimension `n` with local lifts smooth in every order,
to which smooth families of solutions map smoothly. -/
theorem exists_isManifold_zerosWith (hJ3 : ∀ u, J (J (J u)) = -J u)
    (hJQ : ∀ p, D.IsSolution p → (J p ≠ 0 ↔ Q p)) {N : Type*} [TopologicalSpace N]
    (q : D.ZerosWith Q → N) {R : V → V → Prop}
    (hq : ∀ y z : D.ZerosWith Q, q y = q z ↔ R y.point z.point) {n : ℕ}
    (hindex : (finrank ℝ ↥(LinearMap.ker T ⊓ LinearMap.range D.P) : ℤ) -
      finrank ℝ ↥(LinearMap.ker T ⊓ LinearMap.range D.Q) = n + 1)
    (hrot : ∀ p, D.P p = p → T p + D.B p p + D.src = 0 → J p ≠ 0 → ∀ c : ℂ, ‖c‖ = 1 →
      J (p + c.im • J p + (1 - c.re) • J (J p)) ≠ 0 ∧
        T (p + c.im • J p + (1 - c.re) • J (J p)) +
            D.B (p + c.im • J p + (1 - c.re) • J (J p)) (p + c.im • J p + (1 - c.re) • J (J p)) +
          D.src = 0)
    (hreg : ∀ p, D.IsSolution p → Q p → D.IsRegularAt p)
    (hrotR : ∀ p, D.P p = p → T p + D.B p p + D.src = 0 → ∀ c : ℂ, ‖c‖ = 1 →
      R p (p + c.im • J p + (1 - c.re) • J (J p)))
    (hdisc : ∃ δ > (0 : ℝ), ∀ p p', D.P p = p → D.P p' = p' → T p + D.B p p + D.src = 0 →
      T p' + D.B p' p' + D.src = 0 → R p p' →
      ‖hT.embed (3 + 1) ((p' + J (J p')) - (p + J (J p)))‖ < δ →
      ∃ c : ℂ, ‖c‖ = 1 ∧ p' = p + c.im • J p + (1 - c.re) • J (J p))
    (hdeck : ∀ p p', D.P p = p → D.P p' = p' → T p + D.B p p + D.src = 0 →
      T p' + D.B p' p' + D.src = 0 → R p p' →
      ∃ (L : V →ₗ[ℝ] V) (v : V), hT.IsScaleBounded (3 + 1) (3 + 1) L ∧
        (∀ u, D.P (L u) = L u) ∧ D.P v = v ∧ p' = L p + v ∧
        ∀ w, D.P w = w → T w + D.B w w + D.src = 0 →
          T (L w + v) + D.B (L w + v) (L w + v) + D.src = 0 ∧ R (L w + v) w ∧
            (J w ≠ 0 → J (L w + v) ≠ 0))
    (hopen : (∀ y z, q y = q z → ∃ s : D.ZerosWith Q → D.ZerosWith Q,
      ContinuousAt s y ∧ s y = z ∧ ∀ᶠ w in 𝓝 y, q (s w) = q w) → IsOpenQuotientMap q) :
    ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N, IsManifold (𝓡 n) ∞ N ∧
      (∀ u : N, ∃ (W : Set N) (σ : N → V), IsOpen W ∧ u ∈ W ∧
        (∀ k, ContMDiffOn (𝓡 n) 𝓘(ℝ, UniformSpace.Completion V) ∞
          (fun w => hT.embed k (σ w)) W) ∧
        ∀ w ∈ W, ∃ y : D.ZerosWith Q, y.point = σ w ∧ q y = w) ∧
      ∀ (k : ℕ) (U : Set (EuclideanSpace ℝ (Fin k))) (c : EuclideanSpace ℝ (Fin k) → V)
        (f : EuclideanSpace ℝ (Fin k) → N), IsOpen U → (∀ a, D.P (c a) = c a) →
        ContDiffOn ℝ ∞ (fun a => hT.embed 4 (c a)) U →
        (∀ a ∈ U, ∃ y : D.ZerosWith Q, y.point = c a ∧ q y = f a) →
        ContMDiffOn (𝓡 k) (𝓡 n) ∞ f U := by
  set e := zerosWithEquiv (D.domMap hJb hPJ) (D.domMap_ne_zero_iff hJb hPJ hJQ)
  have hpt : ∀ (y : {x // D.domMap hJb hPJ x ≠ 0 ∧ D.eqMap le_rfl x = 0}) p (hp : D.P p = p),
      y.1 = D.point hp → (e y).point = p := fun y p hp h =>
    hT.embed_injective 4 ((D.solution_spec ⟨y.1, y.2.2⟩).2.trans (congrArg Subtype.val h))
  have hqe : ∀ y z p p' (hp : D.P p = p) (hp' : D.P p' = p'), y.1 = D.point hp →
      z.1 = D.point hp' → (q (e y) = q (e z) ↔ R p p') := fun y z p p' hp hp' hy hz => by
    rw [hq, hpt y p hp hy, hpt z p' hp' hz]
  have hd := D.domMap_deck hJb hPJ hqe hdeck
  have hopen' : IsOpenQuotientMap fun y => q (e y) :=
    (hopen (exists_lift_of_deck _ _ q fun y z h => (hd y z h).imp fun F hF =>
      ⟨hF.1.continuousAt, hF.2⟩)).comp e.isOpenQuotientMap
  have hregE : ∀ x, D.domMap hJb hPJ x ≠ 0 → D.eqMap le_rfl x = 0 →
      Function.Surjective (D.eqDeriv le_rfl x) := fun x hx hx0 => by
    let y := e ⟨x, hx, hx0⟩
    exact (D.surjective_iff_isRegularAt le_rfl y.isSolution_point.1
      (D.solution_spec ⟨x, hx0⟩).2).2 (hreg _ y.isSolution_point y.property_point)
  refine (D.exists_isManifold_solutions (D.domMap hJb hPJ) (D.domMap_cube hJb hPJ hJ3) hindex
    (fun x hx hx0 c hc => D.eqMap_rotatePhase_domMap hJb hPJ le_rfl
      (fun p hp hp0 hne => hrot p hp hp0 hne c hc) hx hx0)
    hregE _ hopen' (D.domMap_fibre hJb hPJ hJ3 hqe hrotR hdisc) hd).imp
    fun cs ⟨hman, hlift, hfam⟩ => ⟨hman, fun u => ?_, fun k U c f hU hcP hc hcf => ?_⟩
  · obtain ⟨W, σ, hWo, hu, hσ, hσq⟩ := hlift u
    refine ⟨W, σ, hWo, hu, hσ, fun w hw => ?_⟩
    obtain ⟨hP, x, hx, hxq⟩ := hσq w hw
    exact ⟨e x, hpt x (σ w) hP (Subtype.ext hx.symm), hxq⟩
  · have : CompleteSpace (D.dom 3) :=
      (SolvableOperator.isClosed_part _ D.apply_P).completeSpace_coe
    refine hfam k U (fun a => D.point (hcP a)) f hU
      (((D.dom 3).orthogonalProjectionOnto.contDiff.comp_contDiffOn hc).congr fun a _ =>
        ((D.dom 3).orthogonalProjectionOnto_mem_subspace_eq_self (D.point (hcP a))).symm)
      fun a ha => ?_
    obtain ⟨y, hy, hyq⟩ := hcf a ha
    have he : (e.symm y).1 = D.point (hcP a) :=
      Subtype.ext ((D.solution_spec y.1).2.symm.trans (congrArg (hT.embed 4) hy))
    refine ⟨he ▸ (e.symm y).2, hyq ▸ congrArg q ?_⟩
    exact (congrArg e (Subtype.ext he.symm)).trans (e.apply_symm_apply y)

end SpectralFlow.SemilinearEquation

end
