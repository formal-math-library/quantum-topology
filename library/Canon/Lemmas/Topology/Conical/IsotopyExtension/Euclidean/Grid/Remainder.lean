/-
The isotopy left over by a grid solution at all times.
-/
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Euclidean.Grid.Solution

/-!
# The isotopy left over by a grid solution

A grid solution of an isotopy with the time as a further parameter is a flow.  The isotopy left
over by it stands still near the cells where the flow is exact and above a height, and moves a
point to one which is close in the grid to its image under the isotopy.

## Main definitions

* `Topology.PartialFamily.leftOver H Φ`.

## Main results

* `Topology.EuclideanFactor.GridSolution.leftOver_eq_self`,
  `Topology.EuclideanFactor.GridSolution.leftOver_close`.
-/

open Set Filter

noncomputable section

namespace Topology

open PartialFamily CubicalGrid

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : ConicallySmoothStratifiedSpace}

/-- The isotopy left over by `Φ` from the isotopy with bent time, with bent time again. -/
def PartialFamily.leftOver (H Φ : PartialFamily (ℝ × E) Y) : PartialFamily (ℝ × E) Y :=
  (H.clamp.trans Φ.symm).clamp

namespace EuclideanFactor

variable {m : ℕ} {P : EuclideanFactor (Fin m → ℝ) Y} {H Φ : PartialFamily (ℝ × E) Y}
  {U K : Set E} {B : Set (Fin m → ℝ)} {A₀ : Set (E × (Fin m → ℝ))} {h ρ δ a r ε : ℝ}
  {S : Set (Fin m → ℤ)}
  {W : Set Y.carrier}

theorem GridSolution.startsAtId (hs : H.StartsAtId)
    (hΦ : P.GridSolution H.clamp.mulTime Φ a B S (Icc (0 : ℝ) 1 ×ˢ K) W r ε) :
    Φ.StartsAtId := fun e y _ =>
  hΦ.trivial (0, e) (fun τ y hy => by
    simp only [PartialFamily.mulTime, mem_pullback_source, pullback_fn, mul_zero] at hy ⊢
    exact hs.clamp _ _ hy) y

theorem GridSolution.leftOver_startsAtId (hs : H.StartsAtId)
    (hΦ : P.GridSolution H.clamp.mulTime Φ a B S (Icc (0 : ℝ) 1 ×ˢ K) W r ε) :
    (H.leftOver Φ).StartsAtId :=
  (hs.clamp.trans_symm (hΦ.startsAtId hs) hΦ.isMove).clamp

theorem IsShortIsotopy.mem_leftOver_source (hs : P.IsShortIsotopy H U B A₀ h ρ δ)
    (hΦ : Φ.IsMove) {τ : ℝ} {e : E} (he : e ∈ U) {y : Y.carrier} (hy : y ∈ P.over B) :
    ((τ, e), y) ∈ (H.leftOver Φ).source ∧ (H.leftOver Φ).fn ((τ, e), y) =
      Φ.symm.fn ((Real.smoothTransition τ, e),
        H.fn ((Real.smoothTransition (Real.smoothTransition τ), e), y)) := by
  have hs' : ((Real.smoothTransition τ, e), y) ∈ H.clamp.source :=
    (mem_clamp_source _).2 (hs.mem_source _
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩ e he y hy)
  refine ⟨(mem_clamp_source _).2 (mem_trans_source.2 ⟨hs', hΦ.mem_target _⟩), ?_⟩
  rw [PartialFamily.leftOver, clamp_fn, fn_trans hs', clamp_fn]

theorem IsShortIsotopy.leftOver_eq_self (hs : P.IsShortIsotopy H U B A₀ h ρ δ) (hΦ : Φ.IsMove)
    {τ : ℝ} {e : E} (he : e ∈ U) {y : Y.carrier} (hy : y ∈ P.over B)
    (heq : ∀ σ ∈ Icc (0 : ℝ) 1,
      Φ.fn ((σ, e), y) = H.fn ((Real.smoothTransition σ, e), y)) :
    (H.leftOver Φ).fn ((τ, e), y) = y := by
  rw [(hs.mem_leftOver_source hΦ he hy).2,
    ← heq _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩]
  exact hΦ.symm_fn_fn ((Real.smoothTransition τ, e), y)

/-- Near the cells of the flow the isotopy left over stands still. -/
theorem GridSolution.leftOver_eq_self (hs : P.IsShortIsotopy H U B A₀ h ρ δ)
    (hΦ : P.GridSolution H.clamp.mulTime Φ a B S (Icc (0 : ℝ) 1 ×ˢ K) W r ε) (hKU : K ⊆ U)
    {τ : ℝ} {e : E} (he : e ∈ K) {z : Fin m → ℤ} (hz : z ∈ S) (hzB : box a z (a / 2) ⊆ B)
    {y : Y.carrier} (hyB : y ∈ P.over B) (hy : y ∈ P.over (box a z r)) :
    (H.leftOver Φ).fn ((τ, e), y) = y :=
  hs.leftOver_eq_self hΦ.isMove (hKU he) hyB fun σ hσ => by
    simpa [PartialFamily.mulTime] using hΦ.exact_near (σ, e) ⟨hσ, he⟩ z hz hzB y hy

/-- Near a cell over which the isotopy stands still the isotopy left over does so too. -/
theorem GridSolution.leftOver_eq_self_of_isStill (hs : P.IsShortIsotopy H U B A₀ h ρ δ)
    (hΦ : P.GridSolution H.clamp.mulTime Φ a B S (Icc (0 : ℝ) 1 ×ˢ K) W r ε) (hr : r ≤ a / 2)
    {τ : ℝ} {e : E} (he : e ∈ U) {z : Fin m → ℤ} (hz : P.IsStill H a B z e) {y : Y.carrier}
    (hyB : y ∈ P.over B) (hy : y ∈ P.over (box a z r)) :
    (H.leftOver Φ).fn ((τ, e), y) = y :=
  hs.leftOver_eq_self hΦ.isMove he hyB fun σ _ => by
    rw [hΦ.skip (σ, e) z (hz.clamp_mulTime σ) y hy, hz _
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩ y
      ⟨hy.1, hyB.2, box_mono hr hy.2⟩]

/-- Above the heights of the isotopy and of the flow the isotopy left over stands still. -/
theorem GridSolution.leftOver_eq_self_of_height (hs : P.IsShortIsotopy H U B A₀ h ρ δ)
    (hΦ : P.GridSolution H.clamp.mulTime Φ a B S (Icc (0 : ℝ) 1 ×ˢ K) W r ε) {τ : ℝ} {e : E}
    (he : e ∈ U) {y : Y.carrier} (hy : y ∈ P.over B) (hh : h ≤ P.height y) (hW : y ∉ W) :
    (H.leftOver Φ).fn ((τ, e), y) = y :=
  hs.leftOver_eq_self hΦ.isMove he hy fun σ _ => by
    rw [hΦ.eq_self (σ, e) y hW, hs.eq_of_le_height _
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩ e he y hy hh]

/-- The isotopy left over moves a point to one close in the grid to a point near it. -/
theorem GridSolution.leftOver_close (hs : P.IsShortIsotopy H U B A₀ h ρ δ)
    (hΦ : P.GridSolution H.clamp.mulTime Φ a B S (Icc (0 : ℝ) 1 ×ˢ K) W r ε)
    (hW : W ⊆ P.domain) {τ : ℝ} {e : E} (he : e ∈ U) {y : Y.carrier} (hy : y ∈ P.over B) :
    (H.leftOver Φ).fn ((τ, e), y) ∈ P.domain ∧ ∃ v : Fin m → ℝ, dist v (P.coord y) < δ ∧
      ∀ i, Close a r ε (P.coord ((H.leftOver Φ).fn ((τ, e), y)) i) (v i) := by
  have hI : Real.smoothTransition (Real.smoothTransition τ) ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  rw [(hs.mem_leftOver_source hΦ.isMove he hy).2]
  set v := H.fn ((Real.smoothTransition (Real.smoothTransition τ), e), y)
  set w := Φ.symm.fn ((Real.smoothTransition τ, e), v)
  have hwv : Φ.fn ((Real.smoothTransition τ, e), w) = v :=
    hΦ.isMove.fn_symm_fn ((Real.smoothTransition τ, e), v)
  have hv : v ∈ P.domain := hs.mem_domain _ hI e he y hy
  have hw : w ∈ P.domain :=
    (P.mem_domain_fn_iff hΦ.isMove hW hΦ.eq_self _ w).1 (hwv ▸ hv)
  refine ⟨hw, P.coord v, hs.dist_lt _ hI e he y hy, fun i => ?_⟩
  simpa only [hwv] using hΦ.close (Real.smoothTransition τ, e) w hw i

theorem GridSolution.leftOver_trivialAt
    (hΦ : P.GridSolution H.clamp.mulTime Φ a B S (Icc (0 : ℝ) 1 ×ˢ K) W r ε) {e : E}
    (he : H.TrivialAt e) : (H.leftOver Φ).TrivialAt e :=
  TrivialAt.clamp fun τ y hy => by
    have hy' := (mem_trans_source.1 hy).1
    rw [fn_trans hy', he.clamp τ y hy']
    exact hΦ.isMove.symm_fn_eq_self (z := ((τ, e), y))
      (hΦ.trivial (τ, e) (fun _ y hy => he.clamp _ y hy) y)

/-- At time one the flow carries the isotopy left over to the isotopy. -/
theorem GridSolution.fn_leftOver_one (hs : P.IsShortIsotopy H U B A₀ h ρ δ)
    (hΦ : P.GridSolution H.clamp.mulTime Φ a B S (Icc (0 : ℝ) 1 ×ˢ K) W r ε) {e : E}
    (he : e ∈ U) {y : Y.carrier} (hy : y ∈ P.over B) :
    Φ.fn ((1, e), (H.leftOver Φ).fn ((1, e), y)) = H.fn ((1, e), y) := by
  rw [(hs.mem_leftOver_source hΦ.isMove he hy).2]
  simp only [Real.smoothTransition.one]
  exact hΦ.isMove.fn_symm_fn ((1, e), H.fn ((1, e), y))

end EuclideanFactor

end Topology
