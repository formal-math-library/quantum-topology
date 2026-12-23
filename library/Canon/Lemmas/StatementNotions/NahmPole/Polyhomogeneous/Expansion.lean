/-
Expansions at the boundary and their bootstrap for a system `y ∂_y v + r v = g`.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Polyhomogeneous.ScalarEquation

/-!
# Expansions at the boundary and the bootstrap

On an open set `W` of coordinates a function has an expansion to order `M` when it is a finite sum
of terms, with coefficients smooth on the whole boundary part of `W`, and a remainder conormal of
order `M` near each boundary point.  A conormal solution of `y ∂_y v + r v = g`, where `g` is linear
in `v`, `y ∂_y v` and `∂ₓ v` with coefficients that have expansions to every order and decay, has
expansions to every order: each round gains half the order of decay.

## Main definitions

* `KapustinWitten.IsConormalNear W M f`: conormal of order `M` on every box in `W`.
* `KapustinWitten.HasExpansionTo W M f`: an expansion to order `M`.

## Main results

* `KapustinWitten.hasExpansionTo_of_equation`: the scalar step.
* `KapustinWitten.hasExpansionTo_of_system`: the bootstrap.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KapustinWitten

/-- The boundary part of a set of coordinates. -/
def boundaryPart (W : Set Coord) : Set (Fin 3 → ℝ) := {x | (Fin.snoc x 0 : Coord) ∈ W}

/-- It is open for an open set. -/
theorem isOpen_boundaryPart {W : Set Coord} (hW : IsOpen W) : IsOpen (boundaryPart W) := by
  refine hW.preimage (continuous_pi fun μ => ?_)
  induction μ using Fin.lastCases with
  | last => simp only [Fin.snoc_last]; exact continuous_const
  | cast a => simp only [Fin.snoc_castSucc]; exact continuous_apply a

/-- A box in `W` lies over the boundary part. -/
theorem subset_boundaryPart {U : Set (Fin 3 → ℝ)} {Y : ℝ} (hY : 0 < Y) {W : Set Coord}
    (hUW : boundaryBox U Y ⊆ W) : U ⊆ boundaryPart W := fun x hx =>
  hUW ⟨by simpa [Fin.init_snoc] using hx, by simpa [snoc_height] using hY⟩

/-- Over each boundary point of an open set there is a box in it. -/
theorem exists_boundaryBox_subset {W : Set Coord} (hW : IsOpen W) {x : Fin 3 → ℝ}
    (hx : x ∈ boundaryPart W) :
    ∃ U Y, IsOpen U ∧ 0 < Y ∧ x ∈ U ∧ boundaryBox U Y ⊆ W := by
  obtain ⟨δ, hδ, hδW⟩ := Metric.isOpen_iff.1 hW _ hx
  refine ⟨Metric.ball x δ, δ, Metric.isOpen_ball, hδ, Metric.mem_ball_self hδ, fun z hz => hδW ?_⟩
  rw [Metric.mem_ball, dist_pi_lt_iff hδ]
  intro μ
  induction μ using Fin.lastCases with
  | last => rw [Fin.snoc_last, Real.dist_eq, sub_zero]; exact hz.2
  | cast a =>
    rw [Fin.snoc_castSucc]
    exact (dist_le_pi_dist (Fin.init z) x a).trans_lt hz.1

variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Conormal of order `M` on every box in `W`. -/
def IsConormalNear (W : Set Coord) (M : ℝ) (f : Coord → E) : Prop :=
  ∀ U Y, IsOpen U → 0 < Y → boundaryBox U Y ⊆ W → IsConormal M (boundaryBox U Y) f

namespace IsConormalNear

variable {W : Set Coord} {M M' : ℝ} {f g : Coord → E}

/-- A conormal function on `W` is conormal near its boundary. -/
theorem of_isConormal (h : IsConormal M W f) : IsConormalNear W M f :=
  fun _ _ _ _ hUW => h.mono_set hUW

/-- A smaller order. -/
theorem mono (h : IsConormalNear W M f) (hM : M' ≤ M) : IsConormalNear W M' f :=
  fun U Y hU hY hUW => (h U Y hU hY hUW).mono hM

/-- A function equal over the boundary part where `y > 0`. -/
theorem congr (h : IsConormalNear W M f)
    (he : EqOn f g (W ∩ tangentialProj ⁻¹' boundaryPart W ∩ upperPart)) :
    IsConormalNear W M g := fun U Y hU hY hUW =>
  (h U Y hU hY hUW).congr (isOpen_boundaryBox hU Y) fun _ hz =>
    he ⟨⟨hUW hz.1, subset_boundaryPart hY hUW hz.1.1⟩, hz.2⟩

/-- A sum. -/
theorem add (hf : IsConormalNear W M f) (hg : IsConormalNear W M g) :
    IsConormalNear W M fun z => f z + g z :=
  fun U Y hU hY hUW => (hf U Y hU hY hUW).add (isOpen_boundaryBox hU Y) (hg U Y hU hY hUW)

/-- A finite sum. -/
theorem sum {κ : Type*} (s : Finset κ) {h : κ → Coord → E}
    (hh : ∀ k ∈ s, IsConormalNear W M (h k)) : IsConormalNear W M fun z => ∑ k ∈ s, h k z :=
  fun U Y hU hY hUW => IsConormal.sum (isOpen_boundaryBox hU Y) s fun k hk => hh k hk U Y hU hY hUW

/-- A bounded linear image. -/
theorem clm (hf : IsConormalNear W M f) (L : E →L[ℝ] F) : IsConormalNear W M fun z => L (f z) :=
  fun U Y hU hY hUW => (hf U Y hU hY hUW).clm (isOpen_boundaryBox hU Y) L

/-- A bilinear image. -/
theorem bilinear (B : E →L[ℝ] F →L[ℝ] H) {k : Coord → F} (hf : IsConormalNear W M f)
    (hk : IsConormalNear W M' k) : IsConormalNear W (M + M') fun z => B (f z) (k z) :=
  fun U Y hU hY hUW => (hf U Y hU hY hUW).bilinear (isOpen_boundaryBox hU Y) B (hk U Y hU hY hUW)

end IsConormalNear

/-- A finite sum of terms is conormal near the boundary, of some order. -/
theorem exists_isConormalNear_of_mem {W : Set Coord} (hW : IsOpen W) {T : Coord → ℂ}
    (hT : T ∈ termSubmodule (boundaryPart W)) : ∃ M, IsConormalNear W M T := by
  have hX := isOpen_boundaryPart hW
  induction hT using Submodule.span_induction with
  | zero => exact ⟨0, fun U Y _ _ _ => IsConormal.zero⟩
  | add x y _ _ hx hy =>
    obtain ⟨M, hM⟩ := hx
    obtain ⟨M', hM'⟩ := hy
    exact ⟨min M M', (hM.mono (min_le_left _ _)).add (hM'.mono (min_le_right _ _))⟩
  | smul r x _ hx =>
    obtain ⟨M, hM⟩ := hx
    exact ⟨M, hM.clm (ContinuousLinearMap.mul ℝ ℂ r)⟩
  | mem x hx =>
    obtain ⟨γ, p, c, hc, rfl⟩ := hx
    exact ⟨γ.re - 1, fun U Y hU hY hUW => isConormal_complexTerm hU γ p
      (hc.mono (subset_boundaryPart hY hUW)) (by linarith)⟩

/-- `f` is a finite sum of terms, with coefficients smooth on the boundary part of `W`, and a
remainder conormal of order `M` near the boundary. -/
def HasExpansionTo (W : Set Coord) (M : ℝ) (f : Coord → ℂ) : Prop :=
  ∃ T ∈ termSubmodule (boundaryPart W), IsConormalNear W M fun z => f z - T z

namespace HasExpansionTo

variable {W : Set Coord} {M M' : ℝ} {f g : Coord → ℂ}

/-- A conormal function has an expansion without terms. -/
theorem of_isConormalNear (h : IsConormalNear W M f) : HasExpansionTo W M f :=
  ⟨0, zero_mem _, by simpa using h⟩

/-- A finite sum of terms. -/
theorem of_mem (h : f ∈ termSubmodule (boundaryPart W)) : HasExpansionTo W M f :=
  ⟨f, h, fun U Y _ _ _ => by simpa using (IsConormal.zero (E := ℂ))⟩

/-- A smaller order. -/
theorem mono (h : HasExpansionTo W M f) (hM : M' ≤ M) : HasExpansionTo W M' f := by
  obtain ⟨T, hT, hR⟩ := h
  exact ⟨T, hT, hR.mono hM⟩

/-- A function equal over the boundary part where `y > 0`. -/
theorem congr (h : HasExpansionTo W M f)
    (he : EqOn f g (W ∩ tangentialProj ⁻¹' boundaryPart W ∩ upperPart)) :
    HasExpansionTo W M g := by
  obtain ⟨T, hT, hR⟩ := h
  exact ⟨T, hT, hR.congr fun z hz => congrArg (· - T z) (he hz)⟩

/-- A sum. -/
theorem add (hf : HasExpansionTo W M f) (hg : HasExpansionTo W M g) :
    HasExpansionTo W M fun z => f z + g z := by
  obtain ⟨T, hT, hR⟩ := hf
  obtain ⟨T', hT', hR'⟩ := hg
  refine ⟨T + T', add_mem hT hT', (hR.add hR').congr fun z _ => ?_⟩
  simp only [Pi.add_apply]; ring

/-- A finite sum. -/
theorem sum {κ : Type*} (s : Finset κ) {h : κ → Coord → ℂ}
    (hh : ∀ k ∈ s, HasExpansionTo W M (h k)) : HasExpansionTo W M fun z => ∑ k ∈ s, h k z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, zero_mem _, fun U Y _ _ _ => by simpa using (IsConormal.zero (E := ℂ))⟩
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (hh k (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hh i (Finset.mem_insert_of_mem hi))

/-- **A product with a decaying coefficient.**  A coefficient with expansions to every order that
is conormal of order `δ` raises the order of an expansion by `δ`. -/
theorem mul (hW : IsOpen W) {k : Coord → ℂ} {δ : ℝ} (hk : ∀ N, HasExpansionTo W N k)
    (hkδ : IsConormalNear W δ k) (hf : HasExpansionTo W M f) :
    HasExpansionTo W (M + δ) fun z => k z * f z := by
  obtain ⟨T, hT, hR⟩ := hf
  obtain ⟨σ, hσ⟩ := exists_isConormalNear_of_mem hW hT
  obtain ⟨S, hS, hQ⟩ := hk (M + δ - σ)
  refine ⟨S * T, mul_mem_termSubmodule hS hT, ?_⟩
  have h1 := (hQ.bilinear (ContinuousLinearMap.mul ℝ ℂ) hσ).mono
    (le_of_eq (sub_add_cancel (M + δ) σ).symm)
  have h2 := (hkδ.bilinear (ContinuousLinearMap.mul ℝ ℂ) hR).mono (le_of_eq (add_comm M δ))
  refine (h1.add h2).congr fun z _ => ?_
  simp only [ContinuousLinearMap.mul_apply', Pi.mul_apply]
  ring

/-- A conormal derivative. -/
theorem deriv (hW : IsOpen W) (hf : HasExpansionTo W M f) (μ : Fin 4) :
    HasExpansionTo W M (conormalDeriv [μ] f) := by
  obtain ⟨T, hT, hR⟩ := hf
  have hX := isOpen_boundaryPart hW
  obtain ⟨S, hS, hSe⟩ := exists_deriv_mem_termSubmodule hX μ hT
  refine ⟨S, hS, fun U Y hU hY hUW => ((hR U Y hU hY hUW).deriv μ).congr
    (isOpen_boundaryBox hU Y) fun z hz => ?_⟩
  have hz' : z ∈ tangentialProj ⁻¹' boundaryPart W ∩ upperPart :=
    ⟨subset_boundaryPart hY hUW hz.1.1, hz.2⟩
  have hsT := contDiffAt_of_mem_termSubmodule hX hT hz'
  have hsR := ((hR U Y hU hY hUW) 0).1 z hz
  have hsf : DifferentiableAt ℝ f z := by
    simpa using (hsR.add hsT).differentiableAt (by simp)
  rw [← hSe hz']
  simp only [conormalDeriv]
  rw [fderiv_fun_sub hsf (hsT.differentiableAt (by simp))]
  simp [smul_sub]

end HasExpansionTo

/-- The limit of `y ^ r ρ` at the boundary, without reference to a box. -/
def boundaryLimit (r : ℝ) (ρ : Coord → ℂ) (x : Fin 3 → ℝ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) (weightedValue r ρ x)

/-- On a box the limit is the boundary value. -/
theorem IsScalarSolution.boundaryLimit_eq {U : Set (Fin 3 → ℝ)} {Y r σ b : ℝ} {ρ g : Coord → ℂ}
    (h : IsScalarSolution U Y r σ b ρ g) (hY : 0 < Y) (he : 0 < b + r) {x : Fin 3 → ℝ}
    (hx : x ∈ U) : boundaryLimit r ρ x = boundaryValue Y r ρ x := by
  obtain ⟨C, -, hC⟩ := h.exists_boundaryValue_sub_le hY he (isCompact_singleton (x := x))
    (singleton_subset_iff.2 hx) (half_lt_self hY)
  refine Tendsto.limUnder_eq ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hpow : Tendsto (fun y : ℝ => C * y ^ (b + r)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow he.ne'] using
      ((Real.continuousAt_rpow_const (0 : ℝ) _ (Or.inr he.le)).tendsto.const_mul C).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  refine squeeze_zero' (Eventually.of_forall fun y => norm_nonneg _) ?_ hpow
  filter_upwards [Ioo_mem_nhdsGT (half_pos hY)] with y hy
  exact hC x rfl y hy.1 hy.2.le

/-- **The scalar step.**  A function conormal near the boundary with `y ∂_y f + r f` expanded to
order `b` has itself an expansion to order `b`, for `b + r ≠ 0`. -/
theorem hasExpansionTo_of_equation {W : Set Coord} (hW : IsOpen W) {r σ b : ℝ} {f g : Coord → ℂ}
    (hf : IsConormalNear W σ f)
    (heq : EqOn (fun z => conormalDeriv [3] f z + (r : ℂ) * f z) g (W ∩ upperPart))
    (hg : HasExpansionTo W b g) (hb : b + r ≠ 0) : HasExpansionTo W b f := by
  obtain ⟨T, hT, hR⟩ := hg
  have hX := isOpen_boundaryPart hW
  obtain ⟨u, hu, hue⟩ := exists_solution_termSubmodule hX (r : ℂ) hT
  obtain ⟨σu, hσu⟩ := exists_isConormalNear_of_mem hW hu
  set ρ : Coord → ℂ := fun z => f z - u z
  have hsol : ∀ U Y, IsOpen U → 0 < Y → boundaryBox U Y ⊆ W →
      IsScalarSolution U Y r (min σ σu) b ρ (fun z => g z - T z) := by
    intro U Y hU hY hUW
    refine ⟨?_, hR U Y hU hY hUW, fun z hz => ?_⟩
    · have := (((hf.mono (min_le_left σ σu)).add ((hσu.mono (min_le_right σ σu)).clm
        (-ContinuousLinearMap.id ℝ ℂ))).congr (g := ρ) fun z _ => by simp [ρ, sub_eq_add_neg])
      exact this U Y hU hY hUW
    · have hz' : z ∈ tangentialProj ⁻¹' boundaryPart W ∩ upperPart :=
        ⟨subset_boundaryPart hY hUW hz.1.1, hz.2⟩
      have e1 := heq ⟨hUW hz.1, hz.2⟩
      have e2 := hue hz'
      simp only at e1 e2
      simp only [← e1, ← e2, ρ, conormalDeriv]
      rw [fderiv_fun_sub (((hf U Y hU hY hUW) 0).1 z hz |>.differentiableAt (by simp))
        ((contDiffAt_of_mem_termSubmodule hX hu hz').differentiableAt (by simp))]
      simp [smul_sub]
      ring
  rcases lt_or_gt_of_ne hb with hneg | hpos
  · exact ⟨u, hu, fun U Y hU hY hUW => (hsol U Y hU hY hUW).isConormal hU hY hneg⟩
  set L := boundaryLimit r ρ
  have hL : ContDiffOn ℝ ∞ L (boundaryPart W) := fun x hx => by
    obtain ⟨U, Y, hU, hY, hxU, hUW⟩ := exists_boundaryBox_subset hW hx
    exact ((((hsol U Y hU hY hUW).contDiffOn_boundaryValue hU hY hpos).congr fun x' hx' =>
      (hsol U Y hU hY hUW).boundaryLimit_eq hY hpos hx').contDiffAt
        (hU.mem_nhds hxU)).contDiffWithinAt
  refine ⟨u + complexTerm (-r : ℂ) 0 L, add_mem hu (complexTerm_mem _ _ hL),
    fun U Y hU hY hUW => ?_⟩
  refine ((hsol U Y hU hY hUW).isConormal_sub hU hY hpos).congr (isOpen_boundaryBox hU Y)
    fun z hz => ?_
  simp only [Pi.add_apply, ρ, complexTerm, L,
    (hsol U Y hU hY hUW).boundaryLimit_eq hY hpos hz.1.1]
  ring

/-- **The bootstrap.**  A system `y ∂_y v + r v = ∑ P (y ∂_y v) + ∑ Q (∂ₓ v) + ∑ K v` whose
coefficients have expansions to every order and are conormal of a positive order `δ` has conormal
solutions with expansions to every order. -/
theorem hasExpansionTo_of_system {W : Set Coord} (hW : IsOpen W) {ι : Type*} [Fintype ι]
    {r : ι → ℝ} {σ δ : ℝ} (hδ : 0 < δ) {v : ι → Coord → ℂ} (hv : ∀ i, IsConormalNear W σ (v i))
    {K : ι → ι → Coord → ℂ} {P : ι → ι → Fin 4 → Coord → ℂ}
    (hK : ∀ i j, (∀ N, HasExpansionTo W N (K i j)) ∧ IsConormalNear W δ (K i j))
    (hP : ∀ i j μ, (∀ N, HasExpansionTo W N (P i j μ)) ∧ IsConormalNear W δ (P i j μ))
    (heq : ∀ i, EqOn (fun z => conormalDeriv [3] (v i) z + (r i : ℂ) * v i z)
      (fun z => ∑ j, (K i j z * v j z + ∑ μ, P i j μ z * conormalDeriv [μ] (v j) z))
      (W ∩ upperPart)) (M : ℝ) (i : ι) : HasExpansionTo W M (v i) := by
  suffices h : ∀ k : ℕ, ∀ i, HasExpansionTo W (σ + k * (δ / 2)) (v i) by
    obtain ⟨k, hk⟩ := exists_nat_gt ((M - σ) / (δ / 2))
    exact (h k i).mono (by rw [div_lt_iff₀ (half_pos hδ)] at hk; linarith)
  intro k
  induction k with
  | zero => exact fun i => .of_isConormalNear (by simpa using hv i)
  | succ k ih =>
    intro i
    set M₀ := σ + k * (δ / 2)
    have hg : HasExpansionTo W (M₀ + δ)
        fun z => ∑ j, (K i j z * v j z + ∑ μ, P i j μ z * conormalDeriv [μ] (v j) z) :=
      HasExpansionTo.sum _ fun j _ => ((ih j).mul hW (hK i j).1 (hK i j).2).add
        (HasExpansionTo.sum _ fun μ _ =>
          ((ih j).deriv hW μ).mul hW (hP i j μ).1 (hP i j μ).2)
    by_cases hb : M₀ + δ + r i = 0
    · refine (hasExpansionTo_of_equation hW (hv i) (heq i)
        (hg.mono (show M₀ + δ / 2 ≤ M₀ + δ by linarith)) (by linarith)).mono ?_
      simp only [M₀]; push_cast; linarith
    · refine (hasExpansionTo_of_equation hW (hv i) (heq i) hg hb).mono ?_
      simp only [M₀]; push_cast; linarith

end KapustinWitten
