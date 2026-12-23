/-
The sets of the points with a singularity of a given type, in the normal forms of generic maps.
-/
import Canon.Geometry.Manifold.GenericMap.SingularityIndex
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The codimension of a singularity

The points at which a normal form of a generic map has a singularity of the type of this normal
form make up a coordinate subspace, of codimension `1` for the folds, `2` for the cusps and the 2D
Morse singularities and `3` for the other types. So the singular points of the last types are
isolated.

The coordinates of the source and the target are arbitrary, so that what is read off from the
normal form has to be independent of them. This is done for three things: a curve along which the
change of the map vanishes to a given order (`HasContact`), the critical points of the map followed
by the projection that forgets the first coordinate (`IsCritical`), and the points at which a curve
in a given set is tangent to the level sets of the last coordinate of the map (`IsTurn`).

## Main results

* `GenericMap.exists_hasIndexAt_normalForm_iff`: the set of the points with a singularity of the
  type of the normal form.
-/

open ComplementaryLemmas Filter Asymptotics Function
open scoped Manifold ContDiff Topology

namespace GenericMap

variable {n : ℕ}

/-- Along a curve through `q` with a velocity there, `F` differs from `F q` by `O(t ^ m)`. -/
def HasContact (m : ℕ) (F : (Fin n → ℝ) → Fin n → ℝ) (q : Fin n → ℝ) : Prop :=
  ∃ γ : ℝ → Fin n → ℝ, γ 0 = q ∧ (∃ v, v ≠ 0 ∧ HasDerivAt γ v 0) ∧
    (fun t => F (γ t) - F q) =O[𝓝 0] fun t => t ^ m

/-- A covector that vanishes on the first basis vector kills the image of the derivative. -/
def IsCritical [NeZero n] (F : (Fin n → ℝ) → Fin n → ℝ) (q : Fin n → ℝ) : Prop :=
  ∃ w : (Fin n → ℝ) →L[ℝ] ℝ, w ≠ 0 ∧ w (Pi.single 0 1) = 0 ∧
    HasFDerivAt (fun x => w (F x)) (0 : (Fin n → ℝ) →L[ℝ] ℝ) q

/-- Near `p` the map `F` reads `N` in the coordinates `σ` of the source and `ψ` of the target. -/
structure Reads (F N : (Fin n → ℝ) → Fin n → ℝ) (p : Fin n → ℝ)
    (σ ψ : (Fin n → ℝ) → Fin n → ℝ) : Prop where
  map_zero : σ 0 = p
  source : ∀ᶠ y in 𝓝 0, ∃ A : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ),
    HasFDerivAt σ (A : (Fin n → ℝ) →L[ℝ] Fin n → ℝ) y
  target : ∀ᶠ y in 𝓝 (F p), ∃ B : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ),
    HasFDerivAt ψ (B : (Fin n → ℝ) →L[ℝ] Fin n → ℝ) y
  eq : ∀ᶠ y in 𝓝 0, ψ (F (σ y)) = N y

/-- Near `p` the map `F` reads `N` in the coordinates `σ` of the source and `ψ` of the target, and
the latter are compatible with the projections. -/
structure _root_.ComplementaryLemmas.TriangularReads (F N : (Fin n → ℝ) → Fin n → ℝ) (p : Fin n → ℝ)
    (σ ψ : (Fin n → ℝ) → Fin n → ℝ) : Prop extends Reads F N p σ ψ where
  isTriangular : IsTriangularChartAt ψ (F p)

/-- Coordinates of the target compatible with the projections keep the orientations of the images of
the projections. -/
theorem _root_.ComplementaryLemmas.isOrientedChartAt_of_isTriangularChartAt
    {ψ : (Fin n → ℝ) → Fin n → ℝ} {b : Fin n → ℝ} (h : IsTriangularChartAt ψ b) :
    IsOrientedChartAt ψ b := by
  obtain ⟨hs, ⟨e, he⟩, ht, hp⟩ := h
  refine ⟨hs, e, he, fun i => ?_⟩
  set A := LinearMap.toMatrix' (e : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ) with hAdef
  set A' := LinearMap.toMatrix' (e.symm : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ) with hA'def
  have hA_apply : ∀ j k, A j k = e (Pi.single k 1) j := fun j k => by
    rw [hAdef, LinearMap.toMatrix'_apply]
    rfl
  have hA'_apply : ∀ j k, A' j k = e.symm (Pi.single k 1) j := fun j k => by
    rw [hA'def, LinearMap.toMatrix'_apply]
    rfl
  have hA : A.BlockTriangular id := by
    intro j k (hjk : k < j)
    rw [hA_apply]
    have h₀ : HasDerivAt (fun t : ℝ => b + t • (Pi.single k 1 : Fin n → ℝ)) (Pi.single k 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single k 1 : Fin n → ℝ)).const_add b
    have h₁ := hasDerivAt_pi.1 (he.comp_hasDerivAt_of_eq (0 : ℝ) h₀ (by simp)) j
    exact h₁.unique ((hasDerivAt_const (0 : ℝ) (ψ b j)).congr_of_eventuallyEq (.of_forall
      fun t => ht j _ _ fun l hl => by simp [(hjk.trans_le hl).ne']))
  have hmul : A' * A = 1 := by
    rw [hAdef, hA'def, ← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1
    ext v
    simp
  let _ : Invertible A := invertibleOfLeftInverse A A' hmul
  have hA' : A'.BlockTriangular id := by
    rw [← Matrix.inv_eq_left_inv hmul]
    exact Matrix.blockTriangular_inv_of_blockTriangular hA
  have hpos : ∀ j, 0 < A' j j := by
    intro j
    have h₁ := congrFun (congrFun hmul j) j
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single j] at h₁
    · have h₂ := hp j
      rw [he.fderiv] at h₂
      have h₃ : 0 < A j j := by rw [hA_apply]; exact h₂
      nlinarith [mul_pos h₃ h₃]
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with hk | hk
      · rw [hA' (show id k < id j from hk), zero_mul]
      · rw [hA (show id j < id k from hk), mul_zero]
    · simp
  have hB : (Matrix.of fun j k : {j // i ≤ j} => e.symm (Pi.single k.1 1) j.1) =
      A'.submatrix Subtype.val Subtype.val := by
    ext j k
    exact (hA'_apply _ _).symm
  have hT : (A'.submatrix Subtype.val Subtype.val :
      Matrix {j // i ≤ j} {j // i ≤ j} ℝ).IsUpperTriangular := fun _ _ hjk => hA' hjk
  rw [hB, Matrix.det_of_isUpperTriangular hT]
  exact Finset.prod_pos fun j _ => hpos j

/-- Coordinates of the target compatible with the projections are target coordinates for each type
of singularities. -/
theorem _root_.ComplementaryLemmas.isTargetChartAt_of_isTriangularChartAt (k : SingularityKind n)
    {ψ : (Fin n → ℝ) → Fin n → ℝ} {b : Fin n → ℝ} (h : IsTriangularChartAt ψ b) :
    IsTargetChartAt k ψ b := by
  cases k
  case swallowtail => exact isOrientedChartAt_of_isTriangularChartAt h
  all_goals exact h

/-- The coordinates of the target of a singularity of any type are smooth near the point, with an
invertible derivative at it. -/
theorem _root_.ComplementaryLemmas.IsTargetChartAt.contDiffOn_and_hasFDerivAt {k : SingularityKind n}
    {ψ : (Fin n → ℝ) → Fin n → ℝ} {b : Fin n → ℝ} (h : IsTargetChartAt k ψ b) :
    (∃ U ∈ 𝓝 b, ContDiffOn ℝ ∞ ψ U) ∧
      ∃ e : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ), HasFDerivAt ψ (e : _ →L[ℝ] _) b := by
  cases k
  case swallowtail => exact ⟨h.1, h.2.imp fun _ he => he.1⟩
  all_goals exact ⟨h.1, h.2.1⟩

theorem HasIndexAt.exists_reads {k : SingularityKind n} {i : k.Index}
    {F : (Fin n → ℝ) → Fin n → ℝ} {p : Fin n → ℝ}
    (h : HasIndexAt 𝓘(ℝ, Fin n → ℝ) k i F p) :
    ∃ σ ψ, Reads F (k.normalForm i) p σ ψ ∧ IsTargetChartAt k ψ (F p) := by
  obtain ⟨φ, hφ, hp, e, ψ, hψ, he⟩ := h
  have h₁ : ContDiffOn ℝ ∞ φ φ.source :=
    contMDiffOn_iff_contDiffOn.1 (contMDiffOn_of_mem_maximalAtlas hφ)
  have h₂ : ContDiffOn ℝ ∞ φ.symm φ.target :=
    contMDiffOn_iff_contDiffOn.1 (contMDiffOn_symm_of_mem_maximalAtlas hφ)
  have hc : Continuous fun y : Fin n → ℝ => φ p + e.symm y := by fun_prop
  have ht : ∀ᶠ y in 𝓝 (0 : Fin n → ℝ), φ p + e.symm y ∈ φ.target :=
    hc.continuousAt.eventually (φ.open_target.mem_nhds (by simpa using φ.map_source hp))
  refine ⟨fun y => φ.symm (φ p + e.symm y), ψ, ⟨by simp [φ.left_inv hp], ?_, ?_, ?_⟩, hψ⟩
  · filter_upwards [ht] with y hy
    have a₂ := ((h₂.contDiffAt (φ.open_target.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
    have hs := φ.map_target hy
    have a₁ := ((h₁.contDiffAt (φ.open_source.mem_nhds hs)).differentiableAt (by simp)).hasFDerivAt
    have hid := (a₁.comp _ a₂).unique ((hasFDerivAt_id _).congr_of_eventuallyEq
      (by filter_upwards [φ.open_target.mem_nhds hy] with z hz using φ.right_inv hz))
    rw [← φ.right_inv hy] at a₂
    have hid' := (a₂.comp _ a₁).unique ((hasFDerivAt_id _).congr_of_eventuallyEq
      (by filter_upwards [φ.open_source.mem_nhds hs] with z hz using φ.left_inv hz))
    rw [φ.right_inv hy] at a₂ hid'
    exact ⟨e.symm.trans (.equivOfInverse _ _ (DFunLike.congr_fun hid) (DFunLike.congr_fun hid')),
      a₂.comp y (e.symm.hasFDerivAt.const_add (φ p))⟩
  · obtain ⟨⟨U, hU, hc⟩, B, hB⟩ := hψ.contDiffOn_and_hasFDerivAt
    have hcont : ContinuousAt (fderiv ℝ ψ) (F p) :=
      (hc.contDiffAt hU).continuousAt_fderiv (by simp)
    rw [ContinuousAt, hB.fderiv] at hcont
    filter_upwards [hcont.eventually B.nhds, eventually_eventually_nhds.2 hU] with y ⟨B', hB'⟩ hy
    exact ⟨B', hB' ▸ ((hc.contDiffAt hy).differentiableAt (by simp)).hasFDerivAt⟩
  · have hσ : Tendsto (fun y => φ.symm (φ p + e.symm y)) (𝓝 0) (𝓝 p) := by
      have h := ((φ.continuousAt_symm (φ.map_source hp)).tendsto.comp
        (by simpa using hc.tendsto 0 : Tendsto (fun y => φ p + e.symm y) (𝓝 0) (𝓝 (φ p))))
      rwa [φ.left_inv hp] at h
    filter_upwards [hσ.eventually he, ht] with y hy hy'
    rw [hy]
    simp [φ.right_inv hy']

/-- A map whose first coordinate alone depends on the first coordinate keeps the first basis
vector up to a factor. -/
theorem apply_single_zero [NeZero n] {ψ : (Fin n → ℝ) → Fin n → ℝ} {b : Fin n → ℝ}
    {B : (Fin n → ℝ) →L[ℝ] Fin n → ℝ} (hB : HasFDerivAt ψ B b)
    (hψ : ∀ (i : Fin n) (y y' : Fin n → ℝ), (∀ j, i ≤ j → y j = y' j) → ψ y i = ψ y' i) :
    B (Pi.single 0 1) = B (Pi.single 0 1) 0 • (Pi.single 0 1 : Fin n → ℝ) := by
  funext i
  rcases eq_or_ne i 0 with rfl | hi
  · simp
  have h₀ : HasDerivAt (fun t : ℝ => b + t • (Pi.single 0 1 : Fin n → ℝ)) (Pi.single 0 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single 0 1 : Fin n → ℝ)).const_add b
  have h₁ := hasDerivAt_pi.1 (hB.comp_hasDerivAt_of_eq (0 : ℝ) h₀ (by simp)) i
  have h₂ := h₁.unique ((hasDerivAt_const (0 : ℝ) (ψ b i)).congr_of_eventuallyEq (.of_forall
    fun t => hψ i _ _ fun j hj => by
      have : j ≠ 0 := by
        rintro rfl
        exact hi (nonpos_iff_eq_zero.1 hj)
      simp [this]))
  rw [h₂]
  simp [hi]

namespace Reads

variable {F N : (Fin n → ℝ) → Fin n → ℝ} {p : Fin n → ℝ} {σ ψ : (Fin n → ℝ) → Fin n → ℝ}
  (h : Reads F N p σ ψ)

include h

theorem tendsto_map (hF : Continuous F) : Tendsto (fun y => F (σ y)) (𝓝 0) (𝓝 (F p)) := by
  obtain ⟨A, hA⟩ := h.source.self_of_nhds
  have h' := (hF.tendsto (σ 0)).comp hA.continuousAt.tendsto
  rwa [h.map_zero] at h'

theorem hasContact (hF : Continuous F) (m : ℕ) :
    ∀ᶠ y in 𝓝 0, HasContact m N y → HasContact m F (σ y) := by
  filter_upwards [h.source, (h.tendsto_map hF).eventually h.target,
    eventually_eventually_nhds.2 h.eq] with y ⟨A, hA⟩ ⟨B, hB⟩ he ⟨c, hc, ⟨v, hv, hcv⟩, hO⟩
  have ht : Tendsto c (𝓝 0) (𝓝 y) := hc ▸ hcv.continuousAt
  refine ⟨fun t => σ (c t), congrArg σ hc, ⟨A v, by simpa, ?_⟩, ?_⟩
  · exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) (hc ▸ hA) hcv
  · refine ((hB.isTheta_sub B.toHomeomorph.isInducing).2.comp_tendsto
      ((hF.tendsto _).comp (hA.continuousAt.tendsto.comp ht))).trans (hO.congr' ?_ .rfl)
    filter_upwards [ht.eventually he] with t ht'
    simp [ht', he.self_of_nhds]

omit h in
theorem isCritical [NeZero n] (h : TriangularReads F N p σ ψ) (hF : Differentiable ℝ F) :
    ∀ᶠ y in 𝓝 0, IsCritical N y → IsCritical F (σ y) := by
  filter_upwards [h.source, (h.tendsto_map hF.continuous).eventually h.target,
    eventually_eventually_nhds.2 h.eq] with y ⟨A, hA⟩ ⟨B, hB⟩ he ⟨w, hw, hw₀, hd⟩
  have hD := (hF (σ y)).hasFDerivAt
  have key := (w.hasFDerivAt.comp y (hB.comp y (hD.comp y hA))).unique
    (hd.congr_of_eventuallyEq (by filter_upwards [he] with z hz using congrArg w hz))
  refine ⟨w.comp (B : (Fin n → ℝ) →L[ℝ] Fin n → ℝ), fun h₀ => hw ?_, ?_, ?_⟩
  · ext1 v
    simpa using DFunLike.congr_fun h₀ (B.symm v)
  · have := apply_single_zero hB h.isTriangular.2.2.1
    rw [ContinuousLinearMap.comp_apply, this, map_smul, hw₀, smul_zero]
  · refine ((w.comp (B : (Fin n → ℝ) →L[ℝ] Fin n → ℝ)).hasFDerivAt.comp (σ y) hD).congr_fderiv ?_
    ext1 v
    simpa using DFunLike.congr_fun key (A.symm v)

end Reads

/-- A curve in `Z` through `p` on which the last coordinate of `F` does not change to first
order. -/
def IsTurn (Z : (Fin 3 → ℝ) → Prop) (F : (Fin 3 → ℝ) → Fin 3 → ℝ) (p : Fin 3 → ℝ) : Prop :=
  ∃ δ : ℝ → Fin 3 → ℝ, δ 0 = p ∧ (∃ v, v ≠ 0 ∧ HasDerivAt δ v 0) ∧ (∀ᶠ s in 𝓝 0, Z (δ s)) ∧
    (fun s => F (δ s) 2 - F p 2) =O[𝓝 0] fun s => s ^ 2

theorem Reads.isTurn {F N : (Fin 3 → ℝ) → Fin 3 → ℝ} {p : Fin 3 → ℝ}
    {σ ψ : (Fin 3 → ℝ) → Fin 3 → ℝ} (h : TriangularReads F N p σ ψ) (hF : Continuous F)
    {Z Z' : (Fin 3 → ℝ) → Prop} (hZ : ∀ᶠ y in 𝓝 0, Z' y → Z (σ y)) (hN : IsTurn Z' N 0) :
    IsTurn Z F p := by
  obtain ⟨δ, hδ₀, ⟨v, hv, hδ⟩, hmem, hO⟩ := hN
  obtain ⟨A, hA⟩ := h.source.self_of_nhds
  have ht : Tendsto δ (𝓝 0) (𝓝 0) := by simpa [ContinuousAt, hδ₀] using hδ.continuousAt
  refine ⟨fun s => σ (δ s), (congrArg σ hδ₀).trans h.map_zero, ⟨A v, by simpa,
    hA.comp_hasDerivAt_of_eq (0 : ℝ) hδ hδ₀.symm⟩, ?_, ?_⟩
  · filter_upwards [hmem, ht.eventually hZ] with s h₁ h₂ using h₂ h₁
  · let g : ℝ → ℝ := fun u => ψ (update (F p) 2 u) 2
    have hg : ∀ y, ψ y 2 = g (y 2) := fun y => h.isTriangular.2.2.1 2 _ _ fun j hj => by
      obtain rfl : j = 2 := le_antisymm (Fin.le_last j) hj
      simp
    obtain ⟨B, hB⟩ := h.isTriangular.2.1
    have hd : HasDerivAt g (fderiv ℝ ψ (F p) (Pi.single 2 1) 2) (F p 2) := by
      rw [hB.fderiv]
      exact hasDerivAt_pi.1 (hB.comp_hasDerivAt_of_eq (F p 2)
        (hasDerivAt_update (F p) 2 (F p 2)) (by simp)) 2
    have h₁ := (hd.isTheta_sub (h.isTriangular.2.2.2 2).ne').2.comp_tendsto
      ((((continuous_apply 2).tendsto _).comp ((h.tendsto_map hF).comp ht)).prodMk
        tendsto_const_pure)
    refine h₁.trans (hO.congr' ?_ .rfl)
    filter_upwards [ht.eventually h.eq] with s hs
    have h₀ := h.eq.self_of_nhds
    rw [h.map_zero] at h₀
    simp [← hg, hs, h₀]

section Update

variable {r : Fin n} {P : (Fin n → ℝ) → ℝ} {q : Fin n → ℝ} {m : ℕ}

theorem hasContact_of_isBigO
    (h : (fun t => P (update q r (q r + t)) - P q) =O[𝓝 0] fun t => t ^ m) :
    HasContact m (fun x => update x r (P x)) q := by
  refine ⟨fun t => update q r (q r + t), by simp, ⟨Pi.single r 1, by simp, ?_⟩,
    isBigO_pi.2 fun j => ?_⟩
  · have h₀ : HasDerivAt (fun t => q r + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add _
    simpa [comp_def] using (hasDerivAt_update q r (q r + 0)).scomp (0 : ℝ) h₀
  · rcases eq_or_ne j r with rfl | hj
    · simpa using h
    · simpa [hj] using isBigO_zero _ _

theorem HasContact.exists_curve (hP : ContDiff ℝ 1 P) (hm : 2 ≤ m)
    (h : HasContact m (fun x => update x r (P x)) q) :
    ∃ a : ℝ → ℝ, a 0 = 0 ∧ (∃ c, c ≠ 0 ∧ HasDerivAt a c 0) ∧
      (fun t => P (update q r (q r + a t)) - P q) =O[𝓝 0] fun t => t ^ m := by
  obtain ⟨γ, rfl, ⟨v, hv, hd⟩, hO⟩ := h
  have ho : ∀ j, j ≠ r → (fun t => γ t j - γ 0 j) =O[𝓝 0] fun t => t ^ m := fun j hj => by
    simpa [hj] using isBigO_pi.1 hO j
  have hv' : ∀ j, j ≠ r → v j = 0 := fun j hj => by
    have h₁ : HasFDerivAt (fun t => γ t j - γ 0 j) (0 : ℝ →L[ℝ] ℝ) 0 :=
      IsBigO.hasFDerivAt (n := m) (by simpa using (ho j hj).norm_right) hm
    simpa using ((hasDerivAt_pi.1 hd j).sub_const (γ 0 j)).unique h₁.hasDerivAt
  refine ⟨fun t => γ t r - γ 0 r, sub_self _, ⟨v r, fun h₀ => hv (funext fun j => ?_),
    (hasDerivAt_pi.1 hd r).sub_const _⟩, ?_⟩
  · rcases eq_or_ne j r with rfl | hj
    · exact h₀
    · exact hv' j hj
  · have h₁ : (fun t => P (γ t) - P (γ 0)) =O[𝓝 0] fun t => t ^ m := by
      simpa using isBigO_pi.1 hO r
    have ht : Tendsto (fun t => (update (γ 0) r (γ t r), γ t)) (𝓝 0) (𝓝 (γ 0, γ 0)) := by
      have h₂ : Continuous fun u : ℝ => update (γ 0) r u := by fun_prop
      have h₃ := h₂.continuousAt.tendsto.comp (hasDerivAt_pi.1 hd r).continuousAt.tendsto
      rw [update_eq_self] at h₃
      exact h₃.prodMk_nhds hd.continuousAt
    have h₂ := (hP.contDiffAt.hasStrictFDerivAt one_ne_zero).isBigO_sub.comp_tendsto ht
    refine ((h₂.trans (isBigO_pi.2 fun j => ?_)).add h₁).congr_left fun t => ?_
    · rcases eq_or_ne j r with rfl | hj
      · simpa using isBigO_zero _ _
      · simpa [hj] using (ho j hj).neg_left
    · simp

end Update

/-- The lowest coefficient of a power series in a parameter vanishes if its product with the
parameter is small of the second order. -/
theorem coeff_eq_zero {a : ℝ → ℝ} {c : ℝ} (hc : c ≠ 0) (ha : HasDerivAt a c 0) (ha₀ : a 0 = 0)
    {A : ℝ} {G : ℝ → ℝ} (hG : Continuous G) {m : ℕ}
    (h : (fun t => a t * (A + a t * G (a t))) =O[𝓝[≠] 0] fun t => t ^ (m + 2)) :
    A = 0 ∧ (fun t => a t * G (a t)) =O[𝓝[≠] 0] fun t => t ^ (m + 1) := by
  have h₁ : (fun t => t) =O[𝓝[≠] 0] a := by
    have h₁ := (ha.isTheta_sub hc).2.comp_tendsto
      ((tendsto_id (α := ℝ) (x := 𝓝 0)).prodMk tendsto_const_pure)
    simpa [comp_def, ha₀] using h₁.mono (nhdsWithin_le_nhds (s := {0}ᶜ))
  have h₂ : (fun t => A + a t * G (a t)) =O[𝓝[≠] 0] fun t => t ^ (m + 1) := by
    have h₂ := (isBigO_refl (fun t : ℝ => t⁻¹) (𝓝[≠] 0)).mul
      ((h₁.mul (isBigO_refl (fun t => A + a t * G (a t)) _)).trans h)
    refine h₂.congr' ?_ ?_ <;> filter_upwards [self_mem_nhdsWithin] with t ht
    · rw [← mul_assoc, inv_mul_cancel₀ ht, one_mul]
    · rw [pow_succ' t (m + 1), ← mul_assoc, inv_mul_cancel₀ ht, one_mul]
  have h₃ : A = 0 := by
    have ht : Tendsto a (𝓝[≠] 0) (𝓝 0) := (ha₀ ▸ ha.continuousAt.tendsto).mono_left
      nhdsWithin_le_nhds
    have h₃ : Tendsto (fun t => A + a t * G (a t)) (𝓝[≠] 0) (𝓝 (A + 0 * G 0)) :=
      (ht.mul ((hG.tendsto 0).comp ht)).const_add A
    have h₄ : Tendsto (fun t : ℝ => t ^ (m + 1)) (𝓝[≠] 0) (𝓝 0) :=
      ((continuous_pow (m + 1)).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    simpa using tendsto_nhds_unique h₃ (h₂.trans_tendsto h₄)
  exact ⟨h₃, by simpa [h₃] using h₂⟩

theorem Reads.hasContact_of_zero {F N : (Fin n → ℝ) → Fin n → ℝ} {p : Fin n → ℝ}
    {σ ψ : (Fin n → ℝ) → Fin n → ℝ} (h : Reads F N p σ ψ) (hF : Continuous F) {m : ℕ}
    (hN : HasContact m N 0) : HasContact m F p :=
  h.map_zero ▸ (h.hasContact hF m).self_of_nhds hN

theorem Reads.isCritical_of_zero [NeZero n] {F N : (Fin n → ℝ) → Fin n → ℝ} {p : Fin n → ℝ}
    {σ ψ : (Fin n → ℝ) → Fin n → ℝ} (h : TriangularReads F N p σ ψ) (hF : Differentiable ℝ F)
    (hN : IsCritical N 0) : IsCritical F p :=
  h.map_zero ▸ (isCritical h hF).self_of_nhds hN

theorem update_eq_add (x : Fin n → ℝ) (r : Fin n) (a : ℝ) :
    update x r a = x + (a - x r) • (Pi.single r 1 : Fin n → ℝ) := by
  funext j
  rcases eq_or_ne j r with rfl | hj
  · simp
  · simp [hj]

theorem isCritical_update_iff [NeZero n] {r : Fin n} {P : (Fin n → ℝ) → ℝ} {q : Fin n → ℝ}
    (hr : r ≠ 0) (hP : DifferentiableAt ℝ P q) :
    IsCritical (fun x => update x r (P x)) q ↔
      fderiv ℝ P q (Pi.single 0 1) = 0 ∧ fderiv ℝ P q (Pi.single r 1) = 0 := by
  let π : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj r
  have hd : ∀ w : (Fin n → ℝ) →L[ℝ] ℝ, HasFDerivAt (fun x => w (update x r (P x)))
      (w + w (Pi.single r 1) • (fderiv ℝ P q - π)) q := fun w =>
    (w.hasFDerivAt.add ((hP.hasFDerivAt.sub π.hasFDerivAt).const_mul
      (w (Pi.single r 1)))).congr_of_eventuallyEq (.of_forall fun x => by
        simp [update_eq_add, π, mul_comm])
  constructor
  · rintro ⟨w, hw, hw₀, h⟩
    have key := (hd w).unique h
    have hwr : w (Pi.single r 1) ≠ 0 := fun h' => hw (by simpa [h'] using key)
    have h₀ : w (Pi.single r 1) * fderiv ℝ P q (Pi.single 0 1) = 0 := by
      simpa [hw₀, hr, π] using DFunLike.congr_fun key (Pi.single 0 1)
    have h₁ : w (Pi.single r 1) * fderiv ℝ P q (Pi.single r 1) = 0 := by
      have h₁ := DFunLike.congr_fun key (Pi.single r 1)
      simp only [π, add_apply, smul_apply, sub_apply, ContinuousLinearMap.proj_apply,
        Pi.single_eq_same, smul_eq_mul, zero_apply] at h₁
      linarith
    exact ⟨(mul_eq_zero.1 h₀).resolve_left hwr, (mul_eq_zero.1 h₁).resolve_left hwr⟩
  · rintro ⟨h₀, h₁⟩
    have hr' : (π - fderiv ℝ P q) (Pi.single r 1) = 1 := by simp [h₁, π]
    refine ⟨π - fderiv ℝ P q, fun h => ?_, by simp [h₀, hr, π], (hd _).congr_fderiv ?_⟩
    · rw [h] at hr'
      simp at hr'
    · rw [hr']
      simp

/-- The partial derivatives of a polynomial, read off its expansion. -/
theorem fderiv_single_eq {j : Fin n} {P : (Fin n → ℝ) → ℝ} {q : Fin n → ℝ}
    (hP : DifferentiableAt ℝ P q) {A : ℝ} {G : ℝ → ℝ} (hG : Differentiable ℝ G)
    (h : ∀ t, P (update q j (q j + t)) - P q = t * (A + t * G t)) :
    fderiv ℝ P q (Pi.single j 1) = A := by
  have h₀ : HasDerivAt (fun t => q j + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add _
  have h₁ : HasDerivAt (fun t => update q j (q j + t)) (Pi.single j 1) 0 := by
    simpa [comp_def] using (hasDerivAt_update q j (q j + 0)).scomp (0 : ℝ) h₀
  have h₂ := hP.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h₁ (by simp)
  have h₃ : HasDerivAt (fun t => P q + t * (A + t * G t)) A 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul
      (((hasDerivAt_id (0 : ℝ)).mul (hG 0).hasDerivAt).const_add A)).const_add (P q)
  exact h₂.unique (h₃.congr_of_eventuallyEq (.of_forall fun t => by simp [← h]))

/-- On a surface where the last coordinate is a nonzero multiple of the square of the `j`-th, a
curve turns only where the `j`-th coordinate vanishes. -/
theorem eq_zero_of_isTurn {Z : (Fin 3 → ℝ) → Prop} {F : (Fin 3 → ℝ) → Fin 3 → ℝ} {p : Fin 3 → ℝ}
    {j : Fin 3} {a b : ℝ} (hb : b ≠ 0) (hF : ∀ x, F x 2 = x 2)
    (hZ : ∀ x, Z x → a * x 2 + b * x j ^ 2 = 0 ∧ ∀ l, l ≠ j → l ≠ 2 → x l = 0) (h : IsTurn Z F p) :
    p j = 0 := by
  obtain ⟨δ, rfl, ⟨v, hv, hd⟩, hmem, hO⟩ := h
  have hd := hasDerivAt_pi.1 hd
  simp only [hF] at hO
  have h₂ : v 2 = 0 := by
    have h₁ : HasFDerivAt (fun t => δ t 2 - δ 0 2) (0 : ℝ →L[ℝ] ℝ) 0 :=
      IsBigO.hasFDerivAt (n := 2) (by simpa using hO) one_lt_two
    simpa using ((hd 2).sub_const (δ 0 2)).unique h₁.hasDerivAt
  have h₃ : a * v 2 + b * (2 * δ 0 j * v j) = 0 := by
    have h₃ := (((hd 2).const_mul a).add (((hd j).pow 2).const_mul b)).unique
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [hmem] with s hs using (hZ _ hs).1))
    simpa using h₃
  have h₄ : ∀ l, l ≠ j → l ≠ 2 → v l = 0 := fun l hl hl' =>
    (hd l).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (by
      filter_upwards [hmem] with s hs using (hZ _ hs).2 l hl hl'))
  have hvj : v j ≠ 0 := fun h₀ => hv (funext fun l => by
    by_cases hl : l = j
    · exact hl ▸ h₀
    by_cases hl' : l = 2
    · exact hl' ▸ h₂
    exact h₄ l hl hl')
  simpa [h₂, hb, hvj] using h₃

/-- The critical points of a map that changes one coordinate alone. -/
theorem isCritical_iff [NeZero n] {r : Fin n} {P : (Fin n → ℝ) → ℝ} {q : Fin n → ℝ} (hr : r ≠ 0)
    (hP : DifferentiableAt ℝ P q) {A B : ℝ} {G H : ℝ → ℝ} (hG : Differentiable ℝ G)
    (hH : Differentiable ℝ H) (hA : ∀ t, P (update q 0 (q 0 + t)) - P q = t * (A + t * G t))
    (hB : ∀ t, P (update q r (q r + t)) - P q = t * (B + t * H t)) :
    IsCritical (fun x => update x r (P x)) q ↔ A = 0 ∧ B = 0 := by
  rw [isCritical_update_iff hr hP, fderiv_single_eq hP hG hA, fderiv_single_eq hP hH hB]

section Coefficients

variable {r : Fin n} {P : (Fin n → ℝ) → ℝ} {q : Fin n → ℝ}

theorem HasContact.coeff_two (hP : ContDiff ℝ 1 P) (h : HasContact 2 (fun x => update x r (P x)) q)
    {A : ℝ} {G : ℝ → ℝ} (hG : Continuous G)
    (he : ∀ u, P (update q r (q r + u)) - P q = u * (A + u * G u)) : A = 0 := by
  obtain ⟨a, ha₀, ⟨c, hc, ha⟩, hO⟩ := h.exists_curve hP le_rfl
  simp only [he] at hO
  exact (coeff_eq_zero hc ha ha₀ hG (m := 0) (hO.mono nhdsWithin_le_nhds)).1

theorem HasContact.coeff_three (hP : ContDiff ℝ 1 P)
    (h : HasContact 3 (fun x => update x r (P x)) q) {A B : ℝ} {G : ℝ → ℝ} (hG : Continuous G)
    (he : ∀ u, P (update q r (q r + u)) - P q = u * (A + u * (B + u * G u))) : A = 0 ∧ B = 0 := by
  obtain ⟨a, ha₀, ⟨c, hc, ha⟩, hO⟩ := h.exists_curve hP (by simp)
  simp only [he] at hO
  obtain ⟨hA, hO⟩ := coeff_eq_zero hc ha ha₀ (G := fun u => B + u * G u) (by fun_prop) (m := 1)
    (hO.mono nhdsWithin_le_nhds)
  exact ⟨hA, (coeff_eq_zero hc ha ha₀ hG (m := 0) hO).1⟩

theorem HasContact.coeff_four (hP : ContDiff ℝ 1 P)
    (h : HasContact 4 (fun x => update x r (P x)) q) {A B C : ℝ} {G : ℝ → ℝ} (hG : Continuous G)
    (he : ∀ u, P (update q r (q r + u)) - P q = u * (A + u * (B + u * (C + u * G u)))) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  obtain ⟨a, ha₀, ⟨c, hc, ha⟩, hO⟩ := h.exists_curve hP (by simp)
  simp only [he] at hO
  obtain ⟨hA, hO⟩ := coeff_eq_zero hc ha ha₀ (G := fun u => B + u * (C + u * G u)) (by fun_prop)
    (m := 2) (hO.mono nhdsWithin_le_nhds)
  obtain ⟨hB, hO⟩ := coeff_eq_zero hc ha ha₀ (G := fun u => C + u * G u) (by fun_prop) (m := 1) hO
  exact ⟨hA, hB, (coeff_eq_zero hc ha ha₀ hG (m := 0) hO).1⟩

end Coefficients

namespace Reads

section

variable {p : Fin n → ℝ} {σ ψ : (Fin n → ℝ) → Fin n → ℝ} {r s : Fin n} {a a' b b' : ℝ}

theorem fold_eq_zero (ha : a ≠ 0) (h : Reads (fun x => update x r (a * x r ^ 2))
    (fun x => update x r (a' * x r ^ 2)) p σ ψ) : p r = 0 := by
  have h := h.hasContact_of_zero (by fun_prop) (hasContact_of_isBigO (m := 2) (by
    simpa using (isBigO_refl (fun t : ℝ => t ^ 2) (𝓝 0)).const_mul_left _))
  have h := h.coeff_two (by fun_prop) (A := 2 * a * p r) (G := fun _ => a) continuous_const
    fun u => by simp; ring
  simpa [ha] using h

theorem cusp_eq_zero (ha : a ≠ 0) (hs : s ≠ r)
    (h : Reads (fun x => update x r (x r ^ 3 + a * x r * x s))
      (fun x => update x r (x r ^ 3 + a' * x r * x s)) p σ ψ) : p r = 0 ∧ p s = 0 := by
  have h := h.hasContact_of_zero (by fun_prop) (hasContact_of_isBigO (m := 3) (by
    simpa [hs] using isBigO_refl (fun t : ℝ => t ^ 3) (𝓝 0)))
  obtain ⟨hA, hB⟩ := h.coeff_three (by fun_prop) (A := 3 * p r ^ 2 + a * p s) (B := 3 * p r)
    (G := fun _ => 1) continuous_const fun u => by simp [hs]; ring
  have h₀ : p r = 0 := by simpa using hB
  exact ⟨h₀, by simpa [h₀, ha] using hA⟩

theorem morse_eq_zero [NeZero n] (ha : a ≠ 0) (hb : b ≠ 0) (hr : r ≠ 0)
    (h : TriangularReads (fun x => update x r (a * x 0 ^ 2 + b * x r ^ 2))
      (fun x => update x r (a' * x 0 ^ 2 + b' * x r ^ 2)) p σ ψ) : p 0 = 0 ∧ p r = 0 := by
  have hc (a b : ℝ) (q : Fin n → ℝ) := isCritical_iff (q := q)
    (P := fun x => a * x 0 ^ 2 + b * x r ^ 2) hr (by fun_prop) (A := 2 * a * q 0)
    (B := 2 * b * q r) (G := fun _ => a) (H := fun _ => b) (by fun_prop) (by fun_prop)
    (fun t => by simp [hr]; ring) (fun t => by simp [hr.symm]; ring)
  simpa [ha, hb] using (hc a b p).1 (isCritical_of_zero h
    (by simp only [update_eq_add]; fun_prop) ((hc a' b' 0).2 (by simp)))

end

variable {p : Fin 3 → ℝ} {σ ψ : (Fin 3 → ℝ) → Fin 3 → ℝ} {a a' b b' c c' : ℝ}

theorem swallowtail_eq_zero (ha : a ≠ 0) (hb : b ≠ 0)
    (h : Reads (fun x => update x 0 (a * x 0 ^ 4 + x 1 * x 0 + b * x 2 * x 0 ^ 2))
      (fun x => update x 0 (a' * x 0 ^ 4 + x 1 * x 0 + b' * x 2 * x 0 ^ 2)) p σ ψ) : p = 0 := by
  have h := h.hasContact_of_zero (by fun_prop) (hasContact_of_isBigO (m := 4) (by
    simpa using (isBigO_refl (fun t : ℝ => t ^ 4) (𝓝 0)).const_mul_left _))
  obtain ⟨hA, hB, hC⟩ := h.coeff_four (by fun_prop)
    (A := 4 * a * p 0 ^ 3 + p 1 + 2 * b * p 2 * p 0) (B := 6 * a * p 0 ^ 2 + b * p 2)
    (C := 4 * a * p 0) (G := fun _ => a) continuous_const fun u => by simp; ring
  have h₀ : p 0 = 0 := by simpa [ha] using hC
  have h₂ : p 2 = 0 := by simpa [h₀, hb] using hB
  have h₁ : p 1 = 0 := by simpa [h₀] using hA
  ext j
  fin_cases j <;> assumption

theorem cuspFlip_eq_zero (ha : a ≠ 0) (hb : b ≠ 0)
    (h : TriangularReads (fun x => update x 1 (x 1 ^ 3 + a * x 1 * x 0 + b * x 1 ^ 2 * x 2))
      (fun x => update x 1 (x 1 ^ 3 + a' * x 1 * x 0 + b' * x 1 ^ 2 * x 2)) p σ ψ) : p = 0 := by
  have hc (a b : ℝ) (q : Fin 3 → ℝ) := isCritical_iff (q := q) (r := 1)
    (P := fun x => x 1 ^ 3 + a * x 1 * x 0 + b * x 1 ^ 2 * x 2) one_ne_zero (by fun_prop)
    (A := a * q 1) (B := 3 * q 1 ^ 2 + a * q 0 + 2 * b * q 1 * q 2) (G := fun _ => 0)
    (H := fun t => 3 * q 1 + b * q 2 + t) (by fun_prop) (by fun_prop)
    (fun t => by simp; ring) (fun t => by simp; ring)
  obtain ⟨h₁, h₀⟩ := (hc a b p).1 (isCritical_of_zero h (by simp only [update_eq_add]; fun_prop)
    ((hc a' b' 0).2 (by simp)))
  have h := h.hasContact_of_zero (by fun_prop) (hasContact_of_isBigO (m := 3) (by
    simpa using isBigO_refl (fun t : ℝ => t ^ 3) (𝓝 0)))
  have h := (h.coeff_three (by fun_prop) (A := 3 * p 1 ^ 2 + a * p 0 + 2 * b * p 1 * p 2)
    (B := 3 * p 1 + b * p 2) (G := fun _ => 1) continuous_const fun u => by simp; ring).2
  have h₁ : p 1 = 0 := by simpa [ha] using h₁
  have h₀ : p 0 = 0 := by simpa [ha, h₁] using h₀
  have h₂ : p 2 = 0 := by simpa [hb, h₁] using h
  ext j
  fin_cases j <;> assumption

theorem morse2DRelation_eq_zero (ha : a ≠ 0) (hb : b ≠ 0) (hb' : b' ≠ 0) (hc : c ≠ 0)
    (h : TriangularReads (fun x => update x 1 (a * x 1 ^ 2 + b * x 0 * x 2 + c * x 0 ^ 3))
      (fun x => update x 1 (a' * x 1 ^ 2 + b' * x 0 * x 2 + c' * x 0 ^ 3)) p σ ψ) : p = 0 := by
  have hZ (a b c : ℝ) (q : Fin 3 → ℝ) := isCritical_iff (q := q) (r := 1)
    (P := fun x => a * x 1 ^ 2 + b * x 0 * x 2 + c * x 0 ^ 3) one_ne_zero (by fun_prop)
    (A := b * q 2 + 3 * c * q 0 ^ 2) (B := 2 * a * q 1) (G := fun t => c * (3 * q 0 + t))
    (H := fun t => a) (by fun_prop) (by fun_prop) (fun t => by simp; ring) (fun t => by simp; ring)
  have h₀ := (hZ a b c p).1 (isCritical_of_zero h (by simp only [update_eq_add]; fun_prop)
    ((hZ a' b' c' 0).2 (by simp)))
  have ht := isTurn h (by fun_prop) (isCritical h (by simp only [update_eq_add]; fun_prop))
    ⟨fun s => ![s, 0, -3 * c' / b' * s ^ 2], by ext j; fin_cases j <;> simp,
      ⟨![1, 0, 0], by simp, hasDerivAt_pi.2 fun j => ?_⟩,
      .of_forall fun s => (hZ a' b' c' _).2 (by simp; field_simp; ring), ?_⟩
  · have h₁ : p 0 = 0 := eq_zero_of_isTurn (j := 0) (a := b) (b := 3 * c) (by simpa) (by simp)
      (fun x hx => ⟨((hZ a b c x).1 hx).1, fun l hl hl' => by
        obtain rfl : l = 1 := by lia
        simpa [ha] using ((hZ a b c x).1 hx).2⟩) ht
    have h₂ : p 2 = 0 := by simpa [h₁, hb] using h₀.1
    have h₃ : p 1 = 0 := by simpa [ha] using h₀.2
    ext j
    fin_cases j <;> assumption
  · fin_cases j
    · exact hasDerivAt_id _
    · exact hasDerivAt_const _ _
    · simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (-3 * c' / b')
  · simpa using (isBigO_refl (fun t : ℝ => t ^ 2) (𝓝 0)).const_mul_left _

theorem cuspInversion_eq_zero (ha : a ≠ 0) (ha' : a' ≠ 0) (hb : b ≠ 0)
    (h : TriangularReads (fun x => update x 0 (x 0 ^ 3 + a * x 2 * x 0 + b * x 1 ^ 2 * x 0))
      (fun x => update x 0 (x 0 ^ 3 + a' * x 2 * x 0 + b' * x 1 ^ 2 * x 0)) p σ ψ) : p = 0 := by
  have hZ (q : Fin 3 → ℝ)
      (h : HasContact 3 (fun x => update x 0 (x 0 ^ 3 + a * x 2 * x 0 + b * x 1 ^ 2 * x 0)) q) :
      q 0 = 0 ∧ a * q 2 + b * q 1 ^ 2 = 0 := by
    obtain ⟨hA, hB⟩ := h.coeff_three (by fun_prop)
      (A := 3 * q 0 ^ 2 + (a * q 2 + b * q 1 ^ 2)) (B := 3 * q 0) (G := fun _ => 1)
      continuous_const fun u => by simp; ring
    have h₀ : q 0 = 0 := by simpa using hB
    exact ⟨h₀, by simpa [h₀] using hA⟩
  have hN (s : ℝ) : HasContact 3
      (fun x => update x 0 (x 0 ^ 3 + a' * x 2 * x 0 + b' * x 1 ^ 2 * x 0))
      ![0, s, -b' / a' * s ^ 2] :=
    hasContact_of_isBigO ((isBigO_refl (fun t : ℝ => t ^ 3) (𝓝 0)).congr_left fun t => by
      simp; field_simp; ring)
  have h₀ := hZ p (h.hasContact_of_zero (by fun_prop) (by
    convert hN 0
    ext j
    fin_cases j <;> simp))
  have ht := isTurn h (by fun_prop) (h.hasContact (by fun_prop) 3)
    ⟨fun s => ![0, s, -b' / a' * s ^ 2], by ext j; fin_cases j <;> simp,
      ⟨![0, 1, 0], by simp, hasDerivAt_pi.2 fun j => ?_⟩, .of_forall hN, ?_⟩
  · have h₁ : p 1 = 0 := eq_zero_of_isTurn (j := 1) hb (by simp)
      (fun x hx => ⟨(hZ x hx).2, fun l hl hl' => by
        obtain rfl : l = 0 := by lia
        exact (hZ x hx).1⟩) ht
    have h₂ : p 2 = 0 := by simpa [h₁, ha] using h₀.2
    ext j
    fin_cases j
    exacts [h₀.1, h₁, h₂]
  · fin_cases j
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_id _
    · simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (-b' / a')
  · simpa using (isBigO_refl (fun t : ℝ => t ^ 2) (𝓝 0)).const_mul_left _

end Reads

/-- The codimension of the set of the points with a singularity of a given type. -/
def SingularityKind.codim : {n : ℕ} → SingularityKind n → ℕ
  | _, localDiffeo₂ | _, localDiffeo => 0
  | _, fold₂ | _, fold => 1
  | _, cusp₂ | _, morse₂ | _, cusp | _, morse2D => 2
  | _, morse2DRelation | _, cuspInversion | _, cuspFlip | _, swallowtail => 3

theorem hasIndexAt_of_sub_eq {k : SingularityKind n} {i : k.Index} {F : (Fin n → ℝ) → Fin n → ℝ}
    {p : Fin n → ℝ} (h : ∀ x, F x - F p = k.normalForm i (x - p)) :
    HasIndexAt 𝓘(ℝ, Fin n → ℝ) k i F p := by
  refine ⟨_, IsManifold.chart_mem_maximalAtlas p, mem_chart_source _ p, .refl ℝ _,
    fun y => y - F p, isTargetChartAt_of_isTriangularChartAt k
      ⟨⟨_, univ_mem, by fun_prop⟩, ⟨.refl ℝ _, ?_⟩, fun i y y' h => ?_, fun i => ?_⟩, .of_forall h⟩
  · exact (hasFDerivAt_id _).sub_const _
  · simp [h i le_rfl]
  · simp [fderiv_sub_const]

/-- The points at which a normal form has a singularity of its own type form a coordinate subspace
of the codimension of the type. -/
theorem exists_hasIndexAt_normalForm_iff {n : ℕ} (k : SingularityKind n) (i : k.Index)
    (p : Fin n → ℝ) : (∃ i', HasIndexAt 𝓘(ℝ, Fin n → ℝ) k i' (k.normalForm i) p) ↔
      ∀ j : Fin n, (j : ℕ) < k.codim → p j = 0 := by
  constructor
  · rintro ⟨i', h⟩
    obtain ⟨σ, ψ, h, hψ⟩ := h.exists_reads
    cases k with
    | localDiffeo₂ | localDiffeo => exact i.elim
    | fold₂ =>
      have key : ∀ ε : ℤˣ, SingularityKind.fold₂.normalForm ε =
          fun x => update x 0 (((ε : ℤ) : ℝ) * x 0 ^ 2) := by
        intro ε
        ext x j
        fin_cases j <;> rfl
      change ℤˣ at i i'
      simp only [key] at h
      simpa [SingularityKind.codim, Fin.forall_fin_two] using h.fold_eq_zero (by simp)
    | fold =>
      have key : ∀ ε : ℤˣ, SingularityKind.fold.normalForm ε =
          fun x => update x 0 (((ε : ℤ) : ℝ) * x 0 ^ 2) := by
        intro ε
        ext x j
        fin_cases j <;> rfl
      change ℤˣ at i i'
      simp only [key] at h
      simpa [SingularityKind.codim, Fin.forall_fin_succ] using h.fold_eq_zero (by simp)
    | cusp₂ =>
      have key : ∀ ε : ℤˣ, SingularityKind.cusp₂.normalForm ε =
          fun x => update x 0 (x 0 ^ 3 + ((ε : ℤ) : ℝ) * x 0 * x 1) := by
        intro ε
        ext x j
        fin_cases j <;> rfl
      change ℤˣ at i i'
      simp only [key] at h
      simpa [SingularityKind.codim, Fin.forall_fin_two] using h.cusp_eq_zero (by simp) one_ne_zero
    | cusp =>
      have key : ∀ ε : ℤˣ, SingularityKind.cusp.normalForm ε =
          fun x => update x 0 (x 0 ^ 3 + ((ε : ℤ) : ℝ) * x 0 * x 1) := by
        intro ε
        ext x j
        fin_cases j <;> rfl
      change ℤˣ at i i'
      simp only [key] at h
      simpa [SingularityKind.codim, Fin.forall_fin_succ] using h.cusp_eq_zero (by simp) one_ne_zero
    | morse₂ =>
      have key : ∀ ε : ℤˣ × ℤˣ, SingularityKind.morse₂.normalForm ε =
          fun x => update x 1 (((ε.1 : ℤ) : ℝ) * x 0 ^ 2 + ((ε.2 : ℤ) : ℝ) * x 1 ^ 2) := by
        intro ε
        ext x j
        fin_cases j <;> rfl
      change ℤˣ × ℤˣ at i i'
      simp only [key] at h hψ
      simpa [SingularityKind.codim, Fin.forall_fin_two] using
        Reads.morse_eq_zero (by simp) (by simp) one_ne_zero ⟨h, hψ⟩
    | morse2D =>
      have key : ∀ ε : ℤˣ × ℤˣ, SingularityKind.morse2D.normalForm ε =
          fun x => update x 1 (((ε.1 : ℤ) : ℝ) * x 0 ^ 2 + ((ε.2 : ℤ) : ℝ) * x 1 ^ 2) := by
        intro ε
        ext x j
        fin_cases j <;> rfl
      change ℤˣ × ℤˣ at i i'
      simp only [key] at h hψ
      simpa [SingularityKind.codim, Fin.forall_fin_succ] using
        Reads.morse_eq_zero (by simp) (by simp) one_ne_zero ⟨h, hψ⟩
    | morse2DRelation =>
      have key : ∀ ε : ℤˣ × ℤˣ × ℤˣ, SingularityKind.morse2DRelation.normalForm ε =
          fun x => update x 1 (((ε.1 : ℤ) : ℝ) * x 1 ^ 2 + ((ε.2.1 : ℤ) : ℝ) * x 0 * x 2
            + ((ε.2.2 : ℤ) : ℝ) * x 0 ^ 3) := by
        intro ε
        ext x j
        fin_cases j <;> rfl
      change ℤˣ × ℤˣ × ℤˣ at i i'
      simp only [key] at h hψ
      simp [Reads.morse2DRelation_eq_zero (by simp) (by simp) (by simp) (by simp) ⟨h, hψ⟩]
    | cuspInversion =>
      have key : ∀ ε : ℤˣ × ℤˣ, SingularityKind.cuspInversion.normalForm ε =
          fun x => update x 0 (x 0 ^ 3 + ((ε.1 : ℤ) : ℝ) * x 2 * x 0
            + ((ε.2 : ℤ) : ℝ) * x 1 ^ 2 * x 0) := by
        intro ε
        ext x j
        fin_cases j <;> rfl
      change ℤˣ × ℤˣ at i i'
      simp only [key] at h hψ
      simp [Reads.cuspInversion_eq_zero (by simp) (by simp) (by simp) ⟨h, hψ⟩]
    | cuspFlip =>
      have key : ∀ ε : ℤˣ × ℤˣ, SingularityKind.cuspFlip.normalForm ε =
          fun x => update x 1 (x 1 ^ 3 + ((ε.1 : ℤ) : ℝ) * x 1 * x 0
            + ((ε.2 : ℤ) : ℝ) * x 1 ^ 2 * x 2) := by
        intro ε
        ext x j
        fin_cases j <;> rfl
      change ℤˣ × ℤˣ at i i'
      simp only [key] at h hψ
      simp [Reads.cuspFlip_eq_zero (by simp) (by simp) ⟨h, hψ⟩]
    | swallowtail =>
      have key : ∀ ε : ℤˣ × ℤˣ, SingularityKind.swallowtail.normalForm ε =
          fun x => update x 0 (((ε.1 : ℤ) : ℝ) * x 0 ^ 4 + x 1 * x 0
            + ((ε.2 : ℤ) : ℝ) * x 2 * x 0 ^ 2) := by
        intro ε
        ext x j
        fin_cases j <;> rfl
      change ℤˣ × ℤˣ at i i'
      simp only [key] at h
      simp [h.swallowtail_eq_zero (by simp) (by simp)]
  · intro h
    refine ⟨i, hasIndexAt_of_sub_eq fun x => ?_⟩
    cases k with
    | localDiffeo₂ | localDiffeo => exact i.elim
    | fold₂ | cusp₂ | morse₂ =>
      simp [SingularityKind.codim, Fin.forall_fin_two] at h
      ext j
      fin_cases j <;> simp [SingularityKind.normalForm, h]
    | fold | morse2D | morse2DRelation | cuspInversion | cusp | cuspFlip | swallowtail =>
      simp [SingularityKind.codim, Fin.forall_fin_succ] at h
      ext j
      fin_cases j <;> simp [SingularityKind.normalForm, h]

end GenericMap
