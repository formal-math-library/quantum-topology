import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.VonNeumannAlgebra.Basic

/-!
# Suprema of directed families of bounded operators

A nonempty upward directed set of bounded operators on a Hilbert space that is bounded above in
the Loewner order has a least upper bound, which is the limit of the set in the strong operator
topology (Vigier's theorem): `VonNeumannAlgebra.exists_isLUB_and_tendsto_apply`.  Consequently
a directed set with a least upper bound converges to it pointwise
(`VonNeumannAlgebra.tendsto_apply_of_isLUB`), and a von Neumann algebra contains the least
upper bounds of its directed subsets: `VonNeumannAlgebra.mem_of_isLUB`.
-/

open Filter Topology
open scoped ComplexOrder InnerProductSpace

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For a positive operator `d`, `‖d η‖ ^ 2 ≤ ‖d‖ * re ⟪η, d η⟫`. -/
theorem norm_apply_sq_le_of_nonneg {d : H →L[ℂ] H} (hd : 0 ≤ d) (η : H) :
    ‖d η‖ ^ 2 ≤ ‖d‖ * RCLike.re ⟪η, d η⟫_ℂ := by
  set c := CFC.sqrt d with hc
  have hc0 : 0 ≤ c := CFC.sqrt_nonneg d
  have hcc : c * c = d := CFC.sqrt_mul_sqrt_self d hd
  have hcs : star c = c := (IsSelfAdjoint.of_nonneg hc0).star_eq
  have h1 : ‖c η‖ ^ 2 = RCLike.re ⟪η, d η⟫_ℂ := by
    rw [← hcc, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, hcs, inner_self_eq_norm_sq]
  have h2 : ‖c‖ ^ 2 = ‖d‖ := by
    rw [← hcc, sq]
    nth_rewrite 3 [← hcs]
    exact (CStarRing.norm_star_mul_self).symm
  calc ‖d η‖ ^ 2 = ‖c (c η)‖ ^ 2 := by rw [← hcc]; rfl
    _ ≤ (‖c‖ * ‖c η‖) ^ 2 := by gcongr; exact c.le_opNorm _
    _ = ‖c‖ ^ 2 * ‖c η‖ ^ 2 := by ring
    _ = ‖d‖ * RCLike.re ⟪η, d η⟫_ℂ := by rw [h1, h2]

omit [CompleteSpace H] in
/-- A pointwise limit, along a nontrivial filter, of operators that are eventually positive is
positive. -/
theorem nonneg_of_tendsto_apply_of_eventually {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → H →L[ℂ] H} {S : H →L[ℂ] H} (hF : ∀ᶠ i in l, 0 ≤ F i)
    (h : ∀ η, Tendsto (fun i => F i η) l (𝓝 (S η))) : 0 ≤ S := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  intro x
  have h0 : 0 ≤ ⟪S x, x⟫_ℂ :=
    ge_of_tendsto ((h x).inner tendsto_const_nhds) (hF.mono fun i hi =>
      ((ContinuousLinearMap.nonneg_iff_isPositive _).mp hi).inner_nonneg_left x)
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp h0
  exact ⟨Complex.ext (by simp) (by simpa using him), hre⟩

/-- **Vigier's theorem.** A nonempty upward directed set of bounded operators that is bounded
above has a least upper bound `T`, and the set, as a net, converges to `T` pointwise. -/
theorem exists_isLUB_and_tendsto_apply {s : Set (H →L[ℂ] H)} (hne : s.Nonempty)
    (hdir : DirectedOn (· ≤ ·) s) (hb : BddAbove s) :
    ∃ T : H →L[ℂ] H, IsLUB s T ∧
      ∀ η : H, Tendsto (fun a : s => (a : H →L[ℂ] H) η) atTop (𝓝 (T η)) := by
  obtain ⟨a₀, ha₀⟩ := hne
  obtain ⟨u, hu⟩ := hb
  have : Nonempty s := ⟨⟨a₀, ha₀⟩⟩
  have : IsDirected s (· ≤ ·) := ⟨fun a b => by
    obtain ⟨c, hc, hac, hbc⟩ := hdir a a.2 b b.2
    exact ⟨⟨c, hc⟩, hac, hbc⟩⟩
  set C := ‖u - a₀‖ with hC
  have hC0 : 0 ≤ C := norm_nonneg _
  have hnorm : ∀ a₁ ∈ s, ∀ a ∈ s, a₀ ≤ a₁ → a₁ ≤ a → ‖a - a₁‖ ≤ C := by
    intro a₁ _ a h2 h01 h1a
    exact CStarAlgebra.norm_le_norm_of_nonneg_of_le (sub_nonneg.mpr h1a)
      (sub_le_sub (hu h2) h01)
  have hcauchy : ∀ η : H, Cauchy (map (fun a : s => (a : H →L[ℂ] H) η) atTop) := by
    intro η
    set f : s → ℝ := fun a => RCLike.re ⟪η, (a : H →L[ℂ] H) η⟫_ℂ with hf
    have hdiff : ∀ a b : s, a ≤ b →
        0 ≤ RCLike.re ⟪η, ((b : H →L[ℂ] H) - (a : H →L[ℂ] H)) η⟫_ℂ := fun a b hab =>
      ((ContinuousLinearMap.nonneg_iff_isPositive _).mp
        (sub_nonneg.mpr (show (a : H →L[ℂ] H) ≤ b from hab))).re_inner_nonneg_right η
    have hfsub : ∀ a b : s,
        RCLike.re ⟪η, ((b : H →L[ℂ] H) - (a : H →L[ℂ] H)) η⟫_ℂ = f b - f a := fun a b => by
      simp only [hf, sub_apply, inner_sub_right, map_sub]
    have hmono : Monotone f := fun a b hab => by
      have := hdiff a b hab
      rw [hfsub] at this
      linarith
    have hbdd : BddAbove (Set.range f) := by
      refine ⟨RCLike.re ⟪η, u η⟫_ℂ, ?_⟩
      rintro _ ⟨a, rfl⟩
      have := ((ContinuousLinearMap.nonneg_iff_isPositive _).mp
        (sub_nonneg.mpr (hu a.2))).re_inner_nonneg_right η
      simp only [sub_apply, inner_sub_right, map_sub] at this
      simp only [hf]
      linarith
    have hlim := tendsto_atTop_ciSup hmono hbdd
    rw [Metric.cauchy_iff]
    refine ⟨map_neBot, fun ε hε => ?_⟩
    set δ := (ε / 2) ^ 2 / (C + 1) with hδ
    have hδ0 : 0 < δ := by positivity
    have hCδ : C * δ < (ε / 2) ^ 2 := by
      rw [hδ, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
      nlinarith [sq_pos_of_pos (half_pos hε)]
    have hev : ∀ᶠ a in atTop, (⨆ i, f i) - δ < f a :=
      (tendsto_order.1 hlim).1 _ (by linarith)
    obtain ⟨a₁', ha₁'⟩ := (hev.and (eventually_ge_atTop (⟨a₀, ha₀⟩ : s))).exists
    obtain ⟨a₁, h1, h01⟩ : ∃ a₁ : s, (⨆ i, f i) - δ < f a₁ ∧ (⟨a₀, ha₀⟩ : s) ≤ a₁ :=
      ⟨a₁', ha₁'.1, ha₁'.2⟩
    have hclose : ∀ a : s, a₁ ≤ a → ‖(a : H →L[ℂ] H) η - (a₁ : H →L[ℂ] H) η‖ < ε / 2 := by
      intro a ha
      have hk := norm_apply_sq_le_of_nonneg
        (sub_nonneg.mpr (show (a₁ : H →L[ℂ] H) ≤ a from ha)) η
      have hfa : f a ≤ ⨆ i, f i := le_ciSup hbdd a
      have h3 : ‖((a : H →L[ℂ] H) - (a₁ : H →L[ℂ] H)) η‖ ^ 2 ≤ C * δ := by
        refine hk.trans ?_
        rw [hfsub]
        have := hnorm a₁ a₁.2 a a.2 h01 ha
        have h4 : 0 ≤ f a - f a₁ := by linarith [hmono ha]
        calc ‖(a : H →L[ℂ] H) - (a₁ : H →L[ℂ] H)‖ * (f a - f a₁) ≤ C * (f a - f a₁) := by
              gcongr
          _ ≤ C * δ := by gcongr; linarith
      rw [sub_apply] at h3
      have h5 : ‖(a : H →L[ℂ] H) η - (a₁ : H →L[ℂ] H) η‖ ^ 2 < (ε / 2) ^ 2 := lt_of_le_of_lt h3 hCδ
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h5
    refine ⟨(fun a : s => (a : H →L[ℂ] H) η) '' Set.Ici a₁, image_mem_map (Ici_mem_atTop a₁), ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [dist_eq_norm]
    calc ‖(a : H →L[ℂ] H) η - (b : H →L[ℂ] H) η‖
        = ‖((a : H →L[ℂ] H) η - (a₁ : H →L[ℂ] H) η) -
            ((b : H →L[ℂ] H) η - (a₁ : H →L[ℂ] H) η)‖ := by congr 1; abel
      _ ≤ ‖(a : H →L[ℂ] H) η - (a₁ : H →L[ℂ] H) η‖ +
            ‖(b : H →L[ℂ] H) η - (a₁ : H →L[ℂ] H) η‖ := norm_sub_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hclose a ha) (hclose b hb)
      _ = ε := add_halves ε
  choose T hT using fun η => CompleteSpace.complete (hcauchy η)
  have hT' : ∀ η, Tendsto (fun a : s => (a : H →L[ℂ] H) η) atTop (𝓝 (T η)) := hT
  have hadd : ∀ η ξ, T (η + ξ) = T η + T ξ := fun η ξ =>
    tendsto_nhds_unique (hT' (η + ξ)) (by simpa using (hT' η).add (hT' ξ))
  have hsmul : ∀ (c : ℂ) η, T (c • η) = c • T η := fun c η =>
    tendsto_nhds_unique (hT' (c • η)) (by simpa using (hT' η).const_smul c)
  have hbound : ∀ η, ‖T η‖ ≤ (‖a₀‖ + C) * ‖η‖ := by
    intro η
    refine le_of_tendsto (hT' η).norm ?_
    filter_upwards [eventually_ge_atTop (⟨a₀, ha₀⟩ : s)] with a ha
    calc ‖(a : H →L[ℂ] H) η‖ ≤ ‖(a : H →L[ℂ] H)‖ * ‖η‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖a₀‖ + C) * ‖η‖ := by
        gcongr
        calc ‖(a : H →L[ℂ] H)‖ = ‖a₀ + ((a : H →L[ℂ] H) - a₀)‖ := by congr 1; abel
          _ ≤ ‖a₀‖ + ‖(a : H →L[ℂ] H) - a₀‖ := norm_add_le _ _
          _ ≤ ‖a₀‖ + C := by gcongr; exact hnorm a₀ ha₀ a a.2 le_rfl ha
  let TL : H →ₗ[ℂ] H := { toFun := T, map_add' := hadd, map_smul' := hsmul }
  refine ⟨TL.mkContinuous (‖a₀‖ + C) hbound, ⟨fun a₁ h1 => ?_, fun v hv => ?_⟩, fun η => hT' η⟩
  · refine sub_nonneg.mp (nonneg_of_tendsto_apply_of_eventually
      (F := fun a : s => (a : H →L[ℂ] H) - a₁) (l := atTop)
      ((eventually_ge_atTop (⟨a₁, h1⟩ : s)).mono fun a ha => sub_nonneg.mpr ha) fun η => ?_)
    change Tendsto (fun a : s => (a : H →L[ℂ] H) η - a₁ η) atTop (𝓝 (T η - a₁ η))
    exact (hT' η).sub tendsto_const_nhds
  · refine sub_nonneg.mp (nonneg_of_tendsto_apply_of_eventually
      (F := fun a : s => v - (a : H →L[ℂ] H)) (l := atTop)
      (Eventually.of_forall fun a => sub_nonneg.mpr (hv a.2)) fun η => ?_)
    change Tendsto (fun a : s => v η - (a : H →L[ℂ] H) η) atTop (𝓝 (v η - T η))
    exact tendsto_const_nhds.sub (hT' η)

/-- A directed set of bounded operators with least upper bound `x` converges to `x` pointwise. -/
theorem tendsto_apply_of_isLUB {s : Set (H →L[ℂ] H)} (hne : s.Nonempty)
    (hdir : DirectedOn (· ≤ ·) s) {x : H →L[ℂ] H} (hx : IsLUB s x) (η : H) :
    Tendsto (fun a : s => (a : H →L[ℂ] H) η) atTop (𝓝 (x η)) := by
  obtain ⟨T, hT, hlim⟩ := exists_isLUB_and_tendsto_apply hne hdir ⟨x, hx.1⟩
  rw [hx.unique hT]
  exact hlim η

/-- A von Neumann algebra contains the least upper bound, taken among all bounded operators, of
each of its nonempty directed subsets. -/
theorem mem_of_isLUB (M : VonNeumannAlgebra H) {s : Set (H →L[ℂ] H)} (hs : s ⊆ M)
    (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s) {x : H →L[ℂ] H} (hx : IsLUB s x) :
    x ∈ M := by
  rw [← M.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
  intro y hy
  ext η
  have : Nonempty s := hne.to_subtype
  have : IsDirected s (· ≤ ·) := ⟨fun a b => by
    obtain ⟨c, hc, hac, hbc⟩ := hdir a a.2 b b.2
    exact ⟨⟨c, hc⟩, hac, hbc⟩⟩
  have h1 : Tendsto (fun a : s => y ((a : H →L[ℂ] H) η)) atTop (𝓝 (y (x η))) :=
    (y.continuous.tendsto _).comp (tendsto_apply_of_isLUB hne hdir hx η)
  have h2 : Tendsto (fun a : s => (a : H →L[ℂ] H) (y η)) atTop (𝓝 (x (y η))) :=
    tendsto_apply_of_isLUB hne hdir hx (y η)
  have h3 : (fun a : s => y ((a : H →L[ℂ] H) η)) = fun a : s => (a : H →L[ℂ] H) (y η) := by
    funext a
    have := VonNeumannAlgebra.mem_commutant_iff.mp hy a (hs a.2)
    exact congrArg (fun T : H →L[ℂ] H => T η) this.symm
  rw [h3] at h1
  exact tendsto_nhds_unique h1 h2

end VonNeumannAlgebra
