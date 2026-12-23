/-
The paths of pairs of a trajectory less a connection are bounded, and weighted at their ends.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.WeightFactor

/-!
# Trajectories as bounded paths

A smooth path of connections with exponentially approached ends, a trajectory for instance, less a
fixed connection is bounded with all derivatives on the cylinder, and less one of its ends it
stays so after the multiplication by an exponential weight at that end.

## Main results

* `FarTopology.InstantonClosed.Cylinder.isBddPairPath_sub_of_ends`,
  `FarTopology.InstantonClosed.Cylinder.exists_weight_sub_of_ends`: for paths with ends.
* `FarTopology.InstantonClosed.Cylinder.isBddPairPath_sub_of_isFlowLine`: the bound.
* `FarTopology.InstantonClosed.Cylinder.exists_weight_sub_of_isFlowLine`: the weights.
-/

open Set InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {S : Set ℝ} {φ ψ : ℝ → ℝ} {u : PairPath M}

/-- Fewer times have the same bounds. -/
theorem IsBoundedBy.subset {T : Set ℝ} (h : IsBoundedBy e S φ u) (hT : T ⊆ S) :
    IsBoundedBy e T φ u := fun j w => (h j w).imp fun _ hC t ht => hC t (hT ht)

/-- A weight that is larger up to a factor bounds too. -/
theorem IsBoundedBy.mono_mul (h : IsBoundedBy e S φ u) (hφ : ∀ t ∈ S, 0 ≤ φ t) {K : ℝ}
    (hψ : ∀ t ∈ S, φ t ≤ K * ψ t) : IsBoundedBy e S ψ u := fun j w => by
  obtain ⟨C, hC⟩ := h j w
  refine ⟨|C| * K, fun t ht x => ?_⟩
  have hle : C * φ t ≤ |C| * K * ψ t := by
    rw [mul_assoc]
    exact mul_le_mul (le_abs_self C) (hψ t ht) (hφ t ht) (abs_nonneg C)
  exact ⟨(hC t ht x).1.trans hle, fun a => ((hC t ht x).2 a).trans hle⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- The constant path of a connection is smooth. -/
theorem mem_smoothPaths_const {c : Form M} (hc : IsConnection c) :
    (fun _ => ((0 : M → ℍ[ℝ]), c)) ∈ smoothPaths M :=
  ⟨⟨contMDiff_const, fun a => (hc a).1.comp contMDiff_snd⟩,
    fun _ x => ⟨by simp, fun a => (hc a).2 x⟩⟩

/-- The constant path of a connection is bounded. -/
theorem isBoundedBy_const [CompactSpace M] {c : Form M} (hc : IsConnection c) :
    IsBoundedBy e S (fun _ => 1) fun _ => ((0 : M → ℍ[ℝ]), c) := by
  intro j w
  cases j with
  | zero =>
    obtain ⟨R, hR0, hR⟩ := hc.exists_hasCBound e w.length
    refine ⟨R, fun t _ x => ⟨?_, fun a => by simpa using hR w le_rfl a x⟩⟩
    simpa [e.iteratedDeriv_zero_fun] using hR0
  | succ j =>
    have h0 : timeDeriv (fun _ : ℝ => ((0 : M → ℍ[ℝ]), c)) = 0 := by
      funext t
      refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
        simp [timeDeriv]
    rw [Function.iterate_succ_apply, h0]
    exact isBoundedBy_zero (e := e) (S := S) (φ := fun _ => 1) j w

variable [CompactSpace M] {α β : Form M} {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t))
  (hs : IsSmoothPath A)

omit [IsManifold (𝓡 3) ∞ M] [CompactSpace M] in
include hA hs in
/-- A smooth path of connections less a connection is a smooth path. -/
theorem mem_smoothPaths_sub {c : Form M} (hc : IsConnection c) :
    (fun t => ((0 : M → ℍ[ℝ]), A t - c)) ∈ smoothPaths M :=
  ⟨⟨contMDiff_const, fun a => (hs a).sub ((hc a).1.comp contMDiff_snd)⟩,
    fun t x => ⟨by simp, fun a => by simp [(hA t a).2 x, (hc a).2 x]⟩⟩

include hA hs in
/-- Change of the connection subtracted. -/
theorem IsBoundedBy.sub_connection {c c' : Form M}
    (hc : IsConnection c) (hc' : IsConnection c')
    (hb : IsBoundedBy e S (fun _ => 1) fun t => ((0 : M → ℍ[ℝ]), A t - c)) :
    IsBoundedBy e S (fun _ => 1) fun t => ((0 : M → ℍ[ℝ]), A t - c') := by
  have hd : IsConnection (c - c') := by simpa [sub_eq_add_neg] using hc.add (hc'.smul (-1))
  have := hb.add (mem_smoothPaths_sub hA hs hc).1 (mem_smoothPaths_const hd).1
    (isBoundedBy_const hd)
  convert this using 1
  funext t
  simp

variable (hm : IsExpSmall e (Iic 0) fun t => (0, A t - α))
  (hp : IsExpSmall e (Ici 0) fun t => (0, A t - β))

include hA hs hm hp in
/-- **A path with ends less a connection is a bounded path.** -/
theorem isBddPairPath_sub_of_ends (hα : IsConnection α)
    (hβ : IsConnection β) {c : Form M} (hc : IsConnection c) :
    IsBddPairPath e fun t => ((0 : M → ℍ[ℝ]), A t - c) := by
  refine isBddPairPath_iff.2 ⟨(mem_smoothPaths_sub hA hs hc).1, (mem_smoothPaths_sub hA hs hc).2, ?_⟩
  obtain ⟨δ, hδ, hb⟩ := id hm
  obtain ⟨δ', hδ', hb'⟩ := id hp
  rw [← Iic_union_Ici (a := (0 : ℝ))]
  refine IsBoundedBy.union ?_ ?_ fun _ _ => zero_le_one
  · refine IsBoundedBy.sub_connection hA hs hα hc (IsBoundedBy.mono (φ := fun t => Real.exp (-δ * |t|))
      hb (fun t _ => (Real.exp_pos _).le) fun t _ => Real.exp_le_one_iff.2 ?_)
    nlinarith [abs_nonneg t]
  · refine IsBoundedBy.sub_connection hA hs hβ hc (IsBoundedBy.mono
      (φ := fun t => Real.exp (-δ' * |t|)) hb' (fun t _ => (Real.exp_pos _).le)
      fun t _ => Real.exp_le_one_iff.2 ?_)
    nlinarith [abs_nonneg t]

include hA hs hm hp in
/-- **A path with ends less an end stays bounded with a weight at that end.** -/
theorem exists_weight_sub_of_ends (hα : IsConnection α)
    (hβ : IsConnection β) : ∃ δ > 0,
      IsBddPairPath e (fun t => Real.exp (weightExponent (-δ) 0 t) • ((0 : M → ℍ[ℝ]), A t - α)) ∧
      IsBddPairPath e fun t => Real.exp (weightExponent 0 δ t) • ((0 : M → ℍ[ℝ]), A t - β) := by
  obtain ⟨δ₁, hδ₁, hb⟩ := id hm
  obtain ⟨δ₂, hδ₂, hb'⟩ := id hp
  have hall := fun {c : Form M} (hc : IsConnection c) =>
    (isBddPairPath_iff.1 (isBddPairPath_sub_of_ends hA hs hm hp hα hβ hc)).2.2
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  refine ⟨δ, hδ, (isBddPairPath_exp_smul_iff _ _).2
      ⟨(mem_smoothPaths_sub hA hs hα).1, (mem_smoothPaths_sub hA hs hα).2, ?_⟩,
    (isBddPairPath_exp_smul_iff _ _).2
      ⟨(mem_smoothPaths_sub hA hs hβ).1, (mem_smoothPaths_sub hA hs hβ).2, ?_⟩⟩
  all_goals rw [← Iic_union_Ici (a := (0 : ℝ))]
  all_goals refine IsBoundedBy.union ?_ ?_ fun _ _ => (Real.exp_pos _).le
  · refine IsBoundedBy.mono_mul (φ := fun t => Real.exp (-δ₁ * |t|)) hb
      (fun t _ => (Real.exp_pos _).le) (K := Real.exp δ) fun t (ht : t ≤ 0) => ?_
    have hw := abs_le.1 (abs_weightExponent_sub_le_of_nonpos (a := -δ) (b := 0) ht)
    rw [abs_neg, abs_of_pos hδ] at hw
    rw [← Real.exp_add, Real.exp_le_exp, abs_of_nonpos ht]
    nlinarith [hw.1, hw.2, min_le_left δ₁ δ₂]
  · refine ((hall hα).subset (subset_univ _)).mono_mul (fun _ _ => zero_le_one) (K := 1)
      fun t (ht : 0 ≤ t) => ?_
    have hw := abs_le.1 (abs_weightExponent_sub_le_of_nonneg (a := -δ) (b := 0) ht)
    rw [one_mul, Real.one_le_exp_iff]
    simp at hw ⊢
    linarith
  · refine ((hall hβ).subset (subset_univ _)).mono_mul (fun _ _ => zero_le_one) (K := 1)
      fun t (ht : t ≤ 0) => ?_
    have hw := abs_le.1 (abs_weightExponent_sub_le_of_nonpos (a := 0) (b := δ) ht)
    rw [one_mul, Real.one_le_exp_iff]
    simp at hw ⊢
    linarith
  · refine IsBoundedBy.mono_mul (φ := fun t => Real.exp (-δ₂ * |t|)) hb'
      (fun t _ => (Real.exp_pos _).le) (K := Real.exp δ) fun t (ht : 0 ≤ t) => ?_
    have hw := abs_le.1 (abs_weightExponent_sub_le_of_nonneg (a := 0) (b := δ) ht)
    rw [abs_of_pos hδ] at hw
    rw [← Real.exp_add, Real.exp_le_exp, abs_of_nonneg ht]
    nlinarith [hw.1, hw.2, min_le_right δ₁ δ₂]

variable [MeasurableSpace M] [BorelSpace M] {P : PerturbationFamily e} {π : P.Element}

omit hA hs hm hp in
/-- **A trajectory less a connection is a bounded path.** -/
theorem isBddPairPath_sub_of_isFlowLine (h : IsFlowLine P π α β A) (hα : IsConnection α)
    (hβ : IsConnection β) {c : Form M} (hc : IsConnection c) :
    IsBddPairPath e fun t => ((0 : M → ℍ[ℝ]), A t - c) :=
  isBddPairPath_sub_of_ends h.1 h.2.1 h.2.2.2.1 h.2.2.2.2 hα hβ hc

omit hA hs hm hp in
/-- **A trajectory less an end stays bounded with a weight at that end.** -/
theorem exists_weight_sub_of_isFlowLine (h : IsFlowLine P π α β A) (hα : IsConnection α)
    (hβ : IsConnection β) : ∃ δ > 0,
      IsBddPairPath e (fun t => Real.exp (weightExponent (-δ) 0 t) • ((0 : M → ℍ[ℝ]), A t - α)) ∧
      IsBddPairPath e fun t => Real.exp (weightExponent 0 δ t) • ((0 : M → ℍ[ℝ]), A t - β) :=
  exists_weight_sub_of_ends h.1 h.2.1 h.2.2.2.1 h.2.2.2.2 hα hβ

end FarTopology.InstantonClosed.Cylinder

end
