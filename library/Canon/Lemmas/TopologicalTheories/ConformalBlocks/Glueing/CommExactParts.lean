/-
Branch functions of the plumbed curves with bounds uniform in the parameter.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.FieldLift
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.CommBranches
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.CommDiscs
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.CommTuples
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.ExteriorBound
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.PlumbedFunctions

/-!
# Exact parts on the plumbed curves

Let finitely many branches lie over points other than those of a glueing.  The series across the
node with exact jets at them sum, at every small parameter, to functions of the plumbed curve with
the same exact parts, poles of bounded order elsewhere and bounds off the discs which do not
depend on the parameter: the branch functions of a second plumbing, and their monomials.

## Main results

* `FarTopology.ConformalBlocks.exists_plumbedBranchFunctions`: the functions.
-/

noncomputable section

open BordismB CFT Set Metric
open scoped Manifold

namespace FarTopology.ConformalBlocks

variable {S S₁ : MarkedSurface} {m : ℕ} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}

/-- **Branch functions of the plumbed curves.** -/
theorem exists_plumbedBranchFunctions (G : S.Glueing p q c S₁) (k : PointedCurve S m) {ν : Type*}
    [Fintype ν] [DecidableEq ν] (β₁ : ν → PointIndex S₁ m) (hβ₁ : Function.Injective β₁)
    (hpq : p ≠ q)
    (hx : ∀ x, ∃ j, (∀ s, β₁ s ≠ Sum.inr j) ∧
      k.point (Sum.inr j) ∈ connectedComponent (α := S.surface.carrier) x) {r : ℝ}
    (hr : IsDiscRadius k.insertion r) :
    ∃ (n : ℕ) (M R s₀ : ℝ) (u : ν → ℤ → ℕ → markedFunctions k.insertion),
      0 ≤ M ∧ 1 ≤ R ∧ 0 < s₀ ∧
      (∀ β, ∀ d ≤ (1 : ℤ), ∃ S : ℝ, 0 < S ∧ s₀ * S ≤ 1 / 2 ∧
        IsNodalSeries k.insertion (Sum.inl p) (Sum.inl q) r S (u β d) ∧
        ∃ C, ∀ l, ∀ y ∈ discExterior k.insertion r, ‖(u β d l).1 y‖ ≤ C * S ^ l) ∧
      ∀ s k₁, PointedCurve.IsPlumbed G k s k₁ → IsDiscRadius k₁.insertion r → s < s₀ →
        ∀ β, ∀ d ≤ (1 : ℤ), ∃ f : markedFunctions k₁.insertion,
          (∀ β', ∀ j ≤ (1 : ℤ), (expansionHom k₁.insertion f (β₁ β')).coeff j =
            if β' = β ∧ j = d then 1 else 0) ∧
          (∀ i ∉ range β₁, ∀ j < -(n : ℤ), (expansionHom k₁.insertion f i).coeff j = 0) ∧
          (∀ y ∈ discExterior k₁.insertion r, ‖f.1 y‖ ≤ M * R ^ d.natAbs) ∧
          ∀ i, expansionHom k₁.insertion f i =
            expansionSum k.insertion (u β d) (s : ℂ) (glueingPointIndex G i) := by
  classical
  set P := k.insertion
  let βk : ν → PointIndex S m := fun s => glueingPointIndex G (β₁ s)
  have hβne : ∀ s, βk s ≠ Sum.inl p ∧ βk s ≠ Sum.inl q := fun s =>
    PointedCurve.glueingPointIndex_ne G _
  have hβinj : Function.Injective βk := fun s t h =>
    hβ₁ (PointedCurve.injective_glueingPointIndex G h)
  obtain ⟨n, M, R, S, hM, hR, hS, -, hu⟩ := exists_branchSeries (X := k.complexStructure.Curve)
    (P := P) βk hβinj (a := Sum.inl p) (b := Sum.inl q) (fun h => hpq (Sum.inl_injective h))
    (fun s => (hβne s).1) (fun s => (hβne s).2)
    (fun y => let ⟨j, hj, hjy⟩ := hx y
      ⟨Sum.inr j, Sum.inr_ne_inl, Sum.inr_ne_inl, fun ⟨s, hs⟩ => hj s
        (PointedCurve.injective_glueingPointIndex G (hs.trans rfl)), hjy⟩) hr 1
  have hex : ∀ β d, ∃ u, d ≤ (1 : ℤ) → IsNodalSeries P (Sum.inl p) (Sum.inl q) r S u ∧
      (∀ l s', ∀ j ≤ (1 : ℤ), (expansionHom P (u l) (βk s')).coeff j =
        if l = 0 ∧ s' = β ∧ j = d then 1 else 0) ∧
      (∀ l i, i ≠ Sum.inl p → i ≠ Sum.inl q → i ∉ range βk → ∀ j < -(n : ℤ),
        (expansionHom P (u l) i).coeff j = 0) ∧
      ∀ l, ∀ y ∈ discExterior P r, ‖(u l).1 y‖ ≤ M * R ^ d.natAbs * S ^ l := fun β d => by
    by_cases hd : d ≤ (1 : ℤ)
    · obtain ⟨u, h1, h2, h3, h4⟩ := hu β d (by simpa using hd)
      exact ⟨u, fun _ => ⟨h1, fun l s' j hj => h2 l s' j (by simpa using hj), h3, h4⟩⟩
    · exact ⟨fun _ => 0, fun h => absurd h hd⟩
  choose u hu using hex
  refine ⟨n, 4 * M * 2 ^ n, 2 * R, min (r * r) (1 / (2 * S)), u, by positivity, by linarith,
    lt_min (mul_pos hr.pos hr.pos) (by positivity), fun β d hd =>
      ⟨S, hS, ?_, (hu β d hd).1, _, (hu β d hd).2.2.2⟩, fun s k₁ hpl hr₁ hs β d hd => ?_⟩
  · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hS.le).trans_eq ?_
    field_simp
  obtain ⟨hnod, hjet, hpole, hgrow⟩ := hu β d hd
  have hs0 : (0 : ℝ) < s := hpl.1
  have hzS : ‖(s : ℂ)‖ * S ≤ 1 / 2 := by
    rw [Complex.norm_of_nonneg hs0.le]
    refine (mul_le_mul_of_nonneg_right (hs.trans_le (min_le_right _ _)).le hS.le).trans_eq ?_
    field_simp
  have hzS1 : ‖(s : ℂ)‖ * S < 1 := hzS.trans_lt one_half_lt_one
  have hmem := IsMatched.mem_expansions_of_isPlumbed hpl hr (hs.trans_le (min_le_left _ _))
    (hnod.isMatched_seriesFunction hr hS.le hzS1 (Complex.ofReal_ne_zero.2 hs0.ne'))
    (cs := expansionSum P (u β d) (s : ℂ))
    fun i hip hiq => hnod.isExpansionAtZero_expansionSum hr hS.le hzS1 hip hiq
  obtain ⟨f, hf⟩ := (mem_expansions_iff_expansionHom k₁.insertion).1 hmem
  have hne := fun i => PointedCurve.glueingPointIndex_ne (m := m) G i
  have hexact : ∀ s', ∀ j ≤ (1 : ℤ),
      (expansionHom k₁.insertion f (β₁ s')).coeff j =
        if s' = β ∧ j = d then 1 else 0 := fun s' j hj => by
    simp only [hf]
    rw [hnod.coeff_expansionSum_eq_zero (hne _).1 (hne _).2 _
      fun l hl => by rw [hjet l s' j hj, if_neg fun e => by omega]]
    simpa using hjet 0 s' j hj
  have hpoles : ∀ i ∉ range β₁, ∀ j < -(n : ℤ),
      (expansionHom k₁.insertion f i).coeff j = 0 := fun i hib j hj => by
    have hi : glueingPointIndex G i ∉ range βk := by
      rintro ⟨s', hs'⟩
      exact hib ⟨s', PointedCurve.injective_glueingPointIndex G hs'⟩
    simp only [hf]
    rw [hnod.coeff_expansionSum_eq_zero (hne i).1 (hne i).2 _
      fun l _ => hpole l _ (hne i).1 (hne i).2 hi j hj]
    exact hpole 0 _ (hne i).1 (hne i).2 hi j hj
  refine ⟨f, hexact, hpoles, fun y hy => ?_, fun i => congrFun hf i⟩
  refine (norm_le_discExterior_of_coeff hr₁ k₁.exists_point_mem f (n := n + d.natAbs)
    (B := 2 * (M * R ^ d.natAbs)) (ρ := 2 * r) (by linarith [hr.pos]) (fun i j hj => ?_)
    (fun i j => ?_) hy).trans_eq ?_
  · by_cases hi : i ∈ range β₁
    · obtain ⟨s', rfl⟩ := hi
      exact (hexact s' j (by omega)).trans (if_neg fun e => by omega)
    · exact hpoles i hi j (by omega)
  · simp only [hf]
    exact hnod.norm_coeff_expansionSum_le (hne i).1 (hne i).2 hr hS.le (by positivity) hgrow hzS j
  · have hr0 := hr.pos.ne'
    rw [show 2 * r / r = 2 by field_simp, show r / (2 * r) = 1 / 2 by field_simp, mul_pow, pow_add]
    ring

end FarTopology.ConformalBlocks

end
