/-
The angles of an arc of an embedded circle.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Separation.Connected

/-!
# The angles of an arc of a circle

An arc of an embedded circle that is not the whole circle is run through by an interval of angles,
in one direction.  The circle may be cut open off the arc and off any set that it meets in finitely
many points.

## Main results

* `RefinedNotions.OpenBookClass.exists_arcAngles`: the angles.
-/

open Set Filter Function Topology
open scoped Real

namespace RefinedNotions.OpenBookClass

/-- **The angles of an arc** with a middle point. -/
theorem exists_arcAngles {S : Type*} [TopologicalSpace S] {V : Circle → S} (hV : IsEmbedding V)
    {γ : ℝ → S} {l r c : ℝ} (hγ : ContinuousOn γ (Icc l r)) (hinj : InjOn γ (Icc l r))
    (hc : c ∈ Ioo l r) (hsub : γ '' Icc l r ⊆ range V) (hne : ¬range V ⊆ γ '' Icc l r) {Z : Set S}
    (hZ : (V ⁻¹' Z).Finite) :
    ∃ (t τ : ℝ) (P : Set ℝ) (κ : SignType), P.OrdConnected ∧ P ⊆ Ioo τ (τ + 2 * π) ∧ t ∈ P ∧
      V (Circle.exp t) = γ c ∧ V (Circle.exp τ) ∉ Z ∧ V (Circle.exp τ) ∉ γ '' Icc l r ∧
      (∀ θ ∈ Ico τ (τ + 2 * π), θ ∈ P ↔ V (Circle.exp θ) ∈ γ '' Ioo l r) ∧ κ ≠ 0 ∧
      ∀ θ ∈ P, ∀ y ∈ Icc l r, V (Circle.exp θ) = γ y →
        SignType.sign (y - c) = κ * SignType.sign (θ - t) := by
  have hπ := Real.pi_pos
  -- the arc in the circle
  have hu : ∀ y : ℝ, ∃ u, y ∈ Icc l r → V u = γ y := fun y => by
    by_cases hy : y ∈ Icc l r
    · obtain ⟨u, hu⟩ := hsub (mem_image_of_mem γ hy)
      exact ⟨u, fun _ => hu⟩
    · exact ⟨1, fun h => absurd h hy⟩
  choose u hu using hu
  have huc : ContinuousOn u (Icc l r) := hV.continuousOn_iff.2 (hγ.congr hu)
  have hui : InjOn u (Icc l r) := fun y hy y' hy' h => hinj hy hy' (by rw [← hu y hy, h, hu y' hy'])
  have hmem : ∀ z, V z ∈ γ '' Icc l r ↔ z ∈ u '' Icc l r := fun z =>
    ⟨fun ⟨y, hy, h⟩ => ⟨y, hy, hV.injective ((hu y hy).trans h)⟩,
      fun ⟨y, hy, h⟩ => ⟨y, hy, by rw [← hu y hy, h]⟩⟩
  -- the place where the circle is cut open
  obtain ⟨τ, hτ, hτZ⟩ : ∃ τ : ℝ, Circle.exp τ ∉ u '' Icc l r ∧ V (Circle.exp τ) ∉ Z := by
    have : Nontrivial Circle := ⟨1, Circle.exp π, fun h => by
      have h1 := congrArg (fun z : Circle => (z : ℂ).re) h
      norm_num at h1⟩
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := not_subset.1 hne
    rw [hmem] at hz
    obtain ⟨w, hw, hwZ⟩ := ((infinite_of_mem_nhds z ((isCompact_Icc.image_of_continuousOn
      huc).isClosed.isOpen_compl.mem_nhds hz)).sdiff hZ).nonempty
    obtain ⟨τ, rfl⟩ := Circle.exp_surjective w
    exact ⟨τ, hw, hwZ⟩
  -- the angles
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, φ = fun y =>
    τ + π + Complex.arg (u y * Circle.exp (-(τ + π)) : Circle) := ⟨_, rfl⟩
  have hexp : ∀ y, Circle.exp (φ y) = u y := fun y => by
    rw [hφ]
    simp only
    rw [Circle.exp_add, Circle.exp_arg, mul_comm (u y), ← mul_assoc, ← Circle.exp_add,
      add_neg_cancel, Circle.exp_zero, one_mul]
  have harg : ∀ y ∈ Icc l r, Complex.arg (u y * Circle.exp (-(τ + π)) : Circle) ≠ π :=
    fun y hy h => hτ ⟨y, hy, by
      rw [← hexp y, hφ]
      simp only
      rw [h, add_assoc, ← two_mul, Circle.exp_add, Circle.exp_two_pi, mul_one]⟩
  have hφm : ∀ y ∈ Icc l r, φ y ∈ Ioo τ (τ + 2 * π) := fun y hy => by
    have h1 := Complex.neg_pi_lt_arg (u y * Circle.exp (-(τ + π)) : Circle)
    have h2 := (Complex.arg_le_pi (u y * Circle.exp (-(τ + π)) : Circle)).lt_of_ne (harg y hy)
    rw [hφ]
    constructor <;> simp only <;> linarith
  have hφe : ∀ θ ∈ Ico τ (τ + 2 * π), ∀ y ∈ Icc l r, V (Circle.exp θ) = γ y → θ = φ y :=
    fun θ hθ y hy h => by
      have h1 : Circle.exp θ = Circle.exp (φ y) := by
        rw [hexp]
        exact hV.injective (h.trans (hu y hy).symm)
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h1
      have h2 := hφm y hy
      have h3 : (k : ℝ) < 1 := by nlinarith [hθ.2, h2.1]
      have h4 : (-1 : ℝ) < k := by nlinarith [hθ.1, h2.2]
      obtain rfl : k = 0 := by
        have h3' : k < 1 := by exact_mod_cast h3
        have h4' : -1 < k := by exact_mod_cast h4
        omega
      simpa using hk
  have hφc : ContinuousOn φ (Icc l r) := fun y hy => by
    rw [hφ]
    refine continuousWithinAt_const.add (ContinuousAt.comp_continuousWithinAt
      (f := fun y => ((u y * Circle.exp (-(τ + π)) : Circle) : ℂ)) (Complex.continuousAt_arg
        (Complex.mem_slitPlane_iff_arg.2 ⟨harg y hy, Circle.coe_ne_zero _⟩)) ?_)
    exact continuous_subtype_val.continuousAt.comp_continuousWithinAt
      ((huc y hy).mul continuousWithinAt_const)
  have hφi : InjOn φ (Icc l r) := fun y hy y' hy' h => hui hy hy' (by rw [← hexp, h, hexp])
  have hcc := Ioo_subset_Icc_self hc
  have hP : ∀ θ ∈ Ico τ (τ + 2 * π), θ ∈ φ '' Ioo l r ↔ V (Circle.exp θ) ∈ γ '' Ioo l r :=
    fun θ hθ => by
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, hy, by rw [hexp, hu y (Ioo_subset_Icc_self hy)]⟩
      · rintro ⟨y, hy, h⟩
        exact ⟨y, hy, (hφe θ hθ y (Ioo_subset_Icc_self hy) h.symm).symm⟩
  have key : ∃ κ : SignType, κ ≠ 0 ∧ ∀ y ∈ Icc l r,
      SignType.sign (y - c) = κ * SignType.sign (φ y - φ c) := by
    rcases hφc.strictMonoOn_of_injOn_Icc' (hc.1.trans hc.2).le hφi with h | h
    · refine ⟨1, one_ne_zero, fun y hy => ?_⟩
      rcases lt_trichotomy y c with h1 | rfl | h1
      · rw [sign_neg (sub_neg.2 h1), sign_neg (sub_neg.2 (h hy hcc h1)), one_mul]
      · rw [sub_self, sub_self, sign_zero, mul_zero]
      · rw [sign_pos (sub_pos.2 h1), sign_pos (sub_pos.2 (h hcc hy h1)), one_mul]
    · refine ⟨-1, by decide, fun y hy => ?_⟩
      rcases lt_trichotomy y c with h1 | rfl | h1
      · rw [sign_neg (sub_neg.2 h1), sign_pos (sub_pos.2 (h hy hcc h1)), mul_one]
      · rw [sub_self, sub_self, sign_zero, mul_zero]
      · rw [sign_pos (sub_pos.2 h1), sign_neg (sub_neg.2 (h hcc hy h1)), neg_mul_neg, one_mul]
  obtain ⟨κ, hκ, hκ'⟩ := key
  refine ⟨φ c, τ, φ '' Ioo l r, κ, (isPreconnected_Ioo.image φ
    (hφc.mono Ioo_subset_Icc_self)).ordConnected, ?_, mem_image_of_mem φ hc, ?_, hτZ,
    fun h => hτ ((hmem _).1 h), hP, hκ, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact hφm y (Ioo_subset_Icc_self hy)
  · rw [hexp, hu c hcc]
  · rintro _ ⟨y', hy', rfl⟩ y hy h
    rw [hκ' y hy, ← hφe _ (Ioo_subset_Ico_self (hφm y' (Ioo_subset_Icc_self hy'))) y hy h]

end RefinedNotions.OpenBookClass
