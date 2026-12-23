/-
Arcs in a circle and their complementary arcs.
-/
import Canon.Lemmas.NormalSurfaces.BallCells.Extension
import Canon.Lemmas.Topology.ConvexCuts
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Complementary arcs

An arc in the rim of a disc has a complementary arc in the rim, with the same ends.  A disc is a
`BallCut.IsBallPair` with model `ℂ`.

## Main results

* `NormalSurfaces.exists_complementary_arc`: the complementary arc.
-/

open Set Metric Topology
open scoped Real

namespace NormalSurfaces

variable {X : Type*} [TopologicalSpace X]

/-- A point of the closed unit ball of the line lies between `-1` and `1`. -/
private theorem mem_interval (t : (closedBall (0 : ℝ) 1)) : -1 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 1 :=
  abs_le.1 (by simpa using mem_closedBall_zero_iff.1 t.2)

/-- A number between `-1` and `1` lies in the closed unit ball of the line. -/
private theorem mk_mem_interval {t : ℝ} (h : -1 ≤ t) (h' : t ≤ 1) : t ∈ (closedBall (0 : ℝ) 1) :=
  mem_closedBall_zero_iff.2 (by simpa using abs_le.2 ⟨h, h'⟩)

/-- The angle of an injective continuous path in the circle. -/
private theorem exists_angle {a : (closedBall (0 : ℝ) 1) → Circle} (ha : Continuous a)
    (hi : Function.Injective a) : ∃ (c : Circle) (L : (closedBall (0 : ℝ) 1) → ℝ), Continuous L ∧
      Function.Injective L ∧ (∀ t, a t = c * Circle.exp (L t)) ∧
      ∀ t, -π < L t ∧ L t < π := by
  obtain ⟨p, hp⟩ : ∃ p, p ∉ range a := by
    by_contra! hsur
    have : CompactSpace (closedBall (0 : ℝ) 1) := isCompact_iff_compactSpace.1
        (isCompact_closedBall 0 1)
    let e : (closedBall (0 : ℝ) 1) ≃ₜ Circle := ha.homeoOfEquivCompactToT2
        (f := Equiv.ofBijective a ⟨hi, hsur⟩)
    let o : (closedBall (0 : ℝ) 1) := ⟨0, mem_closedBall_self zero_le_one⟩
    obtain ⟨θ, hθ⟩ := (⟨_, Circle.exp_arg (a o)⟩ : ∃ θ, Circle.exp θ = a o)
    have hcirc : IsPreconnected ({a o}ᶜ : Set Circle) := by
      have h : Circle.exp '' Ioo θ (θ + 2 * π) = {a o}ᶜ := by
        refine Subset.antisymm ?_ fun z hz => ?_
        · rintro _ ⟨x, hx, rfl⟩ h
          obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (h.trans hθ.symm)
          have h1 : (0 : ℝ) < m := by nlinarith [hx.1, Real.pi_pos]
          have h2 : (m : ℝ) < 1 := by nlinarith [hx.2, Real.pi_pos]
          norm_cast at h1 h2
          omega
        · obtain ⟨x, hx, rfl⟩ :=
            (Circle.periodic_exp.image_Icc Real.two_pi_pos θ).superset ⟨_, Circle.exp_arg z⟩
          refine ⟨x, ⟨hx.1.lt_of_ne fun h => hz (h ▸ hθ), hx.2.lt_of_ne fun h => hz ?_⟩, rfl⟩
          rw [mem_singleton_iff, h, Circle.exp_add_two_pi, hθ]
      exact h ▸ isPreconnected_Ioo.image _ (map_continuous _).continuousOn
    have hint : IsPreconnected ({o}ᶜ : Set (closedBall (0 : ℝ) 1)) := by
      have := hcirc.image e.symm e.symm.continuous.continuousOn
      rwa [e.symm.image_eq_preimage_symm, Homeomorph.symm_symm,
        show e ⁻¹' ({a o}ᶜ : Set Circle) = {o}ᶜ from Set.ext fun x => not_congr hi.eq_iff] at this
    obtain ⟨x, hx, hxo⟩ := hint.intermediate_value
      (a := ⟨-1, mk_mem_interval le_rfl (by norm_num)⟩)
      (b := ⟨1, mk_mem_interval (by norm_num) le_rfl⟩) (by simp [o, Subtype.ext_iff])
      (by simp [o, Subtype.ext_iff]) continuous_subtype_val.continuousOn
      (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num)
    exact hx (Subtype.ext hxo)
  -- angles are measured from the point opposite to the missed one
  let c : Circle := p * Circle.exp π
  let L : (closedBall (0 : ℝ) 1) → ℝ := fun t => Complex.arg ((a t / c : Circle) : ℂ)
  have hLexp : ∀ t, a t = c * Circle.exp (L t) := fun t => by
    rw [Circle.exp_arg, mul_div_cancel]
  have hne : ∀ t, L t ≠ π := fun t h => hp ⟨t, by
    rw [hLexp t, h, mul_assoc, ← Circle.exp_add, ← two_mul, Circle.exp_two_pi, mul_one]⟩
  refine ⟨c, L, continuous_iff_continuousAt.2 fun t => ?_, fun s t h => hi ?_, hLexp,
    fun t => ⟨(Complex.arg_mem_Ioc _).1, (Complex.arg_mem_Ioc _).2.lt_of_ne (hne t)⟩⟩
  · have hslit : ((a t / c : Circle) : ℂ) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff_arg.2 ⟨hne t, Circle.coe_ne_zero _⟩
    exact (Complex.continuousAt_arg hslit).comp
      (f := fun t => ((a t / c : Circle) : ℂ))
      ((continuous_subtype_val.comp (ha.div' continuous_const)).continuousAt)
  · rw [hLexp s, hLexp t, h]

/-- A continuous injective function on the interval takes the values between those at the ends. -/
private theorem range_eq_uIcc {L : (closedBall (0 : ℝ) 1) → ℝ} (hLc : Continuous L)
    (hLi : Function.Injective L) :
    range L = uIcc (L ⟨-1, mk_mem_interval le_rfl (by norm_num)⟩)
      (L ⟨1, mk_mem_interval (by norm_num) le_rfl⟩) := by
  let e0 : (closedBall (0 : ℝ) 1) := ⟨-1, mk_mem_interval le_rfl (by norm_num)⟩
  let e1 : (closedBall (0 : ℝ) 1) := ⟨1, mk_mem_interval (by norm_num) le_rfl⟩
  set u := L e0
  set v := L e1
  let L' : ℝ → ℝ := fun t => L (projIcc (-1 : ℝ) 1 (by norm_num) t |>
    fun s => ⟨s.1, mk_mem_interval s.2.1 s.2.2⟩)
  have hL' : ∀ t : (closedBall (0 : ℝ) 1), L' t = L t := fun t =>
    congrArg L (Subtype.ext (by simp [projIcc_of_mem _ (mem_interval t)]))
  have hL'c : ContinuousOn L' (Icc (-1) 1) := by
    refine (hLc.comp ?_).continuousOn
    fun_prop
  have hL'0 : L' (-1) = u := hL' e0
  have hL'1 : L' 1 = v := hL' e1
  have hL'i : InjOn L' (Icc (-1) 1) := fun s hs t ht h => by
    have := hL' ⟨s, mk_mem_interval hs.1 hs.2⟩ ▸ hL' ⟨t, mk_mem_interval ht.1 ht.2⟩ ▸ h
    exact congrArg Subtype.val (hLi this)
  have h1 : range L = L' '' Icc (-1) 1 := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, rfl⟩
      exact ⟨t, mem_interval t, hL' t⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨⟨t, mk_mem_interval ht.1 ht.2⟩, (hL' ⟨t, _⟩).symm⟩
  rw [h1]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    rw [← hL'0, ← hL'1]
    rcases hL'c.strictMonoOn_of_injOn_Icc' (by norm_num) hL'i with h | h
    · exact Icc_subset_uIcc ⟨h.monotoneOn (by norm_num) ht ht.1,
        h.monotoneOn ht (by norm_num) ht.2⟩
    · exact Icc_subset_uIcc' ⟨h.antitoneOn ht (by norm_num) ht.2,
        h.antitoneOn (by norm_num) ht ht.1⟩
  · have := intermediate_value_uIcc (a := (-1 : ℝ)) (b := 1) (f := L')
      (by rwa [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)])
    rwa [hL'0, hL'1, uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at this

/-- The numbers between two others are run through evenly along the interval. -/
private theorem uIcc_eq_range_affine (u w : ℝ) :
    uIcc u w = range fun t : (closedBall (0 : ℝ) 1) => u + ((t : ℝ) + 1) / 2 * (w - u) := by
  rw [← segment_eq_uIcc, segment_eq_image']
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨2 * x - 1, mk_mem_interval (by linarith [hx.1]) (by linarith [hx.2])⟩,
      by simp [smul_eq_mul]⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨((t : ℝ) + 1) / 2, ⟨by linarith [(mem_interval t).1], by linarith [(mem_interval t).2]⟩,
      by simp [smul_eq_mul]⟩

/-- Two arcs of angles that make up a full turn meet at their ends only. -/
private theorem eq_end_of_exp_eq {u v w x y : ℝ} (hπu : -π < u ∧ u < π) (hπv : -π < v ∧ v < π)
    (hw : u < v ∧ w = v - 2 * π ∨ v < u ∧ w = v + 2 * π) (hts : x ∈ uIcc u v)
    (hss : y ∈ uIcc u w) (h : Circle.exp y = Circle.exp x) : x = u ∨ x = v := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  rcases hw with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · rw [uIcc_of_le h.le] at hts
    rw [uIcc_of_ge (by linarith [hπu.1, hπv.2])] at hss
    have h1 : (-1 : ℝ) ≤ m := by nlinarith [hts.2, hss.1, Real.pi_pos]
    have h2 : (m : ℝ) ≤ 0 := by nlinarith [hts.1, hss.2, Real.pi_pos]
    norm_cast at h1 h2
    obtain rfl | rfl : m = -1 ∨ m = 0 := by omega
    · push_cast at hm
      exact .inr (le_antisymm hts.2 (by linarith [hss.1]))
    · push_cast at hm
      exact .inl (le_antisymm (by linarith [hss.2]) hts.1)
  · rw [uIcc_of_ge h.le] at hts
    rw [uIcc_of_le (by linarith [hπu.2, hπv.1])] at hss
    have h1 : (0 : ℝ) ≤ m := by nlinarith [hts.2, hss.1, Real.pi_pos]
    have h2 : (m : ℝ) ≤ 1 := by nlinarith [hts.1, hss.2, Real.pi_pos]
    norm_cast at h1 h2
    obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · push_cast at hm
      exact .inl (le_antisymm hts.2 (by linarith [hss.1]))
    · push_cast at hm
      exact .inr (le_antisymm (by linarith [hss.2]) hts.1)

/-- The points of the complementary arc of an arc in the circle. -/
private theorem exists_complementary_path {a : (closedBall (0 : ℝ) 1) → Circle} (ha : Continuous a)
    (hi : Function.Injective a) : ∃ b : (closedBall (0 : ℝ) 1) → Circle, Continuous b ∧
        Function.Injective b ∧
      (∀ t : (closedBall (0 : ℝ) 1), ‖(t : ℝ)‖ = 1 → b t = a t) ∧
      range a ∩ range b ⊆ a '' {t | ‖(t : ℝ)‖ = 1} ∧ range a ∪ range b = univ := by
  obtain ⟨c, L, hLc, hLi, hLa, hLπ⟩ := exists_angle ha hi
  let e0 : (closedBall (0 : ℝ) 1) := ⟨-1, mk_mem_interval le_rfl (by norm_num)⟩
  let e1 : (closedBall (0 : ℝ) 1) := ⟨1, mk_mem_interval (by norm_num) le_rfl⟩
  have hends : ∀ t : (closedBall (0 : ℝ) 1), ‖(t : ℝ)‖ = 1 → t = e0 ∨ t = e1 := fun t ht =>
    ((abs_eq zero_le_one).1 ht).symm.imp (fun h => Subtype.ext h) fun h => Subtype.ext h
  have hend : ∀ t : (closedBall (0 : ℝ) 1), t = e0 ∨ t = e1 → ‖(t : ℝ)‖ = 1 := by
    rintro t (rfl | rfl) <;> simp [e0, e1]
  set u := L e0
  set v := L e1
  have huv : u ≠ v := fun h => by
    have h' := congrArg Subtype.val (hLi h)
    norm_num [e0, e1] at h'
  have hrange : range L = uIcc u v := range_eq_uIcc hLc hLi
  have hπu := hLπ e0
  have hπv := hLπ e1
  obtain ⟨w, hw, hwv⟩ : ∃ w, (u < v ∧ w = v - 2 * π ∨ v < u ∧ w = v + 2 * π) ∧
      Circle.exp w = Circle.exp v := by
    rcases huv.lt_or_gt with h | h
    · exact ⟨_, .inl ⟨h, rfl⟩, Circle.exp_sub_two_pi v⟩
    · exact ⟨_, .inr ⟨h, rfl⟩, Circle.exp_add_two_pi v⟩
  let θ : (closedBall (0 : ℝ) 1) → ℝ := fun t => u + ((t : ℝ) + 1) / 2 * (w - u)
  let b : (closedBall (0 : ℝ) 1) → Circle := fun t => c * Circle.exp (θ t)
  have hθ0 : θ e0 = u := by simp [θ, e0]
  have hθ1 : θ e1 = w := by simp [θ, e1]
  have hθmem : ∀ t, θ t ∈ uIcc u w := fun t => (uIcc_eq_range_affine u w).superset ⟨t, rfl⟩
  refine ⟨b, by fun_prop, fun s t h => ?_, fun t ht => ?_, ?_, ?_⟩
  · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (mul_left_cancel h)
    have hs := hθmem s
    have ht := hθmem t
    have hlen : |w - u| < 2 * π := by
      rw [abs_lt]
      rcases hw with ⟨h', rfl⟩ | ⟨h', rfl⟩ <;> constructor <;>
        linarith [hπu.1, hπu.2, hπv.1, hπv.2]
    have hlt : |θ s - θ t| < 2 * π :=
        (abs_sub_le_of_uIcc_subset_uIcc (uIcc_subset_uIcc ht hs)).trans_lt hlen
    rw [hm, add_sub_cancel_left, abs_lt] at hlt
    have h1 : (-1 : ℝ) < m := by nlinarith [Real.pi_pos]
    have h2 : (m : ℝ) < 1 := by nlinarith [Real.pi_pos]
    norm_cast at h1 h2
    obtain rfl : m = 0 := by omega
    simp only [θ, Int.cast_zero, zero_mul, add_zero] at hm
    have hwu : w - u ≠ 0 := by
      rcases hw with ⟨h', rfl⟩ | ⟨h', rfl⟩ <;> intro h0 <;>
        linarith [hπu.1, hπu.2, hπv.1, hπv.2]
    have := mul_right_cancel₀ hwu (add_left_cancel hm)
    exact Subtype.ext (by linarith)
  · rw [hLa t]
    rcases hends t ht with rfl | rfl
    · simp only [b, hθ0, u]
    · simp only [b, hθ1, hwv, v]
  · rintro _ ⟨⟨t, rfl⟩, s, hs⟩
    refine ⟨t, hend t ?_, rfl⟩
    exact (eq_end_of_exp_eq hπu hπv hw (hrange ▸ mem_range_self t) (hθmem s)
      (mul_left_cancel ((hs : c * _ = _).trans (hLa t)))).imp (fun h => hLi h) fun h => hLi h
  · refine eq_univ_of_forall fun z => ?_
    obtain ⟨x, hx, hxz⟩ :=
        (Circle.periodic_exp.image_Icc Real.two_pi_pos (min (min u v) w)).superset
      ⟨_, Circle.exp_arg (z / c)⟩
    have hz : c * Circle.exp x = z := by rw [hxz, mul_div_cancel]
    have hb : ∀ y ∈ uIcc u w, c * Circle.exp y ∈ range b := fun y hy => by
      obtain ⟨t, rfl⟩ := (uIcc_eq_range_affine u w).subset hy
      exact ⟨t, rfl⟩
    have ha' : ∀ y ∈ uIcc u v, c * Circle.exp y ∈ range a := fun y hy => by
      obtain ⟨t, rfl⟩ := hrange.superset hy
      exact ⟨t, hLa t⟩
    rcases hw with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · rw [min_eq_left h.le, min_eq_right (by linarith [hπu.1, hπv.2] : v - 2 * π ≤ u)] at hx
      rw [sub_add_cancel] at hx
      rcases le_total x u with h' | h'
      · exact .inr (hz ▸ hb x (Icc_subset_uIcc' ⟨hx.1, h'⟩))
      · exact .inl (hz ▸ ha' x (Icc_subset_uIcc ⟨h', hx.2⟩))
    · rw [min_eq_right h.le, min_eq_left (by linarith [Real.pi_pos] : v ≤ v + 2 * π)] at hx
      rcases le_total x u with h' | h'
      · exact .inl (hz ▸ ha' x (Icc_subset_uIcc' ⟨hx.1, h'⟩))
      · exact .inr (hz ▸ hb x (Icc_subset_uIcc ⟨h', hx.2⟩))

/-- An arc in the rim of a disc has a complementary arc in the rim, with the same ends. -/
theorem exists_complementary_arc [T2Space X] {D R : Set X} (hD : BallCut.IsBallPair ℂ D R)
    {f : (closedBall (0 : ℝ) 1) → X} (hf : IsEmbedding f) (hfD : range f ⊆ D ∩ R) :
    ∃ g : (closedBall (0 : ℝ) 1) → X, IsEmbedding g ∧
        (∀ t : (closedBall (0 : ℝ) 1), ‖(t : ℝ)‖ = 1 → g t = f t) ∧
      range f ∩ range g ⊆ f '' {t | ‖(t : ℝ)‖ = 1} ∧ range f ∪ range g = D ∩ R := by
  obtain ⟨a, ha⟩ := hD
  let γ : Circle → X := fun z =>
    a.symm ⟨z, mem_closedBall_zero_iff.2 (Circle.norm_coe z).le⟩
  have hγc : Continuous γ :=
    continuous_subtype_val.comp (a.symm.continuous.comp (continuous_subtype_val.subtype_mk _))
  have hγi : Function.Injective γ := fun z w h =>
    Subtype.ext (congrArg Subtype.val (a.symm.injective (Subtype.ext h)) :)
  have hγR : range γ = D ∩ R := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨(a.symm _).2, (ha _).2 (by rw [a.apply_symm_apply]; exact Circle.norm_coe z)⟩
    · rintro ⟨hx, hxR⟩
      exact ⟨⟨(a ⟨x, hx⟩ : ℂ), mem_sphere_zero_iff_norm.2 ((ha ⟨x, hx⟩).1 hxR)⟩,
        by simp [γ]⟩
  let e : Circle ≃ₜ (D ∩ R : Set X) :=
    (hγc.isClosedEmbedding hγi).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hγR)
  let a₀ : (closedBall (0 : ℝ) 1) → Circle := fun t => e.symm ⟨f t, hfD (mem_range_self t)⟩
  have hγa : ∀ t, γ (a₀ t) = f t := fun t =>
    (congrArg Subtype.val (e.apply_symm_apply ⟨f t, hfD (mem_range_self t)⟩) :)
  obtain ⟨b, hbc, hbi, hbe, hab, hun⟩ := exists_complementary_path (a := a₀)
    (e.symm.continuous.comp (hf.continuous.subtype_mk _))
    (fun s t h => hf.injective (by rw [← hγa s, h, hγa]))
  have hf' : f = γ ∘ a₀ := funext fun t => (hγa t).symm
  refine ⟨γ ∘ b, ?_, fun t ht => by rw [Function.comp_apply, hbe t ht, hγa], ?_, ?_⟩
  · have : CompactSpace (closedBall (0 : ℝ) 1) := isCompact_iff_compactSpace.1
      (isCompact_closedBall 0 1)
    exact ((hγc.comp hbc).isClosedEmbedding (hγi.comp hbi)).isEmbedding
  · rw [hf', range_comp, range_comp, ← image_inter hγi, image_comp]
    exact image_mono hab
  · rw [hf', range_comp, range_comp, ← image_union, hun, image_univ, hγR]

end NormalSurfaces
