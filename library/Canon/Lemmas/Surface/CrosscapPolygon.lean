/-
The polygon model of a closed non-orientable surface: its loops and its maps to the circle.
-/
import Canon.Lemmas.Topology.Bruschlinsky
import Canon.Surface.Nonorientable

/-!
# The polygon with sides `a₁ a₁ ⋯ a_g a_g`

Let `f` be a quotient map of the closed disc that identifies the sides of the disc, regarded as a
`2 g`-gon, along the word `a₁ a₁ ⋯ a_g a_g` (`Surface.CrosscapRel`).  All the vertices go to one
point, each letter gives a loop, and the degrees along these loops identify the classes of maps
to the circle with the families of integers of sum zero.

## Main statements

* `Surface.CrosscapPolygon.exists_lift`: maps out of the polygon compatible with the sides.
* `Surface.CrosscapPolygon.rim_natCast`: all the vertices have one image.
* `Surface.IsNonorientableOfGenus.finrank_H1`: the rank is `g - 1`.
-/

open Real Set Metric Topology Bruschlinsky

noncomputable section

namespace Circle

/-- A continuous curve on `[0, T]` that closes up is the composite of a map of the circle with
`t ↦ exp (2πit/T)`. -/
theorem exists_continuousMap_of_closed_curve {Y : Type*} [TopologicalSpace Y] {T : ℝ} (hT : 0 < T)
    (h : ℝ → Y) (hc : Continuous h) (he : h 0 = h T) :
    ∃ ψ : C(Circle, Y), ∀ t ∈ Icc 0 T, ψ (Circle.exp (2 * π / T * t)) = h t := by
  have := Fact.mk hT
  let e := AddCircle.homeomorphCircle hT.ne'
  let k : C(Circle, Y) := ⟨AddCircle.liftIco T 0 h ∘ e.symm,
    (AddCircle.liftIco_zero_continuous he hc.continuousOn).comp e.symm.continuous⟩
  have key : ∀ t ∈ Ico 0 T, k (Circle.exp (2 * π / T * t)) = h t := fun t ht => by
    have h1 : e.symm (Circle.exp (2 * π / T * t)) = (t : AddCircle T) := by
      rw [e.symm_apply_eq, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
    show AddCircle.liftIco T 0 h _ = _
    rw [h1, AddCircle.liftIco_zero_coe_apply ht]
  refine ⟨k, fun t ht => ?_⟩
  rcases eq_or_lt_of_le ht.2 with rfl | h'
  · rw [← he, ← key 0 ⟨le_rfl, hT⟩, div_mul_cancel₀ _ hT.ne', Circle.exp_two_pi, mul_zero,
      Circle.exp_zero]
  · exact key t ⟨ht.1, h'⟩

/-- The degree of a self-map of the circle read from a lift on one period. -/
theorem degree_mul_two_pi_of_lift_Icc {f : C(Circle, Circle)} {G : ℝ → ℝ} (hG : Continuous G)
    (h : ∀ t ∈ Icc 0 (2 * π), Circle.exp (G t) = f (Circle.exp t)) :
    (degree f : ℝ) * (2 * π) = G (2 * π) - G 0 := by
  obtain ⟨F, hF⟩ := exists_lift f
  have hpi : (0 : ℝ) ≤ 2 * π := by positivity
  have : PreconnectedSpace (Icc (0 : ℝ) (2 * π)) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  have : Nonempty (Icc (0 : ℝ) (2 * π)) := ⟨⟨0, le_rfl, hpi⟩⟩
  obtain ⟨m, hm⟩ := exists_int_of_exp_eq (A := Icc (0 : ℝ) (2 * π)) (F := fun t => F t)
    (G := fun t => G t) (by fun_prop) (by fun_prop) fun t => by rw [hF, h t t.2]
  have h0 := hm ⟨0, le_rfl, hpi⟩
  have h1 := hm ⟨2 * π, hpi, le_rfl⟩
  have h2 := lift_add_two_pi F.continuous hF 0
  rw [zero_add] at h2
  linarith

end Circle

namespace Surface

namespace CrosscapPolygon

/-- The point of the boundary of the disc at the parameter `t` of the `2 g`-gon, whose vertices
have the integral parameters. -/
def edgePoint (g : ℕ) (t : ℝ) : closedBall (0 : ℂ) 1 :=
  ⟨Circle.exp (π * t / g), mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩

/-- The point at a parameter depends continuously on it. -/
theorem continuous_edgePoint (g : ℕ) : Continuous (edgePoint g) := by
  unfold edgePoint
  fun_prop

/-- The parameters `0` and `2 g` give one point. -/
theorem edgePoint_two_mul {g : ℕ} (hg : 0 < g) : edgePoint g (2 * g) = edgePoint g 0 := by
  refine Subtype.ext ?_
  have h : π * (2 * g) / g = 2 * π := by field_simp
  simp [edgePoint, h, Circle.exp_two_pi]

/-- A curve on `[0, 2 g]` that closes up is read on the boundary of the disc by some map of the
disc, when the values are in a space that has the extension property of Tietze. -/
theorem exists_extension_rim {E : Type} [TopologicalSpace E] [TietzeExtension.{0} E] {g : ℕ}
    (hg : 0 < g) (h : ℝ → E) (hc : Continuous h) (he : h 0 = h (2 * g)) :
    ∃ u : C(closedBall (0 : ℂ) 1, E), (∀ t ∈ Icc (0 : ℝ) (2 * g), u (edgePoint g t) = h t) ∧
      ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → ∃ t ∈ Icc (0 : ℝ) (2 * g), u z = h t := by
  obtain ⟨ψ, hψ⟩ := Circle.exists_continuousMap_of_closed_curve (by positivity) h hc he
  let ι : Circle → closedBall (0 : ℂ) 1 := fun c =>
    ⟨c, mem_closedBall_zero_iff.2 (Circle.norm_coe c).le⟩
  have hι : IsClosedEmbedding ι := Continuous.isClosedEmbedding (by fun_prop)
    fun a b hab => Circle.ext (congrArg (fun w : closedBall (0 : ℂ) 1 => (w : ℂ)) hab)
  obtain ⟨u, hu⟩ := ψ.exists_extension' hι
  have hval : ∀ t ∈ Icc (0 : ℝ) (2 * g), u (edgePoint g t) = h t := fun t ht => by
    have h1 : edgePoint g t = ι (Circle.exp (2 * π / (2 * g) * t)) := by
      refine Subtype.ext ?_
      show (Circle.exp _ : ℂ) = Circle.exp _
      rw [show π * t / g = 2 * π / (2 * g) * t by field_simp]
    rw [h1, show u (ι _) = ψ _ from congrFun hu _, hψ t ht]
  refine ⟨u, hval, fun z hz => ?_⟩
  obtain ⟨t, ht, hzt⟩ : ∃ t ∈ Icc (0 : ℝ) (2 * g), z = edgePoint g t := by
    obtain ⟨θ₀, hθ₀⟩ := Circle.exp_surjective ⟨(z : ℂ), mem_sphere_zero_iff_norm.2 hz⟩
    obtain ⟨θ, hθ, hθe⟩ := Circle.periodic_exp.exists_mem_Ico₀ two_pi_pos θ₀
    have hθz : (z : ℂ) = Circle.exp θ := by rw [← hθe, hθ₀]
    refine ⟨g * θ / π, ⟨by have := hθ.1; positivity, ?_⟩, Subtype.ext ?_⟩
    · rw [div_le_iff₀ pi_pos]
      nlinarith [hθ.2, (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    · show (z : ℂ) = Circle.exp _
      rw [show π * (g * θ / π) / g = θ by field_simp, hθz]
  exact ⟨t, ht, by rw [hzt, hval t ht]⟩

/-- The height that climbs by `d j` on each unit of the two sides of the letter `j`. -/
def height {g : ℕ} (d : Fin g → ℝ) (t : ℝ) : ℝ :=
  ∑ j : Fin g, d j * min (max (t - 2 * (j : ℕ)) 0) 2

/-- The height is continuous. -/
theorem continuous_height {g : ℕ} (d : Fin g → ℝ) : Continuous (height d) := by
  unfold height
  fun_prop

/-- The height starts at zero. -/
theorem height_zero {g : ℕ} (d : Fin g → ℝ) : height d 0 = 0 :=
  Finset.sum_eq_zero fun j _ => by
    have : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
    rw [max_eq_right (by linarith), min_eq_left zero_le_two, mul_zero]

/-- The height ends at twice the sum of the increments. -/
theorem height_two_mul {g : ℕ} (d : Fin g → ℝ) : height d (2 * g) = 2 * ∑ j, d j := by
  rw [height, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : ((j : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast j.isLt
  rw [max_eq_left (by linarith), min_eq_right (by linarith), mul_comm]

/-- On the second side of the letter `j` the height is `d j` more than on the first. -/
theorem height_side {g : ℕ} (d : Fin g → ℝ) (j : Fin g) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    height d (2 * (j : ℕ) + 1 + s) = height d (2 * (j : ℕ) + s) + d j := by
  rw [← sub_eq_iff_eq_add', height, height, ← Finset.sum_sub_distrib, Finset.sum_eq_single j]
  · rw [max_eq_left (by linarith [hs.1]), max_eq_left (by linarith [hs.1]),
      min_eq_left (by linarith [hs.2]), min_eq_left (by linarith [hs.2])]
    ring
  · intro i _ hi
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with h | h
    · have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
      rw [max_eq_left (by linarith [hs.1]), max_eq_left (by linarith [hs.1]),
        min_eq_right (by linarith [hs.1]), min_eq_right (by linarith [hs.1]), sub_self]
    · have : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast h
      rw [max_eq_right (by linarith [hs.2]), max_eq_right (by linarith [hs.2]), sub_self]
  · exact fun h => absurd (Finset.mem_univ j) h

variable {S : Type*} [TopologicalSpace S] {g : ℕ} {f : closedBall (0 : ℂ) 1 → S}

section Rim

variable (hfib : ∀ z w, f z = f w ↔ Relation.EqvGen (CrosscapRel g) z w)
include hfib

omit [TopologicalSpace S] in
/-- The two sides of a letter have the same image. -/
theorem rim_side (j : Fin g) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    f (edgePoint g (2 * (j : ℕ) + s)) = f (edgePoint g (2 * (j : ℕ) + 1 + s)) :=
  (hfib _ _).2 (.rel _ _ ⟨j, s, hs, rfl, rfl⟩)

omit [TopologicalSpace S] in
/-- All the vertices have the same image. -/
theorem rim_natCast {m : ℕ} (hm : m ≤ 2 * g) : f (edgePoint g m) = f (edgePoint g 0) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← ih (by omega)]
    obtain ⟨k, rfl | rfl⟩ := m.even_or_odd'
    · have h := rim_side hfib ⟨k, by omega⟩ (left_mem_Icc.2 zero_le_one)
      simp only [add_zero] at h
      push_cast
      exact h.symm
    · have h := rim_side hfib ⟨k, by omega⟩ (right_mem_Icc.2 zero_le_one)
      push_cast
      exact h.symm

/-- A map out of the disc that takes the same values on the two sides of each letter descends. -/
theorem exists_lift {Y : Type*} [TopologicalSpace Y] (hq : IsQuotientMap f)
    (u : C(closedBall (0 : ℂ) 1, Y))
    (hu : ∀ j : Fin g, ∀ s ∈ Icc (0 : ℝ) 1,
      u (edgePoint g (2 * (j : ℕ) + s)) = u (edgePoint g (2 * (j : ℕ) + 1 + s))) :
    ∃ k : C(S, Y), ∀ z, k (f z) = u z := by
  let π' : C(closedBall (0 : ℂ) 1, S) := ⟨f, hq.continuous⟩
  have hfac : Function.FactorsThrough u π' := fun z w h => by
    induction (hfib z w).1 h with
    | rel a b hab =>
      obtain ⟨j, s, hs, ha, hb⟩ := hab
      rw [show a = edgePoint g (2 * (j : ℕ) + s) from Subtype.ext ha,
        show b = edgePoint g (2 * (j : ℕ) + 1 + s) from Subtype.ext hb, hu j s hs]
    | refl => rfl
    | symm a b _ ih => exact (ih ((hfib a b).2 ‹_›)).symm
    | trans a b c h1 h2 ih1 ih2 => exact (ih1 ((hfib a b).2 h1)).trans (ih2 ((hfib b c).2 h2))
  have hq' : IsQuotientMap π' := hq
  exact ⟨hq'.lift u hfac,
    fun z => congrArg (fun k : C(closedBall (0 : ℂ) 1, Y) => k z) (hq'.lift_comp u hfac)⟩

/-- Each letter gives a loop. -/
theorem exists_letterLoop (hq : IsQuotientMap f) (j : Fin g) :
    ∃ γ : C(Circle, S), ∀ t ∈ Icc 0 (2 * π),
      γ (Circle.exp t) = f (edgePoint g (2 * (j : ℕ) + t / (2 * π))) := by
  have hj := j.isLt
  obtain ⟨γ, hγ⟩ := Circle.exists_continuousMap_of_closed_curve (T := 2 * π) (by positivity)
    (fun t => f (edgePoint g (2 * (j : ℕ) + t / (2 * π))))
    (hq.continuous.comp ((continuous_edgePoint g).comp (by fun_prop))) (by
      have h0 := rim_natCast hfib (m := 2 * (j : ℕ)) (by omega)
      have h1 := rim_natCast hfib (m := 2 * (j : ℕ) + 1) (by omega)
      push_cast at h0 h1
      simp only [zero_div, add_zero, div_self (by positivity : (2 * π : ℝ) ≠ 0)]
      rw [h0, h1])
  refine ⟨γ, fun t ht => ?_⟩
  rw [← hγ t ht, div_self (by positivity : (2 * π : ℝ) ≠ 0), one_mul]

end Rim

end CrosscapPolygon

open CrosscapPolygon in
/-- **The classes of maps to the circle of a closed non-orientable surface.**  They are free of
rank one less than the number of crosscaps. -/
theorem IsNonorientableOfGenus.finrank_H1 {S : Type*} [TopologicalSpace S] {g : ℕ}
    (hS : IsNonorientableOfGenus S g) : Module.finrank ℤ (H1 S) + 1 = g := by
  obtain ⟨hg, f, hq, hfib⟩ := hS
  choose γ hγ using exists_letterLoop hfib hq
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  have hdisc : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall 0 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  -- a logarithm on the disc climbs on both sides of a letter by the degree along it
  have key : ∀ (u : C(S, Circle)) (F : C(closedBall (0 : ℂ) 1, ℝ)),
      (∀ z, u (f z) = Circle.exp (F z)) → ∀ j : Fin g, ∀ s ∈ Icc (0 : ℝ) 1,
      F (edgePoint g (2 * (j : ℕ) + 1 + s)) =
        F (edgePoint g (2 * (j : ℕ) + s)) + degree (γ j) (cls u) * (2 * π) := by
    intro u F hF j s hs
    have hd := Circle.degree_mul_two_pi_of_lift_Icc (f := u.comp (γ j))
      (G := fun t => F (edgePoint g (2 * (j : ℕ) + t / (2 * π))))
      (F.continuous.comp ((continuous_edgePoint g).comp (by fun_prop)))
      fun t ht => by rw [ContinuousMap.comp_apply, hγ j t ht, hF]
    rw [div_self hpi, zero_div, add_zero] at hd
    have : PreconnectedSpace (Icc (0 : ℝ) 1) :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
    have : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, left_mem_Icc.2 zero_le_one⟩⟩
    obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq (A := Icc (0 : ℝ) 1)
      (F := fun r => F (edgePoint g (2 * (j : ℕ) + 1 + r)))
      (G := fun r => F (edgePoint g (2 * (j : ℕ) + r)))
      (F.continuous.comp ((continuous_edgePoint g).comp (by fun_prop)))
      (F.continuous.comp ((continuous_edgePoint g).comp (by fun_prop)))
      fun r => by rw [← hF, ← hF, rim_side hfib j r.2]
    have h0 := hm ⟨0, left_mem_Icc.2 zero_le_one⟩
    have hs' := hm ⟨s, hs⟩
    simp only [add_zero] at h0 hs'
    rw [degree_cls, hs']
    linarith
  let Φ : H1 S →ₗ[ℤ] Fin g → ℤ := LinearMap.pi fun j => degree (γ j)
  let sumMap : (Fin g → ℤ) →ₗ[ℤ] ℤ := ∑ j, LinearMap.proj j
  have hsum : ∀ d, sumMap d = ∑ j, d j := fun d => by simp [sumMap]
  have hrange : LinearMap.range Φ = LinearMap.ker sumMap := by
    refine le_antisymm ?_ fun d hd => ?_
    · rintro _ ⟨a, rfl⟩
      obtain ⟨u, rfl⟩ := cls_surjective a
      obtain ⟨F, hF⟩ := isNull_of_contractibleSpace (u.comp ⟨f, hq.continuous⟩)
      have hstep : ∀ j : Fin g, F (edgePoint g (2 * (((j : ℕ) + 1 : ℕ) : ℝ))) -
          F (edgePoint g (2 * ((j : ℕ) : ℝ))) = 2 * (degree (γ j) (cls u) * (2 * π)) := by
        intro j
        have h0 := key u F hF j 0 (left_mem_Icc.2 zero_le_one)
        have h1 := key u F hF j 1 (right_mem_Icc.2 zero_le_one)
        simp only [add_zero] at h0
        rw [h0] at h1
        rw [show (2 : ℝ) * (((j : ℕ) + 1 : ℕ) : ℝ) = 2 * (j : ℕ) + 1 + 1 by push_cast; ring, h1]
        ring
      have htel : ∑ j : Fin g, (F (edgePoint g (2 * (((j : ℕ) + 1 : ℕ) : ℝ))) -
          F (edgePoint g (2 * ((j : ℕ) : ℝ)))) = 0 := by
        rw [Fin.sum_univ_eq_sum_range (fun i => F (edgePoint g (2 * ((i + 1 : ℕ) : ℝ))) -
          F (edgePoint g (2 * (i : ℝ)))) g,
          Finset.sum_range_sub fun i : ℕ => F (edgePoint g (2 * (i : ℝ)))]
        simp [edgePoint_two_mul hg]
      simp_rw [hstep, ← Finset.mul_sum, ← Finset.sum_mul] at htel
      rw [LinearMap.mem_ker, hsum]
      simp only [mul_eq_zero, two_ne_zero, hpi, or_false, false_or] at htel
      exact_mod_cast htel
    · obtain ⟨h, hh, -⟩ := exists_extension_rim hg (height fun j => (d j : ℝ))
        (continuous_height _) (by
          rw [height_zero, height_two_mul, ← Int.cast_sum, ← hsum, LinearMap.mem_ker.1 hd]
          simp)
      have hmem : ∀ j : Fin g, ∀ s ∈ Icc (0 : ℝ) 2,
          2 * ((j : ℕ) : ℝ) + s ∈ Icc (0 : ℝ) (2 * g) := fun j s hs => by
        have : ((j : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast j.isLt
        exact ⟨by linarith [hs.1, (Nat.cast_nonneg (j : ℕ) : (0 : ℝ) ≤ (j : ℕ))],
          by linarith [hs.2]⟩
      have hside : ∀ j : Fin g, ∀ s ∈ Icc (0 : ℝ) 1, h (edgePoint g (2 * (j : ℕ) + 1 + s)) =
          h (edgePoint g (2 * (j : ℕ) + s)) + d j := fun j s hs => by
        rw [hh (2 * (j : ℕ) + 1 + s) (by
            rw [add_assoc]
            exact hmem j (1 + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩),
          hh _ (hmem j s ⟨hs.1, by linarith [hs.2]⟩), height_side _ j hs]
      obtain ⟨u, hu⟩ := exists_lift hfib hq
        ⟨fun z => Circle.exp (2 * π * h z), by fun_prop⟩ fun j s hs => by
          simp only [ContinuousMap.coe_mk]
          rw [hside j s hs, mul_add, Circle.exp_add, mul_comm (2 * π) (d j : ℝ),
            Circle.exp_int_mul_two_pi, mul_one]
      refine ⟨cls u, funext fun j => ?_⟩
      have h0 := key u ⟨fun z => 2 * π * h z, by fun_prop⟩ hu j 0 (left_mem_Icc.2 zero_le_one)
      simp only [ContinuousMap.coe_mk] at h0
      rw [hside j 0 (left_mem_Icc.2 zero_le_one)] at h0
      have h2 : (degree (γ j) (cls u) : ℝ) * (2 * π) = (d j : ℝ) * (2 * π) := by linarith
      exact_mod_cast mul_right_cancel₀ hpi h2
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨u, rfl⟩ := cls_surjective a
    obtain ⟨F, hF⟩ := isNull_of_contractibleSpace (u.comp ⟨f, hq.continuous⟩)
    obtain ⟨F', hF'⟩ := exists_lift hfib hq F fun j s hs => by
      have h1 : degree (γ j) (cls u) = 0 := congrFun ha j
      rw [key u F hF j s hs, h1]
      simp
    refine cls_eq_zero_iff.2 ⟨F', fun y => ?_⟩
    obtain ⟨z, rfl⟩ := hq.surjective y
    rw [hF']
    exact hF z
  have htop : LinearMap.range sumMap = ⊤ := LinearMap.range_eq_top.2 fun n =>
    ⟨Pi.single ⟨0, hg⟩ n, by simp [hsum]⟩
  rw [(LinearEquiv.ofInjective Φ hinj).finrank_eq, hrange]
  have h := (LinearMap.ker sumMap).finrank_quotient_add_finrank
  rw [sumMap.quotKerEquivRange.finrank_eq, htop, finrank_top, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  omega

end Surface
