import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Order.CompletePartialOrder
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.CStarAlgebra.Classes
import Canon.Skein.MultiCurve.DehnThurston
import Canon.Skein.Link.Framed
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Topology.UniformSpace.Uniformizable
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Data.Int.Star

namespace Given_fb98a9a5

namespace Pinned

/-- The torus `S¹ × S¹` with the point `(-1, -1)` removed. -/
def puncturedTorus : TopologicalSpace.Opens (Circle × Circle) :=
  ⟨{(Circle.exp Real.pi, Circle.exp Real.pi)}ᶜ, isOpen_compl_singleton⟩

end Pinned

namespace GivenExample

end GivenExample

namespace JS
open Complex Metric Set Filter Topology

/-- There is no continuous logarithm of the inclusion `Circle → ℂ`. -/
theorem no_log_circle (ℓ : Circle → ℂ) (hℓ : Continuous ℓ)
    (h : ∀ u : Circle, Complex.exp (ℓ u) = (u : ℂ)) : False := by
  have hre : ∀ u : Circle, (ℓ u).re = 0 := by
    intro u
    have h1 : ‖Complex.exp (ℓ u)‖ = 1 := by rw [h u]; exact Circle.norm_coe u
    rw [Complex.norm_exp] at h1
    exact (Real.exp_eq_one_iff _).mp h1
  let G : ℝ → ℝ := fun t => (ℓ (Circle.exp t)).im - (ℓ (Circle.exp (t + Real.pi))).im
  have hG : Continuous G := by
    have h1 : Continuous fun t : ℝ => ℓ (Circle.exp t) := hℓ.comp Circle.exp.continuous
    have h2 : Continuous fun t : ℝ => ℓ (Circle.exp (t + Real.pi)) :=
      hℓ.comp (Circle.exp.continuous.comp (continuous_id.add continuous_const))
    exact (Complex.continuous_im.comp h1).sub (Complex.continuous_im.comp h2)
  have hper : ∀ t : ℝ, Circle.exp (t + Real.pi + Real.pi) = Circle.exp t := by
    intro t
    have : t + Real.pi + Real.pi = t + 2 * Real.pi := by ring
    rw [this]
    exact Circle.periodic_exp t
  have hGpi : G Real.pi = - G 0 := by
    have e1 : Circle.exp (Real.pi + Real.pi) = Circle.exp 0 := by
      have := hper 0
      simpa using this
    simp only [G]
    rw [e1, zero_add]; ring
  have hz : (0 : ℝ) ∈ range G := by
    rcases le_total (G 0) 0 with h0 | h0
    · exact mem_range_of_exists_le_of_exists_ge hG ⟨0, h0⟩ ⟨Real.pi, by rw [hGpi]; linarith⟩
    · exact mem_range_of_exists_le_of_exists_ge hG ⟨Real.pi, by rw [hGpi]; linarith⟩ ⟨0, h0⟩
  obtain ⟨t, ht⟩ := hz
  have him : (ℓ (Circle.exp t)).im = (ℓ (Circle.exp (t + Real.pi))).im := by
    simp only [G] at ht; linarith
  have heq : ℓ (Circle.exp t) = ℓ (Circle.exp (t + Real.pi)) :=
    Complex.ext (by rw [hre, hre]) him
  have h2 : ((Circle.exp t : Circle) : ℂ) = ((Circle.exp (t + Real.pi) : Circle) : ℂ) := by
    rw [← h, ← h, heq]
  rw [Circle.coe_exp, Circle.coe_exp] at h2
  have h3 : Complex.exp (((t + Real.pi : ℝ) : ℂ) * Complex.I) = - Complex.exp ((t : ℂ) * Complex.I) := by
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]; ring
  rw [h3] at h2
  have h4 : Complex.exp ((t : ℂ) * Complex.I) = 0 := by linear_combination h2 / 2
  exact Complex.exp_ne_zero _ h4

/-- Continuous nonvanishing functions on a simply connected space have continuous logarithms. -/
theorem exists_log_of_simplyConnected {A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A]
    [LocallyPathConnectedSpace A] (Φ : A → ℂ) (hΦ : Continuous Φ) (h0 : ∀ z, Φ z ≠ 0) :
    ∃ L : A → ℂ, Continuous L ∧ ∀ z, Complex.exp (L z) = Φ z := by
  obtain ⟨a₀⟩ : Nonempty A := inferInstance
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (⟨Φ, hΦ⟩ : C(A, ℂ)) (a₀ := a₀) (e₀ := Complex.log (Φ a₀)) (Complex.exp_log (h0 a₀))
    (fun a => h0 a)
  exact ⟨F, F.continuous, fun z => congrFun hF z⟩

theorem exists_log_univ (Φ : ℂ → ℂ) (hΦ : Continuous Φ) (h0 : ∀ z, Φ z ≠ 0) :
    ∃ L : ℂ → ℂ, Continuous L ∧ ∀ z, Complex.exp (L z) = Φ z :=
  exists_log_of_simplyConnected Φ hΦ h0

theorem exists_log_real (Φ : ℝ → ℂ) (hΦ : Continuous Φ) (h0 : ∀ z, Φ z ≠ 0) :
    ∃ L : ℝ → ℂ, Continuous L ∧ ∀ z, Complex.exp (L z) = Φ z :=
  exists_log_of_simplyConnected Φ hΦ h0

/-- The frontier of a component of the complement of a closed set lies in the set. -/
theorem frontier_component_subset {K : Set ℂ} (hK : IsClosed K) (a : ℂ) :
    frontier (connectedComponentIn Kᶜ a) ⊆ K := by
  intro x hx
  by_contra hxK
  have hopen : IsOpen (connectedComponentIn Kᶜ x) := hK.isOpen_compl.connectedComponentIn
  have hxm : x ∈ connectedComponentIn Kᶜ x := mem_connectedComponentIn hxK
  have hcl : x ∈ closure (connectedComponentIn Kᶜ a) := hx.1
  obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.mp hcl _ hopen hxm
  have h1 : connectedComponentIn Kᶜ x = connectedComponentIn Kᶜ y := connectedComponentIn_eq hy1
  have h2 : connectedComponentIn Kᶜ a = connectedComponentIn Kᶜ y := connectedComponentIn_eq hy2
  have h3 : x ∈ connectedComponentIn Kᶜ a := by rw [h2, ← h1]; exact hxm
  have hoa : IsOpen (connectedComponentIn Kᶜ a) := hK.isOpen_compl.connectedComponentIn
  have : x ∈ interior (connectedComponentIn Kᶜ a) := by rw [hoa.interior_eq]; exact h3
  exact hx.2 this

theorem closure_component_subset {K : Set ℂ} (hK : IsClosed K) (a : ℂ) :
    closure (connectedComponentIn Kᶜ a) ⊆ connectedComponentIn Kᶜ a ∪ K := by
  intro x hx
  by_cases h : x ∈ connectedComponentIn Kᶜ a
  · exact Or.inl h
  · refine Or.inr (frontier_component_subset hK a ⟨hx, ?_⟩)
    intro h2
    exact h (interior_subset h2)

/-- E1: a point of a bounded open set `W` with frontier in `K` admits no factorisation
`z - a = g z * exp (ℓ z)` on `K` with `g` nonvanishing on `closure W`. -/
theorem no_log_of_bounded {K : Set ℂ} (hK : IsClosed K) {W : Set ℂ}
    (hWb : Bornology.IsBounded W) (hWf : frontier W ⊆ K) {a : ℂ} (ha : a ∈ W)
    (g : ℂ → ℂ) (hg : Continuous g) (hg0 : ∀ z ∈ closure W, g z ≠ 0)
    (ℓ : ℂ → ℂ) (hℓ : ContinuousOn ℓ K)
    (h : ∀ z ∈ K, z - a = g z * Complex.exp (ℓ z)) : False := by
  classical
  obtain ⟨L, hL⟩ := ContinuousMap.exists_restrict_eq hK
    (⟨fun z : K => ℓ z, continuousOn_iff_continuous_domRestrict.mp hℓ⟩ : C(K, ℂ))
  have hLK : ∀ z ∈ K, L z = ℓ z := fun z hz => by
    exact DFunLike.congr_fun hL ⟨z, hz⟩
  let Φ : ℂ → ℂ := fun z => if z ∈ closure W then g z * Complex.exp (L z) else z - a
  have hΦc : Continuous Φ := by
    refine Continuous.if ?_ (hg.mul (Complex.continuous_exp.comp L.continuous))
      (continuous_id.sub continuous_const)
    intro z hz
    have hz' : z ∈ K := hWf (frontier_closure_subset hz)
    rw [hLK z hz']; exact (h z hz').symm
  have hΦ0 : ∀ z, Φ z ≠ 0 := by
    intro z
    simp only [Φ]
    split_ifs with hz
    · exact mul_ne_zero (hg0 z hz) (Complex.exp_ne_zero _)
    · intro h0
      apply hz
      have : z = a := by linear_combination h0
      rw [this]; exact subset_closure ha
  obtain ⟨Λ, hΛc, hΛ⟩ := exists_log_univ Φ hΦc hΦ0
  obtain ⟨R, hR⟩ := hWb.closure.subset_closedBall a
  have hRpos : 0 ≤ R := by
    have : a ∈ closedBall a R := hR (subset_closure ha)
    simpa using this
  set R' : ℝ := R + 1 with hR'
  have hR'pos : 0 < R' := by linarith
  refine no_log_circle (fun u => Λ (a + R' * (u : ℂ)) - (Real.log R' : ℂ)) ?_ ?_
  · exact (hΛc.comp (continuous_const.add (continuous_const.mul continuous_subtype_val))).sub
      continuous_const
  · intro u
    have hnot : a + R' * (u : ℂ) ∉ closure W := by
      intro hmem
      have := hR hmem
      rw [mem_closedBall, dist_eq_norm] at this
      have h2 : ‖a + (R' : ℂ) * (u : ℂ) - a‖ = R' := by
        rw [add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hR'pos.le]
      rw [h2] at this
      linarith
    have hΦv : Φ (a + R' * (u : ℂ)) = R' * (u : ℂ) := by
      simp only [Φ]; rw [if_neg hnot]; ring
    rw [Complex.exp_sub, hΛ, hΦv, ← Complex.ofReal_exp, Real.exp_log hR'pos]
    have : (R' : ℂ) ≠ 0 := by exact_mod_cast hR'pos.ne'
    field_simp

theorem exists_log_ratio_near {K : Set ℂ} {y₁ y' : ℂ} {r : ℝ} (hr : ∀ z ∈ K, r ≤ ‖z - y₁‖)
    (hy : ‖y' - y₁‖ < r) :
    ∃ ν : ℂ → ℂ, ContinuousOn ν K ∧ ∀ z ∈ K, z - y' = (z - y₁) * Complex.exp (ν z) := by
  have hrpos : 0 < r := lt_of_le_of_lt (norm_nonneg _) hy
  have hne : ∀ z ∈ K, z - y₁ ≠ 0 := fun z hz h0 => by
    have := hr z hz; rw [h0, norm_zero] at this; linarith
  have hslit : ∀ z ∈ K, (z - y') / (z - y₁) ∈ Complex.slitPlane := by
    intro z hz
    have h1 : (z - y') / (z - y₁) = 1 + (-(y' - y₁) / (z - y₁)) := by
      field_simp [hne z hz]; ring
    rw [h1]
    apply Complex.mem_slitPlane_of_norm_lt_one
    rw [norm_div, norm_neg, div_lt_one (norm_pos_iff.mpr (hne z hz))]
    exact lt_of_lt_of_le hy (hr z hz)
  refine ⟨fun z => Complex.log ((z - y') / (z - y₁)), ?_, ?_⟩
  · apply ContinuousOn.clog
    · exact (continuousOn_id.sub continuousOn_const).div (continuousOn_id.sub continuousOn_const) hne
    · exact hslit
  · intro z hz
    have h0 : (z - y') / (z - y₁) ≠ 0 := Complex.slitPlane_ne_zero (hslit z hz)
    rw [Complex.exp_log h0]
    field_simp [hne z hz]

/-- Eilenberg, easy direction. -/
theorem exists_log_ratio_of_mem_component {K : Set ℂ} (hK : IsClosed K) {x y : ℂ} (hx : x ∉ K)
    (hy : y ∈ connectedComponentIn Kᶜ x) :
    ∃ ℓ : ℂ → ℂ, ContinuousOn ℓ K ∧ ∀ z ∈ K, z - x = (z - y) * Complex.exp (ℓ z) := by
  let P : ℂ → Prop := fun y' =>
    ∃ ℓ : ℂ → ℂ, ContinuousOn ℓ K ∧ ∀ z ∈ K, z - x = (z - y') * Complex.exp (ℓ z)
  have key : ∀ y₁ ∉ K, ∃ r > 0, ∀ y' ∈ ball y₁ r, y' ∉ K ∧ (P y₁ ↔ P y') := by
    intro y₁ hy₁
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hK.isOpen_compl y₁ hy₁
    refine ⟨r, hr, fun y' hy' => ⟨hball hy', ?_⟩⟩
    have hrK : ∀ z ∈ K, r ≤ ‖z - y₁‖ := by
      intro z hz
      by_contra hlt
      push Not at hlt
      exact hball (mem_ball.mpr (by rwa [dist_eq_norm])) hz
    obtain ⟨ν, hν, hν2⟩ := exists_log_ratio_near hrK (by rwa [mem_ball, dist_eq_norm] at hy')
    constructor
    · rintro ⟨ℓ, hℓ, hℓ2⟩
      refine ⟨fun z => ℓ z - ν z, hℓ.sub hν, fun z hz => ?_⟩
      rw [hℓ2 z hz, hν2 z hz, Complex.exp_sub]
      field_simp [Complex.exp_ne_zero]
    · rintro ⟨ℓ, hℓ, hℓ2⟩
      refine ⟨fun z => ℓ z + ν z, hℓ.add hν, fun z hz => ?_⟩
      rw [hℓ2 z hz, hν2 z hz, Complex.exp_add]
      ring
  have hu : IsOpen {y' | y' ∉ K ∧ P y'} := by
    rw [Metric.isOpen_iff]
    rintro y₁ ⟨hy₁, hP⟩
    obtain ⟨r, hr, h⟩ := key y₁ hy₁
    exact ⟨r, hr, fun y' hy' => ⟨(h y' hy').1, (h y' hy').2.mp hP⟩⟩
  have hv : IsOpen {y' | y' ∉ K ∧ ¬ P y'} := by
    rw [Metric.isOpen_iff]
    rintro y₁ ⟨hy₁, hP⟩
    obtain ⟨r, hr, h⟩ := key y₁ hy₁
    exact ⟨r, hr, fun y' hy' => ⟨(h y' hy').1, fun h' => hP ((h y' hy').2.mpr h')⟩⟩
  have hdisj : Disjoint {y' | y' ∉ K ∧ P y'} {y' | y' ∉ K ∧ ¬ P y'} := by
    rw [Set.disjoint_left]
    rintro z ⟨-, h1⟩ ⟨-, h2⟩
    exact h2 h1
  have hsub : connectedComponentIn Kᶜ x ⊆ {y' | y' ∉ K ∧ P y'} ∪ {y' | y' ∉ K ∧ ¬ P y'} := by
    intro z hz
    have hzK : z ∉ K := connectedComponentIn_subset _ _ hz
    by_cases hP : P z
    · exact Or.inl ⟨hzK, hP⟩
    · exact Or.inr ⟨hzK, hP⟩
  have hPx : P x := ⟨fun _ => 0, continuousOn_const, fun z _ => by simp⟩
  have := isPreconnected_connectedComponentIn.subset_left_of_subset_union hu hv hdisj hsub
    ⟨x, mem_connectedComponentIn hx, hx, hPx⟩
  exact (this hy).2

theorem isPreconnected_compl_closedBall {R : ℝ} (hR : 0 ≤ R) : IsPreconnected {z : ℂ | R < ‖z‖} := by
  have h1 : IsPreconnected ((Ioi R) ×ˢ (univ : Set ℝ)) :=
    isPreconnected_Ioi.prod isPreconnected_univ
  have h2 : {z : ℂ | R < ‖z‖} =
      (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) '' ((Ioi R) ×ˢ (univ : Set ℝ)) := by
    ext z
    constructor
    · intro hz
      exact ⟨(‖z‖, Complex.arg z), ⟨hz, mem_univ _⟩, Complex.norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨⟨r, t⟩, ⟨hr, -⟩, rfl⟩
      have hr' : R < r := hr
      have hr0 : 0 < r := lt_of_le_of_lt hR hr'
      show R < ‖(r : ℂ) * Complex.exp (t * Complex.I)‖
      rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
        Real.norm_of_nonneg hr0.le]
      exact hr'
  rw [h2]
  exact h1.image _ (by fun_prop)

theorem component_eq_of_unbounded {K : Set ℂ} (hK : IsCompact K) {x y : ℂ}
    (hxu : ¬ Bornology.IsBounded (connectedComponentIn Kᶜ x))
    (hyu : ¬ Bornology.IsBounded (connectedComponentIn Kᶜ y)) :
    connectedComponentIn Kᶜ x = connectedComponentIn Kᶜ y := by
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = max R₀ 0 := ⟨_, rfl⟩
  have hRnn : 0 ≤ R := by rw [hRdef]; exact le_max_right _ _
  have hR : K ⊆ closedBall 0 R := hR₀.trans (closedBall_subset_closedBall (by rw [hRdef]; exact le_max_left _ _))
  have hΩ : IsPreconnected {z : ℂ | R < ‖z‖} := isPreconnected_compl_closedBall hRnn
  have hΩK : {z : ℂ | R < ‖z‖} ⊆ Kᶜ := by
    intro z hz hzK
    have := hR hzK
    rw [mem_closedBall, dist_zero_right] at this
    exact absurd hz (not_lt.mpr this)
  have aux : ∀ w : ℂ, ¬ Bornology.IsBounded (connectedComponentIn Kᶜ w) →
      {z : ℂ | R < ‖z‖} ⊆ connectedComponentIn Kᶜ w := by
    intro w hw
    have : ∃ p ∈ connectedComponentIn Kᶜ w, R < ‖p‖ := by
      by_contra hcon
      push Not at hcon
      apply hw
      refine (Metric.isBounded_closedBall (x := (0:ℂ)) (r := R)).subset ?_
      intro p hp
      rw [mem_closedBall, dist_zero_right]
      exact hcon p hp
    obtain ⟨p, hp, hpR⟩ := this
    rw [connectedComponentIn_eq hp]
    exact hΩ.subset_connectedComponentIn hpR hΩK
  have hx' := aux x hxu
  have hy' := aux y hyu
  have hmem : ((R : ℂ) + (|R| + 1 : ℝ)) ∈ {z : ℂ | R < ‖z‖} := by
    show R < ‖((R : ℂ) + ((|R| + 1 : ℝ) : ℂ))‖
    have : ((R : ℂ) + ((|R| + 1 : ℝ) : ℂ)) = ((R + (|R| + 1) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs]
    have h1 : 0 ≤ R + (|R| + 1) := by linarith [neg_abs_le R, abs_nonneg R]
    rw [abs_of_nonneg h1]
    linarith [abs_nonneg R]
  rw [connectedComponentIn_eq (hx' hmem), connectedComponentIn_eq (hy' hmem)]

/-- Eilenberg, hard direction. -/
theorem mem_component_of_log_ratio {K : Set ℂ} (hK : IsCompact K) {x y : ℂ} (hx : x ∉ K)
    (hy : y ∉ K) (ℓ : ℂ → ℂ) (hℓ : ContinuousOn ℓ K)
    (h : ∀ z ∈ K, z - x = (z - y) * Complex.exp (ℓ z)) : y ∈ connectedComponentIn Kᶜ x := by
  by_contra hne
  have hxy : connectedComponentIn Kᶜ x ≠ connectedComponentIn Kᶜ y := by
    intro heq
    apply hne
    rw [heq]; exact mem_connectedComponentIn hy
  have hne' : x ∉ connectedComponentIn Kᶜ y := by
    intro hmem
    exact hxy (connectedComponentIn_eq hmem).symm
  have hbdd : Bornology.IsBounded (connectedComponentIn Kᶜ x) ∨
      Bornology.IsBounded (connectedComponentIn Kᶜ y) := by
    by_contra hcon
    push Not at hcon
    exact hxy (component_eq_of_unbounded hK hcon.1 hcon.2)
  rcases hbdd with hb | hb
  · refine no_log_of_bounded hK.isClosed hb (frontier_component_subset hK.isClosed x)
      (mem_connectedComponentIn hx) (fun z => z - y) (by fun_prop) ?_ ℓ hℓ h
    intro z hz h0
    have hzy : z = y := by linear_combination h0
    rcases closure_component_subset hK.isClosed x hz with h1 | h1
    · exact hne (hzy ▸ h1)
    · exact hy (hzy ▸ h1)
  · refine no_log_of_bounded hK.isClosed hb (frontier_component_subset hK.isClosed y)
      (mem_connectedComponentIn hy) (fun z => z - x) (by fun_prop) ?_ (fun z => - ℓ z) hℓ.neg ?_
    · intro z hz h0
      have hzx : z = x := by linear_combination h0
      rcases closure_component_subset hK.isClosed y hz with h1 | h1
      · exact hne' (hzx ▸ h1)
      · exact hx (hzx ▸ h1)
    · intro z hz
      rw [h z hz, Complex.exp_neg]
      field_simp [Complex.exp_ne_zero]

theorem const_of_int_valued {S : Set ℂ} (hS : IsPreconnected S) (f : ℂ → ℝ)
    (hf : ContinuousOn f S) (hint : ∀ z ∈ S, ∃ n : ℤ, f z = n) :
    ∀ z ∈ S, ∀ w ∈ S, f z = f w := by
  have key : ∀ z ∈ S, ∀ w ∈ S, ¬ f z < f w := by
    intro z hz w hw hlt
    have himg : IsPreconnected (f '' S) := hS.image f hf
    have hord := himg.ordConnected
    obtain ⟨m, hm⟩ := hint z hz
    obtain ⟨n, hn⟩ := hint w hw
    have hmn : m < n := by
      have : (m : ℝ) < n := by rw [← hm, ← hn]; exact hlt
      exact_mod_cast this
    have hmem : (m : ℝ) + 1 / 2 ∈ f '' S := by
      apply hord.out (mem_image_of_mem f hz) (mem_image_of_mem f hw)
      rw [hm, hn]
      have : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
      constructor <;> linarith
    obtain ⟨p, hp, hpv⟩ := hmem
    obtain ⟨k, hk⟩ := hint p hp
    rw [hk] at hpv
    have : (2 * (k - m) : ℝ) = 1 := by linarith
    have h2 : (2 * (k - m) : ℤ) = 1 := by exact_mod_cast this
    omega
  intro z hz w hw
  exact le_antisymm (not_lt.mp (key w hw z hz)) (not_lt.mp (key z hz w hw))

theorem janiszewski {K₁ K₂ : Set ℂ} (h₁ : IsCompact K₁) (h₂ : IsCompact K₂)
    (hc : IsConnected (K₁ ∩ K₂)) {x y : ℂ} (hx₁ : x ∉ K₁) (hx₂ : x ∉ K₂)
    (hy₁ : y ∈ connectedComponentIn K₁ᶜ x) (hy₂ : y ∈ connectedComponentIn K₂ᶜ x) :
    y ∈ connectedComponentIn (K₁ ∪ K₂)ᶜ x := by
  classical
  obtain ⟨ℓ₁, hℓ₁, e₁⟩ := exists_log_ratio_of_mem_component h₁.isClosed hx₁ hy₁
  obtain ⟨ℓ₂, hℓ₂, e₂⟩ := exists_log_ratio_of_mem_component h₂.isClosed hx₂ hy₂
  have hyK₁ : y ∉ K₁ := connectedComponentIn_subset _ _ hy₁
  have hyK₂ : y ∉ K₂ := connectedComponentIn_subset _ _ hy₂
  have hint : ∀ z ∈ K₁ ∩ K₂, ∃ n : ℤ, ℓ₁ z - ℓ₂ z = n * (2 * Real.pi * Complex.I) := by
    rintro z ⟨hz₁, hz₂⟩
    have hzy : z - y ≠ 0 := fun h0 => hyK₁ (by
      have : z = y := by linear_combination h0
      rwa [← this])
    have : Complex.exp (ℓ₁ z - ℓ₂ z) = 1 := by
      have h1 := e₁ z hz₁
      have h2 := e₂ z hz₂
      rw [h1] at h2
      have h3 : Complex.exp (ℓ₁ z) = Complex.exp (ℓ₂ z) := mul_left_cancel₀ hzy h2
      rw [Complex.exp_sub, h3, div_self (Complex.exp_ne_zero _)]
    exact Complex.exp_eq_one_iff.mp this
  let f : ℂ → ℝ := fun z => ((ℓ₁ z - ℓ₂ z) / (2 * Real.pi * Complex.I)).re
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero]
  have hf : ContinuousOn f (K₁ ∩ K₂) := by
    apply Complex.continuous_re.comp_continuousOn
    exact ((hℓ₁.mono inter_subset_left).sub (hℓ₂.mono inter_subset_right)).div_const _
  have hfint : ∀ z ∈ K₁ ∩ K₂, ∃ n : ℤ, f z = n := by
    intro z hz
    obtain ⟨n, hn⟩ := hint z hz
    refine ⟨n, ?_⟩
    simp only [f]
    rw [hn, mul_div_assoc, div_self h2pi, mul_one]
    simp
  obtain ⟨z₀, hz₀⟩ := hc.nonempty
  obtain ⟨n₀, hn₀⟩ := hint z₀ hz₀
  have hconst : ∀ z ∈ K₁ ∩ K₂, ℓ₁ z - ℓ₂ z = n₀ * (2 * Real.pi * Complex.I) := by
    intro z hz
    obtain ⟨n, hn⟩ := hint z hz
    have h1 : f z = f z₀ := const_of_int_valued hc.isPreconnected f hf hfint z hz z₀ hz₀
    have h2 : f z = n := by
      simp only [f]; rw [hn, mul_div_assoc, div_self h2pi, mul_one]; simp
    have h3 : f z₀ = n₀ := by
      simp only [f]; rw [hn₀, mul_div_assoc, div_self h2pi, mul_one]; simp
    have h4 : (n : ℝ) = n₀ := by rw [← h2, ← h3, h1]
    have h5 : n = n₀ := by exact_mod_cast h4
    rw [hn, h5]
  let ℓ : ℂ → ℂ := fun z => if z ∈ K₁ then ℓ₁ z else ℓ₂ z + n₀ * (2 * Real.pi * Complex.I)
  have hℓc₁ : ContinuousOn ℓ K₁ := hℓ₁.congr (fun z hz => by simp [ℓ, hz])
  have hℓc₂ : ContinuousOn ℓ K₂ := by
    have hadd : ContinuousOn (fun z => ℓ₂ z + n₀ * (2 * Real.pi * Complex.I)) K₂ :=
      hℓ₂.add continuousOn_const
    refine hadd.congr (fun z hz => ?_)
    by_cases hz₁ : z ∈ K₁
    · simp only [ℓ, hz₁, if_true]
      have := hconst z ⟨hz₁, hz⟩
      linear_combination this
    · simp [ℓ, hz₁]
  have hℓc : ContinuousOn ℓ (K₁ ∪ K₂) :=
    hℓc₁.union_of_isClosed hℓc₂ h₁.isClosed h₂.isClosed
  refine mem_component_of_log_ratio (h₁.union h₂) (fun hmem => ?_) (fun hmem => ?_) ℓ hℓc ?_
  · rcases hmem with h | h
    · exact hx₁ h
    · exact hx₂ h
  · rcases hmem with h | h
    · exact hyK₁ h
    · exact hyK₂ h
  · rintro z (hz | hz)
    · simp only [ℓ, hz, if_true]; exact e₁ z hz
    · by_cases hz₁ : z ∈ K₁
      · simp only [ℓ, hz₁, if_true]; exact e₁ z hz₁
      · simp only [ℓ, hz₁, if_false]
        rw [Complex.exp_add, e₂ z hz]
        have : Complex.exp (n₀ * (2 * Real.pi * Complex.I)) = 1 :=
          Complex.exp_eq_one_iff.mpr ⟨n₀, rfl⟩
        rw [this, mul_one]

end JS
namespace JS
open Complex Metric Set Filter Topology

theorem continuousOn_invFun_of_compact {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] {α : X → ℂ} (hα : Continuous α) (hinj : Function.Injective α) :
    ContinuousOn (Function.invFun α) (range α) := by
  rw [(hα.isClosedEmbedding hinj).isInducing.continuousOn_iff]
  refine continuousOn_id.congr ?_
  rintro z ⟨x, rfl⟩
  exact Function.invFun_eq ⟨x, rfl⟩

theorem exists_log_on_arc {a b : ℝ} (hab : a ≤ b) (α : ℝ → ℂ) (hα : Continuous α)
    (hinj : InjOn α (Icc a b)) (g : ℂ → ℂ) (hg : ContinuousOn g (α '' Icc a b))
    (hg0 : ∀ z ∈ α '' Icc a b, g z ≠ 0) :
    ∃ ℓ : ℂ → ℂ, ContinuousOn ℓ (α '' Icc a b) ∧
      ∀ z ∈ α '' Icc a b, Complex.exp (ℓ z) = g z := by
  have hmem : ∀ t : ℝ, α (projIcc a b hab t) ∈ α '' Icc a b :=
    fun t => ⟨_, (projIcc a b hab t).2, rfl⟩
  obtain ⟨L, hLc, hL⟩ := exists_log_real (fun t => g (α (projIcc a b hab t)))
    (hg.comp_continuous (hα.comp (continuous_subtype_val.comp continuous_projIcc)) hmem)
    (fun t => hg0 _ (hmem t))
  have : Nonempty (Icc a b) := ⟨⟨a, left_mem_Icc.mpr hab⟩⟩
  let β : Icc a b → ℂ := fun t => α t
  have hβc : Continuous β := hα.comp continuous_subtype_val
  have hβi : Function.Injective β := fun s t h => Subtype.ext (hinj s.2 t.2 h)
  have hrange : range β = α '' Icc a b := by
    ext z; constructor
    · rintro ⟨t, rfl⟩; exact ⟨t, t.2, rfl⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, ht⟩, rfl⟩
  have hinv := continuousOn_invFun_of_compact hβc hβi
  rw [hrange] at hinv
  refine ⟨fun z => L ((Function.invFun β z : Icc a b) : ℝ), ?_, ?_⟩
  · exact hLc.comp_continuousOn (continuous_subtype_val.comp_continuousOn hinv)
  · rintro z ⟨t, ht, rfl⟩
    have h1 : β (Function.invFun β (α t)) = α t := Function.invFun_eq ⟨⟨t, ht⟩, rfl⟩
    rw [hL]
    simp only [projIcc_val]
    exact congrArg g h1

theorem isPreconnected_compl_arc {a b : ℝ} (hab : a ≤ b) (α : ℝ → ℂ) (hα : Continuous α)
    (hinj : InjOn α (Icc a b)) : IsPreconnected (α '' Icc a b)ᶜ := by
  have hK : IsCompact (α '' Icc a b) := isCompact_Icc.image hα
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  refine ⟨connectedComponentIn (α '' Icc a b)ᶜ x, connectedComponentIn_subset _ _,
    mem_connectedComponentIn hx, ?_, isPreconnected_connectedComponentIn⟩
  have hne : ∀ z ∈ α '' Icc a b, z - y ≠ 0 := fun z hz h0 => hy (by
    have : z = y := by linear_combination h0
    rwa [← this])
  have hne' : ∀ z ∈ α '' Icc a b, z - x ≠ 0 := fun z hz h0 => hx (by
    have : z = x := by linear_combination h0
    rwa [← this])
  obtain ⟨ℓ, hℓ, hℓ2⟩ := exists_log_on_arc hab α hα hinj (fun z => (z - x) / (z - y))
    ((continuousOn_id.sub continuousOn_const).div (continuousOn_id.sub continuousOn_const) hne)
    (fun z hz => div_ne_zero (hne' z hz) (hne z hz))
  refine mem_component_of_log_ratio hK hx hy ℓ hℓ (fun z hz => ?_)
  rw [hℓ2 z hz]
  field_simp [hne z hz]

theorem continuousOn_of_subtype {s : Set ℂ} {f : ℂ → ℂ} (g : s → ℂ) (hg : Continuous g)
    (h : ∀ x : s, f x = g x) : ContinuousOn f s := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine hg.congr (fun x => ?_)
  exact (h x).symm

theorem exists_log_ratio_compl_path (α : unitInterval → ℂ) (hα : Continuous α) :
    ∃ lam : ℂ → ℂ, ContinuousOn lam (range α)ᶜ ∧
      ∀ z ∈ (range α)ᶜ, z - α 0 = (z - α 1) * Complex.exp (lam z) := by
  classical
  have hne : ∀ (t : unitInterval) (a : {z : ℂ // z ∈ (range α)ᶜ}), (a : ℂ) - α t ≠ 0 := by
    intro t a h0
    apply a.2
    refine ⟨t, ?_⟩
    linear_combination -h0
  let H : C(unitInterval × {z : ℂ // z ∈ (range α)ᶜ}, {w : ℂ // w ≠ 0}) :=
    ⟨fun p => ⟨((p.2 : ℂ) - α 0) / ((p.2 : ℂ) - α p.1), div_ne_zero (hne 0 p.2) (hne p.1 p.2)⟩, by
      refine Continuous.subtype_mk ?_ _
      exact ((continuous_subtype_val.comp continuous_snd).sub continuous_const).div
        ((continuous_subtype_val.comp continuous_snd).sub (hα.comp continuous_fst))
        (fun p => hne p.1 p.2)⟩
  let f0 : C({z : ℂ // z ∈ (range α)ᶜ}, ℂ) := ContinuousMap.const _ 0
  have H0 : ∀ a, H (0, a) =
      (fun z : ℂ => (⟨Complex.exp z, Complex.exp_ne_zero z⟩ : {w : ℂ // w ≠ 0})) (f0 a) := by
    intro a
    apply Subtype.ext
    simp [H, f0, div_self (hne 0 a)]
  let G := Complex.isCoveringMap_exp.liftHomotopy H f0 H0
  have hG : ∀ (t : unitInterval) (a : {z : ℂ // z ∈ (range α)ᶜ}),
      Complex.exp (G (t, a)) = ((a : ℂ) - α 0) / ((a : ℂ) - α t) := by
    intro t a
    have := congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts H f0 H0) (t, a)
    exact congrArg Subtype.val this
  refine ⟨fun z => if h : z ∈ (range α)ᶜ then G (1, ⟨z, h⟩) else 0, ?_, ?_⟩
  · refine continuousOn_of_subtype (fun a => G (1, a))
      (G.continuous.comp (continuous_const.prodMk continuous_id)) (fun a => ?_)
    simp only [dif_pos a.2]
  · intro z hz
    simp only [dif_pos hz]
    rw [hG 1 ⟨z, hz⟩]
    have := hne 1 ⟨z, hz⟩
    field_simp

section Jordan
variable {c : Circle → ℂ}

theorem jordan_not_preconnected (hc : Continuous c) (hinj : Function.Injective c) :
    ¬ IsPreconnected (range c)ᶜ := by
  intro hpre
  classical
  let α₁ : unitInterval → ℂ := fun s => c (Circle.exp (Real.pi * s))
  let α₂ : unitInterval → ℂ := fun s => c (Circle.exp (Real.pi + Real.pi * s))
  have hα₁ : Continuous α₁ := hc.comp (Circle.exp.continuous.comp
    (continuous_const.mul continuous_subtype_val))
  have hα₂ : Continuous α₂ := hc.comp (Circle.exp.continuous.comp
    (continuous_const.add (continuous_const.mul continuous_subtype_val)))
  obtain ⟨P, hPdef⟩ : ∃ P, P = c (Circle.exp 0) := ⟨_, rfl⟩
  obtain ⟨Q, hQdef⟩ : ∃ Q, Q = c (Circle.exp Real.pi) := ⟨_, rfl⟩
  have h10 : α₁ 0 = P := by simp [α₁, hPdef]
  have h11 : α₁ 1 = Q := by simp [α₁, hQdef]
  have h20 : α₂ 0 = Q := by simp [α₂, hQdef]
  have h21 : α₂ 1 = P := by
    simp only [α₂, hPdef]
    congr 1
    have : Real.pi + Real.pi * ((1 : unitInterval) : ℝ) = 0 + 2 * Real.pi := by
      simp; ring
    rw [this]
    exact Circle.periodic_exp 0
  have hPQ : P ≠ Q := by
    rw [hPdef, hQdef]
    intro h
    have h2 := hinj h
    rw [Circle.exp_eq_exp] at h2
    obtain ⟨m, hm⟩ := h2
    have hpi := Real.pi_pos
    have h3 : (0 : ℝ) = Real.pi * (1 + 2 * m) := by linarith
    have h4 : (1 + 2 * m : ℝ) = 0 := by
      rcases mul_eq_zero.mp h3.symm with h | h
      · exact absurd h hpi.ne'
      · exact h
    have h5 : (1 + 2 * m : ℤ) = 0 := by exact_mod_cast h4
    omega
  have hcover : range c ⊆ range α₁ ∪ range α₂ := by
    rintro z ⟨u, rfl⟩
    have hu := Circle.exp_arg u
    have harg1 := Complex.neg_pi_lt_arg (u : ℂ)
    have harg2 := Complex.arg_le_pi (u : ℂ)
    rcases le_or_gt 0 (u : ℂ).arg with h | h
    · left
      refine ⟨⟨(u : ℂ).arg / Real.pi, div_nonneg h Real.pi_pos.le,
        (div_le_one Real.pi_pos).mpr harg2⟩, ?_⟩
      simp only [α₁]
      rw [mul_div_cancel₀ _ Real.pi_pos.ne', hu]
    · right
      refine ⟨⟨((u : ℂ).arg + Real.pi) / Real.pi, div_nonneg (by linarith) Real.pi_pos.le,
        (div_le_one Real.pi_pos).mpr (by linarith)⟩, ?_⟩
      simp only [α₂]
      rw [mul_div_cancel₀ _ Real.pi_pos.ne']
      have : Real.pi + ((u : ℂ).arg + Real.pi) = (u : ℂ).arg + 2 * Real.pi := by ring
      rw [this, Circle.periodic_exp, hu]
  have hinter : range α₁ ∩ range α₂ ⊆ {P, Q} := by
    rintro z ⟨⟨s, rfl⟩, ⟨s', hs'⟩⟩
    simp only [α₁, α₂] at hs' ⊢
    have h2 := hinj hs'
    rw [Circle.exp_eq_exp] at h2
    obtain ⟨m, hm⟩ := h2
    have hpi := Real.pi_pos
    have hs0 := s.2.1
    have hs1 := s.2.2
    have hs'0 := s'.2.1
    have hs'1 := s'.2.2
    have h3 : Real.pi * ((1 : ℝ) + s' - s - 2 * m) = 0 := by linarith
    have h4 : ((1 : ℝ) + s' - s - 2 * m) = 0 := by
      rcases mul_eq_zero.mp h3 with h | h
      · exact absurd h hpi.ne'
      · exact h
    have hm1 : (-1 : ℝ) < 2 * m := by linarith
    have hm2 : (2 * m : ℝ) < 3 := by linarith
    have hm1' : (-1 : ℤ) < 2 * m := by exact_mod_cast hm1
    have hm2' : (2 * m : ℤ) < 3 := by exact_mod_cast hm2
    have hm01 : m = 0 ∨ m = 1 := by omega
    rcases hm01 with rfl | rfl
    · have hs' : (s' : ℝ) = 0 := by
        have : (1 : ℝ) + s' - s = 0 := by simpa using h4
        linarith
      have hs : (s : ℝ) = 1 := by
        have : (1 : ℝ) + s' - s = 0 := by simpa using h4
        linarith
      right
      show c (Circle.exp (Real.pi * (s : ℝ))) = Q
      rw [hs, hQdef, mul_one]
    · have hs : (s : ℝ) = 0 := by
        have : (1 : ℝ) + s' - s - 2 = 0 := by simpa using h4
        linarith
      left
      show c (Circle.exp (Real.pi * (s : ℝ))) = P
      rw [hs, hPdef, mul_zero]
  obtain ⟨lam₁, hlam₁, e₁⟩ := exists_log_ratio_compl_path α₁ hα₁
  obtain ⟨lam₂', hlam₂', e₂'⟩ := exists_log_ratio_compl_path α₂ hα₂
  rw [h10, h11] at e₁
  rw [h20, h21] at e₂'
  have hcl₁ : IsClosed (range α₁) := (isCompact_range hα₁).isClosed
  have hcl₂ : IsClosed (range α₂) := (isCompact_range hα₂).isClosed
  have e₂ : ∀ z ∈ (range α₂)ᶜ, z - P = (z - Q) * Complex.exp (- lam₂' z) := by
    intro z hz
    rw [e₂' z hz, Complex.exp_neg]
    field_simp [Complex.exp_ne_zero]
  have hsub₁ : (range c)ᶜ ⊆ (range α₁)ᶜ := by
    apply compl_subset_compl.mpr
    rintro z ⟨s, rfl⟩
    exact ⟨_, rfl⟩
  have hsub₂ : (range c)ᶜ ⊆ (range α₂)ᶜ := by
    apply compl_subset_compl.mpr
    rintro z ⟨s, rfl⟩
    exact ⟨_, rfl⟩
  have hQJ : Q ∈ range c := ⟨_, hQdef.symm⟩
  have hint : ∀ z ∈ (range c)ᶜ, ∃ n : ℤ, lam₁ z - (- lam₂' z) = n * (2 * Real.pi * Complex.I) := by
    intro z hz
    have hzQ : z - Q ≠ 0 := fun h0 => hz (by
      have : z = Q := by linear_combination h0
      rw [this]; exact hQJ)
    have h1 := e₁ z (hsub₁ hz)
    have h2 := e₂ z (hsub₂ hz)
    rw [h1] at h2
    have h3 : Complex.exp (lam₁ z) = Complex.exp (- lam₂' z) := mul_left_cancel₀ hzQ h2
    have : Complex.exp (lam₁ z - (- lam₂' z)) = 1 := by
      rw [Complex.exp_sub, h3, div_self (Complex.exp_ne_zero _)]
    exact Complex.exp_eq_one_iff.mp this
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero]
  let f : ℂ → ℝ := fun z => ((lam₁ z - (- lam₂' z)) / (2 * Real.pi * Complex.I)).re
  have hf : ContinuousOn f (range c)ᶜ := by
    apply Complex.continuous_re.comp_continuousOn
    exact ((hlam₁.mono hsub₁).sub (hlam₂'.mono hsub₂).neg).div_const _
  have hfv : ∀ z (n : ℤ), lam₁ z - (- lam₂' z) = n * (2 * Real.pi * Complex.I) → f z = n := by
    intro z n hn
    simp only [f]
    rw [hn, mul_div_assoc, div_self h2pi, mul_one]
    simp
  have hfint : ∀ z ∈ (range c)ᶜ, ∃ n : ℤ, f z = n := by
    intro z hz
    obtain ⟨n, hn⟩ := hint z hz
    exact ⟨n, hfv z n hn⟩
  have hJc : IsCompact (range c) := isCompact_range hc
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, z₀ ∈ (range c)ᶜ := by
    obtain ⟨R, hR⟩ := hJc.isBounded.subset_closedBall 0
    refine ⟨((|R| + 1 : ℝ) : ℂ), fun hmem => ?_⟩
    have := hR hmem
    rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)] at this
    linarith [le_abs_self R]
  obtain ⟨n₀, hn₀⟩ := hint z₀ hz₀
  have hconst : ∀ z ∈ (range c)ᶜ, lam₁ z - (- lam₂' z) = n₀ * (2 * Real.pi * Complex.I) := by
    intro z hz
    obtain ⟨n, hn⟩ := hint z hz
    have h1 : f z = f z₀ := const_of_int_valued hpre f hf hfint z hz z₀ hz₀
    have h4 : (n : ℝ) = n₀ := by rw [← hfv z n hn, ← hfv z₀ n₀ hn₀, h1]
    have h5 : n = n₀ := by exact_mod_cast h4
    rw [hn, h5]
  let lam : ℂ → ℂ := fun z =>
    if z ∈ (range α₁)ᶜ then lam₁ z else - lam₂' z + n₀ * (2 * Real.pi * Complex.I)
  have hlamc₁ : ContinuousOn lam (range α₁)ᶜ := hlam₁.congr (fun z hz => by simp only [lam, if_pos hz])
  have hlamc₂ : ContinuousOn lam (range α₂)ᶜ := by
    have hadd : ContinuousOn (fun z => - lam₂' z + n₀ * (2 * Real.pi * Complex.I)) (range α₂)ᶜ :=
      hlam₂'.neg.add continuousOn_const
    refine hadd.congr (fun z hz => ?_)
    by_cases hz₁ : z ∈ (range α₁)ᶜ
    · simp only [lam, if_pos hz₁]
      have hzJ : z ∈ (range c)ᶜ := by
        intro hmem
        rcases hcover hmem with h | h
        · exact hz₁ h
        · exact hz h
      have := hconst z hzJ
      linear_combination this
    · simp only [lam, if_neg hz₁]
  have hlamc : ContinuousOn lam ((range α₁)ᶜ ∪ (range α₂)ᶜ) :=
    hlamc₁.union_of_isOpen hlamc₂ hcl₁.isOpen_compl hcl₂.isOpen_compl
  have elam : ∀ z ∈ (range α₁)ᶜ ∪ (range α₂)ᶜ, z - P = (z - Q) * Complex.exp (lam z) := by
    intro z hz
    by_cases hz₁ : z ∈ (range α₁)ᶜ
    · simp only [lam, if_pos hz₁]; exact e₁ z hz₁
    · have hz₂ : z ∈ (range α₂)ᶜ := hz.resolve_left hz₁
      simp only [lam, if_neg hz₁]
      have : Complex.exp (n₀ * (2 * Real.pi * Complex.I)) = 1 :=
        Complex.exp_eq_one_iff.mpr ⟨n₀, rfl⟩
      rw [Complex.exp_add, this, mul_one]
      exact e₂ z hz₂
  have hPQ' : P - Q ≠ 0 := sub_ne_zero.mpr hPQ
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = ‖P - Q‖ / 2 := ⟨_, rfl⟩
  have hεpos : 0 < ε := by rw [hεdef]; exact half_pos (norm_pos_iff.mpr hPQ')
  have hzu : ∀ u : Circle, P + ε * (u : ℂ) ∈ (range α₁)ᶜ ∪ (range α₂)ᶜ := by
    intro u
    rw [← compl_inter]
    intro hmem
    rcases hinter hmem with h | h
    · have h0 : (ε : ℂ) * (u : ℂ) = 0 := by linear_combination h
      have h1 : ‖(ε : ℂ) * (u : ℂ)‖ = ε := by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hεpos.le]
      rw [h0, norm_zero] at h1
      linarith
    · have h0 : (ε : ℂ) * (u : ℂ) = Q - P := by
        have h' : P + ε * (u : ℂ) = Q := h
        linear_combination h'
      have h1 : ‖(ε : ℂ) * (u : ℂ)‖ = ε := by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hεpos.le]
      rw [h0, norm_sub_rev, hεdef] at h1
      have := norm_pos_iff.mpr hPQ'
      linarith
  have hslit : ∀ u : Circle, (P + ε * (u : ℂ) - Q) / (P - Q) ∈ Complex.slitPlane := by
    intro u
    have h1 : (P + ε * (u : ℂ) - Q) / (P - Q) = 1 + (ε * (u : ℂ)) / (P - Q) := by
      field_simp
      ring
    rw [h1]
    apply Complex.mem_slitPlane_of_norm_lt_one
    rw [norm_div, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hεpos.le, hεdef, div_lt_one (norm_pos_iff.mpr hPQ')]
    have := norm_pos_iff.mpr hPQ'
    linarith
  have hzc : Continuous fun u : Circle => P + ε * (u : ℂ) :=
    continuous_const.add (continuous_const.mul continuous_subtype_val)
  refine no_log_circle (fun u => Complex.log ((P + ε * (u : ℂ) - Q) / (P - Q)) +
    lam (P + ε * (u : ℂ)) + Complex.log (P - Q) - (Real.log ε : ℂ)) ?_ ?_
  · refine ((Continuous.clog ?_ hslit).add (hlamc.comp_continuous hzc hzu)).add
      continuous_const |>.sub continuous_const
    exact (hzc.sub continuous_const).div_const _
  · intro u
    have h1 := elam _ (hzu u)
    have h0 : (P + ε * (u : ℂ) - Q) / (P - Q) ≠ 0 := Complex.slitPlane_ne_zero (hslit u)
    rw [Complex.exp_sub, Complex.exp_add, Complex.exp_add, Complex.exp_log h0,
      Complex.exp_log hPQ', ← Complex.ofReal_exp, Real.exp_log hεpos]
    have hε0 : (ε : ℂ) ≠ 0 := by exact_mod_cast hεpos.ne'
    have h2 : (ε : ℂ) * (u : ℂ) = (P + ε * (u : ℂ) - Q) * Complex.exp (lam (P + ε * (u : ℂ))) := by
      rw [← h1]; ring
    field_simp
    linear_combination -h2

theorem exists_bounded_component (hc : Continuous c) (hinj : Function.Injective c) :
    ∃ a, a ∉ range c ∧ Bornology.IsBounded (connectedComponentIn (range c)ᶜ a) := by
  by_contra hcon
  push Not at hcon
  apply jordan_not_preconnected hc hinj
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  refine ⟨connectedComponentIn (range c)ᶜ x, connectedComponentIn_subset _ _,
    mem_connectedComponentIn hx, ?_, isPreconnected_connectedComponentIn⟩
  rw [component_eq_of_unbounded (isCompact_range hc) (hcon x hx) (hcon y hy)]
  exact mem_connectedComponentIn hy

end Jordan

end JS
namespace JS
open Complex Metric Set Filter Topology

theorem circle_cover (u v : Circle) {η : ℝ} (_hη : 0 < η) (hη' : η < Real.pi) :
    (∃ t ∈ Icc η (2 * Real.pi - η), v = u * Circle.exp t) ∨
      (∃ t ∈ Ioo (-η) η, v = u * Circle.exp t) := by
  have hw := Circle.exp_arg (u⁻¹ * v)
  have h1 := Complex.neg_pi_lt_arg ((u⁻¹ * v : Circle) : ℂ)
  have h2 := Complex.arg_le_pi ((u⁻¹ * v : Circle) : ℂ)
  obtain ⟨t, ht⟩ : ∃ t, t = ((u⁻¹ * v : Circle) : ℂ).arg := ⟨_, rfl⟩
  rw [← ht] at hw h1 h2
  have hv : v = u * Circle.exp t := by rw [hw, mul_inv_cancel_left]
  rcases lt_or_ge t η with h | h
  · rcases lt_or_ge (-η) t with h' | h'
    · exact Or.inr ⟨t, ⟨h', h⟩, hv⟩
    · refine Or.inl ⟨t + 2 * Real.pi, ⟨by linarith, by linarith⟩, ?_⟩
      rw [Circle.periodic_exp]; exact hv
  · exact Or.inl ⟨t, ⟨h, by linarith⟩, hv⟩

theorem circle_dist_le (u : Circle) (t : ℝ) : dist (u * Circle.exp t) u ≤ |t| := by
  show dist ((u * Circle.exp t : Circle) : ℂ) (u : ℂ) ≤ |t|
  rw [dist_eq_norm]
  have h1 : ((u * Circle.exp t : Circle) : ℂ) - (u : ℂ) =
      (u : ℂ) * (Complex.exp (Complex.I * t) - 1) := by
    rw [Circle.coe_mul, Circle.coe_exp, mul_comm (t : ℂ) Complex.I]; ring
  rw [h1, norm_mul, Circle.norm_coe, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

section Jordan2
variable {c : Circle → ℂ}

theorem arc_data (hc : Continuous c) (hinj : Function.Injective c) (u : Circle) {η : ℝ}
    (hη : 0 < η) (hη' : η < Real.pi) :
    Continuous (fun t : ℝ => c (u * Circle.exp t)) ∧
    InjOn (fun t : ℝ => c (u * Circle.exp t)) (Icc η (2 * Real.pi - η)) ∧
    c u ∉ (fun t : ℝ => c (u * Circle.exp t)) '' Icc η (2 * Real.pi - η) := by
  refine ⟨hc.comp (continuous_const.mul Circle.exp.continuous), ?_, ?_⟩
  · intro s hs t ht hst
    have h1 : u * Circle.exp s = u * Circle.exp t := hinj hst
    have h2 : Circle.exp s = Circle.exp t := mul_left_cancel h1
    exact Circle.exp_injOn_Icc (a := η) (b := 2 * Real.pi - η) (by linarith) hs ht h2
  · rintro ⟨t, ht, hteq⟩
    have h1 : u * Circle.exp t = u := hinj hteq
    have h2 : Circle.exp t = Circle.exp 0 := by
      rw [Circle.exp_zero]
      exact mul_left_cancel (a := u) (by rw [h1, mul_one])
    rw [Circle.exp_eq_exp] at h2
    obtain ⟨m, hm⟩ := h2
    have hpi := Real.pi_pos
    have h3 : (0 : ℝ) < m * (2 * Real.pi) := by linarith [ht.1]
    have h4 : (m : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by linarith [ht.2]
    have h5 : (0 : ℝ) < m := by
      by_contra hneg
      push Not at hneg
      have : (m : ℝ) * (2 * Real.pi) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg (by linarith)
      linarith
    have h6 : (m : ℝ) < 1 := by
      by_contra hneg
      push Not at hneg
      have : 1 * (2 * Real.pi) ≤ (m : ℝ) * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_right hneg (by linarith)
      linarith
    have h5' : (0 : ℤ) < m := by exact_mod_cast h5
    have h6' : m < (1 : ℤ) := by exact_mod_cast h6
    omega

theorem small_arc (hc : Continuous c) (u : Circle) {ε : ℝ} (hε : 0 < ε) :
    ∃ η, 0 < η ∧ η < Real.pi ∧ ∀ t ∈ Ioo (-η) η, dist (c (u * Circle.exp t)) (c u) < ε := by
  obtain ⟨δ, hδ, hδ2⟩ := Metric.continuous_iff.mp hc u ε hε
  refine ⟨min δ 1, lt_min hδ one_pos, lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_gt_three]), ?_⟩
  intro t ht
  apply hδ2
  refine lt_of_le_of_lt (circle_dist_le u t) ?_
  have : |t| < min δ 1 := abs_lt.mpr ⟨ht.1, ht.2⟩
  exact lt_of_lt_of_le this (min_le_left _ _)

theorem frontier_component_eq (hc : Continuous c) (hinj : Function.Injective c) {a : ℂ}
    (ha : a ∉ range c) : frontier (connectedComponentIn (range c)ᶜ a) = range c := by
  have hJ : IsClosed (range c) := (isCompact_range hc).isClosed
  refine Subset.antisymm (frontier_component_subset hJ a) ?_
  rintro z ⟨u, rfl⟩
  by_contra hnot
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isClosed_frontier.isOpen_compl (c u) hnot
  obtain ⟨η, hη, hη', hsmall⟩ := small_arc hc u hε
  obtain ⟨hαc, hαi, hαu⟩ := arc_data hc hinj u hη hη'
  have hfA : frontier (connectedComponentIn (range c)ᶜ a) ⊆
      (fun t : ℝ => c (u * Circle.exp t)) '' Icc η (2 * Real.pi - η) := by
    intro x hx
    obtain ⟨v, rfl⟩ := frontier_component_subset hJ a hx
    rcases circle_cover u v hη hη' with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · exact ⟨t, ht, rfl⟩
    · exfalso
      exact hball (mem_ball.mpr (hsmall t ht)) hx
  have hApre : IsPreconnected ((fun t : ℝ => c (u * Circle.exp t)) '' Icc η (2 * Real.pi - η))ᶜ :=
    isPreconnected_compl_arc (by linarith) _ hαc hαi
  have hWo : IsOpen (connectedComponentIn (range c)ᶜ a) := hJ.isOpen_compl.connectedComponentIn
  have hAJ : (fun t : ℝ => c (u * Circle.exp t)) '' Icc η (2 * Real.pi - η) ⊆ range c := by
    rintro _ ⟨t, -, rfl⟩; exact ⟨_, rfl⟩
  have hsub : ((fun t : ℝ => c (u * Circle.exp t)) '' Icc η (2 * Real.pi - η))ᶜ ⊆
      connectedComponentIn (range c)ᶜ a ∪ (closure (connectedComponentIn (range c)ᶜ a))ᶜ := by
    intro x hx
    by_cases hxW : x ∈ closure (connectedComponentIn (range c)ᶜ a)
    · left
      by_contra hxn
      exact hx (hfA ⟨hxW, fun h => hxn (interior_subset h)⟩)
    · exact Or.inr hxW
  have haW : a ∈ connectedComponentIn (range c)ᶜ a := mem_connectedComponentIn ha
  have hdisj : Disjoint (connectedComponentIn (range c)ᶜ a)
      (closure (connectedComponentIn (range c)ᶜ a))ᶜ := by
    rw [Set.disjoint_left]; intro x hx hx'; exact hx' (subset_closure hx)
  have key := hApre.subset_left_of_subset_union hWo isClosed_closure.isOpen_compl hdisj hsub
    ⟨a, fun h => ha (hAJ h), haW⟩
  apply hαu
  by_contra hcu
  exact connectedComponentIn_subset _ _ (key hcu) ⟨u, rfl⟩

theorem ulc (hc : Continuous c) (hinj : Function.Injective c) (u : Circle) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ x y : ℂ, x ∉ range c → y ∈ connectedComponentIn (range c)ᶜ x →
      dist x (c u) < η → dist y (c u) < η →
      ∃ E : Set ℂ, IsOpen E ∧ IsPreconnected E ∧ x ∈ E ∧ y ∈ E ∧
        E ⊆ connectedComponentIn (range c)ᶜ x ∧ E ⊆ ball (c u) ε := by
  have hJ : IsCompact (range c) := isCompact_range hc
  obtain ⟨η₁, hη₁, hη₁', hsmall⟩ := small_arc hc u hε
  obtain ⟨hαc, hαi, hαu⟩ := arc_data hc hinj u hη₁ hη₁'
  obtain ⟨A, hA⟩ : ∃ A, A = (fun t : ℝ => c (u * Circle.exp t)) '' Icc η₁ (2 * Real.pi - η₁) :=
    ⟨_, rfl⟩
  rw [← hA] at hαu
  have hAc : IsCompact A := by rw [hA]; exact isCompact_Icc.image hαc
  have hAne : A.Nonempty := by
    rw [hA]; exact ⟨_, ⟨η₁, ⟨le_refl _, by linarith⟩, rfl⟩⟩
  have hd : 0 < infDist (c u) A := (hAc.isClosed.notMem_iff_infDist_pos hAne).mp hαu
  refine ⟨min ε (infDist (c u) A), lt_min hε hd, ?_⟩
  intro x y hx hy hxd hyd
  have hAJ : A ⊆ range c := by rw [hA]; rintro _ ⟨t, -, rfl⟩; exact ⟨_, rfl⟩
  have hK₁c : IsCompact (sphere (c u) ε ∪ A) := (isCompact_sphere _ _).union hAc
  have hinter : (sphere (c u) ε ∪ A) ∩ range c = A := by
    ext z; constructor
    · rintro ⟨hz | hz, hzJ⟩
      · obtain ⟨v, rfl⟩ := hzJ
        rcases circle_cover u v hη₁ hη₁' with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
        · rw [hA]; exact ⟨t, ht, rfl⟩
        · exfalso
          have := hsmall t ht
          rw [mem_sphere] at hz
          linarith
      · exact hz
    · intro hz; exact ⟨Or.inr hz, hAJ hz⟩
  have hAconn : IsConnected A := by
    rw [hA]; exact (isConnected_Icc (by linarith)).image _ hαc.continuousOn
  have hball_sub : ball (c u) (min ε (infDist (c u) A)) ⊆ (sphere (c u) ε ∪ A)ᶜ := by
    intro z hz hzK
    rw [mem_ball] at hz
    rcases hzK with h | h
    · rw [mem_sphere] at h
      have := min_le_left ε (infDist (c u) A)
      linarith
    · have h1 : infDist (c u) A ≤ dist (c u) z := infDist_le_dist_of_mem h
      have := min_le_right ε (infDist (c u) A)
      rw [dist_comm] at h1
      linarith
  have hxb : x ∈ ball (c u) (min ε (infDist (c u) A)) := mem_ball.mpr hxd
  have hyb : y ∈ ball (c u) (min ε (infDist (c u) A)) := mem_ball.mpr hyd
  have hx₁ : x ∉ sphere (c u) ε ∪ A := hball_sub hxb
  have hy₁ : y ∈ connectedComponentIn (sphere (c u) ε ∪ A)ᶜ x :=
    (convex_ball _ _).isPreconnected.subset_connectedComponentIn hxb hball_sub hyb
  have hJ' := janiszewski hK₁c hJ (by rw [hinter]; exact hAconn) hx₁ hx hy₁ hy
  have hxE : x ∈ connectedComponentIn (sphere (c u) ε ∪ A ∪ range c)ᶜ x :=
    mem_connectedComponentIn (by
      rintro (h | h)
      · exact hx₁ h
      · exact hx h)
  have hEpre : IsPreconnected (connectedComponentIn (sphere (c u) ε ∪ A ∪ range c)ᶜ x) :=
    isPreconnected_connectedComponentIn
  have hEsub : connectedComponentIn (sphere (c u) ε ∪ A ∪ range c)ᶜ x ⊆
      (sphere (c u) ε ∪ A ∪ range c)ᶜ := connectedComponentIn_subset _ _
  refine ⟨_, (hK₁c.union hJ).isClosed.isOpen_compl.connectedComponentIn, hEpre, hxE, hJ', ?_, ?_⟩
  · exact hEpre.subset_connectedComponentIn hxE (fun z hz hzJ => hEsub hz (Or.inr hzJ))
  · have hsub : connectedComponentIn (sphere (c u) ε ∪ A ∪ range c)ᶜ x ⊆
        ball (c u) ε ∪ (closedBall (c u) ε)ᶜ := by
      intro z hz
      rcases lt_trichotomy (dist z (c u)) ε with h | h | h
      · exact Or.inl (mem_ball.mpr h)
      · exact absurd (Or.inl (Or.inl (mem_sphere.mpr h))) (hEsub hz)
      · exact Or.inr (fun hmem => absurd (mem_closedBall.mp hmem) (not_le.mpr h))
    have hdisj : Disjoint (ball (c u) ε) (closedBall (c u) ε)ᶜ := by
      rw [Set.disjoint_left]; intro z hz hz'; exact hz' (ball_subset_closedBall hz)
    exact hEpre.subset_left_of_subset_union isOpen_ball isClosed_closedBall.isOpen_compl hdisj hsub
      ⟨x, hxE, mem_ball.mpr (lt_of_lt_of_le hxd (min_le_left _ _))⟩

end Jordan2

end JS
namespace JS
open Complex Metric Set Filter Topology

theorem lipschitz_aux {U : Set ℂ} {g : ℂ → ℂ} {z : ℂ} {r : ℝ} (hr : 0 < r) (hball : ball z r ⊆ U)
    (hg : DifferentiableOn ℂ g U) (hb : ∀ w ∈ U, ‖g w‖ ≤ 1) {y : ℂ} (hy : y ∈ ball z r) :
    dist (g y) (g z) ≤ 2 / r * dist y z := by
  apply Complex.dist_le_div_mul_dist_of_mapsTo_ball (hg.mono hball) ?_ hy
  intro w hw
  rw [mem_closedBall, dist_eq_norm]
  calc ‖g w - g z‖ ≤ ‖g w‖ + ‖g z‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add (hb w (hball hw)) (hb z (hball (mem_ball_self hr)))
    _ = 2 := by norm_num

theorem montel {U : Set ℂ} (hU : IsOpen U) (F : ℕ → ℂ → ℂ) (hF : ∀ n, DifferentiableOn ℂ (F n) U)
    (hb : ∀ n, ∀ z ∈ U, ‖F n z‖ ≤ 1) :
    ∃ (φ : ℕ → ℕ) (f : ℂ → ℂ), StrictMono φ ∧
      TendstoLocallyUniformlyOn (fun n => F (φ n)) f atTop U := by
  rcases U.eq_empty_or_nonempty with rfl | hne
  · exact ⟨id, fun _ => 0, strictMono_id, fun u _ x hx => absurd hx (notMem_empty x)⟩
  have : Nonempty U := hne.to_subtype
  let q : ℕ → U := TopologicalSpace.denseSeq U
  have hq : DenseRange q := TopologicalSpace.denseRange_denseSeq U
  have hcomp : IsCompact (Set.pi univ (fun _ : ℕ => closedBall (0:ℂ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_closedBall _ _)
  obtain ⟨lim, -, φ, hφ, hlim⟩ := hcomp.tendsto_subseq (x := fun n => fun k => F n (q k))
    (fun n k _ => by simpa using hb n (q k) (q k).2)
  have hlimk : ∀ k, Tendsto (fun n => F (φ n) (q k)) atTop (𝓝 (lim k)) :=
    fun k => (tendsto_pi_nhds.mp hlim) k
  have hsmall : ∀ {ε r d : ℝ}, 0 < ε → 0 < r → d < min r (ε * r / 8) → 2 / r * d < ε / 4 := by
    intro ε r d hε hr hd
    have h1 : d < ε * r / 8 := lt_of_lt_of_le hd (min_le_right _ _)
    calc 2 / r * d < 2 / r * (ε * r / 8) := mul_lt_mul_of_pos_left h1 (by positivity)
      _ = ε / 4 := by field_simp; ring
  have hcauchy : ∀ z ∈ U, CauchySeq (fun n => F (φ n) z) := by
    intro z hz
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z hz
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hδ : 0 < min r (ε * r / 8) := lt_min hr (by positivity)
    obtain ⟨k, hk⟩ : ∃ k, dist ((q k : U) : ℂ) z < min r (ε * r / 8) := by
      have hopen : IsOpen {w : U | dist (w : ℂ) z < min r (ε * r / 8)} :=
        isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const
      obtain ⟨k, hk⟩ := hq.exists_mem_open hopen ⟨⟨z, hz⟩, by simpa using hδ⟩
      exact ⟨k, hk⟩
    have hkr : ((q k : U) : ℂ) ∈ ball z r := mem_ball.mpr (lt_of_lt_of_le hk (min_le_left _ _))
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hlimk k).cauchySeq (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h1 := lipschitz_aux hr hball (hF (φ m)) (hb (φ m)) hkr
    have h2 := lipschitz_aux hr hball (hF (φ n)) (hb (φ n)) hkr
    have h3 := hN m hm n hn
    have h4 := hsmall hε hr hk
    calc dist (F (φ m) z) (F (φ n) z) ≤ dist (F (φ m) z) (F (φ m) (q k))
          + dist (F (φ m) (q k)) (F (φ n) (q k)) + dist (F (φ n) (q k)) (F (φ n) z) :=
          dist_triangle4 _ _ _ _
      _ < ε := by
          rw [dist_comm (F (φ m) z)]
          linarith
  choose! f hf using fun z (hz : z ∈ U) => cauchySeq_tendsto_of_complete (hcauchy z hz)
  refine ⟨φ, f, hφ, ?_⟩
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
  have hδ : 0 < min r (ε * r / 8) := lt_min hr (by positivity)
  refine ⟨ball x (min r (ε * r / 8)), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hδ), ?_⟩
  have hx' := hf x hx
  filter_upwards [Metric.tendsto_nhds.mp hx' (ε / 2) (half_pos hε)] with n hn
  intro y hy
  have hyr : y ∈ ball x r := ball_subset_ball (min_le_left _ _) hy
  have hyU : y ∈ U := hball hyr
  have h1 := lipschitz_aux hr hball (hF (φ n)) (hb (φ n)) hyr
  have h2 : dist (f y) (f x) ≤ 2 / r * dist y x := by
    refine le_of_tendsto ((hf y hyU).dist (hf x hx)) (Eventually.of_forall fun m => ?_)
    exact lipschitz_aux hr hball (hF (φ m)) (hb (φ m)) hyr
  have h4 := hsmall hε hr (mem_ball.mp hy)
  calc dist (f y) (F (φ n) y) ≤ dist (f y) (f x) + dist (f x) (F (φ n) x)
        + dist (F (φ n) x) (F (φ n) y) := dist_triangle4 _ _ _ _
    _ < ε := by
        rw [dist_comm (f x) (F (φ n) x), dist_comm (F (φ n) x) (F (φ n) y)]
        linarith

theorem hurwitz_aux {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U) {F : ℕ → ℂ → ℂ}
    {f : ℂ → ℂ} (hF : ∀ n, DifferentiableOn ℂ (F n) U)
    (hlim : TendstoLocallyUniformlyOn F f atTop U)
    {b : ℂ} (hb : b ∈ U) (hfb : f b = 0) (hnz : ∃ z ∈ U, f z ≠ 0) {r : ℝ} (hr : 0 < r) :
    ∃ N, ∀ n ≥ N, ∃ z ∈ ball b r ∩ U, F n z = 0 := by
  have hfd : DifferentiableOn ℂ f U := hlim.differentiableOn (Eventually.of_forall hF) hU
  have hfa : AnalyticOnNhd ℂ f U := hfd.analyticOnNhd hU
  have hiso : ∀ᶠ z in 𝓝[≠] b, f z ≠ 0 := by
    rcases (hfa b hb).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      obtain ⟨z, hz, hfz⟩ := hnz
      exact hfz (hfa.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc hb h hz)
    · exact h
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hiso
  obtain ⟨ρ₀, hρ₀, hiso⟩ := hiso
  obtain ⟨rU, hrU, hballU⟩ := Metric.isOpen_iff.mp hU b hb
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = min (min r ρ₀) rU / 2 := ⟨_, rfl⟩
  have hρpos : 0 < ρ := by rw [hρdef]; exact half_pos (lt_min (lt_min hr hρ₀) hrU)
  have hρr : ρ < r := by
    rw [hρdef]; linarith [min_le_left (min r ρ₀) rU, min_le_left r ρ₀, lt_min (lt_min hr hρ₀) hrU]
  have hρρ₀ : ρ < ρ₀ := by
    rw [hρdef]; linarith [min_le_left (min r ρ₀) rU, min_le_right r ρ₀, lt_min (lt_min hr hρ₀) hrU]
  have hρU : ρ < rU := by
    rw [hρdef]; linarith [min_le_right (min r ρ₀) rU, lt_min (lt_min hr hρ₀) hrU]
  have hcbU : closedBall b ρ ⊆ U := (closedBall_subset_ball hρU).trans hballU
  have hsphU : sphere b ρ ⊆ U := sphere_subset_closedBall.trans hcbU
  have hsph_ne : ∀ z ∈ sphere b ρ, f z ≠ 0 := by
    intro z hz
    apply hiso
    · rw [mem_sphere] at hz; rw [hz]; exact hρρ₀
    · intro hzb
      rw [mem_sphere, hzb, dist_self] at hz
      linarith
  have hsph_c : IsCompact (sphere b ρ) := isCompact_sphere _ _
  have hsph_n : (sphere b ρ).Nonempty := NormedSpace.sphere_nonempty.mpr hρpos.le
  obtain ⟨z₁, hz₁, hmin⟩ := hsph_c.exists_isMinOn hsph_n
    (continuous_norm.comp_continuousOn (hfd.continuousOn.mono hsphU))
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = ‖f z₁‖ := ⟨_, rfl⟩
  have hmpos : 0 < m := by rw [hmdef]; exact norm_pos_iff.mpr (hsph_ne z₁ hz₁)
  have hmle : ∀ z ∈ sphere b ρ, m ≤ ‖f z‖ := fun z hz => by rw [hmdef]; exact hmin hz
  have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hlim _ hsphU hsph_c
  rw [Metric.tendstoUniformlyOn_iff] at hunif
  have hb' := Metric.tendsto_nhds.mp (hlim.tendsto_at hb) (m / 2) (half_pos hmpos)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hunif (m / 2) (half_pos hmpos)).and hb')
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hn1, hn2⟩ := hN n hn
  by_contra hcon
  push Not at hcon
  have hFne : ∀ z ∈ closedBall b ρ, F n z ≠ 0 := fun z hz =>
    hcon z ⟨lt_of_le_of_lt (mem_closedBall.mp hz) hρr, hcbU hz⟩
  have hd : DiffContOnCl ℂ (fun z => (F n z)⁻¹) (ball b ρ) := by
    apply DifferentiableOn.diffContOnCl_ball (U := closedBall b ρ) ?_ (le_refl _)
    exact ((hF n).mono hcbU).inv hFne
  have hbound : ∀ z ∈ frontier (ball b ρ), ‖(F n z)⁻¹‖ ≤ 2 / m := by
    intro z hz
    rw [frontier_ball b hρpos.ne'] at hz
    have h1 := hn1 z hz
    have h2 := hmle z hz
    rw [dist_eq_norm] at h1
    have h3 : m / 2 ≤ ‖F n z‖ := by
      have := norm_sub_norm_le (f z) (F n z)
      linarith
    rw [norm_inv]
    rw [inv_le_comm₀ (lt_of_lt_of_le (half_pos hmpos) h3) (by positivity)]
    rw [inv_div]
    exact h3
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd hbound
    (subset_closure (mem_ball_self hρpos))
  rw [dist_eq_norm, hfb, sub_zero] at hn2
  have hFb : F n b ≠ 0 := hFne b (mem_closedBall_self hρpos.le)
  rw [norm_inv, inv_le_comm₀ (norm_pos_iff.mpr hFb) (by positivity), inv_div] at hmax
  linarith

end JS
namespace JS
open Complex Metric Set Filter Topology

theorem exists_boundary_cluster {U : Set ℂ} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    {f : ℂ → ℂ} (hfc : ContinuousOn f U) {p : ℂ} (hp : p ∈ closure (f '' U)) (hpn : p ∉ f '' U)
    {V : Set ℂ} (hV : IsOpen V) (hpV : p ∈ V) :
    ∃ z ∈ frontier U, z ∈ closure (U ∩ f ⁻¹' V) := by
  have hne : (comap f (𝓝 p) ⊓ 𝓟 U).NeBot := by
    rw [Filter.inf_principal_neBot_iff]
    intro s hs
    obtain ⟨t, ht, hts⟩ := hs
    obtain ⟨y, hyt, x, hx, rfl⟩ := mem_closure_iff_nhds.mp hp t ht
    exact ⟨x, hts hyt, hx⟩
  obtain ⟨z, hzcl, hzc⟩ := hUb.isCompact_closure.exists_clusterPt
    (f := comap f (𝓝 p) ⊓ 𝓟 U) (inf_le_right.trans (principal_mono.mpr subset_closure))
  have hzU : z ∉ U := by
    intro hz
    have : (𝓝 z ⊓ (comap f (𝓝 p) ⊓ 𝓟 U)).NeBot := hzc.neBot
    have h1 : Tendsto f (𝓝 z ⊓ (comap f (𝓝 p) ⊓ 𝓟 U)) (𝓝 (f z)) :=
      (hfc.continuousAt (hUo.mem_nhds hz)).tendsto.mono_left inf_le_left
    have h2 : Tendsto f (𝓝 z ⊓ (comap f (𝓝 p) ⊓ 𝓟 U)) (𝓝 p) :=
      tendsto_comap.mono_left (inf_le_right.trans inf_le_left)
    have h3 := tendsto_nhds_unique h1 h2
    exact hpn ⟨z, hz, h3⟩
  refine ⟨z, ⟨hzcl, by rwa [hUo.interior_eq]⟩, ?_⟩
  rw [mem_closure_iff_clusterPt]
  refine hzc.mono (le_principal_iff.mpr ?_)
  exact inter_mem (mem_inf_of_right (mem_principal_self U))
    (mem_inf_of_left (preimage_mem_comap (hV.mem_nhds hpV)))

theorem sep_aux {U : Set ℂ} (hUo : IsOpen U) {f : ℂ → ℂ} (hfinj : InjOn f U)
    (hopen : ∀ s ⊆ U, IsOpen s → IsOpen (f '' s)) {z' : ℂ} (hz' : z' ∈ U) {z : ℂ} (hz : z ∉ U) :
    ∃ N ∈ 𝓝 z, ∃ N' ∈ 𝓝 (f z'), ∀ x ∈ U ∩ N, f x ∉ N' := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUo z' hz'
  have hcb : closedBall z' (r / 2) ⊆ U := (closedBall_subset_ball (by linarith)).trans hball
  refine ⟨(closedBall z' (r / 2))ᶜ, isClosed_closedBall.isOpen_compl.mem_nhds (fun h => hz (hcb h)),
    f '' ball z' (r / 2), ?_, ?_⟩
  · exact (hopen _ (ball_subset_closedBall.trans hcb) isOpen_ball).mem_nhds
      ⟨z', mem_ball_self (by linarith), rfl⟩
  · rintro x ⟨hxU, hxN⟩ ⟨y, hy, hyx⟩
    have : y = x := hfinj (hcb (ball_subset_closedBall hy)) hxU hyx
    exact hxN (this ▸ ball_subset_closedBall hy)

/-- the complementary component of the curve containing `a` -/
abbrev comp (c : Circle → ℂ) (a : ℂ) : Set ℂ := connectedComponentIn (range c)ᶜ a

section Holes
variable {c : Circle → ℂ}

theorem no_holes_aux (hc : Continuous c) (hinj : Function.Injective c) {a : ℂ}
    (ha : a ∉ range c) (hbd : Bornology.IsBounded (comp c a))
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (comp c a)) (hfinj : InjOn f (comp c a))
    (hfm : MapsTo f (comp c a) (ball 0 1)) {X₁ X₂ : Set ℂ} (hX₁ : IsCompact X₁)
    (hX₂ : IsCompact X₂) (hdisj : Disjoint X₁ X₂)
    (hunion : X₁ ∪ X₂ = closedBall 0 1 \ f '' comp c a) (hsph : sphere 0 1 ⊆ X₂)
    (hne₁ : X₁.Nonempty) : False := by
  have hJc : IsCompact (range c) := isCompact_range hc
  have hJ : IsClosed (range c) := hJc.isClosed
  have hUo : IsOpen (comp c a) := hJ.isOpen_compl.connectedComponentIn
  have hUc : IsPreconnected (comp c a) := isPreconnected_connectedComponentIn
  have haU : a ∈ comp c a := mem_connectedComponentIn ha
  have hfr : frontier (comp c a) = range c := frontier_component_eq hc hinj ha
  have hUJ : ∀ z ∈ comp c a, z ∉ range c := fun z hz => connectedComponentIn_subset _ _ hz
  have hfc : ContinuousOn f (comp c a) := hf.continuousOn
  have hopen : ∀ s ⊆ comp c a, IsOpen s → IsOpen (f '' s) := by
    rcases (hf.analyticOnNhd hUo).is_constant_or_isOpen hUc with ⟨w, hw⟩ | h
    · exfalso
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUo a haU
      have h1 : a + (r / 2 : ℝ) ∈ comp c a := by
        apply hball
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith)]
        linarith
      have h2 := hfinj h1 haU (by rw [hw _ h1, hw _ haU])
      have h3 : ((r / 2 : ℝ) : ℂ) = 0 := by linear_combination h2
      have h4 : (r / 2 : ℝ) = 0 := by exact_mod_cast h3
      linarith
    · exact h
  have hfUo : IsOpen (f '' comp c a) := hopen _ Subset.rfl hUo
  have hX₁sub : X₁ ⊆ closedBall 0 1 \ f '' comp c a := hunion ▸ subset_union_left
  have hX₂sub : X₂ ⊆ closedBall 0 1 \ f '' comp c a := hunion ▸ subset_union_right
  have hne₂ : X₂.Nonempty := ⟨1, hsph (by simp)⟩
  have hX₁ball : X₁ ⊆ ball 0 1 := by
    intro ζ hζ
    have h1 := (hX₁sub hζ).1
    rw [mem_closedBall, dist_zero_right] at h1
    rw [mem_ball, dist_zero_right]
    rcases h1.lt_or_eq with h | h
    · exact h
    · exfalso
      exact Set.disjoint_left.mp hdisj hζ (hsph (by rw [mem_sphere, dist_zero_right]; exact h))
  have hcover : ∀ ζ ∈ closedBall (0:ℂ) 1, ζ ∉ X₁ → ζ ∉ X₂ → ζ ∈ f '' comp c a := by
    intro ζ hζ h1 h2
    by_contra h3
    have : ζ ∈ X₁ ∪ X₂ := by rw [hunion]; exact ⟨hζ, h3⟩
    rcases this with h | h
    · exact h1 h
    · exact h2 h
  obtain ⟨O₁, hO₁def⟩ : ∃ O₁, O₁ = comp c a ∩ f ⁻¹' {ζ | infDist ζ X₁ < infDist ζ X₂} := ⟨_, rfl⟩
  obtain ⟨O₂, hO₂def⟩ : ∃ O₂, O₂ = comp c a ∩ f ⁻¹' {ζ | infDist ζ X₂ < infDist ζ X₁} := ⟨_, rfl⟩
  have hV₁ : IsOpen {ζ : ℂ | infDist ζ X₁ < infDist ζ X₂} :=
    isOpen_lt (continuous_infDist_pt _) (continuous_infDist_pt _)
  have hV₂ : IsOpen {ζ : ℂ | infDist ζ X₂ < infDist ζ X₁} :=
    isOpen_lt (continuous_infDist_pt _) (continuous_infDist_pt _)
  have hO₁o : IsOpen O₁ := by rw [hO₁def]; exact hfc.isOpen_inter_preimage hUo hV₁
  have hO₂o : IsOpen O₂ := by rw [hO₂def]; exact hfc.isOpen_inter_preimage hUo hV₂
  have hOdisj : Disjoint O₁ O₂ := by
    rw [Set.disjoint_left, hO₁def, hO₂def]
    rintro z ⟨-, h1⟩ ⟨-, h2⟩
    have h1' : infDist (f z) X₁ < infDist (f z) X₂ := h1
    have h2' : infDist (f z) X₂ < infDist (f z) X₁ := h2
    linarith
  obtain ⟨M, hMdef⟩ : ∃ M, M = {z | z ∈ comp c a ∧ infDist (f z) X₁ = infDist (f z) X₂} := ⟨_, rfl⟩
  have hMU : M ⊆ comp c a := by rw [hMdef]; exact fun z hz => hz.1
  have hMcl : ∀ z ∈ range c, z ∉ closure M := by
    intro z hzJ hzM
    have hne : (map f (𝓝[M] z)).NeBot := by
      have : (𝓝[M] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hzM
      exact Filter.map_neBot
    have hle : map f (𝓝[M] z) ≤ 𝓟 (closedBall (0:ℂ) 1) := by
      rw [le_principal_iff, mem_map]
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact ball_subset_closedBall (hfm (hMU hx))
    obtain ⟨ζ, hζcb, hζc⟩ := (isCompact_closedBall (0:ℂ) 1).exists_clusterPt hle
    have hζeq : infDist ζ X₁ = infDist ζ X₂ := by
      have hcl : IsClosed {ζ : ℂ | infDist ζ X₁ = infDist ζ X₂} :=
        isClosed_eq (continuous_infDist_pt _) (continuous_infDist_pt _)
      have hmem : ζ ∈ closure {ζ : ℂ | infDist ζ X₁ = infDist ζ X₂} := by
        rw [mem_closure_iff_clusterPt]
        refine hζc.mono ?_
        rw [le_principal_iff, mem_map]
        filter_upwards [self_mem_nhdsWithin] with x hx
        rw [hMdef] at hx
        exact hx.2
      rwa [hcl.closure_eq] at hmem
    have hζ₁ : ζ ∉ X₁ := by
      intro h
      have h0 : infDist ζ X₁ = 0 := (hX₁.isClosed.mem_iff_infDist_zero hne₁).mp h
      have h0' : infDist ζ X₂ = 0 := by rw [← hζeq, h0]
      exact Set.disjoint_left.mp hdisj h ((hX₂.isClosed.mem_iff_infDist_zero hne₂).mpr h0')
    have hζ₂ : ζ ∉ X₂ := by
      intro h
      have h0 : infDist ζ X₂ = 0 := (hX₂.isClosed.mem_iff_infDist_zero hne₂).mp h
      have h0' : infDist ζ X₁ = 0 := by rw [hζeq, h0]
      exact Set.disjoint_left.mp hdisj ((hX₁.isClosed.mem_iff_infDist_zero hne₁).mpr h0') h
    obtain ⟨z', hz'U, rfl⟩ := hcover ζ hζcb hζ₁ hζ₂
    obtain ⟨N, hN, N', hN', hNN'⟩ := sep_aux hUo hfinj hopen hz'U (fun h => hUJ z h hzJ)
    have hmem : f '' (M ∩ N) ∈ map f (𝓝[M] z) := by
      rw [mem_map]
      filter_upwards [inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hN)] with x hx
      exact ⟨x, hx, rfl⟩
    obtain ⟨y, hyN', x, ⟨hxM, hxN⟩, rfl⟩ := Filter.inf_neBot_iff.mp hζc.neBot hN' hmem
    exact hNN' x ⟨hMU hxM, hxN⟩ hyN'
  have hm : ∃ m > 0, ∀ x ∈ comp c a, ∀ z ∈ range c, dist x z < m → x ∈ O₁ ∪ O₂ := by
    have hMcl' : Disjoint (closure M) (range c) := by
      rw [Set.disjoint_left]; exact fun z hz hzJ => hMcl z hzJ hz
    obtain ⟨m, hm, hm2⟩ := Metric.exists_pos_forall_lt_edist hJc isClosed_closure hMcl'.symm
    refine ⟨m.toReal, ?_, ?_⟩
    · exact NNReal.coe_pos.mpr hm
    · intro x hx z hz hxz
      by_contra hxO
      have hxM : x ∈ M := by
        rw [hMdef]
        refine ⟨hx, ?_⟩
        by_contra hne
        apply hxO
        rcases lt_or_gt_of_ne hne with h | h
        · left; rw [hO₁def]; exact ⟨hx, h⟩
        · right; rw [hO₂def]; exact ⟨hx, h⟩
      have := hm2 z hz x (subset_closure hxM)
      rw [edist_dist, dist_comm] at this
      have h2 : ENNReal.ofReal (dist x z) < ENNReal.ofReal m.toReal := by
        exact (ENNReal.ofReal_lt_ofReal_iff (NNReal.coe_pos.mpr hm)).mpr hxz
      rw [ENNReal.ofReal_coe_nnreal] at h2
      exact absurd this (not_lt.mpr h2.le)
  obtain ⟨m, hmpos, hm⟩ := hm
  have hcov : range c ⊆ closure O₁ ∪ closure O₂ := by
    intro z hz
    rw [← closure_union, Metric.mem_closure_iff]
    intro ε hε
    have hzcl : z ∈ closure (comp c a) := by
      have : z ∈ frontier (comp c a) := by rw [hfr]; exact hz
      exact this.1
    obtain ⟨x, hx, hxz⟩ := Metric.mem_closure_iff.mp hzcl (min ε m) (lt_min hε hmpos)
    refine ⟨x, hm x hx z hz ?_, lt_of_lt_of_le hxz (min_le_left _ _)⟩
    rw [dist_comm]; exact lt_of_lt_of_le hxz (min_le_right _ _)
  have hO₁U : O₁ ⊆ comp c a := by rw [hO₁def]; exact inter_subset_left
  have hO₂U : O₂ ⊆ comp c a := by rw [hO₂def]; exact inter_subset_left
  have hinter : range c ∩ (closure O₁ ∩ closure O₂) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨⟨u, rfl⟩, hz₁, hz₂⟩
    obtain ⟨η, hη, hulc⟩ := ulc hc hinj u hmpos
    obtain ⟨x, hx, hxz⟩ := Metric.mem_closure_iff.mp hz₁ η hη
    obtain ⟨y, hy, hyz⟩ := Metric.mem_closure_iff.mp hz₂ η hη
    have hxU := hO₁U hx
    have hyU := hO₂U hy
    have hcomp : connectedComponentIn (range c)ᶜ x = comp c a := (connectedComponentIn_eq hxU).symm
    obtain ⟨E, -, hEpre, hxE, hyE, hEsub, hEball⟩ := hulc x y (hUJ x hxU) (by rw [hcomp]; exact hyU)
      (by rw [dist_comm]; exact hxz) (by rw [dist_comm]; exact hyz)
    rw [hcomp] at hEsub
    have hEO : E ⊆ O₁ ∪ O₂ := fun e he => hm e (hEsub he) (c u) ⟨u, rfl⟩ (mem_ball.mp (hEball he))
    rcases hEpre.subset_or_subset hO₁o hO₂o hOdisj hEO with h | h
    · exact Set.disjoint_left.mp hOdisj (h hyE) hy
    · exact Set.disjoint_left.mp hOdisj hx (h hxE)
  have hfaU : f a ∈ f '' comp c a := ⟨a, haU, rfl⟩
  have hfUball : f '' comp c a ⊆ ball 0 1 := by rintro _ ⟨z, hz, rfl⟩; exact hfm hz
  have hp₂ : ∃ p ∈ X₂, p ∈ closure (f '' comp c a) := by
    by_contra hcon
    push Not at hcon
    have hTeq : f '' comp c a ∪ X₁ = ball 0 1 ∩ X₂ᶜ := by
      ext ζ; constructor
      · rintro (h | h)
        · exact ⟨hfUball h, fun h2 => (hX₂sub h2).2 h⟩
        · exact ⟨hX₁ball h, fun h2 => Set.disjoint_left.mp hdisj h h2⟩
      · rintro ⟨h1, h2⟩
        by_cases h3 : ζ ∈ X₁
        · exact Or.inr h3
        · exact Or.inl (hcover ζ (ball_subset_closedBall h1) h3 h2)
    have hTo : IsOpen (f '' comp c a ∪ X₁) := by
      rw [hTeq]; exact isOpen_ball.inter hX₂.isClosed.isOpen_compl
    have hTc : IsClosed (f '' comp c a ∪ X₁) := by
      rw [← closure_subset_iff_isClosed, closure_union, hX₁.isClosed.closure_eq]
      apply union_subset _ subset_union_right
      intro ζ hζ
      have hζcb : ζ ∈ closedBall (0:ℂ) 1 :=
        closure_minimal (hfUball.trans ball_subset_closedBall) isClosed_closedBall hζ
      by_cases h3 : ζ ∈ X₁
      · exact Or.inr h3
      · exact Or.inl (hcover ζ hζcb h3 (fun h2 => hcon ζ h2 hζ))
    rcases isClopen_iff.mp ⟨hTc, hTo⟩ with h | h
    · have : f a ∈ f '' comp c a ∪ X₁ := Or.inl hfaU
      rw [h] at this
      exact this
    · have : (2 : ℂ) ∈ f '' comp c a ∪ X₁ := by rw [h]; exact mem_univ _
      rw [hTeq] at this
      have h2 := this.1
      rw [mem_ball, dist_zero_right] at h2
      norm_num at h2
  have hp₁ : ∃ p ∈ X₁, p ∈ closure (f '' comp c a) := by
    by_contra hcon
    push Not at hcon
    have hX₁o : IsOpen X₁ := by
      rw [isOpen_iff_mem_nhds]
      intro p hp
      have h1 : (closure (f '' comp c a))ᶜ ∈ 𝓝 p := isClosed_closure.isOpen_compl.mem_nhds (hcon p hp)
      have h2 : X₂ᶜ ∈ 𝓝 p := hX₂.isClosed.isOpen_compl.mem_nhds
        (fun h => Set.disjoint_left.mp hdisj hp h)
      have h3 : ball (0:ℂ) 1 ∈ 𝓝 p := isOpen_ball.mem_nhds (hX₁ball hp)
      filter_upwards [h1, h2, h3] with ζ hζ1 hζ2 hζ3
      by_contra hζ
      exact hζ1 (subset_closure (hcover ζ (ball_subset_closedBall hζ3) hζ hζ2))
    rcases isClopen_iff.mp ⟨hX₁.isClosed, hX₁o⟩ with h | h
    · rw [h] at hne₁; exact Set.not_nonempty_empty hne₁
    · have : (2 : ℂ) ∈ X₁ := by rw [h]; exact mem_univ _
      have h2 := hX₁ball this
      rw [mem_ball, dist_zero_right] at h2
      norm_num at h2
  obtain ⟨p₁, hp₁X, hp₁c⟩ := hp₁
  obtain ⟨p₂, hp₂X, hp₂c⟩ := hp₂
  have hpV₁ : p₁ ∈ {ζ : ℂ | infDist ζ X₁ < infDist ζ X₂} := by
    show infDist p₁ X₁ < infDist p₁ X₂
    rw [(hX₁.isClosed.mem_iff_infDist_zero hne₁).mp hp₁X]
    exact (hX₂.isClosed.notMem_iff_infDist_pos hne₂).mp
      (fun h => Set.disjoint_left.mp hdisj hp₁X h)
  have hpV₂ : p₂ ∈ {ζ : ℂ | infDist ζ X₂ < infDist ζ X₁} := by
    show infDist p₂ X₂ < infDist p₂ X₁
    rw [(hX₂.isClosed.mem_iff_infDist_zero hne₂).mp hp₂X]
    exact (hX₁.isClosed.notMem_iff_infDist_pos hne₁).mp
      (fun h => Set.disjoint_left.mp hdisj h hp₂X)
  obtain ⟨z₁, hz₁f, hz₁c⟩ := exists_boundary_cluster hUo hbd hfc hp₁c (hX₁sub hp₁X).2 hV₁ hpV₁
  obtain ⟨z₂, hz₂f, hz₂c⟩ := exists_boundary_cluster hUo hbd hfc hp₂c (hX₂sub hp₂X).2 hV₂ hpV₂
  rw [hfr] at hz₁f hz₂f
  rw [← hO₁def] at hz₁c
  rw [← hO₂def] at hz₂c
  have hpre : IsPreconnected (range c) := (isConnected_range hc).isPreconnected
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hpre _ _ isClosed_closure isClosed_closure
    hcov hinter with h | h
  · have : z₂ ∈ range c ∩ (closure O₁ ∩ closure O₂) := ⟨hz₂f, h hz₂f, hz₂c⟩
    rw [hinter] at this; exact this
  · have : z₁ ∈ range c ∩ (closure O₁ ∩ closure O₂) := ⟨hz₁f, hz₁c, h hz₁f⟩
    rw [hinter] at this; exact this

end Holes

end JS
namespace JS
open Complex Metric Set Filter Topology

theorem log_diff_eq {K : Set ℂ} (hK : IsPreconnected K) {g ℓ ℓ' : ℂ → ℂ}
    (hℓ : ContinuousOn ℓ K) (hℓ' : ContinuousOn ℓ' K)
    (h : ∀ z ∈ K, Complex.exp (ℓ z) = g z) (h' : ∀ z ∈ K, Complex.exp (ℓ' z) = g z)
    {x y : ℂ} (hx : x ∈ K) (hy : y ∈ K) : ℓ x - ℓ y = ℓ' x - ℓ' y := by
  have hint : ∀ z ∈ K, ∃ n : ℤ, ℓ z - ℓ' z = n * (2 * Real.pi * Complex.I) := by
    intro z hz
    have : Complex.exp (ℓ z - ℓ' z) = 1 := by
      rw [Complex.exp_sub, h z hz, h' z hz, div_self]
      rw [← h z hz]; exact Complex.exp_ne_zero _
    exact Complex.exp_eq_one_iff.mp this
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero]
  let F : ℂ → ℝ := fun z => ((ℓ z - ℓ' z) / (2 * Real.pi * Complex.I)).re
  have hF : ContinuousOn F K := by
    apply Complex.continuous_re.comp_continuousOn
    exact (hℓ.sub hℓ').div_const _
  have hFv : ∀ z (n : ℤ), ℓ z - ℓ' z = n * (2 * Real.pi * Complex.I) → F z = n := by
    intro z n hn
    simp only [F]
    rw [hn, mul_div_assoc, div_self h2pi, mul_one]
    simp
  have hFint : ∀ z ∈ K, ∃ n : ℤ, F z = n := by
    intro z hz
    obtain ⟨n, hn⟩ := hint z hz
    exact ⟨n, hFv z n hn⟩
  obtain ⟨n, hn⟩ := hint x hx
  obtain ⟨m, hm⟩ := hint y hy
  have h1 : F x = F y := const_of_int_valued hK F hF hFint x hx y hy
  have h4 : (n : ℝ) = m := by rw [← hFv x n hn, ← hFv y m hm, h1]
  have h5 : n = m := by exact_mod_cast h4
  rw [h5] at hn
  linear_combination hn - hm

theorem exists_log_of_forall_compact {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (g : ℂ → ℂ)
    (h : ∀ K ⊆ U, IsCompact K →
      ∃ ℓ : ℂ → ℂ, ContinuousOn ℓ K ∧ ∀ z ∈ K, Complex.exp (ℓ z) = g z) :
    ∃ L : ℂ → ℂ, ContinuousOn L U ∧ ∀ z ∈ U, Complex.exp (L z) = g z := by
  have hpc : IsPathConnected U := (hU.isConnected_iff_isPathConnected).mp ⟨⟨z₀, hz₀⟩, hUc⟩
  have hK : ∀ z ∈ U, ∃ K : Set ℂ, K ⊆ U ∧ IsCompact K ∧ IsPreconnected K ∧ z₀ ∈ K ∧ z ∈ K := by
    intro z hz
    obtain ⟨γ, hγ⟩ := hpc.joinedIn z₀ hz₀ z hz
    exact ⟨range γ, by rintro _ ⟨t, rfl⟩; exact hγ t, isCompact_range γ.continuous,
      (isConnected_range γ.continuous).isPreconnected, ⟨0, γ.source⟩, ⟨1, γ.target⟩⟩
  choose! Kf hKU hKc hKp hK0 hKz using hK
  choose! ℓf hℓc hℓe using fun z (hz : z ∈ U) => h (Kf z) (hKU z hz) (hKc z hz)
  have hg0 : g z₀ ≠ 0 := by
    rw [← hℓe z₀ hz₀ z₀ (hK0 z₀ hz₀)]; exact Complex.exp_ne_zero _
  refine ⟨fun z => ℓf z z - ℓf z z₀ + Complex.log (g z₀), ?_, ?_⟩
  · intro z hz
    apply ContinuousAt.continuousWithinAt
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z hz
    have hr2 : (0:ℝ) < r / 2 := by linarith
    have hcb : closedBall z (r / 2) ⊆ U := (closedBall_subset_ball (by linarith)).trans hball
    have hK'U : Kf z ∪ closedBall z (r / 2) ⊆ U := union_subset (hKU z hz) hcb
    have hK'c : IsCompact (Kf z ∪ closedBall z (r / 2)) :=
      (hKc z hz).union (isCompact_closedBall _ _)
    have hK'p : IsPreconnected (Kf z ∪ closedBall z (r / 2)) :=
      IsPreconnected.union z (hKz z hz) (mem_closedBall_self hr2.le) (hKp z hz)
        (convex_closedBall _ _).isPreconnected
    obtain ⟨ℓ', hℓ'c, hℓ'e⟩ := h _ hK'U hK'c
    have hz₀K' : z₀ ∈ Kf z ∪ closedBall z (r / 2) := Or.inl (hK0 z hz)
    have heq : ∀ y ∈ ball z (r / 2), ℓf y y - ℓf y z₀ + Complex.log (g z₀) =
        ℓ' y - ℓ' z₀ + Complex.log (g z₀) := by
      intro y hy
      have hyU : y ∈ U := hcb (ball_subset_closedBall hy)
      have hyK' : y ∈ Kf z ∪ closedBall z (r / 2) := Or.inr (ball_subset_closedBall hy)
      have hK''U : Kf y ∪ (Kf z ∪ closedBall z (r / 2)) ⊆ U := union_subset (hKU y hyU) hK'U
      have hK''c := (hKc y hyU).union hK'c
      obtain ⟨ℓ'', hℓ''c, hℓ''e⟩ := h _ hK''U hK''c
      have e1 := log_diff_eq (hKp y hyU) (hℓc y hyU) (hℓ''c.mono subset_union_left)
        (hℓe y hyU) (fun w hw => hℓ''e w (Or.inl hw)) (hKz y hyU) (hK0 y hyU)
      have e2 := log_diff_eq hK'p hℓ'c (hℓ''c.mono subset_union_right) hℓ'e
        (fun w hw => hℓ''e w (Or.inr hw)) hyK' hz₀K'
      rw [e1, e2]
    have hcont : ContinuousAt (fun y => ℓ' y - ℓ' z₀ + Complex.log (g z₀)) z := by
      have : ContinuousAt ℓ' z :=
        (hℓ'c.mono subset_union_right).continuousAt (closedBall_mem_nhds z hr2)
      exact (this.sub continuousAt_const).add continuousAt_const
    refine hcont.congr ?_
    filter_upwards [ball_mem_nhds z hr2] with y hy
    exact (heq y hy).symm
  · intro z hz
    rw [Complex.exp_add, Complex.exp_sub, hℓe z hz z (hKz z hz), hℓe z hz z₀ (hK0 z hz),
      Complex.exp_log hg0]
    field_simp

section Holes2
variable {c : Circle → ℂ}

theorem image_open_of_injOn {U : Set ℂ} (hUo : IsOpen U) (hUc : IsPreconnected U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hfinj : InjOn f U) :
    ∀ s ⊆ U, IsOpen s → IsOpen (f '' s) := by
  intro s hs hso
  rcases U.eq_empty_or_nonempty with rfl | ⟨a, haU⟩
  · rw [subset_empty_iff.mp hs, image_empty]; exact isOpen_empty
  rcases (hf.analyticOnNhd hUo).is_constant_or_isOpen hUc with ⟨w, hw⟩ | h
  · exfalso
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUo a haU
    have h1 : a + (r / 2 : ℝ) ∈ U := by
      apply hball
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
      linarith
    have h2 := hfinj h1 haU (by rw [hw _ h1, hw _ haU])
    have h3 : ((r / 2 : ℝ) : ℂ) = 0 := by linear_combination h2
    have h4 : (r / 2 : ℝ) = 0 := by exact_mod_cast h3
    linarith
  · exact h s hs hso

theorem exists_preconnected_to_sphere (hc : Continuous c) (hinj : Function.Injective c) {a : ℂ}
    (ha : a ∉ range c) (hbd : Bornology.IsBounded (comp c a))
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (comp c a)) (hfinj : InjOn f (comp c a))
    (hfm : MapsTo f (comp c a) (ball 0 1)) {w : ℂ} (hw : w ∈ ball (0:ℂ) 1)
    (hwU : w ∉ f '' comp c a) :
    ∃ C : Set ℂ, IsPreconnected C ∧ w ∈ C ∧ C ⊆ (f '' comp c a)ᶜ ∧ ∃ ζ ∈ C, 1 ≤ ‖ζ‖ := by
  by_contra hno
  have hJ : IsClosed (range c) := (isCompact_range hc).isClosed
  have hUo : IsOpen (comp c a) := hJ.isOpen_compl.connectedComponentIn
  have hUc : IsPreconnected (comp c a) := isPreconnected_connectedComponentIn
  have hfUo : IsOpen (f '' comp c a) := image_open_of_injOn hUo hUc hf hfinj _ Subset.rfl hUo
  have hXc : IsCompact (closedBall (0:ℂ) 1 \ f '' comp c a) :=
    (isCompact_closedBall 0 1).diff hfUo
  have : CompactSpace (closedBall (0:ℂ) 1 \ f '' comp c a : Set ℂ) :=
    isCompact_iff_compactSpace.mp hXc
  let x₀ : (closedBall (0:ℂ) 1 \ f '' comp c a : Set ℂ) := ⟨w, ball_subset_closedBall hw, hwU⟩
  let S : Set (closedBall (0:ℂ) 1 \ f '' comp c a : Set ℂ) := {x | ‖(x : ℂ)‖ = 1}
  have hS : IsClosed S :=
    isClosed_eq (continuous_norm.comp continuous_subtype_val) continuous_const
  have hCS : S ∩ connectedComponent x₀ = ∅ := by
    by_contra hne
    obtain ⟨x, hxS, hxC⟩ := Set.nonempty_iff_ne_empty.mpr hne
    apply hno
    refine ⟨Subtype.val '' connectedComponent x₀,
      isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn,
      ⟨x₀, mem_connectedComponent, rfl⟩, ?_, x, ⟨x, hxC, rfl⟩, le_of_eq hxS.symm⟩
    rintro _ ⟨y, -, rfl⟩
    exact y.2.2
  rw [connectedComponent_eq_iInter_isClopen] at hCS
  obtain ⟨u, hu⟩ := hS.isCompact.elim_finite_subfamily_closed _ (fun i => i.2.1.1) hCS
  have hTclopen : IsClopen (⋂ i ∈ u, (i : Set (closedBall (0:ℂ) 1 \ f '' comp c a : Set ℂ))) :=
    isClopen_biInter_finset (fun i _ => i.2.1)
  have hx₀T : x₀ ∈ ⋂ i ∈ u, (i : Set (closedBall (0:ℂ) 1 \ f '' comp c a : Set ℂ)) := by
    simp only [mem_iInter]
    exact fun i _ => i.2.2
  refine no_holes_aux hc hinj ha hbd hf hfinj hfm
    (X₁ := Subtype.val '' (⋂ i ∈ u, (i : Set (closedBall (0:ℂ) 1 \ f '' comp c a : Set ℂ))))
    (X₂ := Subtype.val '' (⋂ i ∈ u, (i : Set (closedBall (0:ℂ) 1 \ f '' comp c a : Set ℂ)))ᶜ)
    ?_ ?_ ?_ ?_ ?_ ⟨w, x₀, hx₀T, rfl⟩
  · exact hTclopen.1.isCompact.image continuous_subtype_val
  · exact hTclopen.2.isClosed_compl.isCompact.image continuous_subtype_val
  · exact (Set.disjoint_image_iff Subtype.val_injective).mpr disjoint_compl_right
  · rw [← image_union, union_compl_self, image_univ, Subtype.range_coe]
  · intro ζ hζ
    have hζn : ‖ζ‖ = 1 := by rwa [mem_sphere, dist_zero_right] at hζ
    have hζX : ζ ∈ closedBall (0:ℂ) 1 \ f '' comp c a := by
      refine ⟨sphere_subset_closedBall hζ, ?_⟩
      rintro ⟨z, hz, rfl⟩
      have := hfm hz
      rw [mem_ball, dist_zero_right] at this
      linarith
    refine ⟨⟨ζ, hζX⟩, ?_, rfl⟩
    intro hT
    have hmem : (⟨ζ, hζX⟩ : (closedBall (0:ℂ) 1 \ f '' comp c a : Set ℂ)) ∈
        S ∩ ⋂ i ∈ u, (i : Set (closedBall (0:ℂ) 1 \ f '' comp c a : Set ℂ)) := ⟨hζn, hT⟩
    rw [hu] at hmem
    exact hmem

theorem exists_log_sub_compact (hc : Continuous c) (hinj : Function.Injective c) {a : ℂ}
    (ha : a ∉ range c) (hbd : Bornology.IsBounded (comp c a))
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (comp c a)) (hfinj : InjOn f (comp c a))
    (hfm : MapsTo f (comp c a) (ball 0 1)) {w : ℂ} (hw : w ∈ ball (0:ℂ) 1)
    (hwU : w ∉ f '' comp c a) {K : Set ℂ} (hKU : K ⊆ comp c a) (hK : IsCompact K) :
    ∃ ℓ : ℂ → ℂ, ContinuousOn ℓ K ∧ ∀ z ∈ K, Complex.exp (ℓ z) = f z - w := by
  obtain ⟨C, hCpre, hwC, hCsub, ζ, hζC, hζ1⟩ :=
    exists_preconnected_to_sphere hc hinj ha hbd hf hfinj hfm hw hwU
  have hfK : ContinuousOn f K := hf.continuousOn.mono hKU
  have hK' : IsCompact (f '' K) := hK.image_of_continuousOn hfK
  have hK'ball : ∀ ξ ∈ f '' K, ‖ξ‖ < 1 := by
    rintro _ ⟨z, hz, rfl⟩
    have := hfm (hKU hz)
    rwa [mem_ball, dist_zero_right] at this
  obtain ⟨R, hR0, hR1, hRK⟩ : ∃ R : ℝ, 0 ≤ R ∧ R < 1 ∧ ∀ ξ ∈ f '' K, ‖ξ‖ ≤ R := by
    rcases (f '' K).eq_empty_or_nonempty with h | h
    · exact ⟨0, le_refl _, one_pos, by rw [h]; simp⟩
    · obtain ⟨ξ₀, hξ₀, hmax⟩ := hK'.exists_isMaxOn h continuous_norm.continuousOn
      exact ⟨‖ξ₀‖, norm_nonneg _, hK'ball ξ₀ hξ₀, fun ξ hξ => hmax hξ⟩
  have hΩ : IsPreconnected {z : ℂ | R < ‖z‖} := isPreconnected_compl_closedBall hR0
  have hD : IsPreconnected (C ∪ {z : ℂ | R < ‖z‖}) :=
    IsPreconnected.union ζ hζC (show R < ‖ζ‖ by linarith) hCpre hΩ
  have hDsub : C ∪ {z : ℂ | R < ‖z‖} ⊆ (f '' K)ᶜ := by
    rintro ξ (h | h) hξ
    · exact hCsub h (image_mono hKU hξ)
    · have h' : R < ‖ξ‖ := h
      linarith [hRK ξ hξ]
  have hwK' : w ∉ f '' K := fun h => hwU (image_mono hKU h)
  have h2 : (2 : ℂ) ∈ connectedComponentIn (f '' K)ᶜ w := by
    apply hD.subset_connectedComponentIn (Or.inl hwC) hDsub
    right
    show R < ‖(2 : ℂ)‖
    rw [Complex.norm_ofNat]; linarith
  obtain ⟨ℓ₀, hℓ₀c, hℓ₀e⟩ := exists_log_ratio_of_mem_component hK'.isClosed hwK' h2
  have hslit : ∀ z ∈ K, 2 - f z ∈ Complex.slitPlane := by
    intro z hz
    left
    have h1 := hK'ball _ (mem_image_of_mem f hz)
    have h3 : (f z).re ≤ ‖f z‖ := Complex.re_le_norm _
    simp only [Complex.sub_re, Complex.re_ofNat]
    linarith
  refine ⟨fun z => ℓ₀ (f z) + Complex.log (2 - f z) + Real.pi * Complex.I, ?_, ?_⟩
  · refine ((hℓ₀c.comp hfK (mapsTo_image f K)).add ?_).add continuousOn_const
    exact (continuousOn_const.sub hfK).clog hslit
  · intro z hz
    have h0 : 2 - f z ≠ 0 := Complex.slitPlane_ne_zero (hslit z hz)
    rw [Complex.exp_add, Complex.exp_add, Complex.exp_log h0, Complex.exp_pi_mul_I,
      hℓ₀e (f z) (mem_image_of_mem f hz)]
    ring

theorem exists_log_sub (hc : Continuous c) (hinj : Function.Injective c) {a : ℂ}
    (ha : a ∉ range c) (hbd : Bornology.IsBounded (comp c a))
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (comp c a)) (hfinj : InjOn f (comp c a))
    (hfm : MapsTo f (comp c a) (ball 0 1)) {w : ℂ} (hw : w ∈ ball (0:ℂ) 1)
    (hwU : w ∉ f '' comp c a) :
    ∃ L : ℂ → ℂ, ContinuousOn L (comp c a) ∧ ∀ z ∈ comp c a, Complex.exp (L z) = f z - w :=
  exists_log_of_forall_compact (isCompact_range hc).isClosed.isOpen_compl.connectedComponentIn
    isPreconnected_connectedComponentIn (mem_connectedComponentIn ha) (fun z => f z - w)
    (fun _ hKU hK => exists_log_sub_compact hc hinj ha hbd hf hfinj hfm hw hwU hKU hK)

end Holes2

end JS
namespace JS
open Complex Metric Set Filter Topology

/-- Möbius map of the disc sending `c` to `0`. -/
noncomputable def mob (c ζ : ℂ) : ℂ := (ζ - c) / (1 - (starRingEnd ℂ) c * ζ)

theorem mob_den_ne {c ζ : ℂ} (hc : ‖c‖ < 1) (hζ : ‖ζ‖ < 1) : 1 - (starRingEnd ℂ) c * ζ ≠ 0 := by
  intro h
  have h1 : (starRingEnd ℂ) c * ζ = 1 := by linear_combination -h
  have h2 : ‖(starRingEnd ℂ) c * ζ‖ = 1 := by rw [h1, norm_one]
  rw [norm_mul, Complex.norm_conj] at h2
  nlinarith [norm_nonneg c, norm_nonneg ζ]

theorem mob_normSq_identity (c ζ : ℂ) :
    Complex.normSq (1 - (starRingEnd ℂ) c * ζ) - Complex.normSq (ζ - c) =
      (1 - Complex.normSq c) * (1 - Complex.normSq ζ) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
  ring

theorem mob_norm_lt {c ζ : ℂ} (hc : ‖c‖ < 1) (hζ : ‖ζ‖ < 1) : ‖mob c ζ‖ < 1 := by
  have hden := mob_den_ne hc hζ
  rw [mob, norm_div, div_lt_one (norm_pos_iff.mpr hden)]
  have h1 := mob_normSq_identity c ζ
  have hc2 : Complex.normSq c < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg c]
  have hζ2 : Complex.normSq ζ < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg ζ]
  have h2 : Complex.normSq (ζ - c) < Complex.normSq (1 - (starRingEnd ℂ) c * ζ) := by nlinarith
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h2
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2

theorem one_sub_mul_conj_ne {c : ℂ} (hc : ‖c‖ < 1) : 1 - c * (starRingEnd ℂ) c ≠ 0 := by
  rw [Complex.mul_conj]
  intro h5
  have : (Complex.normSq c : ℂ) = 1 := by linear_combination -h5
  have h6 : Complex.normSq c = 1 := by exact_mod_cast this
  rw [Complex.normSq_eq_norm_sq] at h6
  nlinarith [norm_nonneg c]

theorem mob_inj {c ζ ζ' : ℂ} (hc : ‖c‖ < 1) (hζ : ‖ζ‖ < 1) (hζ' : ‖ζ'‖ < 1)
    (h : mob c ζ = mob c ζ') : ζ = ζ' := by
  have h1 := mob_den_ne hc hζ
  have h2 := mob_den_ne hc hζ'
  rw [mob, mob, div_eq_div_iff h1 h2] at h
  have h3 : (ζ - ζ') * (1 - c * (starRingEnd ℂ) c) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h3 with h5 | h5
  · exact sub_eq_zero.mp h5
  · exact absurd h5 (one_sub_mul_conj_ne hc)

theorem mob_hasDerivAt {c ζ : ℂ} (hc : ‖c‖ < 1) (hζ : ‖ζ‖ < 1) :
    HasDerivAt (mob c) ((1 - c * (starRingEnd ℂ) c) / (1 - (starRingEnd ℂ) c * ζ) ^ 2) ζ := by
  have hden := mob_den_ne hc hζ
  have h1 : HasDerivAt (fun ζ : ℂ => ζ - c) 1 ζ := (hasDerivAt_id ζ).sub_const c
  have h2 : HasDerivAt (fun ζ : ℂ => 1 - (starRingEnd ℂ) c * ζ) (-(starRingEnd ℂ) c) ζ := by
    simpa using ((hasDerivAt_id ζ).const_mul ((starRingEnd ℂ) c)).const_sub 1
  have h3 := h1.div h2 hden
  have h4 : (1 * (1 - (starRingEnd ℂ) c * ζ) - (ζ - c) * -(starRingEnd ℂ) c) =
      1 - c * (starRingEnd ℂ) c := by ring
  rw [h4] at h3
  exact h3

theorem hasDerivAt_of_sq {r F : ℂ → ℂ} {z F' : ℂ} (hr : ContinuousAt r z)
    (hF : HasDerivAt F F' z) (hsq : ∀ᶠ y in 𝓝 z, r y ^ 2 = F y) (hrz : r z ≠ 0) :
    HasDerivAt r (F' / (2 * r z)) z := by
  rw [hasDerivAt_iff_tendsto_slope] at hF ⊢
  have h2 : r z + r z ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero hrz
  have h1 : Tendsto (fun y => slope F z y / (r y + r z)) (𝓝[≠] z) (𝓝 (F' / (2 * r z))) := by
    refine hF.div ?_ (mul_ne_zero two_ne_zero hrz)
    have : Tendsto (fun y => r y + r z) (𝓝[≠] z) (𝓝 (r z + r z)) :=
      (hr.tendsto.mono_left nhdsWithin_le_nhds).add tendsto_const_nhds
    rwa [← two_mul] at this
  refine h1.congr' ?_
  have hne : ∀ᶠ y in 𝓝[≠] z, r y + r z ≠ 0 := by
    have : Tendsto (fun y => r y + r z) (𝓝 z) (𝓝 (r z + r z)) :=
      hr.tendsto.add tendsto_const_nhds
    exact (this.eventually_ne h2).filter_mono nhdsWithin_le_nhds
  filter_upwards [hne, hsq.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy1 hy2 hy3
  have hz2 : r z ^ 2 = F z := hsq.self_of_nhds
  rw [slope_def_field, slope_def_field, ← hy2, ← hz2]
  have hyz : y - z ≠ 0 := sub_ne_zero.mpr hy3
  field_simp
  ring

/-- The class of normalised injective holomorphic maps into the disc. -/
def InF (U : Set ℂ) (a : ℂ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f U ∧ InjOn f U ∧ MapsTo f U (ball 0 1) ∧ f a = 0 ∧ ∀ z ∈ U, deriv f z ≠ 0

theorem deriv_eq_zero_of_eqOn_const {U : Set ℂ} (hUo : IsOpen U) {a : ℂ} (haU : a ∈ U)
    {f : ℂ → ℂ} {k : ℂ} (h : ∀ z ∈ U, f z = k) : deriv f a = 0 := by
  have : f =ᶠ[𝓝 a] fun _ => k := by
    filter_upwards [hUo.mem_nhds haU] with z hz using h z hz
  rw [this.deriv_eq]
  simp

theorem improve {U : Set ℂ} (hUo : IsOpen U) {a : ℂ} (haU : a ∈ U) {f : ℂ → ℂ} (hf : InF U a f)
    {w : ℂ} (hw : w ∈ ball (0:ℂ) 1) (hwU : w ∉ f '' U)
    (hlog : ∃ L : ℂ → ℂ, ContinuousOn L U ∧ ∀ z ∈ U, Complex.exp (L z) = f z - w) :
    ∃ H : ℂ → ℂ, InF U a H ∧ ‖deriv f a‖ < ‖deriv H a‖ := by
  obtain ⟨hfd, hfi, hfm, hfa, hfd'⟩ := hf
  obtain ⟨L, hLc, hLe⟩ := hlog
  have hwn : ‖w‖ < 1 := by rwa [mem_ball, dist_zero_right] at hw
  have hfn : ∀ z ∈ U, ‖f z‖ < 1 := fun z hz => by
    have := hfm hz
    rwa [mem_ball, dist_zero_right] at this
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hwU ⟨a, haU, hfa⟩
  have hden : ∀ z ∈ U, 1 - (starRingEnd ℂ) w * f z ≠ 0 := fun z hz => mob_den_ne hwn (hfn z hz)
  have hslit : ∀ z ∈ U, 1 - (starRingEnd ℂ) w * f z ∈ Complex.slitPlane := by
    intro z hz
    have h1 : 1 - (starRingEnd ℂ) w * f z = 1 + (-((starRingEnd ℂ) w * f z)) := by ring
    rw [h1]
    apply Complex.mem_slitPlane_of_norm_lt_one
    rw [norm_neg, norm_mul, Complex.norm_conj]
    nlinarith [norm_nonneg w, norm_nonneg (f z), hfn z hz]
  obtain ⟨r, hrdef⟩ : ∃ r : ℂ → ℂ, r = fun z =>
      Complex.exp ((L z - Complex.log (1 - (starRingEnd ℂ) w * f z)) / 2) := ⟨_, rfl⟩
  have hr2 : ∀ z ∈ U, r z ^ 2 = mob w (f z) := by
    intro z hz
    rw [hrdef]
    simp only
    rw [sq, ← Complex.exp_add, add_halves, Complex.exp_sub, hLe z hz,
      Complex.exp_log (hden z hz), mob]
  have hrc : ContinuousOn r U := by
    rw [hrdef]
    apply Complex.continuous_exp.comp_continuousOn
    refine (hLc.sub ?_).div_const _
    exact (continuousOn_const.sub (continuousOn_const.mul hfd.continuousOn)).clog hslit
  have hr0 : ∀ z, r z ≠ 0 := fun z => by rw [hrdef]; exact Complex.exp_ne_zero _
  have hrn : ∀ z ∈ U, ‖r z‖ < 1 := by
    intro z hz
    have h1 : ‖r z‖ ^ 2 < 1 := by
      rw [← norm_pow, hr2 z hz]
      exact mob_norm_lt hwn (hfn z hz)
    by_contra hge
    push Not at hge
    nlinarith [norm_nonneg (r z)]
  have hri : InjOn r U := by
    intro x hx y hy hxy
    have h1 : mob w (f x) = mob w (f y) := by rw [← hr2 x hx, ← hr2 y hy, hxy]
    exact hfi hx hy (mob_inj hwn (hfn x hx) (hfn y hy) h1)
  have hfD : ∀ z ∈ U, HasDerivAt f (deriv f z) z := fun z hz =>
    ((hfd z hz).differentiableAt (hUo.mem_nhds hz)).hasDerivAt
  have hrd : ∀ z ∈ U, HasDerivAt r
      ((1 - w * (starRingEnd ℂ) w) / (1 - (starRingEnd ℂ) w * f z) ^ 2 * deriv f z /
        (2 * r z)) z := by
    intro z hz
    have hF : HasDerivAt (fun y => mob w (f y))
        ((1 - w * (starRingEnd ℂ) w) / (1 - (starRingEnd ℂ) w * f z) ^ 2 * deriv f z) z :=
      HasDerivAt.comp z (mob_hasDerivAt hwn (hfn z hz)) (hfD z hz)
    refine hasDerivAt_of_sq (hrc.continuousAt (hUo.mem_nhds hz)) hF ?_ (hr0 z)
    filter_upwards [hUo.mem_nhds hz] with y hy using hr2 y hy
  obtain ⟨c₀, hc₀def⟩ : ∃ c₀, c₀ = r a := ⟨_, rfl⟩
  have hc₀n : ‖c₀‖ < 1 := by rw [hc₀def]; exact hrn a haU
  have hc₀0 : c₀ ≠ 0 := by rw [hc₀def]; exact hr0 a
  have hc₀sq : c₀ ^ 2 = -w := by
    rw [hc₀def, hr2 a haU, hfa, mob]
    simp
  have hHd : ∀ z ∈ U, HasDerivAt (fun y => mob c₀ (r y))
      ((1 - c₀ * (starRingEnd ℂ) c₀) / (1 - (starRingEnd ℂ) c₀ * r z) ^ 2 *
        ((1 - w * (starRingEnd ℂ) w) / (1 - (starRingEnd ℂ) w * f z) ^ 2 * deriv f z /
          (2 * r z))) z := fun z hz =>
    HasDerivAt.comp z (mob_hasDerivAt hc₀n (hrn z hz)) (hrd z hz)
  refine ⟨fun y => mob c₀ (r y), ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun z hz => (hHd z hz).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    exact hri hx hy (mob_inj hc₀n (hrn x hx) (hrn y hy) hxy)
  · intro z hz
    rw [mem_ball, dist_zero_right]
    exact mob_norm_lt hc₀n (hrn z hz)
  · show mob c₀ (r a) = 0
    rw [← hc₀def, mob, sub_self, zero_div]
  · intro z hz
    rw [(hHd z hz).deriv]
    refine mul_ne_zero (div_ne_zero (one_sub_mul_conj_ne hc₀n)
      (pow_ne_zero 2 (mob_den_ne hc₀n (hrn z hz)))) ?_
    refine div_ne_zero (mul_ne_zero (div_ne_zero (one_sub_mul_conj_ne hwn)
      (pow_ne_zero 2 (hden z hz))) (hfd' z hz)) (mul_ne_zero two_ne_zero (hr0 z))
  · rw [(hHd a haU).deriv, hfa, ← hc₀def]
    obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = ‖c₀‖ := ⟨_, rfl⟩
    have hq0 : 0 < q := by rw [hqdef]; exact norm_pos_iff.mpr hc₀0
    have hq1 : q < 1 := by rw [hqdef]; exact hc₀n
    have hwq : ‖w‖ = q ^ 2 := by
      have : ‖c₀ ^ 2‖ = ‖-w‖ := by rw [hc₀sq]
      rw [norm_pow, norm_neg] at this
      rw [hqdef, this]
    have e1 : c₀ * (starRingEnd ℂ) c₀ = ((q ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hqdef]
    have e2 : (starRingEnd ℂ) c₀ * c₀ = ((q ^ 2 : ℝ) : ℂ) := by rw [mul_comm, e1]
    have e3 : w * (starRingEnd ℂ) w = ((q ^ 4 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hwq, show (q ^ 2) ^ 2 = q ^ 4 by ring]
    rw [e1, e2, e3, mul_zero, sub_zero]
    have hq2 : (1 : ℝ) - q ^ 2 ≠ 0 := by nlinarith
    have hq2' : ((1 : ℂ) - ((q ^ 2 : ℝ) : ℂ)) ≠ 0 := by
      have : ((1 : ℂ) - ((q ^ 2 : ℝ) : ℂ)) = (((1 : ℝ) - q ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this]; exact_mod_cast hq2
    have e4 : (1 - ((q ^ 2 : ℝ) : ℂ)) / (1 - ((q ^ 2 : ℝ) : ℂ)) ^ 2 *
        ((1 - ((q ^ 4 : ℝ) : ℂ)) / 1 ^ 2 * deriv f a / (2 * c₀)) =
        (((1 + q ^ 2 : ℝ) : ℂ)) * deriv f a / (2 * c₀) := by
      have hq3 : (1 : ℂ) - (q : ℂ) ^ 2 ≠ 0 := by
        have := hq2'
        push_cast at this
        exact this
      push_cast
      field_simp
      ring
    rw [e4, norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_ofNat, ← hqdef,
      Real.norm_of_nonneg (by positivity)]
    have hD : 0 < ‖deriv f a‖ := norm_pos_iff.mpr (hfd' a haU)
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [sq_pos_of_pos (sub_pos.mpr hq1), mul_pos hD (sq_pos_of_pos (sub_pos.mpr hq1))]

section RMT
variable {c : Circle → ℂ}

theorem riemann_map (hc : Continuous c) (hinj : Function.Injective c) {a : ℂ}
    (ha : a ∉ range c) (hbd : Bornology.IsBounded (comp c a)) :
    ∃ f : ℂ → ℂ, InF (comp c a) a f ∧ f '' comp c a = ball 0 1 := by
  have hJ : IsClosed (range c) := (isCompact_range hc).isClosed
  have hUo : IsOpen (comp c a) := hJ.isOpen_compl.connectedComponentIn
  have hUc : IsPreconnected (comp c a) := isPreconnected_connectedComponentIn
  have haU : a ∈ comp c a := mem_connectedComponentIn ha
  obtain ⟨R, hR⟩ := hbd.subset_ball a
  have hRpos : 0 < R := by
    have := hR haU
    rwa [mem_ball, dist_self] at this
  have hf₀d : ∀ z : ℂ, HasDerivAt (fun z : ℂ => (z - a) / R) (1 / (R : ℂ)) z := fun z =>
    ((hasDerivAt_id z).sub_const a).div_const (R : ℂ)
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hRpos.ne'
  have hf₀ : InF (comp c a) a (fun z : ℂ => (z - a) / R) := by
    refine ⟨fun z _ => (hf₀d z).differentiableAt.differentiableWithinAt, ?_, ?_, by simp, ?_⟩
    · intro x _ y _ hxy
      have hxy' : (x - a) / (R : ℂ) = (y - a) / (R : ℂ) := hxy
      field_simp at hxy'
      linear_combination hxy'
    · intro z hz
      have := hR hz
      rw [mem_ball, dist_eq_norm] at this
      rw [mem_ball, dist_zero_right, norm_div, Complex.norm_real, Real.norm_of_nonneg hRpos.le,
        div_lt_one hRpos]
      exact this
    · intro z _
      rw [(hf₀d z).deriv]
      exact one_div_ne_zero hRc
  obtain ⟨S, hSdef⟩ : ∃ S : Set ℝ, S = {t | ∃ f, InF (comp c a) a f ∧ ‖deriv f a‖ = t} :=
    ⟨_, rfl⟩
  have hSne : S.Nonempty := by rw [hSdef]; exact ⟨_, _, hf₀, rfl⟩
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hUo a haU
  have hSbdd : BddAbove S := by
    refine ⟨1 / r₀, ?_⟩
    rw [hSdef]
    rintro t ⟨f, hf, rfl⟩
    refine Complex.norm_deriv_le_div_of_mapsTo_ball (hf.1.mono hball) ?_ hr₀
    intro z hz
    rw [hf.2.2.2.1]
    exact ball_subset_closedBall (hf.2.2.1 (hball hz))
  obtain ⟨u, -, hu, huS⟩ := exists_seq_tendsto_sSup hSne hSbdd
  have huS' : ∀ n, ∃ f, InF (comp c a) a f ∧ ‖deriv f a‖ = u n := by
    intro n
    have := huS n
    rw [hSdef] at this
    exact this
  choose F hF hFu using huS'
  obtain ⟨φ, f, hφ, hlim⟩ := montel hUo F (fun n => (hF n).1) (fun n z hz => by
    have := (hF n).2.2.1 hz
    rw [mem_ball, dist_zero_right] at this
    exact this.le)
  have hGd : ∀ n, DifferentiableOn ℂ (F (φ n)) (comp c a) := fun n => (hF (φ n)).1
  have hfd : DifferentiableOn ℂ f (comp c a) :=
    hlim.differentiableOn (Eventually.of_forall hGd) hUo
  have hderiv : TendstoLocallyUniformlyOn (deriv ∘ fun n => F (φ n)) (deriv f) atTop (comp c a) :=
    hlim.deriv (Eventually.of_forall hGd) hUo
  have hda : Tendsto (fun n => deriv (F (φ n)) a) atTop (𝓝 (deriv f a)) := hderiv.tendsto_at haU
  have hnorm : ‖deriv f a‖ = sSup S := by
    have h1 : Tendsto (fun n => ‖deriv (F (φ n)) a‖) atTop (𝓝 ‖deriv f a‖) := hda.norm
    have h2 : Tendsto (fun n => ‖deriv (F (φ n)) a‖) atTop (𝓝 (sSup S)) := by
      have : (fun n => ‖deriv (F (φ n)) a‖) = u ∘ φ := by
        funext n; exact hFu (φ n)
      rw [this]
      exact hu.comp hφ.tendsto_atTop
    exact tendsto_nhds_unique h1 h2
  have hSpos : 0 < sSup S := by
    have h1 : ‖deriv (fun z : ℂ => (z - a) / R) a‖ ≤ sSup S :=
      le_csSup hSbdd (by rw [hSdef]; exact ⟨_, hf₀, rfl⟩)
    have h2 : 0 < ‖deriv (fun z : ℂ => (z - a) / R) a‖ := by
      rw [(hf₀d a).deriv]
      exact norm_pos_iff.mpr (one_div_ne_zero hRc)
    linarith
  have hderiv_ne : deriv f a ≠ 0 := by
    intro h
    rw [h, norm_zero] at hnorm
    linarith
  have hfa : f a = 0 := by
    have h1 := hlim.tendsto_at haU
    have h2 : Tendsto (fun n => F (φ n) a) atTop (𝓝 0) := by
      have : (fun n => F (φ n) a) = fun _ => (0 : ℂ) := by
        funext n; exact (hF (φ n)).2.2.2.1
      rw [this]; exact tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2
  have hle : ∀ z ∈ comp c a, ‖f z‖ ≤ 1 := by
    intro z hz
    refine le_of_tendsto (hlim.tendsto_at hz).norm (Eventually.of_forall fun n => ?_)
    have := (hF (φ n)).2.2.1 hz
    rw [mem_ball, dist_zero_right] at this
    exact this.le
  have hlt : ∀ z ∈ comp c a, ‖f z‖ < 1 := by
    intro z₁ hz₁
    by_contra hge
    push Not at hge
    have hmax : IsMaxOn (norm ∘ f) (comp c a) z₁ := by
      intro z hz
      show ‖f z‖ ≤ ‖f z₁‖
      linarith [hle z hz]
    have heq := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hUc hUo hfd hz₁ hmax
    exact hderiv_ne (deriv_eq_zero_of_eqOn_const hUo haU (k := f z₁) (fun z hz => heq hz))
  have hd' : ∀ z ∈ comp c a, deriv f z ≠ 0 := by
    intro b hb hzero
    obtain ⟨N, hN⟩ := hurwitz_aux hUo hUc (F := fun n => deriv (F (φ n))) (f := deriv f)
      (fun n => (hGd n).deriv hUo) hderiv hb hzero ⟨a, haU, hderiv_ne⟩ one_pos
    obtain ⟨z, ⟨-, hzU⟩, hz0⟩ := hN N (le_refl _)
    exact (hF (φ N)).2.2.2.2 z hzU hz0
  have hinjf : InjOn f (comp c a) := by
    intro x hx y hy hxy
    by_contra hne
    have hlim2 : TendstoLocallyUniformlyOn (fun n z => F (φ n) z - F (φ n) x)
        (fun z => f z - f x) atTop (comp c a) := by
      rw [Metric.tendstoLocallyUniformlyOn_iff] at hlim ⊢
      intro ε hε z hz
      obtain ⟨t, ht, hev⟩ := hlim (ε / 2) (half_pos hε) z hz
      obtain ⟨t', ht', hev'⟩ := hlim (ε / 2) (half_pos hε) x hx
      refine ⟨t, ht, ?_⟩
      filter_upwards [hev, hev'] with n hn hn'
      intro y' hy'
      have h1 := hn y' hy'
      have h2 := hn' x (mem_of_mem_nhdsWithin hx ht')
      calc dist (f y' - f x) (F (φ n) y' - F (φ n) x)
          ≤ dist (f y') (F (φ n) y') + dist (f x) (F (φ n) x) := dist_sub_sub_le _ _ _ _
        _ < ε := by linarith
    have hnz : ∃ z ∈ comp c a, f z - f x ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hderiv_ne (deriv_eq_zero_of_eqOn_const hUo haU (k := f x)
        (fun z hz => sub_eq_zero.mp (hcon z hz)))
    have hxy' : 0 < dist x y := dist_pos.mpr hne
    obtain ⟨N, hN⟩ := hurwitz_aux hUo hUc (F := fun n z => F (φ n) z - F (φ n) x)
      (f := fun z => f z - f x) (fun n => (hGd n).sub (differentiableOn_const _)) hlim2 hy
      (by simp [hxy]) hnz hxy'
    obtain ⟨z, ⟨hzb, hzU⟩, hz0⟩ := hN N (le_refl _)
    have hzx : z = x := (hF (φ N)).2.1 hzU hx (sub_eq_zero.mp hz0)
    rw [hzx, mem_ball] at hzb
    exact lt_irrefl _ hzb
  have hfInF : InF (comp c a) a f :=
    ⟨hfd, hinjf, fun z hz => by rw [mem_ball, dist_zero_right]; exact hlt z hz, hfa, hd'⟩
  refine ⟨f, hfInF, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [mem_ball, dist_zero_right]; exact hlt z hz
  · intro w hw
    by_contra hwU
    obtain ⟨H, hH, hHlt⟩ := improve hUo haU hfInF hw hwU
      (exists_log_sub hc hinj ha hbd hfd hinjf hfInF.2.2.1 hw hwU)
    have : ‖deriv H a‖ ≤ sSup S := le_csSup hSbdd (by rw [hSdef]; exact ⟨H, hH, rfl⟩)
    rw [hnorm] at hHlt
    linarith

end RMT

end JS
namespace JS
open Complex Metric Set Filter Topology

theorem prod_shift {k : ℕ} (a : ℕ → ℂ) (h : a k = a 0) :
    ∏ j ∈ Finset.range k, a (j + 1) = ∏ j ∈ Finset.range k, a j := by
  have h1 := Finset.prod_range_succ' a k
  have h2 := Finset.prod_range_succ a k
  rw [h1, h] at h2
  by_cases h0 : a 0 = 0
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [Finset.prod_eq_zero (Finset.mem_range.mpr hk) h0]
      refine Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.sub_lt hk one_pos)) ?_
      have hk1 : k - 1 + 1 = k := by omega
      rw [hk1, h, h0]
  · exact mul_right_cancel₀ h0 h2

theorem bounded_component_of_rot {K : Set ℂ} (hK : IsCompact K) (hKp : IsPreconnected K)
    (hKne : K.Nonempty) (hKball : K ⊆ ball 0 1) (h0 : (0:ℂ) ∉ K) {k : ℕ} (hk : 2 ≤ k) {ω : ℂ}
    (hω : ω = Complex.exp (2 * Real.pi * Complex.I / k)) (hinv : ∀ ξ ∈ K, ω * ξ ∈ K) :
    Bornology.IsBounded (connectedComponentIn Kᶜ 0) := by
  by_contra hunb
  have h2 : (2 : ℂ) ∈ connectedComponentIn Kᶜ 0 := by
    have : ∃ p ∈ connectedComponentIn Kᶜ 0, 1 < ‖p‖ := by
      by_contra hcon
      push Not at hcon
      exact hunb ((Metric.isBounded_closedBall (x := (0:ℂ)) (r := 1)).subset (fun p hp => by
        rw [mem_closedBall, dist_zero_right]; exact hcon p hp))
    obtain ⟨p, hp, hp1⟩ := this
    have hΩ : IsPreconnected {z : ℂ | 1 < ‖z‖} := isPreconnected_compl_closedBall zero_le_one
    have hΩK : {z : ℂ | 1 < ‖z‖} ⊆ Kᶜ := fun z hz hzK => by
      have := hKball hzK
      rw [mem_ball, dist_zero_right] at this
      have hz' : 1 < ‖z‖ := hz
      linarith
    rw [connectedComponentIn_eq hp]
    exact hΩ.subset_connectedComponentIn hp1 hΩK
      (show 1 < ‖(2:ℂ)‖ by rw [Complex.norm_ofNat]; norm_num)
  obtain ⟨ℓ, hℓc, hℓe⟩ := exists_log_ratio_of_mem_component hK.isClosed h0 h2
  have hslit : ∀ ξ ∈ K, 2 - ξ ∈ Complex.slitPlane := by
    intro ξ hξ
    left
    have h1 := hKball hξ
    rw [mem_ball, dist_zero_right] at h1
    have h3 : ξ.re ≤ ‖ξ‖ := Complex.re_le_norm _
    simp only [Complex.sub_re, Complex.re_ofNat]
    linarith
  obtain ⟨L, hLdef⟩ : ∃ L : ℂ → ℂ,
      L = fun ξ => ℓ ξ + Complex.log (2 - ξ) + Real.pi * Complex.I := ⟨_, rfl⟩
  have hLc : ContinuousOn L K := by
    rw [hLdef]
    exact (hℓc.add ((continuousOn_const.sub continuousOn_id).clog hslit)).add continuousOn_const
  have hLe : ∀ ξ ∈ K, Complex.exp (L ξ) = ξ := by
    intro ξ hξ
    rw [hLdef]
    simp only
    rw [Complex.exp_add, Complex.exp_add,
      Complex.exp_log (Complex.slitPlane_ne_zero (hslit ξ hξ)), Complex.exp_pi_mul_I]
    have := hℓe ξ hξ
    rw [sub_zero] at this
    linear_combination -this
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hω0 : ω ≠ 0 := by rw [hω]; exact Complex.exp_ne_zero _
  have hωk : ω ^ k = 1 := by
    rw [hω, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hk0]
    exact Complex.exp_two_pi_mul_I
  have hKne0 : ∀ ξ ∈ K, ξ ≠ 0 := fun ξ hξ h => h0 (h ▸ hξ)
  have hint : ∀ ξ ∈ K, ∃ n : ℤ, L (ω * ξ) - L ξ - 2 * Real.pi * Complex.I / k =
      n * (2 * Real.pi * Complex.I) := by
    intro ξ hξ
    apply Complex.exp_eq_one_iff.mp
    rw [Complex.exp_sub, Complex.exp_sub, hLe _ (hinv ξ hξ), hLe ξ hξ, ← hω]
    have := hKne0 ξ hξ
    field_simp
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero]
  let F : ℂ → ℝ := fun ξ =>
    ((L (ω * ξ) - L ξ - 2 * Real.pi * Complex.I / k) / (2 * Real.pi * Complex.I)).re
  have hFc : ContinuousOn F K := by
    apply Complex.continuous_re.comp_continuousOn
    exact (((hLc.comp (continuousOn_const.mul continuousOn_id) hinv).sub hLc).sub
      continuousOn_const).div_const _
  have hFv : ∀ ξ (n : ℤ), L (ω * ξ) - L ξ - 2 * Real.pi * Complex.I / k =
      n * (2 * Real.pi * Complex.I) → F ξ = n := by
    intro ξ n hn
    simp only [F]
    rw [hn, mul_div_assoc, div_self h2pi, mul_one]
    simp
  have hFint : ∀ ξ ∈ K, ∃ n : ℤ, F ξ = n := by
    intro ξ hξ
    obtain ⟨n, hn⟩ := hint ξ hξ
    exact ⟨n, hFv ξ n hn⟩
  obtain ⟨ξ₀, hξ₀⟩ := hKne
  obtain ⟨m, hm⟩ := hint ξ₀ hξ₀
  have hall : ∀ ξ ∈ K, L (ω * ξ) - L ξ =
      2 * Real.pi * Complex.I / k + m * (2 * Real.pi * Complex.I) := by
    intro ξ hξ
    obtain ⟨n, hn⟩ := hint ξ hξ
    have h1 := const_of_int_valued hKp F hFc hFint ξ hξ ξ₀ hξ₀
    have h4 : (n : ℝ) = m := by rw [← hFv ξ n hn, ← hFv ξ₀ m hm, h1]
    have h5 : n = m := by exact_mod_cast h4
    rw [h5] at hn
    linear_combination hn
  have hpowK : ∀ j : ℕ, ω ^ j * ξ₀ ∈ K := by
    intro j
    induction j with
    | zero => simpa using hξ₀
    | succ j ih => rw [pow_succ', mul_assoc]; exact hinv _ ih
  have hsum : ∑ j ∈ Finset.range k, (L (ω ^ (j + 1) * ξ₀) - L (ω ^ j * ξ₀)) =
      L (ω ^ k * ξ₀) - L (ω ^ 0 * ξ₀) :=
    Finset.sum_range_sub (fun j => L (ω ^ j * ξ₀)) k
  have hterm : ∀ j ∈ Finset.range k, L (ω ^ (j + 1) * ξ₀) - L (ω ^ j * ξ₀) =
      2 * Real.pi * Complex.I / k + m * (2 * Real.pi * Complex.I) := by
    intro j _
    rw [pow_succ', mul_assoc]
    exact hall _ (hpowK j)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, hωk, pow_zero, one_mul,
    sub_self, nsmul_eq_mul] at hsum
  have h3 : (2 * Real.pi * Complex.I : ℂ) * (1 + k * m) = 0 := by
    have : (k : ℂ) * (2 * Real.pi * Complex.I / k + m * (2 * Real.pi * Complex.I)) =
        (2 * Real.pi * Complex.I) * (1 + k * m) := by
      field_simp
    rw [← this]
    exact hsum
  have h4 : (1 + (k : ℂ) * m) = 0 := (mul_eq_zero.mp h3).resolve_left h2pi
  have h5 : (1 + (k : ℤ) * m) = 0 := by exact_mod_cast h4
  have hk' : (2 : ℤ) ≤ k := by exact_mod_cast hk
  rcases le_or_gt 0 m with hm0 | hm0
  · nlinarith
  · have : m ≤ -1 := by omega
    nlinarith

theorem re_mul_conj_unit {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    (a * (starRingEnd ℂ) b).re = 1 - Complex.normSq (a - b) / 2 := by
  have := Complex.normSq_sub a b
  rw [Complex.normSq_eq_norm_sq a, Complex.normSq_eq_norm_sq b, ha, hb] at this
  linarith

theorem refl_fixed {p q ξ : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : p ≠ q)
    (h : (ξ * (starRingEnd ℂ) (q - p)).re = 0) : p * q * (starRingEnd ℂ) ξ = ξ := by
  have hpp : p * (starRingEnd ℂ) p = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hp]; norm_num
  have hqq : q * (starRingEnd ℂ) q = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hq]; norm_num
  have e0 : ξ * ((starRingEnd ℂ) q - (starRingEnd ℂ) p) + (starRingEnd ℂ) ξ * (q - p) = 0 := by
    have := Complex.add_conj (ξ * (starRingEnd ℂ) (q - p))
    rw [h] at this
    simp only [map_mul, map_sub, Complex.conj_conj, Complex.ofReal_zero, mul_zero] at this
    linear_combination this
  have e1 : (q - p) * (p * q * (starRingEnd ℂ) ξ - ξ) = 0 := by
    linear_combination (p * q) * e0 + (-ξ * p) * hqq + (ξ * q) * hpp
  rcases mul_eq_zero.mp e1 with h1 | h1
  · exact absurd (sub_eq_zero.mp h1).symm hpq
  · exact sub_eq_zero.mp h1

theorem exists_fixed_point {p q : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : p ≠ q) {E : Set ℂ}
    (hE : IsPreconnected E) {t₁ t₂ : ℂ} {ε δ : ℝ} (hδ : 2 * ε < δ)
    (ht₁ : (t₁ * (starRingEnd ℂ) (q - p)).re ≤ -δ) (ht₂ : δ ≤ (t₂ * (starRingEnd ℂ) (q - p)).re)
    (h1 : ∃ ξ ∈ E, dist ξ t₁ < ε) (h2 : ∃ ξ ∈ E, dist ξ t₂ < ε) :
    ∃ ξ ∈ E, p * q * (starRingEnd ℂ) ξ = ξ := by
  obtain ⟨ξ₁, hξ₁E, hξ₁⟩ := h1
  obtain ⟨ξ₂, hξ₂E, hξ₂⟩ := h2
  have hqp : ‖q - p‖ ≤ 2 := by
    calc ‖q - p‖ ≤ ‖q‖ + ‖p‖ := norm_sub_le _ _
      _ = 2 := by rw [hp, hq]; norm_num
  have hlip : ∀ ξ t : ℂ, |(ξ * (starRingEnd ℂ) (q - p)).re - (t * (starRingEnd ℂ) (q - p)).re| ≤
      2 * dist ξ t := by
    intro ξ t
    have h3 : (ξ * (starRingEnd ℂ) (q - p)).re - (t * (starRingEnd ℂ) (q - p)).re =
        ((ξ - t) * (starRingEnd ℂ) (q - p)).re := by
      rw [sub_mul, Complex.sub_re]
    rw [h3]
    calc |((ξ - t) * (starRingEnd ℂ) (q - p)).re| ≤ ‖(ξ - t) * (starRingEnd ℂ) (q - p)‖ :=
          Complex.abs_re_le_norm _
      _ = ‖ξ - t‖ * ‖q - p‖ := by rw [norm_mul, Complex.norm_conj]
      _ ≤ ‖ξ - t‖ * 2 := mul_le_mul_of_nonneg_left hqp (norm_nonneg _)
      _ = 2 * dist ξ t := by rw [dist_eq_norm]; ring
  have hs₁ : (ξ₁ * (starRingEnd ℂ) (q - p)).re < 0 := by
    have := abs_le.mp (hlip ξ₁ t₁)
    linarith [this.2]
  have hs₂ : 0 < (ξ₂ * (starRingEnd ℂ) (q - p)).re := by
    have := abs_le.mp (hlip ξ₂ t₂)
    linarith [this.1]
  have hcont : ContinuousOn (fun ξ : ℂ => (ξ * (starRingEnd ℂ) (q - p)).re) E :=
    (Complex.continuous_re.comp (continuous_id.mul continuous_const)).continuousOn
  obtain ⟨ξ, hξE, hξ0⟩ := hE.intermediate_value hξ₁E hξ₂E hcont ⟨hs₁.le, hs₂.le⟩
  exact ⟨ξ, hξE, refl_fixed hp hq hpq hξ0⟩

end JS
namespace JS
open Complex Metric Set Filter Topology

theorem koebe {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1)) {M : ℝ}
    (hM : ∀ ξ ∈ ball (0:ℂ) 1, ‖g ξ‖ ≤ M) {ζ₁ ζ₂ : ℂ} (h₁ : ‖ζ₁‖ = 1) (h₂ : ‖ζ₂‖ = 1)
    (hne : ζ₁ ≠ ζ₂)
    (hE : ∀ ε > 0, ∃ E : Set ℂ, IsCompact E ∧ IsPreconnected E ∧ E ⊆ ball 0 1 ∧
      (∀ ξ ∈ E, 1 - ε < ‖ξ‖) ∧ (∃ ξ ∈ E, dist ξ ζ₁ < ε) ∧ (∃ ξ ∈ E, dist ξ ζ₂ < ε) ∧
      ∀ ξ ∈ E, ‖g ξ‖ < ε) :
    ∀ ξ ∈ ball (0:ℂ) 1, g ξ = 0 := by
  obtain ⟨M', hM'1, hM'⟩ : ∃ M' : ℝ, 1 ≤ M' ∧ ∀ ξ ∈ ball (0:ℂ) 1, ‖g ξ‖ ≤ M' :=
    ⟨max M 1, le_max_right _ _, fun ξ hξ => (hM ξ hξ).trans (le_max_left _ _)⟩
  have hM'0 : 0 < M' := by linarith
  have hd : 0 < ‖ζ₂ - ζ₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  obtain ⟨k, hk2, hkd⟩ : ∃ k : ℕ, 2 ≤ k ∧ 2 * Real.pi / k < ‖ζ₂ - ζ₁‖ := by
    refine ⟨⌈2 * Real.pi / ‖ζ₂ - ζ₁‖⌉₊ + 2, by omega, ?_⟩
    have h1 : 2 * Real.pi / ‖ζ₂ - ζ₁‖ ≤ ⌈2 * Real.pi / ‖ζ₂ - ζ₁‖⌉₊ := Nat.le_ceil _
    rw [div_lt_iff₀ (by positivity)]
    push_cast
    have := (div_le_iff₀ hd).mp h1
    nlinarith [Real.pi_pos]
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  obtain ⟨ω, hω⟩ : ∃ ω : ℂ, ω = Complex.exp (2 * Real.pi * Complex.I / k) := ⟨_, rfl⟩
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hωn : ‖ω‖ = 1 := by
    rw [hω, show (2 * Real.pi * Complex.I / k : ℂ) = ((2 * Real.pi / k : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hω1 : ‖1 - ω‖ < ‖ζ₂ - ζ₁‖ := by
    rw [hω, show (2 * Real.pi * Complex.I / k : ℂ) = Complex.I * ((2 * Real.pi / k : ℝ) : ℂ) by
      push_cast; ring, norm_sub_rev]
    refine lt_of_le_of_lt Real.norm_exp_I_mul_ofReal_sub_one_le ?_
    rw [Real.norm_of_nonneg (by positivity)]
    exact hkd
  have hωk : ω ^ k = 1 := by
    rw [hω, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hk0]
    exact Complex.exp_two_pi_mul_I
  have hζω : ‖ζ₂ - ω * ζ₂‖ = ‖1 - ω‖ := by
    rw [show ζ₂ - ω * ζ₂ = (1 - ω) * ζ₂ by ring, norm_mul, h₂, mul_one]
  have hne₂ : ζ₁ ≠ ω * ζ₂ := by
    intro h
    have : ‖ζ₂ - ζ₁‖ = ‖1 - ω‖ := by rw [h, hζω]
    linarith
  have hωζ₂ : ‖ω * ζ₂‖ = 1 := by rw [norm_mul, hωn, h₂, mul_one]
  have hN₁ : 0 < Complex.normSq (ζ₂ - ζ₁) := Complex.normSq_pos.mpr (sub_ne_zero.mpr hne.symm)
  have hN₂ : 0 < Complex.normSq (ζ₁ - ω * ζ₂) := Complex.normSq_pos.mpr (sub_ne_zero.mpr hne₂)
  have hN₃ : Complex.normSq (ζ₂ - ω * ζ₂) < Complex.normSq (ζ₂ - ζ₁) := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hζω]
    exact pow_lt_pow_left₀ hω1 (norm_nonneg _) two_ne_zero
  obtain ⟨δ, hδpos, hδ1, hδ2, hδ3⟩ : ∃ δ > 0, δ ≤ Complex.normSq (ζ₂ - ζ₁) / 2 ∧
      δ ≤ Complex.normSq (ζ₁ - ω * ζ₂) / 2 ∧
      δ ≤ (Complex.normSq (ζ₂ - ζ₁) - Complex.normSq (ζ₂ - ω * ζ₂)) / 2 := by
    refine ⟨min (Complex.normSq (ζ₂ - ζ₁) / 2) (min (Complex.normSq (ζ₁ - ω * ζ₂) / 2)
      ((Complex.normSq (ζ₂ - ζ₁) - Complex.normSq (ζ₂ - ω * ζ₂)) / 2)), ?_, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
    exact lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hσ₁ : (ζ₁ * (starRingEnd ℂ) (ζ₂ - ζ₁)).re ≤ -δ := by
    rw [map_sub, mul_sub, Complex.sub_re, re_mul_conj_unit h₁ h₂, re_mul_conj_unit h₁ h₁,
      sub_self, Complex.normSq_zero, ← Complex.normSq_neg (ζ₁ - ζ₂), neg_sub]
    linarith
  have hσ₂ : δ ≤ (ζ₂ * (starRingEnd ℂ) (ζ₂ - ζ₁)).re := by
    rw [map_sub, mul_sub, Complex.sub_re, re_mul_conj_unit h₂ h₂, re_mul_conj_unit h₂ h₁,
      sub_self, Complex.normSq_zero]
    linarith
  have hσ₁' : (ζ₁ * (starRingEnd ℂ) (ω * ζ₂ - ζ₁)).re ≤ -δ := by
    rw [map_sub, mul_sub, Complex.sub_re, re_mul_conj_unit h₁ hωζ₂, re_mul_conj_unit h₁ h₁,
      sub_self, Complex.normSq_zero]
    linarith
  have hσ₂' : δ ≤ (ζ₂ * (starRingEnd ℂ) (ω * ζ₂ - ζ₁)).re := by
    rw [map_sub, mul_sub, Complex.sub_re, re_mul_conj_unit h₂ hωζ₂, re_mul_conj_unit h₂ h₁]
    linarith
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℂ, κ = ζ₁ * ζ₂ := ⟨_, rfl⟩
  have hκn : ‖κ‖ = 1 := by rw [hκdef, norm_mul, h₁, h₂, mul_one]
  have hκκ : κ * (starRingEnd ℂ) κ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hκn]; norm_num
  have hρn : ∀ η : ℂ, ‖κ * (starRingEnd ℂ) η‖ = ‖η‖ := fun η => by
    rw [norm_mul, hκn, one_mul, Complex.norm_conj]
  have hωjn : ∀ (j : ℕ) (η : ℂ), ‖ω ^ j * η‖ = ‖η‖ := fun j η => by
    rw [norm_mul, norm_pow, hωn, one_pow, one_mul]
  have hρρ : ∀ η : ℂ, κ * (starRingEnd ℂ) (κ * (starRingEnd ℂ) η) = η := fun η => by
    rw [map_mul, Complex.conj_conj]
    linear_combination η * hκκ
  have hballρ : ∀ η ∈ ball (0:ℂ) 1, κ * (starRingEnd ℂ) η ∈ ball (0:ℂ) 1 := fun η hη => by
    rw [mem_ball, dist_zero_right] at hη ⊢
    rwa [hρn]
  have hballω : ∀ (j : ℕ), ∀ η ∈ ball (0:ℂ) 1, ω ^ j * η ∈ ball (0:ℂ) 1 := fun j η hη => by
    rw [mem_ball, dist_zero_right] at hη ⊢
    rwa [hωjn]
  obtain ⟨hh, hhdef⟩ : ∃ hh : ℂ → ℂ,
      hh = fun η => g η * (starRingEnd ℂ) (g (κ * (starRingEnd ℂ) η)) := ⟨_, rfl⟩
  have hhd : DifferentiableOn ℂ hh (ball 0 1) := by
    rw [hhdef]
    refine hg.mul ?_
    intro η hη
    apply DifferentiableAt.differentiableWithinAt
    have h1 : DifferentiableAt ℂ (fun y => g (κ * y)) ((starRingEnd ℂ) η) := by
      have hmem : κ * (starRingEnd ℂ) η ∈ ball (0:ℂ) 1 := hballρ η hη
      have h2 : DifferentiableAt ℂ g (κ * (starRingEnd ℂ) η) :=
        (hg _ hmem).differentiableAt (isOpen_ball.mem_nhds hmem)
      exact h2.comp _ (differentiableAt_id.const_mul κ)
    have h3 := h1.conj_conj
    rw [Complex.conj_conj] at h3
    exact h3
  have hhM : ∀ η ∈ ball (0:ℂ) 1, ‖hh η‖ ≤ M' * M' := by
    intro η hη
    rw [hhdef]
    simp only
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (hM' η hη) (hM' _ (hballρ η hη)) (norm_nonneg _) hM'0.le
  obtain ⟨P, hPdef⟩ : ∃ P : ℂ → ℂ, P = fun ξ => ∏ j ∈ Finset.range k, hh (ω ^ j * ξ) := ⟨_, rfl⟩
  have hPd : DifferentiableOn ℂ P (ball 0 1) := by
    have h1 : DifferentiableOn ℂ (∏ j ∈ Finset.range k, fun ξ => hh (ω ^ j * ξ)) (ball 0 1) := by
      apply DifferentiableOn.finsetProd
      intro j _
      exact hhd.comp (differentiableOn_id.const_mul (ω ^ j)) (fun η hη => hballω j η hη)
    have h2 : P = ∏ j ∈ Finset.range k, fun ξ => hh (ω ^ j * ξ) := by
      rw [hPdef]; funext ξ; rw [Finset.prod_apply]
    rw [h2]; exact h1
  have hPω : ∀ ξ, P (ω * ξ) = P ξ := by
    intro ξ
    rw [hPdef]
    simp only
    have := prod_shift (fun j => hh (ω ^ j * ξ)) (by
      show hh (ω ^ k * ξ) = hh (ω ^ 0 * ξ)
      rw [hωk, pow_zero])
    rw [← this]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    rw [pow_succ, mul_assoc]
  have hPωn : ∀ (n : ℕ) ξ, P (ω ^ n * ξ) = P ξ := by
    intro n
    induction n with
    | zero => intro ξ; simp
    | succ n ih => intro ξ; rw [pow_succ', mul_assoc, hPω, ih]
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = M' * (M' * M') ^ (k - 1) := ⟨_, rfl⟩
  have hCpos : 0 < C := by rw [hCdef]; positivity
  have hPsmall : ∀ ε > 0, ∀ x ∈ ball (0:ℂ) 1,
      (‖g x‖ < ε ∨ ‖g (κ * (starRingEnd ℂ) x)‖ < ε) → ‖P x‖ ≤ ε * C := by
    intro ε hε x hx hsmall
    have hk1 : k - 1 + 1 = k := by omega
    have e1 : ‖P x‖ = (∏ j ∈ Finset.range (k - 1), ‖hh (ω ^ (j + 1) * x)‖) * ‖hh (ω ^ 0 * x)‖ := by
      rw [hPdef]
      simp only
      rw [norm_prod, ← Finset.prod_range_succ' (fun j => ‖hh (ω ^ j * x)‖) (k - 1), hk1]
    have e2 : ∏ j ∈ Finset.range (k - 1), ‖hh (ω ^ (j + 1) * x)‖ ≤ (M' * M') ^ (k - 1) := by
      calc ∏ j ∈ Finset.range (k - 1), ‖hh (ω ^ (j + 1) * x)‖
          ≤ ∏ _j ∈ Finset.range (k - 1), (M' * M') :=
            Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => hhM _ (hballω _ x hx))
        _ = (M' * M') ^ (k - 1) := by rw [Finset.prod_const, Finset.card_range]
    have e3 : ‖hh (ω ^ 0 * x)‖ ≤ ε * M' := by
      rw [pow_zero, one_mul, hhdef]
      simp only
      rw [norm_mul, Complex.norm_conj]
      rcases hsmall with h | h
      · exact mul_le_mul h.le (hM' _ (hballρ x hx)) (norm_nonneg _) hε.le
      · rw [mul_comm]
        exact mul_le_mul h.le (hM' x hx) (norm_nonneg _) hε.le
    rw [e1, hCdef]
    calc (∏ j ∈ Finset.range (k - 1), ‖hh (ω ^ (j + 1) * x)‖) * ‖hh (ω ^ 0 * x)‖
        ≤ (M' * M') ^ (k - 1) * (ε * M') :=
          mul_le_mul e2 e3 (norm_nonneg _) (by positivity)
      _ = ε * (M' * (M' * M') ^ (k - 1)) := by ring
  have hPzero : ∀ ξ₀ ∈ ball (0:ℂ) 1, P ξ₀ = 0 := by
    intro ξ₀ hξ₀
    by_contra hP0
    have hPpos : 0 < ‖P ξ₀‖ := norm_pos_iff.mpr hP0
    have hξ₀n : ‖ξ₀‖ < 1 := by rwa [mem_ball, dist_zero_right] at hξ₀
    obtain ⟨ε, hεpos, hε1, hε2, hε3⟩ : ∃ ε > 0, 2 * ε < δ ∧ ε < 1 - ‖ξ₀‖ ∧ ε * C < ‖P ξ₀‖ := by
      refine ⟨min (δ / 4) (min ((1 - ‖ξ₀‖) / 2) (‖P ξ₀‖ / (2 * C))), ?_, ?_, ?_, ?_⟩
      · exact lt_min (by linarith) (lt_min (by linarith) (by positivity))
      · have := min_le_left (δ / 4) (min ((1 - ‖ξ₀‖) / 2) (‖P ξ₀‖ / (2 * C)))
        linarith
      · have := (min_le_right (δ / 4) (min ((1 - ‖ξ₀‖) / 2) (‖P ξ₀‖ / (2 * C)))).trans
          (min_le_left _ _)
        linarith
      · have h1 := (min_le_right (δ / 4) (min ((1 - ‖ξ₀‖) / 2) (‖P ξ₀‖ / (2 * C)))).trans
          (min_le_right _ _)
        calc min (δ / 4) (min ((1 - ‖ξ₀‖) / 2) (‖P ξ₀‖ / (2 * C))) * C
            ≤ ‖P ξ₀‖ / (2 * C) * C := mul_le_mul_of_nonneg_right h1 hCpos.le
          _ = ‖P ξ₀‖ / 2 := by field_simp
          _ < ‖P ξ₀‖ := by linarith
    have hε_lt_one : ε < 1 := by linarith [norm_nonneg ξ₀]
    obtain ⟨E, hEc, hEp, hEb, hEn, hE1, hE2, hEg⟩ := hE ε hεpos
    obtain ⟨e₁, he₁E, he₁⟩ := exists_fixed_point h₁ h₂ hne hEp hε1 hσ₁ hσ₂ hE1 hE2
    obtain ⟨e₂, he₂E, he₂⟩ := exists_fixed_point h₁ hωζ₂ hne₂ hEp hε1 hσ₁' hσ₂' hE1 hE2
    rw [← hκdef] at he₁
    have he₂' : ω * (κ * (starRingEnd ℂ) e₂) = e₂ := by
      rw [hκdef]; linear_combination he₂
    obtain ⟨X, hXdef⟩ : ∃ X : Set ℂ, X = E ∪ (fun η => κ * (starRingEnd ℂ) η) '' E := ⟨_, rfl⟩
    have hρc : Continuous fun η : ℂ => κ * (starRingEnd ℂ) η :=
      continuous_const.mul Complex.continuous_conj
    have hXc : IsCompact X := by rw [hXdef]; exact hEc.union (hEc.image hρc)
    have hXp : IsPreconnected X := by
      rw [hXdef]
      exact IsPreconnected.union e₁ he₁E ⟨e₁, he₁E, he₁⟩ hEp (hEp.image _ hρc.continuousOn)
    have hXball : ∀ x ∈ X, x ∈ ball (0:ℂ) 1 ∧ 1 - ε < ‖x‖ ∧
        (‖g x‖ < ε ∨ ‖g (κ * (starRingEnd ℂ) x)‖ < ε) := by
      intro x hx
      rw [hXdef] at hx
      rcases hx with hx | ⟨e, he, rfl⟩
      · exact ⟨hEb hx, hEn x hx, Or.inl (hEg x hx)⟩
      · refine ⟨hballρ e (hEb he), by rw [hρn]; exact hEn e he, Or.inr ?_⟩
        rw [hρρ]; exact hEg e he
    obtain ⟨s, hsdef⟩ : ∃ s : ℕ → Set ℂ, s = fun n => (fun η => ω ^ n * η) '' X := ⟨_, rfl⟩
    have hsp : ∀ n, IsPreconnected (s n) := fun n => by
      rw [hsdef]; exact hXp.image _ (continuous_const.mul continuous_id).continuousOn
    have hsc : ∀ n, IsCompact (s n) := fun n => by
      rw [hsdef]; exact hXc.image (continuous_const.mul continuous_id)
    have he₂X : e₂ ∈ X := by rw [hXdef]; exact Or.inl he₂E
    have hρe₂X : κ * (starRingEnd ℂ) e₂ ∈ X := by rw [hXdef]; exact Or.inr ⟨e₂, he₂E, rfl⟩
    have hchain : ∀ n, (s n ∩ s (Order.succ n)).Nonempty := by
      intro n
      refine ⟨ω ^ n * e₂, ?_, ?_⟩
      · rw [hsdef]; exact ⟨e₂, he₂X, rfl⟩
      · rw [hsdef]
        refine ⟨κ * (starRingEnd ℂ) e₂, hρe₂X, ?_⟩
        show ω ^ (n + 1) * (κ * (starRingEnd ℂ) e₂) = ω ^ n * e₂
        rw [pow_succ, mul_assoc, he₂']
    have hKp : IsPreconnected (⋃ n, s n) := IsPreconnected.iUnion_of_chain hsp hchain
    have hsmod : ∀ n, s n = s (n % k) := fun n => by
      rw [hsdef]; simp only; rw [pow_eq_pow_mod n hωk]
    have hKeq : (⋃ n, s n) = ⋃ j ∈ Finset.range k, s j := by
      ext z
      simp only [mem_iUnion, Finset.mem_range]
      constructor
      · rintro ⟨n, hn⟩
        exact ⟨n % k, Nat.mod_lt _ (by omega), by rwa [← hsmod]⟩
      · rintro ⟨j, -, hj⟩
        exact ⟨j, hj⟩
    have hKc : IsCompact (⋃ n, s n) := by
      rw [hKeq]; exact (Finset.range k).isCompact_biUnion (fun j _ => hsc j)
    have hKmem : ∀ z ∈ ⋃ n, s n, ∃ n, ∃ x ∈ X, z = ω ^ n * x := by
      intro z hz
      obtain ⟨n, hn⟩ := mem_iUnion.mp hz
      rw [hsdef] at hn
      obtain ⟨x, hx, rfl⟩ := hn
      exact ⟨n, x, hx, rfl⟩
    have hKball : (⋃ n, s n) ⊆ ball (0:ℂ) 1 := by
      intro z hz
      obtain ⟨n, x, hx, rfl⟩ := hKmem z hz
      exact hballω n x (hXball x hx).1
    have hKnorm : ∀ z ∈ ⋃ n, s n, 1 - ε < ‖z‖ := by
      intro z hz
      obtain ⟨n, x, hx, rfl⟩ := hKmem z hz
      rw [hωjn]; exact (hXball x hx).2.1
    have hK0 : (0:ℂ) ∉ ⋃ n, s n := by
      intro h
      have := hKnorm 0 h
      rw [norm_zero] at this
      linarith
    have hKne : (⋃ n, s n).Nonempty := ⟨ω ^ 0 * e₂, mem_iUnion.mpr ⟨0, by rw [hsdef]; exact ⟨e₂, he₂X, rfl⟩⟩⟩
    have hKinv : ∀ ξ ∈ ⋃ n, s n, ω * ξ ∈ ⋃ n, s n := by
      intro z hz
      obtain ⟨n, x, hx, rfl⟩ := hKmem z hz
      refine mem_iUnion.mpr ⟨n + 1, ?_⟩
      rw [hsdef]
      exact ⟨x, hx, by simp only; rw [pow_succ', mul_assoc]⟩
    have hKP : ∀ z ∈ ⋃ n, s n, ‖P z‖ ≤ ε * C := by
      intro z hz
      obtain ⟨n, x, hx, rfl⟩ := hKmem z hz
      rw [hPωn]
      exact hPsmall ε hεpos x (hXball x hx).1 (hXball x hx).2.2
    have hWb : Bornology.IsBounded (connectedComponentIn (⋃ n, s n)ᶜ 0) :=
      bounded_component_of_rot hKc hKp hKne hKball hK0 hk2 hω hKinv
    obtain ⟨zmax, hzmax, hmax⟩ := hKc.exists_isMaxOn hKne continuous_norm.continuousOn
    have hRlt : ‖zmax‖ < 1 := by
      have := hKball hzmax
      rwa [mem_ball, dist_zero_right] at this
    have hWsub : connectedComponentIn (⋃ n, s n)ᶜ 0 ⊆ closedBall 0 ‖zmax‖ := by
      intro p hp
      rw [mem_closedBall, dist_zero_right]
      by_contra hlt
      push Not at hlt
      have hΩ : IsPreconnected {z : ℂ | ‖zmax‖ < ‖z‖} :=
        isPreconnected_compl_closedBall (norm_nonneg _)
      have hΩK : {z : ℂ | ‖zmax‖ < ‖z‖} ⊆ (⋃ n, s n)ᶜ := fun z hz hzK => by
        have h1 : ‖z‖ ≤ ‖zmax‖ := hmax hzK
        have h2 : ‖zmax‖ < ‖z‖ := hz
        linarith
      have hsub := hΩ.subset_connectedComponentIn hlt hΩK
      rw [← connectedComponentIn_eq hp] at hsub
      obtain ⟨B, hB⟩ := hWb.subset_closedBall 0
      have hmem : ((|B| + 2 : ℝ) : ℂ) ∈ {z : ℂ | ‖zmax‖ < ‖z‖} := by
        show ‖zmax‖ < ‖((|B| + 2 : ℝ) : ℂ)‖
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        linarith [abs_nonneg B]
      have := hB (hsub hmem)
      rw [mem_closedBall, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)] at this
      linarith [le_abs_self B]
    have hclsub : closure (connectedComponentIn (⋃ n, s n)ᶜ 0) ⊆ ball (0:ℂ) 1 := by
      intro p hp
      rcases closure_component_subset hKc.isClosed 0 hp with h | h
      · have := hWsub h
        rw [mem_closedBall, dist_zero_right] at this
        rw [mem_ball, dist_zero_right]
        linarith
      · exact hKball h
    have hξ₀W : ξ₀ ∈ connectedComponentIn (⋃ n, s n)ᶜ 0 := by
      have hcb : closedBall (0:ℂ) (1 - ε) ⊆ (⋃ n, s n)ᶜ := by
        intro z hz hzK
        have := hKnorm z hzK
        rw [mem_closedBall, dist_zero_right] at hz
        linarith
      refine (convex_closedBall (0:ℂ) (1 - ε)).isPreconnected.subset_connectedComponentIn
        ?_ hcb ?_
      · rw [mem_closedBall, dist_self]; linarith
      · rw [mem_closedBall, dist_zero_right]; linarith
    have hdc : DiffContOnCl ℂ P (connectedComponentIn (⋃ n, s n)ᶜ 0) :=
      (hPd.mono hclsub).diffContOnCl
    have hbound := Complex.norm_le_of_forall_mem_frontier_norm_le hWb hdc
      (fun z hz => hKP z (frontier_component_subset hKc.isClosed 0 hz)) (subset_closure hξ₀W)
    linarith
  intro ξ₁ hξ₁
  by_contra hgξ₁
  have hga : AnalyticOnNhd ℂ g (ball 0 1) := hg.analyticOnNhd isOpen_ball
  have h0ball : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self one_pos
  have hiso : ∀ᶠ z in 𝓝[≠] (0:ℂ), g z ≠ 0 := by
    rcases (hga 0 h0ball).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      exact hgξ₁ (hga.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball (0:ℂ) 1).isPreconnected h0ball h hξ₁)
    · exact h
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hiso
  obtain ⟨r, hr, hiso⟩ := hiso
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = min r 1 / 2 := ⟨_, rfl⟩
  have htpos : 0 < t := by rw [htdef]; exact half_pos (lt_min hr one_pos)
  have htr : t < r := by rw [htdef]; linarith [min_le_left r 1, lt_min hr one_pos]
  have ht1 : t < 1 := by rw [htdef]; linarith [min_le_right r 1, lt_min hr one_pos]
  have htn : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg htpos.le]
  have hgne : ∀ η : ℂ, ‖η‖ = t → g η ≠ 0 := by
    intro η hη
    apply hiso
    · rw [dist_zero_right, hη]; exact htr
    · intro h0
      rw [h0, norm_zero] at hη
      exact htpos.ne hη
  have htball : (t : ℂ) ∈ ball (0:ℂ) 1 := by rw [mem_ball, dist_zero_right, htn]; exact ht1
  have hPt := hPzero (t : ℂ) htball
  rw [hPdef] at hPt
  simp only at hPt
  rw [Finset.prod_eq_zero_iff] at hPt
  obtain ⟨j, -, hj⟩ := hPt
  rw [hhdef] at hj
  simp only at hj
  rcases mul_eq_zero.mp hj with h | h
  · exact hgne _ (by rw [hωjn, htn]) h
  · rw [map_eq_zero] at h
    exact hgne _ (by rw [hρn, hωjn, htn]) h

end JS
namespace JS
open Complex Metric Set Filter Topology

/-- Data of a Riemann map of a bounded complementary component of a Jordan curve. -/
structure RData (c : Circle → ℂ) (a : ℂ) (f φ : ℂ → ℂ) : Prop where
  hc : Continuous c
  hinj : Function.Injective c
  ha : a ∉ range c
  hbd : Bornology.IsBounded (comp c a)
  hfd : DifferentiableOn ℂ f (comp c a)
  hfi : InjOn f (comp c a)
  hfim : f '' comp c a = ball 0 1
  hfa : f a = 0
  hfd' : ∀ z ∈ comp c a, deriv f z ≠ 0
  hφ : φ = Function.invFunOn f (comp c a)

namespace RData
variable {c : Circle → ℂ} {a : ℂ} {f φ : ℂ → ℂ}

theorem hJ (D : RData c a f φ) : IsClosed (range c) := (isCompact_range D.hc).isClosed

theorem hUo (D : RData c a f φ) : IsOpen (comp c a) := D.hJ.isOpen_compl.connectedComponentIn

theorem hUp (_D : RData c a f φ) : IsPreconnected (comp c a) := isPreconnected_connectedComponentIn

theorem haU (D : RData c a f φ) : a ∈ comp c a := mem_connectedComponentIn D.ha

theorem hfr (D : RData c a f φ) : frontier (comp c a) = range c :=
  frontier_component_eq D.hc D.hinj D.ha

theorem hUJ (_D : RData c a f φ) {z : ℂ} (hz : z ∈ comp c a) : z ∉ range c :=
  connectedComponentIn_subset _ _ hz

theorem hJU (D : RData c a f φ) {z : ℂ} (hz : z ∈ range c) : z ∉ comp c a :=
  fun h => D.hUJ h hz

theorem hcl (D : RData c a f φ) : closure (comp c a) = comp c a ∪ range c := by
  rw [closure_eq_interior_union_frontier, D.hUo.interior_eq, D.hfr]

theorem hJcl (D : RData c a f φ) {z : ℂ} (hz : z ∈ range c) : z ∈ closure (comp c a) := by
  rw [D.hcl]; exact Or.inr hz

theorem hfball (D : RData c a f φ) {z : ℂ} (hz : z ∈ comp c a) : f z ∈ ball (0:ℂ) 1 := by
  rw [← D.hfim]; exact mem_image_of_mem f hz

theorem hfn (D : RData c a f φ) {z : ℂ} (hz : z ∈ comp c a) : ‖f z‖ < 1 := by
  have := D.hfball hz
  rwa [mem_ball, dist_zero_right] at this

theorem hφU (D : RData c a f φ) {ζ : ℂ} (hζ : ζ ∈ ball (0:ℂ) 1) : φ ζ ∈ comp c a := by
  rw [D.hφ]
  rw [← D.hfim] at hζ
  obtain ⟨z, hz, rfl⟩ := hζ
  exact Function.invFunOn_mem ⟨z, hz, rfl⟩

theorem hfφ (D : RData c a f φ) {ζ : ℂ} (hζ : ζ ∈ ball (0:ℂ) 1) : f (φ ζ) = ζ := by
  rw [D.hφ]
  rw [← D.hfim] at hζ
  obtain ⟨z, hz, rfl⟩ := hζ
  exact Function.invFunOn_eq ⟨z, hz, rfl⟩

theorem hφf (D : RData c a f φ) {z : ℂ} (hz : z ∈ comp c a) : φ (f z) = z := by
  rw [D.hφ]
  exact D.hfi.leftInvOn_invFunOn hz

theorem hφ0 (D : RData c a f φ) : φ 0 = a := by
  rw [← D.hfa]; exact D.hφf D.haU

theorem hφc (D : RData c a f φ) : ContinuousOn φ (ball 0 1) := by
  intro ζ₀ hζ₀
  apply ContinuousAt.continuousWithinAt
  rw [ContinuousAt, _root_.tendsto_nhds]
  intro s hs hmem
  have hopen : IsOpen (f '' (comp c a ∩ s)) :=
    image_open_of_injOn D.hUo D.hUp D.hfd D.hfi _ inter_subset_left (D.hUo.inter hs)
  have hζ₀mem : ζ₀ ∈ f '' (comp c a ∩ s) := ⟨φ ζ₀, ⟨D.hφU hζ₀, hmem⟩, D.hfφ hζ₀⟩
  refine mem_of_superset (hopen.mem_nhds hζ₀mem) ?_
  rintro _ ⟨z, ⟨hzU, hzs⟩, rfl⟩
  show φ (f z) ∈ s
  rw [D.hφf hzU]; exact hzs

theorem hφd (D : RData c a f φ) {ζ : ℂ} (hζ : ζ ∈ ball (0:ℂ) 1) :
    HasDerivAt φ (deriv f (φ ζ))⁻¹ ζ := by
  have h1 : ContinuousAt φ ζ := D.hφc.continuousAt (isOpen_ball.mem_nhds hζ)
  have h2 : HasStrictDerivAt f (deriv f (φ ζ)) (φ ζ) :=
    (D.hfd.analyticAt (D.hUo.mem_nhds (D.hφU hζ))).hasStrictDerivAt
  have h3 : ∀ᶠ y in 𝓝 ζ, f (φ y) = y := by
    filter_upwards [isOpen_ball.mem_nhds hζ] with y hy using D.hfφ hy
  exact (HasStrictDerivAt.of_local_left_inverse h1 h2 (D.hfd' _ (D.hφU hζ)) h3).hasDerivAt

theorem hφdiff (D : RData c a f φ) : DifferentiableOn ℂ φ (ball 0 1) :=
  fun _ hζ => (D.hφd hζ).differentiableAt.differentiableWithinAt

theorem hφinj (D : RData c a f φ) : InjOn φ (ball 0 1) := by
  intro x hx y hy hxy
  rw [← D.hfφ hx, ← D.hfφ hy, hxy]

theorem nhdsWithin_neBot (D : RData c a f φ) {z₀ : ℂ} (hz₀ : z₀ ∈ range c) :
    (𝓝[comp c a] z₀).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.mp (D.hJcl hz₀)

theorem cluster_norm (D : RData c a f φ) {z₀ : ℂ} (hz₀ : z₀ ∈ range c) {ζ : ℂ}
    (hζ : MapClusterPt ζ (𝓝[comp c a] z₀) f) : ‖ζ‖ = 1 := by
  have hζ' : ClusterPt ζ (map f (𝓝[comp c a] z₀)) := hζ
  have hle : ‖ζ‖ ≤ 1 := by
    have hmem : ζ ∈ closure (closedBall (0:ℂ) 1) := by
      rw [mem_closure_iff_clusterPt]
      refine hζ'.mono ?_
      rw [le_principal_iff, mem_map]
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact ball_subset_closedBall (D.hfball hx)
    rw [isClosed_closedBall.closure_eq, mem_closedBall, dist_zero_right] at hmem
    exact hmem
  by_contra hne
  have hlt : ‖ζ‖ < 1 := lt_of_le_of_ne hle hne
  have hζb : ζ ∈ ball (0:ℂ) 1 := by rw [mem_ball, dist_zero_right]; exact hlt
  obtain ⟨N, hN, N', hN', hNN'⟩ := sep_aux D.hUo D.hfi
    (image_open_of_injOn D.hUo D.hUp D.hfd D.hfi) (D.hφU hζb) (D.hJU hz₀)
  rw [D.hfφ hζb] at hN'
  have hmem : f '' (comp c a ∩ N) ∈ map f (𝓝[comp c a] z₀) := by
    rw [mem_map]
    filter_upwards [inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hN)] with x hx
    exact ⟨x, hx, rfl⟩
  obtain ⟨y, hyN', x, hx, rfl⟩ := Filter.inf_neBot_iff.mp hζ'.neBot hN' hmem
  exact hNN' x hx hyN'

theorem cluster_unique (D : RData c a f φ) {z₀ : ℂ} (hz₀ : z₀ ∈ range c) {ζ₁ ζ₂ : ℂ}
    (hζ₁ : MapClusterPt ζ₁ (𝓝[comp c a] z₀) f) (hζ₂ : MapClusterPt ζ₂ (𝓝[comp c a] z₀) f) :
    ζ₁ = ζ₂ := by
  by_contra hne
  have h₁ := D.cluster_norm hz₀ hζ₁
  have h₂ := D.cluster_norm hz₀ hζ₂
  obtain ⟨u, rfl⟩ := hz₀
  obtain ⟨R, hR⟩ := D.hbd.subset_ball a
  have hgd : DifferentiableOn ℂ (fun ξ => φ ξ - c u) (ball 0 1) :=
    D.hφdiff.sub (differentiableOn_const _)
  have hgM : ∀ ξ ∈ ball (0:ℂ) 1, ‖φ ξ - c u‖ ≤ R + ‖a - c u‖ := by
    intro ξ hξ
    have h1 := hR (D.hφU hξ)
    rw [mem_ball, dist_eq_norm] at h1
    calc ‖φ ξ - c u‖ = ‖(φ ξ - a) + (a - c u)‖ := by ring_nf
      _ ≤ ‖φ ξ - a‖ + ‖a - c u‖ := norm_add_le _ _
      _ ≤ R + ‖a - c u‖ := by linarith
  have key := koebe hgd hgM h₁ h₂ hne ?_
  · have h0 : φ 0 - c u = 0 := key 0 (mem_ball_self one_pos)
    rw [D.hφ0] at h0
    have : a = c u := sub_eq_zero.mp h0
    exact D.ha ⟨u, this.symm⟩
  · intro ε hε
    obtain ⟨ε', hε'pos, hε'le, hε'1⟩ : ∃ ε' > 0, ε' ≤ ε ∧ ε' < 1 :=
      ⟨min ε (1 / 2), lt_min hε (by norm_num), min_le_left _ _,
        lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
    have hcomp : IsCompact (φ '' closedBall (0:ℂ) (1 - ε')) :=
      (isCompact_closedBall _ _).image_of_continuousOn
        (D.hφc.mono (closedBall_subset_ball (by linarith)))
    have hcne : (φ '' closedBall (0:ℂ) (1 - ε')).Nonempty :=
      ⟨φ 0, 0, mem_closedBall_self (by linarith), rfl⟩
    have hnotin : c u ∉ φ '' closedBall (0:ℂ) (1 - ε') := by
      rintro ⟨ξ, hξ, hξe⟩
      have := D.hφU (closedBall_subset_ball (by linarith) hξ)
      rw [hξe] at this
      exact D.hJU ⟨u, rfl⟩ this
    have hd₀ : 0 < infDist (c u) (φ '' closedBall (0:ℂ) (1 - ε')) :=
      (hcomp.isClosed.notMem_iff_infDist_pos hcne).mp hnotin
    obtain ⟨η, hη, hulc⟩ := ulc D.hc D.hinj u
      (lt_min hε'pos hd₀ : 0 < min ε' (infDist (c u) (φ '' closedBall (0:ℂ) (1 - ε'))))
    have hpt : ∀ ζ : ℂ, MapClusterPt ζ (𝓝[comp c a] (c u)) f →
        ∃ x ∈ comp c a, dist x (c u) < η ∧ dist (f x) ζ < ε' := by
      intro ζ hζ
      have hζ' : ClusterPt ζ (map f (𝓝[comp c a] (c u))) := hζ
      have hmem : f '' (comp c a ∩ ball (c u) η) ∈ map f (𝓝[comp c a] (c u)) := by
        rw [mem_map]
        filter_upwards [inter_mem self_mem_nhdsWithin
          (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hη))] with x hx
        exact ⟨x, hx, rfl⟩
      obtain ⟨y, hy, x, ⟨hxU, hxb⟩, rfl⟩ :=
        Filter.inf_neBot_iff.mp hζ'.neBot (ball_mem_nhds ζ hε'pos) hmem
      exact ⟨x, hxU, mem_ball.mp hxb, mem_ball.mp hy⟩
    obtain ⟨x, hxU, hxη, hxζ⟩ := hpt ζ₁ hζ₁
    obtain ⟨y, hyU, hyη, hyζ⟩ := hpt ζ₂ hζ₂
    have hcompx : connectedComponentIn (range c)ᶜ x = comp c a := (connectedComponentIn_eq hxU).symm
    obtain ⟨E', hE'o, hE'p, hxE', hyE', hE'sub, hE'ball⟩ := hulc x y (D.hUJ hxU)
      (by rw [hcompx]; exact hyU) hxη hyη
    rw [hcompx] at hE'sub
    have hE'pc : IsPathConnected E' := (hE'o.isConnected_iff_isPathConnected).mp ⟨⟨x, hxE'⟩, hE'p⟩
    obtain ⟨γ, hγ⟩ := hE'pc.joinedIn x hxE' y hyE'
    have hrange : range γ ⊆ E' := by rintro _ ⟨t, rfl⟩; exact hγ t
    have hrangeU : range γ ⊆ comp c a := hrange.trans hE'sub
    refine ⟨f '' range γ, (isCompact_range γ.continuous).image_of_continuousOn
      (D.hfd.continuousOn.mono hrangeU),
      (isConnected_range γ.continuous).isPreconnected.image _ (D.hfd.continuousOn.mono hrangeU),
      ?_, ?_, ⟨f x, ⟨x, ⟨0, γ.source⟩, rfl⟩, lt_of_lt_of_le hxζ hε'le⟩,
      ⟨f y, ⟨y, ⟨1, γ.target⟩, rfl⟩, lt_of_lt_of_le hyζ hε'le⟩, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact D.hfball (hrangeU hp)
    · rintro _ ⟨p, hp, rfl⟩
      have hpb := hE'ball (hrange hp)
      rw [mem_ball] at hpb
      have hpd : dist p (c u) < infDist (c u) (φ '' closedBall (0:ℂ) (1 - ε')) :=
        lt_of_lt_of_le hpb (min_le_right _ _)
      by_contra hle
      push Not at hle
      have hmem : p ∈ φ '' closedBall (0:ℂ) (1 - ε') := by
        refine ⟨f p, ?_, D.hφf (hrangeU hp)⟩
        rw [mem_closedBall, dist_zero_right]
        linarith
      have := infDist_le_dist_of_mem (x := c u) hmem
      rw [dist_comm] at this
      linarith
    · rintro _ ⟨p, hp, rfl⟩
      have hpb := hE'ball (hrange hp)
      rw [mem_ball, dist_eq_norm] at hpb
      show ‖φ (f p) - c u‖ < ε
      rw [D.hφf (hrangeU hp)]
      exact lt_of_lt_of_le hpb ((min_le_left _ _).trans hε'le)

theorem exists_lim (D : RData c a f φ) {z₀ : ℂ} (hz₀ : z₀ ∈ range c) :
    ∃ ζ, Tendsto f (𝓝[comp c a] z₀) (𝓝 ζ) := by
  have hne : (𝓝[comp c a] z₀).NeBot := D.nhdsWithin_neBot hz₀
  have hev : ∀ᶠ x in 𝓝[comp c a] z₀, f x ∈ closedBall (0:ℂ) 1 := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact ball_subset_closedBall (D.hfball hx)
  have hle : map f (𝓝[comp c a] z₀) ≤ 𝓟 (closedBall (0:ℂ) 1) := by
    rw [le_principal_iff, mem_map]; exact hev
  obtain ⟨ζ, -, hζ⟩ := (isCompact_closedBall (0:ℂ) 1).exists_clusterPt hle
  refine ⟨ζ, (isCompact_closedBall (0:ℂ) 1).tendsto_nhds_of_unique_mapClusterPt hev ?_⟩
  intro x _ hx
  exact D.cluster_unique hz₀ hx hζ

end RData

end JS
namespace JS
open Complex Metric Set Filter Topology

/-- The boundary extension of the Riemann map. -/
noncomputable def Ψ (c : Circle → ℂ) (a : ℂ) (f : ℂ → ℂ) : ℂ → ℂ := extendFrom (comp c a) f

namespace RData
variable {c : Circle → ℂ} {a : ℂ} {f φ : ℂ → ℂ}

theorem hΨc (D : RData c a f φ) : ContinuousOn (Ψ c a f) (closure (comp c a)) := by
  refine continuousOn_extendFrom Subset.rfl (fun x hx => ?_)
  rw [D.hcl] at hx
  rcases hx with hx | hx
  · exact ⟨f x, D.hfd.continuousOn x hx⟩
  · exact D.exists_lim hx

theorem hΨU (D : RData c a f φ) {z : ℂ} (hz : z ∈ comp c a) : Ψ c a f z = f z :=
  extendFrom_eq (subset_closure hz) (D.hfd.continuousOn z hz)

theorem hΨJ (D : RData c a f φ) {z : ℂ} (hz : z ∈ range c) : ‖Ψ c a f z‖ = 1 := by
  obtain ⟨ζ, hζ⟩ := D.exists_lim hz
  have h1 : Ψ c a f z = ζ := extendFrom_eq (D.hJcl hz) hζ
  have : (𝓝[comp c a] z).NeBot := D.nhdsWithin_neBot hz
  rw [h1]
  exact D.cluster_norm hz hζ.mapClusterPt

theorem hΨle (D : RData c a f φ) {z : ℂ} (hz : z ∈ closure (comp c a)) : ‖Ψ c a f z‖ ≤ 1 := by
  rw [D.hcl] at hz
  rcases hz with hz | hz
  · rw [D.hΨU hz]; exact (D.hfn hz).le
  · exact (D.hΨJ hz).le

theorem hKc (D : RData c a f φ) : IsCompact (closure (comp c a)) := D.hbd.isCompact_closure

theorem no_const_arc (D : RData c a f φ) {zs : ℂ} (hzs : zs ∈ range c) {r : ℝ} (hr : 0 < r)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) (h : ∀ z ∈ range c, dist z zs < r → Ψ c a f z = ζ) : False := by
  obtain ⟨b, hbJ, hbU⟩ : ∃ b, b ∉ range c ∧ b ∉ comp c a := by
    by_contra hcon
    push Not at hcon
    apply jordan_not_preconnected D.hc D.hinj
    have : (range c)ᶜ = comp c a :=
      Subset.antisymm (fun b hb => hcon b hb) (connectedComponentIn_subset _ _)
    rw [this]; exact D.hUp
  have hfrb : frontier (comp c b) = range c := frontier_component_eq D.hc D.hinj hbJ
  have hzcl : zs ∈ closure (comp c b) := by
    have : zs ∈ frontier (comp c b) := by rw [hfrb]; exact hzs
    exact this.1
  obtain ⟨z0, hz0W, hz0d⟩ := Metric.mem_closure_iff.mp hzcl (r / 4) (by linarith)
  have hz0J : z0 ∉ range c := connectedComponentIn_subset _ _ hz0W
  have hz0U : z0 ∉ comp c a := by
    intro h0
    apply hbU
    have e1 : comp c b = comp c z0 := connectedComponentIn_eq hz0W
    have e2 : comp c a = comp c z0 := connectedComponentIn_eq h0
    rw [e2, ← e1]
    exact mem_connectedComponentIn hbJ
  have hz0cl : z0 ∉ closure (comp c a) := by
    rw [D.hcl]
    rintro (h0 | h0)
    · exact hz0U h0
    · exact hz0J h0
  have hne0 : ∀ z ∈ closure (comp c a), z - z0 ≠ 0 := fun z hz h0 => hz0cl (by
    have : z = z0 := sub_eq_zero.mp h0
    rwa [← this])
  have hρ : (0:ℝ) < r / 2 := by linarith
  obtain ⟨x, hxb, hxU⟩ : ∃ x, x ∈ ball z0 (r / 2) ∧ x ∈ comp c a := by
    have hnb : ball z0 (r / 2) ∈ 𝓝 zs := isOpen_ball.mem_nhds (by
      rw [mem_ball]; linarith)
    exact mem_closure_iff_nhds.mp (D.hJcl hzs) _ hnb
  have hdiffΨ : DifferentiableOn ℂ (Ψ c a f) (comp c a) :=
    D.hfd.congr (fun z hz => D.hΨU hz)
  have hW₁b : Bornology.IsBounded (comp c a ∩ ball z0 (r / 2)) := D.hbd.subset inter_subset_left
  have hclW : closure (comp c a ∩ ball z0 (r / 2)) ⊆ closure (comp c a) :=
    closure_mono inter_subset_left
  have hbound : ∀ N : ℕ, ‖(Ψ c a f x - ζ) * (((r / 2 : ℝ) : ℂ) / (x - z0)) ^ N‖ ≤ 2 := by
    intro N
    have hd : DiffContOnCl ℂ (fun z => (Ψ c a f z - ζ) * (((r / 2 : ℝ) : ℂ) / (z - z0)) ^ N)
        (comp c a ∩ ball z0 (r / 2)) := by
      constructor
      · refine ((hdiffΨ.mono inter_subset_left).sub_const ζ).mul (DifferentiableOn.pow ?_ N)
        exact (differentiableOn_const _).div (differentiableOn_id.sub_const z0)
          (fun z hz => hne0 z (subset_closure hz.1))
      · refine ((D.hΨc.mono hclW).sub continuousOn_const).mul (ContinuousOn.pow ?_ N)
        exact continuousOn_const.div (continuousOn_id.sub continuousOn_const)
          (fun z hz => hne0 z (hclW hz))
    refine Complex.norm_le_of_forall_mem_frontier_norm_le hW₁b hd ?_
      (subset_closure ⟨hxU, hxb⟩)
    intro z hz
    rcases frontier_inter_subset _ _ hz with ⟨hz1, hz2⟩ | ⟨hz1, hz2⟩
    · rw [D.hfr] at hz1
      have hz2' : dist z z0 ≤ r / 2 := by
        have := closure_ball_subset_closedBall hz2
        exact mem_closedBall.mp this
      have hzz : dist z zs < r := by
        calc dist z zs ≤ dist z z0 + dist z0 zs := dist_triangle _ _ _
          _ < r := by rw [dist_comm z0 zs]; linarith
      rw [h z hz1 hzz, sub_self, zero_mul, norm_zero]
      norm_num
    · rw [frontier_ball z0 hρ.ne'] at hz2
      have hz2' : ‖z - z0‖ = r / 2 := by rw [← dist_eq_norm]; exact mem_sphere.mp hz2
      rw [norm_mul, norm_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le, hz2',
        div_self hρ.ne', one_pow, mul_one]
      calc ‖Ψ c a f z - ζ‖ ≤ ‖Ψ c a f z‖ + ‖ζ‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := by rw [hζ]; linarith [D.hΨle hz1]
        _ = 2 := by norm_num
  have hxz0 : 0 < ‖x - z0‖ := norm_pos_iff.mpr (hne0 x (subset_closure hxU))
  have hxlt : ‖x - z0‖ < r / 2 := by rw [← dist_eq_norm]; exact mem_ball.mp hxb
  have hq : 1 < (r / 2) / ‖x - z0‖ := by rw [one_lt_div hxz0]; exact hxlt
  have hD₀ : 0 < ‖Ψ c a f x - ζ‖ := by
    rw [norm_pos_iff, sub_ne_zero]
    intro heq
    have h1 := D.hfn hxU
    rw [← D.hΨU hxU, heq, hζ] at h1
    exact lt_irrefl _ h1
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 / ‖Ψ c a f x - ζ‖) hq
  have := hbound N
  rw [norm_mul, norm_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le] at this
  have h2 : 2 < ‖Ψ c a f x - ζ‖ * ((r / 2) / ‖x - z0‖) ^ N := by
    have := (div_lt_iff₀ hD₀).mp hN
    linarith
  linarith

theorem no_separation (D : RData c a f φ) {ζ : ℂ} {B₁ B₂ : Set ℂ} (hB₁ : IsClosed B₁)
    (hB₂ : IsClosed B₂) (hdisj : Disjoint B₁ B₂)
    (hcov : ∀ z ∈ closure (comp c a), Ψ c a f z = ζ → z ∈ B₁ ∪ B₂) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ range c) (hz₁B : z₁ ∈ B₁) (hz₂ : z₂ ∈ range c) (hz₂B : z₂ ∈ B₂)
    (h1 : Ψ c a f z₁ = ζ) (h2 : Ψ c a f z₂ = ζ) : False := by
  have hne₁ : B₁.Nonempty := ⟨z₁, hz₁B⟩
  have hne₂ : B₂.Nonempty := ⟨z₂, hz₂B⟩
  have hT₁o : IsOpen {p : ℂ | infDist p B₁ < infDist p B₂} :=
    isOpen_lt (continuous_infDist_pt _) (continuous_infDist_pt _)
  have hT₂o : IsOpen {p : ℂ | infDist p B₂ < infDist p B₁} :=
    isOpen_lt (continuous_infDist_pt _) (continuous_infDist_pt _)
  have hTdisj : Disjoint {p : ℂ | infDist p B₁ < infDist p B₂}
      {p : ℂ | infDist p B₂ < infDist p B₁} := by
    rw [Set.disjoint_left]
    intro p hp1 hp2
    have hp1' : infDist p B₁ < infDist p B₂ := hp1
    have hp2' : infDist p B₂ < infDist p B₁ := hp2
    linarith
  have hB₁T : B₁ ⊆ {p : ℂ | infDist p B₁ < infDist p B₂} := by
    intro p hp
    show infDist p B₁ < infDist p B₂
    rw [(hB₁.mem_iff_infDist_zero hne₁).mp hp]
    exact (hB₂.notMem_iff_infDist_pos hne₂).mp (fun h => Set.disjoint_left.mp hdisj hp h)
  have hB₂T : B₂ ⊆ {p : ℂ | infDist p B₂ < infDist p B₁} := by
    intro p hp
    show infDist p B₂ < infDist p B₁
    rw [(hB₂.mem_iff_infDist_zero hne₂).mp hp]
    exact (hB₁.notMem_iff_infDist_pos hne₁).mp (fun h => Set.disjoint_left.mp hdisj h hp)
  obtain ⟨r, hr, hrQ⟩ : ∃ r > 0, ∀ p ∈ closure (comp c a),
      p ∉ {p : ℂ | infDist p B₁ < infDist p B₂} → p ∉ {p : ℂ | infDist p B₂ < infDist p B₁} →
      r ≤ dist (Ψ c a f p) ζ := by
    have hQc : IsCompact (closure (comp c a) ∩
        ({p : ℂ | infDist p B₁ < infDist p B₂} ∪ {p : ℂ | infDist p B₂ < infDist p B₁})ᶜ) :=
      D.hKc.inter_right (hT₁o.union hT₂o).isClosed_compl
    rcases (closure (comp c a) ∩
        ({p : ℂ | infDist p B₁ < infDist p B₂} ∪ {p : ℂ | infDist p B₂ < infDist p B₁})ᶜ
        ).eq_empty_or_nonempty with hQ | hQ
    · refine ⟨1, one_pos, fun p hp h1 h2 => ?_⟩
      have : p ∈ closure (comp c a) ∩ ({p : ℂ | infDist p B₁ < infDist p B₂} ∪
          {p : ℂ | infDist p B₂ < infDist p B₁})ᶜ := ⟨hp, fun h => h.elim h1 h2⟩
      rw [hQ] at this
      exact absurd this (notMem_empty p)
    · obtain ⟨p₀, hp₀, hmin⟩ := hQc.exists_isMinOn hQ
        (f := fun p => dist (Ψ c a f p) ζ)
        (continuous_dist.comp_continuousOn
          ((D.hΨc.mono inter_subset_left).prodMk continuousOn_const))
      refine ⟨dist (Ψ c a f p₀) ζ, dist_pos.mpr ?_,
        fun p hp h1 h2 => hmin ⟨hp, fun h => h.elim h1 h2⟩⟩
      intro heq
      rcases hcov p₀ hp₀.1 heq with hb | hb
      · exact hp₀.2 (Or.inl (hB₁T hb))
      · exact hp₀.2 (Or.inr (hB₂T hb))
  have hnear : ∀ z ∈ range c, Ψ c a f z = ζ → ∀ T : Set ℂ, IsOpen T → z ∈ T →
      ∃ x ∈ comp c a, x ∈ T ∧ dist (f x) ζ < r := by
    intro z hz hzζ T hT hzT
    have hcw : ContinuousWithinAt (Ψ c a f) (closure (comp c a)) z := D.hΨc z (D.hJcl hz)
    have h3 : ∀ᶠ p in 𝓝[closure (comp c a)] z, dist (Ψ c a f p) ζ < r := by
      have := Metric.tendsto_nhds.mp hcw r hr
      rwa [hzζ] at this
    have h4 : ∀ᶠ p in 𝓝[closure (comp c a)] z, p ∈ T :=
      mem_nhdsWithin_of_mem_nhds (hT.mem_nhds hzT)
    obtain ⟨S, hSo, hzS, hSsub⟩ := _root_.mem_nhdsWithin.mp (h3.and h4)
    obtain ⟨x, hxS, hxU⟩ := mem_closure_iff.mp (D.hJcl hz) S hSo hzS
    have := hSsub ⟨hxS, subset_closure hxU⟩
    exact ⟨x, hxU, this.2, by rw [← D.hΨU hxU]; exact this.1⟩
  obtain ⟨x, hxU, hxT, hxr⟩ := hnear z₁ hz₁ h1 _ hT₁o (hB₁T hz₁B)
  obtain ⟨y, hyU, hyT, hyr⟩ := hnear z₂ hz₂ h2 _ hT₂o (hB₂T hz₂B)
  have hSball : segment ℝ (f x) (f y) ⊆ ball (0:ℂ) 1 :=
    (convex_ball _ _).segment_subset (D.hfball hxU) (D.hfball hyU)
  have hSr : segment ℝ (f x) (f y) ⊆ ball ζ r :=
    (convex_ball _ _).segment_subset (mem_ball.mpr hxr) (mem_ball.mpr hyr)
  have hΛp : IsPreconnected (φ '' segment ℝ (f x) (f y)) :=
    (convex_segment _ _).isPreconnected.image _ (D.hφc.mono hSball)
  have hΛT : φ '' segment ℝ (f x) (f y) ⊆
      {p : ℂ | infDist p B₁ < infDist p B₂} ∪ {p : ℂ | infDist p B₂ < infDist p B₁} := by
    rintro _ ⟨ξ, hξ, rfl⟩
    have hpU := D.hφU (hSball hξ)
    by_contra hnot
    have := hrQ _ (subset_closure hpU) (fun h => hnot (Or.inl h)) (fun h => hnot (Or.inr h))
    rw [D.hΨU hpU, D.hfφ (hSball hξ)] at this
    have := mem_ball.mp (hSr hξ)
    linarith
  have hxΛ : x ∈ φ '' segment ℝ (f x) (f y) := ⟨f x, left_mem_segment ℝ _ _, D.hφf hxU⟩
  have hyΛ : y ∈ φ '' segment ℝ (f x) (f y) := ⟨f y, right_mem_segment ℝ _ _, D.hφf hyU⟩
  rcases hΛp.subset_or_subset hT₁o hT₂o hTdisj hΛT with h | h
  · exact Set.disjoint_left.mp hTdisj (h hyΛ) hyT
  · exact Set.disjoint_left.mp hTdisj hxT (h hxΛ)

end RData

end JS
namespace JS
open Complex Metric Set Filter Topology

namespace RData
variable {c : Circle → ℂ} {a : ℂ} {f φ : ℂ → ℂ}

theorem level_closed (D : RData c a f φ) (ζ : ℂ) :
    IsClosed (closure (comp c a) ∩ Ψ c a f ⁻¹' {ζ}) :=
  D.hΨc.preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton

theorem level_subset (D : RData c a f φ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) {z : ℂ}
    (hz : z ∈ closure (comp c a)) (h : Ψ c a f z = ζ) : z ∈ range c := by
  rw [D.hcl] at hz
  rcases hz with hz | hz
  · exfalso
    have := D.hfn hz
    rw [← D.hΨU hz, h, hζ] at this
    exact lt_irrefl _ this
  · exact hz

theorem exists_const_arc (D : RData c a f φ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) {u₁ u₂ : Circle}
    (hne : u₁ ≠ u₂) (h1 : Ψ c a f (c u₁) = ζ) (h2 : Ψ c a f (c u₂) = ζ) :
    ∃ zs ∈ range c, ∃ r > 0, ∀ z ∈ range c, dist z zs < r → Ψ c a f z = ζ := by
  have hpi := Real.pi_pos
  obtain ⟨t₂, ht₂0, ht₂1, hu₂⟩ : ∃ t₂ : ℝ, 0 < t₂ ∧ t₂ < 2 * Real.pi ∧
      u₂ = u₁ * Circle.exp t₂ := by
    have hw := Circle.exp_arg (u₁⁻¹ * u₂)
    have h1 := Complex.neg_pi_lt_arg ((u₁⁻¹ * u₂ : Circle) : ℂ)
    have h2 := Complex.arg_le_pi ((u₁⁻¹ * u₂ : Circle) : ℂ)
    obtain ⟨t, ht⟩ : ∃ t, t = ((u₁⁻¹ * u₂ : Circle) : ℂ).arg := ⟨_, rfl⟩
    rw [← ht] at hw h1 h2
    have hv : u₂ = u₁ * Circle.exp t := by rw [hw, mul_inv_cancel_left]
    have ht0 : t ≠ 0 := by
      rintro rfl
      rw [Circle.exp_zero, mul_one] at hv
      exact hne hv.symm
    rcases lt_or_gt_of_ne ht0 with h | h
    · exact ⟨t + 2 * Real.pi, by linarith, by linarith, by rw [Circle.periodic_exp]; exact hv⟩
    · exact ⟨t, h, by linarith, hv⟩
  have hec : Continuous (fun t : ℝ => c (u₁ * Circle.exp t)) :=
    D.hc.comp (continuous_const.mul Circle.exp.continuous)
  have hsurj : ∀ z ∈ range c, ∃ t ∈ Icc (0:ℝ) (2 * Real.pi), z = c (u₁ * Circle.exp t) := by
    rintro _ ⟨v, rfl⟩
    have hw := Circle.exp_arg (u₁⁻¹ * v)
    have h1 := Complex.neg_pi_lt_arg ((u₁⁻¹ * v : Circle) : ℂ)
    have h2 := Complex.arg_le_pi ((u₁⁻¹ * v : Circle) : ℂ)
    obtain ⟨t, ht⟩ : ∃ t, t = ((u₁⁻¹ * v : Circle) : ℂ).arg := ⟨_, rfl⟩
    rw [← ht] at hw h1 h2
    have hv : v = u₁ * Circle.exp t := by rw [hw, mul_inv_cancel_left]
    rcases le_or_gt 0 t with h | h
    · exact ⟨t, ⟨h, by linarith⟩, by rw [← hv]⟩
    · exact ⟨t + 2 * Real.pi, ⟨by linarith, by linarith⟩, by rw [Circle.periodic_exp, ← hv]⟩
  have hdich : (∀ t ∈ Ioo 0 t₂, Ψ c a f (c (u₁ * Circle.exp t)) = ζ) ∨
      (∀ t ∈ Ioo t₂ (2 * Real.pi), Ψ c a f (c (u₁ * Circle.exp t)) = ζ) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨s₁, hs₁, hs₁ζ⟩, ⟨s₂, hs₂, hs₂ζ⟩⟩ := hcon
    have hLc : IsClosed (closure (comp c a) ∩ Ψ c a f ⁻¹' {ζ}) := D.level_closed ζ
    have hA₁c : IsClosed ((fun t : ℝ => c (u₁ * Circle.exp t)) ''
        (Icc 0 s₁ ∪ Icc s₂ (2 * Real.pi))) :=
      ((isCompact_Icc.union isCompact_Icc).image hec).isClosed
    have hA₂c : IsClosed ((fun t : ℝ => c (u₁ * Circle.exp t)) '' Icc s₁ s₂) :=
      (isCompact_Icc.image hec).isClosed
    refine D.no_separation (ζ := ζ)
      (B₁ := (fun t : ℝ => c (u₁ * Circle.exp t)) '' (Icc 0 s₁ ∪ Icc s₂ (2 * Real.pi)) ∩
        (closure (comp c a) ∩ Ψ c a f ⁻¹' {ζ}))
      (B₂ := (fun t : ℝ => c (u₁ * Circle.exp t)) '' Icc s₁ s₂ ∩
        (closure (comp c a) ∩ Ψ c a f ⁻¹' {ζ}))
      (hA₁c.inter hLc) (hA₂c.inter hLc) ?_ ?_ ⟨u₁, rfl⟩ ?_ ⟨u₂, rfl⟩ ?_ h1 h2
    · rw [Set.disjoint_left]
      rintro z ⟨⟨t, ht, rfl⟩, hzL⟩ ⟨⟨t', ht', hteq⟩, -⟩
      have hexp : Circle.exp t' = Circle.exp t := mul_left_cancel (D.hinj hteq)
      rw [Circle.exp_eq_exp] at hexp
      obtain ⟨m, hm⟩ := hexp
      have hm0 : m = 0 := by
        have hb1 : -(2 * Real.pi) < t' - t := by
          rcases ht with ht | ht <;> linarith [ht.1, ht.2, ht'.1, ht'.2, hs₁.1, hs₂.2]
        have hb2 : t' - t < 2 * Real.pi := by
          rcases ht with ht | ht <;> linarith [ht.1, ht.2, ht'.1, ht'.2, hs₁.1, hs₂.2]
        have h3 : (m : ℝ) * (2 * Real.pi) = t' - t := by linarith
        have h4 : -1 < (m : ℝ) := by
          by_contra hcon
          push Not at hcon
          nlinarith
        have h5 : (m : ℝ) < 1 := by
          by_contra hcon
          push Not at hcon
          nlinarith
        have h4' : (-1 : ℤ) < m := by exact_mod_cast h4
        have h5' : m < (1 : ℤ) := by exact_mod_cast h5
        omega
      rw [hm0] at hm
      have htt : t' = t := by simpa using hm
      rw [htt] at ht'
      have hL' : Ψ c a f (c (u₁ * Circle.exp t)) = ζ := hzL.2
      rcases ht with ht | ht
      · have : t = s₁ := le_antisymm ht.2 ht'.1
        rw [this] at hL'
        exact hs₁ζ hL'
      · have : t = s₂ := le_antisymm ht'.2 ht.1
        rw [this] at hL'
        exact hs₂ζ hL'
    · intro z hz hzζ
      have hzJ := D.level_subset hζ hz hzζ
      obtain ⟨t, ht, rfl⟩ := hsurj z hzJ
      rcases le_total t s₁ with h | h
      · exact Or.inl ⟨⟨t, Or.inl ⟨ht.1, h⟩, rfl⟩, hz, hzζ⟩
      · rcases le_total t s₂ with h' | h'
        · exact Or.inr ⟨⟨t, ⟨h, h'⟩, rfl⟩, hz, hzζ⟩
        · exact Or.inl ⟨⟨t, Or.inr ⟨h', ht.2⟩, rfl⟩, hz, hzζ⟩
    · exact ⟨⟨0, Or.inl ⟨le_refl _, hs₁.1.le⟩, by simp⟩, D.hJcl ⟨u₁, rfl⟩, h1⟩
    · exact ⟨⟨t₂, ⟨hs₁.2.le, hs₂.1.le⟩, by
        show c (u₁ * Circle.exp t₂) = c u₂
        rw [← hu₂]⟩, D.hJcl ⟨u₂, rfl⟩, h2⟩
  obtain ⟨α, β, hαβ, hβα, hint⟩ : ∃ α β : ℝ, α < β ∧ β - α < 2 * Real.pi ∧
      ∀ t ∈ Ioo α β, Ψ c a f (c (u₁ * Circle.exp t)) = ζ := by
    rcases hdich with h | h
    · exact ⟨0, t₂, ht₂0, by linarith, h⟩
    · exact ⟨t₂, 2 * Real.pi, ht₂1, by linarith, h⟩
  obtain ⟨ts, hts⟩ : ∃ ts : ℝ, ts = (α + β) / 2 := ⟨_, rfl⟩
  obtain ⟨us, hus⟩ : ∃ us : Circle, us = u₁ * Circle.exp ts := ⟨_, rfl⟩
  have hη : 0 < (β - α) / 2 := by linarith
  have hη' : (β - α) / 2 < Real.pi := by linarith
  obtain ⟨hαc, hαi, hαu⟩ := arc_data D.hc D.hinj us hη hη'
  have hAc : IsCompact ((fun t : ℝ => c (us * Circle.exp t)) ''
      Icc ((β - α) / 2) (2 * Real.pi - (β - α) / 2)) := isCompact_Icc.image hαc
  have hAne : ((fun t : ℝ => c (us * Circle.exp t)) ''
      Icc ((β - α) / 2) (2 * Real.pi - (β - α) / 2)).Nonempty :=
    ⟨_, ⟨(β - α) / 2, ⟨le_refl _, by linarith⟩, rfl⟩⟩
  have hd := (hAc.isClosed.notMem_iff_infDist_pos hAne).mp hαu
  refine ⟨c us, ⟨us, rfl⟩, _, hd, ?_⟩
  rintro _ ⟨v, rfl⟩ hv
  rcases circle_cover us v hη hη' with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · exfalso
    have : infDist (c us) ((fun t : ℝ => c (us * Circle.exp t)) ''
        Icc ((β - α) / 2) (2 * Real.pi - (β - α) / 2)) ≤ dist (c us) (c (us * Circle.exp t)) :=
      infDist_le_dist_of_mem ⟨t, ht, rfl⟩
    rw [dist_comm] at this
    linarith
  · have : us * Circle.exp t = u₁ * Circle.exp (ts + t) := by
      rw [hus, Circle.exp_add, mul_assoc]
    rw [this]
    apply hint
    constructor
    · rw [hts]; linarith [ht.1]
    · rw [hts]; linarith [ht.2]

theorem hΨinj (D : RData c a f φ) : InjOn (Ψ c a f) (closure (comp c a)) := by
  intro z hz w hw hzw
  rw [D.hcl] at hz hw
  rcases hz with hz | hz <;> rcases hw with hw | hw
  · rw [D.hΨU hz, D.hΨU hw] at hzw
    exact D.hfi hz hw hzw
  · exfalso
    have h1 := D.hfn hz
    rw [← D.hΨU hz, hzw, D.hΨJ hw] at h1
    exact lt_irrefl _ h1
  · exfalso
    have h1 := D.hfn hw
    rw [← D.hΨU hw, ← hzw, D.hΨJ hz] at h1
    exact lt_irrefl _ h1
  · by_contra hne
    obtain ⟨u₁, rfl⟩ := hz
    obtain ⟨u₂, rfl⟩ := hw
    have hune : u₁ ≠ u₂ := fun h => hne (by rw [h])
    obtain ⟨zs, hzs, r, hr, hconst⟩ := D.exists_const_arc (D.hΨJ ⟨u₂, rfl⟩) hune hzw rfl
    exact D.no_const_arc hzs hr (D.hΨJ ⟨u₂, rfl⟩) hconst

end RData

theorem core {c : Circle → ℂ} (hc : Continuous c) (hinj : Function.Injective c) {a : ℂ}
    (ha : a ∉ range c) (hbd : Bornology.IsBounded (comp c a)) :
    ∃ Φ : ℂ → ℂ, ContinuousOn Φ (closedBall 0 1) ∧ InjOn Φ (closedBall 0 1) ∧
      Φ '' closedBall 0 1 = closure (comp c a) ∧ Φ '' ball 0 1 = comp c a ∧
      Φ '' sphere 0 1 = range c ∧ Φ 0 = a ∧ DifferentiableOn ℂ Φ (ball 0 1) ∧
      deriv Φ 0 ≠ 0 := by
  obtain ⟨f, ⟨hfd, hfi, hfm, hfa, hfd'⟩, hfim⟩ := riemann_map hc hinj ha hbd
  have D : RData c a f (Function.invFunOn f (comp c a)) :=
    ⟨hc, hinj, ha, hbd, hfd, hfi, hfim, hfa, hfd', rfl⟩
  have hKc := D.hKc
  have himg : Ψ c a f '' closure (comp c a) = closedBall 0 1 := by
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      rw [mem_closedBall, dist_zero_right]
      exact D.hΨle hz
    · have hcl : IsClosed (Ψ c a f '' closure (comp c a)) :=
        (hKc.image_of_continuousOn D.hΨc).isClosed
      have hsub : ball (0:ℂ) 1 ⊆ Ψ c a f '' closure (comp c a) := by
        intro ζ hζ
        exact ⟨_, subset_closure (D.hφU hζ), by rw [D.hΨU (D.hφU hζ), D.hfφ hζ]⟩
      rw [← closure_ball (0:ℂ) one_ne_zero]
      exact closure_minimal hsub hcl
  have : CompactSpace (closure (comp c a)) := isCompact_iff_compactSpace.mp hKc
  have : Nonempty (closure (comp c a)) := ⟨⟨a, subset_closure D.haU⟩⟩
  obtain ⟨α, hαdef⟩ : ∃ α : closure (comp c a) → ℂ,
      α = fun x : closure (comp c a) => Ψ c a f (x : ℂ) := ⟨_, rfl⟩
  have hαc : Continuous α := by
    rw [hαdef]; exact continuousOn_iff_continuous_domRestrict.mp D.hΨc
  have hαi : Function.Injective α := fun x y h => by
    rw [hαdef] at h
    exact Subtype.ext (D.hΨinj x.2 y.2 h)
  have hrange : range α = closedBall 0 1 := by
    rw [← himg, hαdef]
    ext ζ
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨x, x.2, rfl⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨⟨z, hz⟩, rfl⟩
  have hinvc := continuousOn_invFun_of_compact hαc hαi
  rw [hrange] at hinvc
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : ℂ → ℂ,
      Φ = fun ζ => ((Function.invFun α ζ : closure (comp c a)) : ℂ) := ⟨_, rfl⟩
  have hΦc : ContinuousOn Φ (closedBall 0 1) := by
    rw [hΦdef]; exact continuous_subtype_val.comp_continuousOn hinvc
  have hΦK : ∀ ζ, Φ ζ ∈ closure (comp c a) := fun ζ => by rw [hΦdef]; exact (Function.invFun α ζ).2
  have hΨΦ : ∀ ζ ∈ closedBall (0:ℂ) 1, Ψ c a f (Φ ζ) = ζ := by
    intro ζ hζ
    rw [← hrange] at hζ
    have h3 : α (Function.invFun α ζ) = ζ := Function.invFun_eq hζ
    have h4 : α (Function.invFun α ζ) =
        Ψ c a f ((Function.invFun α ζ : closure (comp c a)) : ℂ) := by rw [hαdef]
    rw [hΦdef]
    show Ψ c a f ((Function.invFun α ζ : closure (comp c a)) : ℂ) = ζ
    rw [← h4]
    exact h3
  have hΦΨ : ∀ z (hz : z ∈ closure (comp c a)), Φ (Ψ c a f z) = z := by
    intro z hz
    have := Function.leftInverse_invFun hαi ⟨z, hz⟩
    rw [hΦdef]
    have h2 : α ⟨z, hz⟩ = Ψ c a f z := by rw [hαdef]
    rw [← h2]
    show ((Function.invFun α (α ⟨z, hz⟩) : closure (comp c a)) : ℂ) = z
    rw [this]
  have hΦball : ∀ ζ ∈ ball (0:ℂ) 1, Φ ζ ∈ comp c a := by
    intro ζ hζ
    have h1 := hΦK ζ
    rw [D.hcl] at h1
    rcases h1 with h1 | h1
    · exact h1
    · exfalso
      have h2 := D.hΨJ h1
      rw [hΨΦ ζ (ball_subset_closedBall hζ)] at h2
      rw [mem_ball, dist_zero_right] at hζ
      linarith
  have hΦsph : ∀ ζ ∈ sphere (0:ℂ) 1, Φ ζ ∈ range c := by
    intro ζ hζ
    have h1 := hΦK ζ
    rw [D.hcl] at h1
    rcases h1 with h1 | h1
    · exfalso
      have h2 := D.hfn h1
      rw [← D.hΨU h1, hΨΦ ζ (sphere_subset_closedBall hζ)] at h2
      rw [mem_sphere, dist_zero_right] at hζ
      linarith
    · exact h1
  have hΦφ : ∀ ζ ∈ ball (0:ℂ) 1, Φ ζ = Function.invFunOn f (comp c a) ζ := by
    intro ζ hζ
    have h1 := hΦball ζ hζ
    have h2 : f (Φ ζ) = ζ := by
      rw [← D.hΨU h1]; exact hΨΦ ζ (ball_subset_closedBall hζ)
    rw [← D.hφf h1, h2]
  have h0ball : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self one_pos
  refine ⟨Φ, hΦc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    rw [← hΨΦ x hx, ← hΨΦ y hy, hxy]
  · apply Subset.antisymm
    · rintro _ ⟨ζ, -, rfl⟩; exact hΦK ζ
    · intro z hz
      refine ⟨Ψ c a f z, ?_, hΦΨ z hz⟩
      rw [mem_closedBall, dist_zero_right]
      exact D.hΨle hz
  · apply Subset.antisymm
    · rintro _ ⟨ζ, hζ, rfl⟩; exact hΦball ζ hζ
    · intro z hz
      refine ⟨f z, D.hfball hz, ?_⟩
      rw [← D.hΨU hz]
      exact hΦΨ z (subset_closure hz)
  · apply Subset.antisymm
    · rintro _ ⟨ζ, hζ, rfl⟩; exact hΦsph ζ hζ
    · intro z hz
      refine ⟨Ψ c a f z, ?_, hΦΨ z (D.hJcl hz)⟩
      rw [mem_sphere, dist_zero_right]
      exact D.hΨJ hz
  · rw [hΦφ 0 h0ball]; exact D.hφ0
  · exact D.hφdiff.congr hΦφ
  · have h1 : HasDerivAt Φ (deriv f (Function.invFunOn f (comp c a) 0))⁻¹ 0 := by
      refine (D.hφd h0ball).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds h0ball] with ζ hζ using hΦφ ζ hζ
    rw [h1.deriv]
    exact inv_ne_zero (D.hfd' _ (D.hφU h0ball))

end JS
namespace JS
open Complex Metric Set Filter Topology

theorem core2 {c : Circle → ℂ} (hc : Continuous c) (hinj : Function.Injective c) {a : ℂ}
    (ha : a ∉ range c) (hbd : Bornology.IsBounded (comp c a)) :
    ∃ Φ Ψ' : ℂ → ℂ, ContinuousOn Φ (closedBall 0 1) ∧ ContinuousOn Ψ' (closure (comp c a)) ∧
      (∀ ζ ∈ closedBall (0:ℂ) 1, Φ ζ ∈ closure (comp c a) ∧ Ψ' (Φ ζ) = ζ) ∧
      (∀ z ∈ closure (comp c a), Ψ' z ∈ closedBall (0:ℂ) 1 ∧ Φ (Ψ' z) = z) ∧
      (∀ ζ ∈ ball (0:ℂ) 1, Φ ζ ∈ comp c a) ∧ (∀ ζ ∈ sphere (0:ℂ) 1, Φ ζ ∈ range c) ∧
      (∀ z ∈ comp c a, Ψ' z ∈ ball (0:ℂ) 1) ∧ (∀ z ∈ range c, Ψ' z ∈ sphere (0:ℂ) 1) ∧
      Φ 0 = a ∧ DifferentiableOn ℂ Φ (ball 0 1) ∧ deriv Φ 0 ≠ 0 := by
  obtain ⟨Φ, hΦc, hΦi, hΦcl, hΦb, hΦs, hΦ0, hΦd, hΦd'⟩ := core hc hinj ha hbd
  have : CompactSpace (closedBall (0:ℂ) 1) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : Nonempty (closedBall (0:ℂ) 1) := ⟨⟨0, mem_closedBall_self zero_le_one⟩⟩
  obtain ⟨α, hαdef⟩ : ∃ α : closedBall (0:ℂ) 1 → ℂ,
      α = fun x : closedBall (0:ℂ) 1 => Φ (x : ℂ) := ⟨_, rfl⟩
  have hαc : Continuous α := by
    rw [hαdef]; exact continuousOn_iff_continuous_domRestrict.mp hΦc
  have hαi : Function.Injective α := fun x y h => by
    rw [hαdef] at h
    exact Subtype.ext (hΦi x.2 y.2 h)
  have hrange : range α = closure (comp c a) := by
    rw [← hΦcl, hαdef]
    ext ζ
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨x, x.2, rfl⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨⟨z, hz⟩, rfl⟩
  have hinvc := continuousOn_invFun_of_compact hαc hαi
  rw [hrange] at hinvc
  obtain ⟨Ψ', hΨdef⟩ : ∃ Ψ' : ℂ → ℂ,
      Ψ' = fun z => ((Function.invFun α z : closedBall (0:ℂ) 1) : ℂ) := ⟨_, rfl⟩
  have hΨc : ContinuousOn Ψ' (closure (comp c a)) := by
    rw [hΨdef]; exact continuous_subtype_val.comp_continuousOn hinvc
  have hΨΦ : ∀ ζ (hζ : ζ ∈ closedBall (0:ℂ) 1), Ψ' (Φ ζ) = ζ := by
    intro ζ hζ
    have h1 := Function.leftInverse_invFun hαi ⟨ζ, hζ⟩
    have h2 : α ⟨ζ, hζ⟩ = Φ ζ := by rw [hαdef]
    rw [hΨdef, ← h2]
    show ((Function.invFun α (α ⟨ζ, hζ⟩) : closedBall (0:ℂ) 1) : ℂ) = ζ
    rw [h1]
  have hΨmem : ∀ z, Ψ' z ∈ closedBall (0:ℂ) 1 := fun z => by
    rw [hΨdef]; exact (Function.invFun α z).2
  have hΦΨ : ∀ z ∈ closure (comp c a), Φ (Ψ' z) = z := by
    intro z hz
    rw [← hrange] at hz
    have h3 : α (Function.invFun α z) = z := Function.invFun_eq hz
    have h4 : α (Function.invFun α z) =
        Φ ((Function.invFun α z : closedBall (0:ℂ) 1) : ℂ) := by rw [hαdef]
    rw [hΨdef]
    show Φ ((Function.invFun α z : closedBall (0:ℂ) 1) : ℂ) = z
    rw [← h4]
    exact h3
  refine ⟨Φ, Ψ', hΦc, hΨc, ?_, ?_, ?_, ?_, ?_, ?_, hΦ0, hΦd, hΦd'⟩
  · intro ζ hζ
    exact ⟨by rw [← hΦcl]; exact mem_image_of_mem Φ hζ, hΨΦ ζ hζ⟩
  · intro z hz
    exact ⟨hΨmem z, hΦΨ z hz⟩
  · intro ζ hζ
    rw [← hΦb]; exact mem_image_of_mem Φ hζ
  · intro ζ hζ
    rw [← hΦs]; exact mem_image_of_mem Φ hζ
  · intro z hz
    rw [← hΦb] at hz
    obtain ⟨ζ, hζ, rfl⟩ := hz
    rw [hΨΦ ζ (ball_subset_closedBall hζ)]; exact hζ
  · intro z hz
    rw [← hΦs] at hz
    obtain ⟨ζ, hζ, rfl⟩ := hz
    rw [hΨΦ ζ (sphere_subset_closedBall hζ)]; exact hζ

theorem bounded_component_unique {c : Circle → ℂ} (hc : Continuous c)
    (hinj : Function.Injective c) {a₁ a₂ : ℂ} (ha₁ : a₁ ∉ range c) (ha₂ : a₂ ∉ range c)
    (hb₁ : Bornology.IsBounded (comp c a₁)) (hb₂ : Bornology.IsBounded (comp c a₂)) :
    comp c a₁ = comp c a₂ := by
  by_contra hne
  have ha₂U : a₂ ∉ comp c a₁ := fun h => hne (connectedComponentIn_eq h)
  obtain ⟨Φ, Ψ', hΦc, hΨc, hΦ, hΨ, -, -, -, -, -, -, -⟩ := core2 hc hinj ha₁ hb₁
  have hJ : IsClosed (range c) := (isCompact_range hc).isClosed
  have hcl : closure (comp c a₁) ⊆ comp c a₁ ∪ range c := closure_component_subset hJ a₁
  have ha₂cl : a₂ ∉ closure (comp c a₁) := fun h => (hcl h).elim ha₂U ha₂
  have hmaxpos : ∀ ξ : ℂ, (0:ℝ) < max 1 ‖ξ‖ := fun ξ => lt_of_lt_of_le one_pos (le_max_left _ _)
  have hret : Continuous fun ξ : ℂ => ((max 1 ‖ξ‖ : ℝ) : ℂ)⁻¹ * ξ := by
    refine Continuous.mul (Continuous.inv₀ ?_ ?_) continuous_id
    · exact Complex.continuous_ofReal.comp (continuous_const.max continuous_norm)
    · intro ξ
      exact_mod_cast (hmaxpos ξ).ne'
  have hretmem : ∀ ξ : ℂ, ((max 1 ‖ξ‖ : ℝ) : ℂ)⁻¹ * ξ ∈ closedBall (0:ℂ) 1 := by
    intro ξ
    rw [mem_closedBall, dist_zero_right, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (hmaxpos ξ).le, inv_mul_le_iff₀ (hmaxpos ξ), mul_one]
    exact le_max_right _ _
  obtain ⟨L, hLc, hL⟩ := exists_log_univ (fun ξ => Φ (((max 1 ‖ξ‖ : ℝ) : ℂ)⁻¹ * ξ) - a₂)
    ((hΦc.comp_continuous hret hretmem).sub continuous_const)
    (fun ξ h0 => ha₂cl (by
      have := (hΦ _ (hretmem ξ)).1
      rwa [sub_eq_zero.mp h0] at this))
  have hJcl : range c ⊆ closure (comp c a₁) := by
    rw [← frontier_component_eq hc hinj ha₁]; exact frontier_subset_closure
  refine no_log_of_bounded hJ hb₂ (frontier_component_subset hJ a₂)
    (mem_connectedComponentIn ha₂) (fun _ => 1) continuous_const (fun _ _ => one_ne_zero)
    (fun z => L (Ψ' z)) (hLc.comp_continuousOn (hΨc.mono hJcl)) ?_
  intro z hz
  rw [one_mul, hL]
  have h1 := (hΨ z (hJcl hz)).1
  rw [mem_closedBall, dist_zero_right] at h1
  have h2 : max 1 ‖Ψ' z‖ = 1 := max_eq_left h1
  simp only [h2, Complex.ofReal_one, inv_one, one_mul]
  rw [(hΨ z (hJcl hz)).2]

end JS
namespace JS
open Complex Metric Set Filter Topology

/-- real coordinate on the second circle factor (meaningful away from `1`) -/
noncomputable def tfun (b : Circle) : ℝ := (Complex.I * (1 + (b : ℂ)) / (1 - (b : ℂ))).re

theorem one_sub_coe_ne {b : Circle} (hb : b ≠ 1) : (1 : ℂ) - (b : ℂ) ≠ 0 := by
  intro h
  apply hb
  apply Circle.ext
  rw [Circle.coe_one]
  linear_combination -h

theorem conj_mul_coe (b : Circle) : (starRingEnd ℂ) (b : ℂ) * (b : ℂ) = 1 := by
  rw [Complex.conj_mul', Circle.norm_coe]
  norm_num

theorem tfun_spec {b : Circle} (hb : b ≠ 1) :
    ((tfun b : ℝ) : ℂ) = Complex.I * (1 + (b : ℂ)) / (1 - (b : ℂ)) := by
  have hb1 := one_sub_coe_ne hb
  have hconj := conj_mul_coe b
  have hb1' : (1 : ℂ) - (starRingEnd ℂ) (b : ℂ) ≠ 0 := by
    intro h
    apply hb1
    have h2 : (starRingEnd ℂ) (b : ℂ) = 1 := by linear_combination -h
    rw [h2, one_mul] at hconj
    rw [hconj, sub_self]
  have hw : (starRingEnd ℂ) (Complex.I * (1 + (b : ℂ)) / (1 - (b : ℂ))) =
      Complex.I * (1 + (b : ℂ)) / (1 - (b : ℂ)) := by
    rw [map_div₀, map_mul, Complex.conj_I, map_add, map_sub, map_one, div_eq_div_iff hb1' hb1]
    linear_combination (2 * Complex.I) * hconj
  have him : (Complex.I * (1 + (b : ℂ)) / (1 - (b : ℂ))).im = 0 := Complex.conj_eq_iff_im.mp hw
  apply Complex.ext
  · simp [tfun]
  · rw [him]; simp

theorem beta_den_ne (t : ℝ) : (t : ℂ) + Complex.I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this

/-- inverse of `tfun` -/
noncomputable def βc (t : ℝ) : Circle :=
  ⟨((t : ℂ) - Complex.I) / ((t : ℂ) + Complex.I), by
    rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
      norm_div]
    have h1 : (t : ℂ) - Complex.I = (starRingEnd ℂ) ((t : ℂ) + Complex.I) := by simp [sub_eq_add_neg]
    rw [h1, Complex.norm_conj, div_self]
    exact norm_ne_zero_iff.mpr (beta_den_ne t)⟩

theorem coe_βc (t : ℝ) : ((βc t : Circle) : ℂ) = ((t : ℂ) - Complex.I) / ((t : ℂ) + Complex.I) := rfl

theorem βc_ne_one (t : ℝ) : βc t ≠ 1 := by
  intro h
  have h1 := congrArg (fun b : Circle => (b : ℂ)) h
  simp only [coe_βc, Circle.coe_one] at h1
  rw [div_eq_one_iff_eq (beta_den_ne t)] at h1
  have := congrArg Complex.im h1
  simp at this
  linarith

theorem tfun_βc (t : ℝ) : tfun (βc t) = t := by
  have h := tfun_spec (βc_ne_one t)
  rw [coe_βc] at h
  have hd := beta_den_ne t
  have h2 : Complex.I * (1 + ((t : ℂ) - Complex.I) / ((t : ℂ) + Complex.I)) /
      (1 - ((t : ℂ) - Complex.I) / ((t : ℂ) + Complex.I)) = (t : ℂ) := by
    have h3 : (1 : ℂ) - ((t : ℂ) - Complex.I) / ((t : ℂ) + Complex.I) =
        2 * Complex.I / ((t : ℂ) + Complex.I) := by
      field_simp
      ring
    have h4 : (1 : ℂ) + ((t : ℂ) - Complex.I) / ((t : ℂ) + Complex.I) =
        2 * (t : ℂ) / ((t : ℂ) + Complex.I) := by
      field_simp
      ring
    rw [h3, h4]
    field_simp
  rw [h2] at h
  exact_mod_cast h

theorem βc_tfun {b : Circle} (hb : b ≠ 1) : βc (tfun b) = b := by
  apply Circle.ext
  rw [coe_βc, tfun_spec hb]
  have hb1 := one_sub_coe_ne hb
  have hd : Complex.I * (1 + (b : ℂ)) / (1 - (b : ℂ)) + Complex.I ≠ 0 := by
    rw [← tfun_spec hb]; exact beta_den_ne _
  rw [div_eq_iff hd]
  field_simp
  ring

theorem continuousOn_tfun : ContinuousOn tfun {b : Circle | b ≠ 1} := by
  unfold tfun
  apply Complex.continuous_re.comp_continuousOn
  refine ContinuousOn.div ?_ ?_ (fun b hb => one_sub_coe_ne hb)
  · exact (continuous_const.mul (continuous_const.add continuous_subtype_val)).continuousOn
  · exact (continuous_const.sub continuous_subtype_val).continuousOn

theorem continuous_βc : Continuous βc := by
  refine Continuous.subtype_mk ?_ _
  exact (Complex.continuous_ofReal.sub continuous_const).div
    (Complex.continuous_ofReal.add continuous_const) beta_den_ne

/-- direction of a complex number, as a point of the circle -/
noncomputable def dirC (z : ℂ) : Circle := Circle.exp (Complex.arg z)

theorem norm_mul_dirC (z : ℂ) : (‖z‖ : ℂ) * (dirC z : ℂ) = z := by
  rw [dirC, Circle.coe_exp]
  exact Complex.norm_mul_exp_arg_mul_I z

theorem coe_dirC {z : ℂ} (hz : z ≠ 0) : (dirC z : ℂ) = z / (‖z‖ : ℂ) := by
  have h := norm_mul_dirC z
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  rw [eq_div_iff hn, mul_comm]
  exact h

theorem continuousOn_dirC : ContinuousOn dirC {z : ℂ | z ≠ 0} := by
  have hind : Topology.IsInducing (fun b : Circle => (b : ℂ)) := Topology.IsInducing.subtypeVal
  rw [hind.continuousOn_iff]
  have h1 : ContinuousOn (fun z : ℂ => z / (‖z‖ : ℂ)) {z : ℂ | z ≠ 0} :=
    continuousOn_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousOn
      (fun z hz => by exact_mod_cast norm_ne_zero_iff.mpr hz)
  exact h1.congr (fun z hz => coe_dirC hz)

theorem dirC_mul_pos (u : Circle) {r : ℝ} (hr : 0 < r) : dirC ((u : ℂ) * (r : ℂ)) = u := by
  rw [dirC, mul_comm, Complex.arg_real_mul _ hr]
  exact Circle.exp_arg u

/-- the plane coordinate of a point of the torus off the curve `b = 1` -/
noncomputable def Θ (x : Circle × Circle) : ℂ := (x.1 : ℂ) * ((Real.exp (tfun x.2) : ℝ) : ℂ)

/-- the inverse of `Θ` -/
noncomputable def Λ (z : ℂ) : Circle × Circle := (dirC z, βc (Real.log ‖z‖))

theorem norm_Θ (x : Circle × Circle) : ‖Θ x‖ = Real.exp (tfun x.2) := by
  rw [Θ, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]

theorem Θ_ne_zero (x : Circle × Circle) : Θ x ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_Θ]
  exact (Real.exp_pos _).ne'

theorem Λ_Θ {x : Circle × Circle} (hx : x.2 ≠ 1) : Λ (Θ x) = x := by
  rw [Λ, norm_Θ, Real.log_exp, βc_tfun hx, Θ, dirC_mul_pos _ (Real.exp_pos _)]

theorem Θ_Λ {z : ℂ} (hz : z ≠ 0) : Θ (Λ z) = z := by
  rw [Θ, Λ]
  simp only
  rw [tfun_βc, Real.exp_log (norm_pos_iff.mpr hz), mul_comm]
  exact norm_mul_dirC z

theorem Λ_snd_ne_one (z : ℂ) : (Λ z).2 ≠ 1 := βc_ne_one _

theorem continuousOn_Θ : ContinuousOn Θ {x : Circle × Circle | x.2 ≠ 1} := by
  unfold Θ
  refine ContinuousOn.mul (continuous_subtype_val.comp continuous_fst).continuousOn ?_
  apply Complex.continuous_ofReal.comp_continuousOn
  apply Real.continuous_exp.comp_continuousOn
  exact continuousOn_tfun.comp continuous_snd.continuousOn (fun x hx => hx)

theorem continuousOn_Λ : ContinuousOn Λ {z : ℂ | z ≠ 0} := by
  unfold Λ
  refine ContinuousOn.prodMk continuousOn_dirC ?_
  apply continuous_βc.comp_continuousOn
  exact ContinuousOn.log continuous_norm.continuousOn (fun z hz => norm_ne_zero_iff.mpr hz)

/-- the puncture -/
noncomputable def pp : Circle × Circle := (Circle.exp Real.pi, Circle.exp Real.pi)

theorem coe_exp_pi : ((Circle.exp Real.pi : Circle) : ℂ) = -1 := by
  rw [Circle.coe_exp, Complex.exp_pi_mul_I]

theorem Θ_pp : Θ pp = -1 := by
  have h1 : tfun (Circle.exp Real.pi) = 0 := by
    unfold tfun
    rw [coe_exp_pi]
    simp
  rw [Θ, pp]
  simp only
  rw [h1, Real.exp_zero, coe_exp_pi]
  simp

theorem pp_snd_ne_one : pp.2 ≠ 1 := Circle.exp_pi_ne_one

theorem eq_pp_of_Θ {x : Circle × Circle} (hx : x.2 ≠ 1) (h : Θ x = -1) : x = pp := by
  rw [← Λ_Θ hx, h, ← Θ_pp, Λ_Θ pp_snd_ne_one]

theorem mem_puncturedTorus {x : Circle × Circle} : x ∈ Pinned.puncturedTorus ↔ x ≠ pp := by
  rfl

end JS
namespace JS
open Complex Metric Set Filter Topology
open scoped Manifold

theorem circle_homotopy_aux (Hc : unitInterval × Circle → ℂ) (hH : Continuous Hc)
    (hne : ∀ p, Hc p ≠ 0) (ℓ : Circle → ℂ) (hℓ : Continuous ℓ)
    (h0 : ∀ u, Hc (0, u) = Complex.exp (ℓ u)) (h1 : ∀ u, Hc (1, u) = (u : ℂ)) : False := by
  let H : C(unitInterval × Circle, {w : ℂ // w ≠ 0}) := ⟨fun p => ⟨Hc p, hne p⟩, hH.subtype_mk _⟩
  let f0 : C(Circle, ℂ) := ⟨ℓ, hℓ⟩
  have H0 : ∀ a, H (0, a) =
      (fun z : ℂ => (⟨Complex.exp z, Complex.exp_ne_zero z⟩ : {w : ℂ // w ≠ 0})) (f0 a) := by
    intro a
    apply Subtype.ext
    exact h0 a
  let G := Complex.isCoveringMap_exp.liftHomotopy H f0 H0
  have hG : ∀ (t : unitInterval) (a : Circle), Complex.exp (G (t, a)) = Hc (t, a) := by
    intro t a
    have := congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts H f0 H0) (t, a)
    exact congrArg Subtype.val this
  exact no_log_circle (fun u => G (1, u)) (G.continuous.comp (continuous_const.prodMk continuous_id))
    (fun u => by rw [hG, h1])

theorem circle_coe_ne_zero (u : Circle) : (u : ℂ) ≠ 0 := by
  rw [← norm_ne_zero_iff, Circle.norm_coe]
  exact one_ne_zero

/-- the curve `S¹ × {1}` -/
noncomputable def γ0 : C(Circle, Pinned.puncturedTorus) :=
  ⟨fun θ => ⟨(θ, 1), mem_puncturedTorus.mpr
    (fun h => Circle.exp_pi_ne_one (congrArg Prod.snd h).symm)⟩,
    Continuous.subtype_mk (continuous_id.prodMk continuous_const) _⟩

theorem γ0_apply (θ : Circle) : ((γ0 θ : Pinned.puncturedTorus) : Circle × Circle) = (θ, 1) := rfl

theorem continuous_pr1 :
    Continuous fun x : Pinned.puncturedTorus => (((x : Circle × Circle).1 : Circle) : ℂ) :=
  continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)

theorem γ0_not_nullhomotopic : ¬ (γ0).Nullhomotopic := by
  rintro ⟨y, ⟨H⟩⟩
  refine circle_homotopy_aux
    (fun p => (((H (unitInterval.symm p.1, p.2) : Pinned.puncturedTorus) : Circle × Circle).1 : ℂ))
    ?_ (fun p => circle_coe_ne_zero _)
    (fun _ => Complex.log (((y : Circle × Circle).1 : Circle) : ℂ)) continuous_const ?_ ?_
  · exact continuous_pr1.comp (H.continuous.comp
      ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd))
  · intro u
    simp only [unitInterval.symm_zero]
    rw [H.apply_one, Complex.exp_log (circle_coe_ne_zero _)]
    rfl
  · intro u
    simp only [unitInterval.symm_one]
    rw [H.apply_zero]
    rfl

theorem neg_mem_slitPlane {g : Circle} (hg : g ≠ 1) : -(g : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases him : (-(g : ℂ)).im = 0
  · left
    have him' : (g : ℂ).im = 0 := by simpa using him
    have hn : Complex.normSq (g : ℂ) = 1 := by
      rw [Complex.normSq_eq_norm_sq, Circle.norm_coe]; norm_num
    rw [Complex.normSq_apply, him'] at hn
    have hre : (g : ℂ).re ≠ 1 := by
      intro h1
      apply hg
      apply Circle.ext
      apply Complex.ext
      · rw [h1]; simp
      · rw [him']; simp
    have hre' : (g : ℂ).re = -1 := by
      have h2 : ((g : ℂ).re - 1) * ((g : ℂ).re + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp h2 with h | h
      · exact absurd (by linarith) hre
      · linarith
    simp only [Complex.neg_re]
    linarith
  · right; exact him

theorem γ0_not_peripheral : ¬ ∃ A : C(Circle × Ico (0 : ℝ) 1, Pinned.puncturedTorus),
    Topology.IsClosedEmbedding A ∧ ∀ θ, A (θ, 0) = γ0 θ := by
  rintro ⟨A, hA, hA0⟩
  obtain ⟨ι, hιdef⟩ : ∃ ι : Circle → Pinned.puncturedTorus, ι = fun b => ⟨(1, b),
      mem_puncturedTorus.mpr (fun h => Circle.exp_pi_ne_one (congrArg Prod.fst h).symm)⟩ :=
    ⟨_, rfl⟩
  have hιc : Continuous ι := by
    rw [hιdef]; exact Continuous.subtype_mk (continuous_const.prodMk continuous_id) _
  have hK : IsCompact (range ι) := isCompact_range hιc
  have hpre : IsCompact (A ⁻¹' range ι) := hA.isCompact_preimage hK
  have himg : IsCompact ((fun p : Circle × Ico (0:ℝ) 1 => (p.2 : ℝ)) '' (A ⁻¹' range ι)) :=
    hpre.image (continuous_subtype_val.comp continuous_snd)
  obtain ⟨t₁, ht₁, hbound⟩ : ∃ t₁ : ℝ, t₁ ∈ Ico (0:ℝ) 1 ∧
      ∀ p ∈ A ⁻¹' range ι, (p.2 : ℝ) < t₁ := by
    rcases (A ⁻¹' range ι).eq_empty_or_nonempty with h | h
    · exact ⟨0, ⟨le_refl _, one_pos⟩, by rw [h]; simp⟩
    · obtain ⟨_, ⟨q, hq, rfl⟩, hmax⟩ := himg.exists_isMaxOn (h.image _) continuousOn_id
      refine ⟨((q.2 : ℝ) + 1) / 2, ⟨by linarith [q.2.2.1], by linarith [q.2.2.2]⟩,
        fun p hp => ?_⟩
      have : (p.2 : ℝ) ≤ q.2 := hmax (mem_image_of_mem _ hp)
      linarith [q.2.2.2]
  have hmiss : ∀ θ : Circle,
      ((A (θ, ⟨t₁, ht₁⟩) : Pinned.puncturedTorus) : Circle × Circle).1 ≠ 1 := by
    intro θ h1
    have hmem : (θ, (⟨t₁, ht₁⟩ : Ico (0:ℝ) 1)) ∈ A ⁻¹' range ι := by
      refine ⟨((A (θ, ⟨t₁, ht₁⟩) : Pinned.puncturedTorus) : Circle × Circle).2, ?_⟩
      rw [hιdef]
      apply Subtype.ext
      apply Prod.ext
      · exact h1.symm
      · rfl
    exact lt_irrefl _ (hbound _ hmem)
  obtain ⟨lvl, hlvl⟩ : ∃ lvl : unitInterval → Ico (0:ℝ) 1,
      ∀ s, ((lvl s : Ico (0:ℝ) 1) : ℝ) = (1 - (s : ℝ)) * t₁ :=
    ⟨fun s => ⟨(1 - (s : ℝ)) * t₁, mul_nonneg (sub_nonneg.mpr s.2.2) ht₁.1,
      lt_of_le_of_lt (mul_le_of_le_one_left ht₁.1 (by linarith [s.2.1])) ht₁.2⟩, fun _ => rfl⟩
  have hlvlc : Continuous lvl := by
    refine continuous_induced_rng.mpr ?_
    have : (Subtype.val ∘ lvl) = fun s : unitInterval => (1 - (s : ℝ)) * t₁ := by
      funext s; exact hlvl s
    rw [this]
    exact (continuous_const.sub continuous_subtype_val).mul continuous_const
  have hlvl0 : lvl 0 = ⟨t₁, ht₁⟩ := by
    apply Subtype.ext
    rw [hlvl]
    simp
  have hlvl1 : lvl 1 = 0 := by
    apply Subtype.ext
    rw [hlvl]
    simp
  refine circle_homotopy_aux
    (fun p => (((A (p.2, lvl p.1) : Pinned.puncturedTorus) : Circle × Circle).1 : ℂ))
    ?_ (fun p => circle_coe_ne_zero _)
    (fun u => Complex.log (-(((A (u, ⟨t₁, ht₁⟩) : Pinned.puncturedTorus) : Circle × Circle).1 : ℂ))
      + Real.pi * Complex.I) ?_ ?_ ?_
  · exact continuous_pr1.comp (A.continuous.comp
      (continuous_snd.prodMk (hlvlc.comp continuous_fst)))
  · refine Continuous.add (Continuous.clog ?_ (fun u => neg_mem_slitPlane (hmiss u)))
      continuous_const
    exact (continuous_pr1.comp (A.continuous.comp (continuous_id.prodMk continuous_const))).neg
  · intro u
    simp only [hlvl0]
    rw [Complex.exp_add, Complex.exp_log (neg_ne_zero.mpr (circle_coe_ne_zero _)),
      Complex.exp_pi_mul_I]
    ring
  · intro u
    simp only [hlvl1]
    rw [hA0]
    rfl

theorem boundary_empty :
    ((𝓡 1).prod (𝓡 1)).boundary Pinned.puncturedTorus = ∅ :=
  ModelWithCorners.Boundaryless.boundary_eq_empty

theorem interior_univ :
    ((𝓡 1).prod (𝓡 1)).interior Pinned.puncturedTorus = univ :=
  ModelWithCorners.interior_eq_univ

end JS
namespace JS
open Complex Metric Set Filter Topology

theorem plane_null {c : Circle → ℂ} (hc : Continuous c) (hinj : Function.Injective c) {a : ℂ}
    (ha : a ∉ range c) (hbd : Bornology.IsBounded (comp c a)) :
    ∃ Hc : unitInterval × Circle → ℂ, Continuous Hc ∧ (∀ θ, Hc (0, θ) = c θ) ∧
      (∀ θ, Hc (1, θ) = a) ∧ ∀ x, Hc x ∈ closure (comp c a) := by
  obtain ⟨Φ, Ψ', hΦc, hΨc, hΦ, hΨ, -, -, -, hΨs, hΦ0, -, -⟩ := core2 hc hinj ha hbd
  have hJcl : range c ⊆ closure (comp c a) := by
    rw [← frontier_component_eq hc hinj ha]; exact frontier_subset_closure
  have hκc : Continuous fun θ => Ψ' (c θ) := hΨc.comp_continuous hc (fun θ => hJcl ⟨θ, rfl⟩)
  have hκn : ∀ θ, ‖Ψ' (c θ)‖ = 1 := fun θ => by
    have := hΨs _ ⟨θ, rfl⟩
    rwa [mem_sphere, dist_zero_right] at this
  have hmem : ∀ x : unitInterval × Circle,
      ((1 - (x.1 : ℝ) : ℝ) : ℂ) * Ψ' (c x.2) ∈ closedBall (0:ℂ) 1 := by
    intro x
    rw [mem_closedBall, dist_zero_right, norm_mul, hκn, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [x.1.2.2])]
    linarith [x.1.2.1]
  refine ⟨fun x => Φ (((1 - (x.1 : ℝ) : ℝ) : ℂ) * Ψ' (c x.2)), ?_, ?_, ?_, ?_⟩
  · refine hΦc.comp_continuous ?_ hmem
    refine Continuous.mul ?_ (hκc.comp continuous_snd)
    exact Complex.continuous_ofReal.comp (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
  · intro θ
    have h00 : ((1 - ((0:unitInterval) : ℝ) : ℝ) : ℂ) = 1 := by simp
    show Φ (((1 - ((0:unitInterval) : ℝ) : ℝ) : ℂ) * Ψ' (c θ)) = c θ
    rw [h00, one_mul]
    exact (hΨ _ (hJcl ⟨θ, rfl⟩)).2
  · intro θ
    have h11 : ((1 - ((1:unitInterval) : ℝ) : ℝ) : ℂ) = 0 := by simp
    show Φ (((1 - ((1:unitInterval) : ℝ) : ℝ) : ℂ) * Ψ' (c θ)) = a
    rw [h11, zero_mul]
    exact hΦ0
  · intro x
    exact (hΦ _ (hmem x)).1

theorem quad_unique {x₁ v : ℂ} {lam : ℝ} (hx : ‖x₁‖ < 1) (hlam : 0 < lam) (h1 : ‖x₁ + v‖ = 1)
    (h2 : ‖x₁ + (lam : ℂ) * v‖ = 1) : lam = 1 := by
  have e1 := Complex.normSq_add x₁ v
  have e2 := Complex.normSq_add x₁ ((lam : ℂ) * v)
  rw [Complex.normSq_eq_norm_sq (x₁ + v), h1] at e1
  rw [Complex.normSq_eq_norm_sq (x₁ + (lam : ℂ) * v), h2, Complex.normSq_mul,
    Complex.normSq_ofReal, map_mul, Complex.conj_ofReal,
    show x₁ * ((lam : ℂ) * (starRingEnd ℂ) v) = (lam : ℂ) * (x₁ * (starRingEnd ℂ) v) by ring,
    Complex.re_ofReal_mul] at e2
  have hA : Complex.normSq x₁ < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg x₁]
  have hN : 0 ≤ Complex.normSq v := Complex.normSq_nonneg v
  have hbr : (lam - 1) * (2 * (x₁ * (starRingEnd ℂ) v).re + (lam + 1) * Complex.normSq v) = 0 := by
    linear_combination e1 - e2
  rcases mul_eq_zero.mp hbr with h | h
  · linarith
  · exfalso
    have : Complex.normSq x₁ = 1 + lam * Complex.normSq v := by nlinarith
    nlinarith [mul_nonneg hlam.le hN]

theorem seg_inj {x₁ k k' : ℂ} (hx : ‖x₁‖ < 1) (hk : ‖k‖ = 1) (hk' : ‖k'‖ = 1) {t t' : ℝ}
    (ht : t < 1) (ht' : t' < 1)
    (h : ((1 - t : ℝ) : ℂ) * k + (t : ℂ) * x₁ = ((1 - t' : ℝ) : ℂ) * k' + (t' : ℂ) * x₁) :
    k = k' ∧ t = t' := by
  have hs : (0 : ℝ) < 1 - t := by linarith
  have hs' : (0 : ℝ) < 1 - t' := by linarith
  have hs'c : ((1 - t' : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs'.ne'
  have hv : k' - x₁ = (((1 - t) / (1 - t') : ℝ) : ℂ) * (k - x₁) := by
    push_cast
    push_cast at h hs'c
    field_simp
    linear_combination -h
  have h1 : ‖x₁ + (k - x₁)‖ = 1 := by rw [add_sub_cancel, hk]
  have h2 : ‖x₁ + (((1 - t) / (1 - t') : ℝ) : ℂ) * (k - x₁)‖ = 1 := by
    rw [← hv, add_sub_cancel, hk']
  have hlam := quad_unique hx (div_pos hs hs') h1 h2
  have htt : t = t' := by
    rw [div_eq_one_iff_eq hs'.ne'] at hlam
    linarith
  refine ⟨?_, htt⟩
  rw [hlam] at hv
  push_cast at hv
  linear_combination -hv

theorem plane_periph {c : Circle → ℂ} (hc : Continuous c) (hinj : Function.Injective c) {a : ℂ}
    (ha : a ∉ range c) (hbd : Bornology.IsBounded (comp c a)) {q : ℂ} (hq : q ∈ comp c a) :
    ∃ Ac : Circle × ℝ → ℂ, Continuous Ac ∧ (∀ θ, Ac (θ, 0) = c θ) ∧
      (∀ θ θ' (t t' : ℝ), t ∈ Ico (0:ℝ) 1 → t' ∈ Ico (0:ℝ) 1 →
        Ac (θ, t) = Ac (θ', t') → θ = θ' ∧ t = t') ∧
      (∀ x, Ac x ∈ closure (comp c a)) ∧
      (∀ θ (t : ℝ), t ∈ Ico (0:ℝ) 1 → Ac (θ, t) ≠ q) ∧ ∀ θ, Ac (θ, 1) = q := by
  obtain ⟨Φ, Ψ', hΦc, hΨc, hΦ, hΨ, -, -, hΨb, hΨs, -, -, -⟩ := core2 hc hinj ha hbd
  have hJcl : range c ⊆ closure (comp c a) := by
    rw [← frontier_component_eq hc hinj ha]; exact frontier_subset_closure
  have hκc : Continuous fun θ => Ψ' (c θ) := hΨc.comp_continuous hc (fun θ => hJcl ⟨θ, rfl⟩)
  have hκn : ∀ θ, ‖Ψ' (c θ)‖ = 1 := fun θ => by
    have := hΨs _ ⟨θ, rfl⟩
    rwa [mem_sphere, dist_zero_right] at this
  have hx₁ : ‖Ψ' q‖ < 1 := by
    have := hΨb q hq
    rwa [mem_ball, dist_zero_right] at this
  obtain ⟨cl, hcldef⟩ : ∃ cl : ℝ → ℝ, cl = fun t => max 0 (min 1 t) := ⟨_, rfl⟩
  have hcl0 : ∀ t, 0 ≤ cl t := fun t => by rw [hcldef]; exact le_max_left _ _
  have hcl1 : ∀ t, cl t ≤ 1 := fun t => by
    rw [hcldef]; exact max_le zero_le_one (min_le_left _ _)
  have hclid : ∀ t ∈ Icc (0:ℝ) 1, cl t = t := fun t ht => by
    rw [hcldef]
    simp only
    rw [min_eq_right ht.2, max_eq_right ht.1]
  have hclc : Continuous cl := by
    rw [hcldef]; exact continuous_const.max (continuous_const.min continuous_id)
  have hmem : ∀ x : Circle × ℝ,
      ((1 - cl x.2 : ℝ) : ℂ) * Ψ' (c x.1) + (cl x.2 : ℂ) * Ψ' q ∈ closedBall (0:ℂ) 1 := by
    intro x
    rw [mem_closedBall, dist_zero_right]
    calc ‖((1 - cl x.2 : ℝ) : ℂ) * Ψ' (c x.1) + (cl x.2 : ℂ) * Ψ' q‖
        ≤ ‖((1 - cl x.2 : ℝ) : ℂ) * Ψ' (c x.1)‖ + ‖(cl x.2 : ℂ) * Ψ' q‖ := norm_add_le _ _
      _ = (1 - cl x.2) * 1 + cl x.2 * ‖Ψ' q‖ := by
          rw [norm_mul, norm_mul, hκn, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (by linarith [hcl1 x.2]), Real.norm_of_nonneg (hcl0 x.2)]
      _ ≤ (1 - cl x.2) * 1 + cl x.2 * 1 := by
          have := mul_le_mul_of_nonneg_left hx₁.le (hcl0 x.2)
          linarith
      _ = 1 := by ring
  have hΦinj : ∀ y ∈ closedBall (0:ℂ) 1, ∀ y' ∈ closedBall (0:ℂ) 1, Φ y = Φ y' → y = y' := by
    intro y hy y' hy' h
    rw [← (hΦ y hy).2, ← (hΦ y' hy').2, h]
  have hΦq : Φ (Ψ' q) = q := (hΨ q (subset_closure hq)).2
  refine ⟨fun x => Φ (((1 - cl x.2 : ℝ) : ℂ) * Ψ' (c x.1) + (cl x.2 : ℂ) * Ψ' q),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine hΦc.comp_continuous ?_ hmem
    refine Continuous.add (Continuous.mul ?_ (hκc.comp continuous_fst)) (Continuous.mul ?_ continuous_const)
    · exact Complex.continuous_ofReal.comp (continuous_const.sub (hclc.comp continuous_snd))
    · exact Complex.continuous_ofReal.comp (hclc.comp continuous_snd)
  · intro θ
    simp only [hclid 0 ⟨le_refl _, zero_le_one⟩, sub_zero, Complex.ofReal_one, one_mul,
      Complex.ofReal_zero, zero_mul, add_zero]
    exact (hΨ _ (hJcl ⟨θ, rfl⟩)).2
  · intro θ θ' t t' ht ht' h
    have h' := hΦinj _ (hmem (θ, t)) _ (hmem (θ', t')) h
    simp only [hclid t ⟨ht.1, ht.2.le⟩, hclid t' ⟨ht'.1, ht'.2.le⟩] at h'
    obtain ⟨hk, htt⟩ := seg_inj hx₁ (hκn θ) (hκn θ') ht.2 ht'.2 h'
    refine ⟨hinj ?_, htt⟩
    rw [← (hΨ _ (hJcl ⟨θ, rfl⟩)).2, ← (hΨ _ (hJcl ⟨θ', rfl⟩)).2, hk]
  · intro x
    exact (hΦ _ (hmem x)).1
  · intro θ t ht hq'
    have hq'' : Φ (((1 - cl t : ℝ) : ℂ) * Ψ' (c θ) + (cl t : ℂ) * Ψ' q) = Φ (Ψ' q) :=
      hq'.trans hΦq.symm
    have hx₁mem : Ψ' q ∈ closedBall (0:ℂ) 1 := ball_subset_closedBall (hΨb q hq)
    have h' := hΦinj _ (hmem (θ, t)) _ hx₁mem hq''
    simp only [hclid t ⟨ht.1, ht.2.le⟩] at h'
    have hs : ((1 - t : ℝ) : ℂ) ≠ 0 := by
      have : (1 - t : ℝ) ≠ 0 := by linarith [ht.2]
      exact_mod_cast this
    have hk : Ψ' (c θ) = Ψ' q := by
      have h2 : ((1 - t : ℝ) : ℂ) * (Ψ' (c θ) - Ψ' q) = 0 := by
        push_cast
        push_cast at h'
        linear_combination h'
      rcases mul_eq_zero.mp h2 with h3 | h3
      · exact absurd h3 hs
      · exact sub_eq_zero.mp h3
    have := hκn θ
    rw [hk] at this
    linarith
  · intro θ
    simp only [hclid 1 ⟨zero_le_one, le_refl _⟩, sub_self, Complex.ofReal_zero, zero_mul,
      Complex.ofReal_one, one_mul, zero_add]
    exact hΦq

end JS
namespace JS
open Complex Metric Set Filter Topology

/-- plane curve associated with a curve in the punctured torus -/
noncomputable def pc (δ : C(Circle, Pinned.puncturedTorus)) : Circle → ℂ :=
  fun θ => Θ ((δ θ : Pinned.puncturedTorus) : Circle × Circle)

section Transfer
variable {δ : C(Circle, Pinned.puncturedTorus)}

theorem pc_continuous (hδ : ∀ θ, ((δ θ : Pinned.puncturedTorus) : Circle × Circle).2 ≠ 1) :
    Continuous (pc δ) :=
  continuousOn_Θ.comp_continuous (continuous_subtype_val.comp δ.continuous) hδ

theorem pc_injective (hinj : Function.Injective δ)
    (hδ : ∀ θ, ((δ θ : Pinned.puncturedTorus) : Circle × Circle).2 ≠ 1) :
    Function.Injective (pc δ) := by
  intro θ θ' h
  apply hinj
  apply Subtype.ext
  rw [← Λ_Θ (hδ θ), ← Λ_Θ (hδ θ')]
  exact congrArg Λ h

theorem pc_ne_zero (θ : Circle) : pc δ θ ≠ 0 := Θ_ne_zero _

theorem pc_ne_neg_one (hδ : ∀ θ, ((δ θ : Pinned.puncturedTorus) : Circle × Circle).2 ≠ 1)
    (θ : Circle) : pc δ θ ≠ -1 :=
  fun h => mem_puncturedTorus.mp (δ θ).2 (eq_pp_of_Θ (hδ θ) h)

theorem nullhomotopic_of_plane
    (hδ : ∀ θ, ((δ θ : Pinned.puncturedTorus) : Circle × Circle).2 ≠ 1)
    (Hc : unitInterval × Circle → ℂ) (hHc : Continuous Hc) (h0 : ∀ θ, Hc (0, θ) = pc δ θ)
    {w : ℂ} (h1 : ∀ θ, Hc (1, θ) = w) (hne0 : ∀ p, Hc p ≠ 0) (hne1 : ∀ p, Hc p ≠ -1) :
    δ.Nullhomotopic := by
  have hmem : ∀ p, Λ (Hc p) ∈ Pinned.puncturedTorus := fun p =>
    mem_puncturedTorus.mpr (fun h => hne1 p (by rw [← Θ_Λ (hne0 p), h, Θ_pp]))
  have hcont : Continuous fun p : unitInterval × Circle =>
      (⟨Λ (Hc p), hmem p⟩ : Pinned.puncturedTorus) :=
    Continuous.subtype_mk (continuousOn_Λ.comp_continuous hHc hne0) _
  have hw : Λ w ∈ Pinned.puncturedTorus := by
    have := hmem (1, 1)
    rwa [h1] at this
  refine ⟨⟨Λ w, hw⟩, ⟨⟨⟨fun p => ⟨Λ (Hc p), hmem p⟩, hcont⟩, ?_, ?_⟩⟩⟩
  · intro θ
    apply Subtype.ext
    show Λ (Hc (0, θ)) = _
    rw [h0]
    exact Λ_Θ (hδ θ)
  · intro θ
    apply Subtype.ext
    show Λ (Hc (1, θ)) = Λ w
    rw [h1]

theorem peripheral_of_plane
    (hδ : ∀ θ, ((δ θ : Pinned.puncturedTorus) : Circle × Circle).2 ≠ 1)
    (Ac : Circle × ℝ → ℂ) (hAc : Continuous Ac) (h0 : ∀ θ, Ac (θ, 0) = pc δ θ)
    (hinj : ∀ θ θ' (t t' : ℝ), t ∈ Ico (0:ℝ) 1 → t' ∈ Ico (0:ℝ) 1 →
      Ac (θ, t) = Ac (θ', t') → θ = θ' ∧ t = t')
    (hne0 : ∀ x, Ac x ≠ 0) (hne1 : ∀ θ (t : ℝ), t ∈ Ico (0:ℝ) 1 → Ac (θ, t) ≠ -1)
    (h1 : ∀ θ, Ac (θ, 1) = -1) :
    ∃ A : C(Circle × Ico (0 : ℝ) 1, Pinned.puncturedTorus),
      Topology.IsClosedEmbedding A ∧ ∀ θ, A (θ, 0) = δ θ := by
  have hmem : ∀ p : Circle × Ico (0:ℝ) 1, Λ (Ac (p.1, (p.2 : ℝ))) ∈ Pinned.puncturedTorus :=
    fun p => mem_puncturedTorus.mpr
      (fun h => hne1 p.1 p.2 p.2.2 (by rw [← Θ_Λ (hne0 _), h, Θ_pp]))
  have hjc : Continuous fun p : Circle × Ico (0:ℝ) 1 => (p.1, (p.2 : ℝ)) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hcont : Continuous fun p : Circle × Ico (0:ℝ) 1 =>
      (⟨Λ (Ac (p.1, (p.2 : ℝ))), hmem p⟩ : Pinned.puncturedTorus) :=
    Continuous.subtype_mk (continuousOn_Λ.comp_continuous (hAc.comp hjc) (fun p => hne0 _)) _
  refine ⟨⟨_, hcont⟩, ?_, ?_⟩
  · refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap hcont ?_ ?_
    · intro p p' h
      have h' : Λ (Ac (p.1, (p.2:ℝ))) = Λ (Ac (p'.1, (p'.2:ℝ))) := congrArg Subtype.val h
      have h'' : Ac (p.1, (p.2:ℝ)) = Ac (p'.1, (p'.2:ℝ)) := by
        rw [← Θ_Λ (hne0 (p.1, (p.2:ℝ))), h', Θ_Λ (hne0 _)]
      obtain ⟨e1, e2⟩ := hinj _ _ _ _ p.2.2 p'.2.2 h''
      exact Prod.ext e1 (Subtype.ext e2)
    · intro C hC
      have hKsub : closure ((fun p : Circle × Ico (0:ℝ) 1 => (p.1, (p.2 : ℝ))) '' C) ⊆
          (univ : Set Circle) ×ˢ Icc (0:ℝ) 1 :=
        closure_minimal (by
          rintro _ ⟨p, -, rfl⟩
          exact ⟨mem_univ _, p.2.2.1, p.2.2.2.le⟩) (isClosed_univ.prod isClosed_Icc)
      have hKc : IsCompact (closure ((fun p : Circle × Ico (0:ℝ) 1 => (p.1, (p.2 : ℝ))) '' C)) :=
        (isCompact_univ.prod isCompact_Icc).of_isClosed_subset isClosed_closure hKsub
      have himg : IsCompact (Λ '' (Ac ''
          closure ((fun p : Circle × Ico (0:ℝ) 1 => (p.1, (p.2 : ℝ))) '' C))) :=
        (hKc.image hAc).image_of_continuousOn (continuousOn_Λ.mono (by
          rintro _ ⟨x, -, rfl⟩
          exact hne0 x))
      have heq : (fun p : Circle × Ico (0:ℝ) 1 =>
          (⟨Λ (Ac (p.1, (p.2 : ℝ))), hmem p⟩ : Pinned.puncturedTorus)) '' C =
          Subtype.val ⁻¹' (Λ '' (Ac ''
            closure ((fun p : Circle × Ico (0:ℝ) 1 => (p.1, (p.2 : ℝ))) '' C))) := by
        ext x
        constructor
        · rintro ⟨p, hp, rfl⟩
          exact ⟨_, ⟨_, subset_closure ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨⟨θ, t⟩, hθt, rfl⟩, hx⟩
          have ht := (hKsub hθt).2
          have ht1 : t ≠ 1 := by
            rintro rfl
            rw [h1, ← Θ_pp, Λ_Θ pp_snd_ne_one] at hx
            exact mem_puncturedTorus.mp x.2 hx.symm
          have ht' : t ∈ Ico (0:ℝ) 1 := ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
          have hind : Topology.IsInducing (fun p : Circle × Ico (0:ℝ) 1 => (p.1, (p.2 : ℝ))) :=
            Topology.IsInducing.prodMap Topology.IsInducing.id Topology.IsInducing.subtypeVal
          have hpC : ((θ, ⟨t, ht'⟩) : Circle × Ico (0:ℝ) 1) ∈ C := by
            rw [← hC.closure_eq, hind.closure_eq_preimage_closure_image]
            exact hθt
          exact ⟨_, hpC, Subtype.ext hx⟩
      have hgoal : IsClosed ((fun p : Circle × Ico (0:ℝ) 1 =>
          (⟨Λ (Ac (p.1, (p.2 : ℝ))), hmem p⟩ : Pinned.puncturedTorus)) '' C) := by
        rw [heq]
        exact himg.isClosed.preimage continuous_subtype_val
      exact hgoal
  · intro θ
    apply Subtype.ext
    show Λ (Ac (θ, ((0 : Ico (0:ℝ) 1) : ℝ))) = _
    rw [show ((0 : Ico (0:ℝ) 1) : ℝ) = 0 from rfl, h0]
    exact Λ_Θ (hδ θ)

end Transfer

end JS
namespace JS
open Complex Metric Set Filter Topology

/-- inversion in the unit circle -/
noncomputable def kap (z : ℂ) : ℂ := ((starRingEnd ℂ) z)⁻¹

theorem kap_kap (z : ℂ) : kap (kap z) = z := by
  unfold kap
  rw [map_inv₀, Complex.conj_conj, inv_inv]

theorem norm_kap (z : ℂ) : ‖kap z‖ = ‖z‖⁻¹ := by
  unfold kap
  rw [norm_inv, Complex.norm_conj]

theorem kap_ne_zero {z : ℂ} (hz : z ≠ 0) : kap z ≠ 0 := by
  unfold kap
  exact inv_ne_zero (by simpa using hz)

theorem kap_of_norm_one {u : ℂ} (hu : ‖u‖ = 1) : kap u = u := by
  unfold kap
  apply inv_eq_of_mul_eq_one_left
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
  norm_num

theorem continuousOn_kap : ContinuousOn kap {z : ℂ | z ≠ 0} := by
  unfold kap
  exact Complex.continuous_conj.continuousOn.inv₀ (fun z hz => by simpa using hz)

theorem kap_real_mul (s : ℝ) (v : ℂ) : kap ((s : ℂ) * v) = (s : ℂ)⁻¹ * kap v := by
  unfold kap
  rw [map_mul, Complex.conj_ofReal, mul_inv]

theorem kap_injective : Function.Injective kap := fun x y h => by
  rw [← kap_kap x, ← kap_kap y, h]

theorem kap_zero : kap 0 = 0 := by
  unfold kap; simp

theorem inversion_component {c : Circle → ℂ} (hc : Continuous c) (hinj : Function.Injective c)
    (h0 : (0:ℂ) ∉ range c) (hbd : Bornology.IsBounded (comp c 0)) :
    Bornology.IsBounded (comp (fun θ => kap (c θ)) 0) ∧
    (∀ w ∈ comp (fun θ => kap (c θ)) 0, w ≠ 0 → kap w ∉ closure (comp c 0)) ∧
    (∀ z, z ∉ closure (comp c 0) → kap z ∈ comp (fun θ => kap (c θ)) 0) := by
  have hJ : IsClosed (range c) := (isCompact_range hc).isClosed
  have hUo : IsOpen (comp c 0) := hJ.isOpen_compl.connectedComponentIn
  have h0U : (0:ℂ) ∈ comp c 0 := mem_connectedComponentIn h0
  have hcl : closure (comp c 0) ⊆ comp c 0 ∪ range c := closure_component_subset hJ 0
  have hJcl : range c ⊆ closure (comp c 0) := by
    rw [← frontier_component_eq hc hinj h0]; exact frontier_subset_closure
  have hcne : ∀ θ, c θ ≠ 0 := fun θ h => h0 ⟨θ, h⟩
  have hc' : Continuous fun θ => kap (c θ) := continuousOn_kap.comp_continuous hc hcne
  have hinj' : Function.Injective fun θ => kap (c θ) := fun θ θ' h => hinj (kap_injective h)
  have h0' : (0:ℂ) ∉ range fun θ => kap (c θ) := by
    rintro ⟨θ, hθ⟩
    exact kap_ne_zero (hcne θ) hθ
  have hrange : ∀ w, w ∈ (range fun θ => kap (c θ)) ↔ w ≠ 0 ∧ kap w ∈ range c := by
    intro w
    constructor
    · rintro ⟨θ, rfl⟩
      exact ⟨kap_ne_zero (hcne θ), by rw [kap_kap]; exact ⟨θ, rfl⟩⟩
    · rintro ⟨-, θ, hθ⟩
      exact ⟨θ, by
        show kap (c θ) = w
        rw [hθ, kap_kap]⟩
  obtain ⟨R, hR⟩ := hbd.closure.subset_ball (0:ℂ)
  have hRpos : 0 < R := by
    have := hR (subset_closure h0U)
    rwa [mem_ball, dist_self] at this
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hUo 0 h0U
  have hS₁o : IsOpen {w : ℂ | w = 0 ∨ kap w ∉ closure (comp c 0)} := by
    have heq : {w : ℂ | w = 0 ∨ kap w ∉ closure (comp c 0)} =
        ball 0 R⁻¹ ∪ ({w : ℂ | w ≠ 0} ∩ kap ⁻¹' (closure (comp c 0))ᶜ) := by
      ext w
      constructor
      · rintro (rfl | h)
        · exact Or.inl (mem_ball_self (inv_pos.mpr hRpos))
        · by_cases hw : w = 0
          · exact Or.inl (by rw [hw]; exact mem_ball_self (inv_pos.mpr hRpos))
          · exact Or.inr ⟨hw, h⟩
      · rintro (h | ⟨-, h⟩)
        · by_cases hw : w = 0
          · exact Or.inl hw
          · right
            intro hmem
            have h1 := hR hmem
            rw [mem_ball, dist_zero_right, norm_kap] at h1
            rw [mem_ball, dist_zero_right] at h
            have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
            rw [inv_lt_comm₀ hwpos hRpos] at h1
            linarith
        · exact Or.inr h
    rw [heq]
    exact isOpen_ball.union (continuousOn_kap.isOpen_inter_preimage isOpen_ne
      isClosed_closure.isOpen_compl)
  have hS₂o : IsOpen ({w : ℂ | w ≠ 0} ∩ kap ⁻¹' (comp c 0)) :=
    continuousOn_kap.isOpen_inter_preimage isOpen_ne hUo
  have hSdisj : Disjoint {w : ℂ | w = 0 ∨ kap w ∉ closure (comp c 0)}
      ({w : ℂ | w ≠ 0} ∩ kap ⁻¹' (comp c 0)) := by
    rw [Set.disjoint_left]
    rintro w (h | h) ⟨hw, hwU⟩
    · exact hw h
    · exact h (subset_closure hwU)
  have hScov : (range fun θ => kap (c θ))ᶜ ⊆ {w : ℂ | w = 0 ∨ kap w ∉ closure (comp c 0)} ∪
      ({w : ℂ | w ≠ 0} ∩ kap ⁻¹' (comp c 0)) := by
    intro w hw
    by_cases hw0 : w = 0
    · exact Or.inl (Or.inl hw0)
    · by_cases hwcl : kap w ∈ closure (comp c 0)
      · right
        refine ⟨hw0, ?_⟩
        rcases hcl hwcl with h | h
        · exact h
        · exact absurd ((hrange w).mpr ⟨hw0, h⟩) hw
      · exact Or.inl (Or.inr hwcl)
  have hS₁b : Bornology.IsBounded {w : ℂ | w = 0 ∨ kap w ∉ closure (comp c 0)} := by
    refine (Metric.isBounded_closedBall (x := (0:ℂ)) (r := ε⁻¹)).subset ?_
    rintro w (rfl | h)
    · exact mem_closedBall_self (inv_pos.mpr hε).le
    · rw [mem_closedBall, dist_zero_right]
      by_cases hw : w = 0
      · rw [hw, norm_zero]; exact (inv_pos.mpr hε).le
      · have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
        have h1 : ε ≤ ‖kap w‖ := by
          by_contra hlt
          push Not at hlt
          exact h (subset_closure (hεU (by rw [mem_ball, dist_zero_right]; exact hlt)))
        rw [norm_kap] at h1
        rw [le_inv_comm₀ hwpos hε]
        exact h1
  have hsub : ∀ w, w ∉ (range fun θ => kap (c θ)) → (w = 0 ∨ kap w ∉ closure (comp c 0)) →
      comp (fun θ => kap (c θ)) w ⊆ {w : ℂ | w = 0 ∨ kap w ∉ closure (comp c 0)} := by
    intro w hw hwS
    exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hS₁o hS₂o hSdisj
      ((connectedComponentIn_subset _ _).trans hScov) ⟨w, mem_connectedComponentIn hw, hwS⟩
  have hbd' : Bornology.IsBounded (comp (fun θ => kap (c θ)) 0) :=
    hS₁b.subset (hsub 0 h0' (Or.inl rfl))
  refine ⟨hbd', ?_, ?_⟩
  · intro w hw hw0
    rcases hsub 0 h0' (Or.inl rfl) hw with h | h
    · exact absurd h hw0
    · exact h
  · intro z hz
    have hz0 : z ≠ 0 := fun h => hz (subset_closure (h ▸ h0U))
    have hkz : kap z ≠ 0 := kap_ne_zero hz0
    have hkk : kap (kap z) ∉ closure (comp c 0) := by rw [kap_kap]; exact hz
    have hnr : kap z ∉ range fun θ => kap (c θ) := by
      intro h
      have := ((hrange _).mp h).2
      rw [kap_kap] at this
      exact hz (hJcl this)
    have hb'' : Bornology.IsBounded (comp (fun θ => kap (c θ)) (kap z)) :=
      hS₁b.subset (hsub _ hnr (Or.inr hkk))
    have := bounded_component_unique hc' hinj' hnr h0' hb'' hbd'
    rw [← this]
    exact mem_connectedComponentIn hnr

end JS
namespace JS
open Complex Metric Set Filter Topology

theorem exists_global_homeo {c : Circle → ℂ} (hc : Continuous c) (hinj : Function.Injective c)
    (h0 : (0:ℂ) ∉ range c) (hbd : Bornology.IsBounded (comp c 0)) :
    ∃ H : ℂ ≃ₜ ℂ, H 0 = 0 ∧ DifferentiableOn ℂ H (ball 0 1) ∧ deriv H 0 ≠ 0 ∧
      H '' sphere 0 1 = range c ∧ H '' closedBall 0 1 = closure (comp c 0) := by
  classical
  obtain ⟨hbd', hS, hO2⟩ := inversion_component hc hinj h0 hbd
  have hJ : IsClosed (range c) := (isCompact_range hc).isClosed
  have h0U : (0:ℂ) ∈ comp c 0 := mem_connectedComponentIn h0
  have hcne : ∀ θ, c θ ≠ 0 := fun θ h => h0 ⟨θ, h⟩
  have hc' : Continuous fun θ => kap (c θ) := continuousOn_kap.comp_continuous hc hcne
  have hinj' : Function.Injective fun θ => kap (c θ) := fun θ θ' h => hinj (kap_injective h)
  have h0' : (0:ℂ) ∉ range fun θ => kap (c θ) := by
    rintro ⟨θ, hθ⟩
    exact kap_ne_zero (hcne θ) hθ
  obtain ⟨Φ, Ψ', hΦc, hΨc, hΦ, hΨ, hΦb, hΦs, hΨb, hΨs, hΦ0, hΦd, hΦd'⟩ := core2 hc hinj h0 hbd
  obtain ⟨Φ₂, Ψ₂, hΦ₂c, hΨ₂c, hΦ₂, hΨ₂, hΦ₂b, hΦ₂s, hΨ₂b, hΨ₂s, hΦ₂0, -, -⟩ :=
    core2 hc' hinj' h0' hbd'
  have hJcl : range c ⊆ closure (comp c 0) := by
    rw [← frontier_component_eq hc hinj h0]; exact frontier_subset_closure
  have hJcl' : (range fun θ => kap (c θ)) ⊆ closure (comp (fun θ => kap (c θ)) 0) := by
    rw [← frontier_component_eq hc' hinj' h0']; exact frontier_subset_closure
  have hΦinj : ∀ y ∈ closedBall (0:ℂ) 1, ∀ y' ∈ closedBall (0:ℂ) 1, Φ y = Φ y' → y = y' := by
    intro y hy y' hy' h
    rw [← (hΦ y hy).2, ← (hΦ y' hy').2, h]
  have hΦ₂inj : ∀ y ∈ closedBall (0:ℂ) 1, ∀ y' ∈ closedBall (0:ℂ) 1, Φ₂ y = Φ₂ y' → y = y' := by
    intro y hy y' hy' h
    rw [← (hΦ₂ y hy).2, ← (hΦ₂ y' hy').2, h]
  have hkΦ : ∀ u ∈ sphere (0:ℂ) 1, kap (Φ u) ∈ range fun θ => kap (c θ) := fun u hu => by
    obtain ⟨θ, hθ⟩ := hΦs u hu
    exact ⟨θ, by show kap (c θ) = kap (Φ u); rw [hθ]⟩
  obtain ⟨τ, hτdef⟩ : ∃ τ : ℂ → ℂ, τ = fun u => Ψ₂ (kap (Φ u)) := ⟨_, rfl⟩
  have hτs : ∀ u ∈ sphere (0:ℂ) 1, τ u ∈ sphere (0:ℂ) 1 := fun u hu => by
    rw [hτdef]; exact hΨ₂s _ (hkΦ u hu)
  have hτΦ : ∀ u ∈ sphere (0:ℂ) 1, kap (Φ₂ (τ u)) = Φ u := fun u hu => by
    rw [hτdef]
    show kap (Φ₂ (Ψ₂ (kap (Φ u)))) = Φ u
    rw [(hΨ₂ _ (hJcl' (hkΦ u hu))).2, kap_kap]
  have hτc : ContinuousOn τ (sphere 0 1) := by
    rw [hτdef]
    refine hΨ₂c.comp (continuousOn_kap.comp (hΦc.mono sphere_subset_closedBall) ?_) ?_
    · intro u hu
      obtain ⟨θ, hθ⟩ := hΦs u hu
      show Φ u ≠ 0
      rw [← hθ]; exact hcne θ
    · intro u hu
      exact hJcl' (hkΦ u hu)
  obtain ⟨ξ, hξdef⟩ : ∃ ξ : ℂ → ℂ, ξ = fun w => (‖w‖ : ℂ)⁻¹ * τ (w / (‖w‖ : ℂ)) := ⟨_, rfl⟩
  have hnn : ∀ w : ℂ, 1 ≤ ‖w‖ → (‖w‖ : ℂ) ≠ 0 := fun w hw => by
    have : ‖w‖ ≠ 0 := by linarith
    exact_mod_cast this
  have hdir : ∀ w : ℂ, 1 ≤ ‖w‖ → w / (‖w‖ : ℂ) ∈ sphere (0:ℂ) 1 := by
    intro w hw
    rw [mem_sphere, dist_zero_right, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), div_self (by linarith)]
  have hξn : ∀ w : ℂ, 1 ≤ ‖w‖ → ‖ξ w‖ = ‖w‖⁻¹ := by
    intro w hw
    have := hτs _ (hdir w hw)
    rw [mem_sphere, dist_zero_right] at this
    rw [hξdef]
    simp only
    rw [norm_mul, this, mul_one, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  have hξmem : ∀ w : ℂ, 1 ≤ ‖w‖ → ξ w ∈ closedBall (0:ℂ) 1 := by
    intro w hw
    rw [mem_closedBall, dist_zero_right, hξn w hw]
    exact inv_le_one_of_one_le₀ hw
  have hξne : ∀ w : ℂ, 1 ≤ ‖w‖ → ξ w ≠ 0 := by
    intro w hw h
    have := hξn w hw
    rw [h, norm_zero] at this
    have hpos : 0 < ‖w‖⁻¹ := inv_pos.mpr (by linarith)
    linarith
  have hΦ₂ξne : ∀ w : ℂ, 1 ≤ ‖w‖ → Φ₂ (ξ w) ≠ 0 := by
    intro w hw h
    apply hξne w hw
    exact hΦ₂inj _ (hξmem w hw) _ (mem_closedBall_self zero_le_one) (by rw [h, hΦ₂0])
  have hGsph : ∀ u ∈ sphere (0:ℂ) 1, kap (Φ₂ (ξ u)) = Φ u := by
    intro u hu
    have hun : ‖u‖ = 1 := by rwa [mem_sphere, dist_zero_right] at hu
    have : ξ u = τ u := by
      rw [hξdef]
      simp only
      rw [hun]
      simp
    rw [this]
    exact hτΦ u hu
  have hGc : ContinuousOn (fun w => kap (Φ₂ (ξ w))) {w : ℂ | 1 ≤ ‖w‖} := by
    have h1 : ContinuousOn (fun w : ℂ => w / (‖w‖ : ℂ)) {w : ℂ | 1 ≤ ‖w‖} :=
      continuousOn_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousOn hnn
    have h2 : ContinuousOn (fun w : ℂ => τ (w / (‖w‖ : ℂ))) {w : ℂ | 1 ≤ ‖w‖} :=
      hτc.comp h1 (fun w hw => hdir w hw)
    have h3 : ContinuousOn ξ {w : ℂ | 1 ≤ ‖w‖} := by
      rw [hξdef]
      exact ((Complex.continuous_ofReal.comp continuous_norm).continuousOn.inv₀ hnn).mul h2
    have h4 : ContinuousOn (fun w : ℂ => Φ₂ (ξ w)) {w : ℂ | 1 ≤ ‖w‖} :=
      hΦ₂c.comp h3 (fun w hw => hξmem w hw)
    exact continuousOn_kap.comp h4 (fun w hw => hΦ₂ξne w hw)
  obtain ⟨Hf, hHfdef⟩ : ∃ Hf : ℂ → ℂ,
      Hf = fun w => if ‖w‖ ≤ 1 then Φ w else kap (Φ₂ (ξ w)) := ⟨_, rfl⟩
  have hHf_le : ∀ w : ℂ, ‖w‖ ≤ 1 → Hf w = Φ w := fun w hw => by
    rw [hHfdef]; simp only; rw [if_pos hw]
  have hHf_gt : ∀ w : ℂ, 1 < ‖w‖ → Hf w = kap (Φ₂ (ξ w)) := fun w hw => by
    rw [hHfdef]; simp only; rw [if_neg (not_le.mpr hw)]
  have hHfc : Continuous Hf := by
    have h1 : ContinuousOn Hf (closedBall 0 1) := hΦc.congr (fun w hw =>
      hHf_le w (by rwa [mem_closedBall, dist_zero_right] at hw))
    have h2 : ContinuousOn Hf {w : ℂ | 1 ≤ ‖w‖} := hGc.congr (fun w hw => by
      rcases (show (1:ℝ) ≤ ‖w‖ from hw).lt_or_eq with h | h
      · exact hHf_gt w h
      · rw [hHf_le w h.symm.le]
        exact (hGsph w (by rw [mem_sphere, dist_zero_right]; exact h.symm)).symm)
    have h3 := h1.union_of_isClosed h2 isClosed_closedBall
      (isClosed_le continuous_const continuous_norm)
    have h4 : closedBall (0:ℂ) 1 ∪ {w : ℂ | 1 ≤ ‖w‖} = univ := by
      ext w
      refine ⟨fun _ => mem_univ _, fun _ => ?_⟩
      rcases le_total ‖w‖ 1 with h | h
      · exact Or.inl (by rwa [mem_closedBall, dist_zero_right])
      · exact Or.inr h
    rw [h4] at h3
    exact continuousOn_univ.mp h3
  have hHin : ∀ w : ℂ, ‖w‖ ≤ 1 → Hf w ∈ closure (comp c 0) := fun w hw => by
    rw [hHf_le w hw]
    exact (hΦ w (by rwa [mem_closedBall, dist_zero_right])).1
  have hHout : ∀ w : ℂ, 1 < ‖w‖ → Hf w ∉ closure (comp c 0) := by
    intro w hw
    rw [hHf_gt w hw]
    have hξb : ξ w ∈ ball (0:ℂ) 1 := by
      rw [mem_ball, dist_zero_right, hξn w hw.le]
      exact inv_lt_one_of_one_lt₀ hw
    exact hS _ (hΦ₂b _ hξb) (hΦ₂ξne w hw.le)
  have hinjH : Function.Injective Hf := by
    intro w w' h
    rcases le_or_gt ‖w‖ 1 with hw | hw <;> rcases le_or_gt ‖w'‖ 1 with hw' | hw'
    · rw [hHf_le w hw, hHf_le w' hw'] at h
      exact hΦinj _ (by rwa [mem_closedBall, dist_zero_right]) _
        (by rwa [mem_closedBall, dist_zero_right]) h
    · exfalso
      exact hHout w' hw' (h ▸ hHin w hw)
    · exfalso
      exact hHout w hw (h.symm ▸ hHin w' hw')
    · rw [hHf_gt w hw, hHf_gt w' hw'] at h
      have h1 := kap_injective h
      have h2 := hΦ₂inj _ (hξmem w hw.le) _ (hξmem w' hw'.le) h1
      have hn : ‖w‖ = ‖w'‖ := by
        have := congrArg norm h2
        rw [hξn w hw.le, hξn w' hw'.le] at this
        exact inv_injective this
      have hτeq : τ (w / (‖w‖ : ℂ)) = τ (w' / (‖w'‖ : ℂ)) := by
        rw [hξdef] at h2
        simp only at h2
        rw [hn] at h2 ⊢
        exact mul_left_cancel₀ (inv_ne_zero (hnn w' hw'.le)) h2
      have hu := hdir w hw.le
      have hu' := hdir w' hw'.le
      have h3 : Φ (w / (‖w‖ : ℂ)) = Φ (w' / (‖w'‖ : ℂ)) := by
        rw [← hτΦ _ hu, ← hτΦ _ hu', hτeq]
      have h4 := hΦinj _ (sphere_subset_closedBall hu) _ (sphere_subset_closedBall hu') h3
      have hnw := hnn w hw.le
      have hnw' := hnn w' hw'.le
      calc w = (‖w‖ : ℂ) * (w / (‖w‖ : ℂ)) := by field_simp
        _ = (‖w'‖ : ℂ) * (w' / (‖w'‖ : ℂ)) := by rw [h4, hn]
        _ = w' := by field_simp
  have hsurjH : Function.Surjective Hf := by
    intro z
    by_cases hz : z ∈ closure (comp c 0)
    · refine ⟨Ψ' z, ?_⟩
      have h1 := (hΨ z hz).1
      rw [mem_closedBall, dist_zero_right] at h1
      rw [hHf_le _ h1]
      exact (hΨ z hz).2
    · have hkz := hO2 z hz
      obtain ⟨η, hηdef⟩ : ∃ η, η = Ψ₂ (kap z) := ⟨_, rfl⟩
      have hηb : η ∈ ball (0:ℂ) 1 := by rw [hηdef]; exact hΨ₂b _ hkz
      have hΦη : Φ₂ η = kap z := by rw [hηdef]; exact (hΨ₂ _ (subset_closure hkz)).2
      have hz0 : z ≠ 0 := fun h => hz (subset_closure (h ▸ h0U))
      have hη0 : η ≠ 0 := by
        intro h
        rw [h, hΦ₂0] at hΦη
        exact kap_ne_zero hz0 hΦη.symm
      have hηn : 0 < ‖η‖ := norm_pos_iff.mpr hη0
      have hηlt : ‖η‖ < 1 := by rwa [mem_ball, dist_zero_right] at hηb
      have hηc : (‖η‖ : ℂ) ≠ 0 := by exact_mod_cast hηn.ne'
      have hv : η / (‖η‖ : ℂ) ∈ sphere (0:ℂ) 1 := by
        rw [mem_sphere, dist_zero_right, norm_div, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg _), div_self hηn.ne']
      obtain ⟨θ, hθ⟩ := hΦ₂s _ hv
      have hθ' : kap (c θ) = Φ₂ (η / (‖η‖ : ℂ)) := hθ
      have hkΦ₂v : kap (Φ₂ (η / (‖η‖ : ℂ))) = c θ := by rw [← hθ', kap_kap]
      have hu : Ψ' (c θ) ∈ sphere (0:ℂ) 1 := hΨs _ ⟨θ, rfl⟩
      have hΦu : Φ (Ψ' (c θ)) = c θ := (hΨ _ (hJcl ⟨θ, rfl⟩)).2
      have hτu : τ (Ψ' (c θ)) = η / (‖η‖ : ℂ) := by
        rw [hτdef]
        show Ψ₂ (kap (Φ (Ψ' (c θ)))) = η / (‖η‖ : ℂ)
        rw [hΦu, ← hkΦ₂v, kap_kap]
        exact (hΦ₂ _ (sphere_subset_closedBall hv)).2
      have hun : ‖Ψ' (c θ)‖ = 1 := by rwa [mem_sphere, dist_zero_right] at hu
      have hwn : ‖((‖η‖⁻¹ : ℝ) : ℂ) * Ψ' (c θ)‖ = ‖η‖⁻¹ := by
        rw [norm_mul, hun, mul_one, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hηn.le)]
      have hwgt : 1 < ‖((‖η‖⁻¹ : ℝ) : ℂ) * Ψ' (c θ)‖ := by
        rw [hwn]; exact (one_lt_inv₀ hηn).mpr hηlt
      refine ⟨((‖η‖⁻¹ : ℝ) : ℂ) * Ψ' (c θ), ?_⟩
      rw [hHf_gt _ hwgt]
      have hξw : ξ (((‖η‖⁻¹ : ℝ) : ℂ) * Ψ' (c θ)) = η := by
        rw [hξdef]
        simp only
        rw [hwn]
        have hdiv : ((‖η‖⁻¹ : ℝ) : ℂ) * Ψ' (c θ) / ((‖η‖⁻¹ : ℝ) : ℂ) = Ψ' (c θ) := by
          push_cast
          field_simp
        rw [hdiv, hτu]
        push_cast
        field_simp
      rw [hξw, hΦη, kap_kap]
  have hproper : IsProperMap Hf := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨hHfc, fun K hK => ?_⟩
    obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0:ℂ)
    have hΦ₂cont : ContinuousWithinAt Φ₂ (closedBall 0 1) 0 :=
      hΦ₂c 0 (mem_closedBall_self zero_le_one)
    have hpos1 : (0:ℝ) < (|R₀| + 1)⁻¹ := by positivity
    obtain ⟨δ₀, hδ₀, hδ⟩ := Metric.continuousWithinAt_iff.mp hΦ₂cont (|R₀| + 1)⁻¹ hpos1
    refine (isCompact_closedBall (0:ℂ) (max 1 (δ₀⁻¹ + 1))).of_isClosed_subset
      (hK.isClosed.preimage hHfc) ?_
    intro w hw
    rw [mem_closedBall, dist_zero_right]
    by_contra hlt
    push Not at hlt
    have hw1 : 1 < ‖w‖ := lt_of_le_of_lt (le_max_left _ _) hlt
    have hwδ : δ₀⁻¹ < ‖w‖ := by
      have := le_max_right 1 (δ₀⁻¹ + 1)
      linarith
    have hξsmall : dist (ξ w) 0 < δ₀ := by
      rw [dist_zero_right, hξn w hw1.le]
      exact inv_lt_of_inv_lt₀ hδ₀ hwδ
    have h1 := hδ (hξmem w hw1.le) hξsmall
    rw [hΦ₂0, dist_zero_right] at h1
    have h2 : ‖Hf w‖ ≤ R₀ := by
      have := hR₀ hw
      rwa [mem_closedBall, dist_zero_right] at this
    rw [hHf_gt w hw1, norm_kap] at h2
    have hpos : 0 < ‖Φ₂ (ξ w)‖ := norm_pos_iff.mpr (hΦ₂ξne w hw1.le)
    have h3 : |R₀| + 1 < ‖Φ₂ (ξ w)‖⁻¹ := by
      rw [lt_inv_comm₀ (by positivity) hpos]
      exact h1
    linarith [le_abs_self R₀]
  have hemb := Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap hHfc hinjH
    hproper.isClosedMap
  have h0ball : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self one_pos
  have hHfball : ∀ w ∈ ball (0:ℂ) 1, Hf w = Φ w := fun w hw =>
    hHf_le w (le_of_lt (by rwa [mem_ball, dist_zero_right] at hw))
  refine ⟨(Equiv.ofBijective Hf ⟨hinjH, hsurjH⟩).toHomeomorphOfIsInducing hemb.isInducing,
    ?_, ?_, ?_, ?_, ?_⟩
  · change Hf 0 = 0
    rw [hHfball 0 h0ball, hΦ0]
  · change DifferentiableOn ℂ Hf (ball 0 1)
    exact hΦd.congr hHfball
  · change deriv Hf 0 ≠ 0
    have : Hf =ᶠ[𝓝 0] Φ := by
      filter_upwards [isOpen_ball.mem_nhds h0ball] with w hw using hHfball w hw
    rw [this.deriv_eq]
    exact hΦd'
  · change Hf '' sphere 0 1 = range c
    apply Subset.antisymm
    · rintro _ ⟨u, hu, rfl⟩
      rw [hHf_le u (by rw [mem_sphere, dist_zero_right] at hu; exact hu.le)]
      exact hΦs u hu
    · rintro _ ⟨θ, rfl⟩
      have hu : Ψ' (c θ) ∈ sphere (0:ℂ) 1 := hΨs _ ⟨θ, rfl⟩
      refine ⟨Ψ' (c θ), hu, ?_⟩
      rw [hHf_le _ (by rw [mem_sphere, dist_zero_right] at hu; exact hu.le)]
      exact (hΨ _ (hJcl ⟨θ, rfl⟩)).2
  · change Hf '' closedBall 0 1 = closure (comp c 0)
    apply Subset.antisymm
    · rintro _ ⟨w, hw, rfl⟩
      exact hHin w (by rwa [mem_closedBall, dist_zero_right] at hw)
    · intro z hz
      have h1 := (hΨ z hz).1
      refine ⟨Ψ' z, h1, ?_⟩
      rw [mem_closedBall, dist_zero_right] at h1
      rw [hHf_le _ h1]
      exact (hΨ z hz).2

end JS
namespace JS
open Complex Metric Set Filter Topology

/-- cutoff function -/
noncomputable def chi (s₀ r : ℝ) : ℝ := max 0 (min 1 (2 - r / s₀))

theorem chi_nonneg (s₀ r : ℝ) : 0 ≤ chi s₀ r := le_max_left _ _

theorem chi_le_one (s₀ r : ℝ) : chi s₀ r ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem chi_of_le {s₀ r : ℝ} (hs₀ : 0 < s₀) (h : r ≤ s₀) : chi s₀ r = 1 := by
  unfold chi
  have : 1 ≤ 2 - r / s₀ := by
    have := (div_le_one hs₀).mpr h
    linarith
  rw [min_eq_left this, max_eq_right zero_le_one]

theorem chi_of_ge {s₀ r : ℝ} (hs₀ : 0 < s₀) (h : 2 * s₀ ≤ r) : chi s₀ r = 0 := by
  unfold chi
  have : 2 - r / s₀ ≤ 0 := by
    have := (le_div_iff₀ hs₀).mpr h
    linarith
  rw [min_eq_right (by linarith), max_eq_left this]

theorem chi_lipschitz {s₀ : ℝ} (hs₀ : 0 < s₀) (r r' : ℝ) :
    |chi s₀ r - chi s₀ r'| ≤ |r - r'| / s₀ := by
  unfold chi
  calc |max 0 (min 1 (2 - r / s₀)) - max 0 (min 1 (2 - r' / s₀))|
      ≤ max |(0:ℝ) - 0| |min 1 (2 - r / s₀) - min 1 (2 - r' / s₀)| :=
        abs_max_sub_max_le_max _ _ _ _
    _ = |min 1 (2 - r / s₀) - min 1 (2 - r' / s₀)| := by simp
    _ ≤ max |(1:ℝ) - 1| |(2 - r / s₀) - (2 - r' / s₀)| := abs_min_sub_min_le_max _ _ _ _
    _ = |r - r'| / s₀ := by
        rw [sub_self, abs_zero, max_eq_right (abs_nonneg _),
          show (2 - r / s₀) - (2 - r' / s₀) = -((r - r') / s₀) by ring, abs_neg, abs_div,
          abs_of_pos hs₀]

theorem cutoff_lipschitz {ψ : ℂ → ℂ} {s₀ ε : ℝ} (hs₀ : 0 < s₀) (hε : 0 ≤ ε) (hψ0 : ψ 0 = 0)
    (hψ : ∀ x ∈ ball (0:ℂ) (3 * s₀), ∀ y ∈ ball (0:ℂ) (3 * s₀), ‖ψ x - ψ y‖ ≤ ε * ‖x - y‖)
    (x y : ℂ) :
    ‖(chi s₀ ‖x‖ : ℂ) * ψ x - (chi s₀ ‖y‖ : ℂ) * ψ y‖ ≤ 3 * ε * ‖x - y‖ := by
  have key : ∀ x y : ℂ, ‖y‖ < 2 * s₀ →
      ‖(chi s₀ ‖x‖ : ℂ) * ψ x - (chi s₀ ‖y‖ : ℂ) * ψ y‖ ≤ 3 * ε * ‖x - y‖ := by
    intro x y hy
    have hyb : y ∈ ball (0:ℂ) (3 * s₀) := by rw [mem_ball, dist_zero_right]; linarith
    have h0b : (0:ℂ) ∈ ball (0:ℂ) (3 * s₀) := mem_ball_self (by linarith)
    have hψy : ‖ψ y‖ ≤ ε * (2 * s₀) := by
      have := hψ y hyb 0 h0b
      rw [hψ0, sub_zero, sub_zero] at this
      calc ‖ψ y‖ ≤ ε * ‖y‖ := this
        _ ≤ ε * (2 * s₀) := mul_le_mul_of_nonneg_left hy.le hε
    have hχ : |chi s₀ ‖x‖ - chi s₀ ‖y‖| ≤ ‖x - y‖ / s₀ :=
      (chi_lipschitz hs₀ _ _).trans
        (div_le_div_of_nonneg_right (abs_norm_sub_norm_le x y) hs₀.le)
    have hterm1 : ‖((chi s₀ ‖x‖ - chi s₀ ‖y‖ : ℝ) : ℂ) * ψ y‖ ≤ 2 * ε * ‖x - y‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |chi s₀ ‖x‖ - chi s₀ ‖y‖| * ‖ψ y‖ ≤ (‖x - y‖ / s₀) * (ε * (2 * s₀)) :=
            mul_le_mul hχ hψy (norm_nonneg _) (by positivity)
        _ = 2 * ε * ‖x - y‖ := by field_simp
    rcases lt_or_ge ‖x‖ (2 * s₀) with hx | hx
    · have hxb : x ∈ ball (0:ℂ) (3 * s₀) := by rw [mem_ball, dist_zero_right]; linarith
      have hterm2 : ‖(chi s₀ ‖x‖ : ℂ) * (ψ x - ψ y)‖ ≤ ε * ‖x - y‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (chi_nonneg _ _)]
        calc chi s₀ ‖x‖ * ‖ψ x - ψ y‖ ≤ 1 * (ε * ‖x - y‖) :=
              mul_le_mul (chi_le_one _ _) (hψ x hxb y hyb) (norm_nonneg _) zero_le_one
          _ = ε * ‖x - y‖ := one_mul _
      have heq : (chi s₀ ‖x‖ : ℂ) * ψ x - (chi s₀ ‖y‖ : ℂ) * ψ y =
          ((chi s₀ ‖x‖ - chi s₀ ‖y‖ : ℝ) : ℂ) * ψ y + (chi s₀ ‖x‖ : ℂ) * (ψ x - ψ y) := by
        push_cast; ring
      rw [heq]
      calc ‖((chi s₀ ‖x‖ - chi s₀ ‖y‖ : ℝ) : ℂ) * ψ y + (chi s₀ ‖x‖ : ℂ) * (ψ x - ψ y)‖
          ≤ ‖((chi s₀ ‖x‖ - chi s₀ ‖y‖ : ℝ) : ℂ) * ψ y‖ + ‖(chi s₀ ‖x‖ : ℂ) * (ψ x - ψ y)‖ :=
            norm_add_le _ _
        _ ≤ 3 * ε * ‖x - y‖ := by linarith
    · have hχx : chi s₀ ‖x‖ = 0 := chi_of_ge hs₀ hx
      have heq : (chi s₀ ‖x‖ : ℂ) * ψ x - (chi s₀ ‖y‖ : ℂ) * ψ y =
          ((chi s₀ ‖x‖ - chi s₀ ‖y‖ : ℝ) : ℂ) * ψ y := by
        rw [hχx]; push_cast; ring
      rw [heq]
      have : 0 ≤ ε * ‖x - y‖ := mul_nonneg hε (norm_nonneg _)
      linarith
  rcases lt_or_ge ‖y‖ (2 * s₀) with hy | hy
  · exact key x y hy
  · rcases lt_or_ge ‖x‖ (2 * s₀) with hx | hx
    · have := key y x hx
      rw [norm_sub_rev, norm_sub_rev y x] at this
      exact this
    · rw [chi_of_ge hs₀ hx, chi_of_ge hs₀ hy]
      simp only [Complex.ofReal_zero, zero_mul, sub_self, norm_zero]
      positivity

theorem linearize (H : ℂ ≃ₜ ℂ) (hH0 : H 0 = 0) (hHd : DifferentiableOn ℂ H (ball 0 1))
    (hH' : deriv H 0 ≠ 0) :
    ∃ (H' : ℂ ≃ₜ ℂ) (s₄ : ℝ), 0 < s₄ ∧ s₄ < 1 / 2 ∧
      (∀ w, ‖w‖ ≤ s₄ → H' w = deriv H 0 * w) ∧ (∀ w, 1 / 2 ≤ ‖w‖ → H' w = H w) := by
  obtain ⟨lam, hlam⟩ : ∃ lam : ℂ, lam = deriv H 0 := ⟨_, rfl⟩
  rw [← hlam] at hH' ⊢
  have h0ball : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self one_pos
  have hHD : ∀ w ∈ ball (0:ℂ) 1, HasDerivAt H (deriv H w) w := fun w hw =>
    ((hHd w hw).differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
  have hψD : ∀ w ∈ ball (0:ℂ) 1,
      HasDerivAt (fun w => lam⁻¹ * H w - w) (lam⁻¹ * deriv H w - 1) w := fun w hw =>
    ((hHD w hw).const_mul lam⁻¹).sub (hasDerivAt_id w)
  have hdc : ContinuousAt (deriv H) 0 :=
    (hHd.deriv isOpen_ball).continuousOn.continuousAt (isOpen_ball.mem_nhds h0ball)
  have htend : Tendsto (fun w => lam⁻¹ * deriv H w - 1) (𝓝 0) (𝓝 0) := by
    have : Tendsto (fun w => lam⁻¹ * deriv H w - 1) (𝓝 0) (𝓝 (lam⁻¹ * deriv H 0 - 1)) :=
      (tendsto_const_nhds.mul hdc.tendsto).sub tendsto_const_nhds
    rwa [← hlam, inv_mul_cancel₀ hH', sub_self] at this
  obtain ⟨δ, hδ, hδ2⟩ := Metric.tendsto_nhds_nhds.mp htend (1 / 8) (by norm_num)
  obtain ⟨s₀, hs₀def⟩ : ∃ s₀ : ℝ, s₀ = min δ 1 / 8 := ⟨_, rfl⟩
  have hmin : 0 < min δ 1 := lt_min hδ one_pos
  have hs₀ : 0 < s₀ := by rw [hs₀def]; positivity
  have hs₀δ : 3 * s₀ < δ := by rw [hs₀def]; linarith [min_le_left δ 1]
  have hs₀1 : 3 * s₀ < 1 := by rw [hs₀def]; linarith [min_le_right δ 1]
  have hball1 : ball (0:ℂ) (3 * s₀) ⊆ ball (0:ℂ) 1 := ball_subset_ball hs₀1.le
  have hψlip : ∀ x ∈ ball (0:ℂ) (3 * s₀), ∀ y ∈ ball (0:ℂ) (3 * s₀),
      ‖(lam⁻¹ * H x - x) - (lam⁻¹ * H y - y)‖ ≤ 1 / 8 * ‖x - y‖ := by
    intro x hx y hy
    refine Convex.norm_image_sub_le_of_norm_deriv_le (f := fun w => lam⁻¹ * H w - w)
      (fun w hw => (hψD w (hball1 hw)).differentiableAt) ?_ (convex_ball _ _) hy hx
    intro w hw
    rw [(hψD w (hball1 hw)).deriv]
    have := hδ2 (x := w) (by
      rw [dist_zero_right]
      rw [mem_ball, dist_zero_right] at hw
      linarith)
    rw [dist_zero_right] at this
    exact this.le
  have hψ0 : lam⁻¹ * H 0 - 0 = 0 := by rw [hH0]; simp
  obtain ⟨P₀, hP₀def⟩ : ∃ P₀ : ℂ → ℂ,
      P₀ = fun w => w + (chi s₀ ‖w‖ : ℂ) * (lam⁻¹ * H w - w) := ⟨_, rfl⟩
  have happrox : ApproximatesLinearOn P₀ ((ContinuousLinearEquiv.refl ℂ ℂ : ℂ ≃L[ℂ] ℂ) : ℂ →L[ℂ] ℂ)
      univ (3 / 8 : NNReal) := by
    intro x _ y _
    have := cutoff_lipschitz (ψ := fun w => lam⁻¹ * H w - w) hs₀ (by norm_num : (0:ℝ) ≤ 1 / 8)
      hψ0 hψlip x y
    have hc : (((3 / 8 : NNReal) : NNReal) : ℝ) = 3 / 8 := by
      push_cast
      norm_num
    rw [hc, hP₀def]
    change ‖x + (chi s₀ ‖x‖ : ℂ) * (lam⁻¹ * H x - x) -
        (y + (chi s₀ ‖y‖ : ℂ) * (lam⁻¹ * H y - y)) - (x - y)‖ ≤ 3 / 8 * ‖x - y‖
    have heq : x + (chi s₀ ‖x‖ : ℂ) * (lam⁻¹ * H x - x) -
        (y + (chi s₀ ‖y‖ : ℂ) * (lam⁻¹ * H y - y)) - (x - y) =
        (chi s₀ ‖x‖ : ℂ) * (lam⁻¹ * H x - x) - (chi s₀ ‖y‖ : ℂ) * (lam⁻¹ * H y - y) := by ring
    rw [heq]
    calc _ ≤ 3 * (1 / 8) * ‖x - y‖ := this
      _ = 3 / 8 * ‖x - y‖ := by ring
  have hcond : (3 / 8 : NNReal) <
      ‖((ContinuousLinearEquiv.refl ℂ ℂ : ℂ ≃L[ℂ] ℂ).symm : ℂ →L[ℂ] ℂ)‖₊⁻¹ := by
    have h1 : ‖((ContinuousLinearEquiv.refl ℂ ℂ : ℂ ≃L[ℂ] ℂ).symm : ℂ →L[ℂ] ℂ)‖₊ = 1 := by simp
    rw [h1, inv_one, ← NNReal.coe_lt_coe]
    push_cast
    norm_num
  obtain ⟨P, hPdef⟩ : ∃ P : ℂ ≃ₜ ℂ, ∀ w, P w = P₀ w :=
    ⟨happrox.toHomeomorph P₀ (Or.inr hcond), fun w => rfl⟩
  have hPnear : ∀ w : ℂ, ‖w‖ ≤ s₀ → P w = lam⁻¹ * H w := by
    intro w hw
    rw [hPdef, hP₀def]
    simp only
    rw [chi_of_le hs₀ hw]
    push_cast
    ring
  have hPfar : ∀ w : ℂ, 2 * s₀ ≤ ‖w‖ → P w = w := by
    intro w hw
    rw [hPdef, hP₀def]
    simp only
    rw [chi_of_ge hs₀ hw]
    push_cast
    ring
  have hP0 : P 0 = 0 := by
    rw [hPnear 0 (by rw [norm_zero]; exact hs₀.le), hH0, mul_zero]
  have hopen : IsOpen (P '' ball (0:ℂ) s₀) := P.isOpen_image.mpr isOpen_ball
  have h0mem : (0:ℂ) ∈ P '' ball (0:ℂ) s₀ := ⟨0, mem_ball_self hs₀, hP0⟩
  obtain ⟨s₄', hs₄', hs₄sub⟩ := Metric.isOpen_iff.mp hopen 0 h0mem
  refine ⟨P.symm.trans H, min (s₄' / 2) (1 / 4), lt_min (by linarith) (by norm_num),
    lt_of_le_of_lt (min_le_right _ _) (by norm_num), ?_, ?_⟩
  · intro w hw
    have hwb : w ∈ ball (0:ℂ) s₄' := by
      rw [mem_ball, dist_zero_right]
      have := min_le_left (s₄' / 2) (1 / 4)
      linarith
    obtain ⟨v, hv, hvw⟩ := hs₄sub hwb
    rw [mem_ball, dist_zero_right] at hv
    have h1 : P.symm w = v := by rw [← hvw, Homeomorph.symm_apply_apply]
    have h2 : lam⁻¹ * H v = w := by rw [← hPnear v hv.le, hvw]
    show H (P.symm w) = lam * w
    rw [h1, ← h2, ← mul_assoc, mul_inv_cancel₀ hH', one_mul]
  · intro w hw
    have h1 : P w = w := hPfar w (by rw [hs₀def]; linarith [min_le_right δ 1])
    have h2 : P.symm w = w := by
      rw [Homeomorph.symm_apply_eq, h1]
    show H (P.symm w) = H w
    rw [h2]

end JS
namespace JS
open Complex Metric Set Filter Topology

/-- the tent function -/
noncomputable def tent (x₀ x₁ A B x : ℝ) : ℝ := max 0 (min (A * (x - x₀)) (B * (x₁ - x)))

theorem tent_of_le {x₀ x₁ A B : ℝ} (hA : 0 ≤ A) {x : ℝ} (h : x ≤ x₀) :
    tent x₀ x₁ A B x = 0 := by
  unfold tent
  have : A * (x - x₀) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hA (by linarith)
  exact max_eq_left ((min_le_left _ _).trans this)

theorem tent_of_ge {x₀ x₁ A B : ℝ} (hB : 0 ≤ B) {x : ℝ} (h : x₁ ≤ x) :
    tent x₀ x₁ A B x = 0 := by
  unfold tent
  have : B * (x₁ - x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hB (by linarith)
  exact max_eq_left ((min_le_right _ _).trans this)

theorem continuous_tent (x₀ x₁ A B : ℝ) : Continuous (tent x₀ x₁ A B) := by
  unfold tent
  exact continuous_const.max ((continuous_const.mul (continuous_id.sub continuous_const)).min
    (continuous_const.mul (continuous_const.sub continuous_id)))

theorem tent_mono_add {x₀ x₁ A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) {x y : ℝ} (h : x ≤ y) :
    tent x₀ x₁ A B x + B * x ≤ tent x₀ x₁ A B y + B * y := by
  unfold tent
  have e : ∀ z, max 0 (min (A * (z - x₀)) (B * (x₁ - z))) + B * z =
      max (B * z) (min (A * (z - x₀) + B * z) (B * x₁)) := fun z => by
    rw [← max_add_add_right, ← min_add_add_right, zero_add]
    congr 2
    ring
  rw [e x, e y]
  have hBxy : B * x ≤ B * y := mul_le_mul_of_nonneg_left h hB
  have hAxy : A * (x - x₀) ≤ A * (y - x₀) := mul_le_mul_of_nonneg_left (by linarith) hA
  apply max_le_max
  · linarith
  · apply min_le_min
    · linarith
    · exact le_refl _

/-- radial map with profile `mf` -/
noncomputable def radialFun (mf : ℝ → ℝ) (w : ℂ) : ℂ := ((mf ‖w‖ / ‖w‖ : ℝ) : ℂ) * w

theorem radialFun_of_eq {mf : ℝ → ℝ} {w : ℂ} (h : mf ‖w‖ = ‖w‖) : radialFun mf w = w := by
  unfold radialFun
  by_cases hw : w = 0
  · rw [hw]; simp
  · rw [h, div_self (norm_ne_zero_iff.mpr hw)]; simp

theorem norm_radialFun {mf : ℝ → ℝ} (h0 : mf 0 = 0) (hpos : ∀ r, 0 < r → 0 < mf r) (w : ℂ) :
    ‖radialFun mf w‖ = mf ‖w‖ := by
  unfold radialFun
  by_cases hw : w = 0
  · rw [hw]; simp [h0]
  · have hn := norm_pos_iff.mpr hw
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (hpos _ hn).le hn.le),
      div_mul_cancel₀ _ hn.ne']

theorem radialFun_comp {mf mg : ℝ → ℝ} (h0 : mf 0 = 0) (hpos : ∀ r, 0 < r → 0 < mf r)
    (w : ℂ) : radialFun mg (radialFun mf w) = radialFun (fun x => mg (mf x)) w := by
  by_cases hw : w = 0
  · rw [hw]; simp [radialFun]
  · have hn := norm_pos_iff.mpr hw
    have hm := hpos _ hn
    have hnorm := norm_radialFun h0 hpos w
    have h1 : radialFun mg (radialFun mf w) =
        ((mg ‖radialFun mf w‖ / ‖radialFun mf w‖ : ℝ) : ℂ) * radialFun mf w := rfl
    rw [h1, hnorm]
    unfold radialFun
    have hnc : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have hmc : ((mf ‖w‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    push_cast
    field_simp

theorem continuous_radial_family {mf : unitInterval → ℝ → ℝ}
    (hc : Continuous fun p : unitInterval × ℝ => mf p.1 p.2) {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hid : ∀ t, ∀ x ≤ x₀, mf t x = x) :
    Continuous fun p : unitInterval × ℂ => radialFun (mf p.1) p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, w⟩
  by_cases hw : ‖w‖ < x₀
  · have : (fun p : unitInterval × ℂ => radialFun (mf p.1) p.2) =ᶠ[𝓝 (t, w)] fun p => p.2 := by
      have hopen : IsOpen {p : unitInterval × ℂ | ‖p.2‖ < x₀} :=
        isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
      filter_upwards [hopen.mem_nhds hw] with p hp
      exact radialFun_of_eq (hid p.1 _ (le_of_lt hp))
    exact continuous_snd.continuousAt.congr this.symm
  · have hw0 : w ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hw
      exact hw hx₀
    unfold radialFun
    refine ContinuousAt.mul ?_ continuous_snd.continuousAt
    refine Complex.continuous_ofReal.continuousAt.comp ?_
    refine ContinuousAt.div ?_ (continuous_norm.comp continuous_snd).continuousAt
      (norm_ne_zero_iff.mpr hw0)
    exact (hc.comp (continuous_fst.prodMk (continuous_norm.comp continuous_snd))).continuousAt

theorem continuous_radialFun {mf : ℝ → ℝ} (hc : Continuous mf) {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hid : ∀ x ≤ x₀, mf x = x) : Continuous (radialFun mf) :=
  (continuous_radial_family (mf := fun _ => mf) (hc.comp continuous_snd) hx₀ (fun _ => hid)).comp
    (continuous_const.prodMk continuous_id : Continuous fun w : ℂ => ((0 : unitInterval), w))

/-- Existence of the radial isotopy. -/
theorem exists_radial_isotopy {s x₀ x₁ : ℝ} (hx₀ : 0 < x₀) (hx₀s : x₀ < s) (hs1 : s < 1)
    (hx₁ : 1 < x₁) :
    ∃ R : unitInterval → ℂ ≃ₜ ℂ, Continuous (fun p : unitInterval × ℂ => R p.1 p.2) ∧
      R 0 = Homeomorph.refl ℂ ∧ (∀ t w, (‖w‖ ≤ x₀ ∨ x₁ ≤ ‖w‖) → R t w = w) ∧
      R 1 '' sphere 0 s = sphere 0 1 := by
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = (1 - s) / (s - x₀) := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = (1 - s) / (x₁ - s) := ⟨_, rfl⟩
  have hA : 0 ≤ A := by rw [hAdef]; exact div_nonneg (by linarith) (by linarith)
  have hB : 0 ≤ B := by rw [hBdef]; exact div_nonneg (by linarith) (by linarith)
  have hB1 : B < 1 := by rw [hBdef, div_lt_one (by linarith)]; linarith
  have htent_s : tent x₀ x₁ A B s = 1 - s := by
    unfold tent
    have e1 : A * (s - x₀) = 1 - s := by rw [hAdef]; field_simp [(by linarith : s - x₀ ≠ 0)]
    have e2 : B * (x₁ - s) = 1 - s := by rw [hBdef]; field_simp [(by linarith : x₁ - s ≠ 0)]
    rw [e1, e2, min_self, max_eq_right (by linarith)]
  obtain ⟨mf, hmfdef⟩ : ∃ mf : unitInterval → ℝ → ℝ,
      mf = fun (t : unitInterval) (x : ℝ) => x + (t : ℝ) * tent x₀ x₁ A B x := ⟨_, rfl⟩
  have hmfc : Continuous fun p : unitInterval × ℝ => mf p.1 p.2 := by
    rw [hmfdef]
    exact continuous_snd.add ((continuous_subtype_val.comp continuous_fst).mul
      ((continuous_tent x₀ x₁ A B).comp continuous_snd))
  have hmfid : ∀ t, ∀ x, (x ≤ x₀ ∨ x₁ ≤ x) → mf t x = x := by
    intro t x hx
    rw [hmfdef]
    simp only
    rcases hx with h | h
    · rw [tent_of_le hA h]; ring
    · rw [tent_of_ge hB h]; ring
  have hmono : ∀ t, StrictMono (mf t) := by
    intro t x y hxy
    rw [hmfdef]
    simp only
    have h1 := tent_mono_add (x₀ := x₀) (x₁ := x₁) hA hB hxy.le
    have ht0 : (0:ℝ) ≤ t := t.2.1
    have ht1 : (t:ℝ) ≤ 1 := t.2.2
    have h2 : (t:ℝ) * (tent x₀ x₁ A B x - tent x₀ x₁ A B y) ≤ (t:ℝ) * (B * (y - x)) :=
      mul_le_mul_of_nonneg_left (by linarith) ht0
    have h3 : (t:ℝ) * (B * (y - x)) ≤ 1 * (B * (y - x)) :=
      mul_le_mul_of_nonneg_right ht1 (mul_nonneg hB (by linarith))
    have h4 : B * (y - x) < 1 * (y - x) := mul_lt_mul_of_pos_right hB1 (by linarith)
    nlinarith
  have hsurj : ∀ t, Function.Surjective (mf t) := by
    intro t y
    have hc : Continuous (mf t) := hmfc.comp (continuous_const.prodMk continuous_id)
    apply mem_range_of_exists_le_of_exists_ge hc
    · exact ⟨min y x₀, by rw [hmfid t _ (Or.inl (min_le_right _ _))]; exact min_le_left _ _⟩
    · exact ⟨max y x₁, by rw [hmfid t _ (Or.inr (le_max_right _ _))]; exact le_max_left _ _⟩
  obtain ⟨m, hmdef⟩ : ∃ m : unitInterval → ℝ ≃o ℝ, ∀ t x, m t x = mf t x :=
    ⟨fun t => StrictMono.orderIsoOfSurjective (mf t) (hmono t) (hsurj t), fun _ _ => rfl⟩
  have hm0 : ∀ t, mf t 0 = 0 := fun t => hmfid t 0 (Or.inl hx₀.le)
  have hmpos : ∀ t r, 0 < r → 0 < mf t r := fun t r hr => by
    have := hmono t hr
    rwa [hm0] at this
  have hsymm_id : ∀ t x, (x ≤ x₀ ∨ x₁ ≤ x) → (m t).symm x = x := by
    intro t x hx
    rw [OrderIso.symm_apply_eq, hmdef, hmfid t x hx]
  have hs0 : ∀ t, (m t).symm 0 = 0 := fun t => hsymm_id t 0 (Or.inl hx₀.le)
  have hspos : ∀ t r, 0 < r → 0 < (m t).symm r := fun t r hr => by
    have := (m t).symm.strictMono hr
    rwa [hs0] at this
  have hleft : ∀ t w, radialFun (m t).symm (radialFun (mf t) w) = w := by
    intro t w
    rw [radialFun_comp (hm0 t) (hmpos t)]
    apply radialFun_of_eq
    show (m t).symm (mf t ‖w‖) = ‖w‖
    rw [← hmdef, OrderIso.symm_apply_apply]
  have hright : ∀ t w, radialFun (mf t) (radialFun (m t).symm w) = w := by
    intro t w
    rw [radialFun_comp (hs0 t) (hspos t)]
    apply radialFun_of_eq
    show mf t ((m t).symm ‖w‖) = ‖w‖
    rw [← hmdef, OrderIso.apply_symm_apply]
  have hcont : ∀ t, Continuous (radialFun (mf t)) := fun t =>
    continuous_radialFun (hmfc.comp (continuous_const.prodMk continuous_id)) hx₀
      (fun x hx => hmfid t x (Or.inl hx))
  have hcont' : ∀ t, Continuous (radialFun (m t).symm) := fun t =>
    continuous_radialFun (m t).symm.continuous hx₀ (fun x hx => hsymm_id t x (Or.inl hx))
  refine ⟨fun t => ⟨⟨radialFun (mf t), radialFun (m t).symm, hleft t, hright t⟩, hcont t, hcont' t⟩,
    ?_, ?_, ?_, ?_⟩
  · exact continuous_radial_family hmfc hx₀ (fun t x hx => hmfid t x (Or.inl hx))
  · ext w
    show radialFun (mf 0) w = w
    apply radialFun_of_eq
    rw [hmfdef]
    simp
  · intro t w hw
    show radialFun (mf t) w = w
    exact radialFun_of_eq (hmfid t _ hw)
  · have hm1 : mf 1 s = 1 := by
      rw [hmfdef]
      simp only [Set.Icc.coe_one, one_mul]
      rw [htent_s]; ring
    apply Subset.antisymm
    · rintro _ ⟨w, hw, rfl⟩
      rw [mem_sphere, dist_zero_right] at hw ⊢
      show ‖radialFun (mf 1) w‖ = 1
      rw [norm_radialFun (hm0 1) (hmpos 1), hw, hm1]
    · intro z hz
      rw [mem_sphere, dist_zero_right] at hz
      refine ⟨radialFun (m 1).symm z, ?_, hright 1 z⟩
      rw [mem_sphere, dist_zero_right, norm_radialFun (hs0 1) (hspos 1), hz,
        OrderIso.symm_apply_eq, hmdef, hm1]

end JS
namespace JS
open Complex Metric Set Filter Topology

theorem plane_isotopy {c : Circle → ℂ} (hc : Continuous c) (hinj : Function.Injective c)
    (h0 : (0:ℂ) ∉ range c) (hbd : Bornology.IsBounded (comp c 0)) {q : ℂ}
    (hq : q ∉ closure (comp c 0)) :
    ∃ (g : unitInterval → ℂ ≃ₜ ℂ) (r₁ R₁ ρ : ℝ), 0 < r₁ ∧ 0 < ρ ∧ ρ < 1 ∧
      Continuous (fun p : unitInterval × ℂ => g p.1 p.2) ∧ g 0 = Homeomorph.refl ℂ ∧
      (∀ t, g t q = q) ∧ (∀ t z, (‖z‖ ≤ r₁ ∨ R₁ ≤ ‖z‖) → g t z = z) ∧
      g 1 '' sphere 0 ρ = range c := by
  obtain ⟨H, hH0, hHd, hH', hHs, hHcb⟩ := exists_global_homeo hc hinj h0 hbd
  obtain ⟨H', s₄, hs₄, hs₄', hnear, hfar⟩ := linearize H hH0 hHd hH'
  obtain ⟨lam, hlam⟩ : ∃ lam : ℂ, lam = deriv H 0 := ⟨_, rfl⟩
  rw [← hlam] at hnear hH'
  have hlamn : 0 < ‖lam‖ := norm_pos_iff.mpr hH'
  obtain ⟨s₅, hs₅, hs₅le, hs₅ρ⟩ : ∃ s₅ : ℝ, 0 < s₅ ∧ s₅ ≤ s₄ ∧ ‖lam‖ * s₅ < 1 := by
    refine ⟨min s₄ (1 / (2 * ‖lam‖)), lt_min hs₄ (by positivity), min_le_left _ _, ?_⟩
    calc ‖lam‖ * min s₄ (1 / (2 * ‖lam‖)) ≤ ‖lam‖ * (1 / (2 * ‖lam‖)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hlamn.le
      _ = 1 / 2 := by field_simp
      _ < 1 := by norm_num
  have hnear5 : ∀ w, ‖w‖ ≤ s₅ → H' w = lam * w := fun w hw => hnear w (hw.trans hs₅le)
  have hs₅1 : s₅ < 1 := by linarith
  have hqw : 1 < ‖H'.symm q‖ := by
    by_contra hle
    push Not at hle
    apply hq
    rw [← hHcb]
    rcases le_or_gt (1 / 2) ‖H'.symm q‖ with h | h
    · refine ⟨H'.symm q, by rwa [mem_closedBall, dist_zero_right], ?_⟩
      rw [← hfar _ h, Homeomorph.apply_symm_apply]
    · have hw'eq : H (H.symm q) = q := H.apply_symm_apply q
      refine ⟨H.symm q, ?_, hw'eq⟩
      rw [mem_closedBall, dist_zero_right]
      by_contra h1
      push Not at h1
      have h2 : H' (H.symm q) = q := by rw [hfar _ (by linarith), hw'eq]
      have h3 : H'.symm q = H.symm q := H'.symm_apply_eq.mpr h2.symm
      rw [h3] at h
      linarith
  obtain ⟨x₁, hx₁def⟩ : ∃ x₁ : ℝ, x₁ = (1 + ‖H'.symm q‖) / 2 := ⟨_, rfl⟩
  have hx₁ : 1 < x₁ := by rw [hx₁def]; linarith
  have hx₁q : x₁ ≤ ‖H'.symm q‖ := by rw [hx₁def]; linarith
  obtain ⟨R, hRc, hR0, hRid, hR1⟩ := exists_radial_isotopy (s := s₅) (x₀ := s₅ / 2) (x₁ := x₁)
    (by linarith) (by linarith) (by linarith) hx₁
  have hsmall : ∀ z : ℂ, ‖z‖ ≤ ‖lam‖ * s₅ → H'.symm z = z / lam := by
    intro z hz
    rw [Homeomorph.symm_apply_eq, hnear5 (z / lam) (by
      rw [norm_div, div_le_iff₀ hlamn]; linarith), mul_div_cancel₀ _ hH']
  obtain ⟨B₀, hB₀⟩ := ((isCompact_closedBall (0:ℂ) x₁).image H'.continuous).isBounded.subset_closedBall
    (0:ℂ)
  refine ⟨fun t => H'.symm.trans ((R t).trans H'), ‖lam‖ * (s₅ / 2), B₀ + 1, ‖lam‖ * s₅,
    by positivity, by positivity, hs₅ρ, ?_, ?_, ?_, ?_, ?_⟩
  · exact H'.continuous.comp (hRc.comp (continuous_fst.prodMk
      (H'.symm.continuous.comp continuous_snd)))
  · ext z
    show H' (R 0 (H'.symm z)) = z
    rw [hR0]
    simp
  · intro t
    show H' (R t (H'.symm q)) = q
    rw [hRid t _ (Or.inr hx₁q), Homeomorph.apply_symm_apply]
  · intro t z hz
    show H' (R t (H'.symm z)) = z
    rcases hz with hz | hz
    · have h1 := hsmall z (by nlinarith)
      have h2 : ‖H'.symm z‖ ≤ s₅ / 2 := by
        rw [h1, norm_div, div_le_iff₀ hlamn]
        linarith
      rw [hRid t _ (Or.inl h2), Homeomorph.apply_symm_apply]
    · have h2 : x₁ ≤ ‖H'.symm z‖ := by
        by_contra hlt
        push Not at hlt
        have hmem : z ∈ H' '' closedBall (0:ℂ) x₁ :=
          ⟨H'.symm z, by rw [mem_closedBall, dist_zero_right]; exact hlt.le,
            Homeomorph.apply_symm_apply _ _⟩
        have := hB₀ hmem
        rw [mem_closedBall, dist_zero_right] at this
        linarith
      rw [hRid t _ (Or.inr h2), Homeomorph.apply_symm_apply]
  · show (fun z => H' (R 1 (H'.symm z))) '' sphere 0 (‖lam‖ * s₅) = range c
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      rw [mem_sphere, dist_zero_right] at hz
      have h1 := hsmall z hz.le
      have h2 : H'.symm z ∈ sphere (0:ℂ) s₅ := by
        rw [mem_sphere, dist_zero_right, h1, norm_div, hz, mul_div_cancel_left₀ _ hlamn.ne']
      have h3 : R 1 (H'.symm z) ∈ sphere (0:ℂ) 1 := by
        rw [← hR1]; exact mem_image_of_mem _ h2
      have h4 : ‖R 1 (H'.symm z)‖ = 1 := by rwa [mem_sphere, dist_zero_right] at h3
      show H' (R 1 (H'.symm z)) ∈ range c
      rw [hfar _ (by rw [h4]; norm_num), ← hHs]
      exact mem_image_of_mem _ h3
    · rintro _ ⟨θ, rfl⟩
      have hθ : c θ ∈ H '' sphere 0 1 := by rw [hHs]; exact ⟨θ, rfl⟩
      obtain ⟨u, hu, huθ⟩ := hθ
      rw [← hR1] at hu
      obtain ⟨v, hv, rfl⟩ := hu
      have hvn : ‖v‖ = s₅ := by rwa [mem_sphere, dist_zero_right] at hv
      have hun : ‖R 1 v‖ = 1 := by
        have : R 1 v ∈ sphere (0:ℂ) 1 := by rw [← hR1]; exact mem_image_of_mem _ hv
        rwa [mem_sphere, dist_zero_right] at this
      refine ⟨H' v, ?_, ?_⟩
      · rw [mem_sphere, dist_zero_right, hnear5 v hvn.le, norm_mul, hvn]
      · show H' (R 1 (H'.symm (H' v))) = c θ
        rw [Homeomorph.symm_apply_apply, hfar _ (by rw [hun]; norm_num), huθ]

end JS
namespace JS
open Complex Metric Set Filter Topology

open Classical in
/-- the map of the torus induced by a map of the plane -/
noncomputable def torusMap (G : ℂ → ℂ) (x : Circle × Circle) : Circle × Circle :=
  if x.2 = 1 then x else Λ (G (Θ x))

theorem torusMap_of_eq {G : ℂ → ℂ} {x : Circle × Circle} (h : x.2 = 1) : torusMap G x = x := by
  unfold torusMap
  rw [if_pos h]

theorem torusMap_of_ne {G : ℂ → ℂ} {x : Circle × Circle} (h : x.2 ≠ 1) :
    torusMap G x = Λ (G (Θ x)) := by
  unfold torusMap
  rw [if_neg h]

theorem torusMap_torusMap {G₁ G₂ : ℂ → ℂ} (hG₂ : ∀ z, z ≠ 0 → G₂ z ≠ 0)
    (hinv : ∀ z, G₁ (G₂ z) = z) (x : Circle × Circle) : torusMap G₁ (torusMap G₂ x) = x := by
  by_cases h : x.2 = 1
  · rw [torusMap_of_eq h, torusMap_of_eq h]
  · rw [torusMap_of_ne h, torusMap_of_ne (Λ_snd_ne_one _), Θ_Λ (hG₂ _ (Θ_ne_zero x)), hinv,
      Λ_Θ h]

theorem near_one_aux {r₁ : ℝ} (R₁ : ℝ) (hr₁ : 0 < r₁) : ∃ N : Set Circle, IsOpen N ∧
    (1 : Circle) ∈ N ∧ ∀ b ∈ N, b ≠ 1 → ∀ a : Circle, ‖Θ (a, b)‖ ≤ r₁ ∨ R₁ ≤ ‖Θ (a, b)‖ := by
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = max (-Real.log r₁) (Real.log (max R₁ 1)) := ⟨_, rfl⟩
  refine ⟨(βc '' Icc (-T) T)ᶜ, ((isCompact_Icc.image continuous_βc).isClosed).isOpen_compl, ?_, ?_⟩
  · rintro ⟨t, -, ht⟩
    exact βc_ne_one t ht
  · intro b hb hb1 a
    rw [norm_Θ]
    have hT : ¬ (tfun b ∈ Icc (-T) T) := fun hmem => hb ⟨tfun b, hmem, βc_tfun hb1⟩
    rw [mem_Icc, not_and_or] at hT
    rcases hT with h | h
    · left
      push Not at h
      have h1 : -T ≤ Real.log r₁ := by
        rw [hTdef]; linarith [le_max_left (-Real.log r₁) (Real.log (max R₁ 1))]
      calc Real.exp (tfun b) ≤ Real.exp (Real.log r₁) := Real.exp_le_exp.mpr (by linarith)
        _ = r₁ := Real.exp_log hr₁
    · right
      push Not at h
      have h1 : Real.log (max R₁ 1) ≤ T := by rw [hTdef]; exact le_max_right _ _
      have hpos : 0 < max R₁ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
      calc R₁ ≤ max R₁ 1 := le_max_left _ _
        _ = Real.exp (Real.log (max R₁ 1)) := (Real.exp_log hpos).symm
        _ ≤ Real.exp (tfun b) := Real.exp_le_exp.mpr (by linarith)

theorem continuous_torusMap_family {α : Type*} [TopologicalSpace α] {G : α → ℂ → ℂ}
    (hG : Continuous fun p : α × ℂ => G p.1 p.2) {r₁ R₁ : ℝ} (hr₁ : 0 < r₁)
    (hid : ∀ a z, (‖z‖ ≤ r₁ ∨ R₁ ≤ ‖z‖) → G a z = z) (hne : ∀ a z, z ≠ 0 → G a z ≠ 0) :
    Continuous fun p : α × (Circle × Circle) => torusMap (G p.1) p.2 := by
  obtain ⟨N, hNo, h1N, hN⟩ := near_one_aux R₁ hr₁
  rw [continuous_iff_continuousAt]
  rintro ⟨a, x⟩
  by_cases hx : x.2 = 1
  · have hopen : IsOpen {p : α × (Circle × Circle) | p.2.2 ∈ N} :=
      hNo.preimage (continuous_snd.comp continuous_snd)
    have hmem : (a, x) ∈ {p : α × (Circle × Circle) | p.2.2 ∈ N} := by
      show x.2 ∈ N
      rw [hx]; exact h1N
    have : (fun p : α × (Circle × Circle) => torusMap (G p.1) p.2) =ᶠ[𝓝 (a, x)] fun p => p.2 := by
      filter_upwards [hopen.mem_nhds hmem] with p hp
      by_cases hp1 : p.2.2 = 1
      · exact torusMap_of_eq hp1
      · rw [torusMap_of_ne hp1, hid _ _ (hN _ hp hp1 p.2.1), Λ_Θ hp1]
    exact continuous_snd.continuousAt.congr this.symm
  · have hopen₀ : IsOpen {y : Circle × Circle | y.2 ≠ 1} := isOpen_ne.preimage continuous_snd
    have hopen : IsOpen {p : α × (Circle × Circle) | p.2.2 ≠ 1} := hopen₀.preimage continuous_snd
    have heq : (fun p : α × (Circle × Circle) => torusMap (G p.1) p.2) =ᶠ[𝓝 (a, x)]
        fun p => Λ (G p.1 (Θ p.2)) := by
      filter_upwards [hopen.mem_nhds hx] with p hp
      exact torusMap_of_ne hp
    refine ContinuousAt.congr ?_ heq.symm
    have hΘc : ContinuousAt (fun p : α × (Circle × Circle) => Θ p.2) (a, x) :=
      ContinuousAt.comp (x := (a, x)) (continuousOn_Θ.continuousAt (hopen₀.mem_nhds hx))
        continuous_snd.continuousAt
    have hGc : ContinuousAt (fun p : α × (Circle × Circle) => G p.1 (Θ p.2)) (a, x) :=
      ContinuousAt.comp (x := (a, x)) (f := fun p : α × (Circle × Circle) => (p.1, Θ p.2))
        (g := fun q : α × ℂ => G q.1 q.2) hG.continuousAt
        (continuous_fst.continuousAt.prodMk hΘc)
    have hΛc : ContinuousAt Λ (G a (Θ x)) :=
      continuousOn_Λ.continuousAt (isOpen_ne.mem_nhds (hne a _ (Θ_ne_zero x)))
    exact ContinuousAt.comp (x := (a, x)) hΛc hGc

theorem torusMap_pp {G : ℂ → ℂ} (hG : G (-1) = -1) : torusMap G pp = pp := by
  rw [torusMap_of_ne pp_snd_ne_one, Θ_pp, hG, ← Θ_pp, Λ_Θ pp_snd_ne_one]

theorem exists_lift_isotopy (g : unitInterval → ℂ ≃ₜ ℂ) {r₁ R₁ : ℝ} (hr₁ : 0 < r₁)
    (hgc : Continuous fun p : unitInterval × ℂ => g p.1 p.2) (hg0 : g 0 = Homeomorph.refl ℂ)
    (hfix : ∀ t, g t (-1) = -1) (hid : ∀ t z, (‖z‖ ≤ r₁ ∨ R₁ ≤ ‖z‖) → g t z = z) :
    ∃ h : unitInterval → Pinned.puncturedTorus ≃ₜ Pinned.puncturedTorus,
      Continuous (fun p : unitInterval × Pinned.puncturedTorus => h p.1 p.2) ∧
      h 0 = Homeomorph.refl _ ∧
      ∀ t (x : Pinned.puncturedTorus),
        ((h t x : Pinned.puncturedTorus) : Circle × Circle) = torusMap (g t) x := by
  have hg0z : ∀ t, g t 0 = 0 := fun t => hid t 0 (Or.inl (by rw [norm_zero]; exact hr₁.le))
  have hne : ∀ t z, z ≠ 0 → g t z ≠ 0 := fun t z hz h => hz ((g t).injective (h.trans (hg0z t).symm))
  have hsid : ∀ t z, (‖z‖ ≤ r₁ ∨ R₁ ≤ ‖z‖) → (g t).symm z = z := fun t z h => by
    rw [Homeomorph.symm_apply_eq, hid t z h]
  have hsne : ∀ t z, z ≠ 0 → (g t).symm z ≠ 0 := fun t z hz h => hz (by
    have := (g t).apply_symm_apply z
    rw [h, hg0z] at this
    exact this.symm)
  have hfam := continuous_torusMap_family (α := unitInterval) hgc hr₁ hid hne
  have hc1 : ∀ t, Continuous (torusMap (g t)) := fun t =>
    hfam.comp (continuous_const.prodMk continuous_id)
  have hc2 : ∀ t, Continuous (torusMap (g t).symm) := fun t =>
    (continuous_torusMap_family (α := Unit) (G := fun _ => (g t).symm)
      ((g t).symm.continuous.comp continuous_snd) hr₁ (fun _ => hsid t) (fun _ => hsne t)).comp
      (continuous_const.prodMk continuous_id : Continuous fun x : Circle × Circle => ((), x))
  have hleft : ∀ t x, torusMap (g t).symm (torusMap (g t) x) = x := fun t x =>
    torusMap_torusMap (hne t) (fun z => (g t).symm_apply_apply z) x
  have hright : ∀ t x, torusMap (g t) (torusMap (g t).symm x) = x := fun t x =>
    torusMap_torusMap (hsne t) (fun z => (g t).apply_symm_apply z) x
  have hmem : ∀ t (x : Circle × Circle),
      x ∈ Pinned.puncturedTorus ↔ torusMap (g t) x ∈ Pinned.puncturedTorus := by
    intro t x
    rw [mem_puncturedTorus, mem_puncturedTorus]
    constructor
    · intro hx h
      apply hx
      have h1 : x = torusMap (g t).symm pp := by rw [← h, hleft]
      have h2 : torusMap (g t).symm pp = pp := by
        have := hleft t pp
        rwa [torusMap_pp (hfix t)] at this
      rw [h1, h2]
    · intro hx h
      apply hx
      rw [h]; exact torusMap_pp (hfix t)
  refine ⟨fun t => Homeomorph.subtype
    (⟨⟨torusMap (g t), torusMap (g t).symm, hleft t, hright t⟩, hc1 t, hc2 t⟩ :
      (Circle × Circle) ≃ₜ (Circle × Circle)) (hmem t), ?_, ?_, ?_⟩
  · refine continuous_induced_rng.mpr ?_
    exact hfam.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  · ext x : 2
    show torusMap (g 0) x = x
    rw [hg0]
    by_cases h : (x : Circle × Circle).2 = 1
    · exact torusMap_of_eq h
    · rw [torusMap_of_ne h]
      exact Λ_Θ h
  · intro t x
    rfl

end JS
namespace JS
open Complex Metric Set Filter Topology

/-- Möbius map of the circle fixing `-1` -/
noncomputable def mobR (τ : ℝ) (z : ℂ) : ℂ :=
  ((2 + Complex.I * τ) * z + Complex.I * τ) / ((2 - Complex.I * τ) - Complex.I * τ * z)

theorem mobR_den_ne (τ : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    (2 - Complex.I * τ) - Complex.I * τ * z ≠ 0 := by
  intro h
  have h1 : (2 - Complex.I * τ : ℂ) = Complex.I * τ * z := by linear_combination h
  have h2 : Complex.normSq (2 - Complex.I * τ : ℂ) = Complex.normSq (Complex.I * τ * z) := by
    rw [h1]
  rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_I, Complex.normSq_ofReal,
    Complex.normSq_eq_norm_sq z, hz, Complex.normSq_apply] at h2
  simp at h2

theorem mobR_norm (τ : ℝ) {z : ℂ} (hz : ‖z‖ = 1) : ‖mobR τ z‖ = 1 := by
  have hden := mobR_den_ne τ hz
  have hzz : (starRingEnd ℂ) z * z = 1 := by
    rw [Complex.conj_mul', hz]; norm_num
  have h1 : (starRingEnd ℂ) ((2 + Complex.I * τ) * z + Complex.I * τ) * z =
      (2 - Complex.I * τ) - Complex.I * τ * z := by
    simp only [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
    linear_combination (2 - Complex.I * τ) * hzz
  have h2 : ‖(2 - Complex.I * τ) - Complex.I * τ * z‖ = ‖(2 + Complex.I * τ) * z + Complex.I * τ‖ := by
    rw [← h1, norm_mul, Complex.norm_conj, hz, mul_one]
  unfold mobR
  rw [norm_div, h2, div_self]
  rw [← h2]
  exact norm_ne_zero_iff.mpr hden

theorem mobR_neg_mobR (τ : ℝ) {z : ℂ} (hz : ‖z‖ = 1) : mobR (-τ) (mobR τ z) = z := by
  have hden := mobR_den_ne τ hz
  have hden2 := mobR_den_ne (-τ) (mobR_norm τ hz)
  have hden3 : (2 - Complex.I * ((-τ : ℝ) : ℂ)) - Complex.I * ((-τ : ℝ) : ℂ) * mobR τ z ≠ 0 := hden2
  unfold mobR at hden3 ⊢
  push_cast at hden3 ⊢
  rw [div_eq_iff hden3]
  field_simp
  ring_nf

theorem mobR_zero (z : ℂ) : mobR 0 z = z := by
  unfold mobR
  simp

theorem mobR_neg_one (τ : ℝ) : mobR τ (-1) = -1 := by
  unfold mobR
  have : (2 - Complex.I * τ) - Complex.I * τ * (-1 : ℂ) = 2 := by ring
  rw [this]
  ring

/-- the induced map of the circle -/
noncomputable def nuc (τ : ℝ) (b : Circle) : Circle :=
  ⟨mobR τ (b : ℂ), mem_sphere_zero_iff_norm.mpr (mobR_norm τ (Circle.norm_coe b))⟩

theorem coe_nuc (τ : ℝ) (b : Circle) : ((nuc τ b : Circle) : ℂ) = mobR τ (b : ℂ) := rfl

theorem nuc_neg_nuc (τ : ℝ) (b : Circle) : nuc (-τ) (nuc τ b) = b := by
  apply Circle.ext
  rw [coe_nuc, coe_nuc]
  exact mobR_neg_mobR τ (Circle.norm_coe b)

theorem nuc_zero (b : Circle) : nuc 0 b = b := by
  apply Circle.ext
  rw [coe_nuc]
  exact mobR_zero _

theorem nuc_exp_pi (τ : ℝ) : nuc τ (Circle.exp Real.pi) = Circle.exp Real.pi := by
  apply Circle.ext
  rw [coe_nuc, coe_exp_pi]
  exact mobR_neg_one τ

theorem nuc_one {t : ℝ} (ht : t ≠ 0) : nuc (-1 / t) 1 = βc t := by
  apply Circle.ext
  rw [coe_nuc, coe_βc, Circle.coe_one]
  unfold mobR
  have hd := beta_den_ne t
  have hden := mobR_den_ne (-1 / t) (z := 1) (by simp)
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  rw [div_eq_div_iff hden hd]
  push_cast
  field_simp
  ring_nf

theorem continuous_nuc_family (τ₁ : ℝ) :
    Continuous fun p : unitInterval × Circle => nuc ((p.1 : ℝ) * τ₁) p.2 := by
  refine Continuous.subtype_mk ?_ _
  unfold mobR
  have hτ : Continuous fun p : unitInterval × Circle => ((((p.1 : ℝ) * τ₁ : ℝ)) : ℂ) :=
    Complex.continuous_ofReal.comp ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
  have hb : Continuous fun p : unitInterval × Circle => ((p.2 : Circle) : ℂ) :=
    continuous_subtype_val.comp continuous_snd
  refine Continuous.div ?_ ?_ (fun p => mobR_den_ne _ (Circle.norm_coe p.2))
  · exact ((continuous_const.add (continuous_const.mul hτ)).mul hb).add (continuous_const.mul hτ)
  · exact (continuous_const.sub (continuous_const.mul hτ)).sub ((continuous_const.mul hτ).mul hb)

attribute [irreducible] nuc

theorem continuous_nuc (τ : ℝ) : Continuous (nuc τ) := by
  have h1 : Continuous fun p : unitInterval × Circle => nuc ((p.1 : ℝ) * τ) p.2 :=
    continuous_nuc_family τ
  have h2 := h1.comp (continuous_const.prodMk continuous_id :
    Continuous fun b : Circle => ((1 : unitInterval), b))
  have h3 : (fun b : Circle => nuc ((((1 : unitInterval) : ℝ)) * τ) b) = nuc τ := by
    funext b
    rw [Set.Icc.coe_one, one_mul]
  rw [← h3]
  exact h2

theorem smap_left (τ : ℝ) : Function.LeftInverse
    (fun x : Circle × Circle => (x.1, nuc (-τ) x.2)) (fun x : Circle × Circle => (x.1, nuc τ x.2)) :=
  fun x => Prod.ext rfl (nuc_neg_nuc τ x.2)

theorem smap_right (τ : ℝ) : Function.RightInverse
    (fun x : Circle × Circle => (x.1, nuc (-τ) x.2)) (fun x : Circle × Circle => (x.1, nuc τ x.2)) :=
  fun x => Prod.ext rfl (by
    have := nuc_neg_nuc (-τ) x.2
    rw [neg_neg] at this
    exact this)

/-- the homeomorphism of the torus acting by `nuc τ` on the second factor -/
noncomputable def smap (τ : ℝ) : (Circle × Circle) ≃ₜ (Circle × Circle) :=
  ⟨⟨fun x => (x.1, nuc τ x.2), fun x => (x.1, nuc (-τ) x.2), smap_left τ, smap_right τ⟩,
    continuous_fst.prodMk ((continuous_nuc τ).comp continuous_snd),
    continuous_fst.prodMk ((continuous_nuc (-τ)).comp continuous_snd)⟩

theorem smap_apply (τ : ℝ) (x : Circle × Circle) : smap τ x = (x.1, nuc τ x.2) := rfl

theorem smap_mem (τ : ℝ) (x : Circle × Circle) :
    x ∈ Pinned.puncturedTorus ↔ smap τ x ∈ Pinned.puncturedTorus := by
  rw [mem_puncturedTorus, mem_puncturedTorus]
  have hpp : smap τ pp = pp := by
    rw [smap_apply]
    show (Circle.exp Real.pi, nuc τ (Circle.exp Real.pi)) = pp
    rw [nuc_exp_pi]
    rfl
  constructor
  · intro hx h
    exact hx ((smap τ).injective (h.trans hpp.symm))
  · intro hx h
    exact hx (by rw [h]; exact hpp)

theorem continuous_smap_family (τ₁ : ℝ) :
    Continuous fun p : unitInterval × (Circle × Circle) => smap ((p.1 : ℝ) * τ₁) p.2 := by
  have : (fun p : unitInterval × (Circle × Circle) => smap ((p.1 : ℝ) * τ₁) p.2) =
      fun p => (p.2.1, nuc ((p.1 : ℝ) * τ₁) p.2.2) := by
    funext p
    rw [smap_apply]
  rw [this]
  have h1 : Continuous fun p : unitInterval × (Circle × Circle) => p.2.1 :=
    continuous_fst.comp continuous_snd
  have h2 : Continuous fun p : unitInterval × (Circle × Circle) => (p.1, p.2.2) :=
    continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  have h3 : Continuous fun p : unitInterval × (Circle × Circle) =>
      nuc ((p.1 : ℝ) * τ₁) p.2.2 := (continuous_nuc_family τ₁).comp h2
  exact h1.prodMk h3

theorem exists_standard_isotopy {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ h : unitInterval → Pinned.puncturedTorus ≃ₜ Pinned.puncturedTorus,
      Continuous (fun p : unitInterval × Pinned.puncturedTorus => h p.1 p.2) ∧
      h 0 = Homeomorph.refl _ ∧
      h 1 '' range γ0 =
        {x : Pinned.puncturedTorus | (x : Circle × Circle).2 = βc (Real.log ρ)} := by
  have ht : Real.log ρ ≠ 0 := (Real.log_neg hρ hρ1).ne
  refine ⟨fun s => Homeomorph.subtype (smap ((s : ℝ) * (-1 / Real.log ρ))) (smap_mem _),
    ?_, ?_, ?_⟩
  · refine continuous_induced_rng.mpr ?_
    exact (continuous_smap_family (-1 / Real.log ρ)).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  · ext x : 2
    show smap ((((0 : unitInterval) : ℝ)) * (-1 / Real.log ρ)) (x : Circle × Circle) = x
    rw [Set.Icc.coe_zero, zero_mul, smap_apply, nuc_zero]
  · ext x
    constructor
    · rintro ⟨_, ⟨θ, rfl⟩, rfl⟩
      show (smap ((((1 : unitInterval) : ℝ)) * (-1 / Real.log ρ))
        ((γ0 θ : Pinned.puncturedTorus) : Circle × Circle)).2 = _
      rw [Set.Icc.coe_one, one_mul, smap_apply, γ0_apply]
      exact nuc_one ht
    · intro hx
      have hx' : (x : Circle × Circle).2 = βc (Real.log ρ) := hx
      refine ⟨γ0 (x : Circle × Circle).1, ⟨_, rfl⟩, ?_⟩
      apply Subtype.ext
      show smap ((((1 : unitInterval) : ℝ)) * (-1 / Real.log ρ))
        ((γ0 (x : Circle × Circle).1 : Pinned.puncturedTorus) : Circle × Circle) = x
      rw [Set.Icc.coe_one, one_mul, smap_apply, γ0_apply, nuc_one ht, ← hx']

end JS
namespace JS
open Complex Metric Set Filter Topology

theorem isotopic_of_plane {δ : C(Circle, Pinned.puncturedTorus)}
    (hδ : ∀ θ, ((δ θ : Pinned.puncturedTorus) : Circle × Circle).2 ≠ 1)
    (g : unitInterval → ℂ ≃ₜ ℂ) {r₁ R₁ ρ : ℝ} (hr₁ : 0 < r₁) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hgc : Continuous fun p : unitInterval × ℂ => g p.1 p.2) (hg0 : g 0 = Homeomorph.refl ℂ)
    (hfix : ∀ t, g t (-1) = -1) (hid : ∀ t z, (‖z‖ ≤ r₁ ∨ R₁ ≤ ‖z‖) → g t z = z)
    (himg : g 1 '' sphere 0 ρ = range (pc δ)) :
    SimpleCurveSystem.IsotopicRel ∅ (range γ0) (range δ) := by
  obtain ⟨h₁, h₁c, h₁0, h₁1⟩ := exists_standard_isotopy hρ hρ1
  obtain ⟨h₂, h₂c, h₂0, h₂e⟩ := exists_lift_isotopy g hr₁ hgc hg0 hfix hid
  refine ⟨fun t => (h₁ t).trans (h₂ t), ?_, ?_, ?_, ?_⟩
  · exact h₂c.comp (continuous_fst.prodMk h₁c)
  · show (h₁ 0).trans (h₂ 0) = _
    rw [h₁0, h₂0]
    rfl
  · intro t x hx
    exact absurd hx (notMem_empty x)
  · have e1 : (⇑((h₁ 1).trans (h₂ 1))) '' range γ0 = h₂ 1 '' (h₁ 1 '' range γ0) := by
      rw [image_image]
      rfl
    rw [e1, h₁1]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx2 : (x : Circle × Circle).2 = βc (Real.log ρ) := hx
      have hxne : (x : Circle × Circle).2 ≠ 1 := by rw [hx2]; exact βc_ne_one _
      have hnorm : ‖Θ (x : Circle × Circle)‖ = ρ := by
        rw [norm_Θ, hx2, tfun_βc, Real.exp_log hρ]
      have hmem : g 1 (Θ (x : Circle × Circle)) ∈ range (pc δ) := by
        rw [← himg]
        exact mem_image_of_mem _ (by rw [mem_sphere, dist_zero_right]; exact hnorm)
      obtain ⟨θ, hθ⟩ := hmem
      refine ⟨θ, ?_⟩
      apply Subtype.ext
      rw [h₂e, torusMap_of_ne hxne, ← hθ]
      exact (Λ_Θ (hδ θ)).symm
    · rintro ⟨θ, rfl⟩
      have hmem : pc δ θ ∈ g 1 '' sphere 0 ρ := by rw [himg]; exact ⟨θ, rfl⟩
      obtain ⟨z, hz, hzθ⟩ := hmem
      rw [mem_sphere, dist_zero_right] at hz
      have hz0 : z ≠ 0 := by
        rintro rfl
        rw [norm_zero] at hz
        linarith
      have hΛz : Λ z ∈ Pinned.puncturedTorus := by
        rw [mem_puncturedTorus]
        intro h
        have h1 : z = -1 := by rw [← Θ_Λ hz0, h, Θ_pp]
        rw [h1, hfix] at hzθ
        exact pc_ne_neg_one hδ θ hzθ.symm
      refine ⟨⟨Λ z, hΛz⟩, ?_, ?_⟩
      · show (Λ z).2 = βc (Real.log ρ)
        rw [Λ, hz]
      · apply Subtype.ext
        rw [h₂e]
        show torusMap (g 1) (Λ z) = _
        rw [torusMap_of_ne (Λ_snd_ne_one z), Θ_Λ hz0, hzθ]
        exact Λ_Θ (hδ θ)

theorem isotopicRel_conj (σ : Pinned.puncturedTorus ≃ₜ Pinned.puncturedTorus)
    {X Y : Set Pinned.puncturedTorus} (h : SimpleCurveSystem.IsotopicRel ∅ X Y) :
    SimpleCurveSystem.IsotopicRel ∅ (σ '' X) (σ '' Y) := by
  obtain ⟨h, hc, h0, -, h1⟩ := h
  refine ⟨fun t => σ.symm.trans ((h t).trans σ), ?_, ?_, ?_, ?_⟩
  · exact σ.continuous.comp (hc.comp (continuous_fst.prodMk (σ.symm.continuous.comp continuous_snd)))
  · ext x : 1
    show σ (h 0 (σ.symm x)) = x
    rw [h0]
    simp
  · intro t x hx
    exact absurd hx (notMem_empty x)
  · ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨h 1 x, ?_, ?_⟩
      · rw [← h1]; exact mem_image_of_mem _ hx
      · show σ (h 1 x) = σ (h 1 (σ.symm (σ x)))
        rw [Homeomorph.symm_apply_apply]
    · rintro ⟨y', hy', rfl⟩
      rw [← h1] at hy'
      obtain ⟨x, hx, rfl⟩ := hy'
      refine ⟨σ x, mem_image_of_mem _ hx, ?_⟩
      show σ (h 1 (σ.symm (σ x))) = σ (h 1 x)
      rw [Homeomorph.symm_apply_apply]

theorem tfun_inv {b : Circle} (hb : b ≠ 1) : tfun b⁻¹ = - tfun b := by
  have hb' : b⁻¹ ≠ 1 := fun h => hb (inv_eq_one.mp h)
  have h1 := tfun_spec hb
  have h2 := tfun_spec hb'
  rw [Circle.coe_inv_eq_conj] at h2
  have hconj := conj_mul_coe b
  have hb1 := one_sub_coe_ne hb
  have hb1' : (1 : ℂ) - (starRingEnd ℂ) (b : ℂ) ≠ 0 := by
    have := one_sub_coe_ne hb'
    rwa [Circle.coe_inv_eq_conj] at this
  have h3 : ((tfun b⁻¹ : ℝ) : ℂ) = -((tfun b : ℝ) : ℂ) := by
    rw [h1, h2, eq_neg_iff_add_eq_zero, div_add_div _ _ hb1' hb1, div_eq_zero_iff]
    left
    linear_combination (-2 * Complex.I) * hconj
  exact_mod_cast h3

theorem Θ_inv {x : Circle × Circle} (hx : x.2 ≠ 1) : Θ (x.1, x.2⁻¹) = kap (Θ x) := by
  unfold Θ kap
  simp only
  rw [tfun_inv hx, map_mul, Complex.conj_ofReal, mul_inv, ← Circle.coe_inv_eq_conj,
    Circle.coe_inv, inv_inv, Real.exp_neg]
  push_cast
  ring

end JS
namespace JS
open Complex Metric Set Filter Topology
open scoped Manifold

theorem exp_pi_inv : (Circle.exp Real.pi)⁻¹ = Circle.exp Real.pi := by
  apply Circle.ext
  rw [Circle.coe_inv_eq_conj, coe_exp_pi]
  simp

/-- the reflection of the torus -/
noncomputable def sig : (Circle × Circle) ≃ₜ (Circle × Circle) :=
  Homeomorph.prodCongr (Homeomorph.refl Circle) (Homeomorph.inv Circle)

theorem sig_apply (x : Circle × Circle) : sig x = (x.1, x.2⁻¹) := rfl

theorem sig_pp : sig pp = pp := by
  rw [sig_apply]
  show (Circle.exp Real.pi, (Circle.exp Real.pi)⁻¹) = pp
  rw [exp_pi_inv]
  rfl

theorem sig_mem (x : Circle × Circle) :
    x ∈ Pinned.puncturedTorus ↔ sig x ∈ Pinned.puncturedTorus := by
  rw [mem_puncturedTorus, mem_puncturedTorus]
  constructor
  · intro hx h
    exact hx (sig.injective (h.trans sig_pp.symm))
  · intro hx h
    exact hx (by rw [h]; exact sig_pp)

theorem isotopic_case (δ : C(Circle, Pinned.puncturedTorus)) (hinj : Function.Injective δ)
    (hδ : ∀ θ, ((δ θ : Pinned.puncturedTorus) : Circle × Circle).2 ≠ 1)
    (hbd : Bornology.IsBounded (comp (pc δ) 0)) (hq : (-1:ℂ) ∉ closure (comp (pc δ) 0)) :
    SimpleCurveSystem.IsotopicRel ∅ (range γ0) (range δ) := by
  have h0 : (0:ℂ) ∉ range (pc δ) := by
    rintro ⟨θ, hθ⟩
    exact pc_ne_zero θ hθ
  obtain ⟨g, r₁, R₁, ρ, hr₁, hρ, hρ1, hgc, hg0, hfix, hid, himg⟩ :=
    plane_isotopy (pc_continuous hδ) (pc_injective hinj hδ) h0 hbd hq
  exact isotopic_of_plane hδ g hr₁ hρ hρ1 hgc hg0 hfix hid himg

theorem classify (δ : C(Circle, Pinned.puncturedTorus)) (hinj : Function.Injective δ)
    (hδ : ∀ θ, ((δ θ : Pinned.puncturedTorus) : Circle × Circle).2 ≠ 1) :
    δ.Nullhomotopic ∨
    (∃ A : C(Circle × Ico (0 : ℝ) 1, Pinned.puncturedTorus),
      Topology.IsClosedEmbedding A ∧ ∀ θ, A (θ, 0) = δ θ) ∨
    SimpleCurveSystem.IsotopicRel ∅ (range γ0) (range δ) := by
  have hc := pc_continuous hδ
  have hci := pc_injective hinj hδ
  have h0 : (0:ℂ) ∉ range (pc δ) := by
    rintro ⟨θ, hθ⟩
    exact pc_ne_zero θ hθ
  have h1 : (-1:ℂ) ∉ range (pc δ) := by
    rintro ⟨θ, hθ⟩
    exact pc_ne_neg_one hδ θ hθ
  obtain ⟨a, ha, hbd⟩ := exists_bounded_component hc hci
  have hcl : closure (comp (pc δ) a) ⊆ comp (pc δ) a ∪ range (pc δ) :=
    closure_component_subset (isCompact_range hc).isClosed a
  by_cases hU0 : (0:ℂ) ∈ comp (pc δ) a
  · have hcomp : comp (pc δ) a = comp (pc δ) 0 := connectedComponentIn_eq hU0
    have hbd0 : Bornology.IsBounded (comp (pc δ) 0) := hcomp ▸ hbd
    have hcl0 : closure (comp (pc δ) 0) ⊆ comp (pc δ) 0 ∪ range (pc δ) := hcomp ▸ hcl
    right
    right
    by_cases hU1 : (-1:ℂ) ∈ comp (pc δ) 0
    ·
      obtain ⟨δ', hδ'def⟩ : ∃ δ' : C(Circle, Pinned.puncturedTorus),
          ∀ θ, δ' θ = Homeomorph.subtype sig sig_mem (δ θ) :=
        ⟨⟨fun θ => Homeomorph.subtype sig sig_mem (δ θ),
          (Homeomorph.subtype sig sig_mem).continuous.comp δ.continuous⟩, fun _ => rfl⟩
      have hδ'val : ∀ θ, ((δ' θ : Pinned.puncturedTorus) : Circle × Circle) =
          (((δ θ : Pinned.puncturedTorus) : Circle × Circle).1,
            (((δ θ : Pinned.puncturedTorus) : Circle × Circle).2)⁻¹) := fun θ => by
        rw [hδ'def]; rfl
      have hinj' : Function.Injective δ' := by
        intro θ θ' h
        rw [hδ'def, hδ'def] at h
        exact hinj ((Homeomorph.subtype sig sig_mem).injective h)
      have hδ' : ∀ θ, ((δ' θ : Pinned.puncturedTorus) : Circle × Circle).2 ≠ 1 := by
        intro θ h
        rw [hδ'val] at h
        exact hδ θ (inv_eq_one.mp h)
      have hpc' : pc δ' = fun θ => kap (pc δ θ) := by
        funext θ
        show Θ ((δ' θ : Pinned.puncturedTorus) : Circle × Circle) = kap (Θ _)
        rw [hδ'val]
        exact Θ_inv (hδ θ)
      obtain ⟨hbd', hS, -⟩ := inversion_component hc hci h0 hbd0
      rw [← hpc'] at hbd' hS
      have hq' : (-1:ℂ) ∉ closure (comp (pc δ') 0) := by
        intro h
        rcases closure_component_subset (isCompact_range (pc_continuous hδ')).isClosed 0 h with
          h' | h'
        · have h2 := hS (-1) h' (by norm_num)
          rw [kap_of_norm_one (by simp)] at h2
          exact h2 (subset_closure hU1)
        · obtain ⟨θ, hθ⟩ := h'
          exact pc_ne_neg_one hδ' θ hθ
      have hiso := isotopicRel_conj (Homeomorph.subtype sig sig_mem)
        (isotopic_case δ' hinj' hδ' hbd' hq')
      have e1 : (Homeomorph.subtype sig sig_mem) '' range γ0 = range γ0 := by
        have hfix : ∀ θ, Homeomorph.subtype sig sig_mem (γ0 θ) = γ0 θ := by
          intro θ
          apply Subtype.ext
          show sig (θ, 1) = (θ, 1)
          rw [sig_apply, inv_one]
        ext y
        constructor
        · rintro ⟨_, ⟨θ, rfl⟩, rfl⟩
          exact ⟨θ, (hfix θ).symm⟩
        · rintro ⟨θ, rfl⟩
          exact ⟨γ0 θ, ⟨θ, rfl⟩, hfix θ⟩
      have e2 : (Homeomorph.subtype sig sig_mem) '' range δ' = range δ := by
        have hback : ∀ θ, Homeomorph.subtype sig sig_mem (δ' θ) = δ θ := by
          intro θ
          apply Subtype.ext
          show sig ((δ' θ : Pinned.puncturedTorus) : Circle × Circle) = _
          rw [hδ'val, sig_apply, inv_inv]
        ext y
        constructor
        · rintro ⟨_, ⟨θ, rfl⟩, rfl⟩
          exact ⟨θ, (hback θ).symm⟩
        · rintro ⟨θ, rfl⟩
          exact ⟨δ' θ, ⟨θ, rfl⟩, hback θ⟩
      rw [e1, e2] at hiso
      exact hiso
    · exact isotopic_case δ hinj hδ hbd0 (fun h => (hcl0 h).elim hU1 h1)
  · have h0cl : (0:ℂ) ∉ closure (comp (pc δ) a) := fun h => (hcl h).elim hU0 h0
    by_cases hU1 : (-1:ℂ) ∈ comp (pc δ) a
    · right
      left
      obtain ⟨Ac, hAc, hA0, hAinj, hAcl, hAne, hA1⟩ := plane_periph hc hci ha hbd hU1
      exact peripheral_of_plane hδ Ac hAc hA0 hAinj (fun x h => h0cl (h ▸ hAcl x)) hAne hA1
    · left
      have h1cl : (-1:ℂ) ∉ closure (comp (pc δ) a) := fun h => (hcl h).elim hU1 h1
      obtain ⟨Hc, hHc, hH0, hH1, hHcl⟩ := plane_null hc hci ha hbd
      exact nullhomotopic_of_plane hδ Hc hHc hH0 hH1 (fun p h => h0cl (h ▸ hHcl p))
        (fun p h => h1cl (h ▸ hHcl p))

theorem theLink_injective : Function.Injective fun p : Unit × Circle => γ0 p.2 := by
  rintro ⟨⟨⟩, θ⟩ ⟨⟨⟩, θ'⟩ h
  have h1 : ((γ0 θ : Pinned.puncturedTorus) : Circle × Circle).1 =
      ((γ0 θ' : Pinned.puncturedTorus) : Circle × Circle).1 := by
    have h' : γ0 θ = γ0 θ' := h
    rw [h']
  have h2 : θ = θ' := h1
  rw [h2]

theorem theLink_interior : ∀ (_k : Unit) (θ : Circle),
    γ0 θ ∈ ((𝓡 1).prod (𝓡 1)).interior Pinned.puncturedTorus := by
  intro _ θ
  rw [interior_univ]
  exact mem_univ _

/-- the curve system consisting of the single curve `S¹ × {1}` -/
noncomputable def theLink : SurfaceLink ((𝓡 1).prod (𝓡 1)) Pinned.puncturedTorus :=
  { ι := Unit
    toFun := fun _ => γ0
    injective := theLink_injective
    mem_interior := theLink_interior }

theorem theLink_nbp : ∀ k, ¬ theLink.IsBoundaryParallel k := by
  rintro k ⟨A, -, hb, -⟩
  have := hb 1
  rw [boundary_empty] at this
  exact this

theorem theLink_ni : Pairwise fun k k' : theLink.ι =>
    ¬SimpleCurveSystem.IsotopicRel ∅ (range (theLink.toFun k)) (range (theLink.toFun k')) := by
  intro k k' hne
  exact absurd (Subsingleton.elim (α := Unit) k k') hne

theorem theLink_max : ∀ L : SurfaceLink ((𝓡 1).prod (𝓡 1)) Pinned.puncturedTorus,
    (∀ k, ¬(L.toFun k).Nullhomotopic ∧ ¬L.IsBoundaryParallel k ∧
      ¬∃ A : C(Circle × Ico (0 : ℝ) 1, Pinned.puncturedTorus), Topology.IsClosedEmbedding A ∧
        ∀ θ, A (θ, 0) = L.toFun k θ) →
    (Pairwise fun k k' ↦ ¬SimpleCurveSystem.IsotopicRel ∅ (range (L.toFun k))
      (range (L.toFun k'))) → (∀ k : theLink.ι, ∃ k', L.toFun k' = theLink.toFun k) →
    Nat.card L.ι ≤ Nat.card theLink.ι := by
  intro L h1 h2 h3
  have := L.fintype
  obtain ⟨k₀, hk₀⟩ := h3 ()
  have hk₀' : L.toFun k₀ = γ0 := hk₀
  have hcard : Nat.card theLink.ι = 1 := by
    show Nat.card Unit = 1
    simp
  rw [hcard]
  by_contra hlt
  push Not at hlt
  have hex : ∃ k, k ≠ k₀ := by
    by_contra hall
    push Not at hall
    have : Nat.card L.ι ≤ 1 := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_le_one_iff.mpr (fun a b => by rw [hall a, hall b])
    omega
  obtain ⟨k, hk⟩ := hex
  have hinjδ : Function.Injective (L.toFun k) := fun θ θ' h => by
    have := L.injective (a₁ := (k, θ)) (a₂ := (k, θ')) h
    exact (Prod.ext_iff.mp this).2
  have hδ : ∀ θ, ((L.toFun k θ : Pinned.puncturedTorus) : Circle × Circle).2 ≠ 1 := by
    intro θ h
    have heq : L.toFun k θ =
        L.toFun k₀ ((L.toFun k θ : Pinned.puncturedTorus) : Circle × Circle).1 := by
      rw [hk₀']
      apply Subtype.ext
      rw [γ0_apply]
      exact Prod.ext rfl h
    have := L.injective (a₁ := (k, θ)) (a₂ := (k₀, _)) heq
    exact hk (Prod.ext_iff.mp this).1
  rcases classify (L.toFun k) hinjδ hδ with h | h | h
  · exact (h1 k).1 h
  · exact (h1 k).2.2 h
  · have hni : ¬SimpleCurveSystem.IsotopicRel ∅ (range (L.toFun k₀)) (range (L.toFun k)) :=
      h2 (Ne.symm hk)
    rw [hk₀'] at hni
    exact hni h

end JS

end Given_fb98a9a5
