import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.SuspensionShift
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.WedgeCohomology
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Cohomology modulo two of Moore spaces

A Moore space is well-pointed and has classes modulo two in degrees one and two at most, so its
second Steenrod squares vanish.
-/

noncomputable section

open Set Topology Metric
open scoped unitInterval Real

namespace Canon.ModTwoCochain

open Canon.LinkHomology

variable {X : Type} [TopologicalSpace X] {n : ℕ}

/-- A point has no classes in positive degree. -/
theorem isAcyclic_subsingleton [Subsingleton X] (n : ℕ) :
    IsAcyclic ({∅} : Set (Set X)) (n + 1) := by
  intro f hf
  refine ⟨fun τ => f (ContinuousMap.const _ (τ (stdSimplex.vertex 0))), fun ν hν => ?_, ?_⟩
  · exact absurd ((isSmall_singleton.1 hν) ⟨stdSimplex.vertex 0, rfl⟩) (Set.notMem_empty _)
  · funext ν
    have hone : ∀ {k : ℕ} (a b : SingularSimplex X k), a = b := fun a b =>
      ContinuousMap.ext fun _ => Subsingleton.elim _ _
    have h := congrFun hf.2 (ContinuousMap.const _ (ν (stdSimplex.vertex 0)))
    simp only [modTwoCoboundary_apply, fun i : Fin (n + 1 + 2) => hone
      (SingularSimplex.face (ContinuousMap.const (stdSimplex ℝ (Fin (n + 1 + 1 + 1)))
        (ν (stdSimplex.vertex 0)) : SingularSimplex X (n + 1 + 1)) i) ν, Finset.sum_const,
            Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Pi.zero_apply] at h
    rw [modTwoCoboundary_apply]
    simp only [hone (ContinuousMap.const _ _) ν, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast at h ⊢
    linear_combination h - ZModModule.add_self (f ν)

/-- A space without classes in a degree whose subspace has none one degree lower has none
relative to the subspace. -/
theorem isAcyclic_relative {x₀ : X} {U : Set X} (hU : x₀ ∈ U) {k : ℕ}
    (hX : IsAcyclic {{x₀}} (k + 2))
    (hsub : IsAcyclic ({{(⟨x₀, hU⟩ : U)}} : Set (Set U)) (k + 1)) :
    IsAcyclic {U} (k + 2) := by
  intro f hf
  have hle : MapsFamily (ContinuousMap.id X) {{x₀}} {U} :=
    mapsFamily_singleton (Set.mapsTo_singleton.2 hU)
  obtain ⟨y, hy, hyf⟩ := hX f (hf.pullback hle)
  have hres : pullback (inclusion U) f = 0 := funext fun τ =>
    hf.1 _ (isSmall_singleton.2 (Set.range_subset_iff.2 fun t => (τ t).2))
  obtain ⟨a, ha, hay⟩ := hsub (pullback (inclusion U) y)
    ⟨hy.pullback (mapsFamily_singleton (φ := inclusion U) (A := {(⟨x₀, hU⟩ : U)}) (B := {x₀})
      (Set.mapsTo_singleton.2 rfl)),
      by rw [coboundary_pullback, hyf, hres]⟩
  refine ⟨y + modTwoCoboundary X k (extend a), fun ν hν => eq_zero_of_pullback ?_
    (isSmall_singleton.1 hν), by rw [map_add, hyf, coboundary_coboundary, add_zero]⟩
  rw [pullback_add, ← coboundary_pullback, pullback_extend, hay, add_self_eq_zero]

/-- A space has no classes in a degree if neither a subspace nor the pair has. -/
theorem isAcyclic_of_relative {x₀ : X} {U : Set X} (hU : x₀ ∈ U) {k : ℕ}
    (hsub : IsAcyclic ({{(⟨x₀, hU⟩ : U)}} : Set (Set U)) (k + 1))
    (hpair : IsAcyclic {U} (k + 1)) : IsAcyclic {{x₀}} (k + 1) := by
  intro f hf
  obtain ⟨a, ha, haf⟩ := hsub (pullback (inclusion U) f)
    (hf.pullback (mapsFamily_singleton (φ := inclusion U) (A := {(⟨x₀, hU⟩ : U)}) (B := {x₀})
      (Set.mapsTo_singleton.2 rfl)))
  have hext : IsRelCochain {{x₀}} (extend a) := by
    refine extend_isRelCochain ?_
    convert ha using 2
    ext z
    simp [Subtype.ext_iff]
  obtain ⟨c, hc, hcf⟩ := hpair (f + modTwoCoboundary X k (extend a))
    ⟨fun ν hν => eq_zero_of_pullback (by
      rw [pullback_add, ← coboundary_pullback, pullback_extend, haf, add_self_eq_zero])
      (isSmall_singleton.1 hν), by rw [map_add, hf.2, coboundary_coboundary, add_zero]⟩
  refine ⟨c + extend a, IsRelCochain.add (fun ν hν => hc ν (isSmall_singleton.2
    ((isSmall_singleton.1 hν).trans (Set.singleton_subset_iff.2 hU)))) hext, ?_⟩
  rw [map_add, hcf, add_assoc, add_self_eq_zero, add_zero]

/-- The exponential from the interval onto the circle. -/
def circleProj : C(I, Circle) :=
  ⟨fun t => Circle.exp (2 * π * t), by fun_prop⟩

theorem circleProj_surjective : Function.Surjective circleProj := fun w => by
  rcases le_or_gt 0 (Complex.arg (w : ℂ)) with h | h
  · refine ⟨⟨Complex.arg (w : ℂ) / (2 * π), by positivity, ?_⟩, ?_⟩
    · rw [div_le_one (by positivity)]
      linarith [Complex.arg_le_pi (w : ℂ), Real.pi_pos]
    · show Circle.exp (2 * π * (Complex.arg (w : ℂ) / (2 * π))) = w
      rw [mul_div_cancel₀ _ (by positivity)]
      exact Circle.exp_arg w
  · refine ⟨⟨Complex.arg (w : ℂ) / (2 * π) + 1, ?_, ?_⟩, ?_⟩
    · have : -1 ≤ Complex.arg (w : ℂ) / (2 * π) := by
        rw [le_div_iff₀ (by positivity)]
        linarith [Complex.neg_pi_lt_arg (w : ℂ), Real.pi_pos]
      linarith
    · have : Complex.arg (w : ℂ) / (2 * π) ≤ 0 := div_nonpos_of_nonpos_of_nonneg h.le
          (by positivity)
      linarith
    · show Circle.exp (2 * π * (Complex.arg (w : ℂ) / (2 * π) + 1)) = w
      rw [mul_add, mul_one, mul_div_cancel₀ _ (by positivity), Circle.periodic_exp]
      exact Circle.exp_arg w

theorem circleProj_eq_iff {s t : I} (h : circleProj s = circleProj t) :
    s = t ∨ (circleProj s = 1 ∧ (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1)) := by
  obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 h
  have hj' : (s : ℝ) = t + j := by
    have h' : (2 * π) * (s : ℝ) = (2 * π) * (t + j) := by rw [hj]; ring
    exact mul_left_cancel₀ (by positivity) h'
  have h0 : -1 ≤ j ∧ j ≤ 1 := by
    constructor <;> by_contra hc <;> push Not at hc
    · have : (j : ℝ) ≤ -2 := by exact_mod_cast (by omega : j ≤ -2)
      linarith [s.2.1, t.2.2]
    · have : (2 : ℝ) ≤ j := by exact_mod_cast (by omega : (2 : ℤ) ≤ j)
      linarith [s.2.2, t.2.1]
  rcases (by omega : j = -1 ∨ j = 0 ∨ j = 1) with rfl | rfl | rfl
  · right
    push_cast at hj'
    have hs : s = 0 := Subtype.ext (show (s : ℝ) = 0 by linarith [s.2.1, t.2.2])
    have ht : t = 1 := Subtype.ext (show (t : ℝ) = 1 by linarith [s.2.1, t.2.2])
    subst hs ht
    exact ⟨by simp [circleProj], Or.inl rfl, Or.inr rfl⟩
  · exact Or.inl (Subtype.ext (by simpa using hj'))
  · right
    push_cast at hj'
    have hs : s = 1 := Subtype.ext (show (s : ℝ) = 1 by linarith [s.2.2, t.2.1])
    have ht : t = 0 := Subtype.ext (show (t : ℝ) = 0 by linarith [s.2.2, t.2.1])
    subst hs ht
    exact ⟨by simp [circleProj], Or.inr rfl, Or.inl rfl⟩

/-- The circle has no classes above degree one. -/
theorem isAcyclic_circle (n : ℕ) : IsAcyclic ({{1}} : Set (Set Circle)) (n + 2) := by
  have hq : IsQuotientMap circleProj :=
    IsQuotientMap.of_surjective_continuous circleProj_surjective circleProj.continuous
  have hend : ∀ t : I, circleProj t = 1 ↔ t = 0 ∨ t = 1 := fun t => by
    refine ⟨fun h => ?_, fun h => by rcases h with rfl | rfl <;> simp [circleProj]⟩
    rcases circleProj_eq_iff (s := t) (t := 0) (h.trans (by simp [circleProj])) with h' | h'
    · exact Or.inl h'
    · exact h'.2.1
  have hres := (collapse (q := circleProj) (s₀ := (1 : Circle)) hq (U := lowCollar ∪ highCollar)
    (isOpen_lowCollar.union isOpen_highCollar) (IsClosed.preimage circleProj.continuous
      isClosed_singleton) ?_ ?_ squeeze squeeze_zero ?_ ?_ ?_).1
  · let e : I ≃ₜ PUnit.{1} × I := (Homeomorph.punitProd I).symm
    have he : e ⁻¹' ((∅ : Set PUnit.{1}) ×ˢ univ ∪ univ ×ˢ (lowCollar ∪ highCollar)) =
        lowCollar ∪ highCollar := by
      ext t
      simp [e]
      rfl
    have h := hres.trans ((isClassIso_homeomorph e he).isShift.trans
      (isShift_cylinder (isOpen_empty : IsOpen (∅ : Set PUnit.{1}))))
    exact (h.isAcyclic_iff (n + 1)).2 (isAcyclic_subsingleton n)
  · intro t ht
    rcases (hend t).1 ht with rfl | rfl
    · exact Or.inl (by show ((0 : I) : ℝ) < 1 / 3; simp)
    · exact Or.inr (by show (2 : ℝ) / 3 < ((1 : I) : ℝ); simp; norm_num)
  · exact fun s t h hne => (circleProj_eq_iff h).resolve_right fun h' => hne h'.1
  · intro t s ht
    rw [squeeze_end ((hend t).1 ht)]
    exact ht
  · rintro ⟨t, s⟩ ⟨ht | ht, -⟩
    · exact Or.inl (squeeze_low ht s)
    · exact Or.inr (squeeze_high ht s)
  · exact fun t ht => (hend _).2 (squeeze_one_of_mem ht)

section Moore

variable (m : ℕ)

/-- The quotient map of a Moore space. -/
def mooreProj : C(closedBall (0 : ℂ) 1, mooreSpace m) :=
  ⟨Quot.mk _, continuous_quot_mk⟩

theorem isQuotientMap_mooreProj : IsQuotientMap (mooreProj m) :=
  isQuotientMap_quot_mk

theorem mooreProj_eq_iff {z w : closedBall (0 : ℂ) 1} :
    mooreProj m z = mooreProj m w ↔
      z = w ∨ (‖(z : ℂ)‖ = 1 ∧ ‖(w : ℂ)‖ = 1 ∧ (z : ℂ) ^ m = (w : ℂ) ^ m) := by
  refine ⟨fun h => ?_, fun h => h.elim (congrArg _) fun h' => Quot.sound h'⟩
  refine (Quot.eqvGen_exact h).rec (fun _ _ h => Or.inr h) (fun _ => Or.inl rfl)
    (fun _ _ _ h => h.imp Eq.symm fun h => ⟨h.2.1, h.1, h.2.2.symm⟩) fun _ _ _ _ _ h₁ h₂ => ?_
  rcases h₁ with rfl | h₁
  · exact h₂
  rcases h₂ with rfl | h₂
  · exact Or.inr h₁
  exact Or.inr ⟨h₁.1, h₂.2.1, h₁.2.2.trans h₂.2.2⟩

theorem mooreProj_eq_base_iff (z : closedBall (0 : ℂ) 1) :
    mooreProj m z = mooreSpaceBase m ↔ ‖(z : ℂ)‖ = 1 ∧ (z : ℂ) ^ m = 1 := by
  refine (mooreProj_eq_iff m (w := ⟨1, by simp⟩)).trans ⟨?_, fun h => Or.inr ⟨h.1, by simp, by
    simpa using h.2⟩⟩
  rintro (rfl | ⟨h1, -, h3⟩)
  · simp
  · exact ⟨h1, by simpa using h3⟩

/-- The power of the direction of a point, extended continuously over the centre. -/
def direction (z : ℂ) : ℂ := z ^ m / ((max ‖z‖ (1 / 2) : ℝ) : ℂ) ^ m

/-- One on a right half-plane, zero left of a smaller one. -/
def cutoff (v : ℂ) : ℝ := clamp (6 * v.re - 1)

theorem continuous_cutoff_mul_arg : Continuous fun v : ℂ => cutoff v * Complex.arg v := by
  refine continuous_iff_continuousAt.2 fun v => ?_
  rcases lt_or_ge 0 v.re with h | h
  · refine ContinuousAt.mul ?_ (Complex.continuousAt_arg (Or.inl h))
    exact (by unfold cutoff; fun_prop : Continuous cutoff).continuousAt
  · refine ContinuousAt.congr (continuousAt_const (y := (0 : ℝ))) ?_
    filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds
      (show v.re < 1 / 6 by linarith)] with w hw
    rw [cutoff, show clamp (6 * w.re - 1) = 0 from max_eq_left
      ((min_le_left _ _).trans (by linarith)), zero_mul]

/-- The radius at the end of the deformation. -/
theorem radius_pos (z : ℂ) (s : ℝ) : 0 < max ‖z‖ (1 - clamp s / 4) :=
  lt_max_of_lt_right (by linarith [(clamp_mem s).2])

/-- The deformation of the disc that rotates a sector around each root of unity onto the root
and pushes a collar of the boundary onto it. -/
def discHomotopy : C(closedBall (0 : ℂ) 1 × ℝ, closedBall (0 : ℂ) 1) :=
  ⟨fun w => ⟨Complex.exp ((-(clamp w.2 * (cutoff (direction m w.1) *
      Complex.arg (direction m w.1))) / m : ℝ) * Complex.I) *
        ((w.1 : ℂ) / (max ‖(w.1 : ℂ)‖ (1 - clamp w.2 / 4) : ℝ)), by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_div,
      Complex.norm_real, Real.norm_of_nonneg (radius_pos _ _).le, div_le_one (radius_pos _ _)]
    exact le_max_left _ _⟩, by
    refine Continuous.subtype_mk (Continuous.mul ?_ ?_) _
    · have hdir : Continuous fun z : ℂ => direction m z :=
        Continuous.div₀ (by fun_prop) (by fun_prop) fun z => pow_ne_zero _
          (Complex.ofReal_ne_zero.2 (lt_max_of_lt_right (by norm_num : (0 : ℝ) < 1 / 2)).ne')
      have h1 : Continuous fun w : closedBall (0 : ℂ) 1 × ℝ =>
          cutoff (direction m w.1) * Complex.arg (direction m w.1) :=
        continuous_cutoff_mul_arg.comp (hdir.comp (continuous_subtype_val.comp continuous_fst))
      fun_prop
    · exact Continuous.div₀ (by fun_prop) (by fun_prop) fun w =>
        Complex.ofReal_ne_zero.2 (radius_pos _ _).ne'⟩

theorem norm_discHomotopy (z : closedBall (0 : ℂ) 1) (s : ℝ) :
    ‖(discHomotopy m (z, s) : ℂ)‖ = ‖(z : ℂ)‖ / max ‖(z : ℂ)‖ (1 - clamp s / 4) := by
  show ‖Complex.exp _ * _‖ = _
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (radius_pos _ _).le]

theorem discHomotopy_zero (z : closedBall (0 : ℂ) 1) : discHomotopy m (z, 0) = z := by
  refine Subtype.ext ?_
  show Complex.exp _ * ((z : ℂ) / (max ‖(z : ℂ)‖ (1 - clamp 0 / 4) : ℝ)) = z
  have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
  simp [show clamp 0 = 0 by simp [clamp], max_eq_right hz]

theorem direction_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : direction m z = z ^ m := by
  rw [direction, hz, max_eq_left (by norm_num : (1 : ℝ) / 2 ≤ 1)]
  simp

theorem discHomotopy_respects {z w : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ = 1)
    (hw : ‖(w : ℂ)‖ = 1) (h : (z : ℂ) ^ m = (w : ℂ) ^ m) (s : ℝ) :
    mooreProj m (discHomotopy m (z, s)) = mooreProj m (discHomotopy m (w, s)) := by
  have hc : max (1 : ℝ) (1 - clamp s / 4) = 1 := max_eq_left (by linarith [(clamp_mem s).1])
  refine (mooreProj_eq_iff m).2 (Or.inr ⟨?_, ?_, ?_⟩)
  · rw [norm_discHomotopy, hz, hc, div_one]
  · rw [norm_discHomotopy, hw, hc, div_one]
  · show (Complex.exp _ * _) ^ m = (Complex.exp _ * _) ^ m
    rw [mul_pow, mul_pow, direction_of_norm_eq_one m hz, direction_of_norm_eq_one m hw, h, hz, hw,
      hc]
    simp [h]

/-- The homotopy of the Moore space induced by that of the disc. -/
def mooreHomotopy : C(mooreSpace m × ℝ, mooreSpace m) :=
  ⟨fun w => Quot.lift (fun z => mooreProj m (discHomotopy m (z, w.2)))
      (fun _ _ h => discHomotopy_respects m h.1 h.2.1 h.2.2 w.2) w.1,
    (isQuotientMap_mooreProj m).continuous_lift_prod_left
      ((mooreProj m).continuous.comp (discHomotopy m).continuous)⟩

/-- The classes of the disc points near the collapsed roots. -/
def nearRoots : Set (closedBall (0 : ℂ) 1) :=
  {z | 3 / 4 < ‖(z : ℂ)‖ ∧ 1 / 3 < (direction m z).re}

theorem direction_of_near {z : ℂ} (hz : 1 / 2 ≤ ‖z‖) :
    direction m z = (z / (‖z‖ : ℂ)) ^ m := by
  rw [direction, max_eq_left hz, div_pow]

theorem discHomotopy_nearRoots {z : closedBall (0 : ℂ) 1} (hz : z ∈ nearRoots m) (s : ℝ) :
    discHomotopy m (z, s) ∈ nearRoots m ∧
      direction m (discHomotopy m (z, s)) =
        Complex.exp (((1 - clamp s) * Complex.arg (direction m z) : ℝ) * Complex.I) ∧
      (clamp s = 1 → ‖(discHomotopy m (z, s) : ℂ)‖ = 1) := by
  obtain ⟨hr, hre⟩ := hz
  have hc := clamp_mem s
  have hle : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
  have hM : max ‖(z : ℂ)‖ (1 - clamp s / 4) ≤ 1 := max_le hle (by linarith)
  have hnorm : 3 / 4 < ‖(discHomotopy m (z, s) : ℂ)‖ := by
    rw [norm_discHomotopy]
    exact lt_of_lt_of_le hr (le_div_self (norm_nonneg _) (radius_pos _ _) hM)
  have hv : ‖direction m z‖ = 1 := by
    rw [direction_of_near m (by linarith), norm_pow, norm_div, Complex.norm_real, norm_norm,
      div_self (by linarith), one_pow]
  have hcut : cutoff (direction m z) = 1 := by
    rw [cutoff, clamp, min_eq_right (by linarith), max_eq_right zero_le_one]
  set a := Complex.arg (direction m z) with ha
  have hva : direction m z = Complex.exp ((a : ℝ) * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I (direction m z)
    rw [hv] at this
    simpa using this.symm
  have hdir : direction m (discHomotopy m (z, s)) =
      Complex.exp (((1 - clamp s) * a : ℝ) * Complex.I) := by
    rw [direction_of_near m (by linarith : 1 / 2 ≤ ‖(discHomotopy m (z, s) : ℂ)‖),
      norm_discHomotopy]
    show ((Complex.exp ((-(clamp s * (cutoff (direction m z) * a)) / m : ℝ) * Complex.I) *
      ((z : ℂ) / (max ‖(z : ℂ)‖ (1 - clamp s / 4) : ℝ))) / _) ^ m = _
    rw [hcut, one_mul, mul_div_assoc, Complex.ofReal_div ‖(z : ℂ)‖,
      div_div_div_cancel_right₀ (Complex.ofReal_ne_zero.2 (radius_pos _ _).ne'), mul_pow,
      ← direction_of_near m (by linarith : 1 / 2 ≤ ‖(z : ℂ)‖), hva, ← Complex.exp_nat_mul,
      ← Complex.exp_add]
    congr 1
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have h1 : direction 0 (z : ℂ) = 1 := by simp [direction]
      have ha0 : a = 0 := by rw [ha, h1, Complex.arg_one]
      simp [ha0]
    · have : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
      push_cast
      field_simp
      ring
  refine ⟨⟨hnorm, ?_⟩, hdir, fun h1 => ?_⟩
  · rw [hdir, Complex.exp_ofReal_mul_I_re]
    rw [hva, Complex.exp_ofReal_mul_I_re] at hre
    refine lt_of_lt_of_le hre ?_
    rw [← Real.cos_abs a, ← Real.cos_abs ((1 - clamp s) * a), abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ 1 - clamp s)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg (by linarith) (abs_nonneg _))
      (Complex.abs_arg_le_pi _) (mul_le_of_le_one_left (abs_nonneg _) (by linarith))
  · rw [norm_discHomotopy, h1, max_eq_left (by linarith), div_self (by linarith)]

/-- Moore spaces are well-pointed. -/
theorem isWellPointed_mooreSpace : IsWellPointed (mooreSpace m) (mooreSpaceBase m) := by
  have hsat : mooreProj m ⁻¹' (mooreProj m '' nearRoots m) = nearRoots m := by
    refine Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)
    rintro z ⟨w, hw, he⟩
    rcases (mooreProj_eq_iff m).1 he with rfl | ⟨h1, h2, h3⟩
    · exact hw
    · refine ⟨by rw [h2]; norm_num, ?_⟩
      rw [direction_of_norm_eq_one m h2, ← h3, ← direction_of_norm_eq_one m h1]
      exact hw.2
  have hdir : Continuous fun z : ℂ => direction m z :=
    Continuous.div₀ (by fun_prop) (by fun_prop) fun z => pow_ne_zero _
      (Complex.ofReal_ne_zero.2 (lt_max_of_lt_right (by norm_num : (0 : ℝ) < 1 / 2)).ne')
  refine ⟨(isQuotientMap_mooreProj m).isClosed_preimage.1 ?_, mooreProj m '' nearRoots m,
    mooreHomotopy m, (isQuotientMap_mooreProj m).isOpen_preimage.1 ?_,
    ⟨⟨1, by simp⟩, ⟨by norm_num, by simp [direction]; norm_num⟩, rfl⟩, ?_, ?_, ?_, ?_⟩
  · rw [show mooreProj m ⁻¹' {mooreSpaceBase m} =
      {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1 ∧ (z : ℂ) ^ m = 1} from
        Set.ext fun z => mooreProj_eq_base_iff m z]
    exact (isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (by fun_prop) continuous_const)
  · rw [hsat]
    exact (isOpen_lt continuous_const continuous_subtype_val.norm).inter (isOpen_lt continuous_const
      (Complex.continuous_re.comp (hdir.comp continuous_subtype_val)))
  · exact fun x => Quot.inductionOn x fun z => congrArg _ (discHomotopy_zero m z)
  · intro s
    show mooreProj m (discHomotopy m (⟨1, by simp⟩, s)) = _
    rw [mooreProj_eq_base_iff]
    have hc : max (1 : ℝ) (1 - clamp s / 4) = 1 := max_eq_left (by linarith [(clamp_mem s).1])
    refine ⟨by rw [norm_discHomotopy]; simp [hc], ?_⟩
    show (Complex.exp _ * _) ^ m = 1
    simp [direction_of_norm_eq_one m (norm_one : ‖(1 : ℂ)‖ = 1), hc]
  · rintro ⟨x, s⟩ ⟨⟨z, hz, rfl⟩, -⟩
    exact ⟨_, (discHomotopy_nearRoots m hz s).1, rfl⟩
  · rintro x ⟨z, hz, rfl⟩
    show mooreProj m (discHomotopy m (z, 1)) = _
    obtain ⟨-, hdir', hn⟩ := discHomotopy_nearRoots m hz 1
    have h1 : clamp 1 = 1 := by simp [clamp]
    rw [mooreProj_eq_base_iff]
    refine ⟨hn h1, ?_⟩
    rw [← direction_of_norm_eq_one m (hn h1), hdir', h1]
    simp

/-- The open unit disc. -/
abbrev OpenDisc : Type := ball (0 : ℂ) 1

/-- The open disc has no classes above degree two relative to the punctured disc. -/
theorem isAcyclic_punctured (n : ℕ) :
    IsAcyclic ({{z : OpenDisc | (z : ℂ) ≠ 0}} : Set (Set OpenDisc)) (n + 3) := by
  let p₀ : OpenDisc := ⟨1 / 2, by simp; norm_num⟩
  refine isAcyclic_relative (x₀ := p₀) (show (p₀ : ℂ) ≠ 0 by simp [p₀]) ?_ ?_
  · let H : C(OpenDisc × ℝ, OpenDisc) :=
      ⟨fun w => ⟨(1 - clamp w.2 : ℝ) • (w.1 : ℂ) + (clamp w.2) • (p₀ : ℂ),
        convex_ball (0 : ℂ) 1 w.1.2 p₀.2 (by linarith [(clamp_mem w.2).2]) (clamp_mem w.2).1
          (by ring)⟩, by fun_prop⟩
    refine isAcyclic_of_deformation (M := {p₀}) H (fun z => Subtype.ext (by simp [H, clamp]))
      (fun z => Set.mem_singleton_iff.2 (Subtype.ext (by simp [H, clamp]))) ?_ _
    rintro ⟨z, s⟩ ⟨hz, -⟩
    obtain rfl : z = p₀ := hz
    exact Subtype.ext (by simp [H]; ring)
  · let P : Set OpenDisc := {z | (z : ℂ) ≠ 0}
    let φ : C(P, Circle) := ⟨fun z => ⟨(z.1 : ℂ) / (‖(z.1 : ℂ)‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
        rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 z.2)])⟩, by
      refine Continuous.subtype_mk (Continuous.div₀ (by fun_prop) (by fun_prop) fun z => ?_) _
      exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 z.2)⟩
    let ψ : C(Circle, P) := ⟨fun w => ⟨⟨(w : ℂ) / 2, by
        rw [mem_ball_zero_iff, norm_div, Circle.norm_coe]; norm_num⟩,
      show (w : ℂ) / 2 ≠ 0 by simp⟩, by fun_prop⟩
    have hpos : ∀ w : P × ℝ,
        0 < (1 - clamp w.2) + clamp w.2 * (1 / (2 * ‖(w.1.1 : ℂ)‖)) := fun w => by
      have h0 : (0 : ℝ) < 1 / (2 * ‖(w.1.1 : ℂ)‖) := by
        have := norm_pos_iff.2 w.1.2
        positivity
      have := clamp_mem w.2
      rcases eq_or_lt_of_le this.1 with h | h
      · rw [← h]; simp
      · nlinarith
    have hlt : ∀ w : P × ℝ,
        ((1 - clamp w.2) + clamp w.2 * (1 / (2 * ‖(w.1.1 : ℂ)‖))) * ‖(w.1.1 : ℂ)‖ < 1 := fun w => by
      have := norm_pos_iff.2 w.1.2
      have h1 : ‖(w.1.1 : ℂ)‖ < 1 := mem_ball_zero_iff.1 w.1.1.2
      have := clamp_mem w.2
      rw [add_mul, mul_assoc, show 1 / (2 * ‖(w.1.1 : ℂ)‖) * ‖(w.1.1 : ℂ)‖ = 1 / 2 by field_simp]
      nlinarith
    let K : C(P × ℝ, P) := ⟨fun w => ⟨⟨((((1 - clamp w.2) + clamp w.2 *
        (1 / (2 * ‖(w.1.1 : ℂ)‖))) : ℝ) : ℂ) * (w.1.1 : ℂ), by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hpos w).le]
          exact hlt w⟩,
        show _ * (w.1.1 : ℂ) ≠ 0 from
          mul_ne_zero (Complex.ofReal_ne_zero.2 (hpos w).ne') w.1.2⟩, by
      refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.mul
        (Complex.continuous_ofReal.comp ?_) (by fun_prop)) _) _
      refine Continuous.add (by fun_prop) (Continuous.mul (by fun_prop)
        (Continuous.div₀ continuous_const (by fun_prop) fun w => ?_))
      exact mul_ne_zero two_ne_zero (norm_ne_zero_iff.2 w.1.2)⟩
    refine ((isClassIso_of_homotopyInverse (φ := φ) (ψ := ψ) (mapsFamily_singleton ?_)
      (mapsFamily_singleton ?_) K ?_ ?_ ?_ (constHomotopy Circle) (fun _ => rfl) ?_
      fun A hA => ⟨A, hA, fun z hz => hz.1⟩).isAcyclic_iff).2 (isAcyclic_circle n)
    · rintro z rfl
      exact Subtype.ext (show (1 / 2 : ℂ) / (‖(1 / 2 : ℂ)‖ : ℂ) = 1 by norm_num)
    · rintro w rfl
      exact Subtype.ext (Subtype.ext (by simp [ψ, p₀]))
    · exact fun z => Subtype.ext (Subtype.ext (by simp [K, clamp]))
    · intro z
      refine Subtype.ext (Subtype.ext ?_)
      have := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 z.2)
      show (((1 - clamp 1) + clamp 1 * (1 / (2 * ‖(z.1 : ℂ)‖)) : ℝ) : ℂ) * (z.1 : ℂ) =
        (z.1 : ℂ) / (‖(z.1 : ℂ)‖ : ℂ) / 2
      simp [clamp]
      field_simp
    · refine fun A hA => ⟨A, hA, ?_⟩
      obtain rfl : A = {(⟨p₀, _⟩ : P)} := hA
      rintro ⟨z, s⟩ ⟨hz, -⟩
      obtain rfl : z = _ := hz
      exact Subtype.ext (Subtype.ext (by simp [K, p₀]))
    · exact fun w => Subtype.ext (show (w : ℂ) = (w : ℂ) / 2 / (‖(w : ℂ) / 2‖ : ℂ) by
        simp [field, Circle.norm_coe])

/-- Above degree two a Moore space has no classes. -/
theorem isAcyclic_mooreSpace (n : ℕ) :
    IsAcyclic ({{mooreSpaceBase m}} : Set (Set (mooreSpace m))) (n + 3) := by
  let c : closedBall (0 : ℂ) 1 := ⟨0, by simp⟩
  let U : Set (mooreSpace m) := {mooreProj m c}ᶜ
  let B : Set (mooreSpace m) := mooreProj m '' {z | ‖(z : ℂ)‖ < 1}
  have hc : ∀ z, mooreProj m z = mooreProj m c ↔ (z : ℂ) = 0 := fun z => by
    refine ⟨fun h => ?_, fun h => congrArg _ (Subtype.ext h)⟩
    rcases (mooreProj_eq_iff m).1 h with rfl | ⟨-, h2, -⟩
    · rfl
    · simp [c] at h2
  have hinj : ∀ {z w : closedBall (0 : ℂ) 1}, ‖(z : ℂ)‖ < 1 → mooreProj m w = mooreProj m z →
      w = z := fun hz h => ((mooreProj_eq_iff m).1 h).resolve_right fun h' => hz.ne h'.2.1
  have hBpre : mooreProj m ⁻¹' B = {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ < 1} := by
    refine Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)
    rintro z ⟨w, hw, he⟩
    rwa [hinj hw he.symm]
  have hU : IsOpen U := ((isQuotientMap_mooreProj m).isClosed_preimage.1 (by
    rw [show mooreProj m ⁻¹' {mooreProj m c} = {z : closedBall (0 : ℂ) 1 | (z : ℂ) = 0} from
      Set.ext hc]
    exact isClosed_eq (by fun_prop) continuous_const)).isOpen_compl
  have hB : IsOpen B := (isQuotientMap_mooreProj m).isOpen_preimage.1 (by
    rw [hBpre]
    exact isOpen_lt (by fun_prop) continuous_const)
  have hbase : mooreSpaceBase m ∈ U := fun h => one_ne_zero ((hc ⟨1, by simp⟩).1 h)
  refine isAcyclic_of_relative (k := n + 2) hbase ?_ ?_
  · -- the complement of the centre retracts onto the image of the circle
    let P : Set (closedBall (0 : ℂ) 1) := mooreProj m ⁻¹' U
    let r : P → U := U.restrictPreimage (mooreProj m)
    have hr : IsQuotientMap r := (isQuotientMap_mooreProj m).restrictPreimage_isOpen hU
    have hne : ∀ z : P, (z.1 : ℂ) ≠ 0 := fun z h => z.2 ((hc z.1).2 h)
    have hpush : ∀ (z : P) (s : ℝ),
        0 < (1 - clamp s) * ‖(z.1 : ℂ)‖ + clamp s ∧
        (1 - clamp s) * ‖(z.1 : ℂ)‖ + clamp s ≤ 1 := fun z s => by
      have := clamp_mem s
      have h1 := norm_pos_iff.2 (hne z)
      have h2 : ‖(z.1 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.1.2
      constructor
      · rcases eq_or_lt_of_le this.1 with h | h
        · rw [← h]; simpa using h1
        · nlinarith
      · nlinarith
    let push : P × ℝ → P := fun w =>
      ⟨⟨(((1 - clamp w.2) * ‖(w.1.1 : ℂ)‖ + clamp w.2 : ℝ) : ℂ) * ((w.1.1 : ℂ) / ‖(w.1.1 : ℂ)‖), by
        rw [mem_closedBall_zero_iff, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
          norm_norm, div_self (norm_ne_zero_iff.2 (hne w.1)), mul_one,
          Real.norm_of_nonneg (hpush w.1 w.2).1.le]
        exact (hpush w.1 w.2).2⟩, fun h => by
        have h0 := (hc _).1 h
        simp only [mul_eq_zero, Complex.ofReal_eq_zero, div_eq_zero_iff, norm_eq_zero] at h0
        rcases h0 with h0 | h0 | h0
        · exact (hpush w.1 w.2).1.ne' h0
        · exact hne w.1 h0
        · exact hne w.1 h0⟩
    have hpushc : Continuous push := by
      refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.mul (by fun_prop)
        (Continuous.div₀ (by fun_prop) (by fun_prop) fun w => ?_)) _) _
      exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne w.1))
    have hfix : ∀ (z : P) (s : ℝ), ‖(z.1 : ℂ)‖ = 1 → push (z, s) = z := fun z s h => by
      refine Subtype.ext (Subtype.ext ?_)
      simp [push, h]
    have hG : ∀ a b : P, r a = r b → ∀ s, r (push (a, s)) = r (push (b, s)) := fun a b h s => by
      rcases (mooreProj_eq_iff m).1 (congrArg Subtype.val h) with h' | ⟨h1, h2, -⟩
      · rw [show a = b from Subtype.ext h']
      · rw [hfix a s h1, hfix b s h2, h]
    let G : C(U × ℝ, U) := ⟨fun w => r (push (Function.surjInv hr.surjective w.1, w.2)),
      hr.continuous_lift_prod_left (by
        have he : (fun p : P × ℝ =>
            r (push (Function.surjInv hr.surjective (r p.1), p.2))) = fun p => r (push p) :=
          funext fun p => hG _ _ (Function.surjInv_eq _ _) p.2
        rw [he]
        exact hr.continuous.comp hpushc)⟩
    have hGr : ∀ (z : P) (s : ℝ), G (r z, s) = r (push (z, s)) := fun z s =>
      hG _ _ (Function.surjInv_eq _ _) s
    have hG0 : ∀ x, G (x, 0) = x := fun x => by
      obtain ⟨z, rfl⟩ := hr.surjective x
      rw [hGr]
      refine congrArg r (Subtype.ext (Subtype.ext ?_))
      have := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne z))
      simp [push, clamp]
      field_simp
    let u₀ : P := ⟨⟨1, by simp⟩, hbase⟩
    have hu₀ : r u₀ = ⟨mooreSpaceBase m, hbase⟩ := rfl
    have hGx : ∀ s, G (⟨mooreSpaceBase m, hbase⟩, s) = ⟨mooreSpaceBase m, hbase⟩ := fun s => by
      rw [← hu₀, hGr, hfix u₀ s (by simp [u₀])]
    have hend : ∀ z : P, ‖((push (z, 1)).1 : ℂ)‖ = 1 ∧
        ((push (z, 1)).1 : ℂ) = (z.1 : ℂ) / ‖(z.1 : ℂ)‖ := fun z => by
      have hz := norm_ne_zero_iff.2 (hne z)
      have : ((push (z, 1)).1 : ℂ) = (z.1 : ℂ) / ‖(z.1 : ℂ)‖ := by simp [push, clamp]
      exact ⟨by rw [this, norm_div, Complex.norm_real, norm_norm, div_self hz], this⟩
    have hfam : ∀ A ∈ ({{⟨mooreSpaceBase m, hbase⟩}} : Set (Set U)),
        ∃ B ∈ ({{⟨mooreSpaceBase m, hbase⟩}} : Set (Set U)), Set.MapsTo G (A ×ˢ univ) B := by
      rintro A rfl
      refine ⟨_, rfl, ?_⟩
      rintro ⟨x, s⟩ ⟨rfl, -⟩
      exact hGx s
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · refine isAcyclic_of_deformation G hG0 (fun x => ?_) ?_ _
      · obtain ⟨z, rfl⟩ := hr.surjective x
        rw [hGr]
        refine Subtype.ext ?_
        show mooreProj 0 (push (z, 1)).1 = _
        exact (mooreProj_eq_base_iff 0 _).2 ⟨(hend z).1, by simp⟩
      · rintro ⟨x, s⟩ ⟨hx, -⟩
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact hGx s
    · let φ₀ : P → Circle := fun z => ⟨((z.1 : ℂ) / ‖(z.1 : ℂ)‖) ^ m, mem_sphere_zero_iff_norm.2 (by
        rw [norm_pow, norm_div, Complex.norm_real, norm_norm,
          div_self (norm_ne_zero_iff.2 (hne z)), one_pow])⟩
      have hφ₀ : ∀ a b, r a = r b → φ₀ a = φ₀ b := fun a b h => by
        rcases (mooreProj_eq_iff m).1 (congrArg Subtype.val h) with h' | ⟨h1, h2, h3⟩
        · rw [show a = b from Subtype.ext h']
        · refine Subtype.ext ?_
          show ((a.1 : ℂ) / _) ^ m = ((b.1 : ℂ) / _) ^ m
          simp [h1, h2, h3]
      let φ : C(U, Circle) := ⟨fun x => φ₀ (Function.surjInv hr.surjective x),
        hr.continuous_iff.2 (by
          have he : (fun x => φ₀ (Function.surjInv hr.surjective x)) ∘ r = φ₀ :=
            funext fun z => hφ₀ _ _ (Function.surjInv_eq _ _)
          rw [he]
          refine Continuous.subtype_mk (Continuous.pow
            (Continuous.div₀ (by fun_prop) (by fun_prop) fun z => ?_) m) _
          exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne z)))⟩
      have hφr : ∀ z, φ (r z) = φ₀ z := fun z => hφ₀ _ _ (Function.surjInv_eq _ _)
      let root : ℝ → P := fun t => ⟨⟨Circle.exp t, by simp⟩,
        fun h => Circle.coe_ne_zero _ ((hc _).1 h)⟩
      have hroot : ∀ t t' : ℝ, Circle.exp (m * t) = Circle.exp (m * t') →
          r (root t) = r (root t') := fun t t' h => by
        refine Subtype.ext ((mooreProj_eq_iff m).2 (Or.inr ⟨by simp [root], by simp [root], ?_⟩))
        have h' := congrArg (fun w : Circle => (w : ℂ)) h
        simp only [Circle.coe_exp, root] at h' ⊢
        rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
        convert h' using 2 <;> push_cast <;> ring
      have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
      let ψ : C(Circle, U) := ⟨fun w => r (root (Complex.arg (w : ℂ) / m)),
        (IsQuotientMap.of_surjective_continuous circleProj_surjective
          circleProj.continuous).continuous_iff.2 (by
          have he : (fun w : Circle => r (root (Complex.arg (w : ℂ) / m))) ∘ circleProj =
              fun t : I => r (root (2 * π * t / m)) := funext fun t => by
            refine hroot _ _ ?_
            rw [mul_div_cancel₀ _ hmR, mul_div_cancel₀ _ hmR, Circle.exp_arg]
            rfl
          rw [he]
          refine hr.continuous.comp (Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _)
          exact continuous_subtype_val.comp (Circle.exp.continuous.comp (by fun_prop)))⟩
      have hroot' : ∀ t : ℝ, φ₀ (root t) = Circle.exp (m * t) := fun t => Subtype.ext (by
        show ((Circle.exp t : ℂ) / (‖(Circle.exp t : ℂ)‖ : ℂ)) ^ m = _
        rw [Circle.norm_coe, Complex.ofReal_one, div_one, Circle.coe_exp, Circle.coe_exp,
          ← Complex.exp_nat_mul]
        push_cast
        ring_nf)
      refine ((isClassIso_of_homotopyInverse (φ := φ) (ψ := ψ) (mapsFamily_singleton ?_)
        (mapsFamily_singleton ?_) G hG0 ?_ hfam (constHomotopy Circle) (fun _ => rfl) ?_
        fun A hA => ⟨A, hA, fun z hz => hz.1⟩).isAcyclic_iff).2 (isAcyclic_circle (n + 1))
      · rintro x rfl
        rw [Set.mem_singleton_iff, ← hu₀, hφr]
        exact Subtype.ext (by simp [φ₀, u₀])
      · rintro w rfl
        refine Subtype.ext ((mooreProj_eq_base_iff m _).2 ?_)
        simp [root]
      · intro x
        obtain ⟨z, rfl⟩ := hr.surjective x
        rw [hGr]
        show r (push (z, 1)) = r (root (Complex.arg (φ (r z) : ℂ) / m))
        refine Subtype.ext ((mooreProj_eq_iff m).2 (Or.inr
          ⟨(hend z).1, Circle.norm_coe _, ?_⟩))
        have h := congrArg (fun w : Circle => (w : ℂ))
          (hroot' (Complex.arg (φ (r z) : ℂ) / m))
        simp only [mul_div_cancel₀ _ hmR, Circle.exp_arg] at h
        rw [(hend z).2]
        show _ = ((Circle.exp (Complex.arg (φ (r z) : ℂ) / m) : Circle) : ℂ) ^ m
        rw [hφr] at h ⊢
        simpa [φ₀, root, Circle.norm_coe, -Circle.coe_exp] using h.symm
      · intro w
        show w = φ (r (root (Complex.arg (w : ℂ) / m)))
        rw [hφr, hroot', mul_div_cancel₀ _ hmR, Circle.exp_arg]
  · -- relative to that complement only the open disc matters
    let O : Set (closedBall (0 : ℂ) 1) := {z | ‖(z : ℂ)‖ < 1}
    let g : OpenDisc → B := fun z => ⟨mooreProj m ⟨z.1, ball_subset_closedBall z.2⟩,
      ⟨_, mem_ball_zero_iff.1 z.2, rfl⟩⟩
    have hgc : Continuous g := by fun_prop
    have hgbij : Function.Bijective g := by
      refine ⟨fun a b h => ?_, fun x => ?_⟩
      · exact Subtype.ext (congrArg (fun z : closedBall (0 : ℂ) 1 => (z : ℂ))
          (hinj (z := ⟨b.1, ball_subset_closedBall b.2⟩) (mem_ball_zero_iff.1 b.2)
            (congrArg Subtype.val h)))
      · obtain ⟨z, hz, he⟩ := x.2
        exact ⟨⟨z.1, mem_ball_zero_iff.2 hz⟩, Subtype.ext he⟩
    let e : OpenDisc ≃ₜ B :=
      { Equiv.ofBijective g hgbij with
        continuous_toFun := hgc
        continuous_invFun := by
          refine ((isQuotientMap_mooreProj m).restrictPreimage_isOpen hB).continuous_iff.2 ?_
          have he : (Equiv.ofBijective g hgbij).symm ∘ B.restrictPreimage (mooreProj m) =
              fun z : mooreProj m ⁻¹' B =>
                (⟨z.1.1, mem_ball_zero_iff.2 (hBpre.subset z.2)⟩ : OpenDisc) :=
            funext fun z => (Equiv.symm_apply_eq _).2 rfl
          show Continuous ((Equiv.ofBijective g hgbij).symm ∘ _)
          rw [he]
          fun_prop }
    have he : e ⁻¹' (Subtype.val ⁻¹' U) = {z : OpenDisc | (z : ℂ) ≠ 0} := by
      ext z
      exact not_congr (hc _)
    exact (((isClassIso_homeomorph e he).comp (isClassIso_excision hU hB
      (Set.eq_univ_of_forall fun x => by
        obtain ⟨z, rfl⟩ := (isQuotientMap_mooreProj m).surjective x
        by_cases h : mooreProj m z = mooreProj m c
        · exact Or.inr ⟨z, by simp [(hc z).1 h], rfl⟩
        · exact Or.inl h))).isAcyclic_iff).1 (isAcyclic_punctured n)

/-- The second Steenrod square vanishes on Moore spaces. -/
theorem not_hasSquare_mooreSpace (k : ℕ) :
    ¬ HasSquare ({{mooreSpaceBase m}} : Set (Set (mooreSpace m))) k := by
  rcases k with _ | k
  · have : PathConnectedSpace (closedBall (0 : ℂ) 1) :=
      isPathConnected_iff_pathConnectedSpace.1
        ((convex_closedBall (0 : ℂ) 1).isPathConnected ⟨0, by simp⟩)
    have : PathConnectedSpace (mooreSpace m) :=
      (isQuotientMap_mooreProj m).surjective.pathConnectedSpace (mooreProj m).continuous
    exact IsAcyclic.not_hasSquare_self isAcyclic_zero
  · exact IsAcyclic.not_hasSquare (isAcyclic_mooreSpace m k)

end Moore

end Canon.ModTwoCochain

end
