import Canon.Other.Proofs.Lemmas.Manifold.Loop.HomologyClass
import Canon.Other.Proofs.Lemmas.Manifold.Loop.CycleClass
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The class of a loop pushed across an axis

Two loops that agree outside an interval of parameters and run there, in a copy of space less its
vertical axis, on opposite sides of the axis differ in first homology by the circle round it.

## Main definitions

* `Canon.axisCompl`: space less the vertical axis.
* `Canon.axisSlit`: space less a half-plane at the axis.

## Main results

* `Canon.loopHomologyClass_crossing`
-/

noncomputable section

open Set
open scoped Real unitInterval

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Space less the vertical axis. -/
def axisCompl : Set E3 := {x | ¬(x 0 = 0 ∧ x 1 = 0)}

/-- Space less the half of the plane `y = 0` on which `ε x ≤ 0`. -/
def axisSlit (ε : ℝ) : Set E3 := {x | x 1 ≠ 0 ∨ 0 < ε * x 0}

lemma axisSlit_subset_axisCompl (ε : ℝ) : axisSlit ε ⊆ axisCompl := fun x hx h =>
  hx.elim (fun h' => h' h.2) fun h' => by rw [h.1, mul_zero] at h'; exact lt_irrefl _ h'

/-- The slit space is star-shaped. -/
lemma starConvex_axisSlit {ε : ℝ} (hε : ε ≠ 0) :
    StarConvex ℝ (!₂[ε, 0, 0] : E3) (axisSlit ε) := by
  intro x hx a b ha hb hab
  rcases hb.eq_or_lt with rfl | hb
  · right
    obtain rfl : a = 1 := by linarith
    simpa using mul_self_pos.2 hε
  · rcases hx with hx | hx
    · left
      simpa using And.intro hb.ne' hx
    · right
      have : ε * (a * ε + b * x 0) = a * (ε * ε) + b * (ε * x 0) := by ring
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      simp only [Matrix.cons_val_zero]
      rw [this]
      have := mul_nonneg ha (mul_self_nonneg ε)
      positivity

/-- The slit space is simply connected. -/
lemma simplyConnectedSpace_axisSlit {ε : ℝ} (hε : ε ≠ 0) :
    SimplyConnectedSpace ↥(axisSlit ε) := by
  have hc : ContractibleSpace ↥(axisSlit ε) :=
    (starConvex_axisSlit hε).contractibleSpace ⟨(!₂[ε, 0, 0] : E3), Or.inr (by
      simpa using mul_self_pos.2 hε)⟩
  exact @SimplyConnectedSpace.ofContractible _ _ hc

section Segments

variable {Y : Type} [TopologicalSpace Y]

/-- The straight path of the line from `a` to `b`. -/
private def seg (a b : ℝ) : Path a b where
  toFun t := (1 - (t : ℝ)) * a + t * b
  source' := by simp
  target' := by simp

/-- The class of a curve between two parameters. -/
private def segClass (f : C(ℝ, Y)) (a b : ℝ) : (singularChainComplex Y).opcycles 1 :=
  Hurewicz.pathClass ((seg a b).map f.continuous)

private lemma segClass_add (f : C(ℝ, Y)) (a b c : ℝ) :
    segClass f a c = segClass f a b + segClass f b c := by
  rw [segClass, segClass, segClass, ← Hurewicz.pathClass_trans, ← Path.map_trans]
  exact Hurewicz.pathClass_homotopic
    ((SimplyConnectedSpace.paths_homotopic (seg a c) ((seg a b).trans (seg b c))).map f)

private lemma segClass_self (f : C(ℝ, Y)) (a : ℝ) : segClass f a a = 0 :=
  left_eq_add.1 (segClass_add f a a a)

private lemma segClass_swap (f : C(ℝ, Y)) (a b : ℝ) : segClass f b a = -segClass f a b := by
  rw [eq_neg_iff_add_eq_zero, ← segClass_add, segClass_self]

/-- Classes of paths with the same points are equal. -/
private lemma pathClass_congr {a b a' b' : Y} (p : Path a b) (q : Path a' b')
    (h : ∀ t, p t = q t) : Hurewicz.pathClass p = Hurewicz.pathClass q := by
  obtain rfl : a = a' := by simpa using h 0
  obtain rfl : b = b' := by simpa using h 1
  rw [show p = q from Path.ext (funext h)]

private lemma segClass_period (f : C(ℝ, Y)) (hf : ∀ t, f (t + 1) = f t) (a b : ℝ) :
    segClass f (a + 1) (b + 1) = segClass f a b :=
  pathClass_congr _ _ fun t => by
    show f ((1 - (t : ℝ)) * (a + 1) + t * (b + 1)) = f ((1 - (t : ℝ)) * a + t * b)
    rw [← hf ((1 - (t : ℝ)) * a + t * b)]
    exact congrArg f (by ring)

/-- Over a period the class does not depend on the first parameter. -/
private lemma segClass_turn (f : C(ℝ, Y)) (hf : ∀ t, f (t + 1) = f t) (a : ℝ) :
    segClass f a (a + 1) = segClass f 0 1 := by
  have h := segClass_period f hf 0 a
  rw [zero_add] at h
  rw [segClass_add f a 0 (a + 1), segClass_add f 0 1 (a + 1), h, segClass_swap f 0 a]
  abel

/-- The class of a loop as the class of one period. -/
private lemma homologyClassHom_loopHomologyClass (γ : C(Circle, Y)) :
    EulerChain.homologyClassHom (loopHomologyClass γ) =
      segClass ⟨fun t => γ (Circle.exp (2 * π * t)), by fun_prop⟩ 0 1 := by
  refine (homologyClassHom_loopCycleClass (circlePath.map γ.continuous)).trans
    (pathClass_congr _ _ fun t => ?_)
  show γ (Circle.exp (2 * π * t)) = γ (Circle.exp (2 * π * ((1 - (t : ℝ)) * 0 + t * 1)))
  simp

end Segments

/-- The unit circle about the axis by its turns. -/
private def turn : C(ℝ, ↥axisCompl) :=
  ⟨fun θ => ⟨!₂[Real.cos (2 * π * θ), Real.sin (2 * π * θ), 0], fun h => by
      simp at h
      simpa [h.1, h.2] using Real.sin_sq_add_cos_sq (2 * π * θ)⟩,
    Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i <;> simp <;> fun_prop)) _⟩

/-- The two ends of a half turn. -/
private lemma turn_ends {s ε : ℝ} (hs : s = 1 ∨ s = -1) (hε : ε = 1 ∨ ε = -1) :
    (turn (s / 4) : E3) = !₂[0, s, 0] ∧ (turn (s / 4 - s * ε / 2) : E3) = !₂[0, -s, 0] := by
  have h1 : 2 * π * (s / 4) = s * (π / 2) := by ring
  have h2 : 2 * π * (s / 4 - s * ε / 2) = s * (π / 2) - s * ε * π := by ring
  constructor <;> (show (!₂[_, _, _] : E3) = _)
  · rw [h1]
    rcases hs with rfl | rfl <;> simp
  · rw [h2]
    rcases hs with rfl | rfl <;> rcases hε with rfl | rfl <;> simp [Real.cos_sub, Real.sin_sub]

/-- A half turn lies in the slit space on its side. -/
private lemma turn_mem_axisSlit {s ε : ℝ} (hs : s = 1 ∨ s = -1) (hε : ε = 1 ∨ ε = -1) (t : I) :
    (turn ((1 - (t : ℝ)) * (s / 4) + t * (s / 4 - s * ε / 2)) : E3) ∈ axisSlit ε := by
  set φ := π / 2 * (1 - 2 * (t : ℝ)) with hφ
  rcases t.2.1.eq_or_lt with h0 | h0
  · left
    rw [← h0, sub_zero, one_mul, zero_mul, add_zero, (turn_ends hs hε).1]
    rcases hs with rfl | rfl <;> simp
  rcases t.2.2.eq_or_lt with h1 | h1
  · left
    rw [h1, sub_self, zero_mul, one_mul, zero_add, (turn_ends hs hε).2]
    rcases hs with rfl | rfl <;> simp
  right
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo
    ⟨by rw [hφ]; nlinarith [Real.pi_pos], by rw [hφ]; nlinarith [Real.pi_pos]⟩
  rcases hs with rfl | rfl <;> rcases hε with rfl | rfl <;>
    simp only [turn, ContinuousMap.coe_mk, PiLp.toLp_apply, Matrix.cons_val_zero]
  · rw [show 2 * π * ((1 - (t : ℝ)) * (1 / 4) + t * (1 / 4 - 1 * 1 / 2)) = φ by rw [hφ]; ring]
    simpa using hc
  · rw [show 2 * π * ((1 - (t : ℝ)) * (1 / 4) + t * (1 / 4 - 1 * -1 / 2)) = π - φ by
      rw [hφ]; ring, Real.cos_pi_sub]
    simpa using hc
  · rw [show 2 * π * ((1 - (t : ℝ)) * (-1 / 4) + t * (-1 / 4 - -1 * 1 / 2)) = -φ by
      rw [hφ]; ring, Real.cos_neg]
    simpa using hc
  · rw [show 2 * π * ((1 - (t : ℝ)) * (-1 / 4) + t * (-1 / 4 - -1 * -1 / 2)) = -(π - φ) by
      rw [hφ]; ring, Real.cos_neg, Real.cos_pi_sub]
    simpa using hc

/-- Paths in one slit space with the same ends are homotopic off the axis. -/
private lemma homotopic_of_mem_axisSlit {ε : ℝ} (hε : ε ≠ 0) {a b : ↥axisCompl} (p q : Path a b)
    (hp : ∀ t, (p t : E3) ∈ axisSlit ε) (hq : ∀ t, (q t : E3) ∈ axisSlit ε) :
    p.Homotopic q := by
  have := simplyConnectedSpace_axisSlit hε
  let a' : ↥(axisSlit ε) := ⟨a, by simpa using hp 0⟩
  let b' : ↥(axisSlit ε) := ⟨b, by simpa using hp 1⟩
  let lift : ∀ r : Path a b, (∀ t, (r t : E3) ∈ axisSlit ε) → Path a' b' := fun r hr =>
    { toFun := fun t => ⟨r t, hr t⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (by simp [a'])
      target' := Subtype.ext (by simp [b']) }
  let j : C(↥(axisSlit ε), ↥axisCompl) :=
    ⟨fun x => ⟨x, axisSlit_subset_axisCompl ε x.2⟩, by fun_prop⟩
  obtain ⟨H⟩ := (SimplyConnectedSpace.paths_homotopic (lift p hp) (lift q hq)).map j
  exact ⟨H.cast (Path.ext rfl) (Path.ext rfl)⟩

private lemma side_ne_zero {s a b : ℝ} (ha : 0 < s * a) (hb : 0 < s * b) (t : I) :
    (1 - (t : ℝ)) * a + t * b ≠ 0 := fun h => by
  have h' : (1 - (t : ℝ)) * (s * a) + t * (s * b) = 0 := by linear_combination s * h
  nlinarith [mul_nonneg t.2.1 hb.le, mul_nonneg (sub_nonneg.2 t.2.2) ha.le]

/-- The segment from a point on one side of the plane `y = 0` to a point on the same side. -/
private def sidePath {s : ℝ} {A B : ↥axisCompl} (hA : 0 < s * (A : E3) 1)
    (hB : 0 < s * (B : E3) 1) : Path A B where
  toFun t := ⟨(1 - (t : ℝ)) • (A : E3) + (t : ℝ) • (B : E3),
    fun h => side_ne_zero hA hB t (by simpa using h.2)⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

private lemma sidePath_mem {s : ℝ} {A B : ↥axisCompl} (hA : 0 < s * (A : E3) 1)
    (hB : 0 < s * (B : E3) 1) (ε : ℝ) (t : I) : (sidePath hA hB t : E3) ∈ axisSlit ε := by
  left
  show ((1 - (t : ℝ)) • (A : E3) + (t : ℝ) • (B : E3)) 1 ≠ 0
  simpa using side_ne_zero hA hB t

private lemma turn_side {s : ℝ} (hs : s = 1 ∨ s = -1) : 0 < s * (turn (s / 4) : E3) 1 := by
  rw [(turn_ends hs (.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1)).1]
  rcases hs with rfl | rfl <;> simp

private lemma turn_side_neg {s ε : ℝ} (hs : s = 1 ∨ s = -1) (hε : ε = 1 ∨ ε = -1) :
    0 < -s * (turn (s / 4 - s * ε / 2) : E3) 1 := by
  rw [(turn_ends hs hε).2]
  rcases hs with rfl | rfl <;> simp

variable {Y : Type} [TopologicalSpace Y]

/-- A path in a slit space between points on opposite sides of the plane `y = 0` is a half turn
between the segments to its ends. -/
private lemma pathClass_axisSlit (ι : C(↥axisCompl, Y)) {s ε : ℝ} (hs : s = 1 ∨ s = -1)
    (hε : ε = 1 ∨ ε = -1) {A B : ↥axisCompl} (hA : 0 < s * (A : E3) 1)
    (hB : 0 < -s * (B : E3) 1) (q : Path A B) (hq : ∀ t, (q t : E3) ∈ axisSlit ε) :
    Hurewicz.pathClass (q.map ι.continuous) =
      Hurewicz.pathClass ((sidePath hA (turn_side hs)).map ι.continuous) +
        segClass (ι.comp turn) (s / 4) (s / 4 - s * ε / 2) +
        Hurewicz.pathClass ((sidePath (turn_side_neg hs hε) hB).map ι.continuous) := by
  let arc : Path (turn (s / 4)) (turn (s / 4 - s * ε / 2)) :=
    (seg (s / 4) (s / 4 - s * ε / 2)).map turn.continuous
  have h := homotopic_of_mem_axisSlit (ε := ε) (by rcases hε with rfl | rfl <;> norm_num) q
    (((sidePath hA (turn_side hs)).trans arc).trans (sidePath (turn_side_neg hs hε) hB)) hq
    fun t => by
      have hmem : (((sidePath hA (turn_side hs)).trans arc).trans
          (sidePath (turn_side_neg hs hε) hB)) t ∈ range (sidePath hA (turn_side hs)) ∪ range arc ∪
            range (sidePath (turn_side_neg hs hε) hB) := by
        rw [← Path.trans_range, ← Path.trans_range]
        exact mem_range_self t
      rcases hmem with (⟨u, hu⟩ | ⟨u, hu⟩) | ⟨u, hu⟩ <;> rw [← hu]
      · exact sidePath_mem _ _ _ _
      · exact turn_mem_axisSlit hs hε u
      · exact sidePath_mem _ _ _ _
  rw [Hurewicz.pathClass_homotopic (h.map ι), Path.map_trans, Path.map_trans,
    Hurewicz.pathClass_trans, Hurewicz.pathClass_trans]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (pathClass_congr _ _ fun _ => rfl)) rfl

/-- Two loops that agree outside an interval of parameters and run over it, in a copy of space
less its axis, from one side of the plane `y = 0` to the other, the first through the slit space
at `1`, the second through that at `-1`, differ by the circle round the axis. -/
theorem loopHomologyClass_crossing (ι : C(↥axisCompl, Y)) {γ γ' : C(Circle, Y)} {u v : ℝ}
    (huv : u < v) (hv : v < u + 1) {a a' : C(Icc u v, ↥axisCompl)}
    (ha : ∀ t : Icc u v, γ (Circle.exp (2 * π * t)) = ι (a t) ∧
      (a t : E3) ∈ axisSlit 1)
    (ha' : ∀ t : Icc u v, γ' (Circle.exp (2 * π * t)) = ι (a' t) ∧
      (a' t : E3) ∈ axisSlit (-1))
    (hu : a ⟨u, left_mem_Icc.2 huv.le⟩ = a' ⟨u, left_mem_Icc.2 huv.le⟩)
    (hv' : a ⟨v, right_mem_Icc.2 huv.le⟩ = a' ⟨v, right_mem_Icc.2 huv.le⟩)
    (hside : (a ⟨u, left_mem_Icc.2 huv.le⟩ : E3) 1 * (a ⟨v, right_mem_Icc.2 huv.le⟩ : E3) 1 < 0)
    (heq : ∀ t ∈ Icc v (u + 1), γ' (Circle.exp (2 * π * t)) = γ (Circle.exp (2 * π * t)))
    {μ : C(Circle, Y)}
    (hμ : ∀ t : ℝ, ∀ h, μ (Circle.exp (2 * π * t)) =
      ι ⟨!₂[Real.cos (2 * π * t), Real.sin (2 * π * t), 0], h⟩) :
    loopHomologyClass γ' = loopHomologyClass γ + loopHomologyClass μ ∨
      loopHomologyClass γ' = loopHomologyClass γ - loopHomologyClass μ := by
  set A := a ⟨u, left_mem_Icc.2 huv.le⟩
  set B := a ⟨v, right_mem_Icc.2 huv.le⟩
  let e : C(I, Icc u v) := ⟨fun t => ⟨(1 - (t : ℝ)) * u + t * v,
    by nlinarith [t.2.1, t.2.2], by nlinarith [t.2.1, t.2.2]⟩, by fun_prop⟩
  have he0 : e 0 = ⟨u, left_mem_Icc.2 huv.le⟩ := Subtype.ext (by simp [e])
  have he1 : e 1 = ⟨v, right_mem_Icc.2 huv.le⟩ := Subtype.ext (by simp [e])
  let q : Path A B := ⟨a.comp e, by simp [A, he0], by simp [B, he1]⟩
  let q' : Path A B := ⟨a'.comp e, by simp [A, he0, hu], by simp [B, he1, hv']⟩
  set f : C(ℝ, Y) := ⟨fun t => γ (Circle.exp (2 * π * t)), by fun_prop⟩ with hf
  set f' : C(ℝ, Y) := ⟨fun t => γ' (Circle.exp (2 * π * t)), by fun_prop⟩ with hf'
  set g : C(ℝ, Y) := ι.comp turn with hg
  have hper : ∀ (χ : C(Circle, Y)) (t : ℝ),
      χ (Circle.exp (2 * π * (t + 1))) = χ (Circle.exp (2 * π * t)) := fun χ t => by
    rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
  have hgp : ∀ t, g (t + 1) = g t := fun t => congrArg ι (Subtype.ext (by
    show (!₂[_, _, _] : E3) = !₂[_, _, _]
    rw [mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]))
  have hγ : EulerChain.homologyClassHom (loopHomologyClass γ) =
      Hurewicz.pathClass (q.map ι.continuous) + segClass f v (u + 1) := by
    rw [homologyClassHom_loopHomologyClass, ← segClass_turn _ (hper γ) u, segClass_add _ u v]
    exact congrArg (· + _) (pathClass_congr _ _ fun t => (ha (e t)).1)
  have hγ' : EulerChain.homologyClassHom (loopHomologyClass γ') =
      Hurewicz.pathClass (q'.map ι.continuous) + segClass f v (u + 1) := by
    rw [homologyClassHom_loopHomologyClass, ← segClass_turn _ (hper γ') u, segClass_add _ u v]
    refine congrArg₂ (· + ·) (pathClass_congr _ _ fun t => (ha' (e t)).1)
      (pathClass_congr _ _ fun t => heq _ ⟨?_, ?_⟩)
    all_goals
      show _ ≤ _
      simp only [seg, Path.coe_mk', ContinuousMap.coe_mk]
      nlinarith [t.2.1, t.2.2]
  have hm : EulerChain.homologyClassHom (loopHomologyClass μ) = segClass g 0 1 := by
    rw [homologyClassHom_loopHomologyClass]
    exact pathClass_congr _ _ fun t => hμ _ _
  obtain ⟨s, hs, hA, hB⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < s * (A : E3) 1 ∧
      0 < -s * (B : E3) 1 := by
    rcases lt_trichotomy ((A : E3) 1) 0 with h | h | h
    · exact ⟨-1, .inr rfl, by linarith, by nlinarith⟩
    · simp [A] at hside h; rw [h] at hside; simp at hside
    · exact ⟨1, .inl rfl, by linarith, by nlinarith⟩
  have h1 := pathClass_axisSlit ι hs (ε := 1) (.inl rfl) hA hB q fun t => (ha (e t)).2
  have h2 := pathClass_axisSlit ι hs (ε := -1) (.inr rfl) hA hB q' fun t => (ha' (e t)).2
  have hside' : Hurewicz.pathClass
      ((sidePath (turn_side_neg hs (.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1)) hB).map
        ι.continuous) =
      Hurewicz.pathClass
        ((sidePath (turn_side_neg hs (.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1)) hB).map
          ι.continuous) := pathClass_congr _ _ fun t => congrArg ι (Subtype.ext (by
    have : (turn (s / 4 - s * -1 / 2) : E3) = turn (s / 4 - s * 1 / 2) :=
      (turn_ends hs (.inr rfl)).2.trans (turn_ends hs (.inl rfl)).2.symm
    show (1 - (t : ℝ)) • (turn (s / 4 - s * -1 / 2) : E3) + _ = _
    rw [this]
    rfl))
  rcases hs with rfl | rfl
  · left
    refine EulerChain.homologyClassHom_injective ?_
    rw [map_add, hγ, hγ', hm, h1, h2, hside', ← segClass_turn g hgp (1 / 4 - 1 * 1 / 2),
      show (1 / 4 - 1 * 1 / 2 : ℝ) + 1 = 1 / 4 - 1 * -1 / 2 by norm_num,
      segClass_add g (1 / 4 - 1 * 1 / 2) (1 / 4), segClass_swap g (1 / 4) (1 / 4 - 1 * 1 / 2)]
    abel
  · right
    refine EulerChain.homologyClassHom_injective ?_
    rw [map_sub, hγ, hγ', hm, h1, h2, hside', ← segClass_turn g hgp (-1 / 4 - -1 * -1 / 2),
      show (-1 / 4 - -1 * -1 / 2 : ℝ) + 1 = -1 / 4 - -1 * 1 / 2 by norm_num,
      segClass_add g (-1 / 4 - -1 * -1 / 2) (-1 / 4),
      segClass_swap g (-1 / 4) (-1 / 4 - -1 * -1 / 2)]
    abel

end Canon

end
