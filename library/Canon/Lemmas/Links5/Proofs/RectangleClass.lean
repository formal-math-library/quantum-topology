/-
Classes of Whitney rectangles: the published ones and those of the proofs correspond.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleMultiplicity
import Canon.Lemmas.FloerAnalysis.TRI.RectangleRegularity
import Canon.Lemmas.Links5.WhitneyRectangle

/-!
# Classes of Whitney rectangles

A published class is a path component of the space of the rectangles of all positive heights; in the
proofs a class is a homotopy class at standard heights, to which all rectangles are carried by
changes of coordinates.  The two sets of classes correspond.
The vertices called `x`, `y`, `v`, `w` there are called `x`, `y`, `z`, `v` here, in this order.

## Main definitions

* `Links5.rectangleClassEquiv`: the correspondence of the classes.

## Main results

* `Links5.rectangleClassEquiv_mk`: the class of a rectangle goes to its class.
-/

open Complex Metric Set FloerAnalysis HeegaardFloer
open scoped unitInterval Real

noncomputable section

namespace Links5

/-- The hyperbolic tangent is continuous. -/
theorem continuous_tanh : Continuous Real.tanh := by
  rw [show Real.tanh = fun x => Real.sinh x / Real.cosh x from funext Real.tanh_eq_sinh_div_cosh]
  exact Real.continuous_sinh.div Real.continuous_cosh fun x => (Real.cosh_pos x).ne'

variable {X : Type*} [TopologicalSpace X] {Ta Tb Tc Td : Set X} {x y z v : X}

/-- The class, in the sense of the proofs, of a rectangle of positive height. -/
def classAt (p : Published5.WhitneyRectangle Ta Tb Tc Td x y z v) :
    FloerAnalysis.RectangleClass Ta Tb Tc Td x y z v :=
  rectangleClassAt (tanh_heights p.2.1) p.1.2 (isWhitneyRectangle_iff.1 p.2).2

/-- Rectangles joined by a path of rectangles have one class. -/
theorem classAt_eq_of_joined {p p' : Published5.WhitneyRectangle Ta Tb Tc Td x y z v}
    (h : Joined p p') : classAt p = classAt p' := by
  obtain ⟨γ⟩ := h
  have hc : Continuous fun a : I × closedBall (0 : ℂ) 1 => (γ a.1).1.2 a.2 :=
    (continuous_eval.comp (((continuous_snd.comp (continuous_subtype_val.comp
      (γ.continuous.comp continuous_fst)))).prodMk continuous_snd))
  have hM : Continuous fun s : I => Real.tanh (π * (γ s).1.1) :=
    continuous_tanh.comp (continuous_const.mul (continuous_fst.comp
      (continuous_subtype_val.comp γ.continuous)))
  have key := rectangleClassAt_eq_of_family (.const I 0) ⟨_, hM⟩ (fun s => tanh_heights (γ s).2.1)
    ⟨_, hc⟩ (fun s => (isWhitneyRectangle_iff.1 (γ s).2).2)
  have h0 : ∀ (s : I) (q : Published5.WhitneyRectangle Ta Tb Tc Td x y z v), γ s = q →
      rectangleClassAt (tanh_heights (γ s).2.1) (⟨fun ζ => (γ s).1.2 ζ, (γ s).1.2.continuous⟩)
        (isWhitneyRectangle_iff.1 (γ s).2).2 = classAt q := by
    rintro s _ rfl
    rfl
  exact (h0 0 p γ.source).symm.trans (key.trans (h0 1 p' γ.target))

/-- A path of rectangles from a continuous family of heights and maps. -/
theorem joined_of_family {p p' : Published5.WhitneyRectangle Ta Tb Tc Td x y z v} (H : C(I, ℝ))
    (F : C(I × closedBall (0 : ℂ) 1, X)) (hH : ∀ s, 0 < H s)
    (hF : ∀ s, BoundaryIn (rectangleBoundary 0 (Real.tanh (π * H s)) Ta Tb Tc Td x y z v)
      ⟨fun ζ => F (s, ζ), by fun_prop⟩)
    (h0 : H 0 = p.1.1) (h1 : H 1 = p'.1.1) (hF0 : ∀ ζ, F (0, ζ) = p.1.2 ζ)
    (hF1 : ∀ ζ, F (1, ζ) = p'.1.2 ζ) : Joined p p' :=
  ⟨{ toFun := fun s => ⟨(H s, F.curry s), isWhitneyRectangle_iff.2 ⟨hH s, hF s⟩⟩
     continuous_toFun := Continuous.subtype_mk (H.continuous.prodMk F.curry.continuous) _
     source' := Subtype.ext (Prod.ext h0 (ContinuousMap.ext hF0))
     target' := Subtype.ext (Prod.ext h1 (ContinuousMap.ext hF1)) }⟩

/-- A rectangle read through two changes of coordinates between the same heights. -/
theorem joined_of_isRectangleMap {h h' : ℝ} (hh' : 0 < h')
    {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h)) Ta Tb Tc Td x y z v) u)
    {q q' : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)}
    (hq : IsRectangleMap 0 (Real.tanh (π * h')) 0 (Real.tanh (π * h)) q)
    (hq' : IsRectangleMap 0 (Real.tanh (π * h')) 0 (Real.tanh (π * h)) q') :
    Joined (⟨(h', u.comp q), isWhitneyRectangle_iff.2 ⟨hh', hq.boundaryIn_comp hu⟩⟩ :
        Published5.WhitneyRectangle Ta Tb Tc Td x y z v)
      ⟨(h', u.comp q'), isWhitneyRectangle_iff.2 ⟨hh', hq'.boundaryIn_comp hu⟩⟩ := by
  obtain ⟨F, h0, h1, hF⟩ := hq.exists_interpolation hq'
  refine joined_of_family (.const I h') (u.comp F) (fun _ => hh') (fun s => ?_) rfl rfl
    (fun ζ => congrArg u (h0 ζ)) fun ζ => congrArg u (h1 ζ)
  have hs := hF s
  rw [show (1 - (s : ℝ)) * 0 + s * 0 = 0 by ring,
    show (1 - (s : ℝ)) * Real.tanh (π * h) + s * Real.tanh (π * h) = Real.tanh (π * h) by ring]
    at hs
  exact hs.boundaryIn_comp hu

/-- **A rectangle read through a change of coordinates** is joined to it. -/
theorem joined_comp {h h' : ℝ} (hh : 0 < h) (hh' : 0 < h') {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h)) Ta Tb Tc Td x y z v) u)
    {q : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)}
    (hq : IsRectangleMap 0 (Real.tanh (π * h')) 0 (Real.tanh (π * h)) q) :
    Joined (⟨(h', u.comp q), isWhitneyRectangle_iff.2 ⟨hh', hq.boundaryIn_comp hu⟩⟩ :
        Published5.WhitneyRectangle Ta Tb Tc Td x y z v)
      ⟨(h, u), isWhitneyRectangle_iff.2 ⟨hh, hu⟩⟩ := by
  set H : C(I, ℝ) := ⟨fun s => (1 - (s : ℝ)) * h' + s * h, by fun_prop⟩ with hH
  have hpos : ∀ s, 0 < H s := fun s => by
    show 0 < (1 - (s : ℝ)) * h' + s * h
    rcases s.2.1.eq_or_lt with e | e
    · rw [← e]; linarith
    · have := mul_pos e hh
      have := mul_nonneg (sub_nonneg.2 s.2.2) hh'.le
      linarith
  set M : C(I, ℝ) := ⟨fun s => Real.tanh (π * H s), continuous_tanh.comp (by fun_prop)⟩
  obtain ⟨F, hF⟩ := exists_rectangleMapFamily (.const I 0) M (.const I 0)
    (.const I (Real.tanh (π * h))) (fun s => tanh_heights (hpos s)) fun _ => tanh_heights hh
  have e0 : H 0 = h' := by simp [hH]
  have e1 : H 1 = h := by simp [hH]
  have hF0 : IsRectangleMap 0 (Real.tanh (π * h')) 0 (Real.tanh (π * h))
      ⟨fun ζ => F (0, ζ), by fun_prop⟩ := by
    have := hF 0
    rwa [show M 0 = Real.tanh (π * h') from congrArg (fun t => Real.tanh (π * t)) e0] at this
  have hF1 : IsRectangleMap 0 (Real.tanh (π * h)) 0 (Real.tanh (π * h))
      ⟨fun ζ => F (1, ζ), by fun_prop⟩ := by
    have := hF 1
    rwa [show M 1 = Real.tanh (π * h) from congrArg (fun t => Real.tanh (π * t)) e1] at this
  have hid : IsRectangleMap 0 (Real.tanh (π * h)) 0 (Real.tanh (π * h))
      (ContinuousMap.id (closedBall (0 : ℂ) 1)) :=
    ⟨keepsSides_id, (tanh_heights hh).2.1.le, fun _ _ _ h => h, fun _ _ _ h h' => ⟨h, h'⟩,
      fun _ _ _ h => h⟩
  refine (joined_of_isRectangleMap hh' hu hq hF0).trans (Joined.trans ?_
    (joined_of_isRectangleMap hh hu hF1 hid))
  exact joined_of_family H (u.comp F) hpos (fun s => (hF s).boundaryIn_comp hu) e0 e1
    (fun _ => rfl) fun _ => rfl

/-- **Rectangles of one class are joined.** -/
theorem joined_of_classAt_eq {p p' : Published5.WhitneyRectangle Ta Tb Tc Td x y z v}
    (h : classAt p = classAt p') : Joined p p' := by
  obtain ⟨⟨t, u⟩, hu⟩ := p
  obtain ⟨⟨t', u'⟩, hu'⟩ := p'
  obtain ⟨ht, hu₁⟩ := isWhitneyRectangle_iff.1 hu
  obtain ⟨ht', hu₁'⟩ := isWhitneyRectangle_iff.1 hu'
  obtain ⟨q, hq⟩ := exists_isRectangleMap standardHeights (tanh_heights ht)
  obtain ⟨q', hq'⟩ := exists_isRectangleMap standardHeights (tanh_heights ht')
  obtain ⟨r, hr⟩ := exists_isRectangleMap (tanh_heights one_pos) standardHeights
  have h' : (Quot.mk _ ⟨u.comp q, hq.boundaryIn_comp hu₁⟩ :
      FloerAnalysis.RectangleClass Ta Tb Tc Td x y z v) =
        Quot.mk _ ⟨u'.comp q', hq'.boundaryIn_comp hu₁'⟩ :=
    (rectangleClassAt_eq (tanh_heights ht) hu₁ hq).symm.trans
      (h.trans (rectangleClassAt_eq (tanh_heights ht') hu₁' hq'))
  have heq : Equivalence fun a b : {f : C(closedBall (0 : ℂ) 1, X) //
      BoundaryIn (rectangleBoundary (-1 / 2) (1 / 2) Ta Tb Tc Td x y z v) f} =>
        ContinuousMap.HomotopicWith a.1 b.1
          (BoundaryIn (rectangleBoundary (-1 / 2) (1 / 2) Ta Tb Tc Td x y z v)) :=
    ⟨fun a => ContinuousMap.HomotopicWith.refl _ a.2, fun h => h.symm, fun h h' => h.trans h'⟩
  obtain ⟨G⟩ := heq.eqvGen_iff.1 (Quot.eqvGen_exact h')
  refine (joined_comp ht one_pos hu₁ (hq.comp hr)).symm.trans (Joined.trans ?_
    (joined_comp ht' one_pos hu₁' (hq'.comp hr)))
  refine joined_of_family (.const I 1) ⟨fun a => G (a.1, r a.2), by fun_prop⟩ (fun _ => one_pos)
    (fun s => hr.boundaryIn_comp (G.prop' s)) rfl rfl (fun ζ => G.apply_zero _)
    fun ζ => G.apply_one _

/-- **The classes correspond**: a published class goes to the class of its rectangles. -/
def rectangleClassEquiv (Ta Tb Tc Td : Set X) (x y z v : X) :
    Published5.RectangleClass Ta Tb Tc Td x y z v ≃
      FloerAnalysis.RectangleClass Ta Tb Tc Td x y z v :=
  Equiv.ofBijective (Quotient.lift classAt fun _ _ => classAt_eq_of_joined) <| by
    refine ⟨fun φ φ' => ?_, fun R => ?_⟩
    · induction φ using Quotient.inductionOn
      induction φ' using Quotient.inductionOn
      exact fun h => Quotient.sound (joined_of_classAt_eq h)
    · obtain ⟨u, hu, rfl⟩ := exists_rectangleClassAt_eq (tanh_heights one_pos) R
      exact ⟨Quotient.mk _ ⟨(1, u), isWhitneyRectangle_iff.2 ⟨one_pos, hu⟩⟩, rfl⟩

/-- The class of a rectangle goes to its class. -/
theorem rectangleClassEquiv_mk {h : ℝ} {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : Published5.IsWhitneyRectangle h Ta Tb Tc Td x y z v u) :
    rectangleClassEquiv Ta Tb Tc Td x y z v (Quotient.mk _ ⟨(h, u), hu⟩) =
      rectangleClassAt (tanh_heights hu.1) u (isWhitneyRectangle_iff.1 hu).2 :=
  rfl

end Links5
