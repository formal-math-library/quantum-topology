/-
The longitude loop of a string of two strings twisted around each other: its turns around the
other string, and around its own string for the parallel that is the string moved towards the
front.
-/
import Canon.Tangle.Longitude
import Canon.Lemmas.Tangle.LongitudeWinding

/-!
# The longitude loop of a twisted string

When the two strings of `TangleB.twoHelix` make a whole number of turns, the longitude loop of
any parallel of a string turns around the other string as often as the string does. The loop of
the string moved towards the front does not turn around its own string: this parallel has
framing zero.
-/

open Set unitInterval

namespace TangleB

variable {h : ℝ} {hh : 0 < h} {a : ℝ} {ha : Real.sin a = 0} {p : Fin 2 → ℝ} {i j : Fin 2}
  {d : ℝ} {c : C(I, ℝ × ℝ × ℝ)}

/-- Along a path in the complement of `TangleB.twoHelix`, the horizontal position relative to the
point of the `i`-th string at the same height has a continuous logarithm; it changes along the
path as the logarithm of `TangleB.helixPhase` does. -/
theorem exists_log_twoHelix (h : ℝ) (hh : 0 < h) (a : ℝ) (ha : Real.sin a = 0) (i : Fin 2)
    {x y : (twoHelix h hh a ha).complement} (γ : Path x y) :
    ∃ ℓ : I → ℂ, Continuous ℓ ∧
      (∀ t, Complex.exp (ℓ t) =
        (((γ t : ℝ × ℝ × ℝ).1 -
            ((twoHelix h hh a ha).arc i (1 - (γ t : ℝ × ℝ × ℝ).2.2 / h)).1 : ℝ) : ℂ) +
          (((γ t : ℝ × ℝ × ℝ).2.1 -
            ((twoHelix h hh a ha).arc i (1 - (γ t : ℝ × ℝ × ℝ).2.2 / h)).2.1 : ℝ) : ℂ) *
              Complex.I) ∧
      ℓ 1 - ℓ 0 = Complex.pathLogChange (fun q : (twoHelix h hh a ha).complement =>
        helixPhase (1 / 2) (twoHelixRadius i) (twoHelix h hh a ha).height a q) γ := by
  obtain ⟨ℓ, hℓ, hexp⟩ := Complex.exists_continuous_log_of_ne_zero
    (γ := fun t => helixPhase (1 / 2) (twoHelixRadius i) h a (γ t))
    ((continuous_helixPhase _ _ _ _).comp (continuous_subtype_val.comp γ.continuous))
    fun t => helixPhase_ne_zero_of_mem_complement _ i (twoHelix_arc_eq h hh a ha i) (γ t).2
  refine ⟨ℓ, hℓ, fun t => ?_, (Complex.logChange_eq hℓ hexp).symm⟩
  rw [hexp]
  simp only [helixPhase, twoHelix_arc]
  push_cast
  ring

/-- In `TangleB.twoHelix` with a whole number of turns, along the loop of any parallel of one
string the horizontal position relative to the other string turns through the angle `a` of the
twist. -/
theorem pathLogChange_longitudeLoop_twoHelix (hcos : Real.cos a = 1)
    (hL : (twoHelix h hh a ha).IsStringLink p) (hij : i ≠ j)
    (hc : (twoHelix h hh a ha).IsParallel p j d c) :
    Complex.pathLogChange (fun q : (twoHelix h hh a ha).complement =>
        helixPhase (1 / 2) (twoHelixRadius i) (twoHelix h hh a ha).height a q)
      (hL.longitudeLoop hc) = (a : ℂ) * Complex.I := by
  have hp := hL.add_eq_of_arc_eq (twoHelix_arc_eq h hh a ha i)
  rw [hL.pathLogChange_longitudeLoop_eq hc (continuous_helixPhase _ _ _ _)
    (fun _ hq => helixPhase_ne_zero_of_mem_complement _ i (twoHelix_arc_eq h hh a ha i) hq) i
    (fun q hq => by rw [helixPhase_top (twoHelix h hh a ha).height_pos.ne' q hq, hp])
    (fun q hq => by rw [helixPhase_bottom (twoHelix h hh a ha).height ha hcos q hq, hp])
    (fun q hq => re_I_mul_helixPhase_pos (by rw [abs_twoHelixRadius]; norm_num) hq)
    (fun t => helixPhase_twoHelix_arc_ne_zero h hh a ha hij t),
    logChange_helixPhase_twoHelix_arc h hh a ha hij]

/-- In `TangleB.twoHelix` with a whole number of turns, along the loop of a string moved towards
the front the horizontal position relative to the string itself does not turn: the moved string
is the parallel of framing zero. -/
theorem pathLogChange_longitudeLoop_twoHelix_self (hcos : Real.cos a = 1)
    (hL : (twoHelix h hh a ha).IsStringLink p)
    (hc : (twoHelix h hh a ha).IsParallel p j d c)
    (hcd : ∀ t : I, c t = (1 / 2 + twoHelixRadius j * Real.cos (a * t),
      twoHelixRadius j * Real.sin (a * t) - d, h * (1 - t))) :
    Complex.pathLogChange (fun q : (twoHelix h hh a ha).complement =>
        helixPhase (1 / 2) (twoHelixRadius j) (twoHelix h hh a ha).height a q)
      (hL.longitudeLoop hc) = 0 := by
  have hp := hL.add_eq_of_arc_eq (twoHelix_arc_eq h hh a ha j)
  have hd := hc.1
  rw [hL.pathLogChange_longitudeLoop hc (continuous_helixPhase _ _ _ _)
    (fun _ hq => helixPhase_ne_zero_of_mem_complement _ j (twoHelix_arc_eq h hh a ha j) hq)]
  have hmid : (fun t : I => helixPhase (1 / 2) (twoHelixRadius j) (twoHelix h hh a ha).height a
      (c t)) = fun _ => -(d : ℂ) * Complex.I := by
    funext t
    have e : 1 - h * (1 - (t : ℝ)) / h = t := by
      field_simp
      ring
    rw [hcd t]
    simp only [helixPhase, twoHelix_height, e]
    push_cast
    ring
  rw [hmid, Complex.logChange_const (by
    simp only [neg_mul, ne_eq, neg_eq_zero, mul_eq_zero, Complex.ofReal_eq_zero, Complex.I_ne_zero,
      or_false]
    exact hd.ne'), zero_add]
  exact logChange_longitude_sides (continuous_helixPhase _ _ _ _)
    (fun q hq => by rw [helixPhase_top (twoHelix h hh a ha).height_pos.ne' q hq, hp])
    (fun q hq => by rw [helixPhase_bottom (twoHelix h hh a ha).height ha hcos q hq, hp])
    (fun q hq => re_I_mul_helixPhase_pos (by rw [abs_twoHelixRadius]; norm_num) hq) hd

end TangleB
