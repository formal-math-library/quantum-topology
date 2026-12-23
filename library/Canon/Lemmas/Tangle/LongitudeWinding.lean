import Canon.Tangle.Longitude
import Canon.Lemmas.Tangle.ComplementWinding

/-!
# Winding numbers of the meridians and longitudes of a string link

The homomorphisms of `Canon.Lemmas.Tangle.ComplementWinding`, which count the turns of a loop
around a string, are computed here on the meridians and on the longitudes of a string link: a
meridian turns once, in the negative sense, around its own string and not around another one,
and the loop of any parallel of a string turns around another string as often as the string
itself does.  For the twist `TangleB.twoHelix` and for vertical strings this gives the exponent
sums of the words that represent the longitudes.
-/

open Set
open scoped Real

namespace TangleB

open unitInterval

variable {n : ℕ} {p : Fin n → ℝ} {L : TangleB n 0}

namespace IsStringLink

/-- The change of the logarithm along the meridian loop is the sum of the changes along the
five segments of a rectangle in the top face. -/
theorem pathLogChange_meridianLoop (hL : L.IsStringLink p) {φ : ℝ × ℝ × ℝ → ℂ}
    (hφ : Continuous φ) (h0 : ∀ q ∈ L.complement, φ q ≠ 0) (l : Fin n) :
    Complex.pathLogChange (fun q : L.complement => φ q) (hL.meridianLoop l) =
      rectLogChange φ L.height (L.width / 2) (p l - gap p l) (p l + gap p l) := by
  have hφ' : Continuous fun q : L.complement => φ q := hφ.comp continuous_subtype_val
  have h0' : ∀ q : L.complement, φ q ≠ 0 := fun q => h0 q q.2
  unfold meridianLoop
  exact Complex.pathLogChange_trans₅ hφ' h0' _ _ _ _ _

/-- The change of the logarithm along the meridian loop of the `l`-th string, for a function
that on the top face is the horizontal position relative to the initial point of the `i`-th
string: one clockwise turn for `l = i`, and no turn otherwise. -/
theorem logChange_meridianLoop (hL : L.IsStringLink p) {φ : ℝ × ℝ × ℝ → ℂ} (hφ : Continuous φ)
    (h0 : ∀ q ∈ L.complement, φ q ≠ 0) (i : Fin n)
    (htop : ∀ q : ℝ × ℝ × ℝ, q.2.2 = L.height → φ q = planePhase (p i) q) (l : Fin n) :
    Complex.pathLogChange (fun q : L.complement => φ q) (hL.meridianLoop l) =
      if l = i then -(2 * π * Complex.I) else 0 := by
  have hg := gap_pos hL.point_injective hL.point_mem l
  rw [hL.pathLogChange_meridianLoop hφ h0 l]
  by_cases hli : l = i
  · subst hli
    rw [if_pos rfl]
    exact rectLogChange_of_lt_of_lt htop (by linarith) (by linarith)
  · rw [if_neg hli]
    have hgl := gap_le p l (x := p i) (Or.inr (Or.inr ⟨i, fun h => hli h.symm, rfl⟩))
    rcases lt_or_gt_of_ne (fun h : p i = p l => hli (hL.point_injective h).symm) with hlt | hgt
    · rw [abs_of_neg (by linarith)] at hgl
      exact rectLogChange_of_lt htop (by linarith) (by linarith)
    · rw [abs_of_pos (by linarith)] at hgl
      exact rectLogChange_of_gt htop (by linarith) (by linarith)

/-- The value of `TangleB.phaseHom` on the meridian of the `l`-th string, for a function that on
the top face is the horizontal position relative to the initial point of the `i`-th string. -/
theorem phaseHom_meridianHom_of (hL : L.IsStringLink p) {φ : ℝ × ℝ × ℝ → ℂ} (hφ : Continuous φ)
    (h0 : ∀ q ∈ L.complement, φ q ≠ 0) (i : Fin n)
    (htop : ∀ q : ℝ × ℝ × ℝ, q.2.2 = L.height → φ q = planePhase (p i) q) (l : Fin n) :
    L.phaseHom φ hφ h0 (hL.meridianHom (FreeGroup.of l)) =
      Multiplicative.ofAdd (if l = i then -(2 * π * Complex.I) else 0) := by
  rw [meridianHom, FreeGroup.lift_apply_of, phaseHom_op_mk,
    hL.logChange_meridianLoop hφ h0 i htop l]

/-- The value of `TangleB.phaseHom` on the image of a word in the meridians, for a function that
on the top face is the horizontal position relative to the initial point of the `i`-th string:
`-2 π i` times the exponent sum of `x_i` in the word. -/
theorem phaseHom_meridianHom (hL : L.IsStringLink p) {φ : ℝ × ℝ × ℝ → ℂ} (hφ : Continuous φ)
    (h0 : ∀ q ∈ L.complement, φ q ≠ 0) (i : Fin n)
    (htop : ∀ q : ℝ × ℝ × ℝ, q.2.2 = L.height → φ q = planePhase (p i) q)
    (w : FreeGroup (Fin n)) :
    L.phaseHom φ hφ h0 (hL.meridianHom w) =
      Multiplicative.ofAdd (-(2 * π * Complex.I) * ((Multiplicative.toAdd
        (FreeGroup.lift (fun l => Multiplicative.ofAdd (if l = i then (1 : ℤ) else 0)) w) : ℤ) :
          ℂ)) := by
  have key : (L.phaseHom φ hφ h0).comp hL.meridianHom =
      (AddMonoidHom.toMultiplicative
        ((AddMonoidHom.mulLeft (-(2 * π * Complex.I))).comp (Int.castAddHom ℂ))).comp
        (FreeGroup.lift fun l => Multiplicative.ofAdd (if l = i then (1 : ℤ) else 0)) := by
    ext l
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, FreeGroup.lift_apply_of,
      hL.phaseHom_meridianHom_of hφ h0 i htop l]
    by_cases hli : l = i
    · simp [hli]
    · simp [hli]
  exact DFunLike.congr_fun key w

variable {i j : Fin n} {c r a d : ℝ} {c' : C(I, ℝ × ℝ × ℝ)}

/-- The change of the logarithm along the loop of a parallel is the sum of the changes along
its four pieces. -/
theorem pathLogChange_longitudeLoop (hL : L.IsStringLink p) (hc : L.IsParallel p j d c')
    {φ : ℝ × ℝ × ℝ → ℂ} (hφ : Continuous φ) (h0 : ∀ q ∈ L.complement, φ q ≠ 0) :
    Complex.pathLogChange (fun q : L.complement => φ q) (hL.longitudeLoop hc) =
      Complex.logChange (fun s : I =>
          φ (segPoint (L.width / 2, -1, L.height) (p j, -d, L.height) s)) +
      (Complex.logChange (fun t : I => φ (c' t)) +
      (Complex.logChange (fun s : I => φ (segPoint (p j, -d, 0) (L.width / 2, -1, 0) s)) +
      Complex.logChange fun s : I =>
          φ (segPoint (L.width / 2, -1, 0) (L.width / 2, -1, L.height) s))) := by
  have hφ' : Continuous fun q : L.complement => φ q := hφ.comp continuous_subtype_val
  have h0' : ∀ q : L.complement, φ q ≠ 0 := fun q => h0 q q.2
  unfold longitudeLoop
  exact Complex.pathLogChange_trans₄ hφ' h0' _ _ _ _

/-- For a function `φ` that on the top and on the bottom face is the horizontal position
relative to the end points of the `i`-th string, and that on the front face takes values in the
lower half plane, the change of the logarithm along the loop of any parallel of the `j`-th
string is the change along the string itself. -/
theorem pathLogChange_longitudeLoop_eq (hL : L.IsStringLink p) (hc : L.IsParallel p j d c')
    {φ : ℝ × ℝ × ℝ → ℂ} (hφ : Continuous φ) (h0 : ∀ q ∈ L.complement, φ q ≠ 0) (i : Fin n)
    (htop : ∀ q : ℝ × ℝ × ℝ, q.2.2 = L.height → φ q = planePhase (p i) q)
    (hbot : ∀ q : ℝ × ℝ × ℝ, q.2.2 = 0 → φ q = planePhase (p i) q)
    (hfront : ∀ q : ℝ × ℝ × ℝ, q.2.1 = -1 → 0 < (Complex.I * φ q).re)
    (hj : ∀ t : I, φ (L.arc j t) ≠ 0) :
    Complex.pathLogChange (fun q : L.complement => φ q) (hL.longitudeLoop hc) =
      Complex.logChange fun t : I => φ (L.arc j t) := by
  rw [hL.pathLogChange_longitudeLoop hc hφ h0]
  obtain ⟨hd, -, K, hK0, hK1, hKs, hKc⟩ := hc
  have e : (fun t : I => φ (c' t)) = fun t : I => φ (K (1, t)) := by
    funext t
    rw [hK1]
  rw [e]
  exact logChange_longitude_pieces hφ h0 htop hbot hfront hj hd K hK0 hKs hKc

/-- A string of a string link that is a helix strand starts over its end point. -/
theorem add_eq_of_arc_eq (hL : L.IsStringLink p) (hi : L.arc i = helixStrand c r L.height a) :
    c + r = p i := by
  have h := (hL.2 i).1
  rw [hi, helixStrand_zero] at h
  exact congrArg Prod.fst h

/-- The meridian of a string turns once, clockwise, around that string and not at all around
another string. -/
theorem helixHom_meridianHom_of (hL : L.IsStringLink p)
    (hi : L.arc i = helixStrand c r L.height a) (l : Fin n) :
    L.helixHom i hi (hL.meridianHom (FreeGroup.of l)) =
      Multiplicative.ofAdd (if l = i then -(2 * π * Complex.I) else 0) :=
  hL.phaseHom_meridianHom_of _ _ i
    (fun q hq => by rw [helixPhase_top L.height_pos.ne' q hq, hL.add_eq_of_arc_eq hi]) l

/-- The image of a word in the meridians turns around the `i`-th string `-1` times the exponent
sum of `x_i` in the word. -/
theorem helixHom_meridianHom (hL : L.IsStringLink p)
    (hi : L.arc i = helixStrand c r L.height a) (w : FreeGroup (Fin n)) :
    L.helixHom i hi (hL.meridianHom w) =
      Multiplicative.ofAdd (-(2 * π * Complex.I) * ((Multiplicative.toAdd
        (FreeGroup.lift (fun l => Multiplicative.ofAdd (if l = i then (1 : ℤ) else 0)) w) : ℤ) :
          ℂ)) :=
  hL.phaseHom_meridianHom _ _ i
    (fun q hq => by rw [helixPhase_top L.height_pos.ne' q hq, hL.add_eq_of_arc_eq hi]) w

/-- The loop of any parallel of the `j`-th string turns around the `i`-th string, a helix
strand of radius less than `1` that makes a whole number of turns, as often as the `j`-th
string itself does. -/
theorem helixHom_longitudeLoop (hL : L.IsStringLink p)
    (hi : L.arc i = helixStrand c r L.height a) (hsin : Real.sin a = 0) (hcos : Real.cos a = 1)
    (hr : |r| < 1) (hj : ∀ t : I, helixPhase c r L.height a (L.arc j t) ≠ 0)
    (hc : L.IsParallel p j d c') :
    L.helixHom i hi (MulOpposite.op (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (hL.longitudeLoop hc)))) =
      Multiplicative.ofAdd
        (Complex.logChange fun t : I => helixPhase c r L.height a (L.arc j t)) := by
  have hp := hL.add_eq_of_arc_eq hi
  rw [helixHom_op_mk]
  exact congrArg _ (hL.pathLogChange_longitudeLoop_eq hc (continuous_helixPhase _ _ _ _)
    (fun _ hq => helixPhase_ne_zero_of_mem_complement L i hi hq) i
    (fun q hq => by rw [helixPhase_top L.height_pos.ne' q hq, hp])
    (fun q hq => by rw [helixPhase_bottom L.height hsin hcos q hq, hp])
    (fun q hq => re_I_mul_helixPhase_pos hr hq) hj)

/-- For `k ≥ 1`, a word that represents a longitude of the `j`-th string modulo the
`(k + 1)`-st term of the lower central series has the same number of turns around the `i`-th
string as the loop of some parallel of the `j`-th string. -/
theorem exists_helixHom_longitudeLoop_eq (hL : L.IsStringLink p)
    (hi : L.arc i = helixStrand c r L.height a) {k : ℕ} (hk : 1 ≤ k) {w : FreeGroup (Fin n)}
    (hw : hL.IsZeroFramedLongitudeWord k j w) :
    ∃ (d : ℝ) (c' : C(I, ℝ × ℝ × ℝ)) (hc : L.IsParallel p j d c'),
      L.helixHom i hi (MulOpposite.op (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (hL.longitudeLoop hc)))) =
      L.helixHom i hi (hL.meridianHom w) := by
  obtain ⟨-, d, c', hc, hmem⟩ := hw
  refine ⟨d, c', hc, ?_⟩
  have h1 := Subgroup.lowerCentralSeries_antitone _ hk hmem
  rw [Subgroup.top_lowerCentralSeries_one] at h1
  have h2 := Abelianization.commutator_subset_ker (L.helixHom i hi) h1
  rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at h2
  exact h2.symm

end IsStringLink

/-! ### Two strings twisted around each other -/

section TwoHelix

variable {h : ℝ} {hh : 0 < h} {a : ℝ} {ha : Real.sin a = 0} {p : Fin 2 → ℝ} {i j : Fin 2}
  {d : ℝ} {c : C(I, ℝ × ℝ × ℝ)}

/-- In `TangleB.twoHelix` with a whole number of turns, the loop of any parallel of one string
turns around the other string through the angle `a` of the twist. -/
theorem twoHelix_helixHom_longitudeLoop (hcos : Real.cos a = 1)
    (hL : (twoHelix h hh a ha).IsStringLink p) (hij : i ≠ j)
    (hc : (twoHelix h hh a ha).IsParallel p j d c) :
    (twoHelix h hh a ha).helixHom i (twoHelix_arc_eq h hh a ha i)
        (MulOpposite.op (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (hL.longitudeLoop hc)))) =
      Multiplicative.ofAdd ((a : ℂ) * Complex.I) := by
  rw [hL.helixHom_longitudeLoop (twoHelix_arc_eq h hh a ha i) ha hcos
    (by rw [abs_twoHelixRadius]; norm_num)
    (fun t => helixPhase_twoHelix_arc_ne_zero h hh a ha hij t) hc,
    logChange_helixPhase_twoHelix_arc h hh a ha hij]

/-- In the full twist `TangleB.twoHelix` with `m` turns, a word in the meridians that represents
a longitude of one string modulo the `(k + 1)`-st term of the lower central series, `k ≥ 1`, has
exponent sum `-m` in the meridian of the other string. -/
theorem twoHelix_lift_of_isZeroFramedLongitudeWord {m : ℤ} (ham : a = m * (2 * π))
    (hL : (twoHelix h hh a ha).IsStringLink p) (hij : i ≠ j) {k : ℕ} (hk : 1 ≤ k)
    {w : FreeGroup (Fin 2)} (hw : hL.IsZeroFramedLongitudeWord k j w) :
    FreeGroup.lift (fun l => Multiplicative.ofAdd (if l = i then (1 : ℤ) else 0)) w =
      Multiplicative.ofAdd (-m) := by
  have hcos : Real.cos a = 1 := by rw [ham, Real.cos_int_mul_two_pi]
  obtain ⟨d, c, hc, heq⟩ :=
    hL.exists_helixHom_longitudeLoop_eq (twoHelix_arc_eq h hh a ha i) hk hw
  rw [twoHelix_helixHom_longitudeLoop hcos hL hij hc, hL.helixHom_meridianHom] at heq
  have h1 := Multiplicative.ofAdd.injective heq
  rw [ham] at h1
  have h2 : ((Multiplicative.toAdd (FreeGroup.lift
      (fun l => Multiplicative.ofAdd (if l = i then (1 : ℤ) else 0)) w) : ℤ) : ℂ) =
      ((-m : ℤ) : ℂ) := by
    have h3 : (2 * π * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
    apply mul_left_cancel₀ h3
    push_cast at h1 ⊢
    linear_combination h1
  exact Multiplicative.toAdd.injective (by exact_mod_cast h2)

end TwoHelix

/-! ### Vertical strings -/

section Vertical

variable {h : ℝ} {hh : 0 < h} {p : Fin n → ℝ} {hp : Function.Injective p}
  {hpw : ∀ i, p i ∈ Ioo (0 : ℝ) 1} {p' : Fin n → ℝ} {i j : Fin n} {d : ℝ}
  {c : C(I, ℝ × ℝ × ℝ)}

/-- In the string link of vertical strings, the loop of any parallel of one string does not
turn around another string. -/
theorem verticalStrands_helixHom_longitudeLoop
    (hL : (verticalStrands 1 h one_pos hh p hp hpw).IsStringLink p') (hij : i ≠ j)
    (hc : (verticalStrands 1 h one_pos hh p hp hpw).IsParallel p' j d c) :
    (verticalStrands 1 h one_pos hh p hp hpw).helixHom i
        (verticalStrands_arc_eq 1 h one_pos hh p hp hpw i)
        (MulOpposite.op (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (hL.longitudeLoop hc)))) = 1 := by
  have hne : ((p j - p i : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, sub_ne_zero]
    exact fun h' => hij (hp h').symm
  rw [hL.helixHom_longitudeLoop (verticalStrands_arc_eq 1 h one_pos hh p hp hpw i)
    Real.sin_zero Real.cos_zero (by simp)
    (fun t => by rw [helixPhase_verticalStrands_arc]; exact hne) hc,
    logChange_helixPhase_verticalStrands_arc 1 h one_pos hh p hp hpw hij]
  rfl

/-- In the string link of vertical strings, a word in the meridians that represents a longitude
of one string modulo the `(k + 1)`-st term of the lower central series, `k ≥ 1`, has exponent
sum zero in the meridian of every other string. -/
theorem verticalStrands_lift_of_isZeroFramedLongitudeWord
    (hL : (verticalStrands 1 h one_pos hh p hp hpw).IsStringLink p') (hij : i ≠ j) {k : ℕ}
    (hk : 1 ≤ k) {w : FreeGroup (Fin n)} (hw : hL.IsZeroFramedLongitudeWord k j w) :
    FreeGroup.lift (fun l => Multiplicative.ofAdd (if l = i then (1 : ℤ) else 0)) w = 1 := by
  obtain ⟨d, c, hc, heq⟩ := hL.exists_helixHom_longitudeLoop_eq
    (verticalStrands_arc_eq 1 h one_pos hh p hp hpw i) hk hw
  rw [verticalStrands_helixHom_longitudeLoop hL hij hc, hL.helixHom_meridianHom] at heq
  have h1 := Multiplicative.ofAdd.injective heq
  have h2 : ((Multiplicative.toAdd (FreeGroup.lift
      (fun l => Multiplicative.ofAdd (if l = i then (1 : ℤ) else 0)) w) : ℤ) : ℂ) = 0 := by
    have h3 : (2 * π * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
    apply mul_left_cancel₀ (neg_ne_zero.2 h3)
    rw [mul_zero]
    exact h1.symm
  exact Multiplicative.toAdd.injective (by exact_mod_cast h2)

end Vertical

end TangleB
