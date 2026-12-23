/-
The polygonal lens family of a singular curve in normal form.
-/
import Canon.Lemmas.Braid.PolyAngle
import Canon.Lemmas.Vassiliev.LensFamily.Tolerance

/-!
# The polygonal lens family of a normal form

A singular curve in normal form, with its bumps, is approximated by a polygonal knot with
lenses: the corners of the normal form are isotopic to realisations of the corners of a lens
family of polygonal knots.

## Main result

* `Vassiliev.exists_isLensFamily`: the lens family of a normal form.
-/

open scoped Manifold ContDiff

namespace Braid

open PolyLink

/-- The path along a component of a polygonal link is the polygon through the periodic sequence
of its vertices. -/
theorem polyPath_eq_polyPath_listCycle {n : ℕ} (P : PolyLink n) (i : Fin n) (t : ℝ) :
    polyPath P i t = Knot.polyPath (P i).length (Knot.listCycle (P i)) t := by
  have h : ((P i).length : ℝ) / (2 * Real.pi) * t = (P i).length * t / (2 * Real.pi) := by ring
  rw [polyPath, polyCurve, Knot.polyPath, h, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
    add_comm]
  rfl

end Braid

namespace Vassiliev

open PolyLink Knot

variable {k : ℕ}

/-- The radius of control of a normal form: near the parameters of the double points the bumps
are large and the curve has moved little. -/
theorem exists_control {κ : ℝ → R3} {ζ : Fin k → ℝ → ℝ} {a b : Fin k → ℝ} {up : Fin k → Bool}
    {η μ : ℝ} {x y : Fin k → R3} (hW : IsWindowed κ a b up η μ x y) (hζ : IsBumpSystem ζ a η)
    {ρ₃ : ℝ} (hρ₃ : 0 < ρ₃) :
    ∃ ν : ℝ, 0 < ν ∧ ν ≤ η ∧ (∀ l t, |t - a l| ≤ ν → 3 / 4 ≤ ζ l t) ∧
      (∀ l t, |t - a l| ≤ ν → |κ t 2 - κ (a l) 2| ≤ 1 / 8) ∧
      (∀ l t, |t - b l| ≤ ν → |κ t 2 - κ (b l) 2| ≤ 1 / 8) ∧
      ∀ l t, |t - b l| ≤ ν → |κ t 0 - κ (b l) 0| ≤ ρ₃ / 2 ∧ |κ t 1 - κ (b l) 1| ≤ ρ₃ / 2 := by
  have hκ : Continuous κ := hW.contDiff.continuous
  have hex : ∀ l : Fin k, ∃ δ : ℝ, 0 < δ ∧ (∀ t, |t - a l| ≤ δ → 3 / 4 ≤ ζ l t) ∧
      (∀ t, |t - a l| ≤ δ → |κ t 2 - κ (a l) 2| ≤ 1 / 8) ∧
      (∀ t, |t - b l| ≤ δ → |κ t 2 - κ (b l) 2| ≤ 1 / 8) ∧
      ∀ t, |t - b l| ≤ δ → |κ t 0 - κ (b l) 0| ≤ ρ₃ / 2 ∧ |κ t 1 - κ (b l) 1| ≤ ρ₃ / 2 := by
    intro l
    obtain ⟨δ₁, hδ₁, H₁⟩ := exists_pos_forall_abs_sub_le (hζ.contDiff l).continuous (a l)
      (show (0 : ℝ) < 1 / 4 by norm_num)
    obtain ⟨δ₂, hδ₂, H₂⟩ := exists_pos_forall_abs_sub_le (continuous_coord hκ 2) (a l)
      (show (0 : ℝ) < 1 / 8 by norm_num)
    obtain ⟨δ₃, hδ₃, H₃⟩ := exists_pos_forall_abs_sub_le (continuous_coord hκ 2) (b l)
      (show (0 : ℝ) < 1 / 8 by norm_num)
    obtain ⟨δ₄, hδ₄, H₄⟩ := exists_pos_forall_abs_sub_le (continuous_coord hκ 0) (b l)
      (half_pos hρ₃)
    obtain ⟨δ₅, hδ₅, H₅⟩ := exists_pos_forall_abs_sub_le (continuous_coord hκ 1) (b l)
      (half_pos hρ₃)
    refine ⟨min δ₁ (min δ₂ (min δ₃ (min δ₄ δ₅))), by positivity, fun t ht => ?_, fun t ht => ?_,
      fun t ht => ?_, fun t ht => ⟨?_, ?_⟩⟩
    · have h1 := abs_le.1 (H₁ t (ht.trans (min_le_left _ _)))
      rw [hζ.center l] at h1
      linarith [h1.1]
    · exact H₂ t (ht.trans ((min_le_right _ _).trans (min_le_left _ _)))
    · exact H₃ t (ht.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    · exact H₄ t (ht.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))))
    · exact H₅ t (ht.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)))))
  choose δ hδ H₁ H₂ H₃ H₄ using hex
  obtain ⟨ν₀, hν₀, hle⟩ := Braid.exists_pos_le_of_finite δ hδ
  refine ⟨min ν₀ η, lt_min hν₀ hW.eta_pos, min_le_right _ _, fun l t ht => ?_, fun l t ht => ?_,
    fun l t ht => ?_, fun l t ht => ?_⟩
  · exact H₁ l t (ht.trans ((min_le_left _ _).trans (hle l)))
  · exact H₂ l t (ht.trans ((min_le_left _ _).trans (hle l)))
  · exact H₃ l t (ht.trans ((min_le_left _ _).trans (hle l)))
  · exact H₄ l t (ht.trans ((min_le_left _ _).trans (hle l)))

/-- The horizontal tolerance of a normal form. -/
theorem exists_tolerance (x y : Fin k → R3) {μ ρ₃ e : ℝ} (hμ : 0 < μ) (hρ₃ : 0 < ρ₃)
    (he : 0 < e) :
    ∃ ρ : ℝ, 0 < ρ ∧ 8 * ρ ≤ μ ∧ ρ ≤ ρ₃ / 2 ∧
      ∀ l, 2 * ρ * (|x l 0| + |x l 1|) ≤ e ∧ 2 * ρ * (|y l 0| + |y l 1|) ≤ e := by
  have hpos : ∀ l : Fin k, 0 < e / (2 * (|x l 0| + |x l 1| + |y l 0| + |y l 1| + 1)) :=
    fun l => by positivity
  obtain ⟨δ, hδ, hle⟩ := Braid.exists_pos_le_of_finite _ hpos
  refine ⟨min δ (min (μ / 8) (ρ₃ / 2)), by positivity, ?_, ?_, fun l => ?_⟩
  · have := (min_le_right δ (min (μ / 8) (ρ₃ / 2))).trans (min_le_left _ _)
    linarith
  · exact (min_le_right δ (min (μ / 8) (ρ₃ / 2))).trans (min_le_right _ _)
  · have h1 : min δ (min (μ / 8) (ρ₃ / 2)) ≤
        e / (2 * (|x l 0| + |x l 1| + |y l 0| + |y l 1| + 1)) := (min_le_left _ _).trans (hle l)
    have h0 : 0 < min δ (min (μ / 8) (ρ₃ / 2)) := by positivity
    rw [le_div_iff₀ (by positivity)] at h1
    have a0 := abs_nonneg (x l 0)
    have a1 := abs_nonneg (x l 1)
    have a2 := abs_nonneg (y l 0)
    have a3 := abs_nonneg (y l 1)
    constructor <;> nlinarith

namespace IsLensPolygon

variable {κ : ℝ → R3} {ζ : Fin k → ℝ → ℝ} {a b : Fin k → ℝ} {up : Fin k → Bool} {η μ : ℝ}
  {x y : Fin k → R3} {N : ℕ} {P : PolyLink 1} {v : ℤ → R3} {ρ e ν ρ₃ : ℝ} {S T : Fin k → ℝ}

/-- **The lens family of the polygon.** The polygon of a normal form, with the vertical shifts
of its lenses and the points of its marked crossings, is a lens family, once it is in general
position and all its corners are embedded. -/
theorem isLensFamily (h : IsLensPolygon κ ζ a b up η μ x y N P v ρ e ν ρ₃)
    (hc : IsCrossingParams N v a b η e S T) (hgen : P.Generic)
    (hemb : ∀ ε, (P.mapVertices (lensShift (lensD N v ζ up) ε)).Embedded) :
    P.IsLensFamily (lensD N v ζ up) (fun l => polyPath N v (S l))
      (fun l => polyPath N v (T l)) up where
  embedded := hemb
  generic := hgen
  mem_of_ne := fun l p hp => by
    obtain ⟨j, rfl⟩ := exists_of_lensD_ne l hp
    obtain ⟨i, hi⟩ := (h.edges (v j, v (j + 1))).2 ⟨j, rfl⟩
    exact ⟨i, fst_mem_of_mem_edgeList hi⟩
  eq_of_ne := fun l l' ed he hl hl' => h.eq_of_lensD_ne he hl hl'
  pos_of_sameProj := fun l q hq ed he z hz hs => h.pos_of_sameProj_curtain hq he hz hs
  mem_curtain := fun l p hp hpc => h.mem_curtain_cases hc hp hpc
  eq_of_sameProj := fun l l' ed he hl ed' he' hl' p hp p' hp' hs =>
    h.eq_of_sameProj_lens he hl he' hl' hp hp' hs
  center := fun l => ⟨h.polyPath_mem_carrier _, (hc l).2.2.1, h.center_crossing hc l⟩
  det := fun l ed he hX ed' he' hY => h.det_crossing hc l he hX he' hY
  angle := fun l l' hne => h.cross2_crossing_ne hc hne

end IsLensPolygon

/-- **The polygonal lens family of a normal form.** Let the curve `κ` have windows, with
bumps `ζ`, and let `L ε` be knots that run through the corners of the normal form: the curve
`κ` raised by `ζ l` if `ε l = up l` and lowered by `ζ l` otherwise. Then there is a polygonal
knot `P` with vertical shifts `D l` of `k` lenses and points `X l`, `c l` forming a lens family,
such that every corner of the family has a realisation in the isotopy class of the knot `L ε`;
and the points `X l`, `c l` are the points of the path along `P` at parameters `S l`, `T l`
within `η` of `a l`, `b l`. -/
theorem exists_isLensFamily {κ : ℝ → R3} {ζ : Fin k → ℝ → ℝ} {a b : Fin k → ℝ}
    {up : Fin k → Bool} {η μ : ℝ} {x y : Fin k → R3} (hW : IsWindowed κ a b up η μ x y)
    (hζ : IsBumpSystem ζ a η) (L : (Fin k → Bool) → Link 𝓘(ℝ, R3) R3 1)
    (hL : ∀ ε t, L ε 0 t =
      withHeight (κ t) ((κ t) 2 + ∑ l, (if ε l = up l then 1 else -1) * ζ l t)) :
    ∃ (P : PolyLink 1) (D : Fin k → R3 → ℝ) (X c : Fin k → R3), P.IsLensFamily D X c up ∧
      (∀ ε, ∃ (B : Fin 1 → Set ℝ) (γ : ℝ) (q : Fin 1 → ℝ → R3),
        Realises (P.mapVertices (lensShift D ε)) B γ q ∧ NearIso q (L ε)) ∧
      ∃ S T : Fin k → ℝ, (∀ l, |S l - a l| ≤ η) ∧ (∀ l, |T l - b l| ≤ η) ∧
        (∀ l, Braid.polyPath P 0 (S l) = X l) ∧ ∀ l, Braid.polyPath P 0 (T l) = c l := by
  have hπ : 0 < 2 * Real.pi := Real.two_pi_pos
  set ε₀ : Fin k → Bool := fun _ => true with hε₀
  have hproj : ∀ ε t, SameProj (L ε 0 t) (L ε₀ 0 t) := fun ε t => by
    rw [hL ε t, hL ε₀ t]
    exact (sameProj_withHeight _ _).trans (sameProj_withHeight _ _).symm
  obtain ⟨N₀, ε₁, hε₁, H₀⟩ := exists_polygon_of_sameProj L ε₀ hproj
  obtain ⟨ρ₃, hρ₃, Hρ₃⟩ := exists_pos_forall_cross2_ne (p := fun l => κ (a l)) hW.angle
  obtain ⟨ν, hν, hνη, Hb, Hha, Hhb, Hnb⟩ := exists_control hW hζ hρ₃
  have he : 0 < ν / 8 := by positivity
  obtain ⟨ρ, hρ, hρμ, hρρ₃, Hρe⟩ := exists_tolerance x y hW.mu_pos hρ₃ he
  obtain ⟨N₁, ε₂, hε₂, H₁⟩ := hW.exists_polyPath_window hρ
  set N₂ : ℕ := ⌈4 * Real.pi / ν⌉₊ + 1 with hN₂
  set N : ℕ := max N₀ (max N₁ N₂) with hN
  have hε' : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
  obtain ⟨P, hgen, hemb, hlen, -, hv, hedges, hinj, Hreal⟩ :=
    H₀ N (le_max_left _ _) (min ε₁ ε₂) hε' (min_le_left _ _)
  set v : ℤ → R3 := listCycle (P 0) with hvdef
  have hv' : ∀ j : ℤ, |v j 0 - κ (2 * Real.pi * j / N) 0| ≤ min ε₁ ε₂ / N ∧
      |v j 1 - κ (2 * Real.pi * j / N) 1| ≤ min ε₁ ε₂ / N := by
    intro j
    obtain ⟨h0, h1, -⟩ := hv j
    rw [hL ε₀, withHeight_zero] at h0
    rw [hL ε₀, withHeight_one] at h1
    exact ⟨h0, h1⟩
  obtain ⟨hNpos, hmesh, hnear, hra, hrb, hcp⟩ :=
    H₁ N (le_max_of_le_right (le_max_left _ _)) (min ε₁ ε₂) hε' (min_le_right _ _) v hv'
  have hNpos' : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hheight : ∀ j : ℤ, v j 2 = κ (2 * Real.pi * j / N) 2 +
      ∑ l, (if up l then 1 else -1) * ζ l (2 * Real.pi * j / N) := by
    intro j
    obtain ⟨-, -, h2⟩ := hv j
    rw [hL ε₀, withHeight_two] at h2
    rw [h2]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    cases hup : up l <;> simp [hε₀]
  have hNν : 4 * (ν / 8) + 2 * Real.pi / N ≤ ν := by
    have h1 : (N₂ : ℝ) ≤ N := by exact_mod_cast le_max_of_le_right (le_max_right N₁ N₂)
    have h2 : 4 * Real.pi / ν ≤ N₂ := by
      rw [hN₂]
      push_cast
      linarith [Nat.le_ceil (4 * Real.pi / ν)]
    have h3 : 4 * Real.pi / ν ≤ N := h2.trans h1
    rw [div_le_iff₀ hν] at h3
    have h4 : 2 * Real.pi / N ≤ ν / 2 := by
      rw [div_le_iff₀ hNpos']
      nlinarith
    linarith
  have hLP : IsLensPolygon κ ζ a b up η μ x y N P v ρ (ν / 8) ν ρ₃ :=
    { windowed := hW
      bumps := hζ
      pos := hNpos
      edges := hedges
      periodic := fun j => by
        have := listCycle_add_length (P 0) j
        rw [hlen] at this
        exact this
      inj := hinj
      height := hheight
      mesh := hmesh
      near := hnear
      rate_a := hra
      rate_b := hrb
      cross_pos := hcp
      rho_le := hρμ
      e_le := Hρe
      nu_pos := hν
      nu_le := hνη
      e_nu := hNν
      bump_ge := Hb
      height_a := Hha
      height_b := Hhb
      near_b := Hnb
      rho_le' := hρρ₃
      cross_ne := Hρ₃ }
  obtain ⟨S, T, hc⟩ := hLP.exists_isCrossingParams
  have hvert : ∀ (ε : Fin k → Bool) (j : ℤ), lensShift (lensD N v ζ up) ε (v j) =
      withHeight (v j) (L ε 0 (2 * Real.pi * j / N) 2) := by
    intro ε j
    rw [lensShift, hL ε, withHeight_two, hheight j, add_assoc, ← Finset.sum_add_distrib]
    congr 2
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hLP.lensD_apply l j]
    cases hε : ε l <;> cases hup : up l <;> simp <;> ring
  refine ⟨P, lensD N v ζ up, fun l => polyPath N v (S l), fun l => polyPath N v (T l),
    hLP.isLensFamily hc hgen fun ε => (Hreal ε _ (hvert ε)).1, fun ε => (Hreal ε _ (hvert ε)).2,
    S, T, fun l => ?_, fun l => ?_, fun l => ?_, fun l => ?_⟩
  · exact (hc l).1.trans (by linarith)
  · exact (hc l).2.1.trans (by linarith)
  · rw [Braid.polyPath_eq_polyPath_listCycle, hlen]
  · rw [Braid.polyPath_eq_polyPath_listCycle, hlen]

end Vassiliev
