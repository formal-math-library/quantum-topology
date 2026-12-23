/-
The basis of the skein algebra of the torus made of the unit and the powers of the slope curves.
-/
import Canon.Lemmas.Skein.ThreadedBasis
import Canon.Lemmas.Skein.TorusThreadedBasis
import Canon.Lemmas.Skein.TorusCurveSpan
import Canon.Lemmas.Skein.Shadow.Span

/-!
# Powers of slope curves in the skein algebra of the torus

The unit and the threaded elements `(p, q)_T`, for `(p, q)` in a half-plane of representatives,
form a basis of the skein algebra of the torus.  The threaded element of `g • u`, for a coprime
pair `u` and `g ≥ 1`, is the Chebyshev polynomial `T_g` of the curve of slope `u`, which is the
power `g` of that curve plus a combination of lower powers.  So the unit and the powers of the
slope curves form a basis as well, by a unitriangular change of basis.

## Main results

* `Skein.exists_basis_torusPower`: the unit and the powers `x_u ^ g`, indexed by the
  representatives `g • u`, form a basis of the skein algebra of the torus.
* `Skein.linearIndependent_one_pow_curveClass_torusCurve`: the unit and the powers `x_u ^ (k + 1)`
  of the classes of the curves of coprime slopes `u` in the half-plane of representatives are
  linearly independent.
-/

open Polynomial

noncomputable section

namespace Skein

open TorusProductToSum

/-- The greatest common divisor of the entries of a representative is positive. -/
theorem TorusProductToSum.IsRep.gcd_pos {v : ℤ × ℤ} (hv : IsRep v) : 0 < Int.gcd v.1 v.2 := by
  rcases hv with h | ⟨-, h⟩
  · exact Int.gcd_pos_of_ne_zero_left _ h.ne'
  · exact Int.gcd_pos_of_ne_zero_right _ h.ne'

/-- A positive multiple of a representative is a representative. -/
theorem TorusProductToSum.IsRep.nsmul {u : ℤ × ℤ} (hu : IsRep u) {j : ℕ} (hj : 0 < j) :
    IsRep ((j : ℤ) • u) := by
  have hj' : (0 : ℤ) < j := by exact_mod_cast hj
  rcases hu with h | ⟨h0, h⟩
  · exact Or.inl (by simpa using mul_pos hj' h)
  · exact Or.inr ⟨by simp [h0], by simpa using mul_pos hj' h⟩

/-- The reduced pair of a representative is a representative. -/
theorem TorusProductToSum.IsRep.div_gcd {v : ℤ × ℤ} (hv : IsRep v) :
    IsRep (v.1 / (Int.gcd v.1 v.2 : ℤ), v.2 / (Int.gcd v.1 v.2 : ℤ)) := by
  have hg : (0 : ℤ) < (Int.gcd v.1 v.2 : ℤ) := by exact_mod_cast hv.gcd_pos
  rcases hv with h | ⟨h0, h⟩
  · exact Or.inl (Int.ediv_pos_of_pos_of_dvd h hg.le (Int.gcd_dvd_left _ _))
  · exact Or.inr ⟨by simp [h0], Int.ediv_pos_of_pos_of_dvd h hg.le (Int.gcd_dvd_right _ _)⟩

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The family of the unit and the powers of the slope curves of the torus: for a representative
`v = g • u` with `u` coprime and `g ≥ 1`, the power `x_u ^ g` of the class of the curve of slope
`u`. -/
def torusPower : Option {v : ℤ × ℤ // IsRep v} → SkeinAlgebra Surface.torusOrientation R A
  | none => 1
  | some v => curveClass Surface.torusOrientation R A
      (torusCurve (v.1.1 / (Int.gcd v.1.1 v.1.2 : ℤ)) (v.1.2 / (Int.gcd v.1.1 v.1.2 : ℤ))) ^
        Int.gcd v.1.1 v.1.2

/-- **The basis of powers of the skein algebra of the torus.**  The unit and the powers
`x_u ^ g` of the classes of the slope curves, for `u` coprime in the half-plane of
representatives and `g ≥ 1`, form a basis of the skein algebra of the torus, over every
commutative ring and at every unit. -/
theorem exists_basis_torusPower :
    ∃ b : Module.Basis (Option {v : ℤ × ℤ // IsRep v}) R
        (SkeinAlgebra Surface.torusOrientation R A), ⇑b = torusPower R A := by
  obtain ⟨b, hb⟩ := exists_basis_repFamily_torusThreaded
    (span_repFamily_torusThreaded_eq_top _ _ (span_curveClass_torus_eq_top _ _)) R A
  set d : Option {v : ℤ × ℤ // IsRep v} → ℕ := fun o => o.elim 0 fun v => Int.gcd v.1.1 v.1.2
    with hd
  refine b.exists_coe_eq_of_sub_mem_span_lt d (torusPower R A) fun i => ?_
  rcases i with _ | v
  · rw [hb]
    simp [torusPower, repFamily]
  · obtain ⟨v, hv⟩ := v
    set g : ℕ := Int.gcd v.1 v.2 with hg
    have hg0 : 0 < g := hv.gcd_pos
    set u : ℤ × ℤ := (v.1 / (g : ℤ), v.2 / (g : ℤ)) with hu
    have hurep : IsRep u := hv.div_gcd
    have hucop : IsCoprime u.1 u.2 :=
      Int.isCoprime_iff_gcd_eq_one.2 (Int.gcd_div_gcd_div_gcd hg0)
    set x := curveClass Surface.torusOrientation R A (torusCurve u.1 u.2) with hx
    -- the threaded elements of the multiples of `u` are basis vectors of degree the multiple
    have hthr : ∀ j : ℕ, 0 < j → aeval x (Chebyshev.C R (j : ℤ)) ∈ b '' {i | d i ≤ j} := by
      intro j hj
      refine ⟨some ⟨(j : ℤ) • u, hurep.nsmul hj⟩, ?_, ?_⟩
      · have h1 : Int.gcd ((j : ℤ) * u.1) ((j : ℤ) * u.2) = j := by
          rw [Int.gcd_mul_left, Int.isCoprime_iff_gcd_eq_one.1 hucop]
          simp
        simp only [hd, Set.mem_ofPred_eq, Option.elim_some, smul_eq_mul, Prod.smul_fst,
          Prod.smul_snd]
        exact h1.le
      · rw [hb]
        exact torusThreaded_zsmul R A hucop j
    -- every power of `x` is a combination of basis vectors of degree at most the exponent
    have key : ∀ j : ℕ, x ^ j ∈ Submodule.span R (b '' {i | d i ≤ j}) := by
      intro j
      induction j using Nat.strong_induction_on with
      | _ j ih =>
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · refine Submodule.subset_span ⟨none, by simp [hd], ?_⟩
          rw [hb, pow_zero]
          rfl
        · have h1 := ThreadedBasis.aeval_sub_pow_mem_span x (Chebyshev.C R (j : ℤ)) j
            (Chebyshev.C_sub_X_pow_mem_degreeLT R j hj)
          have h2 : Submodule.span R {y | ∃ m < j, y = x ^ m} ≤
              Submodule.span R (b '' {i | d i ≤ j}) := by
            rw [Submodule.span_le]
            rintro y ⟨m, hm, rfl⟩
            exact Submodule.span_mono (Set.image_mono fun i hi => le_trans hi hm.le) (ih m hm)
          have h3 : x ^ j = aeval x (Chebyshev.C R (j : ℤ)) -
              (aeval x (Chebyshev.C R (j : ℤ)) - x ^ j) := by abel
          rw [h3]
          exact Submodule.sub_mem _ (Submodule.subset_span (hthr j hj)) (h2 h1)
    have h1 := ThreadedBasis.aeval_sub_pow_mem_span x (Chebyshev.C R (g : ℤ)) g
      (Chebyshev.C_sub_X_pow_mem_degreeLT R g hg0)
    have h2 : Submodule.span R {y | ∃ m < g, y = x ^ m} ≤
        Submodule.span R (b '' {j | d j < d (some ⟨v, hv⟩)}) := by
      rw [Submodule.span_le]
      rintro y ⟨m, hm, rfl⟩
      exact Submodule.span_mono (Set.image_mono fun i hi => lt_of_le_of_lt hi hm) (key m)
    have h3 : torusPower R A (some ⟨v, hv⟩) - b (some ⟨v, hv⟩) =
        -(aeval x (Chebyshev.C R (g : ℤ)) - x ^ g) := by
      rw [hb, neg_sub]
      rfl
    rw [h3]
    exact Submodule.neg_mem _ (h2 h1)

/-- The unit and the powers `x_u ^ (k + 1)` of the classes of the curves of coprime slopes `u`
in the half-plane of representatives are linearly independent in the skein algebra of the torus,
over every commutative ring and at every unit. -/
theorem linearIndependent_one_pow_curveClass_torusCurve :
    LinearIndependent R fun i : Option ({u : ℤ × ℤ // IsRep u ∧ IsCoprime u.1 u.2} × ℕ) =>
      i.elim (1 : SkeinAlgebra Surface.torusOrientation R A) fun w =>
        curveClass Surface.torusOrientation R A (torusCurve w.1.1.1 w.1.1.2) ^ (w.2 + 1) := by
  obtain ⟨b, hb⟩ := exists_basis_torusPower R A
  -- the index `(u, k)` is sent to the representative `(k + 1) • u`
  have hgcd : ∀ (u : {u : ℤ × ℤ // IsRep u ∧ IsCoprime u.1 u.2}) (k : ℕ),
      Int.gcd (((k + 1 : ℕ) : ℤ) • u.1).1 (((k + 1 : ℕ) : ℤ) • u.1).2 = k + 1 := by
    intro u k
    rw [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul, Int.gcd_mul_left,
      Int.isCoprime_iff_gcd_eq_one.1 u.2.2, Int.natAbs_natCast, mul_one]
  set e : Option ({u : ℤ × ℤ // IsRep u ∧ IsCoprime u.1 u.2} × ℕ) →
      Option {v : ℤ × ℤ // IsRep v} := fun i =>
    i.map fun w => ⟨((w.2 + 1 : ℕ) : ℤ) • w.1.1, w.1.2.1.nsmul w.2.succ_pos⟩ with he
  have hinj : Function.Injective e := by
    refine Option.map_injective fun w w' h => ?_
    have h1 : ((w.2 + 1 : ℕ) : ℤ) • w.1.1 = ((w'.2 + 1 : ℕ) : ℤ) • w'.1.1 :=
      congrArg Subtype.val h
    have h2 : w.2 = w'.2 := by
      have h3 := hgcd w.1 w.2
      rw [h1, hgcd w'.1 w'.2] at h3
      omega
    have h4 : w.1.1 = w'.1.1 := by
      rw [h2] at h1
      exact smul_right_injective (ℤ × ℤ) (by positivity : ((w'.2 + 1 : ℕ) : ℤ) ≠ 0) h1
    exact Prod.ext (Subtype.ext h4) h2
  have hfam : (fun i : Option ({u : ℤ × ℤ // IsRep u ∧ IsCoprime u.1 u.2} × ℕ) =>
      i.elim (1 : SkeinAlgebra Surface.torusOrientation R A) fun w =>
        curveClass Surface.torusOrientation R A (torusCurve w.1.1.1 w.1.1.2) ^ (w.2 + 1)) =
      b ∘ e := by
    funext i
    rw [Function.comp_apply, hb]
    rcases i with _ | ⟨u, k⟩
    · rfl
    · have h5 : ∀ a : ℤ, ((k + 1 : ℕ) : ℤ) * a / ((k + 1 : ℕ) : ℤ) = a := fun a =>
        Int.mul_ediv_cancel_left a (by positivity)
      simp only [he, Option.map_some, Option.elim_some, torusPower]
      rw [hgcd u k]
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, h5]
  rw [hfam]
  exact b.linearIndependent.comp e hinj

end Skein
