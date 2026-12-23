import Canon.Other.Proofs.Knot.Sphere.KnotGroup
import Canon.Other.Proofs.Lemmas.CharacterVariety.TwoBridge.RileyIdeal
import Canon.Other.Proofs.Lemmas.CharacterVariety.TwoGenerator
import Canon.Other.Proofs.Lemmas.CharacterVariety.PlaneModel
import Canon.Other.Proofs.Lemmas.CharacterVariety.TwoBridge.Irreducible.RelationSquare
import Canon.Other.Proofs.Lemmas.CharacterVariety.TwoBridge.Irreducible.SideChange
import Canon.Other.Proofs.Lemmas.CharacterVariety.TwoBridge.Knot
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.KnotGroup
import Mathlib.Algebra.Polynomial.Expand

/-!
# Two components from an irreducible curve on either side of the tangle

A two-bridge knot has one pair of generators on each side of its tangle. If the square root of
the trace at the slope of one of the two pairs is irreducible over `ℂ` in `(x, y)`, the character
variety has two irreducible components.

## Main results

* `Canon.CharacterVariety.ncard_componentIdeals_of_represents`
-/

noncomputable section

open Polynomial
open scoped MatrixGroups

namespace Canon.CharacterVariety

open UnorientedVirtualTangleDiagram

/-- The line of abelian characters in the traces `(x, y)`, monic in `y`. -/
def abelianCurve (b : ℤ) : ℂ[X][X] :=
  if Even b then X - C (C 2) else X - C (X ^ 2 - C 2)

/-- The values at a point `(x, y)` of polynomials in `(c, y)`, with `c = x ^ 2`. -/
def valueAt (x y : ℂ) : ℤ[X][X] →+* ℂ :=
  eval₂RingHom (eval₂RingHom (Int.castRingHom ℂ) (x * x)) y

theorem valueAt_C_X (x y : ℂ) : valueAt x y (C X) = x * x := by simp [valueAt]

theorem valueAt_X (x y : ℂ) : valueAt x y X = y := by simp [valueAt]

theorem evalEval_map_expand (x y : ℂ) (p : ℤ[X][X]) :
    ((p.map (mapRingHom (Int.castRingHom ℂ))).map (expand ℂ 2).toRingHom).evalEval x y =
      valueAt x y p := by
  rw [Polynomial.map_map]
  exact evalEval_squareExpand x y p

theorem valueAt_abelianForm_eq_zero_iff (x y : ℂ) (b : ℤ) :
    valueAt x y (abelianForm b) = 0 ↔ (abelianCurve b).evalEval x y = 0 := by
  simp only [abelianForm, abelianCurve]
  split_ifs
  · simp [valueAt]
  · simp only [valueAt, coe_eval₂RingHom, eval₂_sub, eval₂_C, eval₂_X, eval₂_ofNat,
      evalEval_sub, evalEval_X, evalEval_C, eval_sub, eval_pow, eval_X, eval_C, ← sq]
    constructor <;> intro h <;> linear_combination -h

/-- The zeros of two less than a trace at a slope with odd first entry. -/
theorem valueAt_eq_two_iff {v : ℤ × ℤ} {f Φ : ℤ[X][X]} (hΦ : IsSquareRoot v f Φ) (x y : ℂ) :
    valueAt x y f = 2 ↔ (abelianCurve v.2).evalEval x y = 0 ∨
      ((Φ.map (mapRingHom (Int.castRingHom ℂ))).map (expand ℂ 2).toRingHom).evalEval x y = 0 := by
  obtain ⟨ε, hε⟩ := hΦ.sub_two
  have h := congrArg (valueAt x y) hε
  rw [map_sub, map_ofNat, map_mul, map_mul, map_pow] at h
  rw [← sub_eq_zero, h, mul_eq_zero, mul_eq_zero, pow_eq_zero_iff two_ne_zero,
    valueAt_abelianForm_eq_zero_iff, evalEval_map_expand]
  simp [valueAt]

/-- The line is not the curve: at the origin the square root has the value `± 1`. -/
theorem abelianCurve_ne_squareRoot {v : ℤ × ℤ} {f Φ : ℤ[X][X]} (h : IsSlopeTrace v f)
    (hΦ : IsSquareRoot v f Φ) (hodd : Odd v.1) :
    abelianCurve v.2 ≠ (Φ.map (mapRingHom (Int.castRingHom ℂ))).map (expand ℂ 2).toRingHom := by
  intro e
  obtain ⟨ε, hε⟩ := hΦ.sub_two
  have he := congrArg (evalEval (0 : ℂ) 0) e
  rw [evalEval_map_expand] at he
  have hval := congrArg (valueAt 0 0) hε
  rw [map_sub, map_ofNat, map_mul, map_mul, map_pow, ← he] at hval
  have hf : valueAt 0 0 f = 0 := by
    have hcomp : valueAt 0 0 f = (f.map (evalRingHom 0)).eval₂ (Int.castRingHom ℂ) 0 := by
      rw [eval₂_map]
      simp only [valueAt, coe_eval₂RingHom, mul_zero]
      congr 1
      exact Polynomial.ringHom_ext (by simp) (by simp)
    rw [hcomp, h.map_eval_zero, eval₂_mul, ← eval_map (f := Int.castRingHom ℂ) (x := (0 : ℂ))
      (p := Chebyshev.C ℤ v.1), Chebyshev.map_C]
    have hzero : (Chebyshev.C ℂ v.1).eval 0 = 0 := by
      obtain ⟨k, hk⟩ := hodd
      rw [show (0 : ℂ) = 2 * Complex.cos (Real.pi / 2) by simp,
        Chebyshev.C_two_mul_complex_cos, show (v.1 : ℂ) * (Real.pi / 2) =
          (k : ℤ) * Real.pi + Real.pi / 2 by rw [hk]; push_cast; ring,
        Complex.cos_add, Complex.sin_int_mul_pi]
      simp
    rw [hzero, mul_zero]
  rw [hf] at hval
  rcases Int.units_eq_one_or ε with rfl | rfl <;>
    by_cases hb : Even v.2 <;>
    simp [valueAt, abelianForm, abelianCurve, hb, evalEval_C] at hval <;> norm_num at hval

variable {G : Type} [Group G] {μ a b : G}

/-- The trace at the slope of one of the two pairs of generators has an irreducible square root. -/
def HasIrreducibleSide (l : List ℤ) : Prop :=
  ∃ (v : ℤ × ℤ) (f Φ : ℤ[X][X]), (f = (endTraces (C X : ℤ[X][X]) X true l).1 ∨
      f = (undoTraces (C X : ℤ[X][X]) true l (2, X, C X - X)).1) ∧
    IsSlopeTrace v f ∧ IsSquareRoot v f Φ ∧
      Irreducible ((Φ.map (mapRingHom (Int.castRingHom ℂ))).map (expand ℂ 2).toRingHom)

/-- A group with such traces of generators has two components when the curve of one side is
irreducible. -/
theorem ncard_componentIdeals_of_side {l : List ℤ} (htop : Subgroup.closure ({a, b} : Set G) = ⊤)
    (hρ : ∀ ρ : G →* SL(2, ℂ), (ρ a).1.trace = (ρ μ).1.trace ∧
      (ρ b).1.trace = (ρ μ).1.trace ∧
      (relationPolynomial l (ρ μ).1.trace).IsRoot (ρ (a * b)).1.trace)
    (hroot : ∀ x y : ℂ, (relationPolynomial l x).IsRoot y →
      ∃ ρ : G →* SL(2, ℂ), (ρ μ).1.trace = x ∧ (ρ (a * b)).1.trace = y)
    (hside : HasIrreducibleSide l) :
    (componentIdeals G).ncard = 2 := by
  obtain ⟨v, F, Φ, hF, hf, hΦ, hirr⟩ := hside
  have hodd : Odd v.1 := Int.natAbs_odd.1 ⟨Φ.natDegree, hΦ.natDegree_eq.symm⟩
  have hgen := adjoin_traceFunction_eq_top htop fun ρ => ⟨(hρ ρ).1, (hρ ρ).2.1⟩
  set f : coordinateRing G := ⟨traceFunction G μ, Algebra.subset_adjoin ⟨μ, rfl⟩⟩
  set g : coordinateRing G := ⟨traceFunction G (a * b), Algebra.subset_adjoin ⟨a * b, rfl⟩⟩
  have hPm : ∀ e : ℤ, (abelianCurve e).Monic ∧ Irreducible (abelianCurve e) := fun e => by
    rw [abelianCurve]
    split_ifs <;> exact ⟨monic_X_sub_C _, irreducible_X_sub_C _⟩
  have hfirst : ∀ x y : ℂ,
      valueAt x y (endTraces (C X : ℤ[X][X]) X true l).1 = (endTraces (x * x) y true l).1 := by
    intro x y
    have h := congrArg Prod.fst (map_endTraces (valueAt x y) (C X) X true l)
    rwa [valueAt_C_X, valueAt_X, Prod.map_fst] at h
  rcases hF with rfl | rfl
  · -- the free pair
    have hiff : ∀ x y : ℂ, (relationPolynomial l x).IsRoot y ↔
        (abelianCurve v.2).evalEval x y = 0 ∨
          ((Φ.map (mapRingHom (Int.castRingHom ℂ))).map (expand ℂ 2).toRingHom).evalEval x y = 0 :=
      fun x y => by
        rw [← valueAt_eq_two_iff hΦ, hfirst, IsRoot.def, eval_relationPolynomial, sub_eq_zero]
    refine ncard_componentIdeals_eq_two_of_plane_curves f g hgen (hPm v.2).1
      ((hΦ.monic.map _).map _) (hPm v.2).2 hirr (abelianCurve_ne_squareRoot hf hΦ hodd) ?_ ?_
    · rintro ⟨χ, ρ, rfl⟩
      exact (hiff _ _).1 (hρ ρ).2.2
    · intro x y hxy
      obtain ⟨ρ, hx, hy⟩ := hroot x y ((hiff x y).2 hxy)
      exact ⟨⟨character ρ, ρ, rfl⟩, hx, hy⟩
  · -- the generators at the other side
    set T : coordinateRing G :=
      eval₂ ((aeval f).toRingHom.comp (expand ℂ 2).toRingHom) g
        ((sidePolynomial l (X : ℤ[X])).map (mapRingHom (Int.castRingHom ℂ)))
    have hT : ∀ χ : characterVariety G, T.1 χ =
        (sidePolynomial l (f.1 χ * f.1 χ)).eval (g.1 χ) := by
      intro χ
      let ev : coordinateRing G →ₐ[ℂ] ℂ :=
        (Pi.evalAlgHom ℂ (fun _ => ℂ) χ).comp (coordinateRing G).val
      show ev.toRingHom T = _
      rw [hom_eval₂, eval₂_map, eval_sidePolynomial]
      have h := congrArg (fun z => z.2.1)
        (map_endTraces (valueAt (f.1 χ) (g.1 χ)) (C X) X true l)
      rw [valueAt_C_X, valueAt_X] at h
      refine Eq.trans ?_ h
      show _ = valueAt (f.1 χ) (g.1 χ) (sidePolynomial l X)
      simp only [valueAt, coe_eval₂RingHom]
      congr 1
      refine Polynomial.ringHom_ext' (RingHom.ext_int _ _) ?_
      simp [ev, sq]
    have hback' : ∀ (x t : ℂ), (undoPolynomial l (x * x)).IsRoot t ↔
        valueAt x t (undoTraces (C X : ℤ[X][X]) true l (2, X, C X - X)).1 = 2 := by
      intro x t
      have h := congrArg Prod.fst
        (map_undoTraces (valueAt x t) (C X) true l (2, X, C X - X))
      simp only [Prod.map_apply', valueAt_C_X, valueAt_X, map_ofNat, map_sub] at h
      rw [IsRoot.def, eval_undoPolynomial, sub_eq_zero, h]
    refine ncard_componentIdeals_eq_two_of_plane_curves f T ?_ (hPm v.2).1
      ((hΦ.monic.map _).map _) (hPm v.2).2 hirr (abelianCurve_ne_squareRoot hf hΦ hodd) ?_ ?_
    · -- the trace of the free pair is a polynomial in the two
      refine top_unique (hgen ▸ Algebra.adjoin_le
        (Set.pair_subset (Algebra.subset_adjoin (.inl rfl)) ?_))
      let A : Subalgebra ℂ (coordinateRing G) := Algebra.adjoin ℂ {f, T}
      let f' : A := ⟨f, Algebra.subset_adjoin (.inl rfl)⟩
      let T' : A := ⟨T, Algebra.subset_adjoin (.inr rfl)⟩
      suffices h : g = A.val (eval₂ ((aeval f').toRingHom.comp (expand ℂ 2).toRingHom) T'
          ((backPolynomial l (X : ℤ[X])).map (mapRingHom (Int.castRingHom ℂ)))) by
        rw [h]; exact Subtype.prop _
      refine Subtype.ext (funext fun χ => ?_)
      let ev : A →ₐ[ℂ] ℂ :=
        ((Pi.evalAlgHom ℂ (fun _ => ℂ) χ).comp (coordinateRing G).val).comp A.val
      show g.1 χ = ev.toRingHom _
      rw [hom_eval₂, eval₂_map]
      have hr : (relationPolynomial l (f.1 χ)).IsRoot (g.1 χ) := by
        obtain ⟨χ, ρ, rfl⟩ := χ
        exact (hρ ρ).2.2
      conv_lhs => rw [← (eval_undoPolynomial_sideTrace hr).2, ← hT, eval_backPolynomial]
      have h := congrArg (fun z => z.2.1)
        (map_undoTraces (valueAt (f.1 χ) (T.1 χ)) (C X) true l (2, X, C X - X))
      simp only [Prod.map_apply', valueAt_C_X, valueAt_X, map_ofNat, map_sub] at h
      rw [← h]
      show valueAt (f.1 χ) (T.1 χ) (backPolynomial l X) = _
      simp only [valueAt, coe_eval₂RingHom]
      congr 1
      refine Polynomial.ringHom_ext' (RingHom.ext_int _ _) ?_
      simp [ev, f', sq]
    · rintro ⟨χ, ρ, rfl⟩
      rw [← valueAt_eq_two_iff hΦ, ← hback', hT]
      exact (eval_undoPolynomial_sideTrace (hρ ρ).2.2).1
    · intro x t hxt
      rw [← valueAt_eq_two_iff hΦ, ← hback'] at hxt
      obtain ⟨hy, ht⟩ := isRoot_relationPolynomial_backTrace hxt
      obtain ⟨ρ, hx, hy'⟩ := hroot x _ hy
      refine ⟨⟨character ρ, ρ, rfl⟩, hx, ?_⟩
      rw [hT]
      show (sidePolynomial l ((ρ μ).1.trace * (ρ μ).1.trace)).eval (ρ (a * b)).1.trace = t
      rw [hx, hy', ht]

/-- The cases for the fraction of a tangle that closes to `b(p, ± m)`. -/
theorem dvd_cases_of_isSchubertPair {p m : ℕ} {l : List ℤ} {M : ℤ} (hM : M = m ∨ M = -(m : ℤ))
    (hpair : Link.IsSchubertPair p M (continuedFractionPair l)) :
    (continuedFractionPair l).2.natAbs = p ∧
      (((continuedFractionPair l).2 ∣ (continuedFractionPair l).1 - m ∨
          (continuedFractionPair l).2 ∣ (continuedFractionPair l).1 + m) ∨
        ((continuedFractionPair l).2 ∣ m * (continuedFractionPair l).1 - 1 ∨
          (continuedFractionPair l).2 ∣ m * (continuedFractionPair l).1 + 1)) := by
  set n := (continuedFractionPair l).1
  rcases hpair with ⟨hd, hn⟩ | ⟨hd, hn⟩
  · refine ⟨by simp [hd], ?_⟩
    rw [hd]
    rcases hM with rfl | rfl <;> rcases hn with hn | hn
    · exact .inl (.inl ((dvd_neg.2 hn).trans (dvd_of_eq (by ring))))
    · exact .inr (.inl hn)
    · exact .inl (.inr ((dvd_neg.2 hn).trans (dvd_of_eq (by ring))))
    · exact .inr (.inr ((dvd_neg.2 hn).trans (dvd_of_eq (by ring))))
  · refine ⟨by simp [hd], ?_⟩
    simp only [hd, neg_dvd]
    rcases hM with rfl | rfl <;> rcases hn with hn | hn
    · exact .inl (.inr (hn.trans (dvd_of_eq (by ring))))
    · exact .inr (.inr hn)
    · exact .inl (.inl (hn.trans (dvd_of_eq (by ring))))
    · exact .inr (.inl ((dvd_neg.2 hn).trans (dvd_of_eq (by ring))))

/-- A two-bridge knot with an irreducible side has two components of characters. -/
theorem ncard_componentIdeals_of_represents {K : Knot} {l : List ℤ}
    (hrep : (denominatorClosure (rationalTangle l)).Represents K.1)
    (hd : 1 < (continuedFractionPair l).2.natAbs) (hside : HasIrreducibleSide l) :
    K.1.IsTwoBridge ∧
      ∀ x : ↥(K.1.sphereImage)ᶜ, (componentIdeals (knotGroup K.1.sphereImage x)).ncard = 2 := by
  refine ⟨⟨l, hrep⟩, fun x => ?_⟩
  obtain ⟨τ, hτ, -, -, hcore, a, b, htop, hρ, hroot⟩ :=
    exists_knotTraceCoordinates_of_represents K hrep hd
  revert x
  rw [← hcore]
  intro x
  have : PathConnectedSpace ↥(tubeCore τ)ᶜ := by
    rw [hcore]; exact K.1.pathConnectedSpace_compl_sphereImage
  set e := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (hτ.torusToCompl (1, 1)) x
  have htop' : Subgroup.closure ({e a, e b} : Set (knotGroup (tubeCore τ) x)) = ⊤ := by
    have hmap := MonoidHom.map_closure e.toMonoidHom ({a, b} : Set _)
    rw [htop, Subgroup.map_top_of_surjective _ e.surjective, Set.image_pair] at hmap
    exact hmap.symm
  refine ncard_componentIdeals_of_side (l := l) (μ := e hτ.meridianClass) htop' (fun ρ => ?_)
    (fun s t hst => ?_) hside
  · rw [← map_mul]
    exact hρ (ρ.comp e.toMonoidHom)
  · obtain ⟨ρ, hs, ht⟩ := hroot s t hst
    refine ⟨ρ.comp e.symm.toMonoidHom, ?_, ?_⟩
    · simpa using hs
    · rw [← map_mul]
      simpa using ht

end Canon.CharacterVariety

end
