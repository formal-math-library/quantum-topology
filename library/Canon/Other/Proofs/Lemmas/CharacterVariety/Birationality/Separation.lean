import Canon.Other.Proofs.Lemmas.Analysis.PlaneCurveSheets.Roots
import Canon.Other.Proofs.Lemmas.CharacterVariety.Birationality.PlaneModel
import Mathlib.RingTheory.AdjoinRoot

/-!
# A polynomial function on the fibres of a plane curve

Off finitely many values of the first variable a polynomial on an irreducible plane curve either
separates the points of each fibre or separates no point from all the others of its fibre: it is
the alternative whether the generic root is the only common root of the equation of the curve and
of the difference of the values, over the field of functions of the curve.

## Main results

* `Canon.PlaneCurve.exists_finset_injOn_or_exists_ne`
-/

noncomputable section

open Polynomial
open scoped nonZeroDivisors

namespace Canon.PlaneCurve

/-- A polynomial function on an irreducible plane curve is, off finitely many fibres, injective on
each fibre or takes each of its values there at two points at least. -/
theorem exists_finset_injOn_or_exists_ne {P : ℂ[X][X]} (hP : Irreducible P) (hd : 0 < P.natDegree)
    (q : ℂ[X][X]) :
    ∃ S : Finset ℂ, (∀ m ∉ S, ∀ y z, P.evalEval m y = 0 → P.evalEval m z = 0 →
        q.evalEval m y = q.evalEval m z → y = z) ∨
      ∀ m ∉ S, ∀ y, P.evalEval m y = 0 →
        ∃ z, P.evalEval m z = 0 ∧ z ≠ y ∧ q.evalEval m z = q.evalEval m y := by
  classical
  have : IsDomain (AdjoinRoot P) := AdjoinRoot.isDomain_of_prime hP.prime
  let K := FractionRing (AdjoinRoot P)
  let ι : ℂ[X][X] →+* K := (algebraMap (AdjoinRoot P) K).comp (AdjoinRoot.mk P)
  have hι : ∀ a, ι a = 0 ↔ P ∣ a := fun a =>
    (map_eq_zero_iff _ (IsFractionRing.injective (AdjoinRoot P) K)).trans AdjoinRoot.mk_eq_zero
  have hιC : ∀ r : ℂ[X], r ≠ 0 → ι (C r) ≠ 0 := fun r hr h => by
    have := natDegree_le_of_dvd ((hι _).1 h) (C_ne_zero.2 hr)
    rw [natDegree_C] at this
    omega
  -- identities over the field of functions hold at the points of the curve
  have hev : ∀ m y, P.evalEval m y = 0 → ∀ a b : ℂ[X][X][X], a.map ι = b.map ι →
      a.map (evalEvalRingHom m y) = b.map (evalEvalRingHom m y) := by
    intro m y hy a b hab
    ext i
    have h := congrArg (fun p => p.coeff i) hab
    simp only [coeff_map, ← sub_eq_zero (a := ι (a.coeff i)), ← map_sub, hι] at h
    obtain ⟨c, hc⟩ := h
    rw [coeff_map, coeff_map, ← sub_eq_zero, ← map_sub, hc, map_mul,
      show evalEvalRingHom m y P = 0 from hy, zero_mul]
  -- a polynomial over the field has a multiple by a function of `m` that lifts
  have hclear : ∀ p : K[X], ∃ (p₀ : ℂ[X][X][X]) (r : ℂ[X]), r ≠ 0 ∧
      p₀.map ι = C (ι (C r)) * p := fun p => by
    obtain ⟨b, hb, hbp⟩ := IsLocalization.integerNormalization_spec (AdjoinRoot P)⁰ p
    obtain ⟨b₀, rfl⟩ := AdjoinRoot.mk_surjective b
    obtain ⟨p₁, hp₁⟩ := Polynomial.map_surjective _ (AdjoinRoot.mk_surjective (g := P))
      (IsLocalization.integerNormalization (AdjoinRoot P)⁰ p)
    obtain ⟨u, v, r, hr, huv⟩ := exists_mul_add_mul_eq_C hP hd
      fun h => nonZeroDivisors.ne_zero hb (AdjoinRoot.mk_eq_zero.2 h)
    have hvr : ι v * ι b₀ = ι (C r) := by
      rw [← huv, map_add, map_mul, map_mul, (hι P).2 dvd_rfl, mul_zero, zero_add]
    refine ⟨C v * p₁, r, hr, ?_⟩
    rw [Polynomial.map_mul, map_C, ← hvr, map_mul C, mul_assoc]
    congr 1
    rw [← Polynomial.map_map, hp₁, hbp, Algebra.smul_def]
    rfl
  -- the equation of the curve and the difference of the values, in a second root
  set θ : K := ι X
  set P₃ : ℂ[X][X][X] := P.map C
  set q₃ : ℂ[X][X][X] := q.map C - C q
  set F : K[X] := Polynomial.map ι P₃ with hF
  set Q : K[X] := Polynomial.map ι q₃ with hQ
  have hsub : ∀ a : ℂ[X][X], ((a.map C).map ι).eval θ = ι a := fun a => by
    rw [Polynomial.map_map, eval_map, ← hom_eval₂, eval₂_C_X]
  have hFθ : F.IsRoot θ := by rw [IsRoot, hF, hsub]; exact (hι P).2 dvd_rfl
  have hQθ : Q.IsRoot θ := by
    rw [IsRoot, hQ, Polynomial.map_sub, map_C, eval_sub, eval_C, hsub, sub_self]
  -- the values of these two at a point
  have hcomp : ∀ m y : ℂ, (evalEvalRingHom m y).comp C = evalRingHom m := fun m y =>
    RingHom.ext fun c => by simp
  have hPev : ∀ m y z : ℂ, (P₃.map (evalEvalRingHom m y)).eval z = P.evalEval m z :=
    fun m y z => by
      rw [Polynomial.map_map, hcomp, ← evalEval_eq_eval_map]
  have hqev : ∀ m y z : ℂ,
      (q₃.map (evalEvalRingHom m y)).eval z = q.evalEval m z - q.evalEval m y := fun m y z => by
    rw [Polynomial.map_sub, Polynomial.map_map, hcomp, map_C, eval_sub, eval_C,
      ← evalEval_eq_eval_map, coe_evalEvalRingHom]
  -- the common divisor with the generic root
  set g := EuclideanDomain.gcd F Q with hg
  have hgθ : g.IsRoot θ := dvd_iff_isRoot.1 (EuclideanDomain.dvd_gcd
    (dvd_iff_isRoot.2 hFθ) (dvd_iff_isRoot.2 hQθ))
  have hg0 : g ≠ 0 := fun h => by
    have hF0 := (EuclideanDomain.gcd_eq_zero_iff.1 h).1
    rw [hF, Polynomial.map_map] at hF0
    obtain ⟨i, hi⟩ : ∃ i, P.coeff i ≠ 0 := ⟨_, leadingCoeff_ne_zero.2 hP.ne_zero⟩
    exact hιC _ hi (by simpa [coeff_map] using congrArg (fun p => p.coeff i) hF0)
  have hn : 1 ≤ g.natDegree :=
    (natDegree_X_sub_C θ).ge.trans (natDegree_le_of_dvd (dvd_iff_isRoot.2 hgθ) hg0)
  rcases hn.eq_or_lt with hn | hn
  · -- the generic root is the only common one
    obtain ⟨c, hc⟩ := dvd_iff_isRoot.2 hgθ
    obtain ⟨hX0, hc0⟩ := ne_zero_and_ne_zero_of_mul (hc ▸ hg0)
    rw [hc, natDegree_mul hX0 hc0, natDegree_X_sub_C] at hn
    rw [eq_C_of_natDegree_eq_zero (p := c) (by omega)] at hc hc0
    set k := c.coeff 0
    have hk0 : k ≠ 0 := fun h => hc0 (by rw [h, C_0])
    obtain ⟨u₀, r, hr, hu⟩ := hclear (C k⁻¹ * EuclideanDomain.gcdA F Q)
    obtain ⟨v₀, s, hs, hv⟩ := hclear (C k⁻¹ * EuclideanDomain.gcdB F Q)
    refine ⟨(r * s).roots.toFinset, .inl fun m hm y z hy hz hyz => ?_⟩
    rw [Multiset.mem_toFinset, mem_roots (mul_ne_zero hr hs), IsRoot, eval_mul] at hm
    have hid : (C (C r * C s) * (X - C X) : ℂ[X][X][X]).map ι =
        (P₃ * u₀ * C (C s) + q₃ * v₀ * C (C r)).map ι := by
      have hgab := (EuclideanDomain.gcd_eq_gcd_ab F Q)
      rw [← hg, hc] at hgab
      have hXC : X - C θ = C k⁻¹ * ((X - C θ) * C k) := by
        rw [mul_left_comm, ← C_mul, inv_mul_cancel₀ hk0, C_1, mul_one]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, map_X, map_C,
        map_mul, ← hF, ← hQ, hu, hv]
      rw [show ι X = θ from rfl, hXC, hgab]
      ring
    have h := congrArg (eval z) (hev m y hy _ _ hid)
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, map_X, map_C,
      eval_add, eval_mul, eval_sub, eval_X, eval_C, hPev, hqev, hz, hyz, sub_self,
      zero_mul, add_zero, coe_evalEvalRingHom, evalEval_C, evalEval_X, map_mul] at h
    exact (sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hm)).symm
  · -- every point has a companion
    set g' := g * C g.leadingCoeff⁻¹
    have hmon : g'.Monic := monic_mul_leadingCoeff_inv hg0
    have hdeg : g'.natDegree = g.natDegree := natDegree_mul_C (inv_ne_zero
      (leadingCoeff_ne_zero.2 hg0))
    have hdvd : ∀ p, g ∣ p → g' ∣ p := fun p h =>
      (Associated.dvd_iff_dvd_left ⟨(Units.mk0 _ (inv_ne_zero (leadingCoeff_ne_zero.2 hg0))).map
        C.toMonoidHom, rfl⟩).1 h
    obtain ⟨u, hu⟩ := hdvd F (EuclideanDomain.gcd_dvd_left F Q)
    obtain ⟨v, hv⟩ := hdvd Q (EuclideanDomain.gcd_dvd_right F Q)
    obtain ⟨g₀, r, hr, hgl⟩ := hclear g'
    obtain ⟨u₀, s, hs, hul⟩ := hclear u
    obtain ⟨v₀, t, ht, hvl⟩ := hclear v
    obtain ⟨S₀, hS₀⟩ := exists_finset_regular hP hd
    refine ⟨S₀ ∪ (r * s * t).roots.toFinset, .inr fun m hm y hy => ?_⟩
    rw [Finset.mem_union, not_or, Multiset.mem_toFinset,
      mem_roots (mul_ne_zero (mul_ne_zero hr hs) ht), IsRoot, eval_mul, eval_mul] at hm
    obtain ⟨hm₀, hm₁⟩ := hm
    simp only [mul_eq_zero, not_or] at hm₁
    obtain ⟨hlc, hsimple⟩ := hS₀ m hm₀
    have hid₁ : (C (C r * C s) * P₃ : ℂ[X][X][X]).map ι = (g₀ * u₀).map ι := by
      simp only [Polynomial.map_mul, map_C, map_mul, ← hF, hu, hgl, hul]
      ring
    have hid₂ : (C (C r * C t) * q₃ : ℂ[X][X][X]).map ι = (g₀ * v₀).map ι := by
      simp only [Polynomial.map_mul, map_C, map_mul, ← hQ, hv, hgl, hvl]
      ring
    set G := g₀.map (evalEvalRingHom m y)
    -- the specialised divisor keeps its degree
    have hGn : G.coeff g'.natDegree = r.eval m := by
      have h := congrArg (fun p => p.coeff g'.natDegree) hgl
      rw [coeff_map, coeff_C_mul, hmon.coeff_natDegree, mul_one, ← sub_eq_zero, ← map_sub,
        hι] at h
      obtain ⟨c, hc⟩ := h
      rw [coeff_map, ← sub_eq_zero, show r.eval m = evalEvalRingHom m y (C r) by simp,
        ← map_sub, hc, map_mul, show evalEvalRingHom m y P = 0 from hy, zero_mul]
    have hG0 : G ≠ 0 := fun h => hm₁.1.1 (by rw [← hGn, h, coeff_zero])
    have hGdeg : 2 ≤ G.natDegree :=
      le_trans (by omega) (le_natDegree_of_ne_zero (hGn.trans_ne hm₁.1.1))
    have h₁ := hev m y hy _ _ hid₁
    have h₂ := hev m y hy _ _ hid₂
    simp only [Polynomial.map_mul, map_C, map_mul, coe_evalEvalRingHom, evalEval_C] at h₁ h₂
    set Pm := P₃.map (evalEvalRingHom m y) with hPm
    have hPm' : Pm = P.map (evalRingHom m) := by rw [hPm, Polynomial.map_map, hcomp]
    have hle : G.roots ≤ Pm.roots := by
      have h0 : Pm ≠ 0 := hPm' ▸ map_evalRingHom_ne_zero hlc
      rw [← roots_C_mul Pm (mul_ne_zero hm₁.1.1 hm₁.1.2), map_mul, h₁]
      exact roots.le_of_dvd (by rw [← h₁]; simp [hm₁.1.1, hm₁.1.2, h0]) (dvd_mul_right _ _)
    have hnd : G.roots.Nodup :=
      Multiset.nodup_of_le hle (hPm' ▸ nodup_roots_map hlc hsimple)
    obtain ⟨z, hz, hzy⟩ : ∃ z ∈ G.roots, z ≠ y := by
      by_contra! h
      have hcard : Multiset.card G.roots ≤ 1 :=
        Multiset.card_le_card (t := {y}) ((Multiset.le_iff_subset hnd).2
          fun a ha => Multiset.mem_singleton.2 (h a ha))
      rw [IsAlgClosed.card_roots_eq_natDegree] at hcard
      omega
    have hz' : (g₀.map (evalEvalRingHom m y)).eval z = 0 := (mem_roots hG0).1 hz
    refine ⟨z, ?_, hzy, ?_⟩
    · have := congrArg (eval z) h₁
      simpa [eval_mul, hz', hPev, hPm, hm₁.1.1, hm₁.1.2] using this
    · have := congrArg (eval z) h₂
      simpa [eval_mul, hz', hqev, hm₁.1.1, hm₁.2, sub_eq_zero] using this

end Canon.PlaneCurve

end
