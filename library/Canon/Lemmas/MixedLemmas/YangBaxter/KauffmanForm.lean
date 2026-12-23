/-
The Dubrovnik form and the Kauffman polynomial.
-/
import Canon.Lemmas.LinkPoly.DubrovnikTwist
import Canon.Lemmas.LinkPoly.KauffmanUnique
import Canon.Lemmas.MixedLemmas.YangBaxter.DubrovnikField

/-!
# The Dubrovnik form and the Kauffman polynomial

The defining properties of the Dubrovnik form of Kauffman's invariant of regular isotopy determine
its values on the diagrams of links.  The form and the two-variable Kauffman polynomial `F`
determine each other: on a diagram of an oriented link with `m ≥ 1` components the Dubrovnik form at
`(a, z)`, corrected by the writhe, is `(-1) ^ (m + 1) F` at `(i a, -i z)`.
-/

open scoped Manifold

open LaurentPolynomial

namespace MixedLemmas.VectorRep

/-- **The Dubrovnik form is determined on link diagrams.**  Two functions with the properties of
the Dubrovnik form of Kauffman's invariant of regular isotopy agree on the diagrams of links with at
least one component. -/
theorem eq_of_isDubrovnik {Λ Λ' : Diagram.PD → ℤ[T;T⁻¹][T;T⁻¹]}
    (hΛ : LinkPoly.IsDubrovnik (isUnit_T 1).unit (C (T 1)) Λ)
    (hΛ' : LinkPoly.IsDubrovnik (isUnit_T 1).unit (C (T 1)) Λ') {m : ℕ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {P : Diagram.PD} {o : P.Orientation} (hm : 1 ≤ m) (hP : P.IsDiagramOfSphere o L) :
    Λ P = Λ' P := by
  refine YangBaxter.laurent_eq_of_forall_eval₂_eq fun _ _ a z _ _ _ _ => ?_
  let i : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
  have hi : (i : ℂ) * i = -1 := Complex.I_mul_I
  have h1 := (hΛ.map (eval₂ (eval₂ (Int.castRingHom ℂ) z) a)).isKauffmanLambda_twist hi
  have h2 := (hΛ'.map (eval₂ (eval₂ (Int.castRingHom ℂ) z) a)).isKauffmanLambda_twist hi
  rw [map_eval₂_unit, eval₂_C, eval₂_T, zpow_one] at h1 h2
  have hc := hP.numComponents_eq
  have hne : 0 < P.numCrossings + P.loops := by
    by_contra h
    have := P.numComponents_eq_zero_iff.2 ⟨by omega, by omega⟩
    omega
  exact (LinkPoly.twistUnit i P).isUnit.mul_left_cancel (h1.eq_of_isPlanar
    (IsRegular.of_ne_zero (neg_ne_zero.2 (mul_ne_zero i.ne_zero z.ne_zero))).left h2 P hP.isPlanar
    hne)

/-- **The Dubrovnik form and the Kauffman polynomial.**  Let `Λ` be a function on diagrams with the
properties of the Dubrovnik form of Kauffman's invariant of regular isotopy, and `K` a function on
oriented diagrams with the properties of the Kauffman polynomial.  For a diagram `(P, o)` of an
oriented link in the 3-sphere with `m ≥ 1` components and for complex units `a` and `z`, the value
of `Λ` at `(a, z)`, corrected by the writhe, is `(-1) ^ (m + 1)` times the value of `K` at
`(i a, -i z)`. -/
theorem zpow_writhe_mul_eq_of_isKauffmanF {Λ : Diagram.PD → ℤ[T;T⁻¹][T;T⁻¹]}
    (hΛ : LinkPoly.IsDubrovnik (isUnit_T 1).unit (C (T 1)) Λ)
    {K : (Σ D : Diagram.PD, D.Orientation) → ℤ[T;T⁻¹][T;T⁻¹]}
    (hK : LinkPoly.IsKauffmanF (isUnit_T 1).unit (C (T 1)) K) {a z a' z' : ℂˣ}
    (ha : (a' : ℂ) = Complex.I * a) (hz : (z' : ℂ) = -Complex.I * z) {m : ℕ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {P : Diagram.PD} {o : P.Orientation} (hm : 1 ≤ m) (hP : P.IsDiagramOfSphere o L) :
    (a : ℂ) ^ (-P.writhe o) * eval₂ (eval₂ (Int.castRingHom ℂ) z) a (Λ P) =
      (-1) ^ (m + 1) * eval₂ (eval₂ (Int.castRingHom ℂ) z') a' (K ⟨P, o⟩) := by
  obtain ⟨Λ₀, hΛ₀, hKΛ⟩ := LinkPoly.isKauffmanF_iff.1 hK
  let i : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
  have hi : (i : ℂ) * i = -1 := Complex.I_mul_I
  have h1 := (hΛ.map (eval₂ (eval₂ (Int.castRingHom ℂ) z) a)).isKauffmanLambda_twist hi
  have h2 := hΛ₀.map (eval₂ (eval₂ (Int.castRingHom ℂ) z') a')
  rw [map_eval₂_unit, eval₂_C, eval₂_T, zpow_one] at h1 h2
  have ha' : a' = i * a := Units.ext ha
  have hz' : (z' : ℂ) = -((i : ℂ) * z) := hz.trans (neg_mul _ _)
  rw [← ha', ← hz'] at h1
  have hc := hP.numComponents_eq
  have hne : 0 < P.numCrossings + P.loops := by
    by_contra h
    have := P.numComponents_eq_zero_iff.2 ⟨by omega, by omega⟩
    omega
  have h3 := h1.eq_of_isPlanar (IsRegular.of_ne_zero z'.ne_zero).left h2 P hP.isPlanar hne
  have hu : eval₂ (eval₂ (Int.castRingHom ℂ) z') a'
      (((isUnit_T 1).unit ^ (-P.writhe o) : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹]) =
      ((a' ^ (-P.writhe o) : ℂˣ) : ℂ) := by
    have h := map_zpow (Units.map ((eval₂ (eval₂ (Int.castRingHom ℂ) z') a' :
      ℤ[T;T⁻¹][T;T⁻¹] →+* ℂ) : ℤ[T;T⁻¹][T;T⁻¹] →* ℂ)) (isUnit_T 1).unit (-P.writhe o)
    rw [map_eval₂_unit] at h
    exact congrArg Units.val h
  have hw : LinkPoly.twistUnit i P = (-1) ^ (m + 1) * i ^ P.writhe o := by
    rw [LinkPoly.twistUnit_eq hi hP.isPlanar o, hc, LinkPoly.writhe_eq_sub, zpow_sub, zpow_natCast,
      zpow_natCast, inv_pow, mul_assoc]
  have h4 : (-1 : ℂ) ^ (m + 1) * (-1) ^ (m + 1) = 1 := by
    rw [← mul_pow]
    norm_num
  have h5 : ((i ^ (-P.writhe o) : ℂˣ) : ℂ) * ((i ^ P.writhe o : ℂˣ) : ℂ) = 1 := by
    rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
  beta_reduce at h3
  rw [hKΛ, map_mul, hu, ← h3, hw, ha', mul_zpow, Units.val_mul, Units.val_mul,
    Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, ← Units.val_zpow_eq_zpow_val]
  generalize eval₂ (eval₂ (Int.castRingHom ℂ) z) a (Λ P) = x
  generalize ((a ^ (-P.writhe o) : ℂˣ) : ℂ) = y
  generalize ((i ^ (-P.writhe o) : ℂˣ) : ℂ) = u at h5 ⊢
  generalize ((i ^ P.writhe o : ℂˣ) : ℂ) = v at h5 ⊢
  linear_combination (-(x * y) * u * v) * h4 - (x * y) * h5

end MixedLemmas.VectorRep
