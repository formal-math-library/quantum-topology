import Canon.Other.Proofs.Lemmas.DiagramAlgebra.ChebyshevQuantumInteger
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.CapKill
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.JonesWenzlSlide
import Canon.Other.Proofs.Lemmas.Knot.Cable.Grid
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister
import Canon.Other.Proofs.Lemmas.KnotPolynomial.AdequateColoredJones
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Cable.Slide
import Canon.Other.Proofs.Lemmas.KnotPolynomial.CurlCoefficient
import Canon.Other.Proofs.Lemmas.KnotPolynomial.CutDiagram.Kink
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Cable.KinkRemoval
import Canon.Other.Proofs.Lemmas.KnotPolynomial.SmoothingSum.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The coloured bracket at a kink

In the cable of a knot diagram cut next to a kink, decorated with a Jones–Wenzl idempotent, the
kink comes out as a scalar. So the coloured bracket changes by a unit at a first move, and the
coloured Jones polynomial not at all.
-/

noncomputable section

namespace Canon

open CategoryTheory Polynomial LaurentPolynomial

/-- The Chebyshev polynomials do not vanish at the value of a circle. -/
theorem chebyshevS_eval_circleValue_ne_zero (k : ℕ) :
    (Chebyshev.S ℤ[T;T⁻¹] k).eval circleValue ≠ 0 := by
  let q : ℤ[T;T⁻¹]ˣ := (isUnit_T 2).unit
  have hq : ((q⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-2) := by
    rw [← Units.mul_eq_one_iff_inv_eq, IsUnit.unit_spec, ← T_add]
    simp
  intro h0
  rw [show circleValue = -((q : ℤ[T;T⁻¹]) + (q⁻¹ : ℤ[T;T⁻¹]ˣ)) by
    rw [hq, IsUnit.unit_spec, circleValue]; ring, chebyshevS_eval_neg_eq_qInt,
    show qInt q (k + 1 : ℕ) = qNat q (k + 1) by
      rw [qInt, if_pos (Int.natCast_nonneg _), Int.natAbs_natCast]] at h0
  have h := sub_mul_qNat q (k + 1)
  rw [(IsUnit.mul_right_eq_zero (isUnit_one.neg.pow k)).1 h0, mul_zero, eq_comm, sub_eq_zero,
    hq, IsUnit.unit_spec, T_pow, T_pow] at h
  have h2 := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff (2 * (k + 1 : ℕ))) h
  simp only [T_apply] at h2
  rw [if_pos (by ring), if_neg (by omega)] at h2
  exact one_ne_zero h2

namespace TL

variable {R : Type*} [CommRing R] {δ : R} {n : ℕ}

/-- An element killed by the generators sees only the nested cups of an unbent box. -/
theorem comp_unbendHom {f : TLCat.of δ n ⟶ TLCat.of δ n}
    (hf : ∀ i, f ≫ (e δ i : TLCat.of δ n ⟶ TLCat.of δ n) = 0)
    (x : TLCat.of δ 0 ⟶ TLCat.of δ (n + n)) :
    f ≫ unbendHom δ n x = (basis δ 0 (n + n)).repr x (PlanarMatching.nestedCup n) • f := by
  classical
  refine LinearMap.congr_fun (f := (Linear.leftComp R (TLCat.of δ n) f).comp (unbendHom δ n))
    (g := ((basis δ 0 (n + n)).coord (PlanarMatching.nestedCup n)).smulRight f)
    ((basis δ 0 (n + n)).ext fun τ => ?_) x
  rw [LinearMap.comp_apply, Linear.leftComp_apply, LinearMap.smulRight_apply,
    Module.Basis.coord_apply, Module.Basis.repr_self, basis_apply, unbendHom_diagram,
    Finsupp.single_apply]
  split_ifs with h
  · rw [h, PlanarMatching.unbend_nestedCup, diagram_id, Category.comp_id, one_smul]
  · obtain ⟨i, i', -, hi⟩ := PlanarMatching.exists_adjacent_of_ne_id τ.unbend fun h' =>
      h (PlanarMatching.unbend_injective (h'.trans (PlanarMatching.unbend_nestedCup n).symm))
    rw [comp_diagram_eq_zero hf _ hi, zero_smul]

end TL

namespace CutDiagram

variable (K : CutDiagram) {R : Type*} [CommRing R] (a b d : R)

/-- Nothing is left of a cable with no parallels. -/
theorem eval_zero : K.eval a b d 0 (𝟙 (TLCat.of d 0)) = 1 := by
  have : IsEmpty (Fin K.numCrossings × Fin 0 × Fin 0) := ⟨fun x => x.2.1.elim0⟩
  have : IsEmpty (K.CablePoint 0) := ⟨fun x => by
    rcases x with (x | e) | (v | v)
    exacts [isEmptyElim x.1, e.elim, v.elim0, v.elim0]⟩
  rw [← TL.diagram_id, eval, BoxSum.boxEval_diagram, BoxSum.boxSum,
    Finset.eq_empty_of_isEmpty (∅ᶜ : Finset (Fin K.numCrossings × Fin 0 × Fin 0)),
    Finset.powerset_empty, Finset.sum_singleton, BoxSum.circles]
  simp

variable {a b d} {N : ℕ}

/-- The coloured bracket of the closure of a cut diagram is the cable with a Jones–Wenzl
idempotent at the cut. -/
theorem coloredBracket_eq_eval {D : LinkDiagram} (hD : D.IsKnotDiagram)
    (ψ : Fin K.numCrossings ≃ Fin D.numCrossings)
    (hψ : ∀ x, D.edge (Prod.map ψ id x) = Prod.map ψ id (K.closeEdge x))
    (φ : ℤ[T;T⁻¹] →+* R) (ha : φ (T 1) = a) (hb : φ (T (-1)) = b) (hd : φ circleValue = d)
    (hu : ∀ k : ℕ, 1 ≤ k → k < N → IsUnit ((Chebyshev.S R k).eval d)) :
    φ (D.coloredBracket fun _ => (N : ℤ)) = K.eval a b d N (TL.jonesWenzl d N).asHom := by
  have hab : a * b = 1 := by
    rw [← ha, ← hb, ← map_mul, ← T_add, show (1 : ℤ) + -1 = 0 by rfl, T_zero, map_one]
  have hd' : d + a ^ 2 + b ^ 2 = 0 := by
    rw [← ha, ← hb, ← hd, ← map_pow, ← map_pow, ← map_add, ← map_add, circleValue, T_pow, T_pow]
    norm_num
    ring
  have hF : ∀ m, φ (D.cable fun _ => m).kauffmanBracket = K.eval a b d m (𝟙 (TLCat.of d m)) := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [D.cable_zero_kauffmanBracket, map_one, K.eval_zero]
    · have : NeZero m := ⟨hm.ne'⟩
      have hfree : D.numFreeCircles = if K.numCrossings = 0 then 1 else 0 := by
        rw [UnorientedDiagram.IsKnotDiagram.numFreeCircles_eq hD,
          (Fin.equiv_iff_eq.1 ⟨ψ⟩ : K.numCrossings = D.numCrossings)]
      rw [K.eval_id ψ hψ hfree (D.isGridCable_cable m),
        UnorientedDiagram.kauffmanBracket_eq_smoothingSum, UnorientedDiagram.smoothingSum, map_sum]
      simp only [map_mul, map_pow, ha, hb, hd]
  rw [TL.slide_jonesWenzl (K.eval a b d) (fun n p u => K.eval_comp_cupAt p hab hd' u) hu,
    LinkDiagram.coloredBracket_eq_sum_cable hD, Polynomial.sum_def, map_sum,
    ← Chebyshev.map_S (Int.castRingHom R),
    Polynomial.sum_over_range' _ (fun m => by simp) ((Chebyshev.S ℤ (N : ℤ)).natDegree + 1)
      (Nat.lt_succ_of_le Polynomial.natDegree_map_le)]
  rw [Finset.sum_subset (s₂ := Finset.range ((Chebyshev.S ℤ (N : ℤ)).natDegree + 1))
    Polynomial.supp_subset_range_natDegree_succ fun m _ hm => by
      rw [Polynomial.notMem_support_iff.1 hm, map_zero, zero_mul, map_zero]]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, hF, Polynomial.coeff_map,
    show φ (LaurentPolynomial.C ((Chebyshev.S ℤ (N : ℤ)).coeff m)) =
      Int.castRingHom R ((Chebyshev.S ℤ (N : ℤ)).coeff m) from
      RingHom.congr_fun (RingHom.ext_int (φ.comp LaurentPolynomial.C) _) _]

end CutDiagram

namespace LinkDiagram

variable {D D' : LinkDiagram} {c : Fin D.numCrossings} {s : Fin 4}
  {e : Fin D'.numCrossings → Fin D.numCrossings}

/-- A kink multiplies the coloured bracket of a knot diagram by the twist factor of its colour. -/
theorem coloredBracket_eq_of_isKink_nat (hD : D.IsKnotDiagram) (hk : D.IsKink c s)
    (he : D.IsErasure {c} D'.toUnorientedDiagram e) (N : ℕ) :
    (D.coloredBracket fun _ => (N : ℤ)) =
      (-1) ^ N * T (if (s : ℕ) % 2 = 0 then 1 else -1) ^ (N * N + 2 * N) *
        D'.coloredBracket fun _ => (N : ℤ) := by
  set φ := algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) with hφ
  have hinj : Function.Injective φ := IsFractionRing.injective _ _
  have hne : ∀ k : ℕ,
      (Chebyshev.S (FractionRing ℤ[T;T⁻¹]) k).eval (φ circleValue) ≠ 0 := fun k => by
    rw [← Chebyshev.map_S φ, Polynomial.eval_map, Polynomial.eval₂_hom, map_ne_zero_iff _ hinj]
    exact chebyshevS_eval_circleValue_ne_zero k
  have hu : ∀ k : ℕ, 1 ≤ k → k < N →
      IsUnit ((Chebyshev.S (FractionRing ℤ[T;T⁻¹]) k).eval (φ circleValue)) := fun k _ _ =>
    (hne k).isUnit
  have hD' : D'.IsKnotDiagram := he.numComponents_eq.trans hD
  set K := UnorientedDiagram.cutAt hD (c, s + 2)
  set K' := UnorientedDiagram.cutErased hD hk he
  have hrem : CutDiagram.IsKinkRemoval K K' c s e :=
    UnorientedDiagram.isKinkRemoval_cutErased hD hk he
  apply hinj
  rw [map_mul, map_mul, map_pow, map_pow, map_neg, map_one,
    K.coloredBracket_eq_eval hD (Equiv.refl _)
      (fun x => (UnorientedDiagram.closeEdge_cutAt hD x).symm) φ rfl rfl rfl hu,
    K'.coloredBracket_eq_eval hD' (Equiv.refl _)
      (fun x => (UnorientedDiagram.closeEdge_cutErased hD hk he x).symm) φ rfl rfl rfl hu]
  set u := if (s : ℕ) % 2 = 0 then φ (T (-1)) else φ (T 1) with hu₀
  set u' := if (s : ℕ) % 2 = 0 then φ (T 1) else φ (T (-1)) with hu₁
  have huu : u * u' = 1 ∧ φ circleValue + u ^ 2 + u' ^ 2 = 0 := by
    have h1 : φ (T 1) * φ (T (-1)) = 1 := by
      rw [← map_mul, ← T_add, show (1 : ℤ) + -1 = 0 by rfl, T_zero, map_one]
    have h2 : φ circleValue + φ (T 1) ^ 2 + φ (T (-1)) ^ 2 = 0 := by
      rw [← map_pow, ← map_pow, ← map_add, ← map_add, circleValue, T_pow, T_pow]
      norm_num
      ring
    simp only [u, u']
    split_ifs
    · exact ⟨by rw [mul_comm, h1], by linear_combination h2⟩
    · exact ⟨h1, h2⟩
  have hd0 : φ circleValue ^ (N * N) ≠ 0 := pow_ne_zero _ (by simpa using hne 1)
  have key := mul_left_cancel₀ hd0 (hrem.eval_eq (a := φ (T 1)) (b := φ (T (-1)))
    (d := φ circleValue) N (TL.jonesWenzl (φ circleValue) N).asHom)
  have hJ := TL.isJonesWenzl_jonesWenzl hu
  rw [TL.comp_unbendHom (fun i => hJ.e_mul i), map_smul, smul_eq_mul, ← hu₀, ← hu₁,
    BoxSum.curlBox_coeff huu.1 huu.2] at key
  rw [key, hu₁, apply_ite T, apply_ite φ]

/-- A kink multiplies the coloured bracket of a knot diagram by `((-1) ^ N A ^ (N² + 2N))` to
its sign, for every colour. -/
theorem coloredBracket_eq_of_isKink (hD : D.IsKnotDiagram) (hk : D.IsKink c s)
    (he : D.IsErasure {c} D'.toUnorientedDiagram e) (N : ℤ) :
    (D.coloredBracket fun _ => N) =
      LaurentPolynomial.C (N.negOnePow : ℤ) * T (D.sign c * (N * N + 2 * N)) *
        D'.coloredBracket fun _ => N := by
  have hD' : D'.IsKnotDiagram := he.numComponents_eq.trans hD
  have hσ : (if (s : ℕ) % 2 = 0 then (1 : ℤ) else -1) = D.sign c := by
    rw [sign, isPositive_of_isKink hk]
    split_ifs <;> simp_all
  have hnat : ∀ m : ℕ, (D.coloredBracket fun _ => (m : ℤ)) =
      LaurentPolynomial.C ((m : ℤ).negOnePow : ℤ) * T (D.sign c * (m * m + 2 * m)) *
        D'.coloredBracket fun _ => (m : ℤ) := fun m => by
    rw [coloredBracket_eq_of_isKink_nat hD hk he, hσ, T_pow, mul_comm (D.sign c),
      Int.coe_negOnePow_natCast, map_pow, map_neg, map_one]
    push_cast
    rfl
  by_cases hN : 0 ≤ N
  · lift N to ℕ using hN
    exact hnat N
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, N = -(k : ℤ) - 1 := ⟨(-N - 1).toNat, by omega⟩
    have hneg : ∀ E : LinkDiagram, E.IsKnotDiagram →
        (E.coloredBracket fun _ => -(k : ℤ) - 1) = -E.coloredBracket fun _ => (k : ℤ) - 1 := by
      intro E hE
      rw [coloredBracket_eq_sum_cable hE, coloredBracket_eq_sum_cable hE,
        Chebyshev.S_neg_sub_one, Polynomial.sum_def, Polynomial.sum_def, Polynomial.support_neg,
        ← Finset.sum_neg_distrib]
      simp only [Polynomial.coeff_neg, map_neg, neg_mul]
    rw [hneg D hD, hneg D' hD']
    cases k with
    | zero =>
      simp [coloredBracket_eq_sum_cable hD, coloredBracket_eq_sum_cable hD']
    | succ k =>
      have e1 : (-((k + 1 : ℕ) : ℤ) - 1).negOnePow = (k : ℤ).negOnePow := by
        rw [Int.negOnePow_eq_iff, Int.even_iff]
        omega
      rw [show ((k + 1 : ℕ) : ℤ) - 1 = k by push_cast; ring, hnat k, e1,
        show (-((k + 1 : ℕ) : ℤ) - 1) * (-((k + 1 : ℕ) : ℤ) - 1) + 2 * (-((k + 1 : ℕ) : ℤ) - 1) =
          (k : ℤ) * k + 2 * k by push_cast; ring]
      ring

/-- A first move of knot diagrams keeps the coloured Jones polynomial. -/
theorem IsReidemeisterOne.coloredJones_eq (h : D.IsReidemeisterOne D') (hD : D.IsKnotDiagram)
    (n : ℤ) : D.coloredJones n = D'.coloredJones n := by
  obtain ⟨c, s, e, hk, he, hsign⟩ := h
  have hσ : D.sign c = 1 ∨ D.sign c = -1 := by rw [sign]; split_ifs <;> simp
  rw [coloredJones, coloredJones, coloredBracket_eq_of_isKink hD hk he,
    writhe_eq_add_sum he hsign, Finset.sum_singleton]
  have hC : ∀ x y : ℤ,
      LaurentPolynomial.C (x.negOnePow : ℤ) * LaurentPolynomial.C (y.negOnePow : ℤ) =
      (LaurentPolynomial.C ((x + y).negOnePow : ℤ) : ℤ[T;T⁻¹]) := fun x y => by
    rw [← map_mul, ← Units.val_mul, ← Int.negOnePow_add]
  calc LaurentPolynomial.C (((n - 1) * (1 + (D'.writhe + D.sign c))).negOnePow : ℤ) *
        T (-((n ^ 2 - 1) * (D'.writhe + D.sign c))) *
        (LaurentPolynomial.C ((n - 1).negOnePow : ℤ) *
          T (D.sign c * ((n - 1) * (n - 1) + 2 * (n - 1))) *
          D'.coloredBracket fun _ => n - 1) =
      LaurentPolynomial.C (((n - 1) * (1 + (D'.writhe + D.sign c))).negOnePow : ℤ) *
        LaurentPolynomial.C ((n - 1).negOnePow : ℤ) *
        (T (-((n ^ 2 - 1) * (D'.writhe + D.sign c))) *
          T (D.sign c * ((n - 1) * (n - 1) + 2 * (n - 1)))) *
        D'.coloredBracket fun _ => n - 1 := by ring
    _ = _ := by
      rw [hC, ← T_add]
      congr 2
      · congr 2
        rw [Int.negOnePow_eq_iff]
        rcases hσ with h | h <;> rw [h]
        · exact ⟨n - 1, by ring⟩
        · exact ⟨0, by ring⟩
      · congr 1
        ring

end LinkDiagram

end Canon

end
