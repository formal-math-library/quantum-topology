/-
The Euler characteristic of reduced triply graded homology of links.
-/
import Canon.Lemmas.Soergel.Yified.ReducedRanks
import Canon.Lemmas.Soergel.EulerHomfly
import Canon.Lemmas.PlaneCurve.LinkBraid

/-!
# The Euler characteristic of reduced homology is the reduced HOMFLY-PT series

The ranks of the pieces of reduced homology come in pairs as first differences of those of triply
graded homology, whose Euler characteristic is the unreduced HOMFLY-PT invariant in the variable
`a`.  The substitution `a ↦ -a⁻¹` passes from that normalisation to the one of reduced homology,
and the difference removes the factor of the unknot.  So the Euler characteristic of the reduced
homology at any base point of any braid word is the reduced series of the closure.

## Main results

* `Soergel.finsum_finrank_reducedPiece_eq`: the ranks of reduced homology reindexed by tridegrees.
* `Homfly.coeff_reducedSeries_eq_negInvert`: the reduced series from the polynomial of a diagram.
* `Soergel.finsum_negOnePow_finrank_reducedPiece_eq_reducedSeries`: the Euler characteristic.
-/

noncomputable section

open scoped Manifold
open LaurentPolynomial (T C)

namespace Soergel

/-- The substitution `a ↦ -a⁻¹` in `ℤ[a, a⁻¹]`. -/
def negInvert : LaurentPolynomial ℤ →+* LaurentPolynomial ℤ :=
  LaurentPolynomial.eval₂ (Int.castRingHom _) (-(LaurentPolynomial.isUnit_T (R := ℤ) (-1)).unit)

theorem negInvert_T (n : ℤ) :
    negInvert (T n) = (n.negOnePow : ℤ) • (T (-n) : LaurentPolynomial ℤ) := by
  have key : ∀ n : ℤ, (((LaurentPolynomial.isUnit_T (R := ℤ) (-1)).unit ^ n :
      (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = T (-n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [zpow_add_one, Units.val_mul, ih, IsUnit.unit_spec, ← LaurentPolynomial.T_add, neg_add]
    | pred n ih =>
      rw [zpow_sub_one, Units.val_mul, ih]
      refine (Units.mul_inv_eq_iff_eq_mul _).2 ?_
      rw [IsUnit.unit_spec, ← LaurentPolynomial.T_add]
      congr 1
      ring
  rw [negInvert, LaurentPolynomial.eval₂_T]
  rcases Int.even_or_odd n with h | h
  · rw [h.neg_zpow, key, Int.negOnePow_even n h, Units.val_one, one_smul]
  · rw [h.neg_zpow, Units.val_neg, key, Int.negOnePow_odd n h, Units.val_neg, Units.val_one,
      neg_smul, one_smul]

theorem negInvert_T_one : negInvert (T 1) = -T (-1) := by
  rw [negInvert_T, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_smul, one_smul]

theorem negInvert_T_neg_one : negInvert (T (-1)) = -T 1 := by
  rw [negInvert_T, Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_smul,
    one_smul, neg_neg]

end Soergel

namespace Homfly

open Soergel LinkPoly

/-- The reduced series of a link that is a closed braid is the value at `q - q⁻¹` of the
polynomial of the closure diagram, with `-a⁻¹` for `a`. -/
theorem coeff_reducedSeries_eq_negInvert {s n : ℕ} {w : List (Fin (s - 1) × Bool)}
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n.succ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ}
    (h : Braid.IsClosure (Braid.BraidGroup.mk s (FreeGroup.mk w)) K) (hL : K.toSphere.Equivalent L)
    {u : (LaurentSeries (LaurentPolynomial ℤ))ˣ}
    (hu : (u : LaurentSeries (LaurentPolynomial ℤ)) =
      HahnSeries.single 1 1 - HahnSeries.single (-1) 1) (j : ℤ) :
    (reducedSeries L).coeff j = negInvert ((LaurentPolynomial.eval₂ HahnSeries.C u
      (homflyPT (Braid.closureDiagram w) (Braid.closureOrientation w))).coeff j) := by
  let a₀ : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ :=
    Units.map (C : LaurentPolynomial ℤ →+* LaurentPolynomial (LaurentPolynomial ℤ)).toMonoidHom
    (LaurentPolynomial.isUnit_T 1).unit
  let z₀ : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ :=
    -(LaurentPolynomial.isUnit_T (R := LaurentPolynomial ℤ) 1).unit
  let ψ : LaurentPolynomial (LaurentPolynomial ℤ) →+* LaurentPolynomial (LaurentPolynomial ℤ) :=
    LaurentPolynomial.eval₂ (C.comp negInvert) z₀
  have hmap := (isHomflyPT_homflyPT (a := a₀) rfl).map ψ
  have ha : Units.map
      (ψ : LaurentPolynomial (LaurentPolynomial ℤ) →* LaurentPolynomial (LaurentPolynomial ℤ))
        a₀ = -laurentV⁻¹ := by
    refine Units.ext ?_
    show ψ (C (T 1)) = -(laurentV⁻¹).val
    rw [show (laurentV⁻¹).val = C (T (-1)) from rfl]
    simp only [ψ, LaurentPolynomial.eval₂_C, RingHom.comp_apply, negInvert_T_one, map_neg]
  have hz : ψ (T 1) = -T 1 := by
    simp only [ψ, LaurentPolynomial.eval₂_T, zpow_one, z₀, Units.val_neg, IsUnit.unit_spec]
  rw [ha, hz] at hmap
  have hF : IsHomflyPT laurentV⁻¹ (T 1) (fun X => ψ (homflyPT X.1 X.2)) :=
    ⟨hmap.invariant, hmap.unknot, fun Dp Dm D0 hp hs => by
      have e := hmap.skein Dp Dm D0 hp hs
      rw [show (-laurentV⁻¹ : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ)⁻¹ = -laurentV by
          refine inv_eq_of_mul_eq_one_right (Units.ext ?_)
          rw [Units.val_mul, Units.val_neg, Units.val_neg, neg_mul_neg, Units.inv_mul,
            Units.val_one],
        Units.val_neg, Units.val_neg] at e
      rw [inv_inv]
      linear_combination -e⟩
  let χ : LaurentSeries (LaurentPolynomial ℤ) →+* LaurentSeries (LaurentPolynomial ℤ) :=
    { toFun := fun x => x.map negInvert
      map_one' := HahnSeries.map_one negInvert.toMonoidWithZeroHom
      map_mul' := fun _ _ => HahnSeries.map_mul negInvert.toNonUnitalRingHom
      map_zero' := by ext a : 2; simp
      map_add' := fun _ _ => HahnSeries.map_add negInvert.toAddMonoidHom }
  have hχ : ∀ (i : ℤ) (x : LaurentPolynomial ℤ),
      χ (HahnSeries.single i x) = HahnSeries.single i (negInvert x) := fun i x =>
    HahnSeries.map_single negInvert.toZeroHom
  let e : LaurentPolynomial (LaurentPolynomial ℤ) →+* LaurentSeries (LaurentPolynomial ℤ) :=
    LaurentPolynomial.eval₂ HahnSeries.C qInvSubQ
  have heq : Units.map χ.toMonoidHom u = Units.map e.toMonoidHom z₀ := by
    refine Units.ext ?_
    show χ u = e (z₀ : LaurentPolynomial (LaurentPolynomial ℤ))
    rw [hu, map_sub, hχ, hχ, map_one]
    simp only [e, z₀, Units.val_neg, map_neg, IsUnit.unit_spec, LaurentPolynomial.eval₂_T, zpow_one]
    simp [qInvSubQ]
  have hall : ∀ p : LaurentPolynomial (LaurentPolynomial ℤ),
      e (ψ p) = χ (LaurentPolynomial.eval₂ HahnSeries.C u p) := by
    intro p
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | C_mul_T i x =>
      have hi : e ((z₀ ^ i : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ) :
          LaurentPolynomial (LaurentPolynomial ℤ)) =
          χ ((u ^ i : (LaurentSeries (LaurentPolynomial ℤ))ˣ) : LaurentSeries _) := by
        refine (show ((Units.map e.toMonoidHom (z₀ ^ i) : (LaurentSeries (LaurentPolynomial ℤ))ˣ) :
            LaurentSeries (LaurentPolynomial ℤ)) = (Units.map χ.toMonoidHom (u ^ i)).val from ?_)
        rw [map_zpow, map_zpow, heq]
      have hx : e (C (negInvert x)) = χ (HahnSeries.C x) := by
        rw [HahnSeries.C_apply, hχ, ← HahnSeries.C_apply]
        exact LaurentPolynomial.eval₂_C _ _ _
      have h1 : ψ (C x * T i) =
          C (negInvert x) * ((z₀ ^ i : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ) :
            LaurentPolynomial (LaurentPolynomial ℤ)) :=
        LaurentPolynomial.eval₂_C_mul_T _ _ _ _
      rw [h1, map_mul, hx, hi, LaurentPolynomial.eval₂_C_mul_T, map_mul]
  rw [reducedSeries, h.polynomial_eq_closureDiagram hL hF]
  refine (congrArg (fun x : LaurentSeries (LaurentPolynomial ℤ) => x.coeff j) (hall _)).trans ?_
  rfl

end Homfly

namespace Soergel

variable {k : Type} [Field k] [CharZero k] {n : ℕ} (w : List (Fin (n - 1) × Bool)) (r : Fin n)

omit [CharZero k] in
/-- The ranks of reduced homology in one quantum degree, summed with signs, are those of the
tridegrees at the base point. -/
theorem finsum_finrank_reducedPiece_eq {e : ℤ} (he : Multiplicative.toAdd
      (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w))) = e) (q : ℤ) :
    ∑ᶠ x : ℤ × ℤ, ((x.2.negOnePow : ℤ) * Module.finrank k ↥(reducedPiece k n w r x.1 q x.2)) •
        (T x.1 : LaurentPolynomial ℤ) =
      ∑ᶠ y : ℤ × ℤ, (((y.1 - y.2 + e).negOnePow : ℤ) * Module.finrank k
        ↥((rouquierEH k n w).basepointPiece (Finset.univ.erase r) r
          (q - 2 * y.1 - n + 1) y.1 y.2)) • (T (2 * y.1 - n + e + 1) : LaurentPolynomial ℤ) := by
  let g : ℤ × ℤ → ℤ × ℤ := fun y => (2 * y.1 - n + e + 1, y.1 - y.2 + e)
  have hg : Function.Injective g := fun y y' h => by
    simp only [g, Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)
  let F : ℤ × ℤ → LaurentPolynomial ℤ := fun x =>
    ((x.2.negOnePow : ℤ) * Module.finrank k ↥(reducedPiece k n w r x.1 q x.2)) • T x.1
  have hsupp : Function.support F ⊆ Set.range g := fun x hx => by
    by_contra hc
    refine hx ?_
    have hbot : reducedPiece k n w r x.1 q x.2 = ⊥ := by
      refine eq_bot_iff.2 (iSup_le fun a' => iSup_le fun j => iSup_le fun b => iSup_le fun h1 =>
        iSup_le fun h2 => iSup_le fun h3 => absurd ⟨(j, b), ?_⟩ hc)
      rw [he] at h1 h3
      exact Prod.ext h1 h3
    change ((x.2.negOnePow : ℤ) * (Module.finrank k ↥(reducedPiece k n w r x.1 q x.2) : ℤ)) •
      (T x.1 : LaurentPolynomial ℤ) = 0
    rw [hbot, finrank_bot, Nat.cast_zero, mul_zero, zero_smul]
  show ∑ᶠ x, F x = _
  rw [← finsum_mem_univ, finsum_mem_inter_support_eq' F Set.univ (Set.range g)
    (fun x hx => iff_of_true (Set.mem_univ x) (hsupp hx)), finsum_mem_range hg]
  refine finsum_congr fun y => ?_
  dsimp only [F, g]
  rw [reducedPiece_eq_basepointPiece r he (a' := q - 2 * y.1 - n + 1) (j := y.1) (b := y.2)
    rfl (by ring) rfl]

/-- **The Euler characteristic of reduced homology is the reduced HOMFLY-PT series.**  For a
braid word with a base point whose closure is equivalent to the link `L`, and each quantum degree
`j`, the sum over the degrees `(i, t)` of `(-1)^t a^i` times the rank of reduced homology in degree
`(i, j, t)` is the coefficient of `q^j` in the reduced series of `L`. -/
theorem finsum_negOnePow_finrank_reducedPiece_eq_reducedSeries {s m : ℕ}
    (w : List (Fin (s - 1) × Bool)) (r : Fin s)
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m.succ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m.succ}
    (hcl : Braid.IsClosure (Braid.BraidGroup.mk s (FreeGroup.mk w)) K)
    (hL : K.toSphere.Equivalent L) (q : ℤ) :
    ∑ᶠ x : ℤ × ℤ, ((x.2.negOnePow : ℤ) * Module.finrank ℚ ↥(reducedPiece ℚ s w r x.1 q x.2)) •
        (T x.1 : LaurentPolynomial ℤ) = (Homfly.reducedSeries L).coeff q := by
  obtain ⟨e, he⟩ : ∃ e : ℤ, Multiplicative.toAdd
      (Braid.BraidGroup.exponentSum s (Braid.BraidGroup.mk s (FreeGroup.mk w))) = e := ⟨_, rfl⟩
  obtain ⟨-, hsupp, hbdd⟩ := finite_tripleHomology_rouquierEH (K := ℚ) w
  -- no default value is taken by the Euler characteristic of the triply graded homology
  have hb : BddBelow (Function.support (eulerCoeff (rouquierEH ℚ s w) e)) := by
    obtain ⟨c, hc⟩ := hbdd
    refine ⟨c + s, fun i hi => ?_⟩
    by_contra hlt
    refine hi (finsum_eq_zero_of_forall_eq_zero fun x => ?_)
    have : Subsingleton (tripleHomology (rouquierEH ℚ s w) x.1 (i - s) x.2) := by
      by_contra hn
      have := hc ⟨x.1, x.2, not_subsingleton_iff_nontrivial.mp hn⟩
      omega
    rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero, zero_smul]
  have hcoef : ∀ i : ℤ, (braidEulerCharacteristic s w).coeff i =
      eulerCoeff (rouquierEH ℚ s w) e i := fun i => by
    rw [braidEulerCharacteristic, eulerCharacteristic, he, dif_pos hb,
      HahnSeries.coeff_ofSuppBddBelow]
  simp only [eulerCoeff] at hcoef
  let u : (LaurentSeries (LaurentPolynomial ℤ))ˣ := -Homfly.qInvSubQ
  have hu : (u : LaurentSeries (LaurentPolynomial ℤ)) =
      HahnSeries.single 1 1 - HahnSeries.single (-1) 1 := by
    show -Homfly.qInvSubQ.val = _
    exact neg_sub _ _
  have hmul : (u : LaurentSeries (LaurentPolynomial ℤ)) * braidEulerCharacteristic s w = _ :=
    eulerCharacteristic_rouquierEH_mul_eq_homflyPT (Nat.one_le_of_lt r.2) w u hu
  -- the ranks of triply graded homology with signs and powers of `a`, by `(j, b)`
  let h : ℤ → ℤ × ℤ → ℤ := fun p y =>
    Module.finrank ℚ (tripleHomology (rouquierEH ℚ s w) ((s : ℤ) - y.1) p y.2)
  let U : ℤ → ℤ × ℤ → LaurentPolynomial ℤ := fun p y =>
    (((y.1 - y.2 + e).negOnePow : ℤ) * h p y) • T (2 * y.1 - s + e)
  have hUfin : ∀ p, (Function.support (U p)).Finite := fun p => by
    refine ((hsupp p).image fun x => ((s : ℤ) - x.1, x.2)).subset fun y hy => ?_
    refine ⟨((s : ℤ) - y.1, y.2), ?_, by simp⟩
    show Nontrivial (tripleHomology (rouquierEH ℚ s w) ((s : ℤ) - y.1) p y.2)
    refine not_subsingleton_iff_nontrivial.1 fun h0 => hy ?_
    simp [U, h, Module.finrank_zero_of_subsingleton]
  have hU : ∀ i : ℤ, negInvert ((braidEulerCharacteristic s w).coeff i) = ∑ᶠ y, U (i - s) y := by
    intro i
    rw [hcoef, map_finsum negInvert ((hsupp (i - s)).subset fun x hx => by
      by_contra hn
      have := not_nontrivial_iff_subsingleton.1 hn
      exact hx (by simp [Module.finrank_zero_of_subsingleton]))]
    rw [← finsum_comp_equiv ((Equiv.subLeft (s : ℤ)).prodCongr (Equiv.refl ℤ))]
    refine finsum_congr fun y => ?_
    rw [show ((Equiv.subLeft (s : ℤ)).prodCongr (Equiv.refl ℤ)) y = ((s : ℤ) - y.1, y.2) from rfl]
    show negInvert _ = U (i - s) y
    rw [map_zsmul, negInvert_T, smul_smul]
    simp only [U, h]
    have hs : (((s : ℤ) - y.1 + y.2).negOnePow : ℤ) *
        ((2 * ((s : ℤ) - y.1) - s - e).negOnePow : ℤ) = ((y.1 - y.2 + e).negOnePow : ℤ) := by
      rw [← Units.val_mul, ← Int.negOnePow_add, Units.val_inj, Int.negOnePow_eq_iff]
      exact ⟨(s : ℤ) - 2 * y.1 + y.2 - e, by ring⟩
    rw [show -(2 * ((s : ℤ) - y.1) - s - e) = 2 * y.1 - s + e by ring, ← hs]
    congr 1
    ring
  -- the ranks of reduced homology, by `(j, b)`
  let D : ℤ × ℤ → LaurentPolynomial ℤ := fun y =>
    (((y.1 - y.2 + e).negOnePow : ℤ) * Module.finrank ℚ
      ↥((rouquierEH ℚ s w).basepointPiece (Finset.univ.erase r) r (q - 2 * y.1 - s + 1) y.1 y.2)) •
      T (2 * y.1 - s + e + 1)
  let σ : ℤ × ℤ ≃ ℤ × ℤ := (Equiv.subRight (1 : ℤ)).prodCongr (Equiv.refl ℤ)
  have hD : ∀ y, U (q + 1 - s) y - U (q - 1 - s) y = T (-1) * D y - T 1 * D (σ y) := by
    intro y
    have hr := finrank_basepointPiece_sub_eq (k := ℚ) w r (q + 1 - s - 2 * y.1) y.1 y.2
    rw [show q + 1 - (s : ℤ) - 2 * y.1 + 2 * y.1 = q + 1 - s by ring,
      show q + 1 - (s : ℤ) - 2 = q - 1 - s by ring] at hr
    simp only [U, h, D, σ, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, Equiv.subRight_apply]
    rw [show q - 2 * y.1 - (s : ℤ) + 1 = q + 1 - s - 2 * y.1 by ring,
      show q - 2 * (y.1 - 1) - (s : ℤ) + 1 = q + 1 - s - 2 * y.1 + 2 by ring,
      show y.1 - 1 - y.2 + e = y.1 - y.2 + e - 1 by ring,
      mul_smul_comm, mul_smul_comm, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add,
      show -1 + (2 * y.1 - (s : ℤ) + e + 1) = 2 * y.1 - s + e by ring,
      show 1 + (2 * (y.1 - 1) - (s : ℤ) + e + 1) = 2 * y.1 - s + e by ring, ← sub_smul, ← sub_smul,
      Int.negOnePow_sub, Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one, ← mul_sub,
      hr]
    congr 1
    ring
  have hDfin : (Function.support D).Finite := by
    refine ((hUfin (q + 1 - s))).subset fun y hy => ?_
    have hb : (rouquierEH ℚ s w).basepointPiece (Finset.univ.erase r) r
        (q - 2 * y.1 - s + 1) y.1 y.2 ≠ ⊥ := fun h0 => hy (by
      change ((_ : ℤ) * (Module.finrank ℚ ↥((rouquierEH ℚ s w).basepointPiece (Finset.univ.erase r)
        r (q - 2 * y.1 - s + 1) y.1 y.2) : ℤ)) • (T _ : LaurentPolynomial ℤ) = 0
      rw [h0, finrank_bot, Nat.cast_zero, mul_zero, zero_smul])
    have hn := nontrivial_tripleHomology_of_basepointPiece_ne_bot w r hb
    rw [show q - 2 * y.1 - (s : ℤ) + 1 + 2 * y.1 = q + 1 - s by ring] at hn
    have hfin : Module.Finite ℚ
        (tripleHomology (rouquierEH ℚ s w) ((s : ℤ) - y.1) (q + 1 - s) y.2) :=
      (finite_tripleHomology_rouquierEH (K := ℚ) w).1 _ _ _
    have hpos : 0 < h (q + 1 - s) y := Int.natCast_pos.2 Module.finrank_pos
    refine smul_ne_zero (mul_ne_zero (Units.ne_zero _) hpos.ne') ?_
    exact (LaurentPolynomial.isUnit_T _).ne_zero
  -- both sides of `(q - q⁻¹) χ = (a - a⁻¹) P`, with `-a⁻¹` for `a`
  have key : (T (-1) - T 1) * ∑ᶠ y, D y = (T (-1) - T 1) * (Homfly.reducedSeries L).coeff q := by
    have hσ : (Function.support fun y => T 1 * D (σ y)).Finite :=
      (hDfin.preimage σ.injective.injOn).subset fun y hy => right_ne_zero_of_mul hy
    calc (T (-1) - T 1) * ∑ᶠ y, D y
        = (∑ᶠ y, T (-1) * D y) - ∑ᶠ y, T 1 * D (σ y) := by
          rw [sub_mul, mul_finsum D (T (-1)), mul_finsum D (T 1),
            finsum_comp_equiv σ (f := fun y => T 1 * D y)]
      _ = ∑ᶠ y, (U (q + 1 - s) y - U (q - 1 - s) y) := by
          rw [← finsum_sub_distrib (hDfin.subset fun y hy => right_ne_zero_of_mul hy) hσ]
          exact finsum_congr fun y => (hD y).symm
      _ = negInvert ((braidEulerCharacteristic s w).coeff (q + 1)) -
            negInvert ((braidEulerCharacteristic s w).coeff (q - 1)) := by
          rw [finsum_sub_distrib (hUfin _) (hUfin _), hU, hU]
      _ = (T (-1) - T 1) * (Homfly.reducedSeries L).coeff q := by
          rw [Homfly.coeff_reducedSeries_eq_negInvert hcl hL hu q]
          have hq := congrArg (fun x : LaurentSeries (LaurentPolynomial ℤ) => negInvert (x.coeff q))
            hmul
          simp only [hu, sub_mul, HahnSeries.coeff_sub, HahnSeries.coeff_single_mul, one_mul,
            map_sub, HahnSeries.C_apply, map_mul,
            negInvert_T_one, negInvert_T_neg_one, sub_neg_eq_add] at hq
          rw [sub_zero] at hq
          linear_combination -hq
  rw [finsum_finrank_reducedPiece_eq w r he q]
  exact mul_left_cancel₀ (sub_ne_zero.2 fun h0 => by
    have h1 := congrArg LaurentPolynomial.degree h0
    rw [LaurentPolynomial.degree_T, LaurentPolynomial.degree_T] at h1
    exact absurd (WithBot.coe_injective h1) (by norm_num)) key

end Soergel
