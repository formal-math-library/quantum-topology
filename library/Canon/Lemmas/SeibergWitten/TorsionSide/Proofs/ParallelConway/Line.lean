/-
The polynomial of the parallels along one line and the Alexander–Conway function there.
-/
import Canon.Bridge.Proofs.Lescop.KnotExteriorMinor
import Canon.Lemmas.Burau.Conway

/-!
# One line of exponents

In `T = t^{1/2}` let `E` be the polynomial of the parallels along a line, tied to the Conway
polynomial of a cable by an equation in which no power of `T` is left open, and let that Conway
polynomial be the last cofactor of the Fox matrix of a braid of the link up to a unit and the
factors of the cable.  Since `T ↦ -T⁻¹` fixes `T - T⁻¹`, the coefficients of `E` are symmetric up
to sign, as are those of the symmetrised polynomial of the link, so the power of `T` between the
two is one.  Two sums of exponentials that agree up to sign along enough lines agree up to sign.

## Main results

* `SeibergWitten.TorsionSide.line_eq_or_eq_neg`: the line.
* `SeibergWitten.TorsionSide.eq_or_eq_neg_of_lines`: enough lines.
-/

open scoped LaurentPolynomial
open AddMonoidAlgebra
open LaurentPolynomial (T)
open Lescop (lineBracket)

noncomputable section

namespace SeibergWitten.TorsionSide

/-- The exponents `k` of `T` read as the exponents `k / 2` of `t`. -/
def halfHom : ℤ[T;T⁻¹] →+* AddMonoidAlgebra ℤ ℚ :=
  mapDomainRingHom ℤ ((AddMonoidHom.mulRight (1 / 2 : ℚ)).comp (Int.castAddHom ℚ))

theorem halfHom_single (k r : ℤ) :
    halfHom (single k r : ℤ[T;T⁻¹]) = single ((k : ℚ) / 2) r := by
  rw [halfHom, mapDomainRingHom_apply, mapDomain_single]
  congr 1
  simp [div_eq_mul_inv]

theorem halfHom_T_sub (r : ℤ) : halfHom (T r - T (-r)) = lineBracket r := by
  rw [map_sub, lineBracket]
  congr 1
  · exact halfHom_single r 1
  · exact (halfHom_single (-r) 1).trans (by push_cast; rw [neg_div])

theorem halfHom_injective : Function.Injective halfHom :=
  mapDomain_injective fun a b h => by
    simpa using h

/-- The substitution `T ↦ -T⁻¹`, which fixes `T - T⁻¹`. -/
private def flip : ℤ[T;T⁻¹] →ₐ[ℤ] ℤ[T;T⁻¹] :=
  AddMonoidAlgebra.lift ℤ ℤ[T;T⁻¹] ℤ
    { toFun := fun k => single (-k.toAdd) (((-1 : ℤˣ) ^ k.toAdd : ℤˣ) : ℤ)
      map_one' := by simp
      map_mul' := fun a b => by
        rw [single_mul_single, toAdd_mul, zpow_add, Units.val_mul, neg_add] }

private theorem flip_single (k r : ℤ) :
    flip (single k r) = r • single (-k) (((-1 : ℤˣ) ^ k : ℤˣ) : ℤ) := by
  rw [flip, AddMonoidAlgebra.lift_single]
  rfl

private theorem natAbs_coeff_flip (P : ℤ[T;T⁻¹]) (k : ℤ) :
    ((flip P).coeff k).natAbs = (P.coeff (-k)).natAbs := by
  suffices (flip P).coeff k = (((-1 : ℤˣ) ^ k : ℤˣ) : ℤ) * P.coeff (-k) by
    rw [this, Int.natAbs_mul, Int.units_natAbs, one_mul]
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy, mul_add]
  | single a r =>
    rw [flip_single, smul_single, coeff_single, coeff_single, Finsupp.single_apply,
      Finsupp.single_apply, smul_eq_mul]
    by_cases h : a = -k
    · subst h
      simp [mul_comm]
    · simp [h, show -a ≠ k from fun h' => h (by omega)]

/-- Multiplied by a sign under `T ↦ -T⁻¹`. -/
private def IsFlipSym (P : ℤ[T;T⁻¹]) : Prop :=
  ∃ s : ℤˣ, flip P = (s : ℤ) • P

private theorem IsFlipSym.mul {P Q : ℤ[T;T⁻¹]} (hP : IsFlipSym P) (hQ : IsFlipSym Q) :
    IsFlipSym (P * Q) := by
  obtain ⟨s, hs⟩ := hP
  obtain ⟨s', hs'⟩ := hQ
  exact ⟨s * s', by rw [map_mul, hs, hs', smul_mul_smul_comm, Units.val_mul]⟩

private theorem isFlipSym_T_sub (r : ℤ) : IsFlipSym (T r - T (-r)) := by
  refine ⟨-((-1) ^ r), ?_⟩
  rw [map_sub, show (T r : ℤ[T;T⁻¹]) = single r 1 from rfl,
    show (T (-r) : ℤ[T;T⁻¹]) = single (-r) 1 from rfl, flip_single, flip_single, zpow_neg,
    Int.units_inv_eq_self, neg_neg, one_smul, one_smul, Units.val_neg, neg_smul, ← smul_neg,
    neg_sub, smul_sub, smul_single, smul_single, smul_eq_mul, mul_one]

private theorem isFlipSym_one : IsFlipSym 1 := ⟨1, by simp⟩

private theorem isFlipSym_prod {ι : Type*} (s : Finset ι) {f : ι → ℤ[T;T⁻¹]}
    (h : ∀ i ∈ s, IsFlipSym (f i)) : IsFlipSym (∏ i ∈ s, f i) :=
  Finset.prod_induction _ IsFlipSym (fun _ _ => IsFlipSym.mul) isFlipSym_one h

private theorem isFlipSym_pow {P : ℤ[T;T⁻¹]} (h : IsFlipSym P) : ∀ k : ℕ, IsFlipSym (P ^ k)
  | 0 => by simpa using isFlipSym_one
  | k + 1 => by simpa [pow_succ] using (isFlipSym_pow h k).mul h

private theorem isFlipSym_aeval (C : Polynomial ℤ) :
    IsFlipSym (Polynomial.aeval (T 1 - T (-1) : ℤ[T;T⁻¹]) C) := by
  refine ⟨1, ?_⟩
  rw [← Polynomial.aeval_algHom_apply, Units.val_one, one_smul]
  congr 1
  rw [map_sub, show (T 1 : ℤ[T;T⁻¹]) = single 1 1 from rfl,
    show (T (-1) : ℤ[T;T⁻¹]) = single (-1) 1 from rfl, flip_single, flip_single]
  simp [sub_eq_add_neg, add_comm]

private theorem T_sub_ne_zero {r : ℤ} (hr : r ≠ 0) : (T r - T (-r) : ℤ[T;T⁻¹]) ≠ 0 :=
  sub_ne_zero.2 (LaurentPolynomial.T_injective.ne (by omega))

/-- A cofactor read at the half exponents. -/
private theorem halfHom_mapDomain_two (P : ℤ[T;T⁻¹]) :
    halfHom (mapDomain (fun k : ℤ => 2 * k) P) = mapDomainRingHom ℤ (Int.castAddHom ℚ) P := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [mapDomain_add, map_add, map_add, hx, hy]
  | single k r =>
    rw [mapDomain_single, halfHom_single, mapDomainRingHom_apply, mapDomain_single]
    congr 1
    push_cast
    simp

/-- Sums whose absolute coefficients are symmetric about zero and differ by a signed shift
differ by a sign. -/
private theorem eq_or_eq_neg_of_shift {P R : AddMonoidAlgebra ℤ ℚ}
    (hP : ∀ x, (P.coeff (-x)).natAbs = (P.coeff x).natAbs)
    (hR : ∀ x, (R.coeff (-x)).natAbs = (R.coeff x).natAbs) {j : ℚ} {s : ℤˣ}
    (h : P = single j (s : ℤ) * R) : P = R ∨ P = -R := by
  have hc : ∀ x, (P.coeff x).natAbs = (R.coeff (-j + x)).natAbs := fun x => by
    rw [h, coeff_single_mul_apply, Int.natAbs_mul, Int.units_natAbs, one_mul]
  rcases eq_or_ne j 0 with rfl | hj
  · rcases Int.units_eq_one_or s with rfl | rfl
    · exact Or.inl (by rw [h, Units.val_one, ← one_def, one_mul])
    · exact Or.inr (by rw [h, Units.val_neg, Units.val_one, single_neg, ← one_def, neg_one_mul])
  suffices R = 0 from Or.inl (by rw [h, this, mul_zero])
  have hper : ∀ y, (R.coeff y).natAbs = (R.coeff (y + 2 * j)).natAbs := fun y => by
    have e := (hc (-(y + j))).symm.trans ((hP (y + j)).trans (hc (y + j)))
    rw [← hR (-j + -(y + j))] at e
    ring_nf at e ⊢
    exact e.symm
  by_contra hne
  have hinj : Function.Injective fun k : ℕ => (k : ℚ) * (2 * j) :=
    fun a b e => by simpa [hj] using e
  obtain ⟨y, hy⟩ : ∃ y, R.coeff y ≠ 0 :=
    not_forall.1 fun h0 => hne (AddMonoidAlgebra.ext (Finsupp.ext h0))
  have hall : ∀ k : ℕ, R.coeff (y + (k : ℚ) * (2 * j)) ≠ 0 := fun k => by
    induction k with
    | zero => simpa using hy
    | succ k ih =>
      rw [← Int.natAbs_ne_zero, hper] at ih
      rw [← Int.natAbs_ne_zero]
      rwa [show y + ((k + 1 : ℕ) : ℚ) * (2 * j) = y + (k : ℚ) * (2 * j) + 2 * j by
        push_cast; ring]
  exact Set.infinite_range_of_injective ((add_right_injective y).comp hinj)
    (R.coeff.support.finite_toSet.subset
      (Set.range_subset_iff.2 fun k => Finsupp.mem_support_iff.2 (hall k)))

/-- A sum that inverting the variable keeps up to sign has symmetric absolute coefficients. -/
private theorem natAbs_coeff_neg {R : AddMonoidAlgebra ℤ ℚ} {s : ℤˣ}
    (h : Canon.negExponents R = (s : ℤ) • R) (x : ℚ) :
    (R.coeff (-x)).natAbs = (R.coeff x).natAbs := by
  have e : ((Canon.negExponents R).coeff (-x)).natAbs = (R.coeff x).natAbs :=
    congrArg Int.natAbs (Finsupp.mapDomain_apply neg_injective R.coeff x)
  rw [h, coeff_smul, Finsupp.smul_apply, smul_eq_mul, Int.natAbs_mul, Int.units_natAbs,
    one_mul] at e
  exact e

/-- **One line.**  With the equation of the Conway polynomial `C`, which is the cofactor `cof` up
to a unit and the factors of the cable, and the polynomial `R` of the link, which is that
cofactor up to a monomial, the polynomial of the parallels is `R` times their factors up to
sign. -/
theorem line_eq_or_eq_neg {ι : Type*} [Fintype ι] {l : ι → ℤ} (hl : ∀ i, l i ≠ 0) (e : ι → ℕ)
    {κ : Type*} (K : Finset κ) {a : κ → ℤ} {E cof : ℤ[T;T⁻¹]}
    {C : Polynomial ℤ} {σ : ℤˣ}
    (hconway : (∏ i, (T (l i) - T (-l i)) ^ e i) * (T 1 - T (-1)) * E =
      ((σ : ℤ) : ℤ[T;T⁻¹]) * ((∏ i, (T (l i) - T (-l i))) *
        Polynomial.aeval (T 1 - T (-1) : ℤ[T;T⁻¹]) C))
    (hC : ∃ v : ℤ[T;T⁻¹]ˣ, Polynomial.aeval (T 1 - T (-1) : ℤ[T;T⁻¹]) C =
      v * (∏ i, (T (l i) - T (-l i)) ^ e i) * mapDomain (fun k : ℤ => 2 * k) cof)
    {R : AddMonoidAlgebra ℤ ℚ} {ε : ℤˣ} (hR : Canon.negExponents R = (ε : ℤ) • R)
    {x : ℚ} {η : ℤˣ}
    (hminor : R * lineBracket 1 = (η : ℤ) • (single x 1 *
      mapDomainRingHom ℤ (Int.castAddHom ℚ) cof * ∏ k ∈ K, lineBracket (a k))) :
    halfHom E * (∏ k ∈ K, lineBracket (a k)) = (∏ i, lineBracket (l i)) * R ∨
      halfHom E * (∏ k ∈ K, lineBracket (a k)) = -((∏ i, lineBracket (l i)) * R) := by
  classical
  set u : ℤ[T;T⁻¹] := T 1 - T (-1) with hu
  set F : ℤ[T;T⁻¹] := ∏ i, (T (l i) - T (-l i)) ^ e i with hFdef
  set D : ℤ[T;T⁻¹] := ∏ i, (T (l i) - T (-l i)) with hDdef
  set B : ℤ[T;T⁻¹] := ∏ k ∈ K, (T (a k) - T (-a k)) with hBdef
  have hF0 : F ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (T_sub_ne_zero (hl i))
  have hu0 : u ≠ 0 := T_sub_ne_zero one_ne_zero
  -- the cofactor
  obtain ⟨v, hv⟩ := hC
  have hcof : u * E = ((σ : ℤ) : ℤ[T;T⁻¹]) * v * D * mapDomain (fun k : ℤ => 2 * k) cof :=
    mul_left_cancel₀ hF0 (by rw [← mul_assoc, hconway, hv]; ring)
  -- the symmetry of `E`
  have hEsym : IsFlipSym (E * B) := by
    refine IsFlipSym.mul ?_ (isFlipSym_prod _ fun k _ => isFlipSym_T_sub _)
    obtain ⟨s, hs⟩ := (isFlipSym_prod Finset.univ fun i _ =>
      isFlipSym_pow (isFlipSym_T_sub (l i)) (e i)).mul (isFlipSym_T_sub 1)
    obtain ⟨s', hs'⟩ := (isFlipSym_prod Finset.univ fun i _ => isFlipSym_T_sub (l i)).mul
      (isFlipSym_aeval C)
    refine ⟨s * s', mul_left_cancel₀ (mul_ne_zero hF0 hu0) ?_⟩
    have h := congrArg flip hconway
    rw [map_mul, hs, map_mul flip ((σ : ℤ) : ℤ[T;T⁻¹]), map_intCast, hs', smul_mul_assoc,
      mul_smul_comm, ← hconway] at h
    have h' := congrArg ((s : ℤ) • ·) h
    simp only [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul] at h'
    rw [h', mul_smul_comm]
  obtain ⟨sE, hE⟩ := hEsym
  -- the shift
  obtain ⟨k, ρ, hvk⟩ : ∃ (k : ℤ) (ρ : ℤˣ),
      ((σ : ℤ) : ℤ[T;T⁻¹]) * v = single k (ρ : ℤ) := by
    have hσ : ((σ : ℤ) : ℤ[T;T⁻¹]) = single 0 (σ : ℤ) :=
      (map_intCast (LaurentPolynomial.C : ℤ →+* ℤ[T;T⁻¹]) (σ : ℤ)).symm
    obtain ⟨k, hk | hk⟩ := LaurentPolynomial.int_isUnit_iff.1 v.isUnit
    · exact ⟨k, σ, by rw [hk, hσ, T, single_mul_single, zero_add, mul_one]⟩
    · exact ⟨k, -σ, by
        rw [hk, hσ, T, mul_neg, single_mul_single, zero_add, mul_one, Units.val_neg, single_neg]⟩
  have hB : halfHom B = ∏ k ∈ K, lineBracket (a k) := by
    simp [hBdef, halfHom_T_sub]
  have hD : halfHom D = ∏ i, lineBracket (l i) := by simp [hDdef, halfHom_T_sub]
  have huh : halfHom u = lineBracket 1 := by
    rw [hu, halfHom_T_sub]
    norm_num
  have hmain : halfHom (E * B) =
      single ((k : ℚ) / 2 - x) ((ρ * η : ℤˣ) : ℤ) * (halfHom D * R) := by
    refine mul_left_cancel₀ (huh ▸ fun h => hu0 (halfHom_injective (h.trans (map_zero _).symm)) :
      (lineBracket 1 : AddMonoidAlgebra ℤ ℚ) ≠ 0) ?_
    rw [← huh, ← map_mul, ← mul_assoc, hcof, hvk, map_mul, map_mul, map_mul, halfHom_single,
      halfHom_mapDomain_two, hB, huh,
      show lineBracket 1 * (single ((k : ℚ) / 2 - x) ((ρ * η : ℤˣ) : ℤ) * (halfHom D * R)) =
        single ((k : ℚ) / 2 - x) ((ρ * η : ℤˣ) : ℤ) * halfHom D * (R * lineBracket 1) by ring,
      hminor, mul_smul_comm]
    have hs : (η : ℤ) • (single ((k : ℚ) / 2 - x) ((ρ * η : ℤˣ) : ℤ) * single x 1) =
        single ((k : ℚ) / 2) (ρ : ℤ) := by
      rw [single_mul_single, smul_single, sub_add_cancel, mul_one, smul_eq_mul,
        Units.val_mul, mul_left_comm, ← Units.val_mul, Int.units_mul_self, Units.val_one,
        mul_one]
    rw [← hs, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc]
    congr 1
    ring
  rw [← hD, ← hB, ← map_mul]
  refine eq_or_eq_neg_of_shift (fun y => ?_) (natAbs_coeff_neg (s := ?_) ?_) hmain
  · rcases em (∃ m : ℤ, y = (m : ℚ) / 2) with ⟨m, rfl⟩ | hy
    · have hh : ∀ (P : ℤ[T;T⁻¹]) (i : ℤ), (halfHom P).coeff ((i : ℚ) / 2) = P.coeff i :=
        fun P i => by
          rw [show ((i : ℚ) / 2) = ((AddMonoidHom.mulRight (1 / 2 : ℚ)).comp (Int.castAddHom ℚ)) i
            by simp [div_eq_mul_inv]]
          exact Finsupp.mapDomain_apply (fun c d h => by simpa using h) P.coeff i
      rw [show -((m : ℚ) / 2) = ((-m : ℤ) : ℚ) / 2 by push_cast; ring, hh, hh,
        ← natAbs_coeff_flip, hE, coeff_smul, Finsupp.smul_apply, smul_eq_mul, Int.natAbs_mul,
        Int.units_natAbs, one_mul]
    · have h0 : ∀ z, (∀ m : ℤ, z ≠ (m : ℚ) / 2) → (halfHom (E * B)).coeff z = 0 := fun z hz =>
        Finsupp.mapDomain_of_notMem_range _ _ fun ⟨m, hm⟩ => hz m <| by
          simpa [div_eq_mul_inv] using hm.symm
      push Not at hy
      rw [h0 y hy, h0 (-y) fun m hm => hy (-m) (by push_cast; linarith)]
  · exact (-1) ^ (Fintype.card ι) * ε
  · rw [map_mul, hR, hD, map_prod,
      Finset.prod_congr rfl (g := fun i => -lineBracket (l i : ℚ)) fun i _ => by
        rw [lineBracket, map_sub, Canon.negExponents_single, Canon.negExponents_single, neg_neg,
          neg_sub],
      Finset.prod_neg, Finset.card_univ]
    simp only [zsmul_eq_mul]
    push_cast
    ring

/-- **Enough lines.**  Two sums that agree up to sign along every line of positive integral
weights, `1` at `q` and avoiding finitely many hyperplanes, agree up to sign. -/
theorem eq_or_eq_neg_of_lines {n : ℕ} [NeZero n] (q : Fin n)
    {P Q : AddMonoidAlgebra ℤ (Fin n → ℚ)} {V : Finset (Fin n → ℚ)} (hV : (0 : Fin n → ℚ) ∉ V)
    (h : ∀ a : Fin n → ℕ, a q = 1 → (∀ i, 1 ≤ a i) → (∀ v ∈ V, ∑ i, v i * (a i : ℚ) ≠ 0) →
      mapDomain (fun v => ∑ i, v i * (a i : ℚ)) P = mapDomain (fun v => ∑ i, v i * (a i : ℚ)) Q ∨
        mapDomain (fun v => ∑ i, v i * (a i : ℚ)) P =
          -mapDomain (fun v => ∑ i, v i * (a i : ℚ)) Q) :
    P = Q ∨ P = -Q := by
  classical
  let S := P.coeff.support ∪ Q.coeff.support
  let W := V ∪ (S ×ˢ S).image (fun p => p.1 - p.2) |>.erase 0
  let g : Fin n → ℕ := fun i => (i - q : Fin n).val
  have hg : Function.Injective g := fun i j e => by
    simpa using Fin.val_injective e
  let f : (Fin n → ℚ) → Polynomial ℚ := fun v => ∑ i, Polynomial.monomial (g i) (v i)
  have hf : ∀ v, v ≠ 0 → f v ≠ 0 := fun v hv e => hv (funext fun i => by
    have := congrArg (fun p => Polynomial.coeff p (g i)) e
    simpa [f, Polynomial.coeff_monomial, hg.eq_iff, Finset.sum_ite_eq'] using this)
  have hbad : {N : ℕ | ∃ v ∈ W, (f v).IsRoot (N : ℚ)}.Finite := by
    refine ((W.finite_toSet.biUnion fun v hv => Polynomial.finite_setOfPred_isRoot
      (hf v (Finset.ne_of_mem_erase hv))).preimage Nat.cast_injective.injOn).subset ?_
    rintro N ⟨v, hv, hN⟩
    simpa using ⟨v, hv, hN⟩
  obtain ⟨N, hN1, hN⟩ := ((Set.Ioi_infinite 0).sdiff hbad).nonempty
  let a : Fin n → ℕ := fun i => N ^ g i
  have ha : ∀ v ∈ W, ∑ i, v i * (a i : ℚ) ≠ 0 := fun v hv e => hN ⟨v, hv, by
    simpa [f, Polynomial.IsRoot, Polynomial.eval_finsetSum, a] using e⟩
  let G : (Fin n → ℚ) →+ ℚ :=
    { toFun := fun v => ∑ i, v i * (a i : ℚ)
      map_zero' := by simp
      map_add' := fun v v' => by simp [add_mul, Finset.sum_add_distrib] }
  have hinj : Set.InjOn G ↑S := fun x hx y hy e => by
    by_contra hne
    refine ha (x - y) (Finset.mem_erase.2 ⟨sub_ne_zero.2 hne, Finset.mem_union_right _
      (Finset.mem_image.2 ⟨(x, y), Finset.mk_mem_product hx hy, rfl⟩)⟩) ?_
    show G (x - y) = 0
    rw [map_sub, e, sub_self]
  have key : ∀ {X Y : AddMonoidAlgebra ℤ (Fin n → ℚ)}, X.coeff.support ⊆ S →
      Y.coeff.support ⊆ S → mapDomainRingHom ℤ G X = mapDomainRingHom ℤ G Y → X = Y :=
    fun hX hY e => AddMonoidAlgebra.ext (Finsupp.mapDomain_injOn _ hinj
      (Finset.coe_subset.2 hX) (Finset.coe_subset.2 hY) (congrArg AddMonoidAlgebra.coeff e))
  rcases h a (by simp [a, g]) (fun i => Nat.one_le_pow _ _ hN1) (fun v hv =>
    ha v (Finset.mem_erase.2 ⟨fun e => hV (e ▸ hv), Finset.mem_union_left _ hv⟩)) with e | e
  · exact Or.inl (key Finset.subset_union_left Finset.subset_union_right e)
  · exact Or.inr (key Finset.subset_union_left (by simp [S])
      (e.trans (map_neg (mapDomainRingHom ℤ G) Q).symm))

end SeibergWitten.TorsionSide
