/-
Integrality of the values of the SO(3) theory on closed connected 3-manifolds with links.
-/
import Canon.WRT.TQFT
import Canon.Lemmas.LinkPoly.MultiBracketSum
import Canon.Lemmas.LinkPoly.VColourDivisibility
import Canon.Lemmas.WRT.BracketTools
import Canon.Lemmas.WRT.IntegralRing

/-!
# Closed values lie in `η O`

Let `p` be an odd prime, `A` a primitive `2p`-th root of unity, `h = 1 - A²`, `δ = -A² - A⁻²`, and
`O` a subring of `ℂ` containing `A`, and `i` when `p ≡ 1 (mod 4)`.  Write `Y = (z - δ) / h`.  The
Kirby colour times `η`, with any number of twists, and the colour `z` are polynomials in `Y` with
coefficients in `O`.  The brackets of a diagram coloured by the powers of `Y` are in `O`, so the
values of the invariant of pairs on the diagram, and with them the values on closed connected
extended 3-manifolds with links, lie in `η O`.

## Main results

* `KirbyColour.pow_mul_multiBracketAt_mem`: brackets of powers of `Y` lie in `O`.
* `KirbyColour.multiBracketAt_mem`: brackets of colours in `O[Y]` lie in `O`.
* `KirbyColour.exists_pairDiagramValue_eq_eta_mul`: the formula of pairs lies in `η O`.
* `KirbyColour.exists_eq_eta_mul_of_isExtendedValue`: so does every connected closed value.
-/

open Finset Polynomial
open scoped Manifold ContDiff

namespace KirbyColour

/-- The colour `(z - δ) / h`, with `δ = -A² - A⁻²` and `h = 1 - A²`. -/
noncomputable abbrev scaledCore (A : ℂˣ) : ℂ[X] :=
  C (1 - (A : ℂ) ^ 2)⁻¹ * (X - C (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2))

variable {A : ℂˣ} {O : Subring ℂ} {D : Diagram.PD}

/-- If `(1 - A²) ^ (-∑ j)` times the bracket of `D` coloured by the powers `(z - δ) ^ j` is in `O`
for all `j`, then the bracket of `D` coloured by polynomials in `(z - δ) / (1 - A²)` over `O` is
in `O`. -/
theorem multiBracketAt_mem
    (hbr : ∀ j : D.Component → ℕ, (1 - (A : ℂ) ^ 2)⁻¹ ^ (∑ a, j a) *
      LinkPoly.multiBracketAt A D (fun a =>
        (X - C (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) ^ j a) ∈ O)
    (q : D.Component → ℂ[X]) (hq : ∀ a, ∃ P : O[X], q a = (P.map O.subtype).comp (scaledCore A)) :
    LinkPoly.multiBracketAt A D q ∈ O := by
  classical
  choose P hP using hq
  set N := univ.sup (fun a => (P a).natDegree + 1) with hN
  set h : ℂ := 1 - (A : ℂ) ^ 2
  set W : ℂ[X] := X - C (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) with hW
  have hexp : q = fun a =>
      ∑ i ∈ range N, C (((P a).coeff i : ℂ) * h⁻¹ ^ i) * W ^ i := funext fun a => by
    rw [hP, Polynomial.comp, eval₂_eq_sum_range' C (lt_of_le_of_lt natDegree_map_le
      (Nat.lt_of_succ_le (le_sup (f := fun a => (P a).natDegree + 1) (mem_univ a))))]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_pow, ← map_pow, coeff_map, map_mul, mul_assoc]
    rfl
  rw [hexp, LinkPoly.multiBracketAt_sum_C_mul A D (range N) _ fun i => W ^ i]
  refine O.sum_mem fun j _ => ?_
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, mul_assoc]
  exact O.mul_mem (O.prod_mem fun a _ => ((P a).coeff (j a)).2) (hbr j)

variable {p : ℕ} [hp : Fact p.Prime]

/-- The colour `(z + 2) / h` is `(z - δ) / h` plus an element of `O`. -/
theorem exists_scaled_add_two_eq (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (hAO : (A : ℂ) ∈ O) :
    ∃ e : O, C (1 - (A : ℂ) ^ 2)⁻¹ * (X + C 2) = scaledCore A + C (e : ℂ) := by
  have hinv : ((A⁻¹ : ℂˣ) : ℂ) ∈ O := by
    have h : ((A⁻¹ : ℂˣ) : ℂ) = (A : ℂ) ^ (2 * p - 1) := by
      rw [Units.val_inv_eq_inv_val]
      refine inv_eq_of_mul_eq_one_right ?_
      rw [← pow_succ', Nat.sub_add_cancel (by have := hp.out.pos; omega), hA.pow_eq_one]
    exact h ▸ O.pow_mem hAO _
  have hne : (1 - (A : ℂ) ^ 2) ≠ 0 :=
    sub_ne_zero.2 ((hA.pow (by have := hp.out.pos; omega) rfl).ne_one hp.out.one_lt).symm
  refine ⟨⟨-((A⁻¹ : ℂˣ) : ℂ) ^ 2 * (1 - (A : ℂ) ^ 2),
    O.mul_mem (O.neg_mem (O.pow_mem hinv 2)) (O.sub_mem O.one_mem (O.pow_mem hAO 2))⟩, ?_⟩
  have key : (1 - (A : ℂ) ^ 2)⁻¹ * 2 =
      -((1 - (A : ℂ) ^ 2)⁻¹ * (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) +
        -((A⁻¹ : ℂˣ) : ℂ) ^ 2 * (1 - (A : ℂ) ^ 2) := by
    have hA1 : (A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) = 1 := Units.mul_inv A
    field_simp
    linear_combination (-(2 - (A : ℂ) ^ 2) * ((A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) + 1)) * hA1
  simp only [scaledCore, mul_add, mul_sub, ← C_mul]
  rw [key, C_add, C_neg]
  ring_nf

/-- The bracket of a diagram coloured by the powers of `(z - δ) / (1 - A²)` lies in every subring
that contains `A`, a primitive `2p`-th root of unity for an odd prime `p`. -/
theorem pow_mul_multiBracketAt_mem (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (hp2 : p ≠ 2)
    (hAO : (A : ℂ) ∈ O) (D : Diagram.PD) (j : D.Component → ℕ) :
    (1 - (A : ℂ) ^ 2)⁻¹ ^ (∑ a, j a) * LinkPoly.multiBracketAt A D (fun a =>
      (X - C (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) ^ j a) ∈ O := by
  obtain ⟨d, hd⟩ := hp.out.odd_of_ne_two hp2
  obtain ⟨a, ha⟩ : IsUnit (⟨A, hAO⟩ : O) := IsUnit.of_pow_eq_one
    (Subtype.ext (by simpa using hA.pow_eq_one)) (n := 2 * p) (by omega)
  have hmap : Units.map (O.subtype : O →* ℂ) a = A := Units.ext (by simp [ha])
  have hdvd : (1 - (a : O) ^ 2) ∣ 1 + (a : O) := by
    have e : 1 + (a : O) = 1 - ((a : O) ^ 2) ^ (d + 1) := by
      refine Subtype.ext ?_
      push_cast
      rw [ha, ← pow_mul, show 2 * (d + 1) = p + 1 by omega, pow_succ,
        IsPrimitiveRoot.eq_neg_one_of_two_right (hA.pow (by omega) (mul_comm 2 p))]
      ring
    rw [e]
    simpa using sub_dvd_pow_sub_pow 1 ((a : O) ^ 2) (d + 1)
  obtain ⟨t, ht⟩ := LinkPoly.pow_dvd_multiBracketAt_sub_loop a hdvd D j
  have h := congrArg O.subtype ht
  have hu : ((a : O) : ℂ) = A := by rw [ha]
  have hu' : (((a⁻¹ : Oˣ) : O) : ℂ) = ((A⁻¹ : ℂˣ) : ℂ) := by rw [← hmap]; rfl
  rw [LinkPoly.map_multiBracketAt, hmap] at h
  simp only [Polynomial.map_pow, Polynomial.map_sub, map_X, map_C, Subring.subtype_apply] at h
  push_cast [hu, hu', -Units.val_inv_eq_inv_val] at h
  have hne : (1 - (A : ℂ) ^ 2) ≠ 0 :=
    sub_ne_zero.2 ((hA.pow (by omega) rfl).ne_one hp.out.one_lt).symm
  rw [h, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hne, one_pow, one_mul]
  exact t.2

/-- For an odd prime `p` and a primitive `2p`-th root of unity `A`, the formula of pairs on a
diagram lies in `η O`. -/
theorem exists_pairDiagramValue_eq_eta_mul (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (hp2 : p ≠ 2)
    (hAO : (A : ℂ) ∈ O) (hI : p % 4 = 1 → Complex.I ∈ O)
    (o : D.Orientation) (f : D.Component → ℤ) (c : D.Component → Bool) :
    ∃ x ∈ O, WRT.pairDiagramValue p A D o f c = WRT.eta p A * x := by
  classical
  obtain ⟨κ, hκ⟩ := exists_unit_eq_kappa hp2 hA hAO hI
  obtain ⟨u, hu⟩ := exists_unit_eq_eta_mul hp2 hA hAO hI
  obtain ⟨e, he⟩ := exists_scaled_add_two_eq hA hAO
  have hq : IsPrimitiveRoot ((A : ℂ) ^ 2) p := hA.pow (by have := hp.out.pos; omega) rfl
  have hne : (1 - (A : ℂ) ^ 2) ≠ 0 := sub_ne_zero.2 (hq.ne_one hp.out.one_lt).symm
  have hηO : WRT.eta p A * (1 - (A : ℂ) ^ 2) ^ ((p - 3) / 2) ∈ O := hu ▸ (u : O).2
  have hkz : ∀ z : ℤ, WRT.kappa p A ^ z ∈ O := fun z => by
    rw [← hκ]
    have h := congrArg Units.val (map_zpow (Units.map (O.subtype : O →* ℂ)) κ z)
    rw [Units.val_zpow_eq_zpow_val] at h
    exact (show _ = (((κ : O) : ℂ)) ^ z from h) ▸ ((κ ^ z : Oˣ) : O).2
  have hzA : ∀ z : ℤ, ((WRT.twistFactor A 1 ^ z : ℂˣ) : ℂ) ∈ O := fun z => by
    obtain ⟨a', ha'⟩ : IsUnit (⟨A, hAO⟩ : O) := IsUnit.of_pow_eq_one
      (Subtype.ext (by simpa using hA.pow_eq_one)) (n := 2 * p) (by have := hp.out.pos; omega)
    have hmap : Units.map (O.subtype : O →* ℂ) a' = A :=
      Units.ext (by simp [ha'])
    have h : ((WRT.twistFactor A 1 ^ z : ℂˣ) : ℂ) =
        (((WRT.twistFactor a' 1 ^ z : Oˣ) : O) : ℂ) := by
      rw [← hmap, show WRT.twistFactor (Units.map (O.subtype : O →* ℂ) a') 1 ^ z =
        Units.map (O.subtype : O →* ℂ) (WRT.twistFactor a' 1 ^ z) by rw [map_zpow]; congr 1]
      rfl
    exact h ▸ SetLike.coe_mem _
  -- the colours, times `η` on the surgery components, are polynomials in `(z - δ) / h`
  set colour : D.Component → ℂ[X] := fun a =>
    if c a = true then WRT.twistedColor A (WRT.levelColours p) (f a - D.linking o a a)
    else C (((WRT.twistFactor A 1 ^ (f a - D.linking o a a) : ℂˣ) : ℂ)) * X with hcol
  set w : D.Component → ℂ := fun a => if c a = true then WRT.eta p A else 1 with hw
  have hmem : LinkPoly.multiBracketAt A D (fun a => C (w a) * colour a) ∈ O := by
    refine multiBracketAt_mem (pow_mul_multiBracketAt_mem hA hp2 hAO D) _ fun a => ?_
    by_cases hc : c a = true
    · obtain ⟨b, hb, hsum⟩ := exists_eta_mul_twistedColor_eq_sum hp.out hp2 A hq O hAO hηO
        (f a - D.linking o a a)
      refine ⟨∑ j ∈ range (p - 1), C (⟨b j, hb j⟩ : O) * (X + C e) ^ j, ?_⟩
      simp only [hw, hcol, if_pos hc, hsum, he, Polynomial.map_sum, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_add, map_C, map_X, Polynomial.sum_comp, mul_comp,
        pow_comp, add_comp, C_comp, X_comp]
      rfl
    · refine ⟨C (⟨_, hzA (f a - D.linking o a a)⟩ : O) *
        (C (⟨1 - (A : ℂ) ^ 2, O.sub_mem O.one_mem (O.pow_mem hAO 2)⟩ : O) * X +
          C (-(⟨A, hAO⟩ : O) ^ 2 - ⟨((A⁻¹ : ℂˣ) : ℂ) , ?_⟩ ^ 2)), ?_⟩
      · have h : ((A⁻¹ : ℂˣ) : ℂ) = (A : ℂ) ^ (2 * p - 1) := by
          rw [Units.val_inv_eq_inv_val]
          refine inv_eq_of_mul_eq_one_right ?_
          rw [← pow_succ', Nat.sub_add_cancel (by have := hp.out.pos; omega), hA.pow_eq_one]
        exact h ▸ O.pow_mem hAO _
      simp only [hw, hcol, if_neg hc, map_one, one_mul, Polynomial.map_mul, Polynomial.map_add,
        map_C, map_X, mul_comp, add_comp, C_comp, X_comp, scaledCore, Subring.subtype_apply,
        AddSubgroupClass.coe_sub, NegMemClass.coe_neg, SubmonoidClass.coe_pow,
        ← mul_assoc (C (1 - (A : ℂ) ^ 2)),
        ← C_mul, mul_inv_cancel₀ hne, one_mul, sub_add_cancel]
  have hprod : ∏ a, w a = WRT.eta p A ^ Fintype.card {a // c a = true} := by
    rw [hw, prod_ite, prod_const_one, mul_one, prod_const, Fintype.card_subtype]
  rw [LinkPoly.multiBracketAt_C_mul, hprod] at hmem
  refine ⟨_, O.mul_mem (hkz (-(((WRT.framedLinkingMatrix D o f).submatrix
    (Subtype.val : {a // c a = true} → _) Subtype.val).map (Int.cast : ℤ → ℝ)).signature)) hmem, ?_⟩
  rw [WRT.pairDiagramValue, pow_add, pow_one]
  ring

open BordismB in
/-- The values of `θ_p` on connected closed extended 3-manifolds with links lie in `η O`. -/
theorem exists_eq_eta_mul_of_isExtendedValue (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (hp2 : p ≠ 2)
    (hAO : (A : ℂ) ∈ O) (hI : p % 4 = 1 → Complex.I ∈ O)
    {E E' : ExtendedSurface} {M : ExtendedBordismB E E'}
    {L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier} {z : ℂ}
    (hM : ConnectedSpace M.toBordismB.carrier) (hz : WRT.IsExtendedValue p A M L z) :
    ∃ x ∈ O, z = WRT.eta p A * x := by
  obtain ⟨κ, hκ⟩ := exists_unit_eq_kappa hp2 hA hAO hI
  have hkz : ∀ z : ℤ, WRT.kappa p A ^ z ∈ O := fun z => by
    rw [← hκ]
    have h := congrArg Units.val (map_zpow (Units.map (O.subtype : O →* ℂ)) κ z)
    rw [Units.val_zpow_eq_zpow_val] at h
    exact (show _ = (((κ : O) : ℂ)) ^ z from h) ▸ ((κ ^ z : Oˣ) : O).2
  obtain ⟨-, -, n, U, v, hcon, hdis, hcov, hval, rfl⟩ := hz
  obtain ⟨i₀, -⟩ : ∃ i, hM.toNonempty.some ∈ (U i : Set M.toBordismB.carrier) :=
    Set.mem_iUnion.1 (hcov.symm ▸ Set.mem_univ _)
  have huniv : (U i₀ : Set M.toBordismB.carrier) = Set.univ := by
    refine IsClopen.eq_univ ⟨?_, (U i₀).isOpen⟩ (hcon i₀).nonempty
    rw [← isOpen_compl_iff, show ((U i₀ : Set M.toBordismB.carrier))ᶜ =
      ⋃ j ∈ ({i₀}ᶜ : Set (Fin n)), (U j : Set M.toBordismB.carrier) from ?_]
    · exact isOpen_biUnion fun j _ => (U j).isOpen
    ext x
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_iUnion, exists_prop]
    refine ⟨fun hx => ?_, fun ⟨j, hj, hxj⟩ hx => ?_⟩
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hcov.symm ▸ Set.mem_univ x : x ∈ ⋃ i, (U i : Set _))
      exact ⟨j, fun h => hx (h ▸ hj), hj⟩
    · exact Set.disjoint_left.1 (TopologicalSpace.Opens.coe_disjoint.2 (hdis j i₀ hj)) hxj hx
  have hone : ∀ j, j = i₀ := fun j => by
    by_contra hj
    obtain ⟨x, hx⟩ := (hcon j).nonempty
    exact Set.disjoint_left.1 (TopologicalSpace.Opens.coe_disjoint.2 (hdis j i₀ hj)) hx
      (huniv ▸ Set.mem_univ x)
  rw [Fintype.prod_eq_single i₀ fun j hj => absurd (hone j) hj]
  obtain ⟨oU, Λ, -, -, D, o, f, c, -, hv⟩ := hval i₀
  obtain ⟨x, hx, hxv⟩ := exists_pairDiagramValue_eq_eta_mul hA hp2 hAO hI o f c
  exact ⟨_, O.mul_mem (hkz M.weight) hx, by rw [hv, hxv]; ring⟩

end KirbyColour
