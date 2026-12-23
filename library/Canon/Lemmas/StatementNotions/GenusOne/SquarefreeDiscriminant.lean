/-
The discriminant of a reductive group is squarefree.
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Relations
import Canon.Lemmas.SatakeCategory.DualGroup.ClassFunctions
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
# The discriminant of a reductive group is squarefree

Let `δ` be a class function on a reductive group whose value at a point `t` of the torus `T` is the
product of the `1 - α (t)` for all roots `α`.  On `T` it is a square up to a unit, as the factors of
`α` and of `-α` have the same zeros.  On the group it is not divisible by the square of a function
`p` with zeros on `T`.

By Krull's theorem the zeros of `p` on `T` have codimension at most one, so near them one root `α`
is one.  A root other than `α` and `-α` is not one on a component of the kernel of `α`, as a
one-parameter group moves it.  So it suffices to look at a zero `s` of `p` where `α` and `-α` are
the only roots with value one.  The value of `δ` at `s x_α(u) x_{-α}(v)` is a polynomial in `u` and
`v`.  It is zero for `u = 0` and for `v = 0`, so it is `u * v * d`.  For `u = 1 - z⁻¹` and
`v = z - 1` the point is conjugate to `s α^∨(z) x_α(r)`, and the value there shows that `d` is not
zero at the origin.

## Main results

* `StatementNotions.GenusOne.apply_ne_zero_of_sq_dvd_discriminant`: the discriminant is squarefree.
* `StatementNotions.GenusOne.toAlgHom_conj`: class functions are constant on conjugacy classes of
  points over every algebra.
-/

noncomputable section

open HopfAlgebra SatakeCategory
open Multiplicative (ofAdd)
open scoped TensorProduct

universe u

namespace StatementNotions.GenusOne

/-- If `b * (u * v * d)` is divisible by `p ^ 2`, with primes `u` and `v` that are zero at a point
where `b` and `d` are not, then `p` is not zero there. -/
private theorem map_ne_zero_of_mul_eq_mul_sq {S K : Type*} [CommRing S] [IsDomain S] [CommRing K]
    [IsDomain K] (f : S →+* K) {u v a b d p : S} (hu : Prime u) (hv : Prime v) (huv : ¬ u ∣ v)
    (hvu : ¬ v ∣ u) (hfu : f u = 0) (hfv : f v = 0) (h : b * (u * v * d) = a * p ^ 2)
    (hb : f b ≠ 0) (hd : f d ≠ 0) : f p ≠ 0 := by
  have key {u v a : S} (hu : Prime u) (huv : ¬ u ∣ v) (hfu : f u = 0)
      (h : b * (u * v * d) = a * p ^ 2) : u ∣ a := by
    have h0 {x : S} (hx : f x ≠ 0) : ¬ u ∣ x := fun ⟨y, hy⟩ =>
      hx (by rw [hy, map_mul, hfu, zero_mul])
    refine (hu.dvd_or_dvd (h ▸ ((dvd_mul_right u v).mul_right d).mul_left b :
      u ∣ a * p ^ 2)).resolve_right fun hp => ?_
    obtain ⟨q, rfl⟩ := hu.dvd_of_dvd_pow hp
    have h' : b * (v * d) = u * (a * q ^ 2) := mul_left_cancel₀ hu.ne_zero (by linear_combination h)
    rcases hu.dvd_or_dvd (Dvd.intro _ h'.symm) with h1 | h1
    · exact h0 hb h1
    · exact (hu.dvd_or_dvd h1).elim huv (h0 hd)
  obtain ⟨a, rfl⟩ := key hu huv hfu h
  obtain ⟨a, rfl⟩ := (hv.dvd_or_dvd (key hv hvu hfv (by rwa [mul_comm v]))).resolve_left hvu
  have h' : b * d = a * p ^ 2 :=
    mul_left_cancel₀ (mul_ne_zero hu.ne_zero hv.ne_zero) (by linear_combination h)
  intro hp
  refine mul_ne_zero hb hd ?_
  rw [← map_mul, h', map_mul, map_pow, hp, sq, zero_mul, mul_zero]

section Walls

variable {k X : Type*} [Field k] [CharZero k] [AddCommGroup X] [Module.Finite ℤ X]

/-- A character `β` is not one on a component of the kernel of a character `α` if a one-parameter
group in the kernel of `α` moves it. -/
private theorem notMem_of_mem_minimalPrimes (y : X →ₗ[ℤ] ℤ) {α β : X} (hα : y α = 0) (hβ : y β ≠ 0)
    {q : Ideal (AddMonoidAlgebra k X)}
    (hq : q ∈ (Ideal.span {1 - AddMonoidAlgebra.single α (1 : k)}).minimalPrimes) :
    1 - AddMonoidAlgebra.single β 1 ∉ q := by
  intro hβq
  set I := Ideal.span {1 - AddMonoidAlgebra.single α (1 : k)}
  have : Algebra.FiniteType k (AddMonoidAlgebra k X) :=
    AddMonoidAlgebra.finiteType_iff_group_fg.2 (Module.Finite.iff_addGroup_fg.1 inferInstance)
  have : IsNoetherianRing (AddMonoidAlgebra k X) := Algebra.FiniteType.isNoetherianRing k _
  let σ (z : kˣ) : AddMonoidAlgebra k X →ₐ[k] AddMonoidAlgebra k X :=
    AddMonoidAlgebra.lift k _ X ((algebraMap k (AddMonoidAlgebra k X) : k →* _).comp
      (cocharacterPoint y z) * AddMonoidAlgebra.of k X)
  have hσ (z : kˣ) (x : X) (c : k) : σ z (.single x c) = .single x (c * ↑(z ^ y x)) := by
    rw [AddMonoidAlgebra.lift_single]
    show c • (algebraMap k (AddMonoidAlgebra k X) ↑(z ^ y x) * .single x 1) = _
    rw [← Algebra.smul_def, AddMonoidAlgebra.smul_single, AddMonoidAlgebra.smul_single]
    simp
  have hσσ (z : kˣ) (f : AddMonoidAlgebra k X) : σ z (σ z⁻¹ f) = f := by
    refine DFunLike.congr_fun (AddMonoidAlgebra.algHom_ext (φ₁ := (σ z).comp (σ z⁻¹))
      (φ₂ := AlgHom.id k _) (fun x => ?_) (Subsingleton.elim _ _)) f
    show σ z (σ z⁻¹ (.single x 1)) = .single x 1
    rw [hσ, hσ, one_mul, ← Units.val_mul, inv_zpow, inv_mul_cancel, Units.val_one]
  have hα' (z : kˣ) : σ z (1 - .single α 1) = 1 - .single α 1 := by simp [hσ, hα]
  have hI (z : kˣ) : I.comap (σ z : AddMonoidAlgebra k X →+* _) = I := by
    ext f
    rw [Ideal.mem_comap, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
    refine ⟨fun h => ?_, fun h => hα' z ▸ map_dvd (σ z) h⟩
    have h := map_dvd (σ z⁻¹) h
    have h' := hσσ z⁻¹ f
    rw [inv_inv] at h'
    rwa [hα', RingHom.coe_coe, h'] at h
  have hmem (z : kˣ) : q.comap (σ z) ∈ I.minimalPrimes := by
    have h := Ideal.minimalPrimes_comap_of_surjective (f := (σ z : AddMonoidAlgebra k X →+* _))
      (fun f => ⟨_, hσσ z f⟩) hq
    rwa [hI] at h
  let u : kˣ := Units.mk0 2 two_ne_zero
  have := (Ideal.finite_minimalPrimes_of_isNoetherianRing _ I).to_subtype
  obtain ⟨m, n, hmn, h⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ =>
    (⟨_, hmem (u ^ n)⟩ : I.minimalPrimes)
  have hu : (↑((u ^ m) ^ (-y β)) : k) - ↑((u ^ n) ^ (-y β)) ≠ 0 := fun h => hmn (by
    rw [sub_eq_zero, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul] at h
    have h : (2 : ℚ) ^ (m * -y β) = 2 ^ (n * -y β) := Rat.cast_injective (α := k) (by
      simpa [u] using h)
    exact Nat.cast_injective (mul_right_cancel₀ (neg_ne_zero.2 hβ)
      (zpow_right_injective₀ two_pos (by norm_num) h)))
  have hg (z : kˣ) : 1 - AddMonoidAlgebra.single β (↑(z ^ (-y β)) : k) ∈ q.comap (σ z) := by
    rwa [Ideal.mem_comap, map_sub, map_one, hσ, ← Units.val_mul, ← zpow_add, neg_add_cancel,
      zpow_zero, Units.val_one]
  have h : q.comap (σ (u ^ m)) = q.comap (σ (u ^ n)) := congrArg Subtype.val h
  have h1 := sub_mem (hg (u ^ n)) (h ▸ hg (u ^ m))
  rw [sub_sub_sub_cancel_left, ← AddMonoidAlgebra.single_sub] at h1
  refine (hmem _).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 (.of_mul_eq_one
    (.single (-β) (↑((u ^ m) ^ (-y β)) - ↑((u ^ n) ^ (-y β)))⁻¹) ?_))
  rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_inv_cancel₀ hu]
  rfl

/-- A function on the torus whose zeros near a point `t` are in the kernels of roots has a zero in
the kernels of one pair of opposite roots only. -/
private theorem exists_root_eq_one_iff [IsAlgClosed k] [Module.Free ℤ X] {ι Y : Type*} [Fintype ι]
    [AddCommGroup Y] (P : RootPairing ι ℤ X Y) [P.IsReduced] {a b p : AddMonoidAlgebra k X}
    (h : b * ∏ i, (1 - AddMonoidAlgebra.single (P.root i) 1) = a * p)
    {t : AddMonoidAlgebra k X →ₐ[k] k} (hb : t b ≠ 0) (hp : t p = 0) :
    ∃ (s : AddMonoidAlgebra k X →ₐ[k] k) (i : ι), s b ≠ 0 ∧ s p = 0 ∧
      ∀ j, s (.single (P.root j) 1) = 1 ↔ j = i ∨ j = P.reflectionPerm i i := by
  classical
  have : Algebra.FiniteType k (AddMonoidAlgebra k X) :=
    AddMonoidAlgebra.finiteType_iff_group_fg.2 (Module.Finite.iff_addGroup_fg.1 inferInstance)
  have : IsNoetherianRing (AddMonoidAlgebra k X) := Algebra.FiniteType.isNoetherianRing k _
  have : UniqueSums X :=
    (Module.Free.chooseBasis ℤ X).repr.toAddEquiv.uniqueSums_iff.2 inferInstance
  have : IsDomain (AddMonoidAlgebra k X) := NoZeroDivisors.to_isDomain _
  have := RingHom.ker_isPrime (t : AddMonoidAlgebra k X →+* k)
  obtain ⟨q, hq, hqt⟩ := Ideal.exists_minimalPrimes_le (I := Ideal.span {p})
    (J := RingHom.ker (t : AddMonoidAlgebra k X →+* k)) ((Ideal.span_singleton_le_iff_mem _).2 hp)
  have := hq.isPrime
  have hpq : p ∈ q := hq.1.2 (Ideal.mem_span_singleton_self p)
  have hbq : b ∉ q := fun h => hb (hqt h)
  have hq1 : q.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ q hq
  obtain ⟨i, -, hi⟩ := Ideal.IsPrime.prod_mem_iff.1
    ((‹q.IsPrime›.mem_or_mem (h ▸ q.mul_mem_left a hpq)).resolve_left hbq)
  have hmin : q ∈ (Ideal.span {1 - AddMonoidAlgebra.single (P.root i) (1 : k)}).minimalPrimes := by
    obtain ⟨r, hr, hle⟩ := Ideal.exists_minimalPrimes_le ((Ideal.span_singleton_le_iff_mem q).2 hi)
    have := hr.isPrime
    have h0 : (⊥ : Ideal (AddMonoidAlgebra k X)) < r := by
      refine bot_lt_iff_ne_bot.2 fun h => ?_
      have h := hr.1.2 (Ideal.mem_span_singleton_self _)
      rw [‹r = ⊥›, Ideal.mem_bot, sub_eq_zero] at h
      exact P.ne_zero i (AddMonoidAlgebra.of_injective (R := k) h.symm)
    have h1 : 1 ≤ r.height := Order.one_le_iff_pos.2 (zero_le.trans_lt
      (Ideal.height_strict_mono_of_isPrime_of_isPrime h0))
    rwa [← Ideal.eq_of_le_of_height_le _ hle (hq1.trans h1)]
  have hj (j : ι) (hj : 1 - AddMonoidAlgebra.single (P.root j) 1 ∈ q) :
      j = i ∨ j = P.reflectionPerm i i := by
    by_contra hne
    rw [not_or] at hne
    have hli : LinearIndependent ℤ ![P.root i, P.root j] := by
      by_contra h
      rcases RootPairing.IsReduced.eq_or_eq_neg i j h with h | h
      · exact hne.1 (P.root.injective h.symm)
      · exact hne.2 (P.root.injective (by
          rw [P.root_reflectionPerm, P.reflection_apply_self, h, neg_neg]))
    have h4 := P.linearIndependent_iff_coxeterWeight_ne_four.1 hli
    refine notMem_of_mem_minimalPrimes ((2 : ℤ) • P.coroot' j - P.pairing i j • P.coroot' i) ?_ ?_
      hmin hj
    · simp [mul_comm]
    · refine fun h => h4 ?_
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, P.root_coroot'_eq_pairing,
        P.pairing_same, smul_eq_mul] at h
      rw [RootPairing.coxeterWeight]
      linarith
  let c : AddMonoidAlgebra k X :=
    b * ∏ j with ¬ (j = i ∨ j = P.reflectionPerm i i), (1 - .single (P.root j) 1)
  have hc : Ideal.Quotient.mk q c ≠ 0 := fun h => by
    obtain ⟨j, hj', h⟩ := Ideal.IsPrime.prod_mem_iff.1
      ((‹q.IsPrime›.mem_or_mem (Ideal.Quotient.eq_zero_iff_mem.1 h)).resolve_left hbq)
    exact (Finset.mem_filter.1 hj').2 (hj j h)
  obtain ⟨s, hs⟩ : ∃ s : AddMonoidAlgebra k X ⧸ q →ₐ[k] k, s (Ideal.Quotient.mk q c) ≠ 0 := by
    by_contra h
    exact hc (OpenOrbit.eq_zero_of_forall_point (k := k) _ fun s => not_not.1 fun h' => h ⟨s, h'⟩)
  have hsq {f : AddMonoidAlgebra k X} (hf : f ∈ q) : s (Ideal.Quotient.mk q f) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hf, map_zero]
  rw [map_mul, map_mul, mul_ne_zero_iff, map_prod, map_prod, Finset.prod_ne_zero_iff] at hs
  have h1 : s (Ideal.Quotient.mk q (.single (P.root i) 1)) = 1 := by
    have h := hsq hi
    rwa [map_sub, map_sub, map_one, map_one, sub_eq_zero, eq_comm] at h
  refine ⟨s.comp (Ideal.Quotient.mkₐ k q), i, hs.1, hsq hpq, fun j => ⟨fun h => ?_, ?_⟩⟩
  · by_contra hne
    refine hs.2 j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hne⟩) ?_
    rw [map_sub, map_sub, map_one, map_one, sub_eq_zero]
    exact h.symm
  · rintro (rfl | rfl)
    · exact h1
    · show s (Ideal.Quotient.mk q _) = 1
      rw [← mul_one (s _), ← h1, ← map_mul, ← map_mul, AddMonoidAlgebra.single_mul_single,
        P.root_reflectionPerm, P.reflection_apply_self, neg_add_cancel, h1, mul_one]
      exact map_one (s.comp (Ideal.Quotient.mkₐ k q))

end Walls

section Points

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {δ : H}

/-- A class function takes the same value at conjugate points over every algebra. -/
theorem toAlgHom_conj (hδ : δ ∈ classFunctions k H) {R : Type*} [CommRing R] [Algebra k R]
    (g x : Points k H R) : (g * x * g⁻¹).toAlgHom δ = x.toAlgHom δ := by
  have hpt (g x : Points k H k) : (g * x * g⁻¹).toAlgHom δ = x.toAlgHom δ := by
    conv_rhs => rw [← mem_classFunctions.1 hδ g.toAlgHom]
    rw [pointConjugation, AlgHom.comp_apply, apply_leftShift]
    refine Eq.trans ?_ (apply_rightShift (pointInv g.toAlgHom) (g * x).toAlgHom δ).symm
    rw [Points.toAlgHom, Units.val_mul, Units.val_inv_eq_inv_val]
    rfl
  let u₁ : Points k H (H ⊗[k] H) := .ofAlgHom k H Algebra.TensorProduct.includeLeft
  let u₂ : Points k H (H ⊗[k] H) := .ofAlgHom k H Algebra.TensorProduct.includeRight
  have : Algebra.FiniteType k (H ⊗[k] H) := .trans ‹Algebra.FiniteType k H› inferInstance
  have : IsReduced (H ⊗[k] H) := isReduced_of_charZero (k := k)
  have h0 : (u₁ * u₂ * u₁⁻¹).toAlgHom δ - u₂.toAlgHom δ = 0 :=
    OpenOrbit.eq_zero_of_forall_point (k := k) _ fun y => by
      have h := hpt (pointsMap k H y u₁) (pointsMap k H y u₂)
      rw [← map_mul, ← map_inv, ← map_mul] at h
      exact (map_sub _ _ _).trans (sub_eq_zero.2 h)
  let φ : H ⊗[k] H →ₐ[k] R := Algebra.TensorProduct.lift g.toAlgHom x.toAlgHom fun _ _ => .all _ _
  have e₁ : pointsMap k H φ u₁ = g := Points.toAlgHom_injective (AlgHom.ext fun a => by
    rw [Points.pointsMap_ofAlgHom, Points.toAlgHom_ofAlgHom]
    simp [φ])
  have e₂ : pointsMap k H φ u₂ = x := Points.toAlgHom_injective (AlgHom.ext fun a => by
    rw [Points.pointsMap_ofAlgHom, Points.toAlgHom_ofAlgHom]
    simp [φ])
  have h : (pointsMap k H φ (u₁ * u₂ * u₁⁻¹)).toAlgHom δ = (pointsMap k H φ u₂).toAlgHom δ :=
    congrArg φ (sub_eq_zero.1 h0)
  rwa [map_mul, map_mul, map_inv, e₁, e₂] at h

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y)

/-- The value of a class function at the product of a point `t` of the torus with a point of a root
subgroup is its value at `t`. -/
theorem toAlgHom_tor_mul_x (hδ : δ ∈ classFunctions k H) {R : Type*} [CommRing R]
    [Algebra k R] (t : Multiplicative X →* R) (i : ι) (r : R) :
    (D.tor t * D.x i r).toAlgHom δ = (D.tor t).toAlgHom δ := by
  let c : R →ₐ[k] Polynomial R := (Polynomial.CAlgHom (R := R) (A := R)).restrictScalars k
  let e : Polynomial R →ₐ[k] R := (Polynomial.aeval (0 : R)).restrictScalars k
  let L : Polynomial R →ₐ[k] LaurentPolynomial R := Polynomial.toLaurentAlg.restrictScalars k
  have hL : Function.Injective L := Polynomial.toLaurent_injective
  let v : (LaurentPolynomial R)ˣ := universalUnit R
  have hv : L Polynomial.X = v := Polynomial.toLaurent_X
  let t' : Multiplicative X →* Polynomial R := (c : R →* Polynomial R).comp t
  have key : pointsMap k H L (D.tor t' * D.x i (Polynomial.X ^ 2 * c r)) =
      D.cotor i v * pointsMap k H L (D.tor t' * D.x i (c r)) * (D.cotor i v)⁻¹ := by
    rw [map_mul, map_mul, D.map_tor, D.map_x, D.map_x, map_mul, map_pow, hv, ← D.cotor_x,
      ← mul_assoc, ← mul_assoc, ← mul_assoc, CellDatum.cotor, D.tor_comm]
  have h := congrArg (fun z => z.toAlgHom δ) key
  simp only [toAlgHom_conj hδ, Points.toAlgHom_pointsMap, AlgHom.comp_apply] at h
  have h' := congrArg e (hL h)
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, ← Points.toAlgHom_pointsMap,
    ← Points.toAlgHom_pointsMap, map_mul, map_mul, D.map_tor, D.map_x, D.map_x] at h'
  have he : (e : Polynomial R →* R).comp t' = t := MonoidHom.ext fun y => Polynomial.eval_C
  rw [he] at h'
  have h1 : e (Polynomial.X ^ 2 * c r) = 0 := by simp [e]
  have h2 : e (c r) = r := Polynomial.eval_C
  rw [h1, h2, D.x_zero, mul_one] at h'
  exact h'.symm

/-- If `α (t) = 1`, a class function has the same value at `t x_α(1 - z⁻¹) x_{-α}(z - 1)` as at
`t α^∨(z)`. -/
theorem toAlgHom_tor_mul_x_mul_x (hδ : δ ∈ classFunctions k H) {R : Type*} [CommRing R]
    [Algebra k R] (t : Multiplicative X →* R) {i : ι} (ht : t (ofAdd (D.P.root i)) = 1) (z : Rˣ) :
    (D.tor t * D.x i (1 - ↑z⁻¹ : R) * D.x (D.opp i) (z - 1 : R)).toAlgHom δ =
      (D.tor (t * cocharacterPoint (D.P.coroot' i) z)).toAlgHom δ := by
  have h1 : D.cotor i z * D.x i (↑z⁻¹ ^ 2 : R) = D.x i (1 : R) * D.cotor i z := by
    rw [mul_inv_eq_iff_eq_mul.1 (D.cotor_x i z _), ← mul_pow, Units.mul_inv, one_pow]
  have h2 : D.x i (1 - ↑z⁻¹ : R) * D.x (D.opp i) (z : R) =
      D.x (D.opp i) (1 : R) * (D.cotor i z * D.x i (↑z⁻¹ - ↑z⁻¹ ^ 2 : R)) := by
    have h := D.x_neg_eq (R := R) i 1
    rw [inv_one, Units.val_one] at h
    have e1 (c : Points k H R) : D.x i (1 - ↑z⁻¹ : R) * (D.x i (↑z⁻¹ : R) * c) = D.x i 1 * c := by
      rw [← mul_assoc, ← D.x_add, sub_add_cancel]
    have e2 (c : Points k H R) : D.w i * (D.cotor i z * c) = D.cotor i z⁻¹ * (D.w i * c) := by
      rw [← mul_assoc, D.w_cotor, mul_assoc]
    have e3 (c : Points k H R) :
        D.cotor i (-1) * (D.cotor i z⁻¹ * c) = D.cotor i (-z⁻¹) * c := by
      rw [← mul_assoc, ← D.cotor_mul, neg_one_mul]
    rw [D.x_neg_eq, h, mul_assoc _ (D.x i 1), ← mul_assoc (D.x i 1) (D.cotor i z), ← h1,
      mul_assoc (D.cotor i z), ← D.x_add, add_sub_cancel]
    simp only [mul_assoc, e1, e2, e3]
  have h3 : D.tor t * D.x (D.opp i) (1 : R) = D.x (D.opp i) (1 : R) * D.tor t := by
    have h0 : t (ofAdd (D.P.root (D.opp i))) = 1 := by
      have h := map_mul t (ofAdd (D.P.root i)) (ofAdd (-D.P.root i))
      rw [ht, one_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero, map_one] at h
      rw [D.P.root_reflectionPerm, D.P.reflection_apply_self, ← h]
    rw [mul_inv_eq_iff_eq_mul.1 (D.tor_x t _ _), h0, one_mul]
  have h4 : D.tor t * D.x i (1 - ↑z⁻¹ : R) * D.x (D.opp i) (z - 1 : R) = D.x (D.opp i) 1 *
      (D.tor (t * cocharacterPoint (D.P.coroot' i) z) * D.x i (↑z⁻¹ - ↑z⁻¹ ^ 2 : R)) *
        (D.x (D.opp i) 1)⁻¹ := by
    rw [sub_eq_add_neg (z : R), D.x_add, ← D.x_inv, ← mul_assoc, mul_assoc (D.tor t), h2,
      ← mul_assoc, h3, mul_assoc _ (D.tor t), ← mul_assoc (D.tor t), CellDatum.cotor,
      CellDatum.tor, CellDatum.tor, ← torusPoint_mul, CellDatum.tor]
  rw [h4, toAlgHom_conj hδ, toAlgHom_tor_mul_x D hδ]

variable [Fintype ι]

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] in
/-- The value of the discriminant at a point of the torus. -/
theorem toAlgHom_tor_discriminant
    (hδt : D.torus δ = ∏ i, (1 - AddMonoidAlgebra.single (D.P.root i) 1)) {R : Type*} [CommRing R]
    [Algebra k R] (t : Multiplicative X →* R) :
    (D.tor t).toAlgHom δ = ∏ i, (1 - t (ofAdd (D.P.root i))) := by
  rw [CellDatum.tor, HopfAlgebra.torusPoint, Points.toAlgHom_ofAlgHom]
  refine (congrArg (AddMonoidAlgebra.lift k R X t) hδt).trans ?_
  rw [map_prod]
  simp

/-- The discriminant is squarefree near a point of the torus where only the roots `α` and `-α` have
the value one. -/
private theorem apply_ne_zero_of_root_eq_one_iff (hδ : δ ∈ classFunctions k H)
    (hδt : D.torus δ = ∏ i, (1 - AddMonoidAlgebra.single (D.P.root i) 1))
    {t : Multiplicative X →* k} {i : ι}
    (ht : ∀ j, t (ofAdd (D.P.root j)) = 1 ↔ j = i ∨ j = D.opp i) {a b p : H}
    (h : b * δ = a * p ^ 2) (hb : (D.tor t).toAlgHom b ≠ 0) : (D.tor t).toAlgHom p ≠ 0 := by
  classical
  let s (R : Type u) [CommRing R] [Algebra k R] : Multiplicative X →* R :=
    (algebraMap k R : k →* R).comp t
  let g : Points k H (MvPolynomial (Fin 2) k) := D.tor (s _) * D.x i (.X 0) * D.x (D.opp i) (.X 1)
  have hg {R : Type u} [CommRing R] [Algebra k R] (f : MvPolynomial (Fin 2) k →ₐ[k] R) (c : H) :
      f (g.toAlgHom c) =
        (D.tor (s R) * D.x i (f (.X 0)) * D.x (D.opp i) (f (.X 1))).toAlgHom c := by
    have hf : (f : MvPolynomial (Fin 2) k →* R).comp (s _) = s R :=
      MonoidHom.ext fun y => f.commutes _
    rw [← AlgHom.comp_apply, ← Points.toAlgHom_pointsMap, map_mul, map_mul, D.map_tor, D.map_x,
      D.map_x, hf]
  have hdvd (m : Fin 2) : (.X m : MvPolynomial (Fin 2) k) ∣ g.toAlgHom δ := by
    have h0 : Ideal.Quotient.mkₐ k (Ideal.span {(.X m : MvPolynomial (Fin 2) k)}) (.X m) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
    refine (hg (Ideal.Quotient.mkₐ k _) δ).trans (Eq.trans (b := (D.tor (s _)).toAlgHom δ) ?_ ?_)
    · match m with
      | 0 => rw [h0, D.x_zero, mul_one, toAlgHom_tor_mul_x D hδ]
      | 1 => rw [h0, D.x_zero, mul_one, toAlgHom_tor_mul_x D hδ]
    · rw [toAlgHom_tor_discriminant D hδt]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [s, (ht i).2 (.inl rfl)]
  obtain ⟨d, hd⟩ : ∃ d, g.toAlgHom δ = .X 0 * .X 1 * d := by
    obtain ⟨c, hc⟩ := hdvd 0
    obtain ⟨d, rfl⟩ := (MvPolynomial.X_prime.dvd_or_dvd (hc ▸ hdvd 1)).resolve_left
      fun h => by simpa using MvPolynomial.X_dvd_X.1 h
    exact ⟨d, by rw [hc, mul_assoc]⟩
  let z : (LaurentPolynomial k)ˣ := universalUnit k
  let f : MvPolynomial (Fin 2) k →ₐ[k] LaurentPolynomial k := MvPolynomial.aeval ![1 - ↑z⁻¹, z - 1]
  let v : LaurentPolynomial k →ₐ[k] k := AddMonoidAlgebra.lift k k ℤ 1
  have hv : Units.map (v : LaurentPolynomial k →* k) z = 1 := Units.ext (by
    show v (universalUnit k : LaurentPolynomial k) = 1
    rw [universalUnit, IsUnit.unit_spec, LaurentPolynomial.T]
    show v (AddMonoidAlgebra.single 1 1) = _
    rw [AddMonoidAlgebra.lift_single, one_smul]
    simp)
  have hv' : v z = 1 := congrArg Units.val hv
  have hv'' : v ↑z⁻¹ = 1 := congrArg Units.val (inv_eq_one.2 hv)
  have hz1 : (z : LaurentPolynomial k) - 1 ≠ 0 := fun h => by
    have h : (.X : Polynomial k) = 1 := Polynomial.toLaurent_injective (by
      rw [map_one, ← sub_eq_zero.1 h]
      exact Polynomial.toLaurent_X)
    simpa using congrArg Polynomial.natDegree h
  have hz2 : 1 - (↑z⁻¹ : LaurentPolynomial k) ≠ 0 := fun h => hz1 (by
    have h := congrArg (fun x => (z : LaurentPolynomial k) * x) h
    simpa [mul_sub] using h)
  have hi : D.P.pairing (D.opp i) i = -2 := by
    rw [D.P.pairing_reflectionPerm_self_left, D.P.pairing_same]
  have hne : D.opp i ≠ i := fun h => by
    rw [h, D.P.pairing_same] at hi
    norm_num at hi
  let r : LaurentPolynomial k := ∏ j ∈ (Finset.univ.erase i).erase (D.opp i),
    (1 - algebraMap k _ (t (ofAdd (D.P.root j))) * ↑(z ^ D.P.pairing j i))
  have hf0 : f (.X 0) = 1 - ↑z⁻¹ := MvPolynomial.aeval_X _ _
  have hf1 : f (.X 1) = z - 1 := MvPolynomial.aeval_X _ _
  have hfd : f d = -((z + 1) * (1 + ↑z⁻¹) * r) := by
    refine mul_left_cancel₀ (mul_ne_zero hz2 hz1) ?_
    have h1 : f (g.toAlgHom δ) = (1 - ↑z⁻¹) * (z - 1) * f d := by
      rw [hd, map_mul, map_mul, hf0, hf1]
    rw [← h1, hg, hf0, hf1, toAlgHom_tor_mul_x_mul_x D hδ, toAlgHom_tor_discriminant D hδt,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩)]
    · have hval (j : ι) : (s (LaurentPolynomial k) * cocharacterPoint (D.P.coroot' i) z)
          (ofAdd (D.P.root j)) = algebraMap k _ (t (ofAdd (D.P.root j))) * ↑(z ^ D.P.pairing j i) :=
        rfl
      simp only [hval]
      rw [(ht _).2 (.inl rfl), (ht _).2 (.inr rfl), hi, D.P.pairing_same, zpow_neg, ← inv_zpow]
      simp only [map_one, zpow_ofNat, Units.val_pow_eq_pow_val]
      ring
    · exact (congrArg (algebraMap k _) ((ht i).2 (.inl rfl))).trans (map_one _)
  have hev (c : H) : v (f (g.toAlgHom c)) = (D.tor t).toAlgHom c := by
    refine (hg (v.comp f) c).trans ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, hf0, hf1, map_sub, map_sub, hv', hv'', map_one,
      sub_self, D.x_zero, D.x_zero, mul_one, mul_one]
    rfl
  rw [← hev] at hb ⊢
  refine map_ne_zero_of_mul_eq_mul_sq (f := (v.comp f : MvPolynomial (Fin 2) k →+* k)) (u := .X 0)
    (v := .X 1) (a := g.toAlgHom a) (d := d) MvPolynomial.X_prime MvPolynomial.X_prime (by simp)
    (by simp) ?_ ?_ ?_ hb ?_
  · exact (congrArg v hf0).trans (by rw [map_sub, map_one, hv'', sub_self])
  · exact (congrArg v hf1).trans (by rw [map_sub, map_one, hv', sub_self])
  · rw [← hd, ← map_mul, h, map_mul, map_pow]
  · refine (congrArg v hfd).trans_ne ?_
    rw [map_neg, map_mul, map_mul, map_add, map_add, map_one, hv', hv'', map_prod]
    refine neg_ne_zero.2 (mul_ne_zero (by norm_num) (Finset.prod_ne_zero_iff.2 fun j hj => ?_))
    have hz : v ↑(z ^ D.P.pairing j i) = 1 :=
      congrArg Units.val ((map_zpow _ z _).trans (by rw [hv, one_zpow]) :
        Units.map (v : LaurentPolynomial k →* k) (z ^ D.P.pairing j i) = 1)
    rw [map_sub, map_one, map_mul, hz, v.commutes, mul_one, sub_ne_zero, ne_comm]
    simpa [ht, not_or, and_comm] using hj

/-- **The discriminant of a reductive group is squarefree** near each point `t` of the torus: if its
multiple by a function with `b (t) ≠ 0` is divisible by a square `p ^ 2`, then `p (t) ≠ 0`. -/
theorem apply_ne_zero_of_sq_dvd_discriminant [Module.Free ℤ X] [Module.Finite ℤ X]
    [D.P.IsReduced] (hδ : δ ∈ classFunctions k H)
    (hδt : D.torus δ = ∏ i, (1 - AddMonoidAlgebra.single (D.P.root i) 1))
    (t : Multiplicative X →* k) {a b p : H} (h : b * δ = a * p ^ 2)
    (hb : (D.tor t).toAlgHom b ≠ 0) : (D.tor t).toAlgHom p ≠ 0 := by
  intro hp
  obtain ⟨s, i, hsb, hsp, hs⟩ := exists_root_eq_one_iff D.P (t := AddMonoidAlgebra.lift k k X t)
    (a := D.torus a * D.torus p) (b := D.torus b) (p := D.torus p)
    (by rw [← hδt, ← map_mul, h, map_mul, map_pow, sq, mul_assoc]) hb hp
  obtain ⟨s, rfl⟩ := (AddMonoidAlgebra.lift k k X).surjective s
  exact apply_ne_zero_of_root_eq_one_iff D hδ hδt (t := s) (i := i) (fun j => by simpa using hs j) h
    hsb hsp

end Points

end StatementNotions.GenusOne
