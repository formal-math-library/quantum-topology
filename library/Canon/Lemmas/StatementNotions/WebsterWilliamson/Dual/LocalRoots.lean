import Canon.Lemmas.StatementNotions.EtaleCohomology.Torsion
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.LineUnits
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Etale.RootFunctions

/-!
# Roots of units on the charts of a quotient stack

Locally for the étale topology the units of charts have `ℓ`-th roots, and those whose order is a
power of `ℓ` come from the algebraically closed field `F`. The systems of successive roots of one in
this field form a twist of the `ℓ`-adic integers.

## Main results

All names are in `WebsterWilliamson.LineChart`.

* `isLocallySurjective_nsmul_freeUnits`: the units have roots.
* `isLocallySurjective_fieldRootsπ`: the roots of unity come from the field.
* `injective_tateTwistι`, `imageSieve_tateTwistι_mem`: the systems of roots of one.
-/

open CategoryTheory StatementNotions.EtaleCohomology Opposite

noncomputable section

namespace WebsterWilliamson

open QuotientStack

/-- Two roots of unity that agree at a point of the spectrum agree near it. -/
theorem exists_notMem_algebraMap_eq {A : Type*} [CommRing A] {N : ℕ} (hN₀ : N ≠ 0)
    (hN : IsUnit (N : A)) {x y : A} (hx : x ^ N = 1) (hy : y ^ N = 1) {P : PrimeSpectrum A}
    (h : x - y ∈ P.asIdeal) : ∃ a ∉ P.asIdeal,
      algebraMap A (Localization.Away a) x = algebraMap A (Localization.Away a) y := by
  let a := ∑ i ∈ Finset.range N, x ^ i * y ^ (N - 1 - i)
  refine ⟨a, ?_, ?_⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem]
    simp only [a, map_sum, map_mul, map_pow, Ideal.Quotient.eq.2 h, geom_sum₂_self]
    rw [← map_natCast (Ideal.Quotient.mk P.asIdeal), ← map_pow, ← map_mul]
    exact ((hN.mul ((IsUnit.of_pow_eq_one hy hN₀).pow _)).map _).ne_zero
  · rw [← sub_eq_zero, ← map_sub,
      ← (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a).mul_right_eq_zero,
      ← map_mul, geom_sum₂_mul, hx, hy, sub_self, map_zero]

section

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime]
  [NeZero (ℓ : k)]

theorem smul_rootOfUnity_eq_iff {n : ℕ} {r s : ℤ_[ℓ]} :
    r • rootOfUnity k F ℓ n = s • rootOfUnity k F ℓ n ↔
      r ≡ s [SMOD (IsLocalRing.maximalIdeal ℤ_[ℓ] ^ n • ⊤ : Ideal ℤ_[ℓ])] := by
  rw [PadicInt.maximalIdeal_eq_span_p, smul_eq_mul, Ideal.mul_top]
  exact (PowerTorsion.bijective_multiples (isPrimitiveRoot_rootOfUnity k F ℓ n)).1.eq_iff
    (a := Submodule.Quotient.mk r) (b := Submodule.Quotient.mk s)

variable (k) in
/-- A system of successive roots of one is a multiple of the primitive roots of unity. -/
theorem exists_smul_rootOfUnity {x : ℕ → Additive Fˣ} (hx : ∀ n, ℓ • x (n + 1) = x n)
    (h₀ : x 0 = 0) : ∃ r : ℤ_[ℓ], ∀ n, (r • rootOfUnity k F ℓ n).val = x n := by
  have h (m i : ℕ) : ℓ ^ i • x (m + i) = x m := by
    induction i with
    | zero => exact one_smul _ _
    | succ i ih => rw [pow_succ, mul_smul, ← add_assoc, hx, ih]
  let y (n : ℕ) : PowerTorsion ℓ n (Additive Fˣ) :=
    .mk (x n) ((congrArg (ℓ ^ n • x ·) (zero_add n).symm).trans ((h 0 n).trans h₀))
  have hy (n : ℕ) : ∃ r : ℤ_[ℓ], r • rootOfUnity k F ℓ n = y n := by
    obtain ⟨r, hr⟩ := (PowerTorsion.bijective_multiples
      (isPrimitiveRoot_rootOfUnity k F ℓ n)).2 (y n)
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ r
    exact ⟨r, hr⟩
  choose r hr using hy
  obtain ⟨s, hs⟩ := IsPrecomplete.prec' (I := IsLocalRing.maximalIdeal ℤ_[ℓ]) r fun {m n} hmn ↦
    (smul_rootOfUnity_eq_iff (k := k) (F := F)).1 (by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hmn
      rw [hr, ← map_rootOfUnity k F ℓ hmn, ← map_smul, hr]
      refine PowerTorsion.ext ?_
      rw [PowerTorsion.val_map, Nat.add_sub_cancel_left]
      exact (h m i).symm)
  exact ⟨s, fun n ↦ congrArg PowerTorsion.val
    ((smul_rootOfUnity_eq_iff.2 (hs n)).symm.trans (hr n))⟩

end

variable {k F : Type} [Field k] [Fintype k] [Field F] [Algebra k F] [Algebra.IsAlgebraic k F]
  {S : QuotientStack k} (χ : Character S)

namespace LineChart

variable (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : k)]

/-- Units of charts have roots locally. -/
theorem isLocallySurjective_nsmul_freeUnits : Presheaf.IsLocallySurjective (etaleTopology S F)
    (Functor.whiskerLeft (χ.lineCharts F).op (ℓ • 𝟙 (freePresheaf ℓ (units k F)))) where
  imageSieve_mem {p} s P := by
    let π (q : Chart S F) := (freePresheafπ ℓ (units k F)).app (op ((χ.lineCharts F).obj q))
    obtain ⟨u, rfl⟩ : ∃ u : Additive p.ringˣ, π p u = s :=
      surjective_freePresheafπ ℓ (units k F) _ s
    have hℓ : IsUnit (ℓ : p.ring) := by
      simpa using (NeZero.ne (ℓ : k)).isUnit.map (algebraMap k p.ring)
    obtain ⟨A, _, _, _, _, v, hv⟩ := exists_cover_pow_eq (Fact.out : ℓ.Prime).ne_zero hℓ u.toMul
    let v' : Additive (p.ofEtale A).ringˣ := .ofMul v
    exact ⟨_, p.ofEtaleMap A, ⟨π (p.ofEtale A) v', (map_nsmul (π (p.ofEtale A)).hom ℓ v').symm.trans
      (congrArg (fun w : Additive (p.ofEtale A).ringˣ ↦ π (p.ofEtale A) w) hv)⟩,
      p.isEtale_ofEtaleMap A, PrimeSpectrum.comap_surjective_of_faithfullyFlat (B := A) P⟩

variable [IsAlgClosed F]

/-- Roots of unity come from the field locally. -/
instance isLocallySurjective_fieldRootsπ : Presheaf.IsLocallySurjective (etaleTopology S F)
    (Functor.whiskerLeft (χ.lineCharts F).op (fieldRootsπ (k := k) (F := F) ℓ)) where
  imageSieve_mem {p} s P := by
    have hℓ : ℓ ≠ 0 := (Fact.out : ℓ.Prime).ne_zero
    have hr (x : Additive Fˣ) : ∃ y, ℓ • y = x := by
      obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x.toMul : F) (Nat.pos_of_ne_zero hℓ)
      exact ⟨.ofMul ((isUnit_pow_iff hℓ).1 (hy ▸ x.toMul.isUnit)).unit, Units.ext hy⟩
    choose r hr using hr
    obtain ⟨u, ⟨_, n, rfl⟩, hu⟩ := s
    have : NeZero (ℓ ^ n) := ⟨pow_ne_zero n hℓ⟩
    have hF : (primitiveRoots (ℓ ^ n) F).Nonempty := ⟨_, (mem_primitiveRoots (NeZero.pos _)).2
      (IsPrimitiveRoot.coe_units_iff.2 (isPrimitiveRoot_rootOfUnity k F ℓ n))⟩
    let v : Additive (rootsOfUnity (ℓ ^ n) p.ring) := .ofMul ⟨Additive.toMul u, hu⟩
    let ξ := rootsOfUnity.toFunction hF (algebraMap F p.ring) v P
    have hN : IsUnit ((ℓ ^ n : ℕ) : p.ring) := by
      simpa using ((NeZero.ne (ℓ : k)).isUnit.pow n).map (algebraMap k p.ring)
    have hξ : algebraMap F p.ring (ξ.toMul : Fˣ) ^ ℓ ^ n = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, ξ.toMul.2, Units.val_one, map_one]
    obtain ⟨a, ha, h⟩ := exists_notMem_algebraMap_eq (NeZero.ne _) hN (congrArg Units.val hu) hξ
      ((rootsOfUnity.toFunction_apply_eq_iff hF (algebraMap F p.ring) (u := v)).1 rfl)
    have : Algebra.Etale p.ring (Localization.Away a) := .of_isLocalizationAway a
    exact ⟨_, p.ofEtaleMap (Localization.Away a), ⟨⟨(fun i ↦ r^[i] (.ofMul (ξ.toMul : Fˣ)),
      ⟨.ofMul (ξ.toMul : Fˣ), ⟨_, n, rfl⟩, ξ.toMul.2⟩), fun i ↦ (congrArg (ℓ • ·)
        (Function.iterate_succ_apply' r i _)).trans (hr _), rfl⟩, Subtype.ext (Units.ext h.symm)⟩,
      p.isEtale_ofEtaleMap _,
      (PrimeSpectrum.localization_away_comap_range (Localization.Away a) a).ge ha⟩

theorem injective_tateTwistι (q : (LineChart k F)ᵒᵖ) :
    Function.Injective ((tateTwistι (k := k) (F := F) ℓ).app q) := fun (r : ℤ_[ℓ]) (s : ℤ_[ℓ]) h ↦
  sub_eq_zero.1 (IsHausdorff.haus' (I := IsLocalRing.maximalIdeal ℤ_[ℓ]) (r - s : ℤ_[ℓ]) fun n ↦
    SModEq.zero.2 (SModEq.sub_mem.1 (smul_rootOfUnity_eq_iff.1 (PowerTorsion.ext
      (congrFun congr(($h).1.1) n) : r • rootOfUnity k F ℓ n = s • rootOfUnity k F ℓ n))))

theorem imageSieve_tateTwistι_mem (p : (Chart S F)ᵒᵖ)
    (x : ((χ.lineCharts F).op ⋙ fieldRoots k F ℓ).obj p)
    (hx : (Functor.whiskerLeft (χ.lineCharts F).op (fieldRootsπ ℓ)).app p x = 0) :
    Presheaf.imageSieve (Functor.whiskerLeft (χ.lineCharts F).op (tateTwistι (k := k) (F := F) ℓ))
      x ∈ etaleTopology S F p.unop := fun P ↦ by
  have : Nontrivial p.unop.ring := P.nontrivial
  have h₀ : x.1.2 = 0 := Subtype.ext (Units.map_injective (algebraMap F p.unop.ring).injective
    (congr(($hx).1).trans (map_one (Units.map _)).symm))
  obtain ⟨r, hr⟩ := exists_smul_rootOfUnity k x.2.1 (x.2.2.trans congr(($h₀).1))
  exact ⟨p.unop, 𝟙 _, ⟨r, Eq.trans (Subtype.ext (Prod.ext (funext hr) h₀.symm))
    (ConcreteCategory.congr_hom (((χ.lineCharts F).op ⋙ fieldRoots k F ℓ).map_id p) x).symm⟩,
    .id, P, rfl⟩

end LineChart

end WebsterWilliamson
