import Canon.Lemmas.MainEquivalence.ParabolicComodules.AwaySquare
import Canon.Lemmas.MainEquivalence.ParabolicComodules.CellFactors

/-!
# Points of the open cell near a divisor

Let `s` be a regular element of a ring `R`, `R'` the ring of functions away from `s`, and `δ` a
point over `R'` of a group with cell matrices for generators of the weights.  The rows of these
matrices tell whether locally on `R` the point `δ` is a product of a point of the Borel subgroup
over `R`, the value at `s` of a cocharacter, and a point of the group over `R`.

## Main results

* `MainEquivalence.exists_localFactors`: integral and unimodular rows give factors.
* `MainEquivalence.rows_of_localFactors`: factors give such rows.
-/

universe u

open HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic

namespace MainEquivalence

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]

/-- The value of a cocharacter at a unit. -/
theorem torusPoint_cocharacterPoint_val (φ : H →ₐc[k] AddMonoidAlgebra k X) (ν : X →+ ℤ)
    {T : Type u} [CommRing T] [Algebra k T] {ψ : AddMonoidAlgebra k ℤ →ₐ[k] T} {x : Tˣ}
    (h : ψ (.single 1 1) = x) :
    (torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) (cocharacterPoint ν.toIntLinearMap x)).val =
      WithConv.toConv (ψ.comp ((AddMonoidAlgebra.mapDomainBialgHom k ν).comp φ : H →ₐ[k] _)) := by
  have h₁ : (ψ : AddMonoidAlgebra k ℤ →* T).comp (AddMonoidAlgebra.of k ℤ) =
      (Units.coeHom T).comp (zpowersHom Tˣ x) := MonoidHom.ext_mint (h.trans (by simp))
  have h₂ : AddMonoidAlgebra.lift k T X (cocharacterPoint ν.toIntLinearMap x) =
      ψ.comp (AddMonoidAlgebra.mapDomainBialgHom k ν : AddMonoidAlgebra k X →ₐ[k] _) := by
    refine AddMonoidAlgebra.algHom_ext (fun y => ?_) (Subsingleton.elim _ _)
    rw [AddMonoidAlgebra.lift_single, one_smul]
    refine (DFunLike.congr_fun h₁ (.ofAdd (ν y))).symm.trans (congrArg ψ ?_)
    exact (AddMonoidAlgebra.mapDomain_single (f := ν) (a := y) (r := (1 : k))).symm
  exact congrArg WithConv.toConv (congrArg (AlgHom.comp · (φ : H →ₐ[k] AddMonoidAlgebra k X)) h₂)

/-- Products of integral points and the value of a cocharacter have integral rows. -/
theorem mul_pointHom_mem_range {φ : H →ₐc[k] AddMonoidAlgebra k X} {ν : X →+ ℤ} {A K : Type u}
    [CommRing A] [Algebra k A] [CommRing K] [Algebra k K] {j : A →ₐ[k] K} {d n : ℕ}
    {C : Fin (d + 1) → Fin (d + 1) → H} (hC : FDComod.IsComatrix (k := k) C)
    (hw : ∀ p q, φ (C p q) ∈ Submodule.span k ((AddMonoidAlgebra.single · 1) '' {x | -n ≤ ν x}))
    {σ : Kˣ} (hσ : (σ : K) ∈ j.range) (y z : Points k H A) (p q : Fin (d + 1)) :
    (σ : K) ^ n * pointHom (pointsMap k H j y * torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X)
      (cocharacterPoint ν.toIntLinearMap σ) * pointsMap k H j z) (C p q) ∈ j.range := by
  have ht (p q) : (σ : K) ^ n * pointHom (torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X)
      (cocharacterPoint ν.toIntLinearMap σ)) (C p q) ∈ j.range := by
    let L : AddMonoidAlgebra k X →ₗ[k] K := LinearMap.mulLeft k ((σ : K) ^ n) ∘ₗ
      (AddMonoidAlgebra.lift k K X (cocharacterPoint ν.toIntLinearMap σ)).toLinearMap
    refine (Submodule.span_le (p := (Subalgebra.toSubmodule j.range).comap L)).2 ?_ (hw p q)
    rintro _ ⟨x, hx, rfl⟩
    change (σ : K) ^ n * AddMonoidAlgebra.lift k K X _ (.single x 1) ∈ j.range
    obtain ⟨i, hi⟩ := Int.le.dest hx
    have h : (n : ℤ) + ν x = i := by rw [← hi]; abel
    rw [AddMonoidAlgebra.lift_single, one_smul, cocharacterPoint_apply, ← Units.val_pow_eq_pow_val,
      ← Units.val_mul, ← zpow_natCast, ← zpow_add, AddMonoidHom.coe_toIntLinearMap, h, zpow_natCast,
      Units.val_pow_eq_pow_val]
    exact pow_mem hσ i
  rw [pointHom_mul_comatrix hC, Finset.mul_sum]
  refine sum_mem fun r _ => ?_
  rw [pointHom_mul_comatrix hC, ← mul_assoc, Finset.mul_sum]
  refine mul_mem (sum_mem fun r' _ => ?_) ⟨pointHom z (C r q), rfl⟩
  rw [mul_left_comm]
  exact mul_mem ⟨pointHom y (C p r'), rfl⟩ (ht _ _)

variable {φ : H →ₐc[k] AddMonoidAlgebra k X} {l ν : X →+ ℤ} {m : ℕ} {μ : Fin m → X}
  {d n : Fin m → ℕ} {C : ∀ i, Fin (d i + 1) → Fin (d i + 1) → H}
  (hC : ∀ i, IsCellMatrix φ l (μ i) (C i)) (hn : ∀ i, ν (μ i) = -n i) {I : Ideal H}
  (hI : attractorIdeal (innerAction φ) (-l) = I) {R R' : Type u} [CommRing R] [CommRing R']
  [Algebra k R] [Algebra k R'] [Algebra R R'] [IsScalarTower k R R'] {s : R}
  [IsLocalization.Away s R'] {δ : H →ₐ[k] R'} (hs : s ∈ nonZeroDivisors R)

include hC hn hI hs

/-- **Integral and unimodular rows give factors** of a point near a prime. -/
theorem exists_localFactors [Nonempty (Fin m)] (hμ : Submodule.span ℤ (Set.range μ) = ⊤)
    (hφ : Function.Surjective φ)
    (hker : RingHom.ker (φ : H →ₐ[k] AddMonoidAlgebra k X) ≤ fixedIdeal (innerAction φ) l)
    (h₁ : ∀ i p q, algebraMap R R' s ^ n i * δ (C i p q) ∈ (algebraMap R R').range)
    (h₂ : ∀ i, Ideal.span {r | ∃ q, algebraMap R R' r = algebraMap R R' s ^ n i * δ (C i 0 q)} = ⊤)
    (p : PrimeSpectrum R) :
    ∃ f ∉ p.asIdeal, ∃ (b : H ⧸ I →ₐ[k] Localization.Away f) (h : H →ₐ[k] Localization.Away f),
      ∀ {T : Type u} [CommRing T] [Algebra k T] (u : R' →ₐ[k] T) (v : Localization.Away f →ₐ[k] T)
        (ψ : AddMonoidAlgebra k ℤ →ₐ[k] T), (∀ r, u (algebraMap R R' r) = v (algebraMap R _ r)) →
          ψ (.single 1 1) = u (algebraMap R R' s) →
            WithConv.toConv (u.comp δ) =
              WithConv.toConv ((v.comp b).comp (Ideal.Quotient.mkₐ k I)) *
                WithConv.toConv (ψ.comp ((AddMonoidAlgebra.mapDomainBialgHom k ν).comp φ :
                  H →ₐ[k] _)) * WithConv.toConv (v.comp h) := by
  subst hI
  obtain ⟨i⟩ := ‹Nonempty (Fin m)›
  have hR : Function.Injective (algebraMap R R') :=
    IsLocalization.injective R' (Submonoid.powers_le.2 hs)
  choose a ha using h₁ i 0
  obtain ⟨q, hq⟩ : ∃ q, a q ∉ p.asIdeal := by
    by_contra! h
    refine p.isPrime.ne_top (top_le_iff.1 ((h₂ i).ge.trans (Ideal.span_le.2 ?_)))
    rintro r ⟨q, hr⟩
    exact hR ((ha q).trans hr.symm) ▸ h q
  obtain ⟨γ, hγ⟩ := (hC i).exists_notMem (W := p.asIdeal.restrictScalars k) hq
  let f := ∑ q, γ (C i q 0) • a q
  obtain ⟨K, _, _, j, e, hj, he, -, hw⟩ := exists_awaySquare (k := k) (R' := R') hs f
  let σ : Kˣ := ((IsLocalization.Away.algebraMap_isUnit (S := R') s).map e).unit
  let g : Points k H K := Points.ofAlgHom k H (e.comp δ)
  have hrow (i p q) (r : R) (hr : algebraMap R R' r = algebraMap R R' s ^ n i * δ (C i p q)) :
      j (algebraMap R _ r) = (σ : K) ^ n i * pointHom g (C i p q) := by
    rw [← he, hr, map_mul, map_pow]
    rfl
  have hf : j (algebraMap R _ f) = ∑ q, γ (C i q 0) • ((σ : K) ^ n i * pointHom g (C i 0 q)) := by
    rw [← he]
    refine (map_sum (e.comp (IsScalarTower.toAlgHom k R R')) _ _).trans
      (Finset.sum_congr rfl fun q _ => ?_)
    rw [← hrow i 0 q (a q) (ha q), ← he]
    exact map_smul (e.comp (IsScalarTower.toAlgHom k R R')) _ _
  have h₁' (i p q) : ∃ a, j a = (σ : K) ^ n i * pointHom g (C i p q) := by
    obtain ⟨r, hr⟩ := h₁ i p q
    exact ⟨_, hrow i p q r hr⟩
  have h₂' (i) : Ideal.span {a | ∃ q, j a = (σ : K) ^ n i * pointHom g (C i 0 q)} = ⊤ := by
    refine top_le_iff.1 ((Ideal.map_top (algebraMap R _)).ge.trans ?_)
    rw [← h₂ i, Ideal.map_span]
    refine Ideal.span_mono ?_
    rintro _ ⟨r, ⟨q, hr⟩, rfl⟩
    exact ⟨q, hrow i 0 q r hr⟩
  obtain ⟨y, h, hy, hg⟩ := exists_mul_cocharacterPoint_mul hC hμ hn hφ hker hj h₁' h₂'
    ⟨_, IsLocalization.Away.algebraMap_isUnit f, hf⟩
  refine ⟨_, hγ, Ideal.Quotient.liftₐ _ (pointHom y) hy, pointHom h,
    fun {T _ _} u v ψ huv hψ => ?_⟩
  obtain ⟨w, rfl, rfl⟩ := hw u v huv
  rw [← torusPoint_cocharacterPoint_val φ ν (x := Units.map (w : K →* T) σ) hψ,
    ← comp_cocharacterPoint, ← pointsMap_torusPoint]
  exact congrArg Units.val ((congrArg (pointsMap k H w) hg.symm).trans
    ((map_mul _ _ _).trans (congrArg (· * _) (map_mul _ _ _))))

/-- **Factors give integral and unimodular rows.** -/
theorem rows_of_localFactors
    (hw : ∀ i p q, φ (C i p q) ∈
      Submodule.span k ((AddMonoidAlgebra.single · 1) '' {x | -n i ≤ ν x}))
    (h : ∀ p : PrimeSpectrum R, ∃ f ∉ p.asIdeal, ∃ (b : H ⧸ I →ₐ[k] Localization.Away f)
      (h : H →ₐ[k] Localization.Away f), ∀ {T : Type u} [CommRing T] [Algebra k T] (u : R' →ₐ[k] T)
        (v : Localization.Away f →ₐ[k] T) (ψ : AddMonoidAlgebra k ℤ →ₐ[k] T),
          (∀ r, u (algebraMap R R' r) = v (algebraMap R _ r)) →
            ψ (.single 1 1) = u (algebraMap R R' s) → WithConv.toConv (u.comp δ) =
              WithConv.toConv ((v.comp b).comp (Ideal.Quotient.mkₐ k I)) *
                WithConv.toConv (ψ.comp ((AddMonoidAlgebra.mapDomainBialgHom k ν).comp φ :
                  H →ₐ[k] _)) * WithConv.toConv (v.comp h)) :
    (∀ i p q, algebraMap R R' s ^ n i * δ (C i p q) ∈ (algebraMap R R').range) ∧
      ∀ i, Ideal.span {r | ∃ q, algebraMap R R' r = algebraMap R R' s ^ n i * δ (C i 0 q)} = ⊤ := by
  subst hI
  have key (p : PrimeSpectrum R) : ∃ f ∉ p.asIdeal, ∀ {K : Type u} [CommRing K] [Algebra k K]
      (j : Localization.Away f →ₐ[k] K) (e : R' →ₐ[k] K), Function.Injective j →
        (∀ r, e (algebraMap R R' r) = j (algebraMap R _ r)) →
          (∀ i p q, e (algebraMap R R' s ^ n i * δ (C i p q)) ∈ j.range) ∧
            ∀ i, Ideal.span {r | ∃ q, j r = e (algebraMap R R' s ^ n i * δ (C i 0 q))} = ⊤ := by
    obtain ⟨f, hf, b, h, hbh⟩ := h p
    refine ⟨f, hf, fun {K _ _} j e hj he => ?_⟩
    let σ : Kˣ := ((IsLocalization.Away.algebraMap_isUnit (S := R') s).map e).unit
    let y : Points k H (Localization.Away f) :=
      Points.ofAlgHom k H (b.comp (Ideal.Quotient.mkₐ k _))
    let z : Points k H (Localization.Away f) := Points.ofAlgHom k H h
    have hψ : AddMonoidAlgebra.lift k K ℤ ((Units.coeHom K).comp (zpowersHom Kˣ σ)) (.single 1 1) =
        σ := by
      rw [AddMonoidAlgebra.lift_single, one_smul]
      simp
    have hg : Points.ofAlgHom k H (e.comp δ) = pointsMap k H j y *
        torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) (cocharacterPoint ν.toIntLinearMap σ) *
          pointsMap k H j z := by
      refine Units.ext ((hbh e j _ he hψ).trans ?_)
      rw [← torusPoint_cocharacterPoint_val φ ν hψ]
      rfl
    have hrow (i p q) : e (algebraMap R R' s ^ n i * δ (C i p q)) =
        σ ^ n i * pointHom (Points.ofAlgHom k H (e.comp δ)) (C i p q) := by
      rw [map_mul, map_pow]
      rfl
    have hy (a) (ha : a ∈ attractorIdeal (innerAction φ) (-l)) : pointHom y a = 0 :=
      (congrArg b (Ideal.Quotient.eq_zero_iff_mem.2 ha)).trans (map_zero b)
    simp only [hrow, hg]
    refine ⟨fun i => mul_pointHom_mem_range (hC i).isComatrix (hw i) ⟨_, (he s).symm⟩ y z,
      fun i => ?_⟩
    rw [← span_row_eq_top (hC i).isComatrix (j := j) ((hC i).isUnit_pointHom hy) z]
    have hσ : (σ : K) ^ n i * cocharacterPoint ν.toIntLinearMap σ (.ofAdd (μ i)) = 1 := by
      rw [cocharacterPoint_apply, AddMonoidHom.coe_toIntLinearMap, hn, zpow_neg, zpow_natCast,
        ← Units.val_pow_eq_pow_val, Units.mul_inv]
    refine congrArg Ideal.span (Set.ext fun r => exists_congr fun q => Eq.congr_right ?_)
    rw [(hC i).pointHom_mul_torusPoint_mul hy]
    linear_combination (j (pointHom y (C i 0 0)) * j (pointHom z (C i 0 q))) * hσ
  have h₁ (i p q) : algebraMap R R' s ^ n i * δ (C i p q) ∈ (algebraMap R R').range :=
    mem_range_of_forall_prime (k := k) hs fun p' => (key p').imp fun f hf =>
      ⟨hf.1, fun j e hj he => (hf.2 j e hj he).1 i p q⟩
  exact ⟨h₁, fun i => span_eq_top_of_forall_prime (k := k) hs (h₁ i 0) fun p => (key p).imp
    fun f hf => ⟨hf.1, fun j e hj he => (hf.2 j e hj he).2 i⟩⟩

end MainEquivalence
