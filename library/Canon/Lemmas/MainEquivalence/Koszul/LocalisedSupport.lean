import Canon.Lemmas.RingTheory.AffineDimension.Basic
import Mathlib.RingTheory.KrullDimension.Module

/-!
# The dimension of the support of a localised module
-/

namespace Module

variable {S B G Q : Type*} [CommRing S] [CommRing B] [Algebra S B] [AddCommGroup G] [Module S G]
  [AddCommGroup Q] [Module S Q] [Module B Q] [IsScalarTower S B Q]

/-- The support of a localised module. -/
theorem mem_support_of_isLocalizedModule (T : Submonoid S) [IsLocalization T B] (ℓ : G →ₗ[S] Q)
    [IsLocalizedModule T ℓ] {p : PrimeSpectrum B}
    (hp : p.comap (algebraMap S B) ∈ support S G) : p ∈ support B Q := by
  obtain ⟨m, hm⟩ := mem_support_iff'.1 hp
  refine mem_support_iff'.2 ⟨ℓ m, fun b hb h => ?_⟩
  obtain ⟨s, t, rfl⟩ := IsLocalization.exists_mk'_eq T b
  have h1 : ℓ (s • m) = 0 := by
    rw [map_smul, ← algebraMap_smul B s, ← IsLocalization.mk'_spec' B s t, mul_smul, h, smul_zero]
  obtain ⟨u, hu⟩ := (IsLocalizedModule.eq_zero_iff T ℓ).1 h1
  have hT (t : T) : algebraMap S B t ∉ p.asIdeal := fun ht =>
    p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ ht (IsLocalization.map_units B t))
  refine hm (u * s) (fun h2 => ?_) (by rw [mul_smul]; exact hu)
  refine ((p.comap _).isPrime.mem_or_mem h2).elim (hT u) fun hs => hb ?_
  exact (p.isPrime.mem_or_mem ((IsLocalization.mk'_spec' B s t).symm ▸ hs)).resolve_left (hT t)

/-- **The dimension of a localised module** at a closed point of the support. -/
theorem le_supportDim_of_isLocalizedModule {K : Type*} [Field K] [Algebra K S]
    [Algebra.FiniteType K S] [Module.Finite S G] (P : Ideal S) [hP : P.IsMaximal]
    [IsLocalization.AtPrime B P] (ℓ : G →ₗ[S] Q) [IsLocalizedModule P.primeCompl ℓ]
    (hPG : annihilator S G ≤ P) {n : WithBot ℕ∞}
    (h : ∀ q ∈ (annihilator S G).minimalPrimes, n ≤ ringKrullDim (S ⧸ q)) :
    n ≤ supportDim B Q := by
  obtain ⟨q, hq, hqP⟩ := Ideal.exists_minimalPrimes_le hPG
  have hq' : q.IsPrime := hq.1.1
  have hP' : (P.map (Ideal.Quotient.mk q)).IsMaximal :=
    Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  refine (h q hq).trans ((Algebra.FiniteType.height_eq_ringKrullDim_of_isMaximal K
    (P.map (Ideal.Quotient.mk q))).symm.trans_le ?_)
  let x : PrimeSpectrum (S ⧸ q) := ⟨P.map (Ideal.Quotient.mk q), hP'.isPrime⟩
  let e := IsLocalization.AtPrime.primeSpectrumOrderIso B P
  let f := PrimeSpectrum.comap (Ideal.Quotient.mk q)
  have hf : StrictMono f := Monotone.strictMono_of_injective (fun _ _ h => Ideal.comap_mono h)
    (PrimeSpectrum.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective)
  have hfx (y : Set.Iic x) : f y ≤ ⟨P, hP.isPrime⟩ := fun s hs =>
    (Ideal.mem_quotient_iff_mem hqP).1 (y.2 hs)
  have he (y : Set.Iic x) : (e.symm ⟨f y, hfx y⟩).comap (algebraMap S B) = f y :=
    congrArg Subtype.val (e.apply_symm_apply ⟨f y, hfx y⟩)
  rw [show (P.map (Ideal.Quotient.mk q)).height = Order.height x from
    PrimeSpectrum.height_eq_orderHeight x, Order.height_eq_krullDim_Iic]
  refine Order.krullDim_le_of_strictMono (fun y => ⟨e.symm ⟨f y, hfx y⟩,
    mem_support_of_isLocalizedModule P.primeCompl ℓ ?_⟩) fun y z hyz => ?_
  · rw [he, mem_support_iff_of_finite]
    exact hq.1.2.trans (Ideal.mk_ker.ge.trans (Ideal.ker_le_comap _))
  · exact e.symm.strictMono (hf hyz)

end Module
