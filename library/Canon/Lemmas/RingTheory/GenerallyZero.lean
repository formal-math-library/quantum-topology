import Canon.Lemmas.DerivedGeometry.SupportConditions.FiniteDimension.DimensionDrop

/-!
# Elements that vanish generically

The elements of a finitely generated module that vanish at all generic points of its support form a
submodule whose support has smaller dimension.
-/

noncomputable section

/-- The elements of a module that vanish at all minimal primes of its support. -/
def Module.generallyZero (S Q : Type*) [CommRing S] [AddCommGroup Q] [Module S Q] :
    Submodule S Q where
  carrier := {y | ∀ p ∈ (Module.annihilator S Q).minimalPrimes, ∃ s ∉ p, s • y = 0}
  zero_mem' p hp := ⟨1, fun h => hp.isPrime.ne_top ((Ideal.eq_top_iff_one p).2 h), smul_zero _⟩
  add_mem' {y z} hy hz p hp := by
    obtain ⟨s, hs, hsy⟩ := hy p hp
    obtain ⟨t, ht, htz⟩ := hz p hp
    exact ⟨s * t, fun h => (hp.isPrime.mem_or_mem h).elim hs ht, by
      rw [smul_add, mul_comm, mul_smul, hsy, smul_zero, mul_comm, mul_smul, htz, smul_zero,
        add_zero]⟩
  smul_mem' r y hy p hp := by
    obtain ⟨s, hs, hsy⟩ := hy p hp
    exact ⟨s, hs, by rw [smul_comm, hsy, smul_zero]⟩

/-- The elements that vanish at all minimal primes of the support have smaller support. -/
theorem Module.ringKrullDim_generallyZero_succ_le (S Q : Type*) [CommRing S] [IsNoetherianRing S]
    [AddCommGroup Q] [Module S Q] [Module.Finite S Q] :
    ringKrullDim (S ⧸ Module.annihilator S (generallyZero S Q)) + 1 ≤
      ringKrullDim (S ⧸ Module.annihilator S Q) := by
  set I := Module.annihilator S Q
  set J := Module.annihilator S (generallyZero S Q)
  have hIJ : I ≤ J := fun s hs => Module.mem_annihilator.2 fun y =>
    Subtype.ext (Module.mem_annihilator.1 hs (y : Q))
  have h := ringKrullDim_quotient_succ_le_of_forall_not_le (J := J.map (Ideal.Quotient.mk I))
    fun p hp hle => by
      have hpI : p.comap (Ideal.Quotient.mk I) ∈ I.minimalPrimes := by
        rw [Ideal.minimalPrimes_eq_comap]
        exact ⟨p, hp, rfl⟩
      have := hpI.isPrime
      obtain ⟨s, hs, hsp⟩ := Module.exists_annihilator_notMem (M := generallyZero S Q)
        (p.comap (Ideal.Quotient.mk I)) fun y => by
          obtain ⟨s, hs, hsy⟩ := y.2 _ hpI
          exact ⟨s, hs, Subtype.ext hsy⟩
      exact hsp (Ideal.map_le_iff_le_comap.1 hle hs)
  rwa [ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hIJ)] at h
