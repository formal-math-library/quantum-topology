import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Holonomic

/-!
# Characteristic varieties of modules that need not be finitely generated

The characteristic variety of a module over a ring with a differential frame over a noetherian ring
is the union of the characteristic varieties of its finitely generated submodules. It is empty only
for the module zero, and is compatible with submodules, quotients, extensions and colimits.

## Main definition

* `DifferentialFrame.characteristicPrimes`: the points of the characteristic variety.

## Main results

* `DifferentialFrame.Filtration.IsGood.characteristicPrimes_eq`: finitely generated modules.
* `DifferentialFrame.characteristicPrimes_subset_of_exact`: exact sequences.
* `DifferentialFrame.characteristicPrimes_eq_empty_iff`: modules without characteristic variety.
* `DifferentialFrame.characteristicPrimes_subset_iUnion`: colimits.
-/

noncomputable section

open MvPolynomial Set

universe u v w

namespace DifferentialFrame

variable {R : Type u} {D : Type v} [CommRing R] [Ring D] {n : ℕ} {Φ : DifferentialFrame R D n}
variable {M N L : Type*} [AddCommGroup M] [Module D M] [AddCommGroup N] [Module D N]
  [AddCommGroup L] [Module D L]

variable (Φ M) in
/-- The points of the characteristic variety of a module: the primes of the ring of symbols that
belong to the characteristic variety of a finitely generated submodule. -/
def characteristicPrimes : Set (PrimeSpectrum (MvPolynomial (Fin n) R)) :=
  {P | ∃ (N : Submodule D M) (G : Φ.Filtration N),
    G.IsGood ∧ Module.annihilator (MvPolynomial (Fin n) R) G.Gr ≤ P.asIdeal}

/-- **Good filtrations** of a module give the same characteristic variety. -/
theorem Filtration.IsGood.annihilator_le {G H : Φ.Filtration M} (hG : G.IsGood) (hH : H.IsGood)
    {P : PrimeSpectrum (MvPolynomial (Fin n) R)}
    (h : Module.annihilator (MvPolynomial (Fin n) R) H.Gr ≤ P.asIdeal) :
    Module.annihilator (MvPolynomial (Fin n) R) G.Gr ≤ P.asIdeal :=
  (hG.annihilator_le_radical hH).trans ((Ideal.IsPrime.radical_le_iff P.isPrime).2 h)

variable [IsNoetherianRing R]

/-- **Submodules** have smaller characteristic varieties. -/
theorem characteristicPrimes_subset_of_injective (f : N →ₗ[D] M) (hf : Function.Injective f) :
    Φ.characteristicPrimes N ⊆ Φ.characteristicPrimes M := by
  rintro P ⟨S, G, hG, hP⟩
  have := hG.finite
  have hS : Module.Finite D (S.map f) := inferInstance
  obtain ⟨H, hH⟩ := exists_isGood Φ (S.map f)
  have hg : Function.Injective (f.submoduleMap S) := fun x y hxy =>
    Subtype.ext (hf (congrArg Subtype.val hxy))
  exact ⟨S.map f, H, hH, (H.annihilator_le_comap _ hg).trans ((hH.comap _ hg).annihilator_le hG hP)⟩

omit [IsNoetherianRing R] in
/-- **Quotients** have smaller characteristic varieties. -/
theorem characteristicPrimes_subset_of_surjective (f : M →ₗ[D] N) (hf : Function.Surjective f) :
    Φ.characteristicPrimes N ⊆ Φ.characteristicPrimes M := by
  rintro P ⟨S, G, hG, hP⟩
  obtain ⟨T, hT, rfl⟩ : ∃ T : Submodule D M, T.FG ∧ T.map f = S := by
    obtain ⟨t, ht, rfl⟩ := Submodule.fg_def.1 (Module.Finite.iff_fg.1 hG.finite)
    refine ⟨Submodule.span D (Function.surjInv hf '' t), Submodule.fg_span (ht.image _), ?_⟩
    rw [Submodule.map_span, ← image_comp, (Function.rightInverse_surjInv hf).comp_eq_id, image_id]
  have : Module.Finite D T := Module.Finite.iff_fg.2 hT
  obtain ⟨H, hH⟩ := exists_isGood Φ T
  have hg := f.submoduleMap_surjective T
  exact ⟨T, H, hH, (H.annihilator_le_map _ hg).trans ((hH.map _ hg).annihilator_le hG hP)⟩

/-- **Isomorphic modules** have the same characteristic variety. -/
theorem _root_.LinearEquiv.characteristicPrimes_eq (e : M ≃ₗ[D] N) :
    Φ.characteristicPrimes M = Φ.characteristicPrimes N :=
  (characteristicPrimes_subset_of_injective e.toLinearMap e.injective).antisymm
    (characteristicPrimes_subset_of_surjective e.toLinearMap e.surjective)

/-- **The characteristic variety of a finitely generated module** comes from a good filtration. -/
theorem Filtration.IsGood.characteristicPrimes_eq {G : Φ.Filtration M} (hG : G.IsGood) :
    Φ.characteristicPrimes M =
      {P | Module.annihilator (MvPolynomial (Fin n) R) G.Gr ≤ P.asIdeal} := by
  ext P
  constructor
  · rintro ⟨S, H, hH, hP⟩
    exact (G.annihilator_le_comap S.subtype S.injective_subtype).trans
      ((hG.comap S.subtype S.injective_subtype).annihilator_le hH hP)
  · intro hP
    have h1 := hG.comap (⊤ : Submodule D M).subtype (Submodule.injective_subtype _)
    have h2 : Function.Surjective (⊤ : Submodule D M).subtype := fun x => ⟨⟨x, trivial⟩, rfl⟩
    exact ⟨⊤, _, h1, (Filtration.annihilator_le_map _ _ h2).trans
      ((h1.map _ h2).annihilator_le hG hP)⟩

/-- **Exact sequences**: the characteristic variety of the middle term. -/
theorem characteristicPrimes_subset_of_exact (f : N →ₗ[D] M) (g : M →ₗ[D] L)
    (h : Function.Exact f g) :
    Φ.characteristicPrimes M ⊆ Φ.characteristicPrimes N ∪ Φ.characteristicPrimes L := by
  rintro P ⟨S, G, hG, hP⟩
  -- the part of `S` that comes from `N`, and its image
  let i : (LinearMap.ker (g.submoduleMap S)) →ₗ[D] S := Submodule.subtype _
  have hi : Function.Injective i := Submodule.injective_subtype _
  have hs := g.submoduleMap_surjective S
  have hex : Function.Exact i (g.submoduleMap S) := by
    rw [LinearMap.exact_iff, Submodule.range_subtype]
  obtain h1 | h1 := P.isPrime.mul_le.1 ((G.annihilator_mul_le i hi _ hs hex).trans hP)
  · left
    let j : LinearMap.ker (g.submoduleMap S) →ₗ[D] LinearMap.range f :=
      (S.subtype ∘ₗ i).codRestrict _ fun x =>
        (h x.1.1).1 (congrArg Subtype.val (LinearMap.mem_ker.1 x.2))
    refine characteristicPrimes_subset_of_surjective f.rangeRestrict f.surjective_rangeRestrict
      (characteristicPrimes_subset_of_injective j (fun x y hxy => Subtype.ext (Subtype.ext
        (congrArg Subtype.val hxy :))) ?_)
    rw [(hG.comap i hi).characteristicPrimes_eq]
    exact h1
  · right
    exact ⟨S.map g, _, hG.map _ hs, h1⟩

omit [IsNoetherianRing R] in
/-- **Only the module zero** has no characteristic variety. -/
theorem characteristicPrimes_eq_empty_iff : Φ.characteristicPrimes M = ∅ ↔ Subsingleton M := by
  refine ⟨fun h => subsingleton_of_forall_eq 0 fun x => ?_, fun hM => ?_⟩
  · obtain ⟨G, hG⟩ := exists_isGood Φ (Submodule.span D {x})
    have h1 : Module.annihilator (MvPolynomial (Fin n) R) G.Gr = ⊤ := by
      by_contra h1
      obtain ⟨P, hP, hP'⟩ := Ideal.exists_le_maximal _ h1
      exact notMem_empty (⟨P, hP.isPrime⟩ : PrimeSpectrum _) (h ▸ ⟨_, G, hG, hP'⟩)
    have h2 := G.subsingleton_gr_iff.1
      ((Module.annihilator_eq_top_iff (R := MvPolynomial (Fin n) R)).1 h1)
    exact congrArg Subtype.val
      (h2.elim (⟨x, Submodule.mem_span_singleton_self x⟩ : Submodule.span D {x}) 0)
  · refine eq_empty_of_forall_notMem ?_
    rintro P ⟨S, G, hG, hP⟩
    have := G.subsingleton_gr_iff.2 (inferInstanceAs (Subsingleton S))
    rw [Module.annihilator_eq_top_iff.2 this, top_le_iff] at hP
    exact P.isPrime.ne_top hP

/-- **Sums of two modules**. -/
theorem characteristicPrimes_prod :
    Φ.characteristicPrimes (M × N) = Φ.characteristicPrimes M ∪ Φ.characteristicPrimes N :=
  (characteristicPrimes_subset_of_exact (LinearMap.inl D M N) (LinearMap.snd D M N)
    Function.Exact.inl_snd).antisymm (union_subset
      (characteristicPrimes_subset_of_injective _ LinearMap.inl_injective)
      (characteristicPrimes_subset_of_injective _ LinearMap.inr_injective))

/-- **Colimits**: a module that is generated by the images of some maps. -/
theorem characteristicPrimes_subset_iUnion {ι : Type*} {N : ι → Type*} [∀ i, AddCommGroup (N i)]
    [∀ i, Module D (N i)] (f : ∀ i, N i →ₗ[D] M) (h : ⨆ i, LinearMap.range (f i) = ⊤) :
    Φ.characteristicPrimes M ⊆ ⋃ i, Φ.characteristicPrimes (N i) := by
  rintro P ⟨S, G, hG, hP⟩
  obtain ⟨s, hs⟩ := CompleteLattice.IsCompactElement.exists_finset_of_le_iSup (Submodule D M)
    ((Submodule.fg_iff_compact S).1 (Module.Finite.iff_fg.1 hG.finite))
      (fun i => LinearMap.range (f i)) (h ▸ le_top)
  have h1 : P ∈ Φ.characteristicPrimes ↥(⨆ i ∈ s, LinearMap.range (f i)) :=
    characteristicPrimes_subset_of_injective (Submodule.inclusion hs)
      (Submodule.inclusion_injective hs) (hG.characteristicPrimes_eq ▸ hP)
  clear hs
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [← Finset.sup_eq_iSup, Finset.sup_empty,
      characteristicPrimes_eq_empty_iff.2 inferInstance] at h1
    exact absurd h1 (notMem_empty P)
  | insert i s hi ih =>
    rw [Finset.iSup_insert, Submodule.sup_eq_range] at h1
    have h2 := characteristicPrimes_subset_of_surjective _ (LinearMap.surjective_rangeRestrict _) h1
    rw [characteristicPrimes_prod] at h2
    exact h2.elim (fun h2 => mem_iUnion.2 ⟨i, characteristicPrimes_subset_of_surjective _
      (f i).surjective_rangeRestrict h2⟩) ih

end DifferentialFrame
