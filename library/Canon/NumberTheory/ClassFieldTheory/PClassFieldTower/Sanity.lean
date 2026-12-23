import Canon.NumberTheory.ClassFieldTheory.PClassFieldTower
import Mathlib.FieldTheory.Finite.GaloisField

noncomputable section

open NumberField IntermediateField

namespace PClassFieldTowerSanity

/-- A finite field has no infinite places (no ring map to `ℂ`). -/
theorem isEmpty_infinitePlace_of_finite (L : Type*) [Field L] [Finite L] :
    IsEmpty (InfinitePlace L) := by
  refine ⟨fun w => ?_⟩
  obtain ⟨φ, -⟩ := w.2
  have hne : ringChar L ≠ 0 := CharP.char_ne_zero_of_finite L (ringChar L)
  have h := congrArg φ (CharP.cast_eq_zero L (ringChar L))
  rw [map_natCast, map_zero] at h
  exact hne (by exact_mod_cast h)

/-- In the ring of integers of a finite field every prime ideal is zero. -/
theorem ringOfIntegers_eq_bot_of_isPrime (L : Type*) [Field L] [Finite L] (P : Ideal (𝓞 L))
    (hP : P.IsPrime) : P = ⊥ := by
  classical
  cases nonempty_fintype L
  refine (Submodule.eq_bot_iff P).2 fun x hx => ?_
  by_contra hx0
  have hxL : (x : L) ≠ 0 := fun h => hx0 (RingOfIntegers.ext (by simpa using h))
  have h1 : x ^ (Fintype.card L - 1) = 1 := by
    apply RingOfIntegers.ext
    simpa using FiniteField.pow_card_sub_one_eq_one (x : L) hxL
  have hc : 0 < Fintype.card L - 1 := by
    have := Fintype.one_lt_card (α := L)
    omega
  exact hP.ne_top ((Ideal.eq_top_iff_one P).2 (h1 ▸ P.pow_mem_of_mem hx _ hc))

/-- Over a finite `Ω`, every subextension is unramified at the nonzero primes. -/
theorem ramificationIdx_of_finite {Ω F : Type*} [Field Ω] [Finite Ω] [Field F] [Algebra F Ω]
    (L : IntermediateField F Ω) :
    ∀ P : Ideal (𝓞 L), P.IsPrime → P ≠ ⊥ → P.ramificationIdx (𝓞 F) = 1 :=
  fun P hP hne => absurd (ringOfIntegers_eq_bot_of_isPrime L P hP) hne

/-- Over a finite `Ω`, every subextension is unramified at the infinite places. -/
theorem isUnramifiedAtInfinitePlaces_of_finite {Ω F : Type*} [Field Ω] [Finite Ω] [Field F]
    [Algebra F Ω] (L : IntermediateField F Ω) : IsUnramifiedAtInfinitePlaces F L :=
  ⟨fun w => (isEmpty_infinitePlace_of_finite L).elim w⟩

/-- The only intermediate field of `K / K` is `K`. -/
theorem intermediateField_self_eq_bot (K : Type*) [Field K] (E : IntermediateField K K) :
    E = ⊥ :=
  le_antisymm (fun x _ => IntermediateField.algebraMap_mem ⊥ x) bot_le

/-- `[𝔽_8 : 𝔽_2] = 3`. -/
theorem finrank_galoisField : Module.finrank (ZMod 2) (GaloisField 2 3) = 3 :=
  GaloisField.finrank 2 (by norm_num)

section Finite

variable {Ω F : Type*} [Field Ω] [Finite Ω] [Field F] [Algebra F Ω]

/-- Over finite fields, with `[Ω : F] = q` prime, the Hilbert `q`-class field of `F` in `Ω` is all
of `Ω` (`Ω / F` is cyclic of degree `q` and unramified).
Catalogue: nt-def-p-class-field-tower. -/
theorem hilbertPClassField_eq_top_of_finite {q : ℕ} [hq : Fact q.Prime]
    (hΩ : Module.finrank F Ω = q) : hilbertPClassField Ω F q = ⊤ := by
  have hfin : FiniteDimensional F Ω := Module.finite_of_finrank_pos (hΩ ▸ hq.out.pos)
  have hcard : Nat.card Gal((⊤ : IntermediateField F Ω)/F) = q := by
    rw [IsGalois.card_aut_eq_finrank, IntermediateField.finrank_top', hΩ]
  have : IsCyclic Gal((⊤ : IntermediateField F Ω)/F) := isCyclic_of_prime_card hcard
  have hA : IsAbelianGalois F (⊤ : IntermediateField F Ω) :=
    { toIsGalois := inferInstance, toIsMulCommutative := inferInstance }
  have hG : IsPGroup q Gal((⊤ : IntermediateField F Ω)/F) :=
    IsPGroup.iff_card.2 ⟨1, by rw [hcard, pow_one]⟩
  exact eq_top_iff.2 <| le_iSup_of_le ⊤ <| le_iSup_of_le inferInstance <| le_iSup_of_le hA <|
    le_iSup_of_le hG <| le_iSup_of_le (ramificationIdx_of_finite ⊤) <|
    le_iSup_of_le (isUnramifiedAtInfinitePlaces_of_finite ⊤) le_rfl

/-- Non-instance: over finite fields, with `[Ω : F] = q` prime, for a prime `p ≠ q` the Hilbert
`p`-class field of `F` in `Ω` is `F` (no subextension has `p`-power degree `> 1`), although the
Hilbert class field is `Ω`.
Catalogue: nt-def-p-class-field-tower. -/
theorem hilbertPClassField_eq_bot_of_finite {p q : ℕ} [hp : Fact p.Prime] (hq : q.Prime)
    (hΩ : Module.finrank F Ω = q) (hpq : p ≠ q) : hilbertPClassField Ω F p = ⊥ := by
  refine le_bot_iff.1 (iSup_le fun L => iSup_le fun hF => iSup_le fun hA => iSup_le fun hG =>
    iSup_le fun _ => iSup_le fun _ => ?_)
  have hcard : Nat.card Gal(L/F) = Module.finrank F L := IsGalois.card_aut_eq_finrank F L
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hG
  have hdvd : Module.finrank F L ∣ q := hΩ ▸ Dvd.intro _ (Module.finrank_mul_finrank F L Ω)
  rw [← hcard, hn] at hdvd
  rcases n with _ | n
  · rw [pow_zero] at hn
    exact (IntermediateField.finrank_eq_one_iff.1 (hcard.symm.trans hn)).le
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hp.out hq).1
      (dvd_trans (dvd_pow_self p (Nat.succ_ne_zero n)) hdvd)) hpq

end Finite

/-- The Hilbert `3`-class field of `𝔽_2` inside `𝔽_8` is `𝔽_8`.
Catalogue: nt-def-p-class-field-tower. -/
theorem hilbertPClassField_galoisField_three :
    hilbertPClassField (GaloisField 2 3) (ZMod 2) 3 = ⊤ :=
  hilbertPClassField_eq_top_of_finite finrank_galoisField

/-- Non-instance: the Hilbert `2`-class field of `𝔽_2` inside `𝔽_8` is `𝔽_2`.
Catalogue: nt-def-p-class-field-tower. -/
theorem hilbertPClassField_galoisField_two :
    hilbertPClassField (GaloisField 2 3) (ZMod 2) 2 = ⊥ :=
  hilbertPClassField_eq_bot_of_finite Nat.prime_three finrank_galoisField (by norm_num)

/-- Agreement: the Hilbert `p`-class field lies in the Hilbert class field (same unramifiedness,
at the finite primes and at the infinite places).
Catalogue: nt-def-p-class-field-tower. -/
theorem hilbertPClassField_le_hilbertClassField (Ω : Type*) [Field Ω] (F : Type*) [Field F]
    [Algebra F Ω] (p : ℕ) : hilbertPClassField Ω F p ≤ hilbertClassField Ω F :=
  iSup_le fun L => iSup_le fun hF => iSup_le fun hA => iSup_le fun _ => iSup_le fun hP =>
    iSup_le fun hI => le_iSup_of_le L <| le_iSup_of_le hF <| le_iSup_of_le hA <|
      le_iSup_of_le hP <| le_iSup_of_le hI le_rfl

section Tower

variable (Ω : Type*) [Field Ω] (K : Type*) [Field K] [Algebra K Ω] (p : ℕ)

/-- The tower increases: `K_n ⊆ K_{n+1}`.
Catalogue: nt-def-p-class-field-tower. -/
theorem pClassFieldTower_le_succ (n : ℕ) :
    pClassFieldTower Ω K p n ≤ pClassFieldTower Ω K p (n + 1) := fun x hx => by
  show x ∈ (hilbertPClassField Ω (pClassFieldTower Ω K p n) p).restrictScalars K
  rw [IntermediateField.mem_restrictScalars]
  exact (hilbertPClassField Ω _ p).algebraMap_mem (⟨x, hx⟩ : pClassFieldTower Ω K p n)

/-- Characterisation: every finite abelian `p`-extension of `K_n` inside `Ω`, unramified at all
primes and infinite places, lies in `K_{n+1}`.
Catalogue: nt-def-p-class-field-tower. -/
theorem restrictScalars_le_pClassFieldTower_succ (n : ℕ)
    (E : IntermediateField (pClassFieldTower Ω K p n) Ω)
    [hF : FiniteDimensional (pClassFieldTower Ω K p n) E]
    [hA : IsAbelianGalois (pClassFieldTower Ω K p n) E]
    (hG : IsPGroup p Gal(E/pClassFieldTower Ω K p n))
    (hP : ∀ P : Ideal (𝓞 E), P.IsPrime → P ≠ ⊥ →
      P.ramificationIdx (𝓞 (pClassFieldTower Ω K p n)) = 1)
    [hI : IsUnramifiedAtInfinitePlaces (pClassFieldTower Ω K p n) E] :
    E.restrictScalars K ≤ pClassFieldTower Ω K p (n + 1) := fun x hx => by
  show x ∈ (hilbertPClassField Ω (pClassFieldTower Ω K p n) p).restrictScalars K
  rw [IntermediateField.mem_restrictScalars] at hx ⊢
  exact (le_iSup_of_le E <| le_iSup_of_le hF <| le_iSup_of_le hA <| le_iSup_of_le hG <|
    le_iSup_of_le hP <| le_iSup_of_le hI le_rfl : E ≤ hilbertPClassField Ω _ p) hx

/-- Characterisation (minimality): `K_{n+1}` lies in every `M ⊇ K_n` containing all finite abelian
unramified `p`-extensions of `K_n` inside `Ω`.
Catalogue: nt-def-p-class-field-tower. -/
theorem pClassFieldTower_succ_le (n : ℕ) (M : IntermediateField K Ω)
    (hM : pClassFieldTower Ω K p n ≤ M)
    (h : ∀ E : IntermediateField (pClassFieldTower Ω K p n) Ω,
      FiniteDimensional (pClassFieldTower Ω K p n) E →
      IsAbelianGalois (pClassFieldTower Ω K p n) E →
      IsPGroup p Gal(E/pClassFieldTower Ω K p n) →
      (∀ P : Ideal (𝓞 E), P.IsPrime → P ≠ ⊥ →
        P.ramificationIdx (𝓞 (pClassFieldTower Ω K p n)) = 1) →
      IsUnramifiedAtInfinitePlaces (pClassFieldTower Ω K p n) E → E.restrictScalars K ≤ M) :
    pClassFieldTower Ω K p (n + 1) ≤ M := by
  have key : hilbertPClassField Ω (pClassFieldTower Ω K p n) p ≤ extendScalars hM :=
    iSup_le fun E => iSup_le fun hF => iSup_le fun hA => iSup_le fun hG => iSup_le fun hP =>
      iSup_le fun hI => fun x hx => h E hF hA hG hP hI hx
  exact fun x hx =>
    (key (show x ∈ hilbertPClassField Ω (pClassFieldTower Ω K p n) p from hx) :
      x ∈ extendScalars hM)

/-- The tower is infinite iff it increases strictly at every step.
Catalogue: nt-def-p-class-field-tower. -/
theorem hasInfinitePClassFieldTower_iff_forall_lt :
    HasInfinitePClassFieldTower Ω K p ↔
      ∀ n, pClassFieldTower Ω K p n < pClassFieldTower Ω K p (n + 1) :=
  ⟨fun h n => lt_of_le_of_ne (pClassFieldTower_le_succ Ω K p n) (h n), fun h n => (h n).ne⟩

/-- Degenerate case: inside `Ω = K` the tower is constant, hence not infinite.
Catalogue: nt-def-p-class-field-tower. -/
theorem not_hasInfinitePClassFieldTower_self : ¬ HasInfinitePClassFieldTower K K p :=
  fun h => h 0 ((intermediateField_self_eq_bot K _).trans
    (intermediateField_self_eq_bot K _).symm)

end Tower

/-- `[𝔽_8 : K_0] = 3` for the base `K_0 = 𝔽_2` of the tower. -/
theorem finrank_pClassFieldTower_zero (p : ℕ) :
    Module.finrank (pClassFieldTower (GaloisField 2 3) (ZMod 2) p 0) (GaloisField 2 3) = 3 := by
  show Module.finrank (⊥ : IntermediateField (ZMod 2) (GaloisField 2 3)) (GaloisField 2 3) = 3
  rw [IntermediateField.finrank_bot', finrank_galoisField]

/-- The `3`-class field tower of `𝔽_2` inside `𝔽_8` has `K_1 = 𝔽_8`.
Catalogue: nt-def-p-class-field-tower. -/
theorem pClassFieldTower_galoisField_three_one :
    pClassFieldTower (GaloisField 2 3) (ZMod 2) 3 1 = ⊤ := by
  show (hilbertPClassField (GaloisField 2 3) (pClassFieldTower (GaloisField 2 3) (ZMod 2) 3 0)
    3).restrictScalars (ZMod 2) = ⊤
  rw [hilbertPClassField_eq_top_of_finite (finrank_pClassFieldTower_zero 3),
    IntermediateField.restrictScalars_top]

/-- Non-instance: the `2`-class field tower of `𝔽_2` inside `𝔽_8` has `K_1 = 𝔽_2`, whereas the
Hilbert class field tower has `K^(1) = 𝔽_8`.
Catalogue: nt-def-p-class-field-tower. -/
theorem pClassFieldTower_galoisField_two_one :
    pClassFieldTower (GaloisField 2 3) (ZMod 2) 2 1 = ⊥ := by
  show (hilbertPClassField (GaloisField 2 3) (pClassFieldTower (GaloisField 2 3) (ZMod 2) 2 0)
    2).restrictScalars (ZMod 2) = ⊥
  rw [hilbertPClassField_eq_bot_of_finite Nat.prime_three (finrank_pClassFieldTower_zero 2)
    (by norm_num), IntermediateField.restrictScalars_bot_eq_self]
  rfl

/-- The `3`-class field tower of `𝔽_2` inside `𝔽_8` is not infinite (`K_1 = K_2 = 𝔽_8`),
although `K_0 ≠ K_1`.
Catalogue: nt-def-p-class-field-tower. -/
theorem not_hasInfinitePClassFieldTower_galoisField :
    ¬ HasInfinitePClassFieldTower (GaloisField 2 3) (ZMod 2) 3 := by
  intro h
  apply h 1
  have hle := pClassFieldTower_le_succ (GaloisField 2 3) (ZMod 2) 3 1
  rw [pClassFieldTower_galoisField_three_one] at hle ⊢
  exact (top_le_iff.1 hle).symm

end PClassFieldTowerSanity

end
