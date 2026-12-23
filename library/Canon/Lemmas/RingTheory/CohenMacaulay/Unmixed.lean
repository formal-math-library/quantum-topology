/-
Unmixedness in Cohen-Macaulay local rings.
-/
import Canon.Lemmas.RingTheory.CohenMacaulay.Associated
import Canon.Lemmas.RingTheory.CohenMacaulay.Quotient
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-!
# Unmixedness in Cohen-Macaulay local rings

Let `R` be a Cohen-Macaulay local ring and `fs` a list of elements of `R` such that every minimal
prime over the ideal of `fs` has height at least the length of `fs`.  Then the quotient of `R` by
`fs` is a Cohen-Macaulay local ring, and its associated primes are minimal over `fs`.

## Main results

* `ringKrullDim_add_le_of_forall_le_height`: if every prime over `J` has height at least `r`,
  then `dim R/J + r ≤ dim R`.
* `IsCohenMacaulayLocalRing.associatedPrimes_subset_minimalPrimes`: the associated primes of a
  Cohen-Macaulay local ring are minimal primes.
* `IsCohenMacaulayLocalRing.of_ringEquiv`: invariance under ring isomorphisms.
* `IsCohenMacaulayLocalRing.isSMulRegular_of_le_height`: the first member of such a list is not a
  zero divisor.
* `IsCohenMacaulayLocalRing.quotient_ofList`: the quotient by such a list is Cohen-Macaulay.
* `IsCohenMacaulayLocalRing.mem_minimalPrimes_of_mem_associatedPrimes`: unmixedness.
-/

open IsLocalRing RingTheory.Sequence

universe u

/-- If every prime over the ideal `J` has height at least `r`, a chain of primes of the quotient
by `J` can be prolonged downwards by `r` steps: the dimension of the ring is at least that of
the quotient plus `r`. -/
theorem ringKrullDim_add_le_of_forall_le_height {R : Type*} [CommRing R] {J : Ideal R} {r n : ℕ}
    (hJ : ∀ q : Ideal R, q.IsPrime → J ≤ q → (r : ℕ∞) ≤ q.height)
    (hn : (n : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ J)) :
    ((n + r : ℕ) : WithBot ℕ∞) ≤ ringKrullDim R := by
  rw [ringKrullDim_quotient] at hn
  obtain ⟨l, hl⟩ := Order.le_krullDim_iff.1 hn
  have hhead : (r : ℕ∞) ≤ Order.height l.head.1 := by
    rw [← PrimeSpectrum.height_eq_orderHeight]
    exact hJ _ l.head.1.2 l.head.2
  obtain ⟨p, hp, hpl⟩ := Order.exists_series_of_le_height l.head.1 hhead
  let l' : LTSeries (PrimeSpectrum R) := l.map Subtype.val fun _ _ h => h
  have hsm := Order.LTSeries.length_le_krullDim (RelSeries.smash p l' hp)
  rw [ringKrullDim]
  refine le_trans ?_ hsm
  have hlen : (RelSeries.smash p l' hp).length = n + r := by
    change p.length + l.length = n + r
    rw [hl, hpl, add_comm]
  rw [hlen]

namespace IsCohenMacaulayLocalRing

variable {R : Type*} [CommRing R]

/-- The associated primes of a Cohen-Macaulay local ring are minimal primes. -/
theorem associatedPrimes_subset_minimalPrimes (h : IsCohenMacaulayLocalRing R) :
    associatedPrimes R R ⊆ minimalPrimes R := by
  intro P hP
  have hdim := h.ringKrullDim_quotient_eq hP
  obtain ⟨-, -, rs, -, -, hlen⟩ := h
  have hprime : P.IsPrime := IsAssociatedPrime.isPrime hP
  rw [← Ideal.height_eq_zero_iff]
  by_contra hne
  have h1 : ((1 : ℕ) : ℕ∞) ≤ P.height := by
    rw [Nat.cast_one]
    exact Order.one_le_iff_ne_zero.2 hne
  have hle := ringKrullDim_add_le_of_forall_le_height (J := P) (r := 1) (n := rs.length)
    (fun q _ hPq => h1.trans (Ideal.height_mono hPq)) (by rw [hdim, hlen])
  rw [← hlen] at hle
  exact absurd (by exact_mod_cast hle) (Nat.not_succ_le_self rs.length)

/-- A ring isomorphic to a Cohen-Macaulay local ring is a Cohen-Macaulay local ring. -/
theorem of_ringEquiv {S : Type*} [CommRing S] (e : R ≃+* S) (h : IsCohenMacaulayLocalRing R) :
    IsCohenMacaulayLocalRing S := by
  obtain ⟨hloc, hnoeth, rs, hreg, hunit, hlen⟩ := h
  refine ⟨e.isLocalRing, isNoetherianRing_of_ringEquiv R e, rs.map e, ?_, ?_, ?_⟩
  · refine (AddEquiv.isRegular_congr (e := e.toAddEquiv) ?_).1 hreg
    exact List.forall₂_map_right_iff.mpr <| List.forall₂_same.mpr fun r _ x => map_mul e r x
  · intro s hs
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hs
    exact fun hu => hunit r hr ((isUnit_map_iff e r).1 hu)
  · rw [List.length_map, hlen]
    exact ringKrullDim_eq_of_ringEquiv e

/-- In a Cohen-Macaulay local ring let the list `f :: fs` generate a proper ideal all of whose
minimal primes have height at least the length of the list.  Then `f` is not a zero divisor:
otherwise `f` lies in an associated prime `P`, the quotient by `P` has the dimension of the
ring, and the quotient by `P` and `fs` has dimension at least `dim R - |fs|`; but every prime
over `P` and `fs` contains `f :: fs`, so it has height at least `|fs| + 1`. -/
theorem isSMulRegular_of_le_height (h : IsCohenMacaulayLocalRing R) {f : R} {fs : List R}
    (htop : Ideal.ofList (f :: fs) ≠ ⊤)
    (hfs : ∀ q ∈ (Ideal.ofList (f :: fs)).minimalPrimes, ((f :: fs).length : ℕ∞) ≤ q.height) :
    IsSMulRegular R f := by
  classical
  have hloc := h.isLocalRing
  have hnoeth := h.isNoetherianRing
  by_contra hreg
  have hzd : f ∈ ⋃ p ∈ associatedPrimes R R, (p : Set R) := by
    rw [biUnion_associatedPrimes_eq_compl_nonZeroDivisors]
    exact fun hf => hreg (isLeftRegular_iff.1 (isRegular_iff_mem_nonZeroDivisors.2 hf).left)
  obtain ⟨P, hP, hfP⟩ := Set.mem_iUnion₂.1 hzd
  have hdim := h.ringKrullDim_quotient_eq hP
  obtain ⟨-, -, rs, -, -, hlen⟩ := h
  have hprime : P.IsPrime := IsAssociatedPrime.isPrime hP
  have hlocA : IsLocalRing (R ⧸ P) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
  have hlh : IsLocalHom (Ideal.Quotient.mk P) :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  -- the images of `fs` in the quotient by `P`
  set s : Finset (R ⧸ P) := (fs.map (Ideal.Quotient.mk P)).toFinset with hs
  have hsJ : (s : Set (R ⧸ P)) ⊆ Ring.jacobson (R ⧸ P) := by
    rw [ringJacobson_eq_maximalIdeal]
    intro a ha
    rw [Finset.mem_coe, hs, List.mem_toFinset, List.mem_map] at ha
    obtain ⟨g, hg, rfl⟩ := ha
    exact map_nonunit _ g
      (le_maximalIdeal htop (Ideal.subset_span (List.mem_cons_of_mem f hg)))
  have hcard : s.card ≤ fs.length := by
    rw [hs]
    exact (List.toFinset_card_le _).trans_eq (List.length_map _)
  have hM := ringKrullDim_le_ringKrullDim_quotient_add_card s hsJ
  rw [hdim, ← hlen] at hM
  -- the quotient by `P` and `fs` as a quotient of `R`
  set φ : R →+* (R ⧸ P) ⧸ Ideal.span (s : Set (R ⧸ P)) :=
    (Ideal.Quotient.mk _).comp (Ideal.Quotient.mk P) with hφ
  have hφs : Function.Surjective φ :=
    Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
  have hker : Ideal.ofList (f :: fs) ≤ RingHom.ker φ := by
    refine Ideal.span_le.2 fun g hg => ?_
    rw [SetLike.mem_coe, RingHom.mem_ker, hφ, RingHom.comp_apply]
    rcases List.mem_cons.1 hg with rfl | hg
    · rw [Ideal.Quotient.eq_zero_iff_mem.2 hfP, map_zero]
    · refine Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ?_)
      rw [Finset.mem_coe, hs, List.mem_toFinset]
      exact List.mem_map_of_mem hg
  have hD : ∀ n : ℕ, (n : WithBot ℕ∞) ≤
      ringKrullDim ((R ⧸ P) ⧸ Ideal.span (s : Set (R ⧸ P))) →
      ((n + (fs.length + 1) : ℕ) : WithBot ℕ∞) ≤ (rs.length : WithBot ℕ∞) := by
    intro n hn
    rw [hlen]
    refine ringKrullDim_add_le_of_forall_le_height (J := RingHom.ker φ) (fun q hq hle => ?_) ?_
    · obtain ⟨q', hq', hq'q⟩ := Ideal.exists_minimalPrimes_le (hker.trans hle)
      exact (hfs q' hq').trans (Ideal.height_mono hq'q)
    · rwa [ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hφs)]
  generalize ringKrullDim ((R ⧸ P) ⧸ Ideal.span (s : Set (R ⧸ P))) = δ at hM hD
  induction δ using WithBot.recBotCoe with
  | bot =>
    rw [WithBot.bot_add] at hM
    exact WithBot.coe_ne_bot (le_bot_iff.1 hM)
  | coe x =>
    induction x using ENat.recTopCoe with
    | top =>
      have := hD rs.length (WithBot.coe_le_coe.2 le_top)
      exact absurd (by exact_mod_cast this) (by omega : ¬ rs.length + (fs.length + 1) ≤ rs.length)
    | coe k =>
      have h1 := hD k le_rfl
      have h2 : rs.length ≤ k + s.card := by exact_mod_cast hM
      have h3 : k + (fs.length + 1) ≤ rs.length := by exact_mod_cast h1
      omega

/-- In a Cohen-Macaulay local ring, the quotient by a list that generates a proper ideal all of
whose minimal primes have height at least the length of the list is a Cohen-Macaulay local
ring: the first member is not a zero divisor, the quotient by it is Cohen-Macaulay, and the
images of the other members satisfy the same hypothesis there. -/
theorem quotient_ofList {R : Type u} [CommRing R] (h : IsCohenMacaulayLocalRing R)
    (fs : List R) (htop : Ideal.ofList fs ≠ ⊤)
    (hfs : ∀ q ∈ (Ideal.ofList fs).minimalPrimes, (fs.length : ℕ∞) ≤ q.height) :
    IsCohenMacaulayLocalRing (R ⧸ Ideal.ofList fs) := by
  suffices H : ∀ (n : ℕ) (A : Type u) [CommRing A], IsCohenMacaulayLocalRing A →
      ∀ gs : List A, gs.length = n → Ideal.ofList gs ≠ ⊤ →
      (∀ q ∈ (Ideal.ofList gs).minimalPrimes, (gs.length : ℕ∞) ≤ q.height) →
      IsCohenMacaulayLocalRing (A ⧸ Ideal.ofList gs) from H fs.length R h fs rfl htop hfs
  clear h htop hfs fs
  intro n
  induction n with
  | zero =>
    intro A _ h gs hn _ _
    obtain rfl := List.length_eq_zero_iff.1 hn
    exact of_ringEquiv ((RingEquiv.quotientBot A).symm.trans
      (Ideal.quotEquivOfEq Ideal.ofList_nil.symm)) h
  | succ n ih =>
    intro A _ h gs hn htop hfs
    obtain ⟨f, fs, rfl⟩ := List.exists_cons_of_length_eq_add_one hn
    have hloc := h.isLocalRing
    have hnoeth := h.isNoetherianRing
    have hfreg := h.isSMulRegular_of_le_height htop hfs
    have hfu : ¬ IsUnit f := (mem_maximalIdeal f).1
      (le_maximalIdeal htop (Ideal.subset_span List.mem_cons_self))
    have h₁ := h.quotient_span_singleton hfu hfreg
    have hπ : Function.Surjective (Ideal.Quotient.mk (Ideal.span {f})) :=
      Ideal.Quotient.mk_surjective
    have hmap : Ideal.ofList (fs.map (Ideal.Quotient.mk (Ideal.span {f}))) =
        (Ideal.ofList fs).map (Ideal.Quotient.mk (Ideal.span {f})) :=
      (Ideal.map_ofList _ fs).symm
    have hcomap : (Ideal.ofList (fs.map (Ideal.Quotient.mk (Ideal.span {f})))).comap
        (Ideal.Quotient.mk (Ideal.span {f})) = Ideal.ofList (f :: fs) := by
      rw [hmap, Ideal.comap_map_of_surjective _ hπ, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
        Ideal.ofList_cons, sup_comm]
    have htop' : Ideal.ofList (fs.map (Ideal.Quotient.mk (Ideal.span {f}))) ≠ ⊤ := by
      intro hT
      apply htop
      rw [← hcomap, hT, Ideal.comap_top]
    have hfs' : ∀ q ∈ (Ideal.ofList (fs.map (Ideal.Quotient.mk (Ideal.span {f})))).minimalPrimes,
        ((fs.map (Ideal.Quotient.mk (Ideal.span {f}))).length : ℕ∞) ≤ q.height := by
      intro q hq
      have hqprime : q.IsPrime := hq.1.1
      have hq' : q.comap (Ideal.Quotient.mk (Ideal.span {f})) ∈
          (Ideal.ofList (f :: fs)).minimalPrimes := by
        rw [← hcomap]
        exact Ideal.minimalPrimes_comap_of_surjective hπ hq
      have h1 := hfs _ hq'
      have hfq : f ∈ q.comap (Ideal.Quotient.mk (Ideal.span {f})) := by
        rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self f)]
        exact zero_mem q
      have h2 := Ideal.height_le_height_add_one_of_mem hfq
      rw [Ideal.map_comap_of_surjective _ hπ] at h2
      rw [List.length_map]
      have h3 : (fs.length : ℕ∞) + 1 ≤ q.height + 1 := by
        simpa using h1.trans h2
      exact (ENat.add_le_add_iff_right ENat.one_ne_top).1 h3
    refine of_ringEquiv ?_ (ih _ h₁ _ (by simpa using hn) htop' hfs')
    exact (Ideal.quotEquivOfEq hmap).trans
      ((DoubleQuot.quotQuotEquivQuotSup (Ideal.span {f}) (Ideal.ofList fs)).trans
        (Ideal.quotEquivOfEq (Ideal.ofList_cons f fs).symm))

/-- **Unmixedness.**  In a Cohen-Macaulay local ring, if every minimal prime over the ideal of a
list `fs` has height at least the length of `fs`, the associated primes of the quotient by `fs`
are minimal over `fs`. -/
theorem mem_minimalPrimes_of_mem_associatedPrimes {R : Type*} [CommRing R]
    (h : IsCohenMacaulayLocalRing R) (fs : List R)
    (hfs : ∀ q ∈ (Ideal.ofList fs).minimalPrimes, (fs.length : ℕ∞) ≤ q.height)
    {p : Ideal R} (hp : p ∈ associatedPrimes R (R ⧸ Ideal.ofList fs)) :
    p ∈ (Ideal.ofList fs).minimalPrimes := by
  have htop : Ideal.ofList fs ≠ ⊤ := by
    intro hI
    have : Subsingleton (R ⧸ Ideal.ofList fs) := Ideal.Quotient.subsingleton_iff.2 hI
    rw [associatedPrimes.eq_empty_of_subsingleton] at hp
    exact hp
  have hCM := h.quotient_ofList fs htop hfs
  have hnoeth := h.isNoetherianRing
  have hnoeth' := hCM.isNoetherianRing
  obtain ⟨hprime, x, hx⟩ := isAssociatedPrime_iff.1 hp
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hmem : ∀ b : R, b ∈ p ↔ Ideal.Quotient.mk (Ideal.ofList fs) (b * a) = 0 := by
    intro b
    rw [hx, Submodule.mem_colon_singleton, Submodule.mem_bot, map_mul]
    rfl
  have hIp : Ideal.ofList fs ≤ p := fun b hb =>
    (hmem b).2 (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right a _ hb))
  have hp' : p.map (Ideal.Quotient.mk (Ideal.ofList fs)) ∈
      associatedPrimes (R ⧸ Ideal.ofList fs) (R ⧸ Ideal.ofList fs) := by
    refine isAssociatedPrime_iff.2 ⟨Ideal.isPrime_map_quotientMk_of_isPrime hIp,
      Ideal.Quotient.mk _ a, ?_⟩
    ext y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [Ideal.mem_quotient_iff_mem hIp, Submodule.mem_colon_singleton, Submodule.mem_bot,
      smul_eq_mul, ← map_mul]
    exact hmem b
  rw [Ideal.minimalPrimes_eq_comap]
  refine ⟨_, hCM.associatedPrimes_subset_minimalPrimes hp', ?_⟩
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
    Ideal.mk_ker, sup_eq_left.2 hIp]

end IsCohenMacaulayLocalRing
