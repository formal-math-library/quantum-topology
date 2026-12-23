import Canon.NumberTheory.PAdicHodge.FieldOfNorms.Tilt
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure

universe u

section RadicalClosure

variable (p : ℕ) [Fact p.Prime] {C : Type*} [Field C] [CharP C p]

/-- For a subfield `L` of a field `C` of characteristic `p`, `x ∈ L^rad`
(Mathlib's `perfectClosure L C`) iff `x^{pⁿ} ∈ L` for some `n`, the source's formula.
Catalogue: nt-def-the-radical-closure-l-rad-of-a-subfield-inside-c. -/
theorem mem_perfectClosure_subfield_iff (L : Subfield C) (x : C) :
    x ∈ perfectClosure L C ↔ ∃ n : ℕ, x ^ p ^ n ∈ L := by
  have : ExpChar L p := (algebraMap L C).expChar (algebraMap L C).injective p
  rw [mem_perfectClosure_iff_pow_mem p]
  exact exists_congr fun n =>
    ⟨fun ⟨y, hy⟩ => by rw [← hy]; exact y.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩

include p in
/-- Characterisation: `L ⊆ L^rad` (the case `n = 0`), and a perfect `L` is its own radical
closure: nothing outside `L` has a `pⁿ`-th power in `L`.
Catalogue: nt-def-the-radical-closure-l-rad-of-a-subfield-inside-c. -/
theorem mem_perfectClosure_subfield_iff_of_perfectField (L : Subfield C) [PerfectField L]
    (x : C) : x ∈ perfectClosure L C ↔ x ∈ L := by
  have : CharP L p := (algebraMap L C).charP (algebraMap L C).injective p
  rw [mem_perfectClosure_subfield_iff p]
  refine ⟨fun ⟨n, hn⟩ => ?_, fun hx => ⟨0, by simpa using hx⟩⟩
  obtain ⟨y, hy⟩ := (iterateFrobeniusEquiv L p n).surjective ⟨_, hn⟩
  rw [coe_iterateFrobeniusEquiv, iterateFrobenius_def] at hy
  have hy' : iterateFrobenius C p n y = iterateFrobenius C p n x := by
    rw [iterateFrobenius_def, iterateFrobenius_def, ← SubmonoidClass.coe_pow, hy]
  exact iterateFrobenius_inj C p n hy' ▸ y.2

end RadicalClosure

namespace PreTilt

variable (p : ℕ) [Fact p.Prime] {O : Type u} [CommRing O] [Fact (¬IsUnit (p : O))]

/-- `x_{n+k}^{pᵏ} = x_n` for the coordinates of `x ∈ R`. -/
theorem coeff_add_pow (x : PreTilt O p) (n k : ℕ) : coeff (n + k) x ^ p ^ k = coeff n x := by
  induction k with
  | zero => simp
  | succ k ih => rw [← add_assoc, pow_succ', pow_mul, coeff_pow_p, ih]

/-- For `L = K̄` (`O_L = O`) the ring `R_L` is all of `R`.
Catalogue: nt-con-field-of-norms-tilt-r-l-perfect-case. -/
theorem tiltOfSubring_top : tiltOfSubring p (⊤ : Subring O) = ⊤ := by
  refine eq_top_iff.2 fun x _ => (mem_tiltOfSubring p _ x).2 fun n => ?_
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (coeff n x)
  exact ⟨s, Subring.mem_top s, hs⟩

/-- Characterisation: `R_L` is perfect, i.e. closed under `p`-th roots in `R`.
Catalogue: nt-con-field-of-norms-tilt-r-l-perfect-case. -/
theorem frobeniusEquiv_symm_mem_tiltOfSubring (S : Subring O) {x : PreTilt O p}
    (hx : x ∈ tiltOfSubring p S) :
    (frobeniusEquiv (PreTilt O p) p).symm x ∈ tiltOfSubring p S := by
  rw [mem_tiltOfSubring] at hx ⊢
  intro n
  obtain ⟨s, hs, e⟩ := hx (n + 1)
  have h := coeff_frobenius (O := O) (p := p) n ((frobeniusEquiv (PreTilt O p) p).symm x)
  rw [frobenius_apply_frobeniusEquiv_symm] at h
  exact ⟨s, hs, e.trans h⟩

/-- Characterisation: functoriality, `R_L ⊆ R_{L'}` for `O_L ⊆ O_{L'}`.
Catalogue: nt-con-field-of-norms-tilt-r-l-perfect-case. -/
theorem tiltOfSubring_mono {S S' : Subring O} (h : S ≤ S') :
    tiltOfSubring p S ≤ tiltOfSubring p S' := fun x hx => by
  rw [mem_tiltOfSubring] at hx ⊢
  intro n
  obtain ⟨s, hs, e⟩ := hx n
  exact ⟨s, h hs, e⟩

section NormFieldIntegers

variable (a : Ideal O) (ha : Ideal.span {(p : O)} ≤ a) (OM : Subring O) (OL : ℕ → Subring O)

/-- Characterisation: `E_L^+ ⊆ R_{L∞}`.
Catalogue: nt-def-ring-of-integers-of-the-field-of-norms-imperfect-case. -/
theorem normFieldIntegers_le_tiltOfSubring :
    normFieldIntegers p a ha OM OL ≤ tiltOfSubring p OM := fun x hx =>
  ((mem_normFieldIntegers p a ha OM OL x).1 hx).1

/-- Characterisation: `E_L^+` depends only on the `O_{L_n}` for large `n` (the engine of its
independence of `L` given `L∞`).
Catalogue: nt-def-ring-of-integers-of-the-field-of-norms-imperfect-case. -/
theorem normFieldIntegers_congr {OL' : ℕ → Subring O} (h : ∀ᶠ n in Filter.atTop, OL n = OL' n) :
    normFieldIntegers p a ha OM OL = normFieldIntegers p a ha OM OL' := by
  ext x
  rw [mem_normFieldIntegers, mem_normFieldIntegers]
  refine and_congr_right fun _ => ⟨fun hx => ?_, fun hx => ?_⟩
  · exact (Filter.Eventually.and hx h).mono fun n ⟨hn, e⟩ => by rwa [← e]
  · exact (Filter.Eventually.and hx h).mono fun n ⟨hn, e⟩ => by rwa [e]

/-- Degenerate: for the (excluded) ideal `𝔞 = O` the tower condition is empty, `E_L^+ = R_{L∞}`.
Catalogue: nt-def-ring-of-integers-of-the-field-of-norms-imperfect-case. -/
theorem normFieldIntegers_top_ideal :
    normFieldIntegers p ⊤ le_top OM OL = tiltOfSubring p OM := by
  refine le_antisymm (normFieldIntegers_le_tiltOfSubring p _ _ OM OL) fun x hx => ?_
  refine (mem_normFieldIntegers p _ _ OM OL x).2 ⟨hx, Filter.Eventually.of_forall fun n => ?_⟩
  have : Subsingleton (O ⧸ (⊤ : Ideal O)) := Ideal.Quotient.subsingleton_iff.2 rfl
  exact ⟨0, (OL n).zero_mem, Subsingleton.elim _ _⟩

/-- Degenerate: for `𝔞 = (p)` and a stationary tower `O_{L_n} = O_L ⊆ O_M`, `E_L^+ = R_L`.
Catalogue: nt-def-ring-of-integers-of-the-field-of-norms-imperfect-case. -/
theorem normFieldIntegers_const {S : Subring O} (hS : S ≤ OM) :
    normFieldIntegers p (Ideal.span {(p : O)}) le_rfl OM (fun _ => S) = tiltOfSubring p S := by
  have hf (y : ModP O p) : Ideal.Quotient.factor (le_refl (Ideal.span {(p : O)})) y = y := by
    obtain ⟨y', rfl⟩ := Ideal.Quotient.mk_surjective y
    exact Ideal.Quotient.factor_mk _ _
  ext x
  rw [mem_normFieldIntegers, mem_tiltOfSubring]
  simp only [hf]
  refine ⟨fun ⟨_, hx⟩ n => ?_, fun hx => ⟨tiltOfSubring_mono p hS hx, .of_forall hx⟩⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hx
  obtain ⟨s, hs, e⟩ := hN (n + N) (Nat.le_add_left N n)
  exact ⟨s ^ p ^ N, S.pow_mem hs _, by rw [map_pow, e, coeff_add_pow]⟩

end NormFieldIntegers

variable [IsDomain (PreTilt O p)]

/-- For `L = K̄` the perfect norm field `Frac(R_L)` is `Frac(R)` (Theorem 4.3.5's field).
Catalogue: nt-def-field-of-norms-perfect-case. -/
theorem perfectNormField_top : perfectNormField p (⊤ : Subring O) = ⊤ := by
  rw [perfectNormField, tiltOfSubring_top, Subring.coe_top, Set.image_univ, eq_top_iff]
  intro z _
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (PreTilt O p) z
  exact Subfield.div_mem _ (Subfield.subset_closure ⟨a, rfl⟩) (Subfield.subset_closure ⟨b, rfl⟩)

/-- Characterisation: `R_L ⊆ Frac(R_L)`.
Catalogue: nt-def-field-of-norms-perfect-case. -/
theorem algebraMap_mem_perfectNormField (S : Subring O) {x : PreTilt O p}
    (hx : x ∈ tiltOfSubring p S) :
    algebraMap (PreTilt O p) (FractionRing (PreTilt O p)) x ∈ perfectNormField p S :=
  Subfield.subset_closure ⟨x, hx, rfl⟩

/-- Characterisation: `Frac(R_L)` is perfect, i.e. closed under `p`-th roots (§13.2).
Catalogue: nt-def-field-of-norms-perfect-case. -/
theorem exists_pow_eq_of_mem_perfectNormField (S : Subring O) {z : FractionRing (PreTilt O p)}
    (hz : z ∈ perfectNormField p S) : ∃ w ∈ perfectNormField p S, w ^ p = z := by
  have : CharP (FractionRing (PreTilt O p)) p :=
    charP_of_injective_algebraMap (IsFractionRing.injective (PreTilt O p) _) p
  have hle : perfectNormField p S ≤
      (perfectNormField p S).map (frobenius (FractionRing (PreTilt O p)) p) := by
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    set y := (frobeniusEquiv (PreTilt O p) p).symm x
    refine ⟨algebraMap _ _ y,
      Subfield.subset_closure ⟨y, frobeniusEquiv_symm_mem_tiltOfSubring p S hx, rfl⟩, ?_⟩
    rw [frobenius_def, ← map_pow, ← frobenius_def, frobenius_apply_frobeniusEquiv_symm]
  obtain ⟨w, hw, e⟩ := hle hz
  exact ⟨w, hw, e⟩

section FieldOfNorms

variable (a : Ideal O) (ha : Ideal.span {(p : O)} ≤ a) (OM : Subring O) (OL : ℕ → Subring O)

/-- Characterisation: `E_M ⊆ Frac(R_M)`.
Catalogue: nt-def-field-of-norms. -/
theorem fieldOfNorms_le_perfectNormField :
    fieldOfNorms p a ha OM OL ≤ perfectNormField p OM :=
  Subfield.closure_mono (Set.image_mono (normFieldIntegers_le_tiltOfSubring p a ha OM OL))

/-- Characterisation: `E_M` depends only on the `O_{L_n}` for large `n`.
Catalogue: nt-def-field-of-norms. -/
theorem fieldOfNorms_congr {OL' : ℕ → Subring O} (h : ∀ᶠ n in Filter.atTop, OL n = OL' n) :
    fieldOfNorms p a ha OM OL = fieldOfNorms p a ha OM OL' := by
  rw [fieldOfNorms, fieldOfNorms, normFieldIntegers_congr p a ha OM OL h]

/-- Degenerate: for `𝔞 = (p)` and a stationary tower `O_{L_n} = O_L ⊆ O_M` the field of norms is
the perfect norm field `Frac(R_L)` of the base, not that of `M`.
Catalogue: nt-def-field-of-norms. -/
theorem fieldOfNorms_const {S : Subring O} (hS : S ≤ OM) :
    fieldOfNorms p (Ideal.span {(p : O)}) le_rfl OM (fun _ => S) = perfectNormField p S := by
  rw [fieldOfNorms, normFieldIntegers_const p OM hS, perfectNormField]

end FieldOfNorms

end PreTilt
