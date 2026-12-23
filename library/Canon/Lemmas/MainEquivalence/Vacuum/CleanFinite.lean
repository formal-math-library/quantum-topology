import Canon.Lemmas.MainEquivalence.Vacuum.CleanSymbols
import Mathlib.RingTheory.Finiteness.NilpotentKer

/-!
# Finiteness for a clean intersection
-/

noncomputable section

open Koszul

/-- A finite module that is killed by an ideal with a finite quotient is finite. -/
theorem Module.Finite.of_le_annihilator {A B H : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup H] [Module A H] [Module B H] [IsScalarTower A B H] [Module.Finite B H]
    {I : Ideal B} [Module.Finite A (B ⧸ I)] (hI : I ≤ Module.annihilator B H) :
    Module.Finite A H := by
  obtain ⟨k, h, hh⟩ := Module.Finite.exists_fin (R := B) (M := H)
  let φ (i : Fin k) : (B ⧸ I) →ₗ[B] H := I.liftQ (LinearMap.toSpanSingleton B H (h i)) fun b hb =>
    Module.mem_annihilator.1 (hI hb) (h i)
  refine Module.Finite.of_surjective
    ((LinearMap.lsum B (fun _ : Fin k => B ⧸ I) ℕ φ).restrictScalars A) fun x => ?_
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1
    (hh ▸ Submodule.mem_top : x ∈ Submodule.span B (Set.range h))
  refine ⟨fun i => Ideal.Quotient.mk I (c i), ?_⟩
  rw [LinearMap.restrictScalars_apply, LinearMap.lsum_apply, LinearMap.sum_apply]
  rfl

namespace DifferentialFrame.WeightedCoordinates

variable {A R D : Type*} [CommRing A] [CommRing R] [Ring D] [Algebra A R] [Algebra A D] {n d : ℕ}
  {Φ : DifferentialFrame R D n} {W : Φ.WeightedCoordinates A} {ι : Fin d ↪ Fin n}

variable (W) in
/-- Modulo the ideal of the origin all symbols are constants. -/
theorem exists_sub_mem_origin (s : MvPolynomial (Fin n) R) :
    ∃ a : A, s - algebraMap A _ a ∈ W.origin := by
  have hs (i : Fin n) : W.symbol i ∈ W.origin := Ideal.subset_span (.inl ⟨i, rfl⟩)
  have hp (i : Fin n) : W.partnerSymbol i ∈ W.origin := Ideal.subset_span (.inr ⟨i, rfl⟩)
  induction s using W.symbol_induction with
  | const a => exact ⟨a, by simp⟩
  | partner i => exact ⟨0, by simpa using hp i⟩
  | op i hi => exact ⟨W.value i, by simpa [symbol, hi] using hs i⟩
  | coord i hi s =>
    exact ⟨0, by simpa using Ideal.mul_mem_right s _ (by simpa [symbol, hi] using hs i)⟩
  | add s t hs ht =>
    obtain ⟨a, ha⟩ := hs
    obtain ⟨b, hb⟩ := ht
    exact ⟨a + b, by rw [map_add, add_sub_add_comm]; exact add_mem ha hb⟩
  | mul s t hs ht =>
    obtain ⟨a, ha⟩ := hs
    obtain ⟨b, hb⟩ := ht
    refine ⟨a * b, ?_⟩
    have h1 : s * t - algebraMap A _ (a * b) =
        (s - algebraMap A _ a) * t + algebraMap A _ a * (t - algebraMap A _ b) := by
      rw [map_mul]
      ring
    rw [h1]
    exact add_mem (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_left _ _ hb)

variable (W) in
/-- The symbols with value one at the origin. -/
def oneAtOrigin : Submonoid (MvPolynomial (Fin n) R) :=
  (⊥ : Submonoid (MvPolynomial (Fin n) R ⧸ W.origin)).comap (Ideal.Quotient.mk W.origin)

theorem mem_oneAtOrigin {r : MvPolynomial (Fin n) R} :
    r ∈ W.oneAtOrigin ↔ r - 1 ∈ W.origin := by
  rw [← Ideal.Quotient.eq, map_one]
  exact Submonoid.mem_bot

theorem exists_mul_sub_one_mem {r : MvPolynomial (Fin n) R} (hr : r ∈ W.oneAtOrigin) :
    ∃ c, c * r - 1 ∈ W.origin :=
  ⟨1, by rw [one_mul]; exact mem_oneAtOrigin.1 hr⟩

section Localisation

variable {T : Submonoid (MvPolynomial (Fin n) R)} {B : Type*} [CommRing B]
  [Algebra (MvPolynomial (Fin n) R) B] [IsLocalization T B] [Algebra A B]
  [IsScalarTower A (MvPolynomial (Fin n) R) B]

/-- On the localisation at the origin the quotients by ideals with the origin as only zero are
finite over the constants. -/
theorem finite_quotient_of_le_radical [IsNoetherianRing B]
    (hT : ∀ r ∈ T, ∃ c, c * r - 1 ∈ W.origin) {I : Ideal B}
    (hI : W.origin.map (algebraMap _ B) ≤ I.radical) : Module.Finite A (B ⧸ I) := by
  let J := W.origin.map (algebraMap _ B) ⊔ I
  have hJ : Function.Surjective (algebraMap A (B ⧸ J)) := by
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨s, r, rfl⟩ := IsLocalization.exists_mk'_eq T x
    obtain ⟨c, hc⟩ := hT r r.2
    obtain ⟨a, ha⟩ := W.exists_sub_mem_origin (c * s)
    refine ⟨a, (Ideal.Quotient.eq.2 ?_).symm⟩
    have h1 := IsLocalization.mk'_spec B s r
    have h2 : IsLocalization.mk' B s r - algebraMap A B a =
        algebraMap _ B (c * s - algebraMap A _ a) -
          algebraMap _ B (c * r - 1) * IsLocalization.mk' B s r := by
      rw [IsScalarTower.algebraMap_apply A (MvPolynomial (Fin n) R) B]
      simp only [map_sub, map_mul, map_one, ← h1]
      ring
    rw [h2]
    exact Ideal.mem_sup_left (sub_mem (Ideal.mem_map_of_mem _ ha)
      (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hc)))
  have : Module.Finite A (B ⧸ J) := Module.Finite.of_surjective (Algebra.linearMap A (B ⧸ J)) hJ
  have hIJ : I ≤ J := le_sup_right
  refine Module.finite_of_surjective_of_ker_le_nilradical (Ideal.Quotient.factorₐ A hIJ)
    (Ideal.Quotient.factor_surjective hIJ) (fun y hy => ?_) (IsNoetherian.noetherian _)
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨k, hk⟩ := (sup_le hI Ideal.le_radical : J ≤ I.radical)
    (Ideal.Quotient.eq_zero_iff_mem.1 hy)
  exact ⟨k, (map_pow _ b k).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 hk)⟩

variable {M : Type*} [AddCommGroup M] [Module D M] [IsNoetherianRing R]
  {G : Φ.Filtration M} {Q : Type*} [AddCommGroup Q] [Module (MvPolynomial (Fin n) R) Q]
  [Module B Q] [IsScalarTower (MvPolynomial (Fin n) R) B Q]

/-- The symbols that cut out the origin have no other common zeros on the localisation. -/
theorem IsClean.finite_quotient [IsNoetherianRing B] (hM : W.IsClean (Finset.univ.map ι) M)
    (hG : G.IsGood) (hT : ∀ r, r - 1 ∈ W.origin → r ∈ T)
    (hT' : ∀ r ∈ T, ∃ c, c * r - 1 ∈ W.origin)
    (ℓ : G.Gr →ₗ[MvPolynomial (Fin n) R] Q) [IsLocalizedModule T ℓ] :
    Module.Finite A (B ⧸ (Module.annihilator B Q ⊔
      Ideal.span (Set.range fun i => algebraMap _ B (W.cleanSymbol ι i)))) := by
  refine finite_quotient_of_le_radical hT' ?_
  rw [Ideal.radical_eq_sInf]
  refine le_sInf fun P ⟨hP, hP'⟩ => Ideal.map_le_iff_le_comap.2 ?_
  have h1 : Module.annihilator (MvPolynomial (Fin n) R) G.Gr ≤ P.comap (algebraMap _ B) :=
    fun r hr => hP (Ideal.mem_sup_left (Module.mem_annihilator.2 fun x => by
      rw [algebraMap_smul]
      exact Module.mem_annihilator.1 (annihilator_le_of_isLocalizedModule T ℓ hr) x))
  have h2 (i : Fin n) : W.cleanSymbol ι i ^ 1 ∈ P.comap (algebraMap _ B) := by
    rw [pow_one]
    exact hP (Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩))
  have h3 := hM.symbol_mem_of_disjoint hG 1 hT _ (hP'.comap _) h1 h2
    (Set.disjoint_left.2 fun r hr hr' => hP'.ne_top
      (Ideal.eq_top_of_isUnit_mem _ hr (IsLocalization.map_units B (⟨r, hr'⟩ : T))))
  refine (hM.le_radical hG 1).trans ((hP'.comap _).radical_le_iff.2 (sup_le (sup_le h1 ?_) ?_))
  · exact Ideal.span_le.2 (Set.range_subset_iff.2 h2)
  · exact Ideal.span_le.2 (Set.range_subset_iff.2 h3)

variable [Module A Q] [IsScalarTower A (MvPolynomial (Fin n) R) Q] [IsScalarTower A B Q]

omit [IsScalarTower A (MvPolynomial (Fin n) R) B] [IsNoetherianRing R] in
theorem finite_cohomology_of_finite_quotient [IsNoetherianRing B] [Module.Finite B Q]
    (w : Fin n → MvPolynomial (Fin n) R) [Module.Finite A (B ⧸ (Module.annihilator B Q ⊔
      Ideal.span (Set.range fun i => algebraMap _ B (w i))))] (l : ℤ) :
    Module.Finite A (Cohomology (fun i => Algebra.lsmul A A Q (w i)) l) := by
  let f (i : Fin n) : Module.End B Q := algebraMap B (Module.End B Q) (algebraMap _ B (w i))
  have h1 : (fun i => (Algebra.lsmul A A Q (w i) : Module.End A Q)) =
      fun i => (f i).restrictScalars A :=
    funext fun i => LinearMap.ext fun x => (algebraMap_smul B (w i) x).symm
  have h2 : Module.Finite A (Cohomology f l) := by
    refine Module.Finite.of_le_annihilator (I := Module.annihilator B Q ⊔
      Ideal.span (Set.range fun i => algebraMap _ B (w i))) fun r hr => ?_
    refine Module.mem_annihilator.2 fun x => ?_
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ x
    exact (Submodule.Quotient.mk_eq_zero _).2 (le_coboundaryIdeal a.2.1 hr)
  rw [h1]
  exact Module.Finite.equiv (cohomologyRestrictScalars f l).symm

end Localisation

end DifferentialFrame.WeightedCoordinates

end
