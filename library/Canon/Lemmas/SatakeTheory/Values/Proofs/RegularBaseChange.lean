import Canon.Lemmas.LanglandsTheory.CurveLine.Proofs.CoconnectiveFieldValues
import Canon.Lemmas.LanglandsTheory.PushAmplitude.CodimFibres
import Canon.Lemmas.RingTheory.AffineDimension.Basic
import Canon.Lemmas.RingTheory.RegularLocal.Smooth
import Canon.Lemmas.SatakeTheory.Values.FiniteFibreDimension

/-!
# Coconnectivity under quasi-finite maps of smooth varieties

A complex of free modules without homology above `m` has, with coefficients in a field, none above
`m + height Q`, for the kernel `Q` of the map to the field, if the local ring at `Q` is regular:
dividing by an element of a regular sequence costs one degree.  So along a map of smooth affine
varieties with finitely many rational points in each fibre a bound by the dimension of the target
gives the bound by the dimension of the source.

## Main results

* `SatakeTheory.exactAbove_of_ker_eq`: the bound at a regular prime;
* `SatakeTheory.exactAbove_of_finite_rationalFibres`: the bound under quasi-finite maps.
-/

universe u w

open CategoryTheory Simplicial Opposite SSet DerivedGeometry DerivedGeometry.Prestack LanglandsTheory

noncomputable section

namespace SatakeTheory

section Matrix

variable {A : Type u} [CommRing A] {ι : Type w} {c : ι → ι →₀ A} {deg : ι → ℤ} {m : ℤ}

/-- **Exactness above a degree modulo a regular sequence**: each element costs one degree. -/
theorem exactAbove_quotient_ofList (hd : ∀ i, coeffDiff c A (c i) = 0)
    (hdeg : ∀ i j, c i j ≠ 0 → deg j = deg i - 1) {R : Type u} [CommRing R] [Algebra A R]
    (l : List R) {N : Type u} [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower A R N]
    (hreg : RingTheory.Sequence.IsWeaklyRegular N l) (h : ExactAbove c deg m N) :
    ExactAbove c deg (m + l.length) (N ⧸ Ideal.ofList l • (⊤ : Submodule R N)) := by
  induction l generalizing m N with
  | nil =>
    have e : Ideal.ofList ([] : List R) • (⊤ : Submodule R N) = ⊥ := by
      rw [Ideal.ofList_nil, Submodule.bot_smul]
    simpa only [List.length_nil, Nat.cast_zero, add_zero] using
      ExactAbove.of_linearEquiv ((Submodule.quotEquivOfEqBot _ e).symm.restrictScalars A) h
  | cons x l ih =>
    obtain ⟨hx, hreg'⟩ := (RingTheory.Sequence.isWeaklyRegular_cons_iff N x l).1 hreg
    let f : N →ₗ[A] N := (LinearMap.lsmul R N x).restrictScalars A
    let g : N →ₗ[A] QuotSMulTop x N := (Submodule.mkQ _).restrictScalars A
    have hfg : Function.Exact f g := fun y => by
      refine (Submodule.Quotient.mk_eq_zero _).trans ⟨fun hy => ?_, ?_⟩
      · obtain ⟨t, -, ht⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hy
        exact ⟨t, ht⟩
      · rintro ⟨t, rfl⟩
        exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).2 ⟨t, trivial, rfl⟩
    have h' := ih hreg' (ExactAbove.of_exact_right hd hdeg (f := f) (g := g) hx
      (fun y => Submodule.Quotient.mk_surjective _ y) hfg h h)
    rw [List.length_cons, Nat.cast_succ, add_comm (l.length : ℤ), ← add_assoc]
    exact h'.of_linearEquiv
      ((Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner N x l).symm.restrictScalars A)

/-- Exactness above a degree passes to localisations. -/
theorem exactAbove_of_isLocalization (M : Submonoid A) {R : Type u} [CommRing R] [Algebra A R]
    [IsLocalization M R] (h : ExactAbove c deg m A) : ExactAbove c deg m R := by
  intro n hn z hz hdz
  obtain ⟨s, hs, y, hy, hyz⟩ := exists_mapRange_eq_smul M hz
  obtain ⟨t, ht, h0⟩ := exists_smul_eq_zero M (R := R) (y := coeffDiff c A y)
    (by rw [← coeffDiff_mapRange, hyz, coeffDiff_smul, hdz, smul_zero])
  obtain ⟨w, hw, hdw⟩ := h n hn (t • y) (smul_mem_degPart t hy) (by rw [coeffDiff_smul, h0])
  obtain ⟨r, hr⟩ := (IsLocalization.map_units R (⟨t * s, mul_mem ht hs⟩ : M)).exists_left_inv
  refine ⟨r • Finsupp.mapRange.linearMap (Algebra.linearMap A R) w,
    smul_mem_degPart r (mapRange_mem hw), ?_⟩
  rw [coeffDiff_smul, coeffDiff_mapRange, hdw, map_smul, hyz, smul_smul,
    ← algebraMap_smul R (t * s) z, smul_smul, hr, one_smul]

/-- Exactness above a degree passes to sums of copies. -/
theorem exactAbove_finsupp (J : Type u) {N : Type u} [AddCommGroup N] [Module A N]
    (h : ExactAbove c deg m N) : ExactAbove c deg m (J →₀ N) := by
  classical
  intro n hn z hz hdz
  choose w hw hdw using fun j => h n hn (Finsupp.mapRange.linearMap (Finsupp.lapply j) z)
    (mapRange_mem hz) (by rw [coeffDiff_mapRange, hdz, map_zero])
  let S := z.support.biUnion fun i => (z i).support
  refine ⟨∑ j ∈ S, Finsupp.mapRange.linearMap (Finsupp.lsingle (R := A) j) (w j),
    Submodule.sum_mem _ fun j _ => mapRange_mem (hw j), ?_⟩
  rw [map_sum, Finset.sum_congr rfl fun j _ => (coeffDiff_mapRange _ _).trans (congrArg _ (hdw j))]
  ext i j
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.mapRange.linearMap_apply,
    Finsupp.mapRange_apply, Finsupp.lapply_apply, Finsupp.lsingle_apply, Finsupp.single_apply,
    Finset.sum_ite_eq']
  refine ite_eq_left_iff.2 fun h => ?_
  by_contra hne
  refine h (Finset.mem_biUnion.2 ⟨i, Finsupp.mem_support_iff.2 fun e => hne ?_,
    Finsupp.mem_support_iff.2 fun e => hne e.symm⟩)
  rw [e, Finsupp.zero_apply]

/-- **Homology at a regular prime is bounded with the height**: with coefficients in a field. -/
theorem exactAbove_of_ker_eq (hd : ∀ i, coeffDiff c A (c i) = 0)
    (hdeg : ∀ i j, c i j ≠ 0 → deg j = deg i - 1) (Q : PrimeSpectrum A)
    [IsRegularLocalRing (Localization.AtPrime Q.asIdeal)] {d : ℕ} (hQ : Q.asIdeal.height = d)
    (h : ExactAbove c deg m A) (K : Type u) [Field K] [Algebra A K]
    (hK : RingHom.ker (algebraMap A K) = Q.asIdeal) : ExactAbove c deg (m + d) K := by
  let R := Localization.AtPrime Q.asIdeal
  have hdim : ringKrullDim R = (d : ℕ) := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q.asIdeal R, hQ]
    rfl
  obtain ⟨l, rfl, hspan⟩ : ∃ l : List R, l.length = d ∧
      Ideal.ofList l = IsLocalRing.maximalIdeal R := by
    obtain ⟨s, hcard, hs⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
      (IsNoetherian.noetherian (IsLocalRing.maximalIdeal R))
    refine ⟨s.toList, ?_, (congrArg Ideal.span (by simp)).trans hs⟩
    have := (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).trans hdim
    rw [Finset.length_toList, hcard]
    exact_mod_cast this
  have hκ : ExactAbove c deg (m + l.length) Q.asIdeal.ResidueField := by
    let e := Submodule.quotEquivOfEq (Ideal.ofList l • (⊤ : Submodule R R))
      (IsLocalRing.maximalIdeal R) (by rw [hspan, smul_eq_mul, Ideal.mul_top])
    exact ExactAbove.of_linearEquiv (e.toAddEquiv.toLinearEquiv fun a x => by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        rfl)
      (exactAbove_quotient_ofList hd hdeg l (IsRegularLocalRing.isWeaklyRegular_of_span_union l ∅
        (by simpa using hspan) (by rw [hdim]; simp))
          (exactAbove_of_isLocalization Q.asIdeal.primeCompl h))
  let φ : Q.asIdeal.ResidueField →ₐ[A] K := Ideal.ResidueField.liftₐ Q.asIdeal (Algebra.ofId A K)
    hK.ge fun a ha => isUnit_iff_ne_zero.2 fun h0 => ha (hK.le h0)
  let _ := φ.toRingHom.toAlgebra
  have : IsScalarTower A Q.asIdeal.ResidueField K :=
    .of_algebraMap_eq fun a => (φ.commutes a).symm
  exact (exactAbove_finsupp _ hκ).of_linearEquiv
    ((Module.Basis.ofVectorSpace Q.asIdeal.ResidueField K).repr.symm.restrictScalars A)

variable {B : Type u} [CommRing B] [Algebra A B]

/-- A matrix and its image over an algebra have the same differential on modules over it. -/
theorem coeffDiff_mapRange_algebraMap {N : Type u} [AddCommGroup N] [Module A N] [Module B N]
    [IsScalarTower A B N] (z : ι →₀ N) :
    coeffDiff (fun i => (c i).mapRange (algebraMap A B) (map_zero _)) N z = coeffDiff c N z := by
  induction z using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single i x =>
    rw [coeffDiff_single, coeffDiff_single, Finsupp.sum_mapRange_index fun j => by simp]
    simp only [algebraMap_smul]

/-- A matrix and its image over an algebra have the same bounds on modules over it. -/
theorem exactAbove_mapRange_iff {N : Type u} [AddCommGroup N] [Module A N] [Module B N]
    [IsScalarTower A B N] :
    ExactAbove (fun i => (c i).mapRange (algebraMap A B) (map_zero _)) deg m N ↔
      ExactAbove c deg m N := by
  refine forall₂_congr fun n _ => forall_congr' fun z => ?_
  simp only [coeffDiff_mapRange_algebraMap, Finsupp.mem_supported]

end Matrix

section Varieties

/-- The local rings of a smooth affine variety are regular. -/
theorem isRegularLocalRing_of_smooth (k : Type u) {A : Type u} [Field k] [CommRing A] [Algebra k A]
    [Algebra.Smooth k A] (Q : PrimeSpectrum A) :
    IsRegularLocalRing (Localization.AtPrime Q.asIdeal) :=
  Algebra.isRegularLocalRing_of_mem_smoothLocus k Q
    ((Algebra.smoothLocus_eq_univ (R := k) (A := A)).symm ▸ Set.mem_univ Q)

variable {k : Type u} [Field k] [IsAlgClosed k] {A B : Type u} [CommRing A] [Algebra k A]
  [Algebra.Smooth k A] [IsDomain A] [CommRing B] [Algebra k B] [Algebra.Smooth k B] [IsDomain B]
  [Algebra A B] [IsScalarTower k A B] {ι : Type w} {c : ι → ι →₀ A} {deg : ι → ℤ}

/-- **Bounds by the dimension pass along quasi-finite maps of smooth affine varieties.** -/
theorem exactAbove_of_finite_rationalFibres (hd : ∀ i, coeffDiff c A (c i) = 0)
    (hdeg : ∀ i j, c i j ≠ 0 → deg j = deg i - 1)
    (hfin : ∀ g : A →ₐ[k] k, Finite {x : B →ₐ[k] k // x.comp (IsScalarTower.toAlgHom k A B) = g})
    {a b : ℕ} (ha : ringKrullDim A = a) (hb : ringKrullDim B = b) {s : ℤ}
    (h : ExactAbove c deg (s - a) A) : ExactAbove c deg (s - b) B := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  refine exactAbove_mapRange_iff.1 (exactAbove_of_residueField_height (A := B) (fun i => ?_)
    (fun i j hij => hdeg i j fun h0 => hij ?_) (isRegularLocalRing_of_smooth k)
      fun Q t hQ => exactAbove_mapRange_iff.2 ?_)
  · rw [coeffDiff_mapRange_algebraMap]
    have := coeffDiff_mapRange (c := c) (Algebra.linearMap A B) (c i)
    rw [hd, map_zero] at this
    exact this
  · rw [Finsupp.mapRange_apply, h0, map_zero]
  let P : PrimeSpectrum A := PrimeSpectrum.comap (algebraMap A B) Q
  have := isRegularLocalRing_of_smooth k P
  obtain ⟨u, hu⟩ := ENat.ne_top_iff_exists.1 (P.asIdeal.height_ne_top P.isPrime.ne_top)
  have hK : RingHom.ker (algebraMap A Q.asIdeal.ResidueField) = P.asIdeal := by
    rw [IsScalarTower.algebraMap_eq A B, ← RingHom.comap_ker]
    exact congrArg (Ideal.comap (algebraMap A B)) (Ideal.ext fun _ =>
      Ideal.algebraMap_residueField_eq_zero)
  have key := exactAbove_of_ker_eq hd hdeg P hu.symm h Q.asIdeal.ResidueField hK
  suffices hle : (u + b : ℤ) ≤ a + t from fun n hn => key n (by omega)
  have hA := Algebra.FiniteType.height_add_ringKrullDim_quotient k P.asIdeal
  have hB := Algebra.FiniteType.height_add_ringKrullDim_quotient k Q.asIdeal
  have hAB := ringKrullDim_quotient_le_of_finite_rationalFibres _ hfin Q.asIdeal
  have : Algebra.FiniteType k (A ⧸ P.asIdeal) :=
    (inferInstance : Algebra.FiniteType k A).of_surjective (Ideal.Quotient.mkₐ k _)
      (Ideal.Quotient.mkₐ_surjective k _)
  have : Algebra.FiniteType k (B ⧸ Q.asIdeal) :=
    (inferInstance : Algebra.FiniteType k B).of_surjective (Ideal.Quotient.mkₐ k _)
      (Ideal.Quotient.mkₐ_surjective k _)
  obtain ⟨p, hp⟩ := Algebra.FiniteType.exists_natCast_eq_ringKrullDim k (A := A ⧸ P.asIdeal)
  obtain ⟨q, hq⟩ := Algebra.FiniteType.exists_natCast_eq_ringKrullDim k (A := B ⧸ Q.asIdeal)
  rw [hp, ← hu, ha] at hA
  rw [hq, hQ, hb] at hB
  rw [hq] at hAB
  have hAB' : q ≤ p := by
    have := hAB.trans_eq hp
    exact_mod_cast this
  have hA' : u + p = a := by exact_mod_cast hA
  have hB' : t + q = b := by exact_mod_cast hB
  omega

end Varieties

end SatakeTheory

end
