import Canon.Lemmas.OblomkovRozansky.FormsContraction
import Canon.Lemmas.OblomkovRozansky.HyperMap
import Canon.Lemmas.MatrixFactorization.Acyclic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.FiniteType
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Stable quasi-isomorphisms induce isomorphisms on hypercohomology

The maximal ideals of the regular functions on triples are the points.  So a map that is a
quasi-isomorphism at the stable points is one on every intersection of charts
(`exists_localHom_add`, `exists_eq_localMap`).  The cone of the map on cochains is then exact, by
induction on the sum of the degree of the cover and of the forms, and the homogeneous projections
give the homogeneous parts: the map on hypercohomology is bijective
(`bijective_hypercohomologyMap`).
-/

noncomputable section

open MatrixFactorization CategoryTheory

namespace OblomkovRozansky

open FreeTriple

variable {n : ℕ}

instance : Algebra.FiniteType ℂ (functions n) :=
  (Subalgebra.fg_iff_finiteType _).1 <| Subalgebra.fg_def.2
    ⟨_, (Set.finite_range _).union (Set.finite_range _), rfl⟩

/-- Every complex character of the regular functions is the value at a triple. -/
theorem exists_evalAt_eq (χ : functions n →ₐ[ℂ] ℂ) : ∃ p : FreeTriple n, evalAt p = χ := by
  have hzero : ∀ (b : Fin 2) (i j : Fin n), (∀ q : FreeTriple n, q.pair b i j = 0) →
      χ (entry b i j) = 0 := fun b i j h => by
    rw [show entry b i j = 0 from Subtype.ext (funext h), map_zero]
  have key : ∀ p : FreeTriple n, (∀ b i j, p.pair b i j = χ (entry b i j)) →
      (∀ i, p.v i = χ (vecEntry i)) → evalAt p = χ := fun p hb hv => by
    refine AlgHom.ext fun ⟨f, hf⟩ => ?_
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨⟨b, i, j⟩, rfl⟩ | ⟨i, rfl⟩
      exacts [hb b i j, hv i]
    | algebraMap c => exact ((evalAt p).commutes c).trans (χ.commutes c).symm
    | add x y hx hy ihx ihy =>
      show evalAt p (⟨x, hx⟩ + ⟨y, hy⟩) = χ (⟨x, hx⟩ + ⟨y, hy⟩)
      rw [map_add, map_add, ihx, ihy]
    | mul x y hx hy ihx ihy =>
      show evalAt p (⟨x, hx⟩ * ⟨y, hy⟩) = χ (⟨x, hx⟩ * ⟨y, hy⟩)
      rw [map_mul, map_mul, ihx, ihy]
  refine ⟨⟨Matrix.of fun i j => χ (entry 0 i j), Matrix.of fun i j => χ (entry 1 i j),
    fun i => χ (vecEntry i), fun i j h => hzero 0 i j fun q => q.blockTriangular_pair 0 h,
    fun i j h => hzero 1 i j fun q => by simpa [pair] using q.strictlyUpper h⟩,
    key _ (fun b i j => ?_) fun _ => rfl⟩
  fin_cases b <;> rfl

/-- An ideal that meets the complement of the ideal of every point where a function does not
vanish contains a power of that function. -/
theorem exists_pow_mem_of_forall_point {I : Ideal (functions n)} {c : functions n}
    (h : ∀ p : FreeTriple n, evalAt p c ≠ 0 → ∃ s ∈ I, evalAt p s ≠ 0) : ∃ k, c ^ k ∈ I := by
  have : IsJacobsonRing (functions n) := isJacobsonRing_of_finiteType (A := ℂ)
  suffices hc : c ∈ I.radical from hc
  rw [Ideal.radical_eq_jacobson]
  refine Ideal.mem_sInf.2 fun {M} ⟨hIM, hM⟩ => by_contra fun hcM => ?_
  let _ := Ideal.Quotient.field M
  have : Algebra.FiniteType ℂ (functions n ⧸ M) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ M) Ideal.Quotient.mk_surjective
  have : Module.Finite ℂ (functions n ⧸ M) :=
    finite_of_finite_type_of_isJacobsonRing ℂ (functions n ⧸ M)
  have hb : Function.Bijective (algebraMap ℂ (functions n ⧸ M)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let χ : functions n →ₐ[ℂ] ℂ := ((AlgEquiv.ofBijective (Algebra.ofId ℂ (functions n ⧸ M))
    hb).symm.toAlgHom).comp (Ideal.Quotient.mkₐ ℂ M)
  obtain ⟨p, hp⟩ := exists_evalAt_eq χ
  have hker : ∀ f, evalAt p f = 0 ↔ f ∈ M := fun f => by
    rw [hp, ← Ideal.Quotient.eq_zero_iff_mem]
    simp [χ]
  obtain ⟨s, hs, hs0⟩ := h p fun h0 => hcM ((hker c).1 h0)
  exact hs0 ((hker s).2 (hIM hs))

/-- Where the function of an intersection of charts does not vanish, the triple is stable. -/
theorem mem_stableLocus_of_evalAt_coverFunction {J : Finset (ChartIndex n)} (hJ : J.Nonempty)
    {p : FreeTriple n} (hp : evalAt p (coverFunction J) ≠ 0) : p ∈ stableLocus n := by
  obtain ⟨w, hw⟩ := hJ
  refine (mem_stableLocus_iff_exists_chart p).2 ⟨w, fun h => hp ?_⟩
  rw [map_prod]
  exact Finset.prod_eq_zero hw h

namespace PeriodicComplex

variable {P Q : PeriodicComplex n} {f : P ⟶ Q} {J : Finset (ChartIndex n)}

/-- A class killed by a quasi-isomorphism is killed by a power of the function of the charts. -/
theorem exists_pow_smul_eq_zero (hf : stableQuasiIsos n f) (hJ : J.Nonempty) {a : P.Homology}
    {k : ℕ} (ha : coverFunction J ^ k • homologyMap f a = 0) :
    ∃ l, coverFunction J ^ l • a = 0 := by
  obtain ⟨l, hl⟩ := exists_pow_mem_of_forall_point
    (I := (Submodule.span (functions n) {a}).annihilator) (c := coverFunction J) fun p hp => by
      have hinj := (hf p (mem_stableLocus_of_evalAt_coverFunction hJ hp)).1
      have hc : coverFunction J ^ k ∈ nonvanishing p := by
        show IsUnit (evalAt p (coverFunction J ^ k))
        rw [map_pow]
        exact (isUnit_iff_ne_zero.2 hp).pow k
      have h0 : LocalizedModule.map (nonvanishing p) (homologyMap f) (LocalizedModule.mk a 1) =
          LocalizedModule.map (nonvanishing p) (homologyMap f) 0 := by
        rw [map_zero, LocalizedModule.map_mk]
        exact (IsLocalizedModule.eq_zero_iff (nonvanishing p)
          (LocalizedModule.mkLinearMap _ _)).2 ⟨⟨_, hc⟩, ha⟩
      obtain ⟨⟨s, hs⟩, hsa⟩ := (IsLocalizedModule.eq_zero_iff (nonvanishing p)
        (LocalizedModule.mkLinearMap (nonvanishing p) P.Homology)).1 (hinj h0)
      refine ⟨s, Submodule.mem_annihilator_span_singleton _ _ |>.2 hsa, ?_⟩
      exact isUnit_iff_ne_zero.1 hs
  exact ⟨l, (Submodule.mem_annihilator_span_singleton _ _).1 hl⟩

/-- A power of the function of the charts carries every class into the image of a
quasi-isomorphism. -/
theorem exists_homologyMap_eq_pow_smul (hf : stableQuasiIsos n f) (hJ : J.Nonempty)
    (b : Q.Homology) : ∃ k a, homologyMap f a = coverFunction J ^ k • b := by
  obtain ⟨k, a, ha⟩ := exists_pow_mem_of_forall_point
    (I := (LinearMap.range (homologyMap f)).comap (LinearMap.toSpanSingleton _ _ b))
    (c := coverFunction J) fun p hp => by
      obtain ⟨z, hz⟩ := (hf p (mem_stableLocus_of_evalAt_coverFunction hJ hp)).2
        (LocalizedModule.mk b 1)
      induction z using LocalizedModule.induction_on with
      | h a s =>
        rw [LocalizedModule.map_mk, LocalizedModule.mk_eq] at hz
        obtain ⟨u, hu⟩ := hz
        simp only [one_smul, Submonoid.smul_def] at hu
        refine ⟨u * s, ⟨(u : functions n) • a, ?_⟩, ?_⟩
        · rw [map_smul, hu, LinearMap.toSpanSingleton_apply, mul_smul]
        · exact isUnit_iff_ne_zero.1 (u * s).2
  exact ⟨k, a, ha⟩

/-- A cycle on an intersection of charts is a cycle over a power of its function. -/
theorem exists_cycle_smul_eq (y : P.Local J) (hy : P.localMap J P.differential y = 0) :
    ∃ k m, P.differential m = 0 ∧ coverFunction J ^ k • y = P.toLocal J m := by
  induction y using LocalizedModule.induction_on with
  | h m s =>
    obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).1 s.2
    have h0 : P.toLocal J (P.differential m) = 0 := by
      rw [← IsLocalizedModule.map_apply (Submonoid.powers (coverFunction J)) (P.toLocal J)
        (P.toLocal J) P.differential, ← smul_mk J m s]
      exact (LinearMap.map_smul _ _ _).trans ((congrArg _ hy).trans (smul_zero _))
    obtain ⟨⟨_, l, rfl⟩, hl⟩ := (IsLocalizedModule.eq_zero_iff
      (Submonoid.powers (coverFunction J)) (P.toLocal J)).1 h0
    refine ⟨l + k, coverFunction J ^ l • m, ?_, ?_⟩
    · rw [LinearMap.map_smul]
      exact hl
    · rw [pow_add, mul_smul, hk, smul_mk, map_smul]

/-- **A quasi-isomorphism is surjective on the homology of each intersection of charts.** -/
theorem exists_localHom_add (hf : stableQuasiIsos n f) (hJ : J.Nonempty) {y : Q.Local J}
    (hy : Q.localMap J Q.differential y = 0) :
    ∃ x z, P.localMap J P.differential x = 0 ∧
      y = localHom J f.linear x + Q.localMap J Q.differential z := by
  obtain ⟨k, m, hm, hkm⟩ := exists_cycle_smul_eq y hy
  obtain ⟨l, a, ha⟩ := exists_homologyMap_eq_pow_smul hf hJ
    (Submodule.Quotient.mk (⟨m, hm⟩ : LinearMap.ker Q.differential))
  obtain ⟨⟨u, hu⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  rw [homologyMap, endomorphismHomologyMap, Submodule.mapQ_apply, ← Submodule.Quotient.mk_smul,
    Submodule.Quotient.eq] at ha
  obtain ⟨w, hw⟩ := ha
  have hw' : Q.differential w = f.linear u - coverFunction J ^ l • m := hw
  obtain ⟨x, hx⟩ := ((Module.End.isUnit_iff _).1 (IsLocalizedModule.map_units (P.toLocal J)
    (⟨_, l + k, rfl⟩ : Submonoid.powers (coverFunction J)))).2 (P.toLocal J u)
  obtain ⟨z, hz⟩ := ((Module.End.isUnit_iff _).1 (IsLocalizedModule.map_units (Q.toLocal J)
    (⟨_, l + k, rfl⟩ : Submonoid.powers (coverFunction J)))).2 (Q.toLocal J (-w))
  simp only [Module.algebraMap_end_apply] at hx hz
  refine ⟨x, z, ?_, ?_⟩
  · refine ((Module.End.isUnit_iff _).1 (IsLocalizedModule.map_units (P.toLocal J)
      (⟨_, l + k, rfl⟩ : Submonoid.powers (coverFunction J)))).1 ?_
    simp only [Module.algebraMap_end_apply, smul_zero]
    rw [← LinearMap.map_smul, hx, LocalizedCech.localEnd_apply, show P.differential u = 0 from hu,
      map_zero]
  · refine ((Module.End.isUnit_iff _).1 (IsLocalizedModule.map_units (Q.toLocal J)
      (⟨_, l + k, rfl⟩ : Submonoid.powers (coverFunction J)))).1 ?_
    simp only [Module.algebraMap_end_apply, smul_add]
    rw [← LinearMap.map_smul (localHom J f.linear), hx, ← LinearMap.map_smul (Q.localMap J _), hz,
      IsLocalizedModule.map_apply, LocalizedCech.localEnd_apply, pow_add, mul_smul, hkm,
      ← map_smul, ← map_add, map_neg, hw', neg_sub, add_sub_cancel]

/-- **A quasi-isomorphism is injective on the homology of each intersection of charts.** -/
theorem exists_eq_localMap (hf : stableQuasiIsos n f) (hJ : J.Nonempty) {x : P.Local J}
    (hx : P.localMap J P.differential x = 0) {z : Q.Local J}
    (hz : localHom J f.linear x = Q.localMap J Q.differential z) :
    ∃ w, P.localMap J P.differential w = x := by
  obtain ⟨k, m, hm, hkm⟩ := exists_cycle_smul_eq x hx
  induction z using LocalizedModule.induction_on with
  | h w s =>
    obtain ⟨j, hj⟩ := (Submonoid.mem_powers_iff _ _).1 s.2
    have h1 : Q.toLocal J (coverFunction J ^ j • f.linear m - coverFunction J ^ k • Q.differential w)
        = 0 := by
      rw [map_sub, map_smul, map_smul, sub_eq_zero,
        ← IsLocalizedModule.map_apply (Submonoid.powers (coverFunction J)) (P.toLocal J)
          (Q.toLocal J) f.linear, ← hkm,
        ← IsLocalizedModule.map_apply (Submonoid.powers (coverFunction J)) (Q.toLocal J)
          (Q.toLocal J) Q.differential, ← smul_mk J w s, hj]
      rw [LinearMap.map_smul, hz, smul_smul, mul_comm, ← smul_smul]
      exact congrArg _ (LinearMap.map_smul _ _ _).symm
    obtain ⟨⟨_, i, rfl⟩, hi⟩ := (IsLocalizedModule.eq_zero_iff
      (Submonoid.powers (coverFunction J)) (Q.toLocal J)).1 h1
    have hcl : coverFunction J ^ (i + j) •
        homologyMap f (Submodule.Quotient.mk (⟨m, hm⟩ : LinearMap.ker P.differential)) = 0 := by
      rw [homologyMap, endomorphismHomologyMap, Submodule.mapQ_apply,
        ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      refine ⟨coverFunction J ^ (i + k) • w, ?_⟩
      show Q.differential (coverFunction J ^ (i + k) • w) = coverFunction J ^ (i + j) • f.linear m
      rw [map_smul, pow_add, pow_add, mul_smul, mul_smul]
      simp only [Submonoid.smul_def, smul_sub, sub_eq_zero] at hi
      exact hi.symm
    obtain ⟨l, hl⟩ := exists_pow_smul_eq_zero hf hJ hcl
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hl
    obtain ⟨v, hv⟩ := hl
    have hv' : P.differential v = coverFunction J ^ l • m := hv
    obtain ⟨y, hy⟩ := ((Module.End.isUnit_iff _).1 (IsLocalizedModule.map_units (P.toLocal J)
      (⟨_, l + k, rfl⟩ : Submonoid.powers (coverFunction J)))).2 (P.toLocal J v)
    simp only [Module.algebraMap_end_apply] at hy
    refine ⟨y, ((Module.End.isUnit_iff _).1 (IsLocalizedModule.map_units (P.toLocal J)
      (⟨_, l + k, rfl⟩ : Submonoid.powers (coverFunction J)))).1 ?_⟩
    simp only [Module.algebraMap_end_apply]
    rw [← LinearMap.map_smul, hy, LocalizedCech.localEnd_apply, hv', map_smul, pow_add, mul_smul,
      hkm]

/-! ### Cochains of the whole cover -/

/-- A component of the total differential on cochains that vanish in lower degrees. -/
theorem hyperDifferential_apply_of_low (x : P.Cochain) (J : Finset (ChartIndex n))
    (T : Finset (Root n 1))
    (hx : ∀ K U, K.card + U.card < J.card + T.card → x K U = 0) :
    P.hyperDifferential x J T =
      (-1 : ℂ) ^ (J.card + T.card) • P.localMap J P.differential (x J T) := by
  rw [hyperDifferential_apply, ceMap_eq_zero_of_card _ fun U hU => hx J U (by omega), smul_zero,
    add_zero, Finset.sum_eq_zero, add_zero]
  intro i hi
  rw [hx _ _ (by have := Finset.card_erase_add_one hi; omega), map_zero, smul_zero]

/-- The cone of a quasi-isomorphism is exact on the sections over an intersection of charts. -/
theorem exists_localCone_eq (hf : stableQuasiIsos n f) (hJ : J.Nonempty) (c : ℂ) (hc : c * c = 1)
    {a : P.Local J} {b : Q.Local J} (ha : P.localMap J P.differential a = 0)
    (hab : localHom J f.linear a + c • Q.localMap J Q.differential b = 0) :
    ∃ (u : P.Local J) (v : Q.Local J), a = -(c • P.localMap J P.differential u) ∧
      b = localHom J f.linear u + c • Q.localMap J Q.differential v := by
  obtain ⟨w, hw⟩ := exists_eq_localMap hf hJ ha (z := -(c • b)) (by
    rw [map_neg, LinearMap.map_smul_of_tower]
    exact eq_neg_of_add_eq_zero_left hab)
  have hy : Q.localMap J Q.differential (localHom J f.linear w + c • b) = 0 := by
    rw [map_add, LinearMap.map_smul_of_tower, ← localHom_linear_differential, hw]
    exact hab
  obtain ⟨x, z, hx, hxz⟩ := exists_localHom_add hf hJ hy
  refine ⟨c • (x - w), z, ?_, ?_⟩
  · rw [LinearMap.map_smul_of_tower, smul_smul, hc, one_smul, map_sub, hx, hw, zero_sub, neg_neg]
  · rw [LinearMap.map_smul_of_tower, ← smul_add, map_sub, sub_add_eq_add_sub, ← hxz,
      add_sub_cancel_left, smul_smul, hc, one_smul]

/-- A cone cycle that vanishes below the degree `k` is a boundary up to higher degrees. -/
theorem exists_leading_cone_eq (hf : stableQuasiIsos n f) {k : ℕ} {a : P.Cochain} {b : Q.Cochain}
    (ha₀ : ∀ T, a ∅ T = 0) (hb₀ : ∀ T, b ∅ T = 0) (ha : P.hyperDifferential a = 0)
    (hab : cochainMap f a + Q.hyperDifferential b = 0)
    (hlow : ∀ J T, J.card + T.card < k → a J T = 0 ∧ b J T = 0) :
    ∃ (a₁ : P.Cochain) (b₁ : Q.Cochain), (∀ T, a₁ ∅ T = 0) ∧ (∀ T, b₁ ∅ T = 0) ∧
      ∀ J T, J.card + T.card < k + 1 → (a + P.hyperDifferential a₁) J T = 0 ∧
        (b - (cochainMap f a₁ + Q.hyperDifferential b₁)) J T = 0 := by
  classical
  have hlead : ∀ J T, ∃ (u : P.Local J) (v : Q.Local J), J.Nonempty → J.card + T.card = k →
      a J T = -((-1 : ℂ) ^ k • P.localMap J P.differential u) ∧
      b J T = localHom J f.linear u + (-1 : ℂ) ^ k • Q.localMap J Q.differential v := by
    intro J T
    by_cases hJT : J.Nonempty ∧ J.card + T.card = k
    swap
    · exact ⟨0, 0, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ hJT⟩
    obtain ⟨hJ, hk⟩ := hJT
    have hs : ((-1 : ℂ) ^ k) * (-1 : ℂ) ^ k = 1 := by rw [← mul_pow]; simp
    have hda : P.localMap J P.differential (a J T) = 0 := by
      have h := congrFun (congrFun ha J) T
      rw [hyperDifferential_apply_of_low a J T fun K U h => (hlow K U (hk ▸ h)).1] at h
      exact (smul_eq_zero.1 h).resolve_left (pow_ne_zero _ (by norm_num))
    have hfb : localHom J f.linear (a J T) +
        (-1 : ℂ) ^ k • Q.localMap J Q.differential (b J T) = 0 := by
      have h := congrFun (congrFun hab J) T
      rwa [Pi.add_apply, Pi.add_apply, cochainMap_apply,
        hyperDifferential_apply_of_low b J T fun K U h => (hlow K U (hk ▸ h)).2, hk] at h
    obtain ⟨u, v, huv⟩ := exists_localCone_eq hf hJ _ hs hda hfb
    exact ⟨u, v, fun _ _ => huv⟩
  choose u v huv using hlead
  let a₁ : P.Cochain := fun J T => if J.Nonempty ∧ J.card + T.card = k then u J T else 0
  let b₁ : Q.Cochain := fun J T => if J.Nonempty ∧ J.card + T.card = k then v J T else 0
  have ha₁ : ∀ T, a₁ ∅ T = 0 := fun T => if_neg fun h => Finset.not_nonempty_empty h.1
  have hb₁ : ∀ T, b₁ ∅ T = 0 := fun T => if_neg fun h => Finset.not_nonempty_empty h.1
  have hlow₁ : ∀ K U, K.card + U.card < k → a₁ K U = 0 ∧ b₁ K U = 0 := fun K U h =>
    ⟨if_neg fun hh => h.ne hh.2, if_neg fun hh => h.ne hh.2⟩
  refine ⟨a₁, b₁, ha₁, hb₁, fun J T hJT => ?_⟩
  rw [Pi.add_apply, Pi.add_apply, Pi.sub_apply, Pi.sub_apply, Pi.add_apply, Pi.add_apply,
    cochainMap_apply,
    hyperDifferential_apply_of_low a₁ J T fun K U h =>
      (hlow₁ K U (lt_of_lt_of_le h (Nat.lt_succ_iff.1 hJT))).1,
    hyperDifferential_apply_of_low b₁ J T fun K U h =>
      (hlow₁ K U (lt_of_lt_of_le h (Nat.lt_succ_iff.1 hJT))).2]
  rcases (show J.card + T.card < k ∨ J.card + T.card = k by omega) with h | h
  · rw [(hlow J T h).1, (hlow J T h).2, (hlow₁ J T h).1, (hlow₁ J T h).2]
    simp
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · rw [ha₀, hb₀, ha₁, hb₁]
    simp
  · obtain ⟨h₁, h₂⟩ := huv J T hJ h
    rw [h₁, h₂, h, show a₁ J T = u J T from if_pos ⟨hJ, h⟩,
      show b₁ J T = v J T from if_pos ⟨hJ, h⟩]
    exact ⟨neg_add_cancel _, sub_self _⟩

/-- **The cone of the map on cochains of a quasi-isomorphism is exact.** -/
theorem exists_cone_eq (hf : stableQuasiIsos n f) {a : P.Cochain} {b : Q.Cochain}
    (ha₀ : ∀ T, a ∅ T = 0) (hb₀ : ∀ T, b ∅ T = 0) (ha : P.hyperDifferential a = 0)
    (hab : cochainMap f a + Q.hyperDifferential b = 0) :
    ∃ (a' : P.Cochain) (b' : Q.Cochain), (∀ T, a' ∅ T = 0) ∧ (∀ T, b' ∅ T = 0) ∧
      -P.hyperDifferential a' = a ∧ cochainMap f a' + Q.hyperDifferential b' = b := by
  suffices H : ∀ (m k : ℕ), Fintype.card (ChartIndex n) + Fintype.card (Root n 1) < k + m →
      ∀ (a : P.Cochain) (b : Q.Cochain), (∀ T, a ∅ T = 0) → (∀ T, b ∅ T = 0) →
        P.hyperDifferential a = 0 → cochainMap f a + Q.hyperDifferential b = 0 →
        (∀ J T, J.card + T.card < k → a J T = 0 ∧ b J T = 0) →
        ∃ (a' : P.Cochain) (b' : Q.Cochain), (∀ T, a' ∅ T = 0) ∧ (∀ T, b' ∅ T = 0) ∧
          -P.hyperDifferential a' = a ∧ cochainMap f a' + Q.hyperDifferential b' = b from
    H (Fintype.card (ChartIndex n) + Fintype.card (Root n 1) + 1) 0 (by omega) a b ha₀ hb₀ ha hab
      fun _ _ h => absurd h (Nat.not_lt_zero _)
  intro m
  induction m with
  | zero =>
    intro k hk a b _ _ _ _ hlow
    have hab : ∀ J T, a J T = 0 ∧ b J T = 0 := fun J T => hlow J T (by
      have := Finset.card_le_univ J
      have := Finset.card_le_univ T
      omega)
    refine ⟨0, 0, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
    · rw [map_zero, neg_zero]
      exact funext fun J => funext fun T => (hab J T).1.symm
    · rw [map_zero, map_zero, add_zero]
      exact funext fun J => funext fun T => (hab J T).2.symm
  | succ m ih =>
    intro k hk a b ha₀ hb₀ ha hab hlow
    obtain ⟨a₁, b₁, ha₁, hb₁, hnext⟩ := exists_leading_cone_eq hf ha₀ hb₀ ha hab hlow
    obtain ⟨a', b', ha', hb', he, he'⟩ := ih (k + 1) (by omega)
      (a + P.hyperDifferential a₁) (b - (cochainMap f a₁ + Q.hyperDifferential b₁))
      (fun T => by rw [Pi.add_apply, Pi.add_apply, ha₀, P.hyperDifferential_empty ha₁, add_zero])
      (fun T => by
        rw [Pi.sub_apply, Pi.sub_apply, Pi.add_apply, Pi.add_apply, hb₀, cochainMap_apply, ha₁,
          map_zero, Q.hyperDifferential_empty hb₁, add_zero, sub_zero])
      (by rw [map_add, ha, hyperDifferential_hyperDifferential, add_zero])
      (by
        rw [map_add (cochainMap f), map_sub, map_add, hyperDifferential_hyperDifferential,
          add_zero, cochainMap_hyperDifferential, ← hab]
        abel)
      hnext
    refine ⟨a₁ + a', b₁ + b', fun T => by simp [ha₁, ha'], fun T => by simp [hb₁, hb'], ?_, ?_⟩
    · rw [map_add, neg_add, he]
      abel
    · rw [map_add, map_add, ← add_sub_cancel (cochainMap f a₁ + Q.hyperDifferential b₁) b, ← he']
      abel

/-- A cycle has no components on the empty set of charts. -/
theorem eq_zero_of_mem_gradedCochains {q t : ℤ} {ε : ZMod 2} {x : P.Cochain}
    (hx : x ∈ P.gradedCochains q t ε) (T : Finset (Root n 1)) : x ∅ T = 0 :=
  (hx ∅ T).1 rfl

/-- The cover sees all of a differential of cochains of the cover. -/
theorem coverProjection_hyperDifferential {x : P.Cochain} (hx : ∀ T, x ∅ T = 0) :
    P.coverProjection (P.hyperDifferential x) = P.hyperDifferential x := by
  funext J T
  by_cases hJ : J = ∅
  · subst hJ
    rw [P.hyperDifferential_empty hx]
    simp [coverProjection]
  · simp [coverProjection, hJ]

/-- **A stable quasi-isomorphism induces isomorphisms on hypercohomology.** -/
theorem bijective_hypercohomologyMap (hf : stableQuasiIsos n f) (q t : ℤ) (ε : ZMod 2) :
    Function.Bijective (hypercohomologyMap f q t ε) := by
  have hε : ε + 1 + 1 = ε := by rw [add_assoc, show (1 : ZMod 2) + 1 = 0 from rfl, add_zero]
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun c => ?_⟩
  · obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    obtain ⟨z, hz, hzx⟩ := (Submodule.Quotient.mk_eq_zero _).1 hc
    have hzx' : Q.coverProjection (Q.hyperDifferential z) = cochainMap f x := hzx
    rw [coverProjection_hyperDifferential (eq_zero_of_mem_gradedCochains hz)] at hzx'
    have hd : P.hyperDifferential x = 0 := by
      rw [← coverProjection_hyperDifferential (eq_zero_of_mem_gradedCochains hx.1)]
      exact hx.2
    obtain ⟨a', b', ha', -, he, -⟩ := exists_cone_eq hf (eq_zero_of_mem_gradedCochains hx.1)
      (b := -z) (fun T => by simp [eq_zero_of_mem_gradedCochains hz T]) hd
      (by rw [map_neg, hzx', add_neg_cancel])
    refine (Submodule.Quotient.mk_eq_zero _).2
      ⟨-P.homogeneousProjection q (t - 1) (ε + 1) a', neg_mem (homogeneousProjection_mem _ _ _ _),
        ?_⟩
    show P.coverProjection (P.hyperDifferential (-P.homogeneousProjection q (t - 1) (ε + 1) a')) = x
    rw [map_neg, hyperDifferential_homogeneousProjection ha', sub_add_cancel, hε, ← map_neg, he,
      homogeneousProjection_of_mem hx.1, (mem_gradedCochains_iff.1 hx.1).1]
  · obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    have hd : Q.hyperDifferential y = 0 := by
      rw [← coverProjection_hyperDifferential (eq_zero_of_mem_gradedCochains hy.1)]
      exact hy.2
    obtain ⟨a', b', ha', hb', he, he'⟩ := exists_cone_eq hf (a := 0) (fun _ => rfl)
      (eq_zero_of_mem_gradedCochains hy.1) (map_zero _) (by rw [map_zero, zero_add, hd])
    refine ⟨Submodule.Quotient.mk ⟨P.homogeneousProjection q t ε a',
      homogeneousProjection_mem _ _ _ _, ?_⟩, ?_⟩
    · show P.coverProjection (P.hyperDifferential (P.homogeneousProjection q t ε a')) = 0
      rw [hyperDifferential_homogeneousProjection ha', neg_eq_zero.1 he, map_zero, map_zero]
    · refine (Submodule.Quotient.eq _).2
        ⟨-Q.homogeneousProjection q (t - 1) (ε + 1) b',
          neg_mem (homogeneousProjection_mem _ _ _ _), ?_⟩
      show Q.coverProjection (Q.hyperDifferential (-Q.homogeneousProjection q (t - 1) (ε + 1) b')) =
        cochainMap f (P.homogeneousProjection q t ε a') - y
      rw [map_neg, hyperDifferential_homogeneousProjection hb', sub_add_cancel, hε, map_neg,
        cochainMap_homogeneousProjection,
        (mem_gradedCochains_iff.1 (homogeneousProjection_mem q t ε _)).1]
      conv_rhs => arg 2; rw [← homogeneousProjection_of_mem hy.1]
      rw [← map_sub, ← map_neg, ← he']
      congr 1
      abel

end PeriodicComplex

end OblomkovRozansky
