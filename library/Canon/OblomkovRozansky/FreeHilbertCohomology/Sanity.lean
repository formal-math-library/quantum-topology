import Canon.Lemmas.OblomkovRozansky.DerivedHom
import Canon.Lemmas.OblomkovRozansky.DerivedSections
import Canon.Lemmas.OblomkovRozansky.HyperDifferential
import Canon.Lemmas.OblomkovRozansky.HyperQuasiIso
import Canon.Lemmas.OblomkovRozansky.QuotientCech
import Canon.Lemmas.StatementNotions.OblomkovRozansky.LineBundleCohomology
import Canon.OblomkovRozansky.FreeHilbertBundle.Sanity
import Canon.OblomkovRozansky.FreeHilbertCohomology

/-!
# Tests of the hypercohomology on the free flag Hilbert scheme

For one point the structure sheaf has the polynomials in `x`.  For two points the space is a bundle
of projective lines over the plane, and the line bundle of degree `m` has the cohomology of `O(m)`
with coefficients in the polynomials in the diagonal entries; in particular the functions are
`ℂ[x₀, x₁]` and the top exterior power of the dual tautological bundle has no cohomology.
-/

namespace OblomkovRozansky.FreeHilbertCohomologySanity

open MatrixFactorization FreeTriple PeriodicComplex

variable {n : ℕ}

theorem toLocal_eq_zero_iff (P : PeriodicComplex n) (J : Finset (ChartIndex n)) (m : P.carrier) :
    P.toLocal J m = 0 ↔ ∃ k : ℕ, coverFunction J ^ k • m = 0 := by
  rw [IsLocalizedModule.eq_zero_iff (Submonoid.powers (coverFunction J))]
  constructor
  · rintro ⟨⟨_, k, rfl⟩, h⟩
    exact ⟨k, h⟩
  · rintro ⟨k, h⟩
    exact ⟨⟨_, k, rfl⟩, h⟩

theorem ceMap_eq_zero [IsEmpty (Root n 1)] {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (EquivGroup Unit n 1) W} (hρ : IsRationalRep unitFunctions ρ)
    (x : Finset (Root n 1) → W) (T : Finset (Root n 1)) : ceMap hρ x T = 0 := by
  simp [ceMap, BorelSpace.ce, BorelSpace.ceOn, Finset.univ_eq_empty]
  rfl

/-- A multiple of a generator has no part of degree zero. -/
theorem ext_at_empty {W : Type*} [AddCommGroup W] [Module ℂ W] (a : Root n 1)
    (m : Finset (Root n 1) → (trivialSpace n).Point → W) : Forms.ext a m ∅ = 0 :=
  funext fun z => by rw [Forms.ext_apply, if_neg (Finset.notMem_empty a)]; rfl

/-- A multiple of two generators has no part of degree one. -/
theorem ext_ext_at_singleton {W : Type*} [AddCommGroup W] [Module ℂ W] (a p q : Root n 1)
    (m : Finset (Root n 1) → (trivialSpace n).Point → W) :
    Forms.ext p (Forms.ext q m) {a} = 0 :=
  funext fun z => by
    rw [Forms.ext_apply]
    split_ifs with h
    · rw [Finset.mem_singleton.1 h, Finset.erase_singleton, ext_at_empty, Pi.zero_apply, smul_zero]
    · rfl

theorem bracketForm_at_singleton {W : Type*} [AddCommGroup W] [Module ℂ W] (a b : Root n 1)
    (m : Finset (Root n 1) → (trivialSpace n).Point → W) :
    (trivialSpace n).bracketForm b m {a} = 0 := by
  rw [BorelSpace.bracketForm, Finset.sum_apply]
  exact Finset.sum_eq_zero fun j _ => ext_ext_at_singleton _ _ _ _

theorem ceMap_empty {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (EquivGroup Unit n 1) W} (hρ : IsRationalRep unitFunctions ρ)
    (x : Finset (Root n 1) → W) : ceMap hρ x ∅ = 0 := by
  show (trivialSpace n).ce ρ (fun U _ => x U) ∅ () = 0
  simp only [BorelSpace.ce, BorelSpace.ceOn, BorelSpace.bracketForm, Finset.sum_apply,
    Pi.sub_apply, ext_at_empty, sub_zero, Finset.sum_const_zero]
  rfl

instance : IsEmpty (Root 0 1) := ⟨fun a => a.row.elim0⟩

instance : IsEmpty (Root 1 1) :=
  ⟨fun a => a.row_lt_col.ne (Subsingleton.elim _ _)⟩

instance : Subsingleton (ChartIndex 0) :=
  ⟨fun w w' => Subtype.ext (funext fun i => i.elim0)⟩

/-- The chart of the point. -/
def chart₀ : ChartIndex 0 :=
  ⟨toLex Fin.elim0, Set.mem_univ _⟩

theorem coverFunction_zero (J : Finset (ChartIndex 0)) : coverFunction J = 1 :=
  Finset.prod_eq_one fun w _ => by simp [chartMinor, cornerMinors]

theorem toLocal_bijective_zero (P : PeriodicComplex 0) (J : Finset (ChartIndex 0)) :
    Function.Bijective (P.toLocal J) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun m hm => ?_, fun x => ?_⟩
  · obtain ⟨k, hk⟩ := (toLocal_eq_zero_iff P J m).1 hm
    simpa [coverFunction_zero] using hk
  · induction x using LocalizedModule.induction_on with
    | h m s =>
      obtain ⟨_, k, rfl⟩ := s
      refine ⟨m, ?_⟩
      show LocalizedModule.mk m 1 = LocalizedModule.mk m _
      congr 1
      exact Subtype.ext (by simp [coverFunction_zero])

theorem group_zero (h : EquivGroup Unit 0 1) :
    h = strongIncl Unit 0 1 ((), fun _ => Fin.elim0, h.2.2) :=
  Prod.ext rfl (Prod.ext (funext fun _ => Subtype.ext (Units.ext (Matrix.ext fun i => i.elim0))) rfl)

theorem eq_singleton_chart₀ {J : Finset (ChartIndex 0)} (hJ : J ≠ ∅) : J = {chart₀} := by
  obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.2 hJ
  ext v
  rw [Subsingleton.elim v chart₀, Finset.mem_singleton]
  exact iff_of_true (Subsingleton.elim w chart₀ ▸ hw) rfl

theorem weight_at_chart (P : PeriodicComplex 0) (J : Finset (ChartIndex 0))
    (T : Finset (Root 0 1)) {a b : ℤ} {z : P.carrier}
    (hz : ∀ h : EquivGroup Unit 0 1,
      P.rep h z = ((h.2.2.1 : ℂ) ^ (-a) * (h.2.2.2 : ℂ) ^ (-b)) • z)
    (s : StrongGroup Unit 0 1) :
    (monomialWeight Unit T s : ℂ) • P.localRep J (strongIncl Unit 0 1 s) (P.toLocal J z) =
      ((s.2.2.1 : ℂ) ^ (-a) * (s.2.2.2 : ℂ) ^ (-b)) • P.toLocal J z := by
  obtain rfl : T = ∅ := T.eq_empty_of_forall_notMem fun a _ => isEmptyElim a
  rw [localRep_toLocal, hz, LinearMap.map_smul_of_tower, monomialWeight, Finset.prod_empty,
    MonoidHom.one_apply, Units.val_one, one_smul]
  rfl

theorem sign_at_chart (P : PeriodicComplex n) (J : Finset (ChartIndex n)) {c : ℂ}
    {z : P.carrier} (hz : P.sign z = c • z) :
    P.localMap J P.sign (P.toLocal J z) = c • P.toLocal J z := by
  rw [show P.localMap J P.sign (P.toLocal J z) = P.toLocal J (P.sign z) from
    LocalizedCech.localEnd_apply _ _ _ _ _, hz, LinearMap.map_smul_of_tower]

theorem differential_at_chart (P : PeriodicComplex n) (J : Finset (ChartIndex n))
    (z : P.carrier) :
    P.localMap J P.differential (P.toLocal J z) = P.toLocal J (P.differential z) :=
  LocalizedCech.localEnd_apply _ _ _ _ _

/-- The differential on one chart when there are no roots. -/
theorem differential_one_chart [IsEmpty (Root n 1)] (P : PeriodicComplex n)
    (c : ChartIndex n) (T : Finset (Root n 1)) (x : P.Cochain) (h : x ∅ T = 0) :
    (P.coverProjection * P.hyperDifferential) x {c} T =
      -P.localMap {c} P.differential (x {c} T) := by
  have h' : x (({c} : Finset (ChartIndex n)).erase c) T = 0 := by
    rw [Finset.erase_singleton]; exact h
  rw [T.eq_empty_of_forall_notMem fun a _ => isEmptyElim a] at h' ⊢
  show (if ({c} : Finset (ChartIndex n)) = ∅ then (0 : P.Cochain →ₗ[ℂ] _) else
    LinearMap.proj {c}) (P.hyperDifferential x) ∅ = _
  rw [if_neg (Finset.singleton_ne_empty c), LinearMap.proj_apply, hyperDifferential_apply,
    ceMap_eq_zero, smul_zero, add_zero, Finset.sum_singleton, h', map_zero, smul_zero, add_zero,
    Finset.card_singleton, Finset.card_empty, add_zero, pow_one, neg_one_smul]

theorem sign_exponent (ε : ZMod 2) : (-1 : ℂ) ^ (ε.val + 1 + 1 + 0) = (-1 : ℂ) ^ ε.val := by
  ring

/-- On a point a homogeneous cycle that is no boundary gives a class in its degree. -/
theorem class_survives : ∀ (P : PeriodicComplex 0) (m : P.carrier) (a b : ℤ) (ε : ZMod 2),
    m ≠ 0 → P.sign m = (-1 : ℂ) ^ ε.val • m → P.differential m = 0 →
    (∀ h : EquivGroup Unit 0 1,
      P.rep h m = ((h.2.2.1 : ℂ) ^ (-a) * (h.2.2.2 : ℂ) ^ (-b)) • m) →
    (∀ y, P.differential y ≠ m) → Nontrivial (P.Hypercohomology a b ε) := by
  intro P m a b ε _ hs hd hw hb
  let x : P.Cochain := fun J _ => if J = ∅ then 0 else P.toLocal J m
  have hx : x ∈ P.hyperCycles a b ε := by
    refine ⟨fun J T => ⟨fun hJ => if_pos hJ, ?_, fun s => ?_⟩, ?_⟩
    · obtain rfl : T = ∅ := T.eq_empty_of_forall_notMem fun a _ => isEmptyElim a
      by_cases hJ : J = ∅
      · simp [x, hJ]
      · obtain rfl := eq_singleton_chart₀ hJ
        simp only [x, hJ, if_false, Finset.card_singleton, Finset.card_empty, sign_exponent]
        exact sign_at_chart P _ hs
    · by_cases hJ : J = ∅
      · simp [x, hJ]
      · simp only [x, hJ, if_false]
        rw [weight_at_chart P J T hw s, eq_singleton_chart₀ hJ, Finset.card_singleton]
        norm_num
    · show (P.coverProjection * P.hyperDifferential) x = 0
      funext J T
      by_cases hJ : J = ∅
      · simp [coverProjection, hJ]
      · obtain rfl := eq_singleton_chart₀ hJ
        rw [differential_one_chart P chart₀ T x (if_pos rfl)]
        simp only [x, hJ, if_false, differential_at_chart, hd, map_zero, neg_zero]
        rfl
  refine ⟨⟨Submodule.Quotient.mk ⟨x, hx⟩, 0, fun e => ?_⟩⟩
  obtain ⟨y, hy, e'⟩ := (Submodule.Quotient.mk_eq_zero _).1 e
  obtain ⟨y₀, hy₀⟩ := (toLocal_bijective_zero P {chart₀}).2 (y {chart₀} ∅)
  have h : P.toLocal {chart₀} (P.differential (-y₀)) = P.toLocal {chart₀} m := by
    have e'' : (P.coverProjection * P.hyperDifferential) y {chart₀} ∅ = x {chart₀} ∅ :=
      congrFun (congrFun e' {chart₀}) ∅
    rw [differential_one_chart P chart₀ ∅ y ((hy ∅ ∅).1 rfl), ← hy₀, differential_at_chart,
      show x {chart₀} ∅ = P.toLocal {chart₀} m from if_neg (Finset.singleton_ne_empty _)] at e''
    rwa [map_neg, map_neg]
  exact hb _ ((toLocal_bijective_zero P {chart₀}).1 h)

/-- On a point there is no class in a degree in which every cycle is a boundary of one degree and
one parity less. -/
theorem class_killed : ∀ (P : PeriodicComplex 0) (a b : ℤ) (ε : ZMod 2),
    (∀ z, P.sign z = (-1 : ℂ) ^ ε.val • z → P.differential z = 0 →
      (∀ h : EquivGroup Unit 0 1,
        P.rep h z = ((h.2.2.1 : ℂ) ^ (-a) * (h.2.2.2 : ℂ) ^ (-b)) • z) →
      ∃ y, P.sign y = (-1 : ℂ) ^ (ε + 1).val • y ∧
        (∀ h : EquivGroup Unit 0 1,
          P.rep h y = ((h.2.2.1 : ℂ) ^ (-a) * (h.2.2.2 : ℂ) ^ (-(b - 1))) • y) ∧
        P.differential y = z) →
    Subsingleton (P.Hypercohomology a b ε) := by
  intro P a b ε hkill
  refine subsingleton_of_forall_eq 0 fun u => ?_
  obtain ⟨⟨x, hxg, hxd⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  obtain ⟨z, hz⟩ := (toLocal_bijective_zero P {chart₀}).2 (x {chart₀} ∅)
  have hinj := (toLocal_bijective_zero P {chart₀}).1
  obtain ⟨-, hsz, hwz⟩ := hxg {chart₀} ∅
  have hd : P.differential z = 0 := hinj (by
    have h : (P.coverProjection * P.hyperDifferential) x {chart₀} ∅ = 0 :=
      congrFun (congrFun (LinearMap.mem_ker.1 hxd) {chart₀}) ∅
    rw [differential_one_chart P chart₀ ∅ x ((hxg ∅ ∅).1 rfl), ← hz, differential_at_chart,
      neg_eq_zero] at h
    rw [h, map_zero])
  obtain ⟨y, hys, hyw, hyd⟩ := hkill z
    (hinj (by
      rw [← hz, show P.localMap {chart₀} P.sign (P.toLocal {chart₀} z) =
        P.toLocal {chart₀} (P.sign z) from LocalizedCech.localEnd_apply _ _ _ _ _,
        Finset.card_singleton, Finset.card_empty, sign_exponent] at hsz
      rw [hsz, LinearMap.map_smul_of_tower]))
    hd fun h => hinj (by
      have e := hwz ((), fun _ => Fin.elim0, h.2.2)
      rw [← hz, localRep_toLocal, ← group_zero h, monomialWeight, Finset.prod_empty,
        MonoidHom.one_apply, Units.val_one, one_smul, Finset.card_singleton] at e
      rw [LinearMap.map_smul_of_tower, e]
      norm_num)
  refine (Submodule.Quotient.mk_eq_zero _).2 ⟨fun J _ => if J = ∅ then 0 else P.toLocal J (-y),
    fun J T => ⟨fun hJ => if_pos hJ, ?_, fun s => ?_⟩, ?_⟩
  · obtain rfl : T = ∅ := T.eq_empty_of_forall_notMem fun a _ => isEmptyElim a
    by_cases hJ : J = ∅
    · simp [hJ]
    · obtain rfl := eq_singleton_chart₀ hJ
      simp only [hJ, if_false, Finset.card_singleton, Finset.card_empty, sign_exponent]
      exact sign_at_chart P _ (by rw [map_neg, hys, smul_neg])
  · by_cases hJ : J = ∅
    · simp [hJ]
    · simp only [hJ, if_false]
      rw [weight_at_chart P J T (a := a) (b := b - 1) (fun h => by rw [map_neg, hyw, smul_neg]) s,
        eq_singleton_chart₀ hJ, Finset.card_singleton]
      norm_num
  · funext J T
    obtain rfl : T = ∅ := T.eq_empty_of_forall_notMem fun a _ => isEmptyElim a
    by_cases hJ : J = ∅
    · subst hJ
      show _ = x ∅ ∅
      rw [show x ∅ ∅ = 0 from (hxg ∅ ∅).1 rfl]
      simp [coverProjection]
    · obtain rfl := eq_singleton_chart₀ hJ
      rw [differential_one_chart P chart₀ ∅ _ (if_pos rfl), if_neg hJ, differential_at_chart,
        map_neg, hyd, map_neg, neg_neg]
      exact hz

/-- The element `(-1, -1, 1)` of `B × T_sc` fixes every triple of size one. -/
theorem neg_one_smul_triple (p : FreeTriple 1) :
    (((), fun _ => borelDiag (fun _ => -1), -1, 1) : EquivGroup Unit 1 1) • p = p := by
  refine FreeTriple.ext ?_ ?_ ?_
  · show pairFactor _ 0 • conj _ p.pair 0 = p.X
    ext i j
    simp [pairFactor, conj, pair, matrixPart, Matrix.mul_apply, Subsingleton.elim i 0,
      Subsingleton.elim j 0]
  · ext i j
    rw [Subsingleton.elim j i, p.strictlyUpper le_rfl,
      (((_ : EquivGroup Unit 1 1) • p).strictlyUpper le_rfl)]
  · funext i
    show ((-1 : ℂˣ) : ℂ) * Matrix.mulVec _ p.v i = p.v i
    simp [matrixPart, Matrix.mulVec_diagonal]

/-- The torus of `B` takes part in the invariance: for one point, where `(-1, -1)` acts trivially
on the triples, an equivariant complex on which it acts trivially has no odd degree in `q`. -/
theorem no_odd_degree : ∀ P : PeriodicComplex 1,
    (∀ m, P.rep (((), fun _ => borelDiag (fun _ => -1), -1, 1) : EquivGroup Unit 1 1) m = m) →
    ∀ (q t : ℤ) (ε : ZMod 2), Odd q → Subsingleton (P.Hypercohomology q t ε) := by
  intro P hP q t ε hq
  refine subsingleton_of_forall_eq 0 fun u => ?_
  obtain ⟨⟨x, hxg, -⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  have hx : x = 0 := by
    funext J T
    obtain rfl : T = ∅ := T.eq_empty_of_forall_notMem fun a _ => isEmptyElim a
    have e := (hxg J ∅).2.2 ((), fun _ _ => -1, -1, 1)
    have hfix : ∀ z : P.Local J,
        P.localRep J (((), fun _ => borelDiag (fun _ => -1), -1, 1) : EquivGroup Unit 1 1) z = z := by
      intro z
      induction z using LocalizedModule.induction_on with
      | h m s =>
        have hf : functionRep 1 (((), fun _ => borelDiag (fun _ => -1), -1, 1) :
            EquivGroup Unit 1 1) (s : functions 1) = (s : functions 1) :=
          Subtype.ext (funext fun p =>
            congrArg ((s : functions 1) : FreeTriple 1 → ℂ)
              (inv_smul_eq_iff.2 (neg_one_smul_triple p).symm))
        refine P.smul_translate_cancel J (((), fun _ => borelDiag (fun _ => -1), -1, 1) :
          EquivGroup Unit 1 1) s ((P.smul_localAct_mk J _ m s).trans ?_)
        rw [hP, hf, smul_mk]
    rw [show strongIncl Unit 1 1 ((), fun _ _ => -1, -1, 1) =
      (((), fun _ => borelDiag (fun _ => -1), -1, 1) : EquivGroup Unit 1 1) from rfl, hfix,
      monomialWeight, Finset.prod_empty, MonoidHom.one_apply, Units.val_one, one_smul] at e
    simp [hq.neg.neg_one_zpow] at e
    have h2 : (2 : ℂ) • x J ∅ = 0 := by
      rw [two_smul]; nth_rw 1 [e]; exact neg_add_cancel _
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  subst hx
  exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.zero_mem _)

theorem coverFunction_mul_erase (J : Finset (ChartIndex n)) {w : ChartIndex n} (hw : w ∈ J) :
    coverFunction J = coverFunction (J.erase w) * chartFunction w :=
  (Finset.prod_erase_mul J _ hw).symm

/-- A complex killed by every chart function is invisible. -/
theorem supported_off_stable_locus : ∀ (n : ℕ) (P : PeriodicComplex n),
    (∀ (w : ChartIndex n) (m : P.carrier), chartFunction w • m = 0) →
    ∀ (q t : ℤ) (ε : ZMod 2), Subsingleton (P.Hypercohomology q t ε) := by
  intro n P hP q t ε
  refine subsingleton_of_forall_eq 0 fun u => ?_
  obtain ⟨⟨x, hxg, -⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  have hx : x = 0 := by
    funext J T
    by_cases hJ : J = ∅
    · exact (hxg J T).1 hJ
    obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.2 hJ
    show x J T = 0
    induction x J T using LocalizedModule.induction_on with
    | h m s =>
      rw [← LocalizedModule.zero_mk s, LocalizedModule.mk_eq]
      refine ⟨⟨coverFunction J, Submonoid.mem_powers _⟩, ?_⟩
      simp only [Submonoid.smul_def, smul_zero]
      have hmul : ∀ z : P.carrier, coverFunction J • z = 0 := fun z => by
        rw [coverFunction_mul_erase J hw, mul_smul, hP, smul_zero]
      exact hmul _
  subst hx
  exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.zero_mem _)

theorem pair_facts {c c' : ChartIndex n} (h : c < c') :
    ({c, c'} : Finset (ChartIndex n)).erase c = {c'} ∧
      ({c, c'} : Finset (ChartIndex n)).erase c' = {c} ∧
      ({c, c'} : Finset (ChartIndex n)).filter (· < c) = ∅ ∧
      ({c, c'} : Finset (ChartIndex n)).filter (· < c') = {c} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext v <;>
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty] <;> grind

/-- The restrictions enter the differential alternately. -/
theorem restriction_component : ∀ (n : ℕ) (P : PeriodicComplex n) (c c' : ChartIndex n)
    (m m' : P.carrier) (x : P.Cochain), c < c' → x {c, c'} ∅ = 0 →
    x {c} ∅ = P.toLocal {c} m → x {c'} ∅ = P.toLocal {c'} m' →
    P.hyperDifferential x {c, c'} ∅ = P.toLocal {c, c'} (m' - m) := by
  intro n P c c' m m' x hcc h0 h1 h2
  have hr : ∀ (I : Finset (ChartIndex n)) (z : P.carrier), I ⊆ {c, c'} →
      x I ∅ = P.toLocal I z →
      P.restriction I {c, c'} (x I ∅) = P.toLocal {c, c'} z := fun I z h e => by
    rw [e, LinearMap.coe_restrictScalars]
    exact LocalizedCech.restrict_apply (fun w : ChartIndex n => chartFunction w) P.toLocal h z
  rw [hyperDifferential_apply, h0, map_zero, smul_zero, zero_add, ceMap_empty, smul_zero,
    add_zero, Finset.sum_pair hcc.ne]
  obtain ⟨e1, e2, f1, f2⟩ := pair_facts hcc
  rw [e1, e2, f1, f2, hr _ m' (Finset.singleton_subset_iff.2 (Finset.mem_insert_of_mem
      (Finset.mem_singleton_self c'))) h2,
    hr _ m (Finset.singleton_subset_iff.2 (Finset.mem_insert_self c _)) h1, Finset.card_empty,
    Finset.card_singleton, pow_zero, pow_one, one_smul, neg_one_smul, map_sub, sub_eq_add_neg]

/-- The infinitesimal action of a root enters the differential. -/
theorem lie_component : ∀ (n : ℕ) (P : PeriodicComplex n) (c : ChartIndex n) (a : Root n 1)
    (m m' : P.carrier) (x : P.Cochain),
    (∀ t : ℂ, P.rep (rootSubgroup a t) m = m + t • m') →
    x {c} {a} = 0 → x ∅ {a} = 0 → x {c} ∅ = P.toLocal {c} m →
    P.hyperDifferential x {c} {a} = -P.toLocal {c} m' := by
  intro n P c a m m' x hm h0 h0' h1
  have hce : ceMap (P.isRationalRep_localRep {c}) (x {c}) {a} = P.toLocal {c} m' := by
    have hlie : (trivialSpace n).lie (P.localRep {c}) a (fun _ => P.toLocal {c} m) () =
        P.toLocal {c} m' := by
      refine congrFun (curveDeriv_eq (V := Unit → P.Local {c}) (w := fun _ => P.toLocal {c} m')
        fun φ => ?_) ()
      have e : (fun t => φ ((trivialSpace n).mapRep (P.localRep {c}) (rootSubgroup a t)
          fun _ => P.toLocal {c} m)) =
          fun t => φ (fun _ => P.toLocal {c} m) + t * φ (fun _ => P.toLocal {c} m') := by
        funext t
        rw [← smul_eq_mul, ← map_smul, ← map_add]
        congr 1
        funext z
        show P.localRep {c} (rootSubgroup a t) (P.toLocal {c} m) =
          P.toLocal {c} m + t • P.toLocal {c} m'
        rw [localRep_toLocal, hm, map_add, LinearMap.map_smul_of_tower]
      rw [e]
      generalize φ (fun _ => P.toLocal {c} m) = u, φ (fun _ => P.toLocal {c} m') = v
      simpa using ((hasDerivAt_id (0 : ℂ)).mul_const v).const_add u
    show (trivialSpace n).ce (P.localRep {c}) (fun U _ => x {c} U) {a} () = _
    have key : (trivialSpace n).ce (P.localRep {c}) (fun U _ => x {c} U) {a} =
        (trivialSpace n).lie (P.localRep {c}) a fun _ => P.toLocal {c} m := by
      simp only [BorelSpace.ce, BorelSpace.ceOn, Finset.sum_apply, Pi.sub_apply,
        bracketForm_at_singleton, sub_zero]
      rw [Finset.sum_eq_single a]
      · funext z
        rw [Forms.ext_apply, if_pos (Finset.mem_singleton_self a), Finset.erase_singleton,
          Forms.shuffle_empty_right, one_smul, BorelSpace.lieForm, h1]
      · intro b _ hba
        funext z
        rw [Forms.ext_apply, if_neg (fun h => hba (Finset.mem_singleton.1 h))]
        rfl
      · exact fun h => (h (Finset.mem_filter.2
          ⟨Finset.mem_univ _, Finset.mem_univ _⟩)).elim
    rw [key]
    exact hlie
  rw [hyperDifferential_apply, h0, map_zero, smul_zero, zero_add, Finset.sum_singleton,
    Finset.erase_singleton, h0', map_zero, smul_zero, zero_add, hce, Finset.card_singleton,
    pow_one, neg_one_smul]

/-- Boundaries are cycles. -/
theorem boundaries_are_cycles : ∀ (n : ℕ) (P : PeriodicComplex n) (q t : ℤ) (ε : ZMod 2),
    P.hyperBoundaries q t ε ≤ P.hyperCycles q t ε :=
  fun _ P q t ε => P.hyperBoundaries_le_hyperCycles q t ε

/-- The structure sheaf, in even parity. -/
noncomputable def structureSheaf (n : ℕ) : PeriodicComplex n where
  carrier := functions n
  rep := functionRep n
  rational := isRationalRep_functionRep
  rep_smul h f m := functionRep_mul h f m
  sign := LinearMap.id
  sign_sign _ := rfl
  sign_rep _ _ := rfl
  differential := 0
  differential_differential _ := rfl
  sign_differential _ := by simp
  differential_rep _ _ := by simp

theorem structureSheaf_no_odd_degree (t : ℤ) :
    Subsingleton ((structureSheaf 1).Hypercohomology 1 t 0) :=
  no_odd_degree _ (fun m => Subtype.ext (funext fun p =>
    congrArg (fun r => evalAt r (m : functions 1))
      (inv_smul_eq_iff.2 (neg_one_smul_triple p).symm))) 1 t 0 odd_one

/-- A function that the torus scales by a character of non-zero `t`-degree, or of positive
`q`-degree, vanishes where the vector does not. -/
theorem evalAt_eq_zero_of_weight {q t : ℤ} (h : t ≠ 0 ∨ 0 < q) (m : functions 1) (p : FreeTriple 1)
    (key : ∀ σ : StrongGroup Unit 1 1, ((strongIncl Unit 1 1 σ)⁻¹ • p).v 0 = p.v 0 →
      evalAt ((strongIncl Unit 1 1 σ)⁻¹ • p) m =
        ((σ.2.2.1 : ℂ) ^ (-q) * (σ.2.2.2 : ℂ) ^ (-t)) * evalAt p m) :
    evalAt p m = 0 := by
  rcases eq_or_ne t 0 with rfl | ht
  · have hq : 0 < q := h.resolve_left fun h => h rfl
    obtain ⟨r, rfl⟩ : ∃ r : ℕ, q = (r : ℤ) + 1 := ⟨(q - 1).toNat, by omega⟩
    let γ : ℂ → FreeTriple 1 := fun l =>
      ⟨l ^ 2 • p.X, 0, p.v, fun i j hij => absurd hij (by simp [Subsingleton.elim i j]),
        fun _ _ _ => rfl⟩
    have hcont : ∀ f : functions 1, Continuous fun l => evalAt (γ l) f := by
      rintro ⟨f, hf⟩
      show Continuous fun l => f (γ l)
      induction hf using Algebra.adjoin_induction with
      | mem y hy =>
        rcases hy with ⟨⟨b, i, j⟩, rfl⟩ | ⟨i, rfl⟩
        · fin_cases b
          · show Continuous fun l : ℂ => l ^ 2 * p.X i j
            fun_prop
          · exact continuous_const
        · exact continuous_const
      | algebraMap r => exact continuous_const
      | add f g _ _ hf hg => exact hf.add hg
      | mul f g _ _ hf hg => exact hf.mul hg
    have heq : ∀ l : ℂ, l ≠ 0 → l ^ (r + 1) * evalAt (γ l) m = evalAt p m := fun l hl => by
      let u := Units.mk0 l hl
      let σ : StrongGroup Unit 1 1 := ((), fun _ _ => u⁻¹, u, 1)
      have hpt : (strongIncl Unit 1 1 σ)⁻¹ • p = γ l := by
        refine FreeTriple.ext ?_ ?_ ?_
        · show pairFactor (strongIncl Unit 1 1 σ)⁻¹ 0 •
            conj (matrixPart (strongIncl Unit 1 1 σ)⁻¹) p.pair 0 = l ^ 2 • p.X
          ext i j
          simp [pairFactor, conj, matrixPart, pair, strongIncl, Matrix.mul_apply, σ, u,
            Subsingleton.elim i 0, Subsingleton.elim j 0]
          exact Or.inl (by field_simp)
        · ext i j
          rw [Subsingleton.elim j i, (γ l).strictlyUpper le_rfl,
            ((strongIncl Unit 1 1 σ)⁻¹ • p).strictlyUpper le_rfl]
        · funext i
          rw [v_smul]
          simp [matrixPart, strongIncl, σ, u, γ,
            Subsingleton.elim i 0, hl]
      have := key σ (by rw [hpt])
      rw [hpt] at this
      rw [this]
      simp [σ, u]
      rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ hl]
      simp
    have hext := ((continuous_pow (r + 1)).mul (hcont m)).ext_on
      (dense_compl_singleton (0 : ℂ)) continuous_const fun l hl => heq l hl
    simpa using (congrFun hext 0).symm
  · let σ : StrongGroup Unit 1 1 := ((), fun _ _ => 1, 1, Units.mk0 2 two_ne_zero)
    have hpt : (strongIncl Unit 1 1 σ)⁻¹ • p = p := by
      refine FreeTriple.ext ?_ ?_ ?_
      · show pairFactor (strongIncl Unit 1 1 σ)⁻¹ 0 •
          conj (matrixPart (strongIncl Unit 1 1 σ)⁻¹) p.pair 0 = p.X
        ext i j
        simp [pairFactor, conj, matrixPart, pair, strongIncl, σ,
          Subsingleton.elim i 0, Subsingleton.elim j 0]
      · ext i j
        rw [Subsingleton.elim j i, p.strictlyUpper le_rfl,
          ((strongIncl Unit 1 1 σ)⁻¹ • p).strictlyUpper le_rfl]
      · funext i
        rw [v_smul]
        simp [matrixPart, strongIncl, σ, Subsingleton.elim i 0]
    have := key σ (by rw [hpt])
    rw [hpt] at this
    have hne : (2 : ℂ) ^ (-t) ≠ 1 := fun e => by
      have := congrArg norm e
      rw [norm_zpow, Complex.norm_ofNat, norm_one] at this
      exact ht (neg_eq_zero.1 ((zpow_eq_one_iff_right₀ zero_le_two (by norm_num)).1 this))
    by_contra hm0
    exact hne ((mul_eq_right₀ hm0).1 (by simpa [σ] using this.symm))

/-- The point `(x, v)` of the space of one point. -/
def point (x v : ℂ) : FreeTriple 1 :=
  ⟨fun _ _ => x, 0, fun _ => v, fun i j hij => absurd hij (by simp [Subsingleton.elim i j]),
    fun _ _ _ => rfl⟩

theorem point_eta (p : FreeTriple 1) : point (p.X 0 0) (p.v 0) = p := by
  refine FreeTriple.ext ?_ ?_ ?_
  · ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    rfl
  · ext i j
    exact (p.strictlyUpper (Subsingleton.elim j i).le).symm
  · funext i
    rw [Subsingleton.elim i 0]
    rfl

theorem continuous_evalAt_point (f : functions 1) (v : ℂ) :
    Continuous fun x => evalAt (point x v) f := by
  obtain ⟨f, hf⟩ := f
  show Continuous fun x => f (point x v)
  induction hf using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with ⟨⟨b, i, j⟩, rfl⟩ | ⟨i, rfl⟩
    · fin_cases b
      · exact continuous_id
      · exact continuous_const
    · exact continuous_const
  | algebraMap r => exact continuous_const
  | add f g _ _ hf hg => exact hf.add hg
  | mul f g _ _ hf hg => exact hf.mul hg

/-- An element `(b, λ, μ)` carries back `(x, v)` to `(λ ^ 2 x, (λ b)⁻¹ v)`. -/
theorem inv_strong_smul_point (b l u : ℂˣ) (p : FreeTriple 1) :
    (strongIncl Unit 1 1 ((), fun _ _ => b, l, u))⁻¹ • p =
      point ((l : ℂ) ^ 2 * p.X 0 0) (((l : ℂ) * b)⁻¹ * p.v 0) := by
  refine FreeTriple.ext ?_ ?_ ?_
  · ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    show pairFactor _ 0 * conj _ p.pair 0 0 0 = _
    simp [pairFactor, conj, pair, matrixPart, strongIncl, Matrix.mul_apply, point, inv_pow]
    field_simp
  · ext i j
    exact (((_ : EquivGroup Unit 1 1) • p).strictlyUpper (Subsingleton.elim j i).le)
  · funext i
    rw [Subsingleton.elim i 0, v_smul]
    simp [matrixPart, strongIncl, point]
    field_simp

/-- The chart of one point. -/
def chart₁ : ChartIndex 1 :=
  ⟨toLex fun _ => [], rfl⟩

instance : Subsingleton (ChartIndex 1) :=
  ⟨fun w w' => Subtype.ext <| by
    have h₁ : ofLex w.1 = fun _ => [] := w.2
    have h₂ : ofLex w'.1 = fun _ => [] := w'.2
    exact ofLex.injective (h₁.trans h₂.symm)⟩

theorem eq_singleton_chart₁ {J : Finset (ChartIndex 1)} (hJ : J ≠ ∅) : J = {chart₁} := by
  obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.2 hJ
  ext v
  rw [Subsingleton.elim v chart₁, Finset.mem_singleton]
  exact iff_of_true (Subsingleton.elim w chart₁ ▸ hw) rfl

theorem evalAt_chart₁ (p : FreeTriple 1) : evalAt p (chartFunction chart₁) = p.v 0 := by
  rw [evalAt_chartMinor, cornerMinors_succ, Matrix.det_fin_one, cornerMinors,
    Fin.prod_univ_zero, mul_one]
  simp [wordMatrix_apply, wordVec, chart₁]

set_option synthInstance.maxHeartbeats 100000 in
/-- What the degree of a cochain says of the numerator of its section on the chart. -/
theorem weight_equation {q t : ℤ} {ε : ZMod 2} {x : (structureSheaf 1).Cochain}
    (hx : x ∈ (structureSheaf 1).gradedCochains q t ε) (m₀ : (structureSheaf 1).carrier)
    (s : Submonoid.powers (coverFunction {chart₁})) (k : ℕ)
    (hk : chartFunction chart₁ ^ k = (s : functions 1))
    (hz : x {chart₁} ∅ = LocalizedModule.mk m₀ s) (σ : StrongGroup Unit 1 1) (p : FreeTriple 1)
    (hp : p.v 0 ≠ 0) :
    let p' := (strongIncl Unit 1 1 σ)⁻¹ • p
    p.v 0 ^ k * evalAt p' (m₀ : functions 1) =
      (σ.2.2.1 : ℂ) ^ (-q) * (σ.2.2.2 : ℂ) ^ (-t) *
        (p'.v 0 ^ k * evalAt p (m₀ : functions 1)) := by
  intro p'
  let P := structureSheaf 1
  let m : functions 1 := m₀
  have e := (hx {chart₁} ∅).2.2 σ
  rw [hz, monomialWeight, Finset.prod_empty, MonoidHom.one_apply, Units.val_one, one_smul,
    Finset.card_singleton, show ((1 : ℕ) : ℤ) - 1 - t = -t by simp] at e
  show p.v 0 ^ k * evalAt ((strongIncl Unit 1 1 σ)⁻¹ • p) m =
    (σ.2.2.1 : ℂ) ^ (-q) * (σ.2.2.2 : ℂ) ^ (-t) *
      (((strongIncl Unit 1 1 σ)⁻¹ • p).v 0 ^ k * evalAt p m)
  generalize strongIncl Unit 1 1 σ = g at e ⊢
  generalize (σ.2.2.1 : ℂ) ^ (-q) * (σ.2.2.2 : ℂ) ^ (-t) = a at e ⊢
  have e₁ : (s : functions 1) • P.toLocal {chart₁} (P.rep g m₀) =
      a • (functionRep 1 g (s : functions 1) • P.toLocal {chart₁} m₀) := by
    have e' : P.localAct {chart₁} g (LocalizedModule.mk m₀ s) = a • LocalizedModule.mk m₀ s := e
    have hcancel : (s : functions 1) • LocalizedModule.mk m₀ s = P.toLocal {chart₁} m₀ :=
      (LocalizedModule.smul'_mk _ _ _).trans (LocalizedModule.mk_cancel s m₀)
    rw [← P.smul_localAct_mk {chart₁} g m₀ s, e', smul_comm _ a, smul_comm _ a,
      smul_comm ((s : functions 1)), hcancel]
  have e₂ : P.toLocal {chart₁} ((s : functions 1) * functionRep 1 g m -
      a • (functionRep 1 g (s : functions 1) * m) : functions 1) = 0 := by
    refine ((P.toLocal {chart₁}).map_sub _ _).trans (sub_eq_zero.2 ?_)
    refine ((P.toLocal {chart₁}).map_smul (s : functions 1) _).trans (e₁.trans ?_)
    exact (congrArg (a • ·)
      ((P.toLocal {chart₁}).map_smul (functionRep 1 g (s : functions 1)) _).symm).trans
        ((P.toLocal {chart₁}).map_smul_of_tower a _).symm
  obtain ⟨j, hj⟩ := (toLocal_eq_zero_iff P {chart₁} _).1 e₂
  have hj' := congrArg (evalAt p) (show coverFunction {chart₁} ^ j * ((s : functions 1) *
    functionRep 1 g m - a • (functionRep 1 g (s : functions 1) * m)) = 0 from hj)
  rw [map_mul, map_sub, map_mul, map_smul, map_mul, evalAt_functionRep, evalAt_functionRep,
    ← hk, coverFunction, Finset.prod_singleton] at hj'
  simp only [map_pow, map_zero, evalAt_chart₁, smul_eq_mul] at hj'
  exact sub_eq_zero.1 ((mul_eq_zero.1 hj').resolve_left (pow_ne_zero _ hp))

/-- A numerator of degree `q^(-2 j)` over `v ^ k` is a multiple of `x ^ j v ^ k`. -/
theorem numerator_eq {j : ℕ} {m : functions 1} {k : ℕ}
    (h : ∀ (σ : StrongGroup Unit 1 1) (p : FreeTriple 1), p.v 0 ≠ 0 →
      p.v 0 ^ k * evalAt ((strongIncl Unit 1 1 σ)⁻¹ • p) m =
        (σ.2.2.1 : ℂ) ^ (2 * j : ℤ) *
          (((strongIncl Unit 1 1 σ)⁻¹ • p).v 0 ^ k * evalAt p m))
    (p : FreeTriple 1) (hp : p.v 0 ≠ 0) :
    evalAt p m = evalAt (point 1 1) m * p.X 0 0 ^ j * p.v 0 ^ k := by
  have hv : ∀ x v : ℂ, v ≠ 0 → evalAt (point x v) m = v ^ k * evalAt (point x 1) m := by
    intro x v hv
    have e := h ((), fun _ _ => Units.mk0 v hv, 1, 1) (point x v) hv
    rw [inv_strong_smul_point] at e
    simpa [point, hv] using e.symm
  have hl : ∀ l : ℂ, l ≠ 0 → evalAt (point (l ^ 2) 1) m = (l ^ 2) ^ j * evalAt (point 1 1) m := by
    intro l hl
    have e := h ((), fun _ _ => (Units.mk0 l hl)⁻¹, Units.mk0 l hl, 1) (point 1 1) one_ne_zero
    rw [inv_strong_smul_point] at e
    simpa [point, hl, pow_mul, zpow_mul, zpow_natCast] using e
  have hx : (fun x => evalAt (point x 1) m) = fun x => x ^ j * evalAt (point 1 1) m :=
    (continuous_evalAt_point m 1).ext_on (dense_compl_singleton (0 : ℂ))
      ((continuous_pow j).mul continuous_const) fun x hx0 => by
      obtain ⟨l, rfl⟩ : ∃ l : ℂ, l ^ 2 = x := IsAlgClosed.exists_pow_nat_eq x two_pos
      exact hl l fun e => hx0 (by simp [e])
  conv_lhs => rw [← point_eta p]
  rw [hv _ _ hp, show evalAt (point (p.X 0 0) 1) m = _ from congrFun hx _]
  ring

/-- The vector `x ^ j`. -/
noncomputable def powerVector (j : ℕ) : (structureSheaf 1).carrier :=
  ((entry 0 0 0 : functions 1) ^ j : functions 1)

/-- The cochain of `x ^ j`. -/
noncomputable def coordinatePower (j : ℕ) : (structureSheaf 1).Cochain := fun J _ =>
  if J = ∅ then 0 else (structureSheaf 1).toLocal J (powerVector j)

theorem coordinatePower_mem (j : ℕ) :
    coordinatePower j ∈ (structureSheaf 1).hyperCycles (-2 * (j : ℤ)) 0 0 := by
  let P := structureSheaf 1
  let m : P.carrier := powerVector j
  have hm : ∀ s, P.rep (strongIncl Unit 1 1 s) m = ((s.2.2.1 : ℂ) ^ (2 * j)) • m := fun s => by
    refine Subtype.ext (funext fun p => ?_)
    show evalAt ((strongIncl Unit 1 1 s)⁻¹ • p) ((entry 0 0 0 : functions 1) ^ j) =
      (s.2.2.1 : ℂ) ^ (2 * j) * evalAt p ((entry 0 0 0 : functions 1) ^ j)
    obtain ⟨⟨⟩, b, l, u⟩ := s
    obtain ⟨b', rfl⟩ : ∃ b' : ℂˣ, b = fun _ _ => b' :=
      ⟨b 0 0, funext fun i => funext fun r => by rw [Subsingleton.elim i 0, Subsingleton.elim r 0]⟩
    rw [inv_strong_smul_point, map_pow, map_pow,
      show evalAt (point ((l : ℂ) ^ 2 * p.X 0 0) (((l : ℂ) * b')⁻¹ * p.v 0)) (entry 0 0 0) =
        (l : ℂ) ^ 2 * p.X 0 0 from rfl,
      show evalAt p (entry 0 0 0) = p.X 0 0 from rfl, mul_pow, pow_mul]
  refine ⟨fun J T => ⟨fun hJ => if_pos hJ, ?_, fun s => ?_⟩, ?_⟩
  · obtain rfl : T = ∅ := T.eq_empty_of_forall_notMem fun a _ => isEmptyElim a
    by_cases hJ : J = ∅
    · simp [coordinatePower, hJ]
    · obtain rfl := eq_singleton_chart₁ hJ
      simp only [coordinatePower, hJ, if_false, Finset.card_singleton, Finset.card_empty,
        sign_exponent]
      exact sign_at_chart _ _ ((one_smul ℂ m).symm.trans (by rw [ZMod.val_zero, pow_zero]))
  · obtain rfl : T = ∅ := T.eq_empty_of_forall_notMem fun a _ => isEmptyElim a
    by_cases hJ : J = ∅
    · simp [coordinatePower, hJ]
    · obtain rfl := eq_singleton_chart₁ hJ
      simp only [coordinatePower, hJ, if_false]
      rw [localRep_toLocal, hm, LinearMap.map_smul_of_tower, monomialWeight, Finset.prod_empty,
        MonoidHom.one_apply, Units.val_one, one_smul, Finset.card_singleton]
      simp [neg_mul, ← zpow_natCast, m]
  · show (P.coverProjection * P.hyperDifferential) (coordinatePower j) = 0
    funext J T
    by_cases hJ : J = ∅
    · simp [coverProjection, hJ]
    · obtain rfl := eq_singleton_chart₁ hJ
      rw [differential_one_chart _ chart₁ T _ (if_pos rfl),
        show coordinatePower j {chart₁} T = _ from if_neg hJ, differential_at_chart,
        show P.differential m = 0 from rfl, map_zero, neg_zero]
      rfl

/-- **The structure sheaf of one point is `ℂ[x]`**: one dimension in each degree `q^(-2 j)`. -/
theorem structureSheaf_rank_one (j : ℕ) :
    Module.finrank ℂ ((structureSheaf 1).Hypercohomology (-2 * (j : ℤ)) 0 0) = 1 := by
  let P := structureSheaf 1
  let m : functions 1 := (entry 0 0 0 : functions 1) ^ j
  refine finrank_eq_one (Submodule.Quotient.mk ⟨coordinatePower j, coordinatePower_mem j⟩)
    (fun e => ?_) fun w => ?_
  · obtain ⟨y, hy, e'⟩ := (Submodule.Quotient.mk_eq_zero _).1 e
    have h : (P.coverProjection * P.hyperDifferential) y {chart₁} ∅ =
        coordinatePower j {chart₁} ∅ := congrFun (congrFun e' {chart₁}) ∅
    rw [differential_one_chart _ chart₁ ∅ y ((hy ∅ ∅).1 rfl),
      show P.localMap {chart₁} P.differential = 0 from map_zero _,
      LinearMap.zero_apply, neg_zero,
      show coordinatePower j {chart₁} ∅ = _ from if_neg (Finset.singleton_ne_empty _)] at h
    obtain ⟨k, hk⟩ := (toLocal_eq_zero_iff P {chart₁} m).1 h.symm
    have hk' := congrArg (evalAt (point 1 1))
      (show coverFunction {chart₁} ^ k * m = 0 from hk)
    rw [map_mul, map_pow, map_pow, coverFunction, Finset.prod_singleton, evalAt_chart₁,
      show evalAt (point 1 1) (entry 0 0 0) = (1 : ℂ) from rfl, map_zero,
      show (point 1 1).v 0 = 1 from rfl, one_pow, one_pow, one_mul] at hk'
    exact one_ne_zero hk'
  · obtain ⟨⟨x, hxg, hxd⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    suffices h : ∃ C : ℂ, x {chart₁} ∅ = C • P.toLocal {chart₁} m by
      obtain ⟨C, hC⟩ := h
      refine ⟨C, ?_⟩
      rw [← Submodule.Quotient.mk_smul]
      refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
      funext J T
      show C • coordinatePower j J T = x J T
      obtain rfl : T = ∅ := T.eq_empty_of_forall_notMem fun a _ => isEmptyElim a
      by_cases hJ : J = ∅
      · rw [coordinatePower, if_pos hJ, smul_zero, (hxg J ∅).1 hJ]
      · obtain rfl := eq_singleton_chart₁ hJ
        rw [coordinatePower, if_neg hJ, hC]
        rfl
    induction hz : x {chart₁} ∅ using LocalizedModule.induction_on with
    | h m₀ s =>
      obtain ⟨k, hk⟩ := s.2
      replace hk : chartFunction chart₁ ^ k = (s : functions 1) := by
        rw [← hk]; simp [coverFunction]
      have hnum := numerator_eq (j := j) (m := m₀) (k := k) fun σ p hp => by
        simpa using weight_equation hxg m₀ s k hk hz σ p hp
      refine ⟨evalAt (point 1 1) (m₀ : functions 1), ?_⟩
      refine Eq.trans ?_ ((P.toLocal {chart₁}).map_smul_of_tower _ _)
      show _ = LocalizedModule.mk _ 1
      rw [LocalizedModule.mk_eq]
      refine ⟨⟨coverFunction {chart₁}, Submonoid.mem_powers _⟩, ?_⟩
      simp only [Submonoid.smul_def, one_smul]
      let f : functions 1 := m₀
      show coverFunction {chart₁} * f = coverFunction {chart₁} *
        ((s : functions 1) * (evalAt (point 1 1) f • m))
      refine Subtype.ext (funext fun p => ?_)
      show evalAt p (coverFunction {chart₁} * f) =
        evalAt p (coverFunction {chart₁} * ((s : functions 1) * (evalAt (point 1 1) f • m)))
      rw [← hk, map_mul, map_mul, map_mul, map_pow, map_smul, map_pow, coverFunction,
        Finset.prod_singleton, evalAt_chart₁, show evalAt p (entry 0 0 0) = p.X 0 0 from rfl,
        smul_eq_mul]
      rcases eq_or_ne (p.v 0) 0 with hp | hp
      · simp [hp]
      · rw [hnum p hp]
        ring

/-- The coordinate of `X` is a class of degree `q^(-2)` on the space of one point. -/
theorem coordinate_class : Nontrivial ((structureSheaf 1).Hypercohomology (-2) 0 0) :=
  Module.nontrivial_of_finrank_eq_succ (R := ℂ) (n := 0) (by simpa using structureSheaf_rank_one 1)

/-- The structure sheaf of one point lives in degree `t = 0` and even parity, and in degrees `q` that
are even and not positive: `X` has degree `q^(-2)`. -/
theorem structureSheaf_degrees {q t : ℤ} {ε : ZMod 2}
    (h : t ≠ 0 ∨ ε = 1 ∨ Odd q ∨ 0 < q) :
    Subsingleton ((structureSheaf 1).Hypercohomology q t ε) := by
  by_cases hodd : Odd q
  · exact no_odd_degree _ (fun m => Subtype.ext (funext fun p =>
      congrArg (fun r => evalAt r (m : functions 1))
        (inv_smul_eq_iff.2 (neg_one_smul_triple p).symm))) q t ε hodd
  let P := structureSheaf 1
  let c := chart₁
  refine subsingleton_of_forall_eq 0 fun u => ?_
  obtain ⟨⟨x, hxg, -⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  suffices hx : x = 0 by subst hx; exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.zero_mem _)
  funext J T
  obtain rfl : T = ∅ := T.eq_empty_of_forall_notMem fun a _ => isEmptyElim a
  by_cases hJ : J = ∅
  · exact (hxg J ∅).1 hJ
  obtain rfl : J = {c} := by
    obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.2 hJ
    ext v
    rw [Subsingleton.elim v c, Finset.mem_singleton]
    exact iff_of_true (Subsingleton.elim w c ▸ hw) rfl
  obtain ⟨-, hε, hs⟩ := hxg {c} ∅
  show x {c} ∅ = 0
  rcases eq_or_ne ε 1 with rfl | hε1
  · have hid : P.localMap {c} P.sign (x {c} ∅) = x {c} ∅ := by
      induction x {c} ∅ using LocalizedModule.induction_on with
      | h m s => exact LocalizedModule.map_mk _ _ m s
    rw [hid, Finset.card_singleton, Finset.card_empty,
      show ((1 : ZMod 2).val + 1 + 1 + 0) = 3 from rfl] at hε
    have h2 : (2 : ℂ) • x {c} ∅ = 0 := by
      rw [two_smul]; nth_rw 1 [hε]; norm_num
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  induction hz : x {c} ∅ using LocalizedModule.induction_on with
  | h m₀ s =>
    let m : functions 1 := m₀
    obtain ⟨k, hk⟩ := s.2
    replace hk : chartFunction c ^ k = (s : functions 1) := by
      rw [← hk]; simp [coverFunction]
    have key : ∀ (σ : StrongGroup Unit 1 1) (p : FreeTriple 1), p.v 0 ≠ 0 →
        ((strongIncl Unit 1 1 σ)⁻¹ • p).v 0 = p.v 0 →
        evalAt ((strongIncl Unit 1 1 σ)⁻¹ • p) m =
          ((σ.2.2.1 : ℂ) ^ (-q) * (σ.2.2.2 : ℂ) ^ (-t)) * evalAt p m := by
      intro σ p hp hfix
      have e := weight_equation hxg m₀ s k hk hz σ p hp
      simp only [hfix] at e
      exact mul_left_cancel₀ (pow_ne_zero k hp) (e.trans (mul_left_comm _ _ _))
    have hqt : t ≠ 0 ∨ 0 < q :=
      h.imp_right fun h => (h.resolve_left hε1).resolve_left hodd
    have hm : ∀ p : FreeTriple 1, p.v 0 ≠ 0 → evalAt p m = 0 := fun p hp =>
      evalAt_eq_zero_of_weight hqt m p fun σ => key σ p hp
    rw [← LocalizedModule.zero_mk s, LocalizedModule.mk_eq]
    refine ⟨⟨coverFunction {c}, Submonoid.mem_powers _⟩, ?_⟩
    simp only [Submonoid.smul_def, smul_zero]
    show (coverFunction {c} * ((s : functions 1) * m) : functions 1) = 0
    refine Subtype.ext (funext fun p => ?_)
    show evalAt p (coverFunction {c} * ((s : functions 1) * m)) = 0
    rw [map_mul, map_mul]
    simp only [coverFunction, Finset.prod_singleton, c, evalAt_chart₁]
    by_cases hp : p.v 0 = 0
    · rw [hp, zero_mul]
    · rw [hm p hp, mul_zero, mul_zero]

/-! ### Two strands -/

/-- The chart of the word `[a]` over the empty one. -/
def chart₂ (a : Fin 2) : ChartIndex 2 :=
  ⟨toLex (Fin.cons [a] fun _ => []), ⟨((a, 0), ⟨fun _ => [], rfl⟩), rfl⟩⟩

/-- A triple in both charts. -/
def both : FreeTriple 2 :=
  ⟨!![0, 1; 0, 0], !![0, 1; 0, 0], ![0, 1],
    fun i j (h : j < i) => by fin_cases i <;> fin_cases j <;> simp_all,
    fun i j h => by fin_cases i <;> fin_cases j <;> simp_all⟩

theorem evalAt_chart₂ (a : Fin 2) : evalAt both (chartFunction (chart₂ a)) = 1 := by
  rw [evalAt_chartMinor, cornerMinors_succ, cornerMinors_succ, Matrix.det_fin_two,
    Matrix.det_fin_one, cornerMinors, Fin.prod_univ_zero]
  fin_cases a <;> simp [chart₂, both, wordMatrix_apply, wordVec, pair, Matrix.mulVec, dotProduct]

theorem toLocal_ne_zero (P : PeriodicComplex 2) (φ : P.carrier ≃ₗ[functions 2] functions 2)
    {J : Finset (ChartIndex 2)} (hJ : ∀ w ∈ J, evalAt both (chartFunction w) = 1)
    {m : P.carrier} (hm : evalAt both (φ m) ≠ 0) : P.toLocal J m ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := (toLocal_eq_zero_iff P J m).1 h
  have e := congrArg (evalAt both) (show coverFunction J ^ k * φ m = 0 by
    rw [← smul_eq_mul, ← map_smul, hk, map_zero])
  rw [map_mul, map_pow, map_zero, coverFunction, map_prod, Finset.prod_congr rfl hJ,
    Finset.prod_const_one, one_pow, one_mul] at e
  exact hm e

/-- The cochain with the value of `m` on each chart. -/
noncomputable def onEachChart (P : PeriodicComplex n) (m : P.carrier) : P.Cochain := fun J T =>
  if J.card = 1 ∧ T = ∅ then P.toLocal J m else 0

/-- An even vector fixed by the torus gives a cochain of degree zero. -/
theorem onEachChart_graded (P : PeriodicComplex n) {m : P.carrier} (hs : P.sign m = m)
    (ht : ∀ s, P.rep (strongIncl Unit n 1 s) m = m) :
    onEachChart P m ∈ P.gradedCochains 0 0 0 := fun J T => by
  by_cases h : J.card = 1 ∧ T = ∅
  · obtain ⟨hJ, rfl⟩ := h
    rw [onEachChart, if_pos ⟨hJ, rfl⟩]
    refine ⟨fun e => absurd hJ (by simp [e]), ?_, fun s => ?_⟩
    · rw [sign_at_chart P J (c := 1) (by rw [hs, one_smul]), hJ]
      simp
    · rw [localRep_toLocal, ht, monomialWeight, Finset.prod_empty, MonoidHom.one_apply,
        Units.val_one, one_smul, hJ]
      simp
  · rw [onEachChart, if_neg h]
    exact ⟨fun _ => rfl, by simp, fun s => by simp⟩

theorem onEachChart_pair (P : PeriodicComplex n) (m : P.carrier) {c c' : ChartIndex n}
    (h : c < c') : P.hyperDifferential (onEachChart P m) {c, c'} ∅ = 0 := by
  rw [restriction_component n P c c' m m _ h
      (if_neg fun e => by simp [Finset.card_pair h.ne] at e)
      (if_pos ⟨Finset.card_singleton _, rfl⟩) (if_pos ⟨Finset.card_singleton _, rfl⟩),
    sub_self, map_zero]

/-- With the action of a root on `m` given, the component of the differential at that root. -/
theorem onEachChart_root (P : PeriodicComplex n) {m m' : P.carrier} (c : ChartIndex n)
    (a : Root n 1) (hm : ∀ t : ℂ, P.rep (rootSubgroup a t) m = m + t • m') :
    P.hyperDifferential (onEachChart P m) {c} {a} = -P.toLocal {c} m' :=
  lie_component n P c a m m' _ hm (if_neg fun e => Finset.singleton_ne_empty a e.2)
    (if_neg fun e => by simp at e) (if_pos ⟨Finset.card_singleton _, rfl⟩)

/-- For `GL₂` the constant function is a class of degree zero: it agrees on the overlaps of the
charts and is killed by the radical. -/
theorem constant_class_two : Nontrivial ((structureSheaf 2).Hypercohomology 0 0 0) := by
  let P := structureSheaf 2
  let one : P.carrier := (1 : functions 2)
  have hone : ∀ h, P.rep h one = one := fun h => rfl
  have hroot : ∀ a b : Root 2 1, a = b := by decide
  have hx : onEachChart P one ∈ P.hyperCycles 0 0 0 := by
    refine ⟨onEachChart_graded P rfl fun s => hone _, ?_⟩
    show (P.coverProjection * P.hyperDifferential) (onEachChart P one) = 0
    funext J T
    by_cases hJ : J = ∅
    · simp [coverProjection, hJ]
    show (if J = ∅ then (0 : P.Cochain →ₗ[ℂ] _) else LinearMap.proj J)
      (P.hyperDifferential (onEachChart P one)) T = 0
    rw [if_neg hJ, LinearMap.proj_apply]
    have hd : ∀ z, P.localMap J P.differential z = 0 := fun z => by
      rw [show P.localMap J P.differential = 0 from map_zero _, LinearMap.zero_apply]
    by_cases h1 : J.card = 1
    · obtain ⟨c, rfl⟩ := Finset.card_eq_one.1 h1
      rcases T.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
      · rw [hyperDifferential_apply, hd, smul_zero, zero_add, ceMap_empty, smul_zero, add_zero,
          Finset.sum_singleton, Finset.erase_singleton,
          show onEachChart P one ∅ ∅ = 0 from if_neg fun e => by simp at e, map_zero, smul_zero]
      · obtain rfl : T = {a} := Finset.eq_singleton_iff_unique_mem.2 ⟨ha, fun b _ => hroot b a⟩
        rw [onEachChart_root P (m' := 0) c a fun t => by rw [hone, smul_zero, add_zero], map_zero,
          neg_zero]
    · by_cases h2 : J.card = 2 ∧ T = ∅
      · obtain ⟨h2, rfl⟩ := h2
        obtain ⟨c, c', hne, rfl⟩ := Finset.card_eq_two.1 h2
        rcases lt_or_gt_of_ne hne with h | h
        · exact onEachChart_pair P one h
        · rw [Finset.pair_comm]
          exact onEachChart_pair P one h
      · have hsum : ∀ i ∈ J, onEachChart P one (J.erase i) T = 0 := fun i hi =>
          if_neg fun e => h2 ⟨by
            have := Finset.card_erase_add_one hi
            omega, e.2⟩
        have hJ0 : onEachChart P one J = 0 := funext fun U => if_neg fun e => h1 e.1
        rw [hyperDifferential_apply, hd, smul_zero, zero_add, Finset.sum_eq_zero fun i hi => by
            rw [hsum i hi, map_zero, smul_zero], zero_add, hJ0, map_zero]
        simp
  refine ⟨⟨Submodule.Quotient.mk ⟨_, hx⟩, 0, fun e => ?_⟩⟩
  obtain ⟨y, hy, e'⟩ := (Submodule.Quotient.mk_eq_zero _).1 e
  have h : (if ({chart₂ 1} : Finset _) = ∅ then (0 : P.Cochain →ₗ[ℂ] _) else
      LinearMap.proj {chart₂ 1}) (P.hyperDifferential y) ∅ = P.toLocal {chart₂ 1} one :=
    ((congrFun (congrFun e' {chart₂ 1}) ∅).trans
      (show onEachChart P one {chart₂ 1} ∅ = _ from if_pos ⟨Finset.card_singleton _, rfl⟩))
  rw [if_neg (Finset.singleton_ne_empty _), LinearMap.proj_apply, hyperDifferential_apply,
    show P.localMap {chart₂ 1} P.differential = 0 from map_zero _, LinearMap.zero_apply, smul_zero,
    zero_add, ceMap_empty, smul_zero, add_zero, Finset.sum_singleton, Finset.erase_singleton,
    (hy ∅ ∅).1 rfl, map_zero, smul_zero] at h
  exact toLocal_ne_zero P (LinearEquiv.refl _ _) (fun w hw => by
    rw [Finset.mem_singleton.1 hw, evalAt_chart₂])
    (show evalAt both (1 : functions 2) ≠ 0 by rw [map_one]; exact one_ne_zero) h.symm

/-- For `GL₂` the constant on one chart alone is no cycle: sections have to agree on overlaps. -/
theorem one_chart_not_closed :
    (fun J T => if J = {chart₂ 1} ∧ T = ∅ then (structureSheaf 2).toLocal J (1 : functions 2) else 0)
      ∉ (structureSheaf 2).hyperCycles 0 0 0 := by
  intro hx
  let P := structureSheaf 2
  let x : P.Cochain :=
    fun J T => if J = {chart₂ 1} ∧ T = ∅ then P.toLocal J (1 : functions 2) else 0
  have hne : chart₂ 0 ≠ chart₂ 1 := fun e => by
    have := congrFun (congrArg ofLex (congrArg Subtype.val e)) 0
    simp [chart₂] at this
  have key : ∀ (c c' : ChartIndex 2) (m m' : functions 2), c < c' →
      evalAt both (chartFunction c) = 1 → evalAt both (chartFunction c') = 1 →
      x {c} ∅ = P.toLocal {c} m → x {c'} ∅ = P.toLocal {c'} m' →
      evalAt both (m' - m) ≠ 0 → False := fun c c' m m' hcc e1 e2 hc hc' hv => by
    have h : (if ({c, c'} : Finset _) = ∅ then (0 : P.Cochain →ₗ[ℂ] _) else
        LinearMap.proj {c, c'}) (P.hyperDifferential x) ∅ = 0 :=
      congrFun (congrFun (show (P.coverProjection * P.hyperDifferential) x = 0 from hx.2) {c, c'}) ∅
    rw [if_neg (Finset.insert_ne_empty _ _), LinearMap.proj_apply,
      restriction_component 2 P c c' m m' x hcc
        (if_neg fun e => by
          have := congrArg Finset.card e.1
          simp [Finset.card_pair hcc.ne] at this) hc hc'] at h
    refine toLocal_ne_zero P (LinearEquiv.refl _ _) (fun w hw => ?_) hv h
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact e1
    · rw [Finset.mem_singleton.1 hw]; exact e2
  have h0 : x {chart₂ 0} ∅ = P.toLocal {chart₂ 0} (0 : functions 2) :=
    (if_neg fun e => hne (Finset.singleton_injective e.1)).trans (map_zero _).symm
  have h1 : x {chart₂ 1} ∅ = P.toLocal {chart₂ 1} (1 : functions 2) := if_pos ⟨rfl, rfl⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact key _ _ _ _ h (evalAt_chart₂ 0) (evalAt_chart₂ 1) h0 h1 (by simp)
  · exact key _ _ _ _ h (evalAt_chart₂ 1) (evalAt_chart₂ 0) h1 h0 (by simp)

/-- The character `λ b₀₀`. -/
noncomputable def vectorCharacter : EquivGroup Unit 2 1 →* ℂ where
  toFun h := h.2.2.1 * (matrixPart h : Matrix (Fin 2) (Fin 2) ℂ) 0 0
  map_one' := by simp [matrixPart]
  map_mul' g h := by
    show _ * (matrixPart (g * h) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = _
    have e : (matrixPart (g * h) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
        (matrixPart g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 *
          (matrixPart h : Matrix (Fin 2) (Fin 2) ℂ) 0 0 :=
      mul_apply_self_of_blockTriangular (blockTriangular_matrixPart g)
        (blockTriangular_matrixPart h) 0
    rw [e]
    simp
    ring

theorem vectorCharacter_mem :
    (fun h => vectorCharacter h) ∈ equivGroupRing unitFunctions 2 1 :=
  Subalgebra.mul_mem _
    (Algebra.subset_adjoin (Or.inr (Set.mem_insert _ _)))
    (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(0, 0, 0), rfl⟩))))

/-- The functions on the triples twisted by that character. -/
noncomputable def twisted : PeriodicComplex 2 where
  carrier := functions 2
  rep :=
    { toFun := fun h => vectorCharacter h • functionRep 2 h
      map_one' := by simp
      map_mul' := fun g h => by simp [smul_smul, mul_comm] }
  rational f := smul_mem_regularMaps vectorCharacter_mem (isRationalRep_functionRep f)
  rep_smul h f m := by
    show vectorCharacter h • functionRep 2 h (f * m) =
      functionRep 2 h f * (vectorCharacter h • functionRep 2 h m)
    rw [functionRep_mul, mul_smul_comm]
  sign := LinearMap.id
  sign_sign _ := rfl
  sign_rep _ _ := rfl
  differential := 0
  differential_differential _ := rfl
  sign_differential _ := by simp
  differential_rep _ _ := by simp

/-- The invariants are those of `B` and not of its torus alone: twisted to have weight zero, the
coordinate `v₀` agrees on all charts and is no cycle, as the radical moves it. -/
theorem radical_not_closed :
    onEachChart twisted (vecEntry 0 : functions 2) ∈ twisted.gradedCochains 0 0 0 ∧
      onEachChart twisted (vecEntry 0 : functions 2) ∉ twisted.hyperCycles 0 0 0 := by
  refine ⟨onEachChart_graded twisted rfl fun s => ?_, fun hx => ?_⟩
  · refine Subtype.ext (funext fun p => ?_)
    show vectorCharacter (strongIncl Unit 2 1 s) * ((strongIncl Unit 2 1 s)⁻¹ • p).v 0 = p.v 0
    rw [← map_inv, v_smul]
    simp [vectorCharacter, strongIncl, matrixPart, Matrix.mulVec, dotProduct, -map_inv]
    field_simp
  · let a : Root 2 1 := ⟨0, 0, 1, Fin.zero_lt_one⟩
    let m : twisted.carrier := (vecEntry 0 : functions 2)
    let m' : twisted.carrier := (-vecEntry 1 : functions 2)
    have hm : ∀ t : ℂ, twisted.rep (rootSubgroup a t) m = m + t • m' := fun t => by
      refine Subtype.ext (funext fun p => ?_)
      show vectorCharacter (rootSubgroup a t) * ((rootSubgroup (G := Unit) a t)⁻¹ • p).v 0 =
        p.v 0 + t * -p.v 1
      rw [rootSubgroup_inv, v_smul]
      simp [vectorCharacter, rootSubgroup, matrixPart, a, Matrix.mulVec, dotProduct,
        Matrix.transvection]
    have h : (if ({chart₂ 1} : Finset _) = ∅ then (0 : twisted.Cochain →ₗ[ℂ] _) else
        LinearMap.proj {chart₂ 1})
          (twisted.hyperDifferential (onEachChart twisted m)) {a} = 0 :=
      congrFun (congrFun (show (twisted.coverProjection * twisted.hyperDifferential)
        (onEachChart twisted m) = 0 from hx.2) {chart₂ 1}) {a}
    rw [if_neg (Finset.singleton_ne_empty _), LinearMap.proj_apply] at h
    have e : twisted.toLocal {chart₂ 1} (-m') = 0 :=
      (map_neg _ _).trans ((onEachChart_root twisted (chart₂ 1) a hm).symm.trans h)
    refine toLocal_ne_zero twisted (LinearEquiv.refl _ _) (fun w hw => ?_) ?_ e
    · rw [Finset.mem_singleton.1 hw, evalAt_chart₂]
    · show evalAt both (- -vecEntry 1 : functions 2) ≠ 0
      rw [neg_neg]
      exact one_ne_zero

/-- The constant on one chart alone represents no class. -/
theorem one_chart_no_class :
    ¬∃ (z : (structureSheaf 2).Hypercohomology 0 0 0) (c : (structureSheaf 2).hyperCycles 0 0 0),
      Submodule.Quotient.mk c = z ∧ (c : (structureSheaf 2).Cochain) =
        fun J T => if J = {chart₂ 1} ∧ T = ∅ then (structureSheaf 2).toLocal J (1 : functions 2)
          else 0 :=
  fun ⟨_, c, _, hc⟩ => one_chart_not_closed (hc ▸ c.2)

/-- The coordinate `v₀`, twisted to have weight zero under the torus, represents no class, as it is
not invariant under the radical. -/
theorem radical_no_class :
    ¬∃ (z : twisted.Hypercohomology 0 0 0) (c : twisted.hyperCycles 0 0 0),
      Submodule.Quotient.mk c = z ∧ (c : twisted.Cochain) =
        fun J T => if J.card = 1 ∧ T = ∅ then twisted.toLocal J (vecEntry 0 : functions 2) else 0 :=
  fun ⟨_, c, _, hc⟩ => radical_not_closed.2
    (by rw [show onEachChart twisted (vecEntry 0 : functions 2) = c.1 from hc.symm]; exact c.2)

/-! ### The cover, the total complex and the derivatives -/

/-- The charts of the Čech cover cover the free locus and nothing outside it. -/
theorem cover_eq_stableLocus (n : ℕ) :
    ⋃ w : ChartIndex n, {p : FreeTriple n | evalAt p (chartFunction w) ≠ 0} = stableLocus n :=
  Set.ext fun p => Set.mem_iUnion.trans (mem_stableLocus_iff_exists_chart p).symm

/-- Each intersection of charts in the cover is an open set of the free locus, stable under the
group, so its sections are those of an affine open set of the quotient. -/
theorem intersection_in_stableLocus (J : Finset (ChartIndex n)) (hJ : J.Nonempty)
    (h : EquivGroup Unit n 1) (p : FreeTriple n) (hp : evalAt p (coverFunction J) ≠ 0) :
    p ∈ stableLocus n ∧ evalAt (h • p) (coverFunction J) ≠ 0 := by
  refine ⟨mem_stableLocus_of_evalAt_coverFunction hJ hp, ?_⟩
  rw [map_prod, Finset.prod_congr rfl fun w _ => evalAt_smul_chartMinor h p (ofLex w.1),
    Finset.prod_mul_distrib, ← map_prod]
  exact mul_ne_zero (left_ne_zero_of_mul_eq_one (coverWeight_mul_inv J h)) hp

/-- The total differential squares to zero. -/
theorem differential_squares_to_zero : ∀ (n : ℕ) (P : PeriodicComplex n) (x : P.Cochain),
    P.hyperDifferential (P.hyperDifferential x) = 0 :=
  fun _ P x => P.hyperDifferential_hyperDifferential x

/-- On the cochains of the cover the total differential stays in the cover, raises the degree in
`t` by one and changes the parity. -/
theorem differential_graded : ∀ (n : ℕ) (P : PeriodicComplex n) (q t : ℤ) (ε : ZMod 2),
    ∀ x ∈ P.gradedCochains q t ε,
      (P.coverProjection * P.hyperDifferential) x = P.hyperDifferential x ∧
        P.hyperDifferential x ∈ P.gradedCochains q (t + 1) (ε + 1) := fun _ P _ _ _ _ hx =>
  have e := coverProjection_hyperDifferential (eq_zero_of_mem_gradedCochains hx)
  ⟨e, e ▸ P.coverProjection_hyperDifferential_mem_gradedCochains hx⟩

/-- A class vanishes exactly if it is the total differential of a cochain of the cover of one
degree less: no intersection with the cycles is taken. -/
theorem class_eq_zero_iff : ∀ (n : ℕ) (P : PeriodicComplex n) (q t : ℤ) (ε : ZMod 2)
    (z : P.hyperCycles q t ε),
    (Submodule.Quotient.mk z : P.Hypercohomology q t ε) = 0 ↔
      ∃ y ∈ P.gradedCochains q (t - 1) (ε + 1), P.hyperDifferential y = z := fun n P q t ε z => by
  rw [Submodule.Quotient.mk_eq_zero]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, hy, e⟩
    exact ⟨y, hy, (coverProjection_hyperDifferential (eq_zero_of_mem_gradedCochains hy)).symm.trans e⟩
  · rintro ⟨y, hy, e⟩
    exact ⟨y, hy, (coverProjection_hyperDifferential (eq_zero_of_mem_gradedCochains hy)).trans e⟩

/-- On the sections over the charts the action of every root has a derivative, so the one used in
the Chevalley–Eilenberg differential is the derivative and no default value. -/
theorem root_derivative (P : PeriodicComplex n) (J : Finset (ChartIndex n)) (a : Root n 1)
    (y : P.Local J) (φ : Module.Dual ℂ (P.Local J)) :
    HasDerivAt (fun t => φ (P.localRep J (rootSubgroup a t) y))
      (φ ((trivialSpace n).lie (P.localRep J) a (fun _ => y) ())) 0 :=
  hasDerivAt_curveDeriv
    (BorelSpace.curve_mem (S := trivialSpace n) (P.isRationalRep_localRep J) a
      (const_mem_regularMaps y))
    (φ ∘ₗ LinearMap.proj ())

/-- A map that is an isomorphism of homology on the free locus gives an isomorphism, so the value
depends only on the restriction of the complex to the free locus. -/
theorem stableQuasiIso_invariant : ∀ (n : ℕ) (P Q : PeriodicComplex n) (f : P ⟶ Q),
    stableQuasiIsos n f → ∀ (q t : ℤ) (ε : ZMod 2),
      Nonempty (P.Hypercohomology q t ε ≃ₗ[ℂ] Q.Hypercohomology q t ε) :=
  fun _ _ _ _ hf q t ε => ⟨LinearEquiv.ofBijective _ (bijective_hypercohomologyMap hf q t ε)⟩

/-! ### The quotient by `B` and the projective lines of two points -/

/-- The free action of the radical: a class is represented by Čech cochains of sections fixed by
it, with no forms. -/
theorem classes_invariant : ∀ (n : ℕ) (P : PeriodicComplex n) (q t : ℤ) (ε : ZMod 2)
    (z : P.Hypercohomology q t ε), ∃ c : P.hyperCycles q t ε, Submodule.Quotient.mk c = z ∧
      (∀ J T, T ≠ ∅ → (c : P.Cochain) J T = 0) ∧
      ∀ J a s, P.localRep J (rootSubgroup a s) ((c : P.Cochain) J ∅) = (c : P.Cochain) J ∅ :=
  fun _ P _ _ _ z => StatementNotions.FreeHilbertTwo.exists_invariant_representative P z

/-- **The hypercohomology is that of the complex on the quotient by `B`**, whose sections over the
image of an intersection of charts are those over the intersection that `B` fixes. -/
theorem hypercohomology_quotient : ∀ (n : ℕ) (P : PeriodicComplex n) (q t : ℤ) (ε : ZMod 2),
    Nonempty (P.QuotientHypercohomology q t ε ≃ₗ[ℂ] P.Hypercohomology q t ε) :=
  fun _ _ _ _ _ => ⟨LinearEquiv.ofBijective _ bijective_ofQuotientHypercohomology⟩

open CategoryTheory in
/-- **The hypercohomology is that of the derived category**: its elements are the maps there from
the structure sheaf, with the function `1` in the same degree and of the same parity, naturally in
the complex. -/
theorem hypercohomology_derived : ∀ (n : ℕ) (q t : ℤ) (ε : ZMod 2),
    ∃ Φ : ∀ P : PeriodicComplex n, P.Hypercohomology q t ε ≃
        ((stableQuasiIsos n).Q.obj (twistedUnit n q t ε) ⟶ (stableQuasiIsos n).Q.obj P),
      ∀ {P P' : PeriodicComplex n} (f : P ⟶ P') c,
        Φ P' (hypercohomologyMap f q t ε c) = Φ P c ≫ (stableQuasiIsos n).Q.map f :=
  exists_hypercohomology_equiv

open CategoryTheory in
/-- **The hypercohomology is the right derived functor of the sections**: of the homology of the
families of sections over the charts that agree on the overlaps and that `B` fixes, naturally in
the complex. -/
theorem hypercohomology_rightDerived : ∀ (n : ℕ) (q t : ℤ) (ε : ZMod 2),
    ∃ Φ : ∀ P : PeriodicComplex n, P.Hypercohomology q t ε ≃ₗ[ℂ]
        (derivedSections n q t ε).obj ((stableQuasiIsos n).Q.obj P),
      ∀ {P P' : PeriodicComplex n} (f : P ⟶ P') c, Φ P' (hypercohomologyMap f q t ε c) =
        (derivedSections n q t ε).map ((stableQuasiIsos n).Q.map f) (Φ P c) :=
  fun _ => exists_hypercohomology_equiv_derivedSections

/-- A closed section on all triples of a degree and parity, fixed by the radical, is a class of
that degree, which restricts to it on every chart. -/
theorem global_section_class : ∀ (n : ℕ) (P : PeriodicComplex n) (q t : ℤ) (ε : ZMod 2)
    (m : P.carrier), (∀ a c, P.rep (rootSubgroup a c) m = m) →
    (∀ s : StrongGroup Unit n 1, P.rep (strongIncl Unit n 1 s) m =
      ((s.2.2.1 : ℂ) ^ (-q) * (s.2.2.2 : ℂ) ^ (-t)) • m) →
    P.sign m = (-1 : ℂ) ^ ε.val • m → P.differential m = 0 →
    ∃ c : P.hyperCycles q t ε, ∀ w, (c : P.Cochain) {w} ∅ = P.toLocal {w} m :=
  fun _ P _ _ _ _ hr ht hs hd =>
    StatementNotions.FreeHilbertTwo.exists_section_class P hr ht hs hd

open StatementNotions.FreeHilbertTwo in
/-- The sections of `O(m)` on the projective line, with coefficients in `ℂ[x₀, x₁]`: the exponent
of `w / u` gives the degree in `t`. -/
theorem lineBundle_sections : ∀ (m k : ℤ) (d : ℕ), 0 ≤ k → k ≤ m →
    Module.finrank ℂ ((lineBundle m).Hypercohomology (4 * k - 2 * m - 2 * (d : ℤ)) (2 * k) 0) =
      d + 1 :=
  fun _ _ d h h' => finrank_sections d h h'

open StatementNotions.FreeHilbertTwo in
/-- The first cohomology of `O(m)`: odd, one step up in `t`. -/
theorem lineBundle_first : ∀ (m k : ℤ) (d : ℕ), m < k → k < 0 →
    Module.finrank ℂ ((lineBundle m).Hypercohomology (4 * k - 2 * m - 2 * (d : ℤ)) (2 * k + 1) 1) =
      d + 1 :=
  fun _ _ d h h' => finrank_first d h h'

open StatementNotions.FreeHilbertTwo in
/-- The line bundle has no cohomology in other degrees. -/
theorem lineBundle_vanishes : ∀ (m q t : ℤ) (ε : ZMod 2),
    (¬∃ (k : ℤ) (d : ℕ), q = 4 * k - 2 * m - 2 * d ∧
      (ε = 0 ∧ t = 2 * k ∧ 0 ≤ k ∧ k ≤ m ∨ ε = 1 ∧ t = 2 * k + 1 ∧ m < k ∧ k < 0)) →
    Subsingleton ((lineBundle m).Hypercohomology q t ε) :=
  fun _ _ _ _ h => subsingleton_of_degree h

open StatementNotions.FreeHilbertTwo in
/-- `O(1)` has no section of degree zero: `v₀`, of that weight for the torus, is moved by the
radical, and the coordinates `u` and `w` have other degrees. -/
theorem lineBundle_no_sections : Subsingleton ((lineBundle 1).Hypercohomology 0 0 0) :=
  subsingleton_of_degree fun ⟨k, d, hq, h⟩ => by
    rcases h with ⟨-, ht, -⟩ | ⟨h, -⟩
    · omega
    · exact absurd h (by decide)

open StatementNotions.FreeHilbertTwo in
/-- `O(-2)` has a first cohomology class: one dimension, in odd parity, `t = -1`, `q = 0`. -/
theorem lineBundle_minus_two :
    Module.finrank ℂ ((lineBundle (-2)).Hypercohomology 0 (-1) 1) = 1 := by
  have h := lineBundle_first (-2) (-1) 0 (by omega) (by omega)
  simpa using h

open CategoryTheory StatementNotions.FreeHilbertTwo in
/-- The structure sheaf of two points is the line bundle of degree zero. -/
theorem structureSheaf_two_equiv (q t : ℤ) (ε : ZMod 2) :
    Nonempty ((structureSheaf 2).Hypercohomology q t ε ≃ₗ[ℂ]
      (lineBundle 0).Hypercohomology q t ε) := by
  let f : structureSheaf 2 ⟶ lineBundle 0 :=
    { linear := (LinearMap.id : functions 2 →ₗ[functions 2] functions 2)
      map_rep := fun h m => (lineBundle_zero_rep h m).symm
      map_sign := fun _ => rfl
      map_differential := fun _ => rfl }
  let g : lineBundle 0 ⟶ structureSheaf 2 :=
    { linear := (LinearMap.id : functions 2 →ₗ[functions 2] functions 2)
      map_rep := fun h m => lineBundle_zero_rep h m
      map_sign := fun _ => rfl
      map_differential := fun _ => rfl }
  exact ⟨LinearEquiv.ofLinearMap (hypercohomologyMap f q t ε) (hypercohomologyMap g q t ε)
    (by rw [← hypercohomologyMap_comp, show g ≫ f = 𝟙 _ from rfl, hypercohomologyMap_id])
    (by rw [← hypercohomologyMap_comp, show f ≫ g = 𝟙 _ from rfl, hypercohomologyMap_id])⟩

/-- **The structure sheaf of two points is `ℂ[x₀, x₁]`**: the fibres are projective lines. -/
theorem structureSheaf_two_rank (d : ℕ) :
    Module.finrank ℂ ((structureSheaf 2).Hypercohomology (-2 * (d : ℤ)) 0 0) = d + 1 := by
  obtain ⟨e⟩ := structureSheaf_two_equiv (-2 * (d : ℤ)) 0 0
  rw [e.finrank_eq]
  have h := lineBundle_sections 0 0 d le_rfl le_rfl
  rwa [show 4 * 0 - 2 * 0 - 2 * (d : ℤ) = -2 * (d : ℤ) by ring, mul_zero] at h

/-- It has no cohomology in other degrees. -/
theorem structureSheaf_two_vanishes {q t : ℤ} {ε : ZMod 2}
    (h : t ≠ 0 ∨ ε = 1 ∨ Odd q ∨ 0 < q) :
    Subsingleton ((structureSheaf 2).Hypercohomology q t ε) := by
  obtain ⟨e⟩ := structureSheaf_two_equiv q t ε
  have := lineBundle_vanishes 0 q t ε fun ⟨k, d, hq, hk⟩ => by
    rcases hk with ⟨rfl, ht, h0, h1⟩ | ⟨-, -, h0, h1⟩
    · rcases h with h | h | h | h
      · omega
      · exact absurd h (by decide)
      · obtain ⟨r, hr⟩ := h; omega
      · omega
    · omega
  exact e.toEquiv.subsingleton

open StatementNotions.FreeHilbertTwo in
/-- The inverse of the determinant of `λ b` times the translate of `v₁` is `v₁` twisted by
`(λ b₀₀)⁻¹`. -/
theorem top_weight (h : EquivGroup Unit 2 1) :
    functionRep 2 h (vecEntry 1) =
      (fibreCharacter h * LinearMap.det (tautologicalRep 2 h⁻¹)) • (vecEntry 1 : functions 2) := by
  have hb : ∀ g : EquivGroup Unit 2 1,
      (matrixPart g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := fun g =>
    blockTriangular_matrixPart g (by decide : (0 : Fin 2) < 1)
  have h0 : cornerEntry h * cornerEntry h⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have hl : (h.2.2.1 : ℂ) * (h⁻¹ : EquivGroup Unit 2 1).2.2.1 = 1 := h.2.2.1.mul_inv
  have hdet : LinearMap.det (tautologicalRep 2 h⁻¹) = ((h⁻¹ : EquivGroup Unit 2 1).2.2.1 : ℂ) ^ 2 *
      (cornerEntry h⁻¹ * (matrixPart h⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) 1 1) := by
    show LinearMap.det (((h⁻¹ : EquivGroup Unit 2 1).2.2.1 : ℂ) •
      Matrix.mulVecLin (matrixPart h⁻¹ : Matrix (Fin 2) (Fin 2) ℂ)) = _
    rw [LinearMap.det_smul, ← Matrix.toLin'_apply', LinearMap.det_toLin', Matrix.det_fin_two, hb,
      Module.finrank_fin_fun]
    simp [cornerEntry]
  refine Subtype.ext (funext fun p => ?_)
  show (h⁻¹ • p).v 1 = fibreCharacter h * LinearMap.det (tautologicalRep 2 h⁻¹) * p.v 1
  rw [v_smul, hdet]
  simp only [fibreCharacter, MonoidHom.coe_mk, OneHom.coe_mk, Pi.smul_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two, hb, zero_mul, zero_add, smul_eq_mul]
  linear_combination (-((h⁻¹ : EquivGroup Unit 2 1).2.2.1 : ℂ) *
      (matrixPart h⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) 1 1 * p.v 1) *
    ((h.2.2.1 : ℂ) * (h⁻¹ : EquivGroup Unit 2 1).2.2.1 * h0 + hl)

open scoped TensorProduct in
open CategoryTheory StatementNotions.FreeHilbertTwo in
/-- **The second exterior power of the dual tautological bundle has no cohomology on two
points**: on the lines it is `O(-1)`. -/
theorem top_exterior_vanishes : ∀ (q t : ℤ) (ε : ZMod 2),
    Subsingleton (((structureSheaf 2).tensorExteriorDual 2).Hypercohomology q t ε) := by
  intro q t ε
  let E := ⋀[ℂ]^2 (Module.Dual ℂ (Fin 2 → ℂ))
  obtain ⟨c⟩ : Nonempty (E ≃ₗ[ℂ] ℂ) := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by
    rw [FreeHilbertBundleSanity.exteriorDualRep_finrank, Module.finrank_self, Nat.choose_self])
  let v : functions 2 := vecEntry 1
  let L : functions 2 ⊗[ℂ] E →ₗ[functions 2] functions 2 :=
    TensorProduct.AlgebraTensorModule.lift (LinearMap.toSpanSingleton (functions 2) _
      (c.toLinearMap.smulRight v))
  have hL : ∀ g x, L (g ⊗ₜ x) = g * (c x • v) := fun g x => rfl
  have hd : ∀ z, (lineBundle (-1)).differential (L z) = 0 := fun z => rfl
  have hd' : ∀ z : functions 2 ⊗[ℂ] E, ((structureSheaf 2).tensorExteriorDual 2).differential z =
      0 := fun z => by
    show TensorProduct.AlgebraTensorModule.map (0 : functions 2 →ₗ[functions 2] functions 2)
      LinearMap.id z = 0
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul g x =>
      rw [TensorProduct.AlgebraTensorModule.map_tmul, LinearMap.zero_apply, TensorProduct.zero_tmul]
    | add a b ha hb => rw [map_add, ha, hb, add_zero]
  let f : (structureSheaf 2).tensorExteriorDual 2 ⟶ lineBundle (-1) :=
    { linear := L
      map_rep := fun h (z : functions 2 ⊗[ℂ] E) => by
        show L (TensorProduct.map (functionRep 2 h) (exteriorDualRep 2 2 h) z) =
          twistCharacter (-1) h • functionRep 2 h (L z)
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul g x =>
          rw [TensorProduct.map_tmul, hL, hL, functionRep_mul, map_smul, top_weight,
            FreeHilbertBundleSanity.exteriorDualRep_top, map_smul, twistCharacter_apply,
            zpow_neg_one]
          simp only [mul_smul_comm, smul_smul, smul_eq_mul, v]
          congr 1
          have := fibreCharacter_ne_zero h
          field_simp
        | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add, smul_add]
      map_sign := fun (z : functions 2 ⊗[ℂ] E) =>
        congrArg L (LinearMap.congr_fun (TensorProduct.AlgebraTensorModule.map_id (R := ℂ)
          (A := functions 2) (M := functions 2) (N := E)) z)
      map_differential := fun z => ((congrArg L (hd' z)).trans (map_zero L)).trans (hd z).symm }
  let g : functions 2 →ₗ[functions 2] functions 2 ⊗[ℂ] E :=
    LinearMap.toSpanSingleton _ _ ((1 : functions 2) ⊗ₜ[ℂ] c.symm 1)
  have hLg : ∀ a, L (g a) = v * a := fun a => by
    rw [LinearMap.toSpanSingleton_apply, map_smul, hL, LinearEquiv.apply_symm_apply, one_smul,
      one_mul, smul_eq_mul, mul_comm]
  have hgL : ∀ z, g (L z) = v • z := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a x =>
      have hx : c x • c.symm 1 = x := by
        rw [← map_smul, smul_eq_mul, mul_one, c.symm_apply_apply]
      rw [hL, LinearMap.toSpanSingleton_apply, mul_smul_comm, TensorProduct.smul_tmul',
        smul_eq_mul, mul_one, TensorProduct.smul_tmul, hx, TensorProduct.smul_tmul', smul_eq_mul,
        mul_comm]
    | add a b ha hb => rw [map_add, map_add, ha, hb, smul_add]
  have hf : stableQuasiIsos 2 f :=
    stableQuasiIsos_of_inverse _ f g v (fun p hp => by
        obtain ⟨w, hw⟩ := (mem_stableLocus_iff_exists_chart p).1 hp
        obtain ⟨a, rfl⟩ := eq_chart w
        rw [evalAt_chart] at hw
        exact (pow_ne_zero_iff two_ne_zero).1 (left_ne_zero_of_mul hw))
      (fun x => ((congrArg g (show (lineBundle (-1)).differential x = 0 from rfl)).trans
        (map_zero g)).trans (hd' (g x)).symm) hLg hgL
  have := lineBundle_vanishes (-1) q t ε fun ⟨k, d, _, hk⟩ => by
    rcases hk with ⟨-, -, h0, h1⟩ | ⟨-, -, h0, h1⟩ <;> omega
  exact (Equiv.ofBijective _ (bijective_hypercohomologyMap hf q t ε)).subsingleton

theorem triple_facts {a b c : ChartIndex n} (h : a < b) (h' : b < c) :
    (({a, b, c} : Finset (ChartIndex n)).erase a = {b, c} ∧
        ({a, b, c} : Finset (ChartIndex n)).filter (· < a) = ∅) ∧
      (({a, b, c} : Finset (ChartIndex n)).erase b = {a, c} ∧
        ({a, b, c} : Finset (ChartIndex n)).filter (· < b) = {a}) ∧
      ({a, b, c} : Finset (ChartIndex n)).erase c = {a, b} ∧
      ({a, b, c} : Finset (ChartIndex n)).filter (· < c) = {a, b} := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> ext v <;>
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty] <;> grind

/-- The Čech complex does not stop at two charts: on a triple intersection the parts of a cycle on
the three double ones cancel alternately, for a complex without differential. -/
theorem cycle_triple : ∀ (n : ℕ) (P : PeriodicComplex n) (q t : ℤ) (ε : ZMod 2)
    (x : P.hyperCycles q t ε) (c c' c'' : ChartIndex n), P.differential = 0 → c < c' → c' < c'' →
    P.restriction {c', c''} {c, c', c''} ((x : P.Cochain) {c', c''} ∅) -
        P.restriction {c, c''} {c, c', c''} ((x : P.Cochain) {c, c''} ∅) +
      P.restriction {c, c'} {c, c', c''} ((x : P.Cochain) {c, c'} ∅) = 0 := by
  intro n P q t ε x c c' c'' hP h h'
  have e : (P.coverProjection * P.hyperDifferential) (x : P.Cochain) {c, c', c''} ∅ = 0 :=
    congrFun (congrFun (LinearMap.mem_ker.1 x.2.2) _) _
  have hne : ({c, c', c''} : Finset (ChartIndex n)) ≠ ∅ := (Finset.insert_nonempty _ _).ne_empty
  replace e : P.hyperDifferential (x : P.Cochain) {c, c', c''} ∅ = 0 := by
    simpa [coverProjection, hne] using e
  have hd : P.localMap {c, c', c''} P.differential = 0 := by
    rw [hP]
    exact map_zero (LocalizedCech.localEnd (fun w : ChartIndex n => chartFunction w) P.toLocal _)
  have h'' := h.trans h'
  obtain ⟨e₁, e₂, e₃⟩ := triple_facts h h'
  rw [hyperDifferential_apply, hd, LinearMap.zero_apply, smul_zero, zero_add, ceMap_empty,
    smul_zero, add_zero, Finset.sum_insert (by simp [h.ne, h''.ne]),
    Finset.sum_pair h'.ne, e₁.1, e₁.2, e₂.1, e₂.2, e₃.1, e₃.2, Finset.card_empty,
    Finset.card_singleton, Finset.card_pair h.ne] at e
  simpa [sub_eq_add_neg, add_assoc] using e

end OblomkovRozansky.FreeHilbertCohomologySanity
