import Canon.NumberTheory.PAdicHodge.FieldOfNorms.CohenRing
import Canon.NumberTheory.PAdicHodge.FieldOfNorms.CohenRing.Sanity
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.FieldTheory.PerfectClosure
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

noncomputable section

namespace NT.Witnesses.NumberTheory.PAdicHodge.FieldOfNorms.CohenRing

section CohenRing

/-- `F_9 = GaloisField 3 2`. -/
abbrev F9 : Type := GaloisField 3 2

/-- An algebraic closure of `F_9`: a perfect field containing `F_9`. -/
abbrev Fbar : Type := AlgebraicClosure F9

/-- `W(E) → E`, `x ↦ x_0`. -/
abbrev algebraWittVectorSelf (E : Type*) [CommRing E] : Algebra (WittVector 3 E) E :=
  WittVector.constantCoeff.toAlgebra

attribute [local instance] algebraWittVectorSelf

/-- `W(F_3) → W(F_9)`. -/
instance algebraWittVectorF3F9 : Algebra (WittVector 3 (ZMod 3)) (WittVector 3 F9) :=
  (WittVector.map (algebraMap (ZMod 3) F9)).toAlgebra

/-- `W(F_3) → F_9`, `x ↦ x_0`. -/
instance algebraWittVectorF3F9' : Algebra (WittVector 3 (ZMod 3)) F9 :=
  ((algebraMap (ZMod 3) F9).comp WittVector.constantCoeff).toAlgebra

instance towerWittVectorF9 : IsScalarTower (WittVector 3 (ZMod 3)) (WittVector 3 F9) F9 :=
  IsScalarTower.of_algebraMap_eq fun x => (WittVector.map_coeff (algebraMap (ZMod 3) F9) x 0).symm

instance towerFieldF9 : IsScalarTower (WittVector 3 (ZMod 3)) (ZMod 3) F9 :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- The embedding `ι_K : A_K = W(F_3) → W(F̄)`. -/
def iotaK : WittVector 3 (ZMod 3) →+* WittVector 3 Fbar :=
  (WittVector.map (algebraMap F9 Fbar)).comp (WittVector.map (algebraMap (ZMod 3) F9))

/-- The embedding `ι : A_L = W(F_9) → W(F̄)`. -/
def iota : WittVector 3 F9 →+* WittVector 3 Fbar :=
  WittVector.map (algebraMap F9 Fbar)

/-- `A_L = W(F_9)` (the unramified quadratic extension `Z_9` of `A_K = W(F_3) = Z_3`), with
`ι = W(F_9 → F̄) : W(F_9) → W(F̄)` over `ι_K = W(F_3 → F̄)`, is a Cohen ring `A_L` of the
quadratic extension `E_L/E_K = F_9/F_3` with its embedding into `W(F̄)`.
Catalogue: nt-con-the-cohen-ring-a-l-for-a-finite-extension-l-k. -/
theorem isNormFieldCohenRing_galoisField :
    IsNormFieldCohenRing 3 (WittVector 3 (ZMod 3)) (ZMod 3) (WittVector 3 F9) F9 Fbar iotaK
      iota where
  isCohenRingLift := ⟨wittVector_isCohenRing' 3 (ZMod 3), wittVector_isCohenRing' 3 F9,
    inferInstance, inferInstance⟩
  comp_algebraMap := rfl
  constantCoeff_comp := RingHom.ext fun x => by
    simp only [RingHom.comp_apply, iota, WittVector.constantCoeff_apply, WittVector.map_coeff]
    rfl

end CohenRing

section Laurent

open PowerSeries

variable (p : ℕ) [hp : Fact p.Prime]

/-- Two ring maps out of `A⟦X⟧` that agree on constants and on `X`, with `X` sent to a
nilpotent element, agree. -/
theorem powerSeries_ringHom_ext_of_nilpotent {A S : Type*} [CommRing A] [CommRing S]
    {h₁ h₂ : A⟦X⟧ →+* S} (hC : h₁.comp C = h₂.comp C) (hX : h₁ X = h₂ X) {N : ℕ}
    (hN : h₁ X ^ N = 0) : h₁ = h₂ := by
  have hpol : h₁.comp (Polynomial.coeToPowerSeries.ringHom) =
      h₂.comp (Polynomial.coeToPowerSeries.ringHom) :=
    Polynomial.ringHom_ext (fun a => by simpa using congrArg (· a) hC) (by simpa using hX)
  ext1 f
  obtain ⟨g, hg⟩ : X ^ N ∣ f - (trunc N f : A⟦X⟧) := by
    refine (X_pow_dvd_iff).2 fun m hm => ?_
    rw [map_sub, Polynomial.coeff_coe, coeff_trunc, if_pos hm, sub_self]
  have hN' : h₂ X ^ N = 0 := hX ▸ hN
  have e : f = (trunc N f : A⟦X⟧) + X ^ N * g := by rw [← hg]; ring
  have h1 := congrArg (· (trunc N f)) hpol
  simp only [RingHom.comp_apply] at h1
  rw [e, map_add, map_add, map_mul, map_mul, map_pow, map_pow, hN, hN', zero_mul, zero_mul,
    add_zero, add_zero]
  exact h1

/-- Evaluation of `A⟦X⟧` at a nilpotent element. -/
noncomputable def evalNil {A S : Type*} [CommRing A] [CommRing S] (φ : A →+* S) (a : S)
    (ha : IsNilpotent a) : A⟦X⟧ →+* S :=
  letI : UniformSpace A := ⊥
  letI : UniformSpace S := ⊥
  eval₂Hom (φ := φ) continuous_of_discreteTopology ha.isTopologicallyNilpotent

theorem evalNil_C {A S : Type*} [CommRing A] [CommRing S] (φ : A →+* S) (a : S)
    (ha : IsNilpotent a) (c : A) : evalNil φ a ha (C c) = φ c := by
  let _ : UniformSpace A := ⊥
  let _ : UniformSpace S := ⊥
  exact (congrFun (coe_eval₂Hom (φ := φ) continuous_of_discreteTopology
    ha.isTopologicallyNilpotent) (C c)).trans (eval₂_C _ _ _)

theorem evalNil_X {A S : Type*} [CommRing A] [CommRing S] (φ : A →+* S) (a : S)
    (ha : IsNilpotent a) : evalNil φ a ha X = a := by
  let _ : UniformSpace A := ⊥
  let _ : UniformSpace S := ⊥
  exact (congrFun (coe_eval₂Hom (φ := φ) continuous_of_discreteTopology
    ha.isTopologicallyNilpotent) X).trans (eval₂_X _ _)

variable (k : Type*) [CommRing k]

/-- `k⟦X⟧ / (X^N)`. -/
abbrev Trunc (N : ℕ) : Type _ := k⟦X⟧ ⧸ Ideal.span {(X : k⟦X⟧) ^ N}

theorem coeff_eq_of_mk_eq {N m : ℕ} (hm : m < N) {a b : k⟦X⟧}
    (h : Ideal.Quotient.mk (Ideal.span {(X : k⟦X⟧) ^ N}) a = Ideal.Quotient.mk _ b) :
    coeff m a = coeff m b := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at h
  have := (X_pow_dvd_iff.1 h) m hm
  rwa [map_sub, sub_eq_zero] at this

theorem span_X_pow_le {M N : ℕ} (h : M ≤ N) :
    Ideal.span {(X : k⟦X⟧) ^ N} ≤ Ideal.span {(X : k⟦X⟧) ^ M} :=
  Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow X h)

/-- `X` is nilpotent in `W(k⟦X⟧/(X^N))` through its Teichmüller lift. -/
theorem isNilpotent_teichmuller_X (N : ℕ) :
    IsNilpotent (WittVector.teichmuller p (Ideal.Quotient.mk (Ideal.span {(X : k⟦X⟧) ^ N}) X)) :=
  ⟨N, by
    rw [← map_pow, ← map_pow, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _),
      WittVector.teichmuller_zero]⟩

/-- `W(k)⟦X⟧ → W(k⟦X⟧/(X^N))`, `X ↦ [X]`. -/
noncomputable def truncEval (N : ℕ) : (WittVector p k)⟦X⟧ →+* WittVector p (Trunc k N) :=
  evalNil (WittVector.map ((Ideal.Quotient.mk _).comp C)) _ (isNilpotent_teichmuller_X p k N)

theorem truncEval_C (N : ℕ) (c : WittVector p k) :
    truncEval p k N (C c) = WittVector.map ((Ideal.Quotient.mk _).comp C) c :=
  evalNil_C _ _ _ c

theorem truncEval_X (N : ℕ) :
    truncEval p k N X = WittVector.teichmuller p (Ideal.Quotient.mk _ X) :=
  evalNil_X _ _ _

theorem map_comp_witt {A B D : Type*} [CommRing A] [CommRing B] [CommRing D] (f : A →+* B)
    (g : B →+* D) : (WittVector.map g).comp (WittVector.map (p := p) f) =
      WittVector.map (g.comp f) :=
  RingHom.ext fun x => WittVector.ext fun n => by simp [WittVector.map_coeff]

/-- The evaluations are compatible with `k⟦X⟧/(X^N) → k⟦X⟧/(X^M)`. -/
theorem truncEval_compat {M N : ℕ} (h : M ≤ N) :
    (WittVector.map (Ideal.Quotient.factor (span_X_pow_le k h))).comp (truncEval p k N) =
      truncEval p k M := by
  refine powerSeries_ringHom_ext_of_nilpotent (RingHom.ext fun c => ?_) ?_
    (N := M) ?_
  · simp only [RingHom.comp_apply, truncEval_C, ← RingHom.comp_apply (WittVector.map _),
      map_comp_witt]
    rfl
  · rw [RingHom.comp_apply, truncEval_X, truncEval_X, WittVector.map_teichmuller]
    rfl
  · rw [RingHom.comp_apply, truncEval_X, WittVector.map_teichmuller, ← map_pow,
      Ideal.Quotient.factor_mk, ← map_pow,
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _),
      WittVector.teichmuller_zero]

/-- A representative in `k⟦X⟧` of a class in `k⟦X⟧/(X^N)`. -/
noncomputable def rep {N : ℕ} (q : Trunc k N) : k⟦X⟧ :=
  Function.surjInv Ideal.Quotient.mk_surjective q

theorem mk_rep {N : ℕ} (q : Trunc k N) : Ideal.Quotient.mk _ (rep k q) = q :=
  Function.surjInv_eq Ideal.Quotient.mk_surjective q

/-- The function underlying `W(k)⟦X⟧ → W(k⟦X⟧)`, `X ↦ [X]`. -/
noncomputable def limEvalFun (f : (WittVector p k)⟦X⟧) : WittVector p k⟦X⟧ :=
  WittVector.mk p fun n =>
    PowerSeries.mk fun m => coeff m (rep k ((truncEval p k (m + 1) f).coeff n))

theorem map_mk_limEvalFun (N : ℕ) (f : (WittVector p k)⟦X⟧) :
    WittVector.map (Ideal.Quotient.mk _) (limEvalFun p k f) = truncEval p k N f := by
  ext n
  rw [WittVector.map_coeff, ← mk_rep k ((truncEval p k N f).coeff n), Ideal.Quotient.eq,
    Ideal.mem_span_singleton, X_pow_dvd_iff]
  intro m hm
  rw [map_sub, sub_eq_zero, limEvalFun, WittVector.coeff_mk, coeff_mk]
  apply coeff_eq_of_mk_eq k (Nat.lt_succ_self m)
  rw [mk_rep, ← truncEval_compat p k (Nat.succ_le_of_lt hm), RingHom.comp_apply,
    WittVector.map_coeff]
  nth_rewrite 1 [← mk_rep k ((truncEval p k N f).coeff n)]
  exact Ideal.Quotient.factor_mk _ _

theorem ext_of_map_mk {x y : WittVector p k⟦X⟧}
    (h : ∀ N, WittVector.map (Ideal.Quotient.mk (Ideal.span {(X : k⟦X⟧) ^ N})) x =
      WittVector.map (Ideal.Quotient.mk _) y) : x = y := by
  ext n m
  have := congrArg (fun z => WittVector.coeff z n) (h (m + 1))
  simp only [WittVector.map_coeff] at this
  exact coeff_eq_of_mk_eq k (Nat.lt_succ_self m) this

/-- `W(k)⟦X⟧ → W(k⟦X⟧)`, `c ↦ W(C)(c)`, `X ↦ [X]`: the `X`-adic limit of the evaluations
`W(k)⟦X⟧ → W(k⟦X⟧/(X^N))` at the nilpotent `[X]`. -/
noncomputable def limEval : (WittVector p k)⟦X⟧ →+* WittVector p k⟦X⟧ where
  toFun := limEvalFun p k
  map_one' := ext_of_map_mk p k fun N => by rw [map_mk_limEvalFun, map_one, map_one]
  map_mul' f g := ext_of_map_mk p k fun N => by
    rw [map_mk_limEvalFun, map_mul, map_mul, map_mk_limEvalFun, map_mk_limEvalFun]
  map_zero' := ext_of_map_mk p k fun N => by rw [map_mk_limEvalFun, map_zero, map_zero]
  map_add' f g := ext_of_map_mk p k fun N => by
    rw [map_mk_limEvalFun, map_add, map_add, map_mk_limEvalFun, map_mk_limEvalFun]

theorem limEval_C (c : WittVector p k) : limEval p k (C c) = WittVector.map C c :=
  ext_of_map_mk p k fun N => by
    show WittVector.map _ (limEvalFun p k (C c)) = _
    rw [map_mk_limEvalFun, truncEval_C,
      ← RingHom.comp_apply (WittVector.map _), map_comp_witt]

theorem limEval_X : limEval p k X = WittVector.teichmuller p X :=
  ext_of_map_mk p k fun N => by
    show WittVector.map _ (limEvalFun p k X) = _
    rw [map_mk_limEvalFun, truncEval_X,
      WittVector.map_teichmuller]

/-- The maps `Â → A/I^n` of the `I`-adic completion are compatible. -/
theorem factorPow_comp_evalₐ {A : Type*} [CommRing A] (I : Ideal A) {m n : ℕ} (h : m ≤ n) :
    (Ideal.Quotient.factorPow I h).comp (AdicCompletion.evalₐ I n).toRingHom =
      (AdicCompletion.evalₐ I m).toRingHom := by
  ext x
  obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective I A x
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    AdicCompletion.evalₐ_mk]
  have := AdicCompletion.AdicCauchySequence.mk_eq_mk h s
  rw [Submodule.Quotient.eq] at this
  rw [Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk, Ideal.Quotient.eq]
  simpa using this

/-- The maps `Â → A/I^n → B/J^n` induced by `φ : A → B` with `φ(I) ⊆ J`. -/
noncomputable def adicQuot {A B : Type*} [CommRing A] [CommRing B] (I : Ideal A) (J : Ideal B)
    (φ : A →+* B) (hIJ : I.map φ ≤ J) (n : ℕ) : AdicCompletion I A →+* B ⧸ J ^ n :=
  (Ideal.quotientMap (J ^ n) φ (Ideal.le_comap_of_map_le
    (by rw [Ideal.map_pow]; exact Ideal.pow_right_mono hIJ n))).comp
      (AdicCompletion.evalₐ I n).toRingHom

theorem adicQuot_compat {A B : Type*} [CommRing A] [CommRing B] (I : Ideal A) (J : Ideal B)
    (φ : A →+* B) (hIJ : I.map φ ≤ J) {m n : ℕ} (h : m ≤ n) :
    (Ideal.Quotient.factorPow J h).comp (adicQuot I J φ hIJ n) = adicQuot I J φ hIJ m := by
  rw [adicQuot, adicQuot, ← factorPow_comp_evalₐ I h, ← RingHom.comp_assoc, ← RingHom.comp_assoc]
  congr 1
  ext x
  simp [Ideal.Quotient.factorPow]

/-- A ring map `A → B` extends to the `I`-adic completion of `A` when `B` is
`J`-adically complete and `I` maps into `J`. -/
noncomputable def adicExtend {A B : Type*} [CommRing A] [CommRing B] (I : Ideal A) (J : Ideal B)
    [IsAdicComplete J B] (φ : A →+* B) (hIJ : I.map φ ≤ J) : AdicCompletion I A →+* B :=
  IsAdicComplete.liftRingHom J (adicQuot I J φ hIJ) (adicQuot_compat I J φ hIJ)

theorem adicExtend_algebraMap {A B : Type*} [CommRing A] [CommRing B] (I : Ideal A)
    (J : Ideal B) [IsAdicComplete J B] (φ : A →+* B) (hIJ : I.map φ ≤ J) (x : A) :
    adicExtend I J φ hIJ (algebraMap A (AdicCompletion I A) x) = φ x := by
  refine congrFun (IsHausdorff.funext' J (f := fun y => adicExtend I J φ hIJ
    (algebraMap A (AdicCompletion I A) y)) (g := φ) fun n y => ?_) x
  rw [adicExtend, IsAdicComplete.mk_liftRingHom, adicQuot]
  simp [AdicCompletion.algebraMap_apply]

end Laurent

section Model

open PowerSeries

variable (p : ℕ) [hp : Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]

instance charPLaurentSeries : CharP (LaurentSeries k) p :=
  charP_of_injective_ringHom (HahnSeries.C_injective (Γ := ℤ) (R := k)) p

/-- The perfect field `L = k((X))^{perf}`, playing `O` (so `R = R(L/p) = L`). -/
abbrev PerfLaurent : Type _ := PerfectClosure (LaurentSeries k) p

instance factNotIsUnitPerfLaurent : Fact (¬IsUnit (p : PerfLaurent p k)) :=
  ⟨by rw [CharP.cast_eq_zero]; exact not_isUnit_zero⟩

/-- `k⟦X⟧ → k((X)) → L`. -/
noncomputable def powerSeriesToPerf : k⟦X⟧ →+* PerfLaurent p k :=
  (PerfectClosure.of (LaurentSeries k) p).comp (HahnSeries.ofPowerSeries ℤ k)

/-- `L → R = R(L/p)`, `x ↦ (x^{1/p^n} mod p)_n`. -/
noncomputable def perfToPreTilt : PerfLaurent p k →+* PreTilt (PerfLaurent p k) p :=
  Perfection.lift p (PerfLaurent p k) (ModP (PerfLaurent p k) p) (Ideal.Quotient.mk _)

/-- `k⟦X⟧ → R`, `X ↦ π := (X^{1/p^n})_n`. -/
noncomputable def powerSeriesToPreTilt : k⟦X⟧ →+* PreTilt (PerfLaurent p k) p :=
  (perfToPreTilt p k).comp (powerSeriesToPerf p k)

/-- The embedding `k → O/p` of the residue field. -/
noncomputable def residueMap : k →+* ModP (PerfLaurent p k) p :=
  (Ideal.Quotient.mk _).comp ((powerSeriesToPerf p k).comp C)

theorem residueFieldEmbedding_eq :
    PreTilt.residueFieldEmbedding p (residueMap p k) = (powerSeriesToPreTilt p k).comp C := by
  rw [PreTilt.residueFieldEmbedding]
  refine (Perfection.lift p k (ModP (PerfLaurent p k) p)).symm.injective ?_
  rw [Equiv.symm_apply_apply]
  ext c
  rfl

/-- The element `π = (X^{1/p^n})_n ∈ R`. -/
noncomputable def piR : PreTilt (PerfLaurent p k) p := powerSeriesToPreTilt p k X

theorem isUnit_piR : IsUnit (piR p k) := by
  refine IsUnit.map (perfToPreTilt p k) (isUnit_iff_ne_zero.2 ?_)
  rw [powerSeriesToPerf, RingHom.comp_apply, HahnSeries.ofPowerSeries_X]
  exact (map_ne_zero (PerfectClosure.of _ p)).2 (HahnSeries.single_ne_zero one_ne_zero)

/-- `W(k)⟦X⟧ → W(R)`, `X ↦ [π]`. -/
noncomputable def powerSeriesToWitt : (WittVector p k)⟦X⟧ →+* WittVector p
    (PreTilt (PerfLaurent p k) p) :=
  (WittVector.map (powerSeriesToPreTilt p k)).comp (limEval p k)

theorem isUnit_powerSeriesToWitt (y : Submonoid.powers (X : (WittVector p k)⟦X⟧)) :
    IsUnit (powerSeriesToWitt p k y) := by
  obtain ⟨n, hn⟩ := y.2
  rw [← hn, map_pow]
  refine IsUnit.pow n ?_
  rw [powerSeriesToWitt, RingHom.comp_apply, limEval_X, WittVector.map_teichmuller]
  exact (isUnit_piR p k).map (WittVector.teichmuller p)

/-- `W(k)((X)) → W(R)`, `X ↦ [π]` (a unit). -/
noncomputable def laurentToWitt : LaurentSeries (WittVector p k) →+* WittVector p
    (PreTilt (PerfLaurent p k) p) :=
  IsLocalization.lift (M := Submonoid.powers X) (isUnit_powerSeriesToWitt p k)

theorem laurentToWitt_ofPowerSeries (f : (WittVector p k)⟦X⟧) :
    laurentToWitt p k (HahnSeries.ofPowerSeries ℤ _ f) = powerSeriesToWitt p k f :=
  IsLocalization.lift_eq _ f

theorem map_span_p_le :
    (Ideal.span {(p : LaurentSeries (WittVector p k))}).map (laurentToWitt p k) ≤
      Ideal.span {(p : WittVector p (PreTilt (PerfLaurent p k) p))} := by
  rw [Ideal.map_span, Set.image_singleton, map_natCast]

/-- `j_{K∞}` on the completion, with values in `W(R)`. -/
noncomputable def completionToWitt : AdicCompletion (Ideal.span {(p : LaurentSeries
    (WittVector p k))}) (LaurentSeries (WittVector p k)) →+* WittVector p
      (PreTilt (PerfLaurent p k) p) :=
  adicExtend _ _ (laurentToWitt p k) (map_span_p_le p k)

theorem completionToWitt_ofPowerSeries (f : (WittVector p k)⟦X⟧) :
    completionToWitt p k (algebraMap _ _ (HahnSeries.ofPowerSeries ℤ _ f)) =
      powerSeriesToWitt p k f := by
  rw [completionToWitt, adicExtend_algebraMap, laurentToWitt_ofPowerSeries]

/-- The embedding `j : W(k)⟦X⟧{X⁻¹} → W(Frac R)`, `X ↦ [π]`, for `O = L = k((X))^{perf}`
(`R = L`, `π = (X^{1/p^n})_n`, `π̂ = [π]`). -/
noncomputable def laurentSeriesEmbedding :
    PreTilt.LaurentSeriesEmbedding p (residueMap p k) (piR p k)
      (WittVector.teichmuller p (piR p k)) where
  toRingHom := (WittVector.map (algebraMap _ _)).comp (completionToWitt p k)
  constantCoeff_lift := WittVector.teichmuller_coeff_zero p _
  map_C c := by
    rw [RingHom.comp_apply, ← HahnSeries.ofPowerSeries_C, completionToWitt_ofPowerSeries,
      residueFieldEmbedding_eq, powerSeriesToWitt, RingHom.comp_apply, limEval_C,
      ← RingHom.comp_apply (WittVector.map _), map_comp_witt, ← RingHom.comp_apply,
      map_comp_witt, RingHom.comp_assoc]
  map_X := by
    rw [RingHom.comp_apply, ← HahnSeries.ofPowerSeries_X, completionToWitt_ofPowerSeries,
      powerSeriesToWitt, RingHom.comp_apply, limEval_X, WittVector.map_teichmuller]
    rfl
  mem_range F := ⟨_, rfl⟩

end Model

/-- `j_{K∞}` for `p = 3`, `k = F_3`, `O = F_3((X))^{perf}`: the embedding
`W(F_3)⟦X⟧{X⁻¹} → W(Frac R)`, `X ↦ [π]`, `π = (X^{1/3^n})_n ∈ R = R(O/3)`.
Catalogue: nt-con-the-embedding-j-k-of-a-completed-laurent-series-ring-into-w. -/
noncomputable def laurentSeriesEmbedding_three :
    PreTilt.LaurentSeriesEmbedding 3 (residueMap 3 (ZMod 3)) (piR 3 (ZMod 3))
      (WittVector.teichmuller 3 (piR 3 (ZMod 3))) :=
  laurentSeriesEmbedding 3 (ZMod 3)

section Admissible

open Polynomial

variable (p : ℕ) [hp : Fact p.Prime]

/-- The `p`-power roots of unity of `ℚ̄_p`. -/
def muPPow : Set (PadicAlgCl p) := {x | ∃ n : ℕ, x ^ p ^ n = 1}

/-- The cyclotomic tower `K∞ = ℚ_p(μ_{p^∞}) ⊆ ℚ̄_p`. -/
noncomputable def cyclotomicTower : IntermediateField ℚ_[p] (PadicAlgCl p) :=
  IntermediateField.adjoin ℚ_[p] (muPPow p)

theorem exists_isPrimitiveRoot (n : ℕ) : ∃ ζ : PadicAlgCl p, IsPrimitiveRoot ζ (p ^ n) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _
    (degree_cyclotomic_pos (p ^ n) (PadicAlgCl p) (NeZero.pos _)).ne'
  exact ⟨z, (isRoot_cyclotomic_iff).1 hz⟩

theorem norm_eq_one_of_pow (ζ : PadicAlgCl p) {m : ℕ} (hm : m ≠ 0) (h : ζ ^ m = 1) :
    ‖ζ‖ = 1 := by
  have := congrArg norm h
  rw [norm_pow, norm_one] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm).1 this

theorem norm_one_sub_pow_le (ζ : PadicAlgCl p) (hζ : ‖ζ‖ = 1) (a : ℕ) :
    ‖1 - ζ ^ a‖ ≤ ‖1 - ζ‖ := by
  rw [← mul_neg_geom_sum, norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
    fun i _ => by rw [norm_pow, hζ, one_pow]

theorem norm_one_sub_pow_totient {ζ : PadicAlgCl p} (n : ℕ)
    (hζ : IsPrimitiveRoot ζ (p ^ (n + 1))) :
    ‖1 - ζ‖ ^ (p ^ (n + 1)).totient = (p : ℝ)⁻¹ := by
  have hpn : p ^ (n + 1) ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  have hnorm : ∀ μ ∈ primitiveRoots (p ^ (n + 1)) (PadicAlgCl p), ‖1 - μ‖ = ‖1 - ζ‖ := by
    intro μ hμ
    rw [mem_primitiveRoots (Nat.pos_of_ne_zero hpn)] at hμ
    obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one hμ.pow_eq_one
    obtain ⟨j, -, hj⟩ := hμ.eq_pow_of_pow_eq_one hζ.pow_eq_one
    refine le_antisymm ?_ ?_
    · rw [← hi]; exact norm_one_sub_pow_le p ζ (norm_eq_one_of_pow p ζ hpn hζ.pow_eq_one) i
    · rw [← hj]; exact norm_one_sub_pow_le p μ (norm_eq_one_of_pow p μ hpn hμ.pow_eq_one) j
  have hprod := congrArg (eval 1) (cyclotomic_eq_prod_X_sub_primitiveRoots hζ)
  rw [eval_one_cyclotomic_prime_pow, eval_prod] at hprod
  simp only [eval_sub, eval_X, eval_C] at hprod
  have := congrArg norm hprod
  rw [norm_prod, Finset.prod_congr rfl hnorm, Finset.prod_const, hζ.card_primitiveRoots] at this
  rw [← this, ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), PadicAlgCl.norm_extends,
    Padic.norm_p]

theorem cyclotomicTower_infinitelyRamified (r : ℝ) (hr : r < 1) :
    ∃ x ∈ cyclotomicTower p, r < ‖x‖ ∧ ‖x‖ < 1 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hpinv : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (by linarith)
  have hpinv1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  obtain ⟨m, hm⟩ : ∃ m : ℕ, max r 0 ^ m < (p : ℝ)⁻¹ :=
    exists_pow_lt_of_lt_one hpinv (max_lt hr zero_lt_one)
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot p (m + 1)
  have hN := norm_one_sub_pow_totient p m hζ
  have htot : m ≤ (p ^ (m + 1)).totient := by
    rw [Nat.totient_prime_pow_succ hp.out]
    calc m ≤ p ^ m := (Nat.lt_pow_self hp.out.one_lt).le
      _ ≤ p ^ m * (p - 1) := Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hp.out.one_lt)
  have htot0 : (p ^ (m + 1)).totient ≠ 0 := (Nat.totient_pos.2 (pow_pos hp.out.pos _)).ne'
  refine ⟨1 - ζ, sub_mem (one_mem _) (IntermediateField.subset_adjoin _ _ ⟨m + 1,
    hζ.pow_eq_one⟩), ?_, ?_⟩
  · refine lt_of_le_of_lt (le_max_left r 0) (lt_of_not_ge fun h => ?_)
    have := pow_le_pow_left₀ (norm_nonneg _) h (p ^ (m + 1)).totient
    rw [hN] at this
    exact absurd (this.trans (pow_le_pow_of_le_one (le_max_right _ _)
      (max_le hr.le zero_le_one) htot)) (not_le.2 hm)
  · refine lt_of_not_ge fun h => ?_
    have := one_le_pow₀ (n := (p ^ (m + 1)).totient) h
    rw [hN] at this
    exact absurd hpinv1 (not_lt.2 this)

theorem muPPow_map (σ : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p) : σ '' muPPow p ⊆ muPPow p := by
  rintro _ ⟨x, ⟨n, hn⟩, rfl⟩
  exact ⟨n, by rw [← map_pow, hn, map_one]⟩

instance normal_cyclotomicTower : Normal ℚ_[p] (cyclotomicTower p) := by
  refine (IntermediateField.normal_iff_forall_map_le (L := PadicAlgCl p)).2 fun σ => ?_
  rw [cyclotomicTower, IntermediateField.adjoin_map]
  exact IntermediateField.adjoin.mono _ _ _ (muPPow_map p σ)

/-- The Galois closure `K∞'` of `K∞/ℚ_p` (which is `K∞`). -/
abbrev galClosure : IntermediateField ℚ_[p] (PadicAlgCl p) :=
  IntermediateField.normalClosure ℚ_[p] (cyclotomicTower p) (PadicAlgCl p)

theorem galClosure_eq : galClosure p = cyclotomicTower p :=
  IntermediateField.normalClosure_of_normal (cyclotomicTower p)

theorem muPPow_subset_galClosure : muPPow p ⊆ galClosure p := by
  rw [galClosure_eq]
  exact IntermediateField.subset_adjoin _ _

instance hasEnoughRootsOfUnity_galClosure (i : ℕ) :
    HasEnoughRootsOfUnity (galClosure p) (p ^ i) where
  prim := by
    obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot p i
    refine ⟨⟨ζ, muPPow_subset_galClosure p ⟨i, hζ.pow_eq_one⟩⟩, ?_⟩
    exact (IsPrimitiveRoot.coe_submonoidClass_iff (M := PadicAlgCl p)).1 hζ
  cyc := rootsOfUnity.isCyclic _ _

/-- `ℤ_p^× → GL_1(ℤ_p)`. -/
noncomputable def unitsToGL : ℤ_[p]ˣ →* Matrix.GeneralLinearGroup (Fin 1) ℤ_[p] :=
  Units.map (Matrix.scalar (Fin 1) : ℤ_[p] →+* Matrix (Fin 1) (Fin 1) ℤ_[p]).toMonoidHom

/-- The cyclotomic character `Gal(K∞'/ℚ_p) → ℤ_p^× = GL_1(ℤ_p)`. -/
noncomputable def cycloGL : (galClosure p ≃ₐ[ℚ_[p]] galClosure p) →*
    Matrix.GeneralLinearGroup (Fin 1) ℤ_[p] :=
  (unitsToGL p).comp ((cyclotomicCharacter (galClosure p) p).comp
    (MulSemiringAction.toRingAut _ (galClosure p)))

theorem continuous_cycloGL : Continuous (cycloGL p) := by
  rw [cycloGL, MonoidHom.coe_comp]
  refine Continuous.comp ?_ (cyclotomicCharacter.continuous p ℚ_[p] (galClosure p))
  refine Continuous.units_map _ ?_
  have : Continuous (fun a : ℤ_[p] => Matrix.diagonal (fun _ : Fin 1 => a)) :=
    (continuous_pi fun _ => continuous_id).matrix_diagonal
  exact this.congr fun a => by simp [Matrix.scalar_apply]

theorem injective_cycloGL : Function.Injective (cycloGL p) := by
  refine (injective_iff_map_eq_one (cycloGL p)).2 fun σ hσ => ?_
  have h1 : cyclotomicCharacter (galClosure p) p (MulSemiringAction.toRingAut _ _ σ) = 1 := by
    refine Units.map_injective (f := (Matrix.scalar (Fin 1) :
      ℤ_[p] →+* Matrix (Fin 1) (Fin 1) ℤ_[p]).toMonoidHom) (fun a b h => ?_) ?_
    · simpa using congrFun (congrFun h 0) 0
    · rw [map_one]; exact hσ
  have hroot : ∀ (y : galClosure p) (n : ℕ), y ^ p ^ n = 1 → σ y = y := by
    intro y n hy
    have := cyclotomicCharacter.spec p (MulSemiringAction.toRingAut _ _ σ) y hy
    rw [h1, Units.val_one, map_one, ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod 1 hy,
      pow_one] at this
    exact this
  ext ⟨x, hx⟩
  have hx' : x ∈ cyclotomicTower p := galClosure_eq p ▸ hx
  have hle : cyclotomicTower p ≤ galClosure p := IntermediateField.le_normalClosure _
  change ((σ ⟨x, hx⟩ : galClosure p) : PadicAlgCl p) = x
  refine congrArg Subtype.val (IntermediateField.adjoin_induction (F := ℚ_[p])
    (s := muPPow p) (p := fun y hy => σ ⟨y, hle hy⟩ = ⟨y, hle hy⟩) ?_ ?_ ?_ ?_ ?_ hx')
  · rintro y ⟨n, hn⟩
    exact hroot _ n (Subtype.ext (by simpa using hn))
  · intro c
    exact σ.commutes c
  · intro a b ha hb iha ihb
    exact (map_add σ ⟨a, hle ha⟩ ⟨b, hle hb⟩).trans (by rw [iha, ihb])
  · intro a ha iha
    exact (map_inv₀ σ ⟨a, hle ha⟩).trans (by rw [iha])
  · intro a b ha hb iha ihb
    exact (map_mul σ ⟨a, hle ha⟩ ⟨b, hle hb⟩).trans (by rw [iha, ihb])

/-- `K∞ = ℚ_p(μ_{p^∞}) ⊆ ℚ̄_p` is admissible for the theory of norm fields. -/
theorem cyclotomicTower_isNormFieldAdmissible :
    (cyclotomicTower p).IsNormFieldAdmissible p where
  infinitelyRamified := cyclotomicTower_infinitelyRamified p
  isPAdicLie := ⟨1, cycloGL p, continuous_cycloGL p, injective_cycloGL p⟩

/-- `K∞ = ℚ_3(μ_{3^∞}) ⊆ ℚ̄_3` is admissible for the theory of norm fields: the relevant Galois
group is embedded in `GL_1(ℤ_3) = ℤ_3^×` by the cyclotomic character (the source's example
`K(μ_{p^∞})`), and the statement is the case `p = 3` of `cyclotomicTower_isNormFieldAdmissible`.
Catalogue: nt-def-extensions-admissible-for-the-theory-of-norm-fields. -/
theorem cyclotomicTower_three_isNormFieldAdmissible :
    (cyclotomicTower 3).IsNormFieldAdmissible 3 :=
  cyclotomicTower_isNormFieldAdmissible 3

end Admissible

end NT.Witnesses.NumberTheory.PAdicHodge.FieldOfNorms.CohenRing

end
