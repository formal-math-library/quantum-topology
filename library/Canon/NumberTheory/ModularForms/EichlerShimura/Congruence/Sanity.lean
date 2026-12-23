import Canon.NumberTheory.ModularForms.EichlerShimura.LAdic
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.RingHoms

open CategoryTheory Limits Matrix ModularTower
open scoped TensorProduct MatrixGroups

noncomputable section

local notation "𝔸f" => IsDedekindDomain.FiniteAdeleRing ℤ ℚ
local notation "Ẑ" => IsDedekindDomain.FiniteAdeleRing.integralAdeles ℤ ℚ

namespace EichlerShimuraCongruenceSanity

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ}

open IsDedekindDomain Rat.HeightOneSpectrum

local instance (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩

theorem mem_integralAdeles {a : 𝔸f} :
    a ∈ Ẑ ↔ ∀ v : HeightOneSpectrum ℤ, a v ∈ v.adicCompletionIntegers ℚ := by
  simp [FiniteAdeleRing.integralAdeles, Subring.mem_iInf]
  rfl

/-- Reduction `O_v → ℤ_p → ℤ/p^e`, `e = v_p(n)`. -/
def redAt (n : ℕ) (v : HeightOneSpectrum ℤ) :
    v.adicCompletionIntegers ℚ →+*
      ZMod ((primesEquiv v : ℕ) ^ n.factorization (primesEquiv v)) :=
  (PadicInt.toZModPow _).comp
    (RingHomClass.toRingHom (adicCompletionIntegers.padicIntEquiv v))

/-- Evaluation `Ẑ → O_v`. -/
def evalInt (v : HeightOneSpectrum ℤ) : Ẑ →+* v.adicCompletionIntegers ℚ where
  toFun a := ⟨a.1 v, mem_integralAdeles.1 a.2 v⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The finitely many places dividing `n`. -/
abbrev places (n : ℕ) : Type := {v : HeightOneSpectrum ℤ // (primesEquiv v : ℕ) ∣ n}

theorem finite_places {n : ℕ} (hn : n ≠ 0) : Finite (places n) :=
  Finite.of_injective (β := {d // d ∈ n.divisors})
    (fun v => ⟨primesEquiv v.1, Nat.mem_divisors.2 ⟨v.2, hn⟩⟩) fun v w h => by
      have := congrArg Subtype.val h
      exact Subtype.ext (primesEquiv.injective (Subtype.ext this))

/-- Reduction `Ẑ → ∏_{p ∣ n} ℤ/p^{v_p(n)}`. -/
def red (n : ℕ) : Ẑ →+* ∀ v : places n,
    ZMod ((primesEquiv v.1 : ℕ) ^ n.factorization (primesEquiv v.1)) :=
  RingHom.pi fun v => (redAt n v.1).comp (evalInt v.1)

theorem norm_div_le_one {p : ℕ} [Fact p.Prime] {e m : ℕ} (hm : p.Coprime m) (w : ℤ_[p]) :
    ‖((p : ℤ_[p]) ^ e * w : ℤ_[p]) * (((p ^ e * m : ℕ) : ℚ) : ℚ_[p])⁻¹‖ ≤ 1 := by
  have hm1 : ‖(m : ℚ_[p])‖ = 1 := (Padic.norm_natCast_eq_one_iff).2 hm
  have hm0 : (m : ℚ_[p]) ≠ 0 := fun h => by simp [h] at hm1
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have : ((p : ℤ_[p]) ^ e * w : ℤ_[p]) * (((p ^ e * m : ℕ) : ℚ) : ℚ_[p])⁻¹ =
      (w : ℚ_[p]) * (m : ℚ_[p])⁻¹ := by
    push_cast
    field_simp
  rw [this, norm_mul, norm_inv, hm1, inv_one, mul_one]
  exact PadicInt.norm_le_one w

theorem mem_span_of_red_eq_zero {n : ℕ} (hn : n ≠ 0) {a : Ẑ} (ha : red n a = 0) :
    a ∈ Ideal.span {(n : Ẑ)} := by
  have key : ∀ v : HeightOneSpectrum ℤ,
      (a.1 * algebraMap ℚ 𝔸f (n : ℚ)⁻¹) v ∈ v.adicCompletionIntegers ℚ := by
    intro v
    have hz : ∃ w : ℤ_[primesEquiv v],
        adicCompletionIntegers.padicIntEquiv v (evalInt v a) =
          ((primesEquiv v : ℕ) : ℤ_[primesEquiv v]) ^ n.factorization (primesEquiv v) * w := by
      by_cases hp : (primesEquiv v : ℕ) ∣ n
      · have h0 := congrFun ha ⟨v, hp⟩
        change PadicInt.toZModPow _ (adicCompletionIntegers.padicIntEquiv v (evalInt v a)) = 0
          at h0
        rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at h0
        exact h0
      · refine ⟨adicCompletionIntegers.padicIntEquiv v (evalInt v a), ?_⟩
        rw [Nat.factorization_eq_zero_of_not_dvd hp, pow_zero, one_mul]
    obtain ⟨w, hw⟩ := hz
    have himg : adicCompletion.padicEquiv v ((a.1 * algebraMap ℚ 𝔸f (n : ℚ)⁻¹) v) =
        (adicCompletionIntegers.padicIntEquiv v (evalInt v a) : ℚ_[primesEquiv v]) *
          (((n : ℚ) : ℚ_[primesEquiv v]))⁻¹ := by
      change adicCompletion.padicEquiv v
        (a.1 v * algebraMap ℚ (v.adicCompletion ℚ) (n : ℚ)⁻¹) = _
      rw [map_mul, AlgHomClass.commutes, adicCompletionIntegers.coe_padicIntEquiv_apply]
      simp only [map_inv₀, map_natCast, Rat.cast_natCast]
      rfl
    have hmem : adicCompletion.padicEquiv v ((a.1 * algebraMap ℚ 𝔸f (n : ℚ)⁻¹) v) ∈
        PadicInt.subring (primesEquiv v) := by
      have hn' : (((n : ℚ) : ℚ_[primesEquiv v])) =
          ((((primesEquiv v : ℕ) ^ n.factorization (primesEquiv v) *
            ordCompl[(primesEquiv v : ℕ)] n : ℕ) : ℚ) : ℚ_[primesEquiv v]) := by
        rw [Nat.ordProj_mul_ordCompl_eq_self n (primesEquiv v)]
      rw [PadicInt.mem_subring_iff, himg, hw, hn']
      exact norm_div_le_one (Nat.coprime_ordCompl (primesEquiv v).2 hn) w
    obtain ⟨y, hy, hxy⟩ := (adicCompletion.padicEquiv_bijOn v).surjOn hmem
    exact (adicCompletion.padicEquiv v).injective hxy ▸ hy
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hn
  let b : Ẑ := ⟨a.1 * algebraMap ℚ 𝔸f (n : ℚ)⁻¹, mem_integralAdeles.2 key⟩
  rw [Ideal.mem_span_singleton']
  refine ⟨b, Subtype.ext ?_⟩
  change a.1 * algebraMap ℚ 𝔸f (n : ℚ)⁻¹ * (n : 𝔸f) = a.1
  rw [mul_assoc, ← map_natCast (algebraMap ℚ 𝔸f), ← map_mul, inv_mul_cancel₀ hn0,
    map_one, mul_one]

theorem index_congruence_ne_zero {n : ℕ} (hn : n ≠ 0) :
    (GeneralLinearGroup.principalCongruenceSubgroupGL2 Ẑ n).index ≠ 0 := by
  have := finite_places hn
  have : ∀ v : places n, NeZero ((primesEquiv v.1 : ℕ) ^ n.factorization (primesEquiv v.1)) :=
    fun v => ⟨pow_ne_zero _ (primesEquiv v.1).2.ne_zero⟩
  have hle : (GeneralLinearGroup.map (n := Fin 2) (red n)).ker ≤
      GeneralLinearGroup.principalCongruenceSubgroupGL2 Ẑ n := by
    intro g hg
    rw [MonoidHom.mem_ker] at hg
    change GeneralLinearGroup.map _ g = 1
    have e1 : ∀ {S : Type} [CommRing S] (f : Ẑ →+* S) (i j : Fin 2),
        f ((1 : Matrix (Fin 2) (Fin 2) Ẑ) i j) = (1 : Matrix (Fin 2) (Fin 2) S) i j := by
      intro S _ f i j
      rw [Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp
    refine GeneralLinearGroup.ext fun i j => ?_
    have h := (GeneralLinearGroup.ext_iff _ _).1 hg i j
    rw [GeneralLinearGroup.coe_one, ← e1 (red n)] at h
    change red n ((g : Matrix (Fin 2) (Fin 2) Ẑ) i j) = _ at h
    rw [← sub_eq_zero, ← map_sub] at h
    rw [GeneralLinearGroup.coe_one, ← e1 (Ideal.Quotient.mk _)]
    exact Ideal.Quotient.eq.2 (mem_span_of_red_eq_zero hn h)
  refine ne_zero_of_dvd_ne_zero ?_ (Subgroup.index_dvd_of_le hle)
  rw [Subgroup.index_ker]
  exact Nat.card_pos.ne'

theorem levelSubgroup_le {n m : ℕ} (h : n ∣ m) :
    ModularTower.levelSubgroup m ≤ ModularTower.levelSubgroup n := by
  refine Subgroup.map_mono fun g hg => ?_
  rw [GeneralLinearGroup.principalCongruenceSubgroupGL2, MonoidHom.mem_ker] at hg ⊢
  have hIJ : Ideal.span {(m : Ẑ)} ≤ Ideal.span {(n : Ẑ)} :=
    Ideal.span_singleton_le_span_singleton.2 (by gcongr)
  rw [← Ideal.Quotient.factor_comp_mk hIJ, GeneralLinearGroup.map_comp, MonoidHom.comp_apply, hg,
    map_one]

/-- `[GL₂(Ẑ) : K_n]`. -/
def levelIndex (n : ℕ) : ℕ :=
  (ModularTower.levelSubgroup n).relIndex
    (Subgroup.map (GeneralLinearGroup.map (n := Fin 2) Ẑ.subtype) ⊤)

theorem levelIndex_ne_zero {n : ℕ} (hn : n ≠ 0) : levelIndex n ≠ 0 := by
  have hinj : Function.Injective (GeneralLinearGroup.map (n := Fin 2) Ẑ.subtype) := by
    intro g h hgh
    exact GeneralLinearGroup.ext fun i j =>
      Subtype.ext ((GeneralLinearGroup.ext_iff _ _).1 hgh i j)
  rw [levelIndex, ModularTower.levelSubgroup, Subgroup.relIndex_map_map_of_injective _ _ hinj,
    Subgroup.relIndex_top_right]
  exact index_congruence_ne_zero hn

theorem relIndex_mul_levelIndex {n m : ℕ} (h : n ∣ m) :
    (ModularTower.levelSubgroup m).relIndex (ModularTower.levelSubgroup n) * levelIndex n =
      levelIndex m :=
  Subgroup.relIndex_mul_relIndex _ _ _ (levelSubgroup_le h) (Subgroup.map_mono le_top)

theorem relIndex_ne_zero {n m : ℕ} (h : n ∣ m) (hm : m ≠ 0) :
    (ModularTower.levelSubgroup m).relIndex (ModularTower.levelSubgroup n) ≠ 0 := by
  intro h0
  have := relIndex_mul_levelIndex h
  rw [h0, zero_mul] at this
  exact levelIndex_ne_zero hm this.symm

/-- The quotient `K_n / K_m`. -/
abbrev LevelQuot (n m : ℕ) : Type :=
  levelSubgroup n ⧸ (levelSubgroup m).subgroupOf (levelSubgroup n)

theorem finite_levelQuot {n m : ℕ} (h : n ∣ m) (hm : m ≠ 0) : Finite (LevelQuot n m) :=
  have : ((levelSubgroup m).subgroupOf (levelSubgroup n)).FiniteIndex := ⟨relIndex_ne_zero h hm⟩
  inferInstance

/-- `q ↦ f(g x_q)` on `K_n / K_m`, for `f` right-`K_m`-invariant. -/
def liftVal {k n m : ℕ} (f : (levelFunctions k m).toSubmodule) (g : GL (Fin 2) 𝔸f) :
    LevelQuot n m → Sym[ℚ]^k (Fin 2 → ℚ) :=
  Quotient.lift (s := QuotientGroup.leftRel _) (fun x : levelSubgroup n => f.1 (g * x))
    fun a b hab => by
      have hab' : ((a⁻¹ * b : levelSubgroup n) : GL (Fin 2) 𝔸f) ∈ levelSubgroup m :=
        Subgroup.mem_subgroupOf.1 ((QuotientGroup.leftRel_apply
          (s := (levelSubgroup m).subgroupOf (levelSubgroup n))).1 hab)
      change f.1 (g * a) = f.1 (g * b)
      rw [← f.2 (g * a) _ hab']
      simp [mul_assoc]

theorem liftVal_mk {k n m : ℕ} (f : (levelFunctions k m).toSubmodule) (g : GL (Fin 2) 𝔸f)
    (x : levelSubgroup n) : liftVal f g (x : LevelQuot n m) = f.1 (g * x) := rfl

/-- The inclusion `levelRep k n ⟶ levelRep k m`, `n ∣ m` (the map inside `levelTransition`). -/
def incl (k : ℕ) {n m : ℕ} (h : n ∣ m) : levelRep k n ⟶ levelRep k m :=
  Rep.ofHom
    { toLinearMap := Submodule.inclusion (p := (levelFunctions k n).toSubmodule)
        (p' := (levelFunctions k m).toSubmodule) fun _ hf g x hx => hf g x (levelSubgroup_le h hx)
      isIntertwining' _ := LinearMap.ext fun _ => rfl }

theorem levelTransition_apply (k : ℕ) {n m : ℕ} (h : n ∣ m) (x : parabolicCohomology k n) :
    ((levelTransition k h).hom x).1 = ((groupCohomology.functor ℚ _ 1).map (incl k h)).hom x.1 :=
  rfl

/-- `[K_n : K_m]⁻¹ ∑_{x ∈ K_n/K_m} f(g x)`. -/
def avg (k : ℕ) {n m : ℕ} (h : n ∣ m) (hm : m ≠ 0)
    (f : (levelFunctions k m).toSubmodule)
    (g : GL (Fin 2) 𝔸f) : Sym[ℚ]^k (Fin 2 → ℚ) :=
  letI : Fintype (LevelQuot n m) := @Fintype.ofFinite _ (finite_levelQuot h hm)
  (((levelSubgroup m).relIndex (levelSubgroup n) : ℚ))⁻¹ • ∑ q, liftVal (n := n) f g q

theorem avg_mul (k : ℕ) {n m : ℕ} (h : n ∣ m) (hm : m ≠ 0)
    (f : (levelFunctions k m).toSubmodule)
    (g x : GL (Fin 2) 𝔸f) (hx : x ∈ levelSubgroup n) :
    avg k h hm f (g * x) = avg k h hm f g := by
  let : Fintype (LevelQuot n m) := @Fintype.ofFinite _ (finite_levelQuot h hm)
  unfold avg
  refine congrArg (_ • ·) ?_
  have hq : ∀ q, liftVal (n := n) f (g * x) q =
      liftVal f g ((⟨x, hx⟩ : levelSubgroup n) • q) := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H a =>
      rw [MulAction.Quotient.smul_coe, liftVal_mk, liftVal_mk]
      simp [mul_assoc]
  simp_rw [hq]
  exact Fintype.sum_equiv (MulAction.toPerm (⟨x, hx⟩ : levelSubgroup n)) _ _ fun _ => rfl

theorem avg_add (k : ℕ) {n m : ℕ} (h : n ∣ m) (hm : m ≠ 0)
    (f f' : (levelFunctions k m).toSubmodule)
    (g : GL (Fin 2) 𝔸f) : avg k h hm (f + f') g = avg k h hm f g + avg k h hm f' g := by
  let : Fintype (LevelQuot n m) := @Fintype.ofFinite _ (finite_levelQuot h hm)
  unfold avg
  have hq : ∀ q, liftVal (n := n) (f + f') g q = liftVal f g q + liftVal f' g q := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H a => rfl
  simp only [hq, Finset.sum_add_distrib, smul_add]

theorem avg_smul (k : ℕ) {n m : ℕ} (h : n ∣ m) (hm : m ≠ 0) (c : ℚ)
    (f : (levelFunctions k m).toSubmodule)
    (g : GL (Fin 2) 𝔸f) : avg k h hm (c • f) g = c • avg k h hm f g := by
  let : Fintype (LevelQuot n m) := @Fintype.ofFinite _ (finite_levelQuot h hm)
  unfold avg
  have hq : ∀ q, liftVal (n := n) (c • f) g q = c • liftVal f g q := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H a => rfl
  simp only [hq, ← Finset.smul_sum, smul_comm c]

theorem avg_rho (k : ℕ) {n m : ℕ} (h : n ∣ m) (hm : m ≠ 0) (γ : GL(2, ℚ)⁺)
    (f : (levelFunctions k m).toSubmodule) (g : GL (Fin 2) 𝔸f) :
    avg k h hm ((levelRep k m).ρ γ f) g = symRep k γ (avg k h hm f
      (GeneralLinearGroup.map (algebraMap ℚ 𝔸f) ((γ⁻¹ : GL(2, ℚ)⁺) : GL (Fin 2) ℚ) * g)) :=
    by
  let : Fintype (LevelQuot n m) := @Fintype.ofFinite _ (finite_levelQuot h hm)
  unfold avg
  have hq : ∀ q, liftVal (n := n) ((levelRep k m).ρ γ f) g q =
      symRep k γ (liftVal f (GeneralLinearGroup.map (algebraMap ℚ 𝔸f)
        ((γ⁻¹ : GL(2, ℚ)⁺) : GL (Fin 2) ℚ) * g) q) := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H a =>
      rw [liftVal_mk, liftVal_mk]
      change symRep k γ (f.1 _) = _
      simp [mul_assoc]
  simp only [hq, map_smul, map_sum]

theorem avg_eq (k : ℕ) {n m : ℕ} (h : n ∣ m) (hm : m ≠ 0)
    (f : (levelFunctions k m).toSubmodule)
    (hf : ∀ g, ∀ x ∈ levelSubgroup n, f.1 (g * x) = f.1 g) (g : GL (Fin 2) 𝔸f) :
    avg k h hm f g = f.1 g := by
  let : Fintype (LevelQuot n m) := @Fintype.ofFinite _ (finite_levelQuot h hm)
  unfold avg
  have hq : ∀ q : LevelQuot n m, liftVal (n := n) f g q = f.1 g := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H a => rw [liftVal_mk]; exact hf g a a.2
  have hd := relIndex_ne_zero h hm
  rw [Subgroup.relIndex, Subgroup.index] at hd
  rw [Finset.sum_congr rfl fun q _ => hq q, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Subgroup.relIndex,
    Subgroup.index, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hd), one_smul]

/-- The averaging retraction `f ↦ [K_n : K_m]⁻¹ ∑_{x ∈ K_n/K_m} f(· x)`. -/
def retract (k : ℕ) {n m : ℕ} (h : n ∣ m) (hm : m ≠ 0) : levelRep k m ⟶ levelRep k n :=
  Rep.ofHom
    { toFun f := ⟨avg k h hm f, avg_mul k h hm f⟩
      map_add' f f' := Subtype.ext (funext fun g => avg_add k h hm f f' g)
      map_smul' c f := Subtype.ext (funext fun g => avg_smul k h hm c f g)
      isIntertwining' γ := LinearMap.ext fun f => Subtype.ext (funext fun g =>
        avg_rho k h hm γ f g) }

theorem incl_retract (k : ℕ) {n m : ℕ} (h : n ∣ m) (hm : m ≠ 0) :
    incl k h ≫ retract k h hm = 𝟙 _ := by
  ext f : 3
  exact Subtype.ext (funext fun g => avg_eq k h hm _ (fun g x hx => f.2 g x hx) g)

theorem levelTransition_injective (k : ℕ) {n m : ℕ} (h : n ∣ m) (hm : m ≠ 0) :
    Function.Injective (levelTransition k h).hom := by
  intro x y hxy
  have hinj : Function.Injective ((groupCohomology.functor ℚ _ 1).map (incl k h)).hom :=
    Function.LeftInverse.injective
      (g := ((groupCohomology.functor ℚ _ 1).map (retract k h hm)).hom) fun z => by
        rw [← ModuleCat.comp_apply, ← Functor.map_comp, incl_retract,
          CategoryTheory.Functor.map_id]
        rfl
  refine Subtype.ext (hinj ?_)
  rw [← levelTransition_apply, ← levelTransition_apply, hxy]

theorem incl_val (k : ℕ) {n m : ℕ} (h : n ∣ m) (f : levelRep k n) :
    Subtype.val (p := (· ∈ (levelFunctions k m).toSubmodule)) ((incl k h).hom f) =
      Subtype.val (p := (· ∈ (levelFunctions k n).toSubmodule)) f := by
  simp only [incl, Rep.hom_ofHom]
  exact Submodule.coe_inclusion (p := (levelFunctions k n).toSubmodule)
    (p' := (levelFunctions k m).toSubmodule) (fun _ hf g x hx => hf g x (levelSubgroup_le h hx)) f

theorem incl_comp_apply (k : ℕ) {n m p : ℕ} (h : n ∣ m) (h' : m ∣ p) (f : levelRep k n) :
    (incl k h ≫ incl k h').hom f = (incl k h').hom ((incl k h).hom f) := rfl

theorem incl_comp (k : ℕ) {n m p : ℕ} (h : n ∣ m) (h' : m ∣ p) :
    incl k h ≫ incl k h' = incl k (h.trans h') :=
  Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun f => Subtype.ext (by
    change Subtype.val (p := (· ∈ (levelFunctions k p).toSubmodule))
      ((incl k h ≫ incl k h').hom f) =
        Subtype.val (p := (· ∈ (levelFunctions k p).toSubmodule)) ((incl k (h.trans h')).hom f)
    rw [incl_comp_apply, incl_val, incl_val, incl_val])))

theorem incl_refl (k n : ℕ) : incl k (dvd_refl n) = 𝟙 _ :=
  Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun f => Subtype.ext (by
    change Subtype.val (p := (· ∈ (levelFunctions k n).toSubmodule))
      ((incl k (dvd_refl n)).hom f) = _
    rw [incl_val]
    rfl)))

theorem levelTransition_comp (k : ℕ) {n m p : ℕ} (h : n ∣ m) (h' : m ∣ p) :
    levelTransition k h ≫ levelTransition k h' = levelTransition k (h.trans h') := by
  ext x : 2
  refine Subtype.ext ?_
  change ((levelTransition k h').hom ((levelTransition k h).hom x)).1 =
    ((levelTransition k (h.trans h')).hom x).1
  rw [levelTransition_apply, levelTransition_apply, levelTransition_apply]
  have e := congrArg (fun φ => ((groupCohomology.functor ℚ GL(2, ℚ)⁺ 1).map φ).hom x.1)
    (incl_comp k h h')
  simp only [Functor.map_comp, ModuleCat.hom_comp] at e
  exact e

theorem levelTransition_refl (k n : ℕ) : levelTransition k (dvd_refl n) = 𝟙 _ := by
  ext x : 2
  refine Subtype.ext ?_
  rw [levelTransition_apply, incl_refl, CategoryTheory.Functor.map_id]
  rfl

/-- The tower `j ↦ H¹_par(M_{j!})` whose colimit is `W`. -/
abbrev tower (k : ℕ) : ℕ ⥤ ModuleCat ℚ :=
  towerDiagram k Nat.factorial fun j => Nat.factorial_dvd_factorial (Nat.le_succ j)

theorem tower_map_succ (k j : ℕ) :
    (tower k).map (homOfLE (Nat.le_add_right j 1)) =
      levelTransition k (Nat.factorial_dvd_factorial (Nat.le_add_right j 1)) :=
  Functor.ofSequence_map_homOfLE_succ _ j

theorem tower_map (k : ℕ) {i j : ℕ} (f : i ⟶ j) :
    (tower k).map f = levelTransition k (Nat.factorial_dvd_factorial (leOfHom f)) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (leOfHom f)
  subst hd
  induction d with
  | zero =>
    change (tower k).map (𝟙 i) = levelTransition k (dvd_refl i.factorial)
    rw [CategoryTheory.Functor.map_id, levelTransition_refl]
    rfl
  | succ d ih =>
    have e : f = homOfLE (Nat.le_add_right i d) ≫ homOfLE (Nat.le_add_right (i + d) 1) :=
      Subsingleton.elim _ _
    subst e
    exact ((tower k).map_comp _ _).trans ((congrArg₂ (· ≫ ·) (ih _)
      (tower_map_succ k (i + d))).trans (levelTransition_comp k _ _))

instance (k : ℕ) {i j : ℕ} (f : i ⟶ j) : Mono ((tower k).map f) := by
  rw [ModuleCat.mono_iff_injective, tower_map]
  exact levelTransition_injective k _ (Nat.factorial_ne_zero j)

theorem colimit_ι_injective (k i : ℕ) : Function.Injective (colimit.ι (tower k) i).hom := by
  have := (colimit.isColimit (tower k)).mono_ι_app_of_isFiltered i
  exact (ModuleCat.mono_iff_injective _).1 this

theorem ι_indep (k n : ℕ) {i j : ℕ} (hi : n ∣ i.factorial) (hj : n ∣ j.factorial) :
    levelTransition k hi ≫ colimit.ι (tower k) i =
      levelTransition k hj ≫ colimit.ι (tower k) j := by
  have key : ∀ {i j : ℕ} (hi : n ∣ i.factorial) (hj : n ∣ j.factorial), i ≤ j →
      levelTransition k hi ≫ colimit.ι (tower k) i =
        levelTransition k hj ≫ colimit.ι (tower k) j := by
    intro i j hi hj hij
    rw [← colimit.w (tower k) (homOfLE hij), tower_map]
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ colimit.ι (tower k) j) (levelTransition_comp k hi _))
  rcases le_total i j with hij | hij
  · exact key hi hj hij
  · exact (key hj hi hij).symm

/-- The level map `ι_n : H¹_par(M_n) → W`, through `n ∣ n!`. -/
def levelMap (k : ℕ) {n : ℕ} (hn : 0 < n) : parabolicCohomology k n ⟶ cohomology k :=
  levelTransition k (Nat.dvd_factorial hn le_rfl) ≫ colimit.ι (tower k) n

theorem levelTransition_levelMap (k : ℕ) {n m : ℕ} (h : n ∣ m) (hn : 0 < n) (hm : 0 < m) :
    levelTransition k h ≫ levelMap k hm = levelMap k hn := by
  unfold levelMap
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ colimit.ι (tower k) m)
    (levelTransition_comp k h _)).trans (ι_indep k n _ _))

theorem levelMap_injective' (k : ℕ) {n : ℕ} (hn : 0 < n) :
    Function.Injective (levelMap k hn).hom := by
  unfold levelMap
  change Function.Injective ((colimit.ι (tower k) n).hom ∘
    (levelTransition k (Nat.dvd_factorial hn le_rfl)).hom)
  exact (colimit_ι_injective k n).comp
    (levelTransition_injective k _ (Nat.factorial_ne_zero n))

theorem toDual_self_eq_zero {ι V : Type*} [AddCommGroup V] [Module ℚ V] [DecidableEq ι]
    (b : Module.Basis ι ℚ V) {x : V} (h : b.toDual x x = 0) : x = 0 := by
  have hs : b.toDual x (Finsupp.linearCombination ℚ b (b.repr x)) =
      ∑ i ∈ (b.repr x).support, b.repr x i * b.repr x i := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    simp [b.toDual_apply_left]
  rw [b.linearCombination_repr, h, eq_comm,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _] at hs
  have hr : b.repr x = 0 := Finsupp.ext fun i => by
    by_contra hi
    exact hi (mul_self_eq_zero.1 (hs i (Finsupp.mem_support_iff.2 hi)))
  exact b.repr.map_eq_zero_iff.1 hr

theorem toDual_isSymm {ι V : Type*} [AddCommGroup V] [Module ℚ V] [DecidableEq ι]
    (b : Module.Basis ι ℚ V) : LinearMap.BilinForm.IsSymm b.toDual := by
  have h : b.toDual.flip = b.toDual := LinearMap.ext_basis b b fun i j => by
    rw [LinearMap.flip_apply, Module.Basis.toDual_apply, Module.Basis.toDual_apply]
    simp only [eq_comm]
  exact ⟨fun x y => by simpa using LinearMap.congr_fun₂ h y x⟩

theorem baseChange_separatingLeft {F A V : Type*} [Field F] [CommRing A] [Algebra F A]
    [AddCommGroup V] [Module F V] {C : LinearMap.BilinForm F V} (hC : C.SeparatingLeft) :
    (C.baseChange A).SeparatingLeft := by
  intro x hx
  obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_left (Module.Free.chooseBasis F A) x
  have key : ∀ i w, C (c i) w = 0 := by
    intro i w
    have h := hx (1 ⊗ₜ w)
    simp only [Finsupp.sum, map_sum, LinearMap.sum_apply, LinearMap.BilinForm.baseChange_tmul,
      mul_one] at h
    by_cases hi : i ∈ c.support
    · exact linearIndependent_iff'.1 (Module.Free.chooseBasis F A).linearIndependent _ _ h i hi
    · rw [Finsupp.notMem_support_iff.1 hi, map_zero, LinearMap.zero_apply]
  have hc : c = 0 := Finsupp.ext fun i => hC _ (key i)
  simp [hc]

theorem baseChange_compl₁₂ {F A U V : Type*} [Field F] [CommRing A] [Algebra F A]
    [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    (B : LinearMap.BilinForm F V) (f : U →ₗ[F] V) (x y : A ⊗[F] U) :
    LinearMap.BilinForm.baseChange A B (f.baseChange A x) (f.baseChange A y) =
      LinearMap.BilinForm.baseChange A (B.compl₁₂ f f) x y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a v =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul b w => simp [LinearMap.BilinForm.baseChange_tmul]
    | add y y' hy hy' => simp only [map_add, hy, hy']
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']

/-- `σ ↦ χ_ℓ(σ)⁻¹ ∈ ℚ_ℓ`. -/
def cycloInv (ℓ : ℕ) [Fact ℓ.Prime] : Gal(AlgebraicClosure ℚ/ℚ) →* ℚ_[ℓ] :=
  (PadicInt.Coe.ringHom.toMonoidHom.comp (Units.coeHom ℤ_[ℓ])).comp
    ((cyclotomicCharacter (AlgebraicClosure ℚ) ℓ).comp
      (MulSemiringAction.toRingAut Gal(AlgebraicClosure ℚ/ℚ) (AlgebraicClosure ℚ)))⁻¹

theorem cycloInv_apply (ℓ : ℕ) [Fact ℓ.Prime] (σ : Gal(AlgebraicClosure ℚ/ℚ)) :
    cycloInv ℓ σ =
      (((cyclotomicCharacter (AlgebraicClosure ℚ) ℓ σ.toRingEquiv)⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) :=
  rfl

theorem continuous_cycloInv (ℓ : ℕ) [Fact ℓ.Prime] : Continuous (cycloInv ℓ) := by
  have h : Continuous ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) := continuous_subtype_val
  exact h.comp
    ((Units.continuous_coe_inv (M := ℤ_[ℓ])).comp
      (cyclotomicCharacter.continuous ℓ ℚ (AlgebraicClosure ℚ)))

/-- The dot product in a `ℚ`-basis of `W`: a positive-definite `ℚ`-form. -/
def dotForm (k : ℕ) : LinearMap.BilinForm ℚ (cohomology k) :=
  open Classical in (Module.Free.chooseBasis ℚ (cohomology k)).toDual

theorem dotForm_self_eq_zero (k : ℕ) {x : cohomology k} (h : dotForm k x x = 0) : x = 0 := by
  unfold dotForm at h
  exact toDual_self_eq_zero _ h

theorem dotForm_isSymm (k : ℕ) : (dotForm k).IsSymm := by
  classical
  unfold dotForm
  convert toDual_isSymm (Module.Free.chooseBasis ℚ (cohomology k))

end EichlerShimuraCongruenceSanity
