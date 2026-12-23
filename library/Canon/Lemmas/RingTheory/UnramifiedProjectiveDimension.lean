import Canon.Lemmas.RingTheory.RegularLocal.GlobalDimension
import Canon.Lemmas.RingTheory.RegularLocal.Smooth
import Mathlib.GroupTheory.CosetCover
import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.RingTheory.Regular.ProjectiveDimension
import Mathlib.RingTheory.Unramified.LocalRing

/-!
# Projective dimension of finite unramified algebras

Let `W` be a smooth algebra over an algebraically closed field which is finite and unramified over
a smooth algebra `R`. The local rings of `W` over a maximal ideal `m` of `R` are regular, and `m`
generates their maximal ideals. As the field is infinite, `m` contains a sequence which is regular
on all of them and as long as the least of their dimensions. Over the regular local ring of `R` at
`m`, the length of a regular sequence on `W` and the projective dimension of `W` add up to at most
the dimension.

## Main result

* `ModuleCat.hasProjectiveDimensionLE_of_formallyUnramified`: the projective dimension is at most
  the difference of the dimensions.
-/

universe u

open CategoryTheory Module IsLocalRing RingTheory.Sequence
open scoped Pointwise

/-- Over an infinite field, an ideal which generates the maximal ideals of finitely many regular
local rings contains a sequence that is regular on all of them. -/
private theorem exists_isWeaklyRegular (k : Type*) {R : Type*} [Field k] [Infinite k] [CommRing R]
    [Algebra k R] (m : Ideal R) {ι : Type*} [Finite ι] (e : ℕ) (S : ι → Type u)
    [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)] [∀ i, IsRegularLocalRing (S i)]
    (hm : ∀ i, m.map (algebraMap R (S i)) = maximalIdeal (S i))
    (he : ∀ i, (e : WithBot ℕ∞) ≤ ringKrullDim (S i)) :
    ∃ l : List R, l.length = e ∧ (∀ r ∈ l, r ∈ m) ∧ ∀ i, IsWeaklyRegular (S i) l := by
  induction e generalizing S with
  | zero => exact ⟨[], rfl, by simp, fun i => .nil R (S i)⟩
  | succ e ih =>
    obtain ⟨t, ht, htsq⟩ : ∃ t ∈ m, ∀ i, algebraMap R (S i) t ∉ maximalIdeal (S i) ^ 2 := by
      by_contra! h
      let p : ι → Subspace k (m.restrictScalars k) := fun i =>
        (((maximalIdeal (S i) ^ 2).comap (algebraMap R (S i))).restrictScalars k).comap
          (m.restrictScalars k).subtype
      obtain ⟨i, hi⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (p := p)
        (Set.eq_univ_of_forall fun r => Set.mem_iUnion.2 (h r.1 r.2))
      have hle : maximalIdeal (S i) ≤ maximalIdeal (S i) ^ 2 := by
        conv_lhs => rw [← hm i]
        exact Ideal.map_le_iff_le_comap.2 fun r hr =>
          (hi.ge : ⊤ ≤ p i) (x := ⟨r, hr⟩) Submodule.mem_top
      have hbot : maximalIdeal (S i) = ⊥ :=
        Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _ (IsNoetherian.noetherian _)
          (hle.trans (pow_two (maximalIdeal (S i))).le) (IsLocalRing.maximalIdeal_le_jacobson _)
      have h0 := he i
      rw [← IsRegularLocalRing.spanFinrank_maximalIdeal, hbot, Submodule.spanFinrank_bot] at h0
      norm_cast at h0
    have htm : ∀ i, algebraMap R (S i) t ∈ maximalIdeal (S i) := fun i =>
      hm i ▸ Ideal.mem_map_of_mem _ ht
    have hq := fun i => IsRegularLocalRing.quotient_span_singleton_of_notMem_sq (htm i) (htsq i)
    have := fun i => (hq i).1
    obtain ⟨l, hl, hlm, hreg⟩ := ih (fun i => S i ⧸ Ideal.span {algebraMap R (S i) t}) (fun i =>
      (Ideal.map_map (algebraMap R (S i)) (Ideal.Quotient.mk _)).symm.trans <|
        (congrArg _ (hm i)).trans <| map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective)
      fun i => by
        have h := he i
        rw [← (hq i).2] at h
        exact ENat.WithBot.add_le_add_one_right_iff.1 (by exact_mod_cast h)
    refine ⟨t :: l, by simp [hl], by simpa [ht] using hlm, fun i => ?_⟩
    have := IsRegularLocalRing.isDomain (S i)
    have ht0 : algebraMap R (S i) t ≠ 0 := fun h => htsq i (h ▸ zero_mem _)
    have hspan : (Ideal.span {algebraMap R (S i) t} : Submodule (S i) (S i)) =
        algebraMap R (S i) t • (⊤ : Submodule (S i) (S i)) := by
      simp [← Submodule.ideal_span_singleton_smul]
    refine (isWeaklyRegular_map_algebraMap_iff (S i) (S i) (t :: l)).1
      ((isWeaklyRegular_cons_iff (S i) _ _).2
        ⟨fun a b h => mul_left_cancel₀ ht0 h, ?_⟩)
    refine ((Submodule.quotEquivOfEq _ _ hspan).isWeaklyRegular_congr _).1 ?_
    exact (isWeaklyRegular_map_algebraMap_iff (S i) _ l).2 (hreg i)

/-- A sequence in an integral algebra over a ring is regular over a prime `m` of the ring if it is
regular at the primes over `m`. -/
private theorem isWeaklyRegular_of_primesOver {R W : Type*} [CommRing R] [CommRing W] [Algebra R W]
    [Algebra.IsIntegral R W] (m : Ideal R) [m.IsPrime] (B : Type*) [CommRing B] [Algebra W B]
    [IsLocalization (Algebra.algebraMapSubmonoid W m.primeCompl) B] (l : List W)
    (h : ∀ (x : Ideal W) [x.IsPrime], x.LiesOver m → IsWeaklyRegular (Localization.AtPrime x) l) :
    IsWeaklyRegular B l := by
  refine ⟨fun i hi => (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).2 fun b hb => ?_⟩
  set T := Algebra.algebraMapSubmonoid W m.primeCompl
  set J := Ideal.ofList (l.take i)
  obtain ⟨w, t, rfl⟩ := IsLocalization.exists_mk'_eq T b
  rw [Ideal.smul_top_eq_map, IsLocalization.smul_mk', Submodule.restrictScalars_mem,
    IsLocalization.mk'_mem_iff, IsLocalization.algebraMap_mem_map_algebraMap_iff T] at hb
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, IsLocalization.mk'_mem_iff,
    IsLocalization.algebraMap_mem_map_algebraMap_iff T]
  obtain ⟨u, hu, hw⟩ := hb
  let K : Ideal W := Submodule.comap (LinearMap.toSpanSingleton W W (u * w)) J
  obtain ⟨r, hr, hrm⟩ : ∃ r, algebraMap R W r ∈ K ∧ r ∉ m := by
    by_contra! hK
    obtain ⟨x, hKx, hx, hxm⟩ := Ideal.exists_ideal_over_prime_of_isIntegral m K hK
    have h' := (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).1
      ((h x ⟨hxm.symm⟩).regular_mod_prev i hi) (algebraMap W _ (u * w))
    rw [Ideal.smul_top_eq_map, Algebra.smul_def, ← map_mul, Submodule.restrictScalars_mem,
      Submodule.restrictScalars_mem, IsLocalization.algebraMap_mem_map_algebraMap_iff x.primeCompl,
      IsLocalization.algebraMap_mem_map_algebraMap_iff x.primeCompl] at h'
    obtain ⟨a, ha, haJ⟩ := h' ⟨1, one_mem _, by rwa [one_mul, mul_left_comm]⟩
    exact ha (hKx haJ)
  exact ⟨algebraMap R W r * u, mul_mem (Algebra.mem_algebraMapSubmonoid_of_mem ⟨r, hrm⟩) hu,
    (mul_assoc _ u w).symm ▸ hr⟩

/-- The maximal ideals of an algebra of finite type over an algebraically closed field are the
kernels of its points. -/
private theorem exists_ker_eq (k : Type*) {A : Type*} [Field k] [IsAlgClosed k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (m : Ideal A) [m.IsMaximal] :
    ∃ x : A →ₐ[k] k, RingHom.ker x = m := by
  let _ : Field (A ⧸ m) := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  let ε := AlgEquiv.ofBijective (Algebra.ofId k (A ⧸ m))
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := A ⧸ m))
  refine ⟨ε.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m), Ideal.ext fun a => ?_⟩
  simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]

/-- The local ring at a rational point of a smooth algebra is regular, of the dimension of the
cotangent space of the point. -/
private theorem ringKrullDim_atPrime_ker {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    [Algebra.Smooth k A] (x : A →ₐ[k] k) (P : Ideal A) [P.IsMaximal] (hP : RingHom.ker x = P) :
    IsRegularLocalRing (Localization.AtPrime P) ∧
      ringKrullDim (Localization.AtPrime P) = finrank k (RingHom.ker x).Cotangent := by
  subst hP
  set P := RingHom.ker x
  let L := Localization.AtPrime P
  have hreg : IsRegularLocalRing L :=
    Algebra.isRegularLocalRing_of_mem_smoothLocus k ⟨P, inferInstance⟩
      (Algebra.smoothLocus_eq_univ.ge (Set.mem_univ _))
  refine ⟨hreg, ((IsRegularLocalRing.iff_finrank_cotangentSpace L).1 hreg).symm.trans ?_⟩
  have hle : P ≤ (maximalIdeal L).comap (Algebra.ofId A L) :=
    (IsLocalization.AtPrime.under_maximalIdeal L P).ge
  let j := Ideal.mapCotangent P (maximalIdeal L) (Algebra.ofId A L) hle
  have hj : Function.Bijective j := by
    refine ⟨(injective_iff_map_eq_zero j).2 fun z hz => ?_, fun z => ?_⟩
    · obtain ⟨a, rfl⟩ := Ideal.toCotangent_surjective _ z
      rw [Ideal.mapCotangent_toCotangent, Ideal.toCotangent_eq_zero] at hz
      rw [Ideal.toCotangent_eq_zero, ← IsLocalization.AtPrime.under_maximalIdeal_pow P L]
      exact hz
    · obtain ⟨⟨b, hb⟩, rfl⟩ := Ideal.toCotangent_surjective _ z
      obtain ⟨q, hq⟩ := (IsLocalization.AtPrime.equivQuotMaximalIdealPow P L 2).surjective
        (Ideal.Quotient.mk _ b)
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
      have hab : algebraMap A L a - b ∈ maximalIdeal L ^ 2 := Ideal.Quotient.eq.1 hq
      have ha : a ∈ P := by
        refine (IsLocalization.AtPrime.under_maximalIdeal L P).le ?_
        exact (Submodule.sub_mem_iff_left _ hb).1 (Ideal.pow_le_self two_ne_zero hab)
      exact ⟨P.toCotangent ⟨a, ha⟩, (Ideal.toCotangent_eq _).2 hab⟩
  have hbij : Function.Bijective (algebraMap k (ResidueField L)) := by
    refine ⟨(algebraMap k _).injective, fun z => ?_⟩
    obtain ⟨q, rfl⟩ := (IsLocalization.AtPrime.equivQuotMaximalIdeal P L).surjective z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨x a, ?_⟩
    rw [IsLocalization.AtPrime.equivQuotMaximalIdeal_apply_mk]
    refine Ideal.Quotient.eq.2 ?_
    rw [IsScalarTower.algebraMap_apply k A L, ← map_sub]
    exact (IsLocalization.AtPrime.under_maximalIdeal L P).ge (by simp [P])
  have h : finrank k P.Cotangent = finrank (ResidueField L) (CotangentSpace L) :=
    congrArg Cardinal.toNat <| rank_eq_of_equiv_equiv _
      (AddEquiv.ofBijective j.toAddMonoidHom hj) hbij fun c z => ?_
  · rw [h]
  · change j (c • z) = algebraMap k (ResidueField L) c • j z
    rw [← algebraMap_smul A c z, map_smul, IsScalarTower.algebraMap_apply k L (ResidueField L),
      algebraMap_smul (ResidueField L), IsScalarTower.algebraMap_apply k A L, algebraMap_smul L]

/-- Over a regular local ring the projective dimension of a module and the length of a regular
sequence on it add up to at most the dimension. -/
private theorem hasProjectiveDimensionLE_of_isWeaklyRegular {L : Type u} [CommRing L]
    [IsRegularLocalRing L] (M : ModuleCat.{u} L) [Module.Finite L M] {l : List L}
    (hl : ∀ r ∈ l, r ∈ maximalIdeal L) (h : IsWeaklyRegular M l) {n : ℕ}
    (hn : ringKrullDim L ≤ (n + l.length : ℕ)) : HasProjectiveDimensionLE M n := by
  rcases subsingleton_or_nontrivial M with hM | hM
  · have := (ModuleCat.isZero_of_subsingleton M).hasProjectiveDimensionLT_zero
    exact hasProjectiveDimensionLT_of_ge _ 0 _ (Nat.zero_le _)
  · have h₁ := ModuleCat.projectiveDimension_quotient_eq_add_length_of_isWeaklyRegular M l h hl
    have h₂ := (projectiveDimension_le_iff _ _).2 (IsRegularLocalRing.syzygiesFree L
      (M ⧸ Ideal.ofList l • (⊤ : Submodule L M))).hasProjectiveDimensionLE
    rw [h₁, IsRegularLocalRing.spanFinrank_maximalIdeal] at h₂
    have h₃ := h₂.trans hn
    rw [Nat.cast_add] at h₃
    exact (projectiveDimension_le_iff _ _).1 (ENat.WithBot.add_le_add_natCast_right_iff.1 h₃)

/-- The projective dimension of a smooth algebra which is finite and unramified over another one
is at most the difference of the dimensions. -/
theorem ModuleCat.hasProjectiveDimensionLE_of_formallyUnramified {k R W : Type u} [Field k]
    [IsAlgClosed k] [CommRing R] [CommRing W] [Algebra k R] [Algebra k W] [Algebra.Smooth k R]
    [Algebra.Smooth k W] [Algebra R W] [IsScalarTower k R W] [Module.Finite R W]
    [Algebra.FormallyUnramified R W] {n : ℕ}
    (h : ∀ x : W →ₐ[k] k,
      finrank k (RingHom.ker (x.comp (IsScalarTower.toAlgHom k R W))).Cotangent ≤
        finrank k (RingHom.ker x).Cotangent + n) :
    HasProjectiveDimensionLE (ModuleCat.of R W) n := by
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  refine ((ModuleCat.of R W).hasProjectiveDimensionLE_iff_forall_maximalSpectrum n).2 fun m => ?_
  obtain ⟨m, hm⟩ := m
  let L := Localization.AtPrime m
  let N := (ModuleCat.of R W).localizedModule m.primeCompl
  let φ : W →ₗ[R] N := (ModuleCat.of R W).localizedModuleMkLinearMap m.primeCompl
  have hφ : IsLocalizedModule m.primeCompl φ :=
    ModuleCat.localizedModule_isLocalizedModule (.of R W) m.primeCompl
  have : Module.Finite L N := Module.Finite.of_isLocalizedModule m.primeCompl φ
  obtain ⟨y, hy⟩ := exists_ker_eq k m
  obtain ⟨hL, hd⟩ := ringKrullDim_atPrime_ker y m hy
  have hX : ∀ x : m.primesOver W, IsRegularLocalRing (Localization.AtPrime x.1) ∧
      m.map (algebraMap R (Localization.AtPrime x.1)) = maximalIdeal (Localization.AtPrime x.1) ∧
      ((finrank k (RingHom.ker y).Cotangent - n : ℕ) : WithBot ℕ∞) ≤
        ringKrullDim (Localization.AtPrime x.1) := fun x => by
    obtain ⟨x, hx, hxm⟩ := x
    have : x.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal x m
    obtain ⟨χ, hχ⟩ := exists_ker_eq k x
    obtain ⟨hreg, hdim⟩ := ringKrullDim_atPrime_ker χ x hχ
    let _ := Localization.AtPrime.algebraOfLiesOver m x
    have : Localization.AtPrime.IsLiesOverAlgebra m x := ⟨rfl⟩
    have : Algebra.IsUnramifiedAt R x := inferInstance
    refine ⟨hreg, ((Algebra.isUnramifiedAt_iff_map_eq R m x).1 this).2, ?_⟩
    have hker : RingHom.ker (χ.comp (IsScalarTower.toAlgHom k R W)) = RingHom.ker y := by
      rw [hy]
      exact (congrArg (Ideal.comap (algebraMap R W)) hχ).trans hxm.over.symm
    have := h χ
    rw [hker] at this
    rw [hdim]
    exact_mod_cast Nat.sub_le_iff_le_add.2 this
  have := fun x => (hX x).1
  have : Finite (m.primesOver W) := (Algebra.QuasiFinite.finite_primesOver m).to_subtype
  obtain ⟨l, hl, hlm, hreg⟩ := exists_isWeaklyRegular k m (finrank k (RingHom.ker y).Cotangent - n)
    (fun x : m.primesOver W => Localization.AtPrime x.1) (fun x => (hX x).2.1) fun x => (hX x).2.2
  let B := Localization (Algebra.algebraMapSubmonoid W m.primeCompl)
  have hB : IsWeaklyRegular B l := (isWeaklyRegular_map_algebraMap_iff W B l).1
    (isWeaklyRegular_of_primesOver m B _ fun x hx hxm =>
      (isWeaklyRegular_map_algebraMap_iff W _ l).2 (hreg ⟨x, hx, hxm⟩))
  refine hasProjectiveDimensionLE_of_isWeaklyRegular N (l := l.map (algebraMap R L)) ?_ ?_ ?_
  · intro r hr
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hr
    exact (IsLocalization.AtPrime.under_maximalIdeal L m).ge (hlm a ha)
  · exact (isWeaklyRegular_map_algebraMap_iff L N l).2 <|
      ((IsLocalizedModule.linearEquiv m.primeCompl φ
        (IsScalarTower.toAlgHom R W B).toLinearMap).isWeaklyRegular_congr l).2 hB
  · rw [hd, List.length_map, hl]
    exact_mod_cast Nat.sub_le_iff_le_add'.1 le_rfl
