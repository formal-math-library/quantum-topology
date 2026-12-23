/-
The specialised form of a lattice datum over the one of a smaller lattice.
-/
import Canon.Lemmas.QuantumGroup.DCK.LatticeForm
import Canon.Lemmas.QuantumGroup.LatticeMap
import Canon.Lemmas.QuantumGroup.LaurentSubalgebra

/-!
# The torus elements of a larger lattice

Let `f : Λ → Λ'` be an injective map of lattices that respects the simple roots and the pairings
with them.  Then the specialised form of `Λ` lies in the one of `Λ'`, and the latter is the direct
sum of the `U K_x` over representatives `x` of `Λ'` modulo `Λ`.

## Main definitions

* `Uq.latticeSpecialization.map`: the inclusion.
* `Uq.latticeSpecialization.sumMap`: the sum of the products with the `K_x`.

## Main results

* `Uq.latticeSpecialization.bijective_sumMap`: the decomposition.
* `Uq.latticeSpecialization.map_injective`: the inclusion is injective.
-/

noncomputable section

namespace QuantumGroup

namespace Uq

open AddMonoidAlgebra

variable {I Λ Λ' : Type*} [AddCommGroup Λ] [AddCommGroup Λ'] {C : CartanDatum I} {k : Type*}
  [Field k] {R : LatticeDatum C Λ} {R' : LatticeDatum C Λ'} (f : Λ →+ Λ')
  (hroot : ∀ i, f (R.root i) = R'.root i) (hpair : ∀ i μ, R'.pairing i (f μ) = R.pairing i μ)

/-- The map of quantum groups maps the form into the form. -/
theorem mapLattice_mem_formBase {x : Uq (RatFunc k) (genericParameter k) R}
    (hx : x ∈ deConciniKacFormBase k R) :
    mapLattice f hroot hpair x ∈ deConciniKacFormBase k R' := by
  rw [Subalgebra.mem_restrictScalars] at hx
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩
    · rw [mapLattice_E]
      exact E_mem_deConciniKacFormBase k R' i
    · rw [mapLattice_F]
      exact F_mem_deConciniKacFormBase k R' i
    · rw [mapLattice_K]
      exact K_mem_deConciniKacFormBase k R' _
  | algebraMap r =>
    rw [IsScalarTower.algebraMap_apply (laurentSubalgebra k k) (RatFunc k), AlgHom.commutes]
    exact (deConciniKacForm k k R').algebraMap_mem r
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | mul y z _ _ hy hz => rw [map_mul]; exact mul_mem hy hz

variable (k) in
/-- The map of the forms. -/
def formMap : deConciniKacFormBase k R →ₐ[k] deConciniKacFormBase k R' :=
  (((mapLattice f hroot hpair).restrictScalars k).comp
    (deConciniKacFormBase k R).val).codRestrict _ fun x =>
      mapLattice_mem_formBase f hroot hpair x.2

/-- A torus element of `Λ'` moved through the form of `Λ`. -/
theorem exists_K_mul_mapLattice (x : Λ') {u : Uq (RatFunc k) (genericParameter k) R}
    (hu : u ∈ deConciniKacFormBase k R) :
    ∃ u' ∈ deConciniKacFormBase k R,
      Uq.K (RatFunc k) (genericParameter k) R' x * mapLattice f hroot hpair u =
        mapLattice f hroot hpair u' * Uq.K (RatFunc k) (genericParameter k) R' x := by
  have hpow (n : ℤ) {y : Uq (RatFunc k) (genericParameter k) R}
      (hy : y ∈ deConciniKacFormBase k R) :
      ((genericParameter k ^ n : (RatFunc k)ˣ) : RatFunc k) • y ∈ deConciniKacFormBase k R :=
    (deConciniKacForm k k R).smul_mem hy
      (⟨_, zpow_mem_adjoin_unit (genericParameter k) n⟩ : laurentSubalgebra k k)
  rw [Subalgebra.mem_restrictScalars] at hu
  induction hu using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩
    · refine ⟨_, hpow (R'.pairing i x) (E_mem_deConciniKacFormBase k _ i), ?_⟩
      rw [map_smul, mapLattice_E, K_mul_E, smul_mul_assoc]
    · refine ⟨_, hpow (-R'.pairing i x) (F_mem_deConciniKacFormBase k _ i), ?_⟩
      rw [map_smul, mapLattice_F, K_mul_F, smul_mul_assoc]
    · refine ⟨_, K_mem_deConciniKacFormBase k _ μ, ?_⟩
      rw [mapLattice_K, K_mul_K, K_mul_K, add_comm]
  | algebraMap r =>
    refine ⟨_, (deConciniKacForm k k _).algebraMap_mem r, ?_⟩
    rw [IsScalarTower.algebraMap_apply (laurentSubalgebra k k) (RatFunc k), AlgHom.commutes]
    exact (Algebra.commutes _ _).symm
  | add y z _ _ hy hz =>
    obtain ⟨y', hy, hy'⟩ := hy
    obtain ⟨z', hz, hz'⟩ := hz
    exact ⟨_, add_mem hy hz, by rw [map_add, map_add, mul_add, add_mul, hy', hz']⟩
  | mul y z _ _ hy hz =>
    obtain ⟨y', hy, hy'⟩ := hy
    obtain ⟨z', hz, hz'⟩ := hz
    exact ⟨_, mul_mem hy hz, by rw [map_mul, map_mul, ← mul_assoc, hy', mul_assoc, hz', mul_assoc]⟩

/-- The form of `Λ` lies in the part of class zero. -/
theorem classHom_mapLattice {L : Type*} [Field L] {q : Lˣ} (hH : ∀ i, R'.root i ∈ f.range)
    (u : Uq L q R) : classHom L q R' f.range hH (mapLattice f hroot hpair u) =
      single 0 (mapLattice f hroot hpair u) := by
  have h : (classHom L q R' f.range hH).comp (mapLattice f hroot hpair) =
      singleZeroAlgHom.comp (mapLattice f hroot hpair) := by
    apply hom_ext
    · intro i
      simp
    · intro i
      simp
    · intro μ
      have h2 : ((f μ : Λ') : Λ' ⧸ f.range) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨μ, rfl⟩
      simp [h2]
  exact DFunLike.congr_fun h u

section Sum

variable {s : Λ' ⧸ f.range → Λ'} (hs : ∀ c, (s c : Λ' ⧸ f.range) = c)
include hs

/-- The form of `Λ'` is the sum of the products of the form of `Λ` with the torus elements of
representatives. -/
theorem exists_sum_eq_of_mem_formBase {y : Uq (RatFunc k) (genericParameter k) R'}
    (hy : y ∈ deConciniKacFormBase k R') :
    ∃ a : (Λ' ⧸ f.range) →₀ deConciniKacFormBase k R,
      y = a.sum fun c u => mapLattice f hroot hpair (u : Uq _ _ _) *
        Uq.K (RatFunc k) (genericParameter k) R' (s c) := by
  let Φ : ((Λ' ⧸ f.range) →₀ deConciniKacFormBase k R) →+
      Uq (RatFunc k) (genericParameter k) R' :=
    Finsupp.liftAddHom fun c =>
      (AddMonoidHom.mulRight (Uq.K (RatFunc k) (genericParameter k) R' (s c))).comp
        ((mapLattice (q := genericParameter k) f hroot hpair :
          Uq (RatFunc k) (genericParameter k) R →+ _).comp (deConciniKacFormBase k R).val)
  have hΦs (c) (u : deConciniKacFormBase k R) : Φ (Finsupp.single c u) =
      mapLattice f hroot hpair (u : Uq _ _ _) * Uq.K (RatFunc k) (genericParameter k) R' (s c) :=
    Finsupp.liftAddHom_apply_single _ _ _
  have hΦ {u} (hu : u ∈ deConciniKacFormBase k R) (x : Λ') :
      mapLattice f hroot hpair u * Uq.K (RatFunc k) (genericParameter k) R' x ∈
        AddMonoidHom.range Φ := by
    obtain ⟨μ, hμ⟩ : x - s x ∈ f.range := by
      rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, hs, sub_self]
    refine ⟨Finsupp.single (x : Λ' ⧸ _) ⟨_, mul_mem hu (K_mem_deConciniKacFormBase k R μ)⟩, ?_⟩
    rw [hΦs, map_mul, mapLattice_K, mul_assoc, K_mul_K, hμ, sub_add_cancel]
  have key {u} (hu : u ∈ deConciniKacFormBase k R) (x : Λ') :
      ∀ t ∈ AddMonoidHom.range Φ, mapLattice f hroot hpair u *
        Uq.K (RatFunc k) (genericParameter k) R' x * t ∈ AddMonoidHom.range Φ := by
    rintro _ ⟨a, rfl⟩
    induction a using Finsupp.induction_linear with
    | zero => rw [map_zero, mul_zero]; exact zero_mem _
    | add a b ha hb => rw [map_add, mul_add]; exact add_mem ha hb
    | single c u' =>
      obtain ⟨u'', h, h'⟩ := exists_K_mul_mapLattice f hroot hpair x u'.2
      rw [hΦs, mul_assoc, ← mul_assoc (Uq.K _ _ R' x), h', mul_assoc, K_mul_K, ← mul_assoc,
        ← map_mul]
      exact hΦ (mul_mem hu h) _
  suffices H : ∀ t ∈ AddMonoidHom.range Φ, y * t ∈ AddMonoidHom.range Φ by
    obtain ⟨a, ha⟩ := H 1 (by simpa using hΦ (one_mem _) 0)
    exact ⟨a, by rw [mul_one] at ha; exact ha.symm⟩
  rw [Subalgebra.mem_restrictScalars] at hy
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨x, rfl⟩
    · simpa using key (E_mem_deConciniKacFormBase k _ i) 0
    · simpa using key (F_mem_deConciniKacFormBase k _ i) 0
    · simpa using key (one_mem _) x
  | algebraMap r =>
    have := key ((deConciniKacForm k k _).algebraMap_mem r) 0
    rw [IsScalarTower.algebraMap_apply (laurentSubalgebra k k) (RatFunc k)] at this ⊢
    simpa using this
  | add y z _ _ hy hz => exact fun t ht => by rw [add_mul]; exact add_mem (hy t ht) (hz t ht)
  | mul y z _ _ hy hz => exact fun t ht => by rw [mul_assoc]; exact hy _ (hz t ht)

/-- The coefficients of such a sum are determined. -/
theorem eq_zero_of_sum_mapLattice_mul_K_eq_zero {L : Type*} [Field L] {q : Lˣ}
    (hf : Function.Injective f) {a : (Λ' ⧸ f.range) →₀ Uq L q R}
    (ha : (a.sum fun c u => mapLattice f hroot hpair u * Uq.K L q R' (s c)) = 0) : a = 0 := by
  classical
  have hH (i) : R'.root i ∈ f.range := ⟨_, hroot i⟩
  ext c
  have h1 := congrArg (fun z => (classHom L q R' f.range hH z).coeff c) ha
  simp only [Finsupp.sum, map_sum, map_mul, map_zero, classHom_mapLattice f hroot hpair hH,
    classHom_K, single_mul_single, zero_add, hs] at h1
  have h2 : mapLattice f hroot hpair (a c) * Uq.K L q R' (s c) = 0 := by
    by_cases hc : a c = 0
    · rw [hc, map_zero, zero_mul]
    · simpa [coeff_sum, coeff_single, Finsupp.single_apply, hc] using h1
  have h3 := congrArg (· * Uq.K L q R' (-s c)) h2
  rw [mul_assoc, K_mul_K, add_neg_cancel, K_zero, mul_one, zero_mul] at h3
  exact mapLattice_injective f hroot hpair hf (h3.trans (map_zero _).symm)

end Sum

namespace latticeSpecialization

variable {ζ : kˣ}

/-- `K_0 = 1`. -/
theorem K_zero : K k R ζ 0 = 1 :=
  (congrArg (mk k R ζ) (Subtype.ext Uq.K_zero)).trans (map_one _)

/-- `K_x K_y = K_(x + y)`. -/
theorem K_mul_K (x y : Λ) : K k R ζ x * K k R ζ y = K k R ζ (x + y) :=
  (map_mul _ _ _).symm.trans (congrArg (mk k R ζ) (Subtype.ext (Uq.K_mul_K x y)))

/-- The reduction is surjective. -/
theorem mk_surjective : Function.Surjective (mk k R ζ) :=
  RingQuot.mkAlgHom_surjective k _

/-- The reduction of the parameter is `ζ`. -/
theorem mk_parameter : mk k R ζ (deConciniKacParameter k R) = algebraMap k _ (ζ : k) :=
  (RingQuot.mkAlgHom_rel k ⟨rfl, rfl⟩).trans ((mk k R ζ).commutes (ζ : k))

/-- The kernel of the reduction is `v - ζ` times the form. -/
theorem exists_eq_smul_of_mk_eq_zero {x : deConciniKacFormBase k R} (hx : mk k R ζ x = 0) :
    ∃ y : deConciniKacFormBase k R, (x : Uq (RatFunc k) (genericParameter k) R) =
      (RatFunc.X - RatFunc.C (ζ : k)) • (y : Uq (RatFunc k) (genericParameter k) R) := by
  let B := deConciniKacFormBase k R
  let c : B := deConciniKacParameter k R - algebraMap k B (ζ : k)
  have hc' : (c : Uq (RatFunc k) (genericParameter k) R) =
      algebraMap (RatFunc k) _ (RatFunc.X - RatFunc.C (ζ : k)) := by
    rw [map_sub, ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]
    rfl
  have hc (z : B) : c * z = z * c := by
    apply Subtype.ext
    rw [MulMemClass.coe_mul, MulMemClass.coe_mul, hc']
    exact Algebra.commutes _ _
  let J : Ideal B := Ideal.span {c}
  have : J.IsTwoSided := ⟨fun {z} b hz => by
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    exact Ideal.mem_span_singleton'.mpr ⟨d * b, by rw [mul_assoc, ← hc, ← mul_assoc]⟩⟩
  have hrel ⦃u w : B⦄ (huw : deConciniKacSpecializationRel k R ζ u w) :
      Ideal.Quotient.mkₐ k J u = Ideal.Quotient.mkₐ k J w := by
    obtain ⟨rfl, rfl⟩ := huw
    exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton'.mpr ⟨1, one_mul _⟩)
  have hJ : x ∈ J := by
    have h1 := congrArg (RingQuot.liftAlgHom k ⟨Ideal.Quotient.mkₐ k J, hrel⟩) hx
    exact Ideal.Quotient.eq_zero_iff_mem.mp
      ((RingQuot.liftAlgHom_mkAlgHom_apply k _ hrel _).symm.trans (h1.trans (map_zero _)))
  obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp hJ
  exact ⟨d, by rw [MulMemClass.coe_mul, hc', ← Algebra.commutes, ← Algebra.smul_def]⟩

/-- The map of the specialised forms that a map of lattices induces. -/
def map : latticeSpecialization k R ζ →ₐ[k] latticeSpecialization k R' ζ :=
  RingQuot.liftAlgHom k ⟨(mk k R' ζ).comp (formMap k f hroot hpair), fun {u w} huw => by
    obtain ⟨rfl, rfl⟩ := huw
    rw [AlgHom.comp_apply, AlgHom.commutes, ← mk_parameter]
    exact congrArg (mk k R' ζ) (Subtype.ext ((mapLattice f hroot hpair).commutes RatFunc.X))⟩

/-- The induced map on classes. -/
theorem map_mk (x : deConciniKacFormBase k R) :
    map f hroot hpair (mk k R ζ x) = mk k R' ζ (formMap k f hroot hpair x) :=
  RingQuot.liftAlgHom_mkAlgHom_apply k _ _ x

/-- The induced map sends `E_i` to `E_i`. -/
@[simp]
theorem map_E (i : I) : map f hroot hpair (E k R ζ i) = E k R' ζ i :=
  (map_mk f hroot hpair _).trans
    (congrArg (mk k R' ζ) (Subtype.ext (mapLattice_E f hroot hpair i)))

/-- The induced map sends `F_i` to `F_i`. -/
@[simp]
theorem map_F (i : I) : map f hroot hpair (F k R ζ i) = F k R' ζ i :=
  (map_mk f hroot hpair _).trans
    (congrArg (mk k R' ζ) (Subtype.ext (mapLattice_F f hroot hpair i)))

/-- The induced map sends `K_x` to `K_(f x)`. -/
@[simp]
theorem map_K (x : Λ) : map f hroot hpair (K k R ζ x) = K k R' ζ (f x) :=
  (map_mk f hroot hpair _).trans
    (congrArg (mk k R' ζ) (Subtype.ext (mapLattice_K f hroot hpair x)))

section Sum

variable (ζ) (s : Λ' ⧸ f.range → Λ')

/-- The sum of the products of elements of the specialised form of `Λ` with the torus elements of
representatives of `Λ'` modulo `Λ`. -/
def sumMap : ((Λ' ⧸ f.range) →₀ latticeSpecialization k R ζ) →ₗ[k] latticeSpecialization k R' ζ :=
  Finsupp.lsum k fun c =>
    LinearMap.mulRight k (K k R' ζ (s c)) ∘ₗ (map f hroot hpair).toLinearMap

/-- The sum with one term. -/
@[simp]
theorem sumMap_single (c) (u : latticeSpecialization k R ζ) :
    sumMap f hroot hpair ζ s (Finsupp.single c u) = map f hroot hpair u * K k R' ζ (s c) :=
  Finsupp.lsum_single _ _ _ _

/-- The sum of the classes of elements of the form. -/
theorem exists_mk_eq_sumMap (α : (Λ' ⧸ f.range) →₀ deConciniKacFormBase k R) :
    ∃ x : deConciniKacFormBase k R', (x : Uq (RatFunc k) (genericParameter k) R') =
        (α.sum fun c u => mapLattice f hroot hpair (u : Uq _ _ _) *
          Uq.K (RatFunc k) (genericParameter k) R' (s c)) ∧
      mk k R' ζ x = sumMap f hroot hpair ζ s (α.mapRange (mk k R ζ) (map_zero _)) := by
  induction α using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp, by simp⟩
  | add α β hα hβ =>
    obtain ⟨x, hx, hx'⟩ := hα
    obtain ⟨y, hy, hy'⟩ := hβ
    refine ⟨x + y, ?_, ?_⟩
    · rw [Finsupp.sum_add_index' (by simp) (by simp [add_mul]), ← hx, ← hy]
      rfl
    · rw [map_add, hx', hy', ← map_add, Finsupp.mapRange_add (by simp)]
  | single c u =>
    refine ⟨formMap k f hroot hpair u * ⟨_, K_mem_deConciniKacFormBase k R' (s c)⟩, ?_, ?_⟩
    · rw [Finsupp.sum_single_index (by simp)]
      rfl
    · rw [map_mul, Finsupp.mapRange_single, sumMap_single, map_mk]
      rfl

variable {s} in
/-- **The specialised form of `Λ'` is the direct sum of the `U K_x`**, where `U` is the one of `Λ`
and `x` runs over representatives of `Λ'` modulo `Λ`. -/
theorem bijective_sumMap (hf : Function.Injective f) (hs : ∀ c, (s c : Λ' ⧸ f.range) = c) :
    Function.Bijective (sumMap (k := k) f hroot hpair ζ s) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    obtain ⟨α, rfl⟩ := Finsupp.mapRange_surjective _ (map_zero _) (mk_surjective (ζ := ζ)) a
    obtain ⟨x, hx, hx'⟩ := exists_mk_eq_sumMap f hroot hpair ζ s α
    obtain ⟨y, hy⟩ := exists_eq_smul_of_mk_eq_zero (hx'.trans ha)
    obtain ⟨β, hβ⟩ := exists_sum_eq_of_mem_formBase f hroot hpair hs y.2
    have hγ := eq_zero_of_sum_mapLattice_mul_K_eq_zero f hroot hpair hs hf
      (q := genericParameter k) (a := α.mapRange Subtype.val rfl -
        (RatFunc.X - RatFunc.C (ζ : k)) • β.mapRange Subtype.val rfl) (by
      rw [Finsupp.sum_sub_index (by simp [sub_mul]), Finsupp.sum_smul_index' (by simp),
        Finsupp.sum_mapRange_index (by simp), Finsupp.sum_mapRange_index (by simp), ← hx, hy, hβ]
      simp [Finsupp.smul_sum])
    ext c
    have hc := DFunLike.congr_fun hγ c
    rw [Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.mapRange_apply, Finsupp.mapRange_apply,
      Finsupp.zero_apply, sub_eq_zero] at hc
    have hc' : α c = (deConciniKacParameter k R - algebraMap k _ (ζ : k)) * β c := by
      apply Subtype.ext
      rw [hc, MulMemClass.coe_mul, Algebra.smul_def, map_sub, ← RatFunc.algebraMap_eq_C,
        ← IsScalarTower.algebraMap_apply]
      rfl
    rw [Finsupp.mapRange_apply, hc', map_mul, map_sub, AlgHom.commutes, mk_parameter, sub_self,
      zero_mul, Finsupp.zero_apply]
  · intro z
    obtain ⟨x, rfl⟩ := mk_surjective z
    obtain ⟨α, hα⟩ := exists_sum_eq_of_mem_formBase f hroot hpair hs x.2
    obtain ⟨x', hx, hx'⟩ := exists_mk_eq_sumMap f hroot hpair ζ s α
    exact ⟨_, hx'.symm.trans (congrArg (mk k R' ζ) (Subtype.ext (hx.trans hα.symm)))⟩

end Sum

/-- The induced map is injective when the map of lattices is. -/
theorem map_injective (hf : Function.Injective f) :
    Function.Injective (map (k := k) (ζ := ζ) f hroot hpair) := by
  have h := (bijective_sumMap f hroot hpair ζ (s := Quotient.out) hf fun c =>
    QuotientAddGroup.out_eq' c).1.comp (Finsupp.single_injective 0)
  refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
  refine h ?_
  simp [hu]

end latticeSpecialization

end Uq

end QuantumGroup

end
