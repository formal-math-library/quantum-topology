/-
Subgroups of free abelian groups of finite rank, up to automorphisms.
-/
import Mathlib.Data.Int.GCD
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.LinearAlgebra.Quotient.Card

/-!
# Subgroups with isomorphic quotients

A subgroup `B` of a free abelian group `Z` of finite rank is determined up to automorphisms of
`Z` by the orders of the quotients of `Z / B` by their multiples of `m`, for all positive `m`.
The proof splits off the largest `d` with `B ≤ d Z` and counts.

* `StandardForms.OddMutation.quotientCard`: the orders.
* `StandardForms.OddMutation.exists_linearEquiv_map_eq_of_quotientCard_eq`: the classification.
* `StandardForms.OddMutation.exists_linearEquiv_map_eq`: isomorphic quotients and equal ranks
  suffice.
-/

open Module

namespace StandardForms.OddMutation

universe u v

variable {Z : Type u} [AddCommGroup Z]

/-- The number of classes of `Z` modulo `B` and the multiples of `m`. -/
noncomputable def quotientCard (B : Submodule ℤ Z) (m : ℕ) : ℕ :=
  Nat.card (Z ⧸ B ⊔ LinearMap.range ((m : ℤ) • LinearMap.id : Z →ₗ[ℤ] Z))

/-- The projection along `e` onto the kernel of a functional with value `1` at `e`. -/
def projKer (f : Dual ℤ Z) (e : Z) (he : f e = 1) : Z →ₗ[ℤ] LinearMap.ker f :=
  LinearMap.codRestrict _ (LinearMap.id - f.smulRight e) fun x => by simp [he]

/-- The value of the projection. -/
theorem coe_projKer (f : Dual ℤ Z) (e : Z) (he : f e = 1) (x : Z) :
    (projKer f e he x : Z) = x - f x • e :=
  rfl

/-- The coordinate along `e` and the projection onto the kernel. -/
def splitEquiv (f : Dual ℤ Z) (e : Z) (he : f e = 1) : Z ≃ₗ[ℤ] ℤ × LinearMap.ker f where
  toLinearMap := f.prod (projKer f e he)
  invFun p := p.1 • e + p.2
  left_inv x := by simp [coe_projKer]
  right_inv p := by
    have h : f (p.2 : Z) = 0 := p.2.2
    ext <;> simp [coe_projKer, he, h]

/-- The value of the splitting. -/
theorem splitEquiv_apply (f : Dual ℤ Z) (e : Z) (he : f e = 1) (x : Z) :
    splitEquiv f e he x = (f x, projKer f e he x) :=
  rfl

/-- Membership in a subgroup split along `e`. -/
theorem mem_iff_of_split {B : Submodule ℤ Z} {f : Dual ℤ Z} {e : Z} (he : f e = 1) {d : ℤ}
    (hde : d • e ∈ B) (hdvd : ∀ x ∈ B, d ∣ f x) (x : Z) :
    x ∈ B ↔ d ∣ f x ∧ (projKer f e he x : Z) ∈ B := by
  have key : d ∣ f x → f x • e ∈ B := by
    rintro ⟨t, ht⟩
    rw [ht, mul_comm, mul_smul]
    exact B.smul_mem t hde
  rw [coe_projKer]
  refine ⟨fun hx => ⟨hdvd x hx, B.sub_mem hx (key (hdvd x hx))⟩, fun ⟨h1, h2⟩ => ?_⟩
  simpa using B.add_mem h2 (key h1)

/-- **The counts multiply along a split subgroup.** -/
theorem quotientCard_split {B : Submodule ℤ Z} {f : Dual ℤ Z} {e : Z} (he : f e = 1) {d : ℕ}
    (hde : (d : ℤ) • e ∈ B) (hdvd : ∀ x ∈ B, (d : ℤ) ∣ f x) (m : ℕ) :
    quotientCard B m = d.gcd m * quotientCard (B.comap (LinearMap.ker f).subtype) m := by
  let g := d.gcd m
  let B₁ : Submodule ℤ (LinearMap.ker f) := B.comap (LinearMap.ker f).subtype ⊔
    LinearMap.range ((m : ℤ) • LinearMap.id)
  let p : Z →ₗ[ℤ] ZMod g × (LinearMap.ker f ⧸ B₁) :=
    ((Int.castAddHom (ZMod g)).toIntLinearMap ∘ₗ f).prod (B₁.mkQ ∘ₗ projKer f e he)
  have hp : Function.Surjective p := by
    rintro ⟨a, q⟩
    obtain ⟨t, rfl⟩ := ZMod.intCast_surjective a
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective B₁ q
    refine ⟨(splitEquiv f e he).symm (t, y), ?_⟩
    have h := (splitEquiv f e he).apply_symm_apply (t, y)
    rw [splitEquiv_apply, Prod.mk.injEq] at h
    ext <;> simp [p, h.1, h.2]
  have hker : LinearMap.ker p = B ⊔ LinearMap.range ((m : ℤ) • LinearMap.id : Z →ₗ[ℤ] Z) := by
    apply le_antisymm
    · intro x hx
      simp only [p, LinearMap.mem_ker, LinearMap.prod_apply, Function.prod, Prod.mk_eq_zero,
        LinearMap.comp_apply, AddMonoidHom.coe_toIntLinearMap, Int.coe_castAddHom,
        ZMod.intCast_zmod_eq_zero_iff_dvd, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero] at hx
      obtain ⟨⟨t, ht⟩, hB⟩ := hx
      obtain ⟨b, hb, _, ⟨k, rfl⟩, hsum⟩ := Submodule.mem_sup.1 hB
      have hb' : (b : Z) ∈ B := hb
      have hg : (g : ℤ) = d * Nat.gcdA d m + m * Nat.gcdB d m := Nat.gcd_eq_gcd_ab d m
      have hx' : x = ((Nat.gcdA d m * t) • ((d : ℤ) • e) + (b : Z)) +
          (m : ℤ) • ((Nat.gcdB d m * t) • e + (k : Z)) := by
        have h := congrArg Subtype.val hsum
        simp only [Submodule.coe_add, coe_projKer, LinearMap.smul_apply, LinearMap.id_apply,
          Submodule.coe_smul] at h
        rw [ht, hg] at h
        rw [eq_comm, sub_eq_iff_eq_add] at h
        rw [h]
        module
      rw [hx']
      exact Submodule.add_mem_sup (B.add_mem (B.smul_mem _ hde) hb') ⟨_, rfl⟩
    · refine sup_le (fun x hx => ?_) ?_
      · simp only [p, LinearMap.mem_ker, LinearMap.prod_apply, Function.prod, Prod.mk_eq_zero,
          LinearMap.comp_apply, AddMonoidHom.coe_toIntLinearMap, Int.coe_castAddHom,
          ZMod.intCast_zmod_eq_zero_iff_dvd, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact ⟨(Int.natCast_dvd_natCast.2 (d.gcd_dvd_left m)).trans (hdvd x hx),
          Submodule.mem_sup_left ((mem_iff_of_split he hde hdvd x).1 hx).2⟩
      · rintro _ ⟨x, rfl⟩
        simp only [p, LinearMap.mem_ker, LinearMap.prod_apply, Function.prod, Prod.mk_eq_zero,
          LinearMap.comp_apply, AddMonoidHom.coe_toIntLinearMap, Int.coe_castAddHom,
          ZMod.intCast_zmod_eq_zero_iff_dvd, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        refine ⟨?_, Submodule.mem_sup_right ⟨projKer f e he x, ?_⟩⟩
        · simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul, smul_eq_mul]
          exact (Int.natCast_dvd_natCast.2 (d.gcd_dvd_right m)).mul_right _
        · simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul]
  have hZ := Nat.card_congr (p.quotKerEquivOfSurjective hp).toEquiv
  rw [hker, Nat.card_prod, Nat.card_zmod] at hZ
  exact hZ

variable [Module.Free ℤ Z] [Module.Finite ℤ Z]

/-- A basis vector and its coordinate. -/
theorem exists_dual_apply_eq_one (hn : 0 < finrank ℤ Z) : ∃ (f : Dual ℤ Z) (e : Z), f e = 1 := by
  have b := finBasis ℤ Z
  exact ⟨b.coord ⟨0, hn⟩, b ⟨0, hn⟩, by simp⟩

/-- The kernel of a functional with value `1` has one rank less. -/
theorem finrank_ker_of_apply_eq_one {f : Dual ℤ Z} {e : Z} (he : f e = 1) :
    finrank ℤ Z = finrank ℤ (LinearMap.ker f) + 1 := by
  rw [(splitEquiv f e he).finrank_eq, Module.finrank_prod, Module.finrank_self, add_comm]

/-- The classes modulo the multiples of `m` number `m` to the rank. -/
theorem quotientCard_bot (m : ℕ) :
    quotientCard (⊥ : Submodule ℤ Z) m = m ^ finrank ℤ Z := by
  suffices ∀ (n : ℕ) (Z : Type u) [AddCommGroup Z] [Module.Free ℤ Z] [Module.Finite ℤ Z],
      finrank ℤ Z = n → quotientCard (⊥ : Submodule ℤ Z) m = m ^ n from this _ Z rfl
  intro n
  induction n with
  | zero =>
    intro Z _ _ _ h
    have : Subsingleton Z := Module.finrank_zero_iff.1 h
    rw [pow_zero]
    exact Nat.card_of_subsingleton (0 : Z ⧸ (⊥ : Submodule ℤ Z) ⊔
      LinearMap.range ((m : ℤ) • LinearMap.id : Z →ₗ[ℤ] Z))
  | succ n ih =>
    intro Z _ _ _ h
    obtain ⟨f, e, he⟩ := exists_dual_apply_eq_one (Z := Z) (by omega)
    have hk : finrank ℤ (LinearMap.ker f) = n := by
      have := finrank_ker_of_apply_eq_one he
      omega
    rw [quotientCard_split (d := 0) he (by simp) (fun x hx => by
      rw [(Submodule.mem_bot ℤ).1 hx, map_zero]; exact dvd_zero _), Nat.gcd_zero_left,
      Submodule.comap_bot, Submodule.ker_subtype, ih _ hk, pow_succ']

/-- The count is full exactly when the subgroup consists of multiples of `m`. -/
theorem quotientCard_eq_pow_iff (B : Submodule ℤ Z) {m : ℕ} (hm : 0 < m) :
    quotientCard B m = m ^ finrank ℤ Z ↔
      B ≤ LinearMap.range ((m : ℤ) • LinearMap.id : Z →ₗ[ℤ] Z) := by
  set S := LinearMap.range ((m : ℤ) • LinearMap.id : Z →ₗ[ℤ] Z) with hS
  have hbot : quotientCard (⊥ : Submodule ℤ Z) m = Nat.card (Z ⧸ S) := by
    rw [quotientCard, bot_sup_eq]
  rw [← quotientCard_bot (Z := Z) m, hbot]
  constructor
  · intro h
    have hfin : Finite (Z ⧸ S) := by
      refine Nat.finite_of_card_ne_zero ?_
      rw [← hbot, quotientCard_bot]
      exact (pow_pos hm _).ne'
    let p := S.factor (le_sup_right : S ≤ B ⊔ S)
    have hinj : Function.Injective p := by
      refine ((Nat.bijective_iff_surjective_and_card p).2 ⟨?_, h.symm⟩).1
      intro q
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
      exact ⟨S.mkQ x, rfl⟩
    intro x hx
    refine (Submodule.Quotient.mk_eq_zero S).1 (hinj ?_)
    rw [map_zero]
    exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_sup_left hx)
  · intro h
    rw [quotientCard, ← hS, sup_eq_right.2 h]

/-- A subgroup splits along a vector `e` with a largest factor `d`. -/
theorem exists_split (hn : 0 < finrank ℤ Z) (B : Submodule ℤ Z) :
    ∃ (d : ℕ) (f : Dual ℤ Z) (e : Z), f e = 1 ∧ (d : ℤ) • e ∈ B ∧ (∀ x ∈ B, (d : ℤ) ∣ f x) ∧
      B ≤ LinearMap.range ((d : ℤ) • LinearMap.id : Z →ₗ[ℤ] Z) := by
  obtain ⟨r, bM, bN, ι, a, hsnf⟩ := B.smithNormalForm (finBasis ℤ Z)
  set d : ℕ := (Submodule.IsPrincipal.generator (Ideal.span (Set.range a))).natAbs with hd
  have hspan : Ideal.span (Set.range a) = Ideal.span {(d : ℤ)} := by
    rw [hd, Int.span_natAbs, Ideal.span_singleton_generator]
  have hda : ∀ j, (d : ℤ) ∣ a j := fun j =>
    Ideal.mem_span_singleton.1 (hspan ▸ Ideal.subset_span ⟨j, rfl⟩)
  have hB : B ≤ LinearMap.range ((d : ℤ) • LinearMap.id : Z →ₗ[ℤ] Z) := by
    intro x hx
    have hx' : x = ∑ j, bN.repr ⟨x, hx⟩ j • (bN j : Z) := by
      have := congrArg Subtype.val (bN.sum_repr ⟨x, hx⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at this
      exact this.symm
    rw [hx']
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    obtain ⟨t, ht⟩ := hda j
    exact ⟨t • bM (ι j), by rw [hsnf, ht, mul_smul]; rfl⟩
  have hdvd : ∀ (f : Dual ℤ Z), ∀ x ∈ B, (d : ℤ) ∣ f x := by
    intro f x hx
    obtain ⟨y, rfl⟩ := hB hx
    exact ⟨f y, by simp⟩
  by_cases h0 : d = 0
  · obtain ⟨f, e, he⟩ := exists_dual_apply_eq_one (Z := Z) hn
    exact ⟨d, f, e, he, by simp [h0], hdvd f, hB⟩
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1
    (hspan ▸ Ideal.subset_span (Set.mem_singleton (d : ℤ)) : (d : ℤ) ∈ Ideal.span (Set.range a))
  choose t ht using hda
  refine ⟨d, ∑ j, c j • bM.coord (ι j), ∑ j, t j • bM (ι j), ?_, ?_, hdvd _, hB⟩
  · have h1 : ∀ i j, bM.coord (ι i) (bM (ι j)) = if i = j then 1 else 0 := fun i j => by
      rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
      exact if_congr (by rw [ι.injective.eq_iff, eq_comm]) rfl rfl
    refine mul_left_cancel₀ (Int.natCast_ne_zero.2 h0) ?_
    rw [mul_one]
    conv_rhs => rw [← hc]
    simp only [map_sum, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, map_smul, h1,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [ht j]; ring
  · rw [Finset.smul_sum]
    refine B.sum_mem fun j _ => ?_
    rw [smul_smul, ← ht j, ← hsnf]
    exact (bN j).2

/-- **A subgroup is determined by its counts**, up to an isomorphism of the groups. -/
theorem exists_linearEquiv_map_eq_of_quotientCard_eq {Z' : Type v} [AddCommGroup Z']
    [Module.Free ℤ Z'] [Module.Finite ℤ Z'] (B : Submodule ℤ Z) (B' : Submodule ℤ Z')
    (hrank : finrank ℤ Z = finrank ℤ Z')
    (h : ∀ m, 0 < m → quotientCard B m = quotientCard B' m) :
    ∃ φ : Z ≃ₗ[ℤ] Z', B.map φ.toLinearMap = B' := by
  suffices ∀ (n : ℕ) (Z : Type u) (Z' : Type v) [AddCommGroup Z] [Module.Free ℤ Z]
      [Module.Finite ℤ Z] [AddCommGroup Z'] [Module.Free ℤ Z'] [Module.Finite ℤ Z']
      (B : Submodule ℤ Z) (B' : Submodule ℤ Z'), finrank ℤ Z = n → finrank ℤ Z' = n →
      (∀ m, 0 < m → quotientCard B m = quotientCard B' m) →
      ∃ φ : Z ≃ₗ[ℤ] Z', ∀ x, φ x ∈ B' ↔ x ∈ B by
    obtain ⟨φ, hφ⟩ := this _ Z Z' B B' rfl hrank.symm h
    refine ⟨φ, Submodule.ext fun y => ?_⟩
    rw [Submodule.mem_map_equiv, ← hφ, φ.apply_symm_apply]
  intro n
  induction n with
  | zero =>
    intro Z Z' _ _ _ _ _ _ B B' hZ hZ' _
    have : Subsingleton Z := Module.finrank_zero_iff.1 hZ
    have : Subsingleton Z' := Module.finrank_zero_iff.1 hZ'
    refine ⟨LinearEquiv.ofFinrankEq Z Z' (hZ.trans hZ'.symm), fun x => ?_⟩
    simp [Subsingleton.elim x 0]
  | succ n ih =>
    intro Z Z' _ _ _ _ _ _ B B' hZ hZ' h
    obtain ⟨d, f, e, he, hde, hdvd, hBd⟩ := exists_split (Z := Z) (by omega) B
    obtain ⟨d', f', e', he', hde', hdvd', hBd'⟩ := exists_split (Z := Z') (by omega) B'
    have key : ∀ m, 0 < m → (m ∣ d ↔ m ∣ d') := by
      intro m hm
      constructor
      · intro hmd
        have hle : B ≤ LinearMap.range ((m : ℤ) • LinearMap.id : Z →ₗ[ℤ] Z) := by
          intro x hx
          obtain ⟨y, rfl⟩ := hBd hx
          obtain ⟨t, rfl⟩ := hmd
          exact ⟨(t : ℤ) • y, by simp [mul_smul]⟩
        have e1 := (quotientCard_eq_pow_iff B hm).2 hle
        rw [h m hm, hZ, ← hZ'] at e1
        obtain ⟨y, hy⟩ := (quotientCard_eq_pow_iff B' hm).1 e1 hde'
        have := congrArg f' hy
        simp [he'] at this
        exact Int.natCast_dvd_natCast.1 ⟨f' y, this.symm⟩
      · intro hmd
        have hle : B' ≤ LinearMap.range ((m : ℤ) • LinearMap.id : Z' →ₗ[ℤ] Z') := by
          intro x hx
          obtain ⟨y, rfl⟩ := hBd' hx
          obtain ⟨t, rfl⟩ := hmd
          exact ⟨(t : ℤ) • y, by simp [mul_smul]⟩
        have e1 := (quotientCard_eq_pow_iff B' hm).2 hle
        rw [← h m hm, hZ', ← hZ] at e1
        obtain ⟨y, hy⟩ := (quotientCard_eq_pow_iff B hm).1 e1 hde
        have := congrArg f hy
        simp [he] at this
        exact Int.natCast_dvd_natCast.1 ⟨f y, this.symm⟩
    have hdd : d = d' := by
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · subst h0
        have := (key (d' + 1) (Nat.succ_pos _)).1 (dvd_zero _)
        rcases Nat.eq_zero_or_pos d' with h1 | h1
        · exact h1.symm
        · exact absurd (Nat.le_of_dvd h1 this) (by omega)
      · rcases Nat.eq_zero_or_pos d' with h1 | h1
        · subst h1
          exact absurd (Nat.le_of_dvd h0 ((key (d + 1) (Nat.succ_pos _)).2 (dvd_zero _)))
            (by omega)
        · exact Nat.dvd_antisymm ((key d h0).1 dvd_rfl) ((key d' h1).2 dvd_rfl)
    subst hdd
    obtain ⟨φ, hφ⟩ := ih (LinearMap.ker f) (LinearMap.ker f')
      (B.comap (LinearMap.ker f).subtype) (B'.comap (LinearMap.ker f').subtype)
      (by have := finrank_ker_of_apply_eq_one he; omega)
      (by have := finrank_ker_of_apply_eq_one he'; omega)
      (fun m hm => by
        have e1 := h m hm
        rw [quotientCard_split he hde hdvd, quotientCard_split he' hde' hdvd'] at e1
        exact Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_right _ hm) e1)
    refine ⟨(splitEquiv f e he).trans
      (((LinearEquiv.refl ℤ ℤ).prodCongr φ).trans (splitEquiv f' e' he').symm), fun x => ?_⟩
    set y := ((splitEquiv f e he).trans (((LinearEquiv.refl ℤ ℤ).prodCongr φ).trans
      (splitEquiv f' e' he').symm)) x
    have hy := (splitEquiv f' e' he').apply_symm_apply (f x, φ (projKer f e he x))
    rw [splitEquiv_apply, Prod.mk.injEq] at hy
    rw [mem_iff_of_split he hde hdvd x, mem_iff_of_split he' hde' hdvd' y]
    exact and_congr (by rw [show f' y = f x from hy.1])
      (by rw [show projKer f' e' he' y = φ (projKer f e he x) from hy.2]; exact hφ _)

/-- **Isomorphic quotients of free groups of equal rank.**  There is then an isomorphism of the
groups that carries the one subgroup onto the other. -/
theorem exists_linearEquiv_map_eq {Z' : Type v} [AddCommGroup Z'] [Module.Free ℤ Z']
    [Module.Finite ℤ Z'] (B : Submodule ℤ Z) (B' : Submodule ℤ Z')
    (hrank : finrank ℤ Z = finrank ℤ Z') (φ : (Z ⧸ B) ≃ₗ[ℤ] (Z' ⧸ B')) :
    ∃ ψ : Z ≃ₗ[ℤ] Z', B.map ψ.toLinearMap = B' := by
  refine exists_linearEquiv_map_eq_of_quotientCard_eq B B' hrank fun m _ => ?_
  let S := LinearMap.range ((m : ℤ) • LinearMap.id : Z →ₗ[ℤ] Z)
  let S' := LinearMap.range ((m : ℤ) • LinearMap.id : Z' →ₗ[ℤ] Z')
  have hmap : (S.map B.mkQ).map φ.toLinearMap = S'.map B'.mkQ := by
    ext y
    constructor
    · rintro ⟨_, ⟨_, ⟨x, rfl⟩, rfl⟩, rfl⟩
      obtain ⟨z, hz⟩ := Submodule.mkQ_surjective B' (φ (B.mkQ x))
      refine ⟨_, ⟨z, rfl⟩, ?_⟩
      simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul, hz, LinearEquiv.coe_coe]
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      obtain ⟨x, hx⟩ := Submodule.mkQ_surjective B (φ.symm (B'.mkQ z))
      refine ⟨_, ⟨_, ⟨x, rfl⟩, rfl⟩, ?_⟩
      simp [hx]
  exact Nat.card_congr ((Submodule.quotientQuotientEquivQuotientSup B S).symm.trans
    ((Submodule.Quotient.equiv _ _ φ hmap).trans
      (Submodule.quotientQuotientEquivQuotientSup B' S'))).toEquiv

end StandardForms.OddMutation
