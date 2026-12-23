import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Outer automorphisms of order two of finite `p`-groups of odd order

An automorphism of a finite `p`-group, `p` odd, that fixes every character into `ℤ/p` has odd
order. So if its square is inner it is inner. For an endomorphism of a group with finitely many
homomorphisms into each finite `p`-group this gives: its composite with such a homomorphism is
conjugate to the homomorphism.

## Main results

* `Canon.OddPGroup.exists_conj_of_sq`
* `Canon.OddPGroup.exists_conj_comp_of_sq`
-/

namespace Canon.OddPGroup

variable {p : ℕ} [hp : Fact p.Prime] {P : Type*} [Group P] [Finite P]

/-- A maximal subgroup of a finite `p`-group is the kernel of a character into `ℤ/p`. -/
lemma exists_ker_eq_of_isCoatom (hP : IsPGroup p P) {M : Subgroup P} (hM : IsCoatom M) :
    ∃ f : P →* Multiplicative (ZMod p), f.ker = M := by
  have := hP.isNilpotent
  have : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M
    Group.normalizerCondition_of_isNilpotent hM
  have : Nontrivial (P ⧸ M) := QuotientGroup.nontrivial_iff.2 hM.1
  have hQ := hP.to_quotient M
  obtain ⟨n, hn0, hn⟩ := hQ.nontrivial_iff_card.1 inferInstance
  obtain ⟨q, hq⟩ := exists_prime_orderOf_dvd_card' (G := P ⧸ M) p
    (hn ▸ dvd_pow_self p hn0.ne')
  have htop : (Subgroup.zpowers q).comap (QuotientGroup.mk' M) = ⊤ := by
    refine hM.2 _ (lt_of_le_of_ne (fun m hm => ?_) fun h => ?_)
    · simp only [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff m).2 hm]
      exact one_mem _
    · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      have hx : x ∈ M := h ▸ (Subgroup.mem_comap.2 (Subgroup.mem_zpowers _) :
        x ∈ (Subgroup.zpowers (x : P ⧸ M)).comap (QuotientGroup.mk' M))
      rw [(QuotientGroup.eq_one_iff x).2 hx, orderOf_one] at hq
      exact hp.out.one_lt.ne hq
  have hgen : Subgroup.zpowers q = ⊤ := by
    rw [← Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective M)
      (Subgroup.zpowers q), htop, Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective M)]
  have hcard : Nat.card (P ⧸ M) = p := by
    rw [← Subgroup.card_top, ← hgen, Nat.card_zpowers, hq]
  have hcyc : IsCyclic (P ⧸ M) := ⟨q, fun x =>
    Subgroup.mem_zpowers_iff.1 (hgen.ge (Subgroup.mem_top x))⟩
  let e : P ⧸ M ≃* Multiplicative (ZMod p) :=
    (zmodCyclicMulEquiv hcyc).symm.trans
      (AddEquiv.toMultiplicative (ZMod.ringEquivCongr hcard).toAddEquiv)
  refine ⟨e.toMonoidHom.comp (QuotientGroup.mk' M), ?_⟩
  rw [MonoidHom.ker_comp_of_injective _ _ e.injective, QuotientGroup.ker_mk']

/-- An involution of a finite `p`-group, `p` odd, that fixes every character into `ℤ/p` is
trivial. -/
lemma eq_self_of_involutive (hP : IsPGroup p P) (h2 : p ≠ 2) {γ : P →* P}
    (hγ2 : ∀ x, γ (γ x) = x) (hγ : ∀ f : P →* Multiplicative (ZMod p), ∀ x, f (γ x) = f x)
    (x : P) : γ x = x := by
  classical
  by_contra hx
  set F : Subgroup P := γ.eqLocus (MonoidHom.id P)
  obtain ⟨M, hM, hFM⟩ := (eq_top_or_exists_le_coatom F).resolve_left
    fun h => hx (h ▸ Subgroup.mem_top x : x ∈ F)
  obtain ⟨f, rfl⟩ := exists_ker_eq_of_isCoatom hP hM
  obtain ⟨y, hy⟩ : ∃ y, f y ≠ 1 := by
    by_contra! h
    exact hM.1 (eq_top_iff.2 fun z _ => h z)
  have := Fintype.ofFinite {z // f z = f y}
  let σ : Equiv.Perm {z // f z = f y} :=
    Function.Involutive.toPerm (fun z => ⟨γ z, (hγ f z).trans z.2⟩)
      fun z => Subtype.ext (hγ2 z)
  have hσ : σ ^ 2 ^ 1 = 1 := by
    ext z
    rw [pow_one, pow_two]
    exact hγ2 z
  have hcard : ¬ 2 ∣ Fintype.card {z // f z = f y} := by
    have e : {z // f z = f y} ≃ f.ker :=
      { toFun := fun z => ⟨y⁻¹ * z, by simp [MonoidHom.mem_ker, z.2]⟩
        invFun := fun k => ⟨y * k, by simp [MonoidHom.mem_ker.1 k.2]⟩
        left_inv := fun z => by simp
        right_inv := fun k => by simp }
    obtain ⟨n, hn⟩ := (hP.to_subgroup f.ker).exists_card_eq
    rw [← Nat.card_eq_fintype_card, Nat.card_congr e, hn]
    exact fun h => h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.out).1
      (Nat.prime_two.dvd_of_dvd_pow h)).symm
  obtain ⟨z, hz⟩ := Equiv.Perm.exists_fixed_point_of_prime hcard hσ
  exact hy (z.2 ▸ hFM (show γ z = z from congrArg Subtype.val hz))

/-- An endomorphism of a finite `p`-group, `p` odd, with inner square that fixes every character
into `ℤ/p` is inner. -/
theorem exists_conj_of_sq (hP : IsPGroup p P) (h2 : p ≠ 2) {β : P →* P} {v : P}
    (hv : ∀ x, β (β x) = v * x * v⁻¹)
    (hβ : ∀ f : P →* Multiplicative (ZMod p), ∀ x, f (β x) = f x) :
    ∃ d, ∀ x, β x = d * x * d⁻¹ := by
  have hinj : Function.Injective β := fun a b h => by simpa [hv] using congrArg β h
  let b : MulAut P := MulEquiv.ofBijective β (Finite.injective_iff_bijective.1 hinj)
  have hb : ∀ f : P →* Multiplicative (ZMod p), ∀ n x, f ((b ^ n) x) = f x := fun f n => by
    induction n with
    | zero => simp
    | succ n ih => exact fun x => by rw [pow_succ', MulAut.mul_apply]; exact (hβ f _).trans (ih x)
  have hfin : IsOfFinOrder b := isOfFinOrder_of_finite b
  have hodd : Odd (orderOf b) := by
    rw [← Nat.not_even_iff_odd]
    rintro ⟨k, hk⟩
    have hk0 : k ≠ 0 := by have := hfin.orderOf_pos; omega
    have h1 : b ^ k = 1 := MulEquiv.ext fun x =>
      eq_self_of_involutive hP h2 (γ := (b ^ k).toMonoidHom)
        (fun y => by
          show (b ^ k * b ^ k) y = y
          rw [← pow_add, ← hk, pow_orderOf_eq_one, MulAut.one_apply])
        (fun f => hb f k) x
    have := orderOf_le_of_pow_eq_one (by omega) h1
    omega
  obtain ⟨k, hk⟩ := hodd
  have hbb : b * b = MulAut.conj v := MulEquiv.ext hv
  have hbk : b = MulAut.conj (v ^ (k + 1)) := by
    rw [map_pow, ← hbb, ← pow_two, ← pow_mul, show 2 * (k + 1) = orderOf b + 1 by omega, pow_succ,
      pow_orderOf_eq_one, one_mul]
  exact ⟨v ^ (k + 1), fun x => DFunLike.congr_fun hbk x⟩

/-- If an endomorphism of a group has inner square and fixes every character into `ℤ/p`, `p` odd,
then after any homomorphism into a finite `p`-group it is a conjugation. -/
theorem exists_conj_comp_of_sq {G Q : Type*} [Group G] [Group Q] [Finite Q] [Finite (G →* Q)]
    (hQ : IsPGroup p Q) (h2 : p ≠ 2) {α : G →* G} {v : G} (hv : ∀ x, α (α x) = v * x * v⁻¹)
    (hα : ∀ f : G →* Multiplicative (ZMod p), f.comp α = f) (q : G →* Q) :
    ∃ c, ∀ x, q (α x) = c * q x * c⁻¹ := by
  let ev : G →* (G →* Q) → Q := MonoidHom.pi id
  let E : ((G →* Q) → Q) →* ((G →* Q) → Q) := MonoidHom.pi fun f => Pi.evalMonoidHom _ (f.comp α)
  have hev : ∀ x, E (ev x) = ev (α x) := fun x => rfl
  have hP : IsPGroup p ev.range := by
    obtain ⟨n, hn⟩ := hQ.exists_card_eq
    refine IsPGroup.to_subgroup (IsPGroup.of_card (n := n * Nat.card (G →* Q)) ?_) _
    rw [Nat.card_fun, hn, pow_mul]
  let β : ev.range →* ev.range := (E.comp ev.range.subtype).codRestrict _ fun y => by
    obtain ⟨x, hx⟩ := y.2
    exact ⟨α x, by rw [MonoidHom.comp_apply, Subgroup.coe_subtype, ← hx, hev]⟩
  have hβ : ∀ x, β (ev.rangeRestrict x) = ev.rangeRestrict (α x) :=
    fun x => Subtype.ext (hev x)
  obtain ⟨d, hd⟩ := exists_conj_of_sq hP h2 (β := β) (v := ev.rangeRestrict v)
    (fun y => by
      obtain ⟨x, rfl⟩ := ev.rangeRestrict_surjective y
      rw [hβ, hβ, hv, map_mul, map_mul, map_inv])
    fun f y => by
      obtain ⟨x, rfl⟩ := ev.rangeRestrict_surjective y
      rw [hβ]
      exact DFunLike.congr_fun (hα (f.comp ev.rangeRestrict)) x
  refine ⟨(d : (G →* Q) → Q) q, fun x => ?_⟩
  exact congrFun (congrArg Subtype.val ((hβ x).symm.trans (hd (ev.rangeRestrict x)))) q

end Canon.OddPGroup
