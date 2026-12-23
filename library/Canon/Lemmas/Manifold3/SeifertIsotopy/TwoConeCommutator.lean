/-
The boundary of a two-cone group fibred with a kernel free on two generators.
-/
import Canon.Lemmas.GroupTheory.FreeGroup.RankTwoInner
import Canon.Lemmas.GroupTheory.FreeGroupHopfian
import Canon.Lemmas.Manifold3.SeifertIsotopy.TwoConeKernel
import Mathlib.GroupTheory.Commutator.Basic

/-!
# The commutator of a fibred two-cone group

In a two-cone group with cones `(2, 3)`, `(3, 3)` or `(2, 4)`, let a homomorphism onto the
integers send the boundary slope and the fibre to coprime numbers and have a kernel free on
`g₁`, `g₂`. Then the elements of the boundary group in the kernel are, up to conjugation, the
powers of the commutator of `g₁` and `g₂`: explicit generators of the kernel have such a
commutator, and automorphisms of the free group on two letters keep the commutator up to
conjugation and inversion. So an element of the boundary group in the kernel whose image has
finite order, while that of the commutator has not, is trivial.

## Main results

* `FreeGroup.exists_conj_boundaryWord_of_surjective`
* `Manifold3.IsTwoConeGroup.exists_conj_eq_commutator_zpow`
* `Manifold3.IsTwoConeGroup.eq_one_of_isOfFinOrder_map`
-/

universe u v

open Function
open scoped commutatorElement

namespace FreeGroup

open Knot.GenusOneFibred

/-- A surjective endomorphism of the free group on two letters keeps their commutator up to
conjugation and inversion. -/
theorem exists_conj_boundaryWord_of_surjective {χ : FreeGroup (Fin 2) →* FreeGroup (Fin 2)}
    (hχ : Surjective χ) : ∃ (d : FreeGroup (Fin 2)) (s : ℤ),
      χ ⁅(of 0 : FreeGroup (Fin 2)), of 1⁆ = d * ⁅(of 0 : FreeGroup (Fin 2)), of 1⁆ ^ s * d⁻¹ := by
  obtain ⟨g, w, e, he⟩ := exists_eq_conj_mul_twistAction
    (MulEquiv.ofBijective χ ⟨injective_of_surjective_endomorphism hχ, hχ⟩)
  have hb : ⁅(of 0 : FreeGroup (Fin 2)), of 1⁆ = boundaryWord := commutatorElement_def _ _
  have hval : χ boundaryWord = (MulAut.conj g * (twistAction w * cond e exchange 1) :
      MulAut (FreeGroup (Fin 2))) boundaryWord := by
    rw [← he]
    rfl
  rw [hb]
  cases e
  · refine ⟨g, 1, ?_⟩
    rw [hval, cond_false, mul_one, MulAut.mul_apply, twistAction_boundaryWord, zpow_one,
      MulAut.conj_apply]
  · refine ⟨g, -1, ?_⟩
    have hx : exchange boundaryWord = boundaryWord⁻¹ := by decide
    rw [hval, cond_true, MulAut.mul_apply, MulAut.mul_apply, hx, _root_.map_inv,
      twistAction_boundaryWord, zpow_neg_one, MulAut.conj_apply]

end FreeGroup

namespace Manifold3

open FreeGroup (of lift)

/-- Generators of a group generated freely by two elements have the same commutator up to
conjugation in it and taking powers. -/
theorem exists_conj_commutator_of_le_closure {G : Type u} [Group G] {g₁ g₂ e₁ e₂ : G}
    (hfree : Injective (lift ![g₁, g₂])) (h₁ : e₁ ∈ Subgroup.closure {g₁, g₂})
    (h₂ : e₂ ∈ Subgroup.closure {g₁, g₂})
    (hle : Subgroup.closure {g₁, g₂} ≤ Subgroup.closure {e₁, e₂}) :
    ∃ d ∈ Subgroup.closure {g₁, g₂}, ∃ s : ℤ, ⁅e₁, e₂⁆ = d * ⁅g₁, g₂⁆ ^ s * d⁻¹ := by
  have hrange : ∀ a b : G, (lift ![a, b]).range = Subgroup.closure {a, b} := fun a b => by
    rw [FreeGroup.range_lift_eq_closure, Matrix.range_cons_cons_empty]
  set f := lift ![g₁, g₂]
  obtain ⟨u₁, hu₁⟩ : e₁ ∈ f.range := (hrange g₁ g₂).ge h₁
  obtain ⟨u₂, hu₂⟩ : e₂ ∈ f.range := (hrange g₁ g₂).ge h₂
  have hcomp : f.comp (lift ![u₁, u₂]) = lift ![e₁, e₂] :=
    FreeGroup.ext_hom _ _ fun i => by fin_cases i <;> simp [hu₁, hu₂]
  have hsurj : Surjective (lift ![u₁, u₂]) := fun w => by
    obtain ⟨v, hv⟩ : f w ∈ (lift ![e₁, e₂]).range :=
      (hrange e₁ e₂).ge (hle ((hrange g₁ g₂).le ⟨w, rfl⟩))
    exact ⟨v, hfree (by rw [← hv, ← hcomp]; rfl)⟩
  obtain ⟨d, s, hd⟩ := FreeGroup.exists_conj_boundaryWord_of_surjective hsurj
  refine ⟨f d, (hrange g₁ g₂).le ⟨d, rfl⟩, s, ?_⟩
  have := congrArg f hd
  simpa [f, map_commutatorElement, hu₁, hu₂] using this

namespace IsTwoConeGroup

variable {P : Type u} [Group P] {q r : ℕ} {a b : ℤ} {x y h : P}

/-- A slope sent to a generator makes the boundary slope and the fibre coprime. -/
theorem isCoprime_of_peripheralMeridian {θ : P →* Multiplicative ℤ} {α : ℕ} {β c : ℤ}
    (hm : θ (peripheralMeridian x y h α β c) = Multiplicative.ofAdd 1 ∨
      θ (peripheralMeridian x y h α β c) = Multiplicative.ofAdd (-1)) :
    IsCoprime (θ (x * y)).toAdd (θ h).toAdd := by
  have e : (θ (peripheralMeridian x y h α β c)).toAdd =
      -(α : ℤ) * (θ (x * y)).toAdd + ((α : ℤ) * c + β) * (θ h).toAdd := by
    simp only [peripheralMeridian, map_mul, map_pow, map_zpow, map_inv, toAdd_mul, toAdd_pow,
      toAdd_zpow, toAdd_inv, nsmul_eq_mul, zsmul_eq_mul, Int.cast_id]
    ring
  rcases hm with h1 | h1 <;> rw [h1, toAdd_ofAdd] at e
  · exact ⟨-(α : ℤ), (α : ℤ) * c + β, e.symm⟩
  · exact ⟨(α : ℤ), -((α : ℤ) * c + β), by linarith⟩

/-- Elements of the kernel with the same image modulo the fibre are equal. -/
theorem eq_of_proj_eq {Q : Type v} [Group Q] {π : P →* Q}
    (hker : ∀ g, π g = 1 → g ∈ Subgroup.zpowers h) {θ : P →* Multiplicative ℤ} (hh : θ h ≠ 1)
    {g g' : P} (hg : θ g = 1) (hg' : θ g' = 1) (he : π g = π g') : g = g' := by
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (hker (g⁻¹ * g') (by simp [he]))
  have h0 : m * (θ h).toAdd = 0 := by
    simpa [hg, hg', map_zpow] using congrArg (fun z => (θ z).toAdd) hm
  rcases mul_eq_zero.1 h0 with rfl | h1
  · rw [zpow_zero] at hm
    exact inv_mul_eq_one.1 hm.symm
  · exact absurd (toAdd_eq_zero.1 h1) hh

/-- Two elements of the kernel whose images span a subgroup kept by the conjugations of the
cones, containing a power of the boundary and, with it, a cone, generate the kernel; the
generator of the boundary in it is then a conjugate of their commutator. -/
theorem exists_zpow_commutator_of_witness (hP : IsTwoConeGroup q r a b x y h) (hq : 0 < q)
    (hr : 0 < r) {Q : Type v} [Group Q] {π : P →* Q} (hsurj : Surjective π) (hπh : π h = 1)
    (hker : ∀ g, π g = 1 → g ∈ Subgroup.zpowers h) {θ : P →* Multiplicative ℤ} (hh : θ h ≠ 1)
    (hu : IsCoprime (θ (x * y)).toAdd (θ h).toAdd) {e₁ e₂ : P} (h₁ : θ e₁ = 1) (h₂ : θ e₂ = 1)
    (hx₁ : π x * π e₁ * (π x)⁻¹ ∈ Subgroup.closure {π e₁, π e₂})
    (hx₂ : π x * π e₂ * (π x)⁻¹ ∈ Subgroup.closure {π e₁, π e₂})
    (hy₁ : π y * π e₁ * (π y)⁻¹ ∈ Subgroup.closure {π e₁, π e₂})
    (hy₂ : π y * π e₂ * (π y)⁻¹ ∈ Subgroup.closure {π e₁, π e₂})
    {i : ℕ} (hi : ((π x * π y) ^ i)⁻¹ * π x ∈ Subgroup.closure {π e₁, π e₂})
    {L : ℕ} (hL : (L : ℤ) ∣ (θ h).toAdd) {v : Q}
    (hcomm : (π x * π y) ^ L = v * ⁅π e₁, π e₂⁆ * v⁻¹) :
    θ.ker = Subgroup.closure {e₁, e₂} ∧
      ∀ z ∈ Subgroup.closure {x * y, h}, θ z = 1 →
        ∃ (w : P) (n : ℤ), z = w * ⁅e₁, e₂⁆ ^ n * w⁻¹ := by
  set N := Subgroup.closure {π e₁, π e₂} with hN
  set U := (θ (x * y)).toAdd with hU
  set H := (θ h).toAdd with hH
  set E := Subgroup.closure {e₁, e₂} with hE
  have hEle : E ≤ θ.ker := by
    rw [hE, Subgroup.closure_le]
    rintro _ (rfl | rfl)
    exacts [h₁, h₂]
  have hmap : E.map π = N := by rw [hE, MonoidHom.map_closure, Set.image_pair]
  have hxq : π x ^ q = 1 := by simpa [hπh] using congrArg π hP.rel_left
  have hyr : π y ^ r = 1 := by simpa [hπh] using congrArg π hP.rel_right
  have hgen : ∀ (g : Q) (k : ℕ), 0 < k → g ^ k = 1 → g * π e₁ * g⁻¹ ∈ N → g * π e₂ * g⁻¹ ∈ N →
      ∀ n ∈ N, g * n * g⁻¹ ∈ N ∧ g⁻¹ * n * g ∈ N := by
    intro g k hk hgk hg₁ hg₂
    have hcl : N ≤ N.comap (MulAut.conj g).toMonoidHom := by
      conv_lhs => rw [hN]
      rw [Subgroup.closure_le]
      rintro _ (rfl | rfl)
      exacts [hg₁, hg₂]
    have hpow : ∀ j : ℕ, ∀ n ∈ N, g ^ j * n * (g ^ j)⁻¹ ∈ N := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        intro n hn
        rw [show g ^ (j + 1) * n * (g ^ (j + 1))⁻¹ = g * (g ^ j * n * (g ^ j)⁻¹) * g⁻¹ by group]
        exact hcl (ih n hn)
    refine fun n hn => ⟨hcl hn, ?_⟩
    have hginv : g ^ (k - 1) = g⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← pow_succ, Nat.sub_add_cancel hk, hgk])
    simpa [hginv] using hpow (k - 1) n hn
  have hNn : N.Normal := ⟨fun n hn g => by
    obtain ⟨g, rfl⟩ := hsurj g
    revert n
    induction (hP.closure_eq.ge (Subgroup.mem_top g) : g ∈ Subgroup.closure {x, y, h}) using
      Subgroup.closure_induction'' with
    | mem g hg =>
      intro n hn
      rcases hg with rfl | rfl | rfl
      exacts [(hgen _ q hq hxq hx₁ hx₂ n hn).1, (hgen _ r hr hyr hy₁ hy₂ n hn).1,
        by simpa [hπh] using hn]
    | inv_mem g hg =>
      intro n hn
      rw [map_inv, inv_inv]
      rcases hg with rfl | rfl | rfl
      exacts [(hgen _ q hq hxq hx₁ hx₂ n hn).2, (hgen _ r hr hyr hy₁ hy₂ n hn).2,
        by simpa [hπh] using hn]
    | one => intro n hn; simpa using hn
    | mul g g' _ _ ih ih' =>
      intro n hn
      rw [map_mul, show π g * π g' * n * (π g * π g')⁻¹ = π g * (π g' * n * (π g')⁻¹) * (π g)⁻¹ by
        group]
      exact ih _ (ih' n hn)⟩
  have hlift : ∀ k : ℤ, ∀ g : P, ((π x * π y) ^ k)⁻¹ * π g ∈ N →
      ∃ e ∈ E, ∃ m : ℤ, g = (x * y) ^ k * e * h ^ m := by
    intro k g hg
    obtain ⟨e, he, hπe⟩ := Subgroup.mem_map.1 (hmap.ge hg)
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1
      (hker (((x * y) ^ k * e)⁻¹ * g) (by simp [map_zpow, hπe, mul_assoc]))
    exact ⟨e, he, m, by rw [hm, mul_inv_cancel_left]⟩
  -- every element lies over a power of the boundary modulo the two elements
  have hcyc : ∀ g : P, ∃ k : ℤ, ((π x * π y) ^ k)⁻¹ * π g ∈ N := by
    let ψ : P →* Q ⧸ N := (QuotientGroup.mk' N).comp π
    let t : Q ⧸ N := QuotientGroup.mk (π x * π y)
    have htop : ⊤ ≤ (Subgroup.zpowers t).comap ψ := by
      rw [← hP.closure_eq, Subgroup.closure_le]
      have hX : ψ x = t ^ i := ((QuotientGroup.eq (s := N)).2 hi).symm.trans
        (QuotientGroup.mk_pow N _ i)
      have hY : ψ y = (ψ x)⁻¹ * t := by
        show ((π y : Q) : Q ⧸ N) = _
        simp [ψ, t]
      rintro _ (rfl | rfl | rfl)
      · exact ⟨i, by simp [hX]⟩
      · rw [SetLike.mem_coe, Subgroup.mem_comap, hY, hX]
        exact mul_mem (inv_mem (pow_mem (Subgroup.mem_zpowers t) i)) (Subgroup.mem_zpowers t)
      · exact ⟨0, by simp [ψ, hπh]⟩
    intro g
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (htop (Subgroup.mem_top g))
    refine ⟨k, QuotientGroup.eq.1 ?_⟩
    rw [QuotientGroup.mk_zpow]
    exact hk
  -- the boundary element of the kernel
  have hval : ∀ (g e : P) (k m : ℤ), e ∈ E → g = (x * y) ^ k * e * h ^ m →
      (θ g).toAdd = k * U + m * H := by
    intro g e k m he hge
    have : θ e = 1 := hEle he
    simp [hge, this, map_zpow, hU, hH]
  have hHL : H = (L : ℤ) ∨ H = -(L : ℤ) := by
    have hLN : ((π x * π y) ^ (0 : ℤ))⁻¹ * π ((x * y) ^ L) ∈ N := by
      rw [zpow_zero, inv_one, one_mul, map_pow, map_mul, hcomm]
      refine hNn.conj_mem _ ?_ v
      rw [commutatorElement_def]
      have a₁ : π e₁ ∈ N := Subgroup.subset_closure (Or.inl rfl)
      have a₂ : π e₂ ∈ N := Subgroup.subset_closure (Or.inr rfl)
      exact mul_mem (mul_mem (mul_mem a₁ a₂) (inv_mem a₁)) (inv_mem a₂)
    obtain ⟨e, he, m, hm⟩ := hlift 0 _ hLN
    have h0 := hval _ _ _ _ he hm
    have hHdvd : H ∣ (L : ℤ) := hu.symm.dvd_of_dvd_mul_right ⟨m, by
      rw [map_pow, toAdd_pow, nsmul_eq_mul] at h0
      linarith⟩
    rcases Int.natAbs_eq_natAbs_iff.1 (Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.2 hHdvd)
      (Int.natAbs_dvd_natAbs.2 hL)) with e' | e'
    · exact Or.inl e'
    · exact Or.inr e'
  set w₀ := (x * y) ^ H * (h ^ U)⁻¹ with hw₀
  have hθw : θ w₀ = 1 := Multiplicative.toAdd.injective <| by
    simp [hw₀, map_zpow, hU, hH]; ring
  obtain ⟨s, hπw⟩ : ∃ s : ℤ, π w₀ = v * ⁅π e₁, π e₂⁆ ^ s * v⁻¹ := by
    have hπ : π w₀ = (π x * π y) ^ H := by simp [hw₀, map_zpow, hπh]
    rcases hHL with e | e
    · exact ⟨1, by rw [hπ, e, zpow_natCast, hcomm, zpow_one]⟩
    · refine ⟨-1, ?_⟩
      rw [hπ, e, zpow_neg, zpow_natCast, hcomm, zpow_neg_one]
      group
  obtain ⟨w, rfl⟩ := hsurj v
  have hw : w₀ = w * ⁅e₁, e₂⁆ ^ s * w⁻¹ := by
    refine eq_of_proj_eq hker hh hθw ?_ (by rw [hπw]; simp [map_commutatorElement, map_zpow])
    simp [map_commutatorElement, map_zpow, h₁, h₂]
  have hw₀E : w₀ ∈ E := by
    have hN' : π w₀ ∈ N := by
      rw [hπw]
      refine hNn.conj_mem _ (zpow_mem ?_ s) _
      rw [commutatorElement_def]
      have a₁ : π e₁ ∈ N := Subgroup.subset_closure (Or.inl rfl)
      have a₂ : π e₂ ∈ N := Subgroup.subset_closure (Or.inr rfl)
      exact mul_mem (mul_mem (mul_mem a₁ a₂) (inv_mem a₁)) (inv_mem a₂)
    obtain ⟨e, he, hπe⟩ := Subgroup.mem_map.1 (hmap.ge hN')
    rwa [eq_of_proj_eq hker hh hθw (hEle he) hπe.symm]
  have hcen : ∀ (g : P) (m : ℤ), g * h ^ m = h ^ m * g := fun g m =>
    ((hP.commute_fibre g).zpow_right m).eq
  have hwpow : ∀ l : ℤ, (x * y) ^ (H * l) * (h ^ (U * l))⁻¹ = w₀ ^ l := by
    intro l
    rw [hw₀, Commute.mul_zpow (((hP.commute_fibre (x * y)).zpow_zpow H U).inv_right) l, zpow_mul,
      inv_zpow, zpow_mul]
  have hsplit : ∀ k m : ℤ, k * U + m * H = 0 → ∃ l : ℤ, k = H * l ∧ m = -(U * l) := by
    intro k m h0
    obtain ⟨l, rfl⟩ : H ∣ k := hu.symm.dvd_of_dvd_mul_right ⟨-m, by linarith⟩
    have hH0 : H ≠ 0 := fun e => hh (toAdd_eq_zero.1 e)
    exact ⟨l, rfl, mul_left_cancel₀ hH0 (by linarith)⟩
  refine ⟨le_antisymm (fun g hg => ?_) hEle, fun z hz hθz => ?_⟩
  · obtain ⟨k, hk⟩ := hcyc g
    obtain ⟨e, he, m, rfl⟩ := hlift k g hk
    have h0 := hval _ e k m he rfl
    rw [MonoidHom.mem_ker.1 hg, toAdd_one] at h0
    obtain ⟨l, rfl, rfl⟩ := hsplit k m h0.symm
    rw [mul_assoc, hcen e, zpow_neg, ← mul_assoc, hwpow]
    exact mul_mem (zpow_mem hw₀E l) he
  · obtain ⟨k, m, rfl⟩ : ∃ k m : ℤ, (x * y) ^ k * h ^ m = z := by
      clear hθz
      induction hz using Subgroup.closure_induction with
      | mem u hu =>
        rcases hu with rfl | hu
        · exact ⟨1, 0, by simp⟩
        · exact ⟨0, 1, by simp [Set.mem_singleton_iff.1 hu]⟩
      | one => exact ⟨0, 0, by simp⟩
      | mul u u' _ _ hu hu' =>
        obtain ⟨⟨k, m, rfl⟩, k', m', rfl⟩ := hu, hu'
        refine ⟨k + k', m + m', ?_⟩
        rw [zpow_add, zpow_add]
        exact ((hP.commute_fibre (x * y)).zpow_zpow k' m).mul_mul_mul_comm _ _
      | inv u _ hu =>
        obtain ⟨k, m, rfl⟩ := hu
        refine ⟨-k, -m, ?_⟩
        rw [mul_inv_rev, zpow_neg, zpow_neg, ← zpow_neg h, hcen]
    have h0 : k * U + m * H = 0 := by
      have := congrArg Multiplicative.toAdd hθz
      simpa [map_zpow, hU, hH] using this
    obtain ⟨l, rfl, rfl⟩ := hsplit k m h0
    refine ⟨w, s * l, ?_⟩
    rw [zpow_neg, hwpow, hw, conj_zpow, zpow_mul]

set_option linter.unusedSimpArgs false in
/-- **The boundary in the kernel, for the three pairs of cones in order.** -/
theorem exists_witness (hP : IsTwoConeGroup q r a b x y h)
    (hc : q = 2 ∧ r = 3 ∨ q = 3 ∧ r = 3 ∨ q = 2 ∧ r = 4) (ha : IsCoprime (q : ℤ) a)
    (hb : IsCoprime (r : ℤ) b) {θ : P →* Multiplicative ℤ} (hh : θ h ≠ 1)
    (hu : IsCoprime (θ (x * y)).toAdd (θ h).toAdd) :
    ∃ e₁ e₂ : P, θ.ker = Subgroup.closure {e₁, e₂} ∧
      ∀ z ∈ Subgroup.closure {x * y, h}, θ z = 1 →
        ∃ (w : P) (n : ℤ), z = w * ⁅e₁, e₂⁆ ^ n * w⁻¹ := by
  obtain ⟨π, -, -, hπh, hsurj, hker⟩ := hP.exists_proj
  set X := π x with hX
  set Y := π y with hY
  set tx := (θ x).toAdd with htx
  set ty := (θ y).toAdd with hty
  set H := (θ h).toAdd with hH
  have hU : (θ (x * y)).toAdd = tx + ty := by simp [htx, hty]
  have relx : (q : ℤ) * tx + a * H = 0 := by
    have := congrArg (fun g => (θ g).toAdd) hP.rel_left
    simpa [map_mul, map_pow, map_zpow] using this
  have rely : (r : ℤ) * ty + b * H = 0 := by
    have := congrArg (fun g => (θ g).toAdd) hP.rel_right
    simpa [map_mul, map_pow, map_zpow] using this
  have hqH : (q : ℤ) ∣ H := ha.dvd_of_dvd_mul_left ⟨-tx, by linarith⟩
  have hrH : (r : ℤ) ∣ H := hb.dvd_of_dvd_mul_left ⟨-ty, by linarith⟩
  have hxq : X ^ q = 1 := by simpa [hπh] using congrArg π hP.rel_left
  have hyr : Y ^ r = 1 := by simpa [hπh] using congrArg π hP.rel_right
  have hcom : ∀ u v : P, θ ⁅u, v⁆ = 1 := fun u v => by
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]
  have hsub : ∀ {S : Subgroup (Monoid.CoprodI (ConeFactor q r))} {g : _}
      (t : Monoid.CoprodI (ConeFactor q r)), t = g → t ∈ S → g ∈ S := fun t e ht => e ▸ ht
  have hzero : ∀ (u : P) (d : ℤ), (θ u).toAdd + d * H = 0 → θ (u * h ^ d) = 1 := fun u d e => by
    apply Multiplicative.toAdd.injective
    simpa [map_zpow] using e
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- the cones two and three
    have hxx : X * X = 1 := by rw [← pow_two]; exact hxq
    have hxi : X⁻¹ = X := inv_eq_of_mul_eq_one_left hxx
    have hxg : ∀ g, X * (X * g) = g := fun g => by rw [← mul_assoc, hxx, one_mul]
    have hyy : Y * (Y * Y) = 1 := by rw [← mul_assoc, ← pow_two, ← pow_succ]; exact hyr
    have hyi : Y⁻¹ = Y * Y := (eq_inv_of_mul_eq_one_right hyy).symm
    have hyg : ∀ g, Y * (Y * (Y * g)) = g := fun g => by
      rw [← mul_assoc Y Y g, ← mul_assoc, hyy, one_mul]
    refine ⟨⁅x, y ^ 2⁆, ⁅x, y⁆, exists_zpow_commutator_of_witness hP two_pos three_pos hsurj hπh
      hker hh hu (hcom _ _) (hcom _ _) ?_ ?_ ?_ ?_ (i := 3) ?_ (L := 6) ?_
      (v := (X * Y * X)⁻¹) ?_⟩
    all_goals try simp only [map_commutatorElement, map_pow, ← hX, ← hY]
    · refine hsub ((⁅X, Y ^ 2⁆ : _)⁻¹) ?_ (inv_mem (Subgroup.subset_closure (Or.inl rfl)))
      simp only [commutatorElement_def, mul_inv_rev, inv_inv, hxi, hyi, pow_succ, pow_zero,
        one_mul, mul_one, mul_assoc, hxg, hyg, hxx, hyy]
    · refine hsub ((⁅X, Y⁆ : _)⁻¹) ?_ (inv_mem (Subgroup.subset_closure (Or.inr rfl)))
      simp only [commutatorElement_def, mul_inv_rev, inv_inv, hxi, hyi, pow_succ, pow_zero,
        one_mul, mul_one, mul_assoc, hxg, hyg, hxx, hyy]
    · refine hsub ((⁅X, Y⁆ : _)⁻¹) ?_ (inv_mem (Subgroup.subset_closure (Or.inr rfl)))
      simp only [commutatorElement_def, mul_inv_rev, inv_inv, hxi, hyi, pow_succ, pow_zero,
        one_mul, mul_one, mul_assoc, hxg, hyg, hxx, hyy]
    · refine hsub ((⁅X, Y⁆ : _)⁻¹ * ⁅X, Y ^ 2⁆) ?_ (mul_mem
        (inv_mem (Subgroup.subset_closure (Or.inr rfl))) (Subgroup.subset_closure (Or.inl rfl)))
      simp only [commutatorElement_def, mul_inv_rev, inv_inv, hxi, hyi, pow_succ, pow_zero,
        one_mul, mul_one, mul_assoc, hxg, hyg, hxx, hyy]
    · refine hsub ((⁅X, Y ^ 2⁆ : _)⁻¹ * ⁅X, Y⁆) ?_ (mul_mem
        (inv_mem (Subgroup.subset_closure (Or.inl rfl))) (Subgroup.subset_closure (Or.inr rfl)))
      simp only [commutatorElement_def, mul_inv_rev, inv_inv, hxi, hyi, pow_succ, pow_zero,
        one_mul, mul_one, mul_assoc, hxg, hyg, hxx, hyy]
    · obtain ⟨m, hm⟩ := hqH
      obtain ⟨n, hn⟩ := hrH
      exact ⟨m - n, by push_cast at hm hn ⊢; omega⟩
    · simp only [commutatorElement_def, mul_inv_rev, inv_inv, hxi, hyi, pow_succ, pow_zero,
        one_mul, mul_one, mul_assoc, hxg, hyg, hxx, hyy]
  · -- the cones three and three
    have hxx : X * (X * X) = 1 := by rw [← mul_assoc, ← pow_two, ← pow_succ]; exact hxq
    have hxi : X⁻¹ = X * X := (eq_inv_of_mul_eq_one_right hxx).symm
    have hxg : ∀ g, X * (X * (X * g)) = g := fun g => by
      rw [← mul_assoc X X g, ← mul_assoc, hxx, one_mul]
    have hyy : Y * (Y * Y) = 1 := by rw [← mul_assoc, ← pow_two, ← pow_succ]; exact hyr
    have hyi : Y⁻¹ = Y * Y := (eq_inv_of_mul_eq_one_right hyy).symm
    have hyg : ∀ g, Y * (Y * (Y * g)) = g := fun g => by
      rw [← mul_assoc Y Y g, ← mul_assoc, hyy, one_mul]
    obtain ⟨d, hd⟩ : ∃ d : ℤ, tx + 2 * ty + d * H = 0 := by
      obtain ⟨m, hm⟩ := hqH
      push_cast at hm relx rely
      have h1 : tx = -(a * m) := by
        rw [hm] at relx
        linarith
      have h2 : ty = -(b * m) := by
        rw [hm] at rely
        linarith
      have hm1 : m ∣ tx + ty := ⟨-a - b, by rw [h1, h2]; ring⟩
      have hunit : IsUnit m :=
        (hU ▸ hu).isUnit_of_dvd' hm1 ⟨3, by rw [hm]; ring⟩
      have h3 : ¬(3 : ℤ) ∣ a + b := by
        rintro ⟨k, hk⟩
        have : IsUnit (3 : ℤ) := (hU ▸ hu).isUnit_of_dvd'
          ⟨-(k * m), by rw [h1, h2]; linear_combination -m * hk⟩ ⟨m, by rw [hm]⟩
        exact absurd this (by decide)
      have hab : ∀ k : ℤ, IsCoprime (3 : ℤ) k → ¬(3 : ℤ) ∣ k := fun k hk hd =>
        absurd (hk.isUnit_of_dvd' dvd_rfl hd) (by decide)
      have := hab a (by exact_mod_cast ha)
      have := hab b (by exact_mod_cast hb)
      obtain ⟨k, hk⟩ : (3 : ℤ) ∣ a + 2 * b := by
        have ra : a % 3 = 1 ∨ a % 3 = 2 := by omega
        have rb : b % 3 = 1 ∨ b % 3 = 2 := by omega
        rcases ra with ra | ra <;> rcases rb with rb | rb <;> omega
      exact ⟨k, by rw [h1, h2, hm]; linear_combination -m * hk⟩
    refine ⟨x * y ^ 2 * h ^ d, y ^ 2 * x * h ^ d, exists_zpow_commutator_of_witness hP three_pos
      three_pos hsurj hπh hker hh hu (hzero _ _ ?_) (hzero _ _ ?_) ?_ ?_ ?_ ?_ (i := 2) ?_
      (L := 3) ?_ (v := 1) ?_⟩
    · simpa [← htx, ← hty] using hd
    · simpa [← htx, ← hty, add_comm] using hd
    all_goals try simp only [map_mul, map_pow, map_zpow, hπh, one_zpow, mul_one, ← hX, ← hY]
    · refine hsub ((Y ^ 2 * X)⁻¹ * (X * Y ^ 2)⁻¹) ?_ (mul_mem
        (inv_mem (Subgroup.subset_closure (Or.inr rfl)))
        (inv_mem (Subgroup.subset_closure (Or.inl rfl))))
      simp only [mul_inv_rev, inv_inv, hxi, hyi, pow_succ, pow_zero,
        one_mul, mul_one, mul_assoc, hxg, hyg, hxx, hyy]
    · refine hsub (X * Y ^ 2) ?_ (Subgroup.subset_closure (Or.inl rfl))
      simp only [mul_inv_rev, inv_inv, hxi, hyi, pow_succ, pow_zero,
        one_mul, mul_one, mul_assoc, hxg, hyg, hxx, hyy]
    · refine hsub ((X * Y ^ 2)⁻¹ * (Y ^ 2 * X)⁻¹) ?_ (mul_mem
        (inv_mem (Subgroup.subset_closure (Or.inl rfl)))
        (inv_mem (Subgroup.subset_closure (Or.inr rfl))))
      simp only [mul_inv_rev, inv_inv, hxi, hyi, pow_succ, pow_zero,
        one_mul, mul_one, mul_assoc, hxg, hyg, hxx, hyy]
    · refine hsub (X * Y ^ 2) ?_ (Subgroup.subset_closure (Or.inl rfl))
      simp only [mul_inv_rev, inv_inv, hxi, hyi, pow_succ, pow_zero,
        one_mul, mul_one, mul_assoc, hxg, hyg, hxx, hyy]
    · refine hsub (Y ^ 2 * X * (X * Y ^ 2)) ?_ (mul_mem (Subgroup.subset_closure (Or.inr rfl))
        (Subgroup.subset_closure (Or.inl rfl)))
      simp only [mul_inv_rev, inv_inv, hxi, hyi, pow_succ, pow_zero,
        one_mul, mul_one, mul_assoc, hxg, hyg, hxx, hyy]
    · exact_mod_cast hqH
    · simp only [commutatorElement_def, mul_inv_rev, inv_inv, inv_one, hxi, hyi, pow_succ,
        pow_zero, one_mul, mul_one, mul_assoc, hxg, hyg, hxx, hyy]
  · -- the cones two and four
    have hxx : X * X = 1 := by rw [← pow_two]; exact hxq
    have hxi : X⁻¹ = X := inv_eq_of_mul_eq_one_left hxx
    have hxg : ∀ g, X * (X * g) = g := fun g => by rw [← mul_assoc, hxx, one_mul]
    have hyy : Y * (Y * (Y * Y)) = 1 := by
      rw [← mul_assoc, ← mul_assoc, ← pow_two, ← pow_succ, ← pow_succ]
      exact hyr
    have hyi : Y⁻¹ = Y * (Y * Y) := (eq_inv_of_mul_eq_one_right hyy).symm
    have hyg : ∀ g, Y * (Y * (Y * (Y * g))) = g := fun g => by
      have := congrArg (· * g) hyy
      simpa only [mul_assoc, one_mul] using this
    obtain ⟨d, hd⟩ : ∃ d : ℤ, tx + 2 * ty + d * H = 0 := by
      have ha' : IsCoprime (2 : ℤ) a := by exact_mod_cast ha
      have hb' : IsCoprime (2 : ℤ) b :=
        (show IsCoprime (4 : ℤ) b by exact_mod_cast hb).of_isCoprime_of_dvd_left ⟨2, rfl⟩
      have h2 : ∀ k : ℤ, IsCoprime (2 : ℤ) k → ¬(2 : ℤ) ∣ k := fun k hk hd =>
        absurd (hk.isUnit_of_dvd' dvd_rfl hd) (by decide)
      have := h2 a ha'
      have := h2 b hb'
      obtain ⟨k, hk⟩ : (2 : ℤ) ∣ a + b := by omega
      push_cast at relx rely
      exact ⟨k, by linarith [mul_comm k H, congrArg (· * H) hk, relx, rely]⟩
    refine ⟨y * x * y * h ^ d, x * y ^ 2 * h ^ d, exists_zpow_commutator_of_witness hP two_pos
      four_pos hsurj hπh hker hh hu (hzero _ _ ?_) (hzero _ _ ?_) ?_ ?_ ?_ ?_ (i := 2) ?_
      (L := 4) ?_ (v := X) ?_⟩
    · simp [← htx, ← hty]; linarith
    · simpa [← htx, ← hty] using hd
    all_goals try simp only [map_mul, map_pow, map_zpow, hπh, one_zpow, mul_one, ← hX, ← hY]
    · refine hsub (X * Y ^ 2 * (Y * X * Y)⁻¹ * (X * Y ^ 2)⁻¹) ?_ (mul_mem (mul_mem
        (Subgroup.subset_closure (Or.inr rfl)) (inv_mem (Subgroup.subset_closure (Or.inl rfl))))
        (inv_mem (Subgroup.subset_closure (Or.inr rfl))))
      simp only [mul_inv_rev, inv_inv, hxi, hyi, pow_succ, pow_zero,
        one_mul, mul_one, mul_assoc, hxg, hyg, hxx, hyy]
    · refine hsub ((X * Y ^ 2)⁻¹) ?_ (inv_mem (Subgroup.subset_closure (Or.inr rfl)))
      simp only [mul_inv_rev, inv_inv, hxi, hyi, pow_succ, pow_zero,
        one_mul, mul_one, mul_assoc, hxg, hyg, hxx, hyy]
    · refine hsub ((X * Y ^ 2)⁻¹) ?_ (inv_mem (Subgroup.subset_closure (Or.inr rfl)))
      simp only [mul_inv_rev, inv_inv, hxi, hyi, pow_succ, pow_zero,
        one_mul, mul_one, mul_assoc, hxg, hyg, hxx, hyy]
    · refine hsub (Y * X * Y) ?_ (Subgroup.subset_closure (Or.inl rfl))
      simp only [mul_inv_rev, inv_inv, hxi, hyi, pow_succ, pow_zero,
        one_mul, mul_one, mul_assoc, hxg, hyg, hxx, hyy]
    · refine hsub ((Y * X * Y)⁻¹) ?_ (inv_mem (Subgroup.subset_closure (Or.inl rfl)))
      simp only [mul_inv_rev, inv_inv, hxi, hyi, pow_succ, pow_zero,
        one_mul, mul_one, mul_assoc, hxg, hyg, hxx, hyy]
    · exact_mod_cast hrH
    · simp only [commutatorElement_def, mul_inv_rev, inv_inv, hxi, hyi, pow_succ, pow_zero,
        one_mul, mul_one, mul_assoc, hxg, hyg, hxx, hyy]

/-- **The boundary elements of the kernel are powers of the commutator of a free basis**, up to
conjugation. -/
theorem exists_conj_eq_commutator_zpow (hP : IsTwoConeGroup q r a b x y h)
    (hc : (q = 2 ∧ r = 3 ∨ q = 3 ∧ r = 2) ∨ (q = 3 ∧ r = 3) ∨ (q = 2 ∧ r = 4 ∨ q = 4 ∧ r = 2))
    (ha : IsCoprime (q : ℤ) a) (hb : IsCoprime (r : ℤ) b) {θ : P →* Multiplicative ℤ}
    (hh : θ h ≠ 1) (hu : IsCoprime (θ (x * y)).toAdd (θ h).toAdd) {g₁ g₂ : P}
    (hfree : Injective (lift ![g₁, g₂])) (hK : θ.ker = Subgroup.closure {g₁, g₂}) {z : P}
    (hz : z ∈ Subgroup.closure {x * y, h}) (hθz : θ z = 1) (c : P) :
    ∃ d ∈ θ.ker, ∃ n : ℤ, c * z * c⁻¹ = d * ⁅g₁, g₂⁆ ^ n * d⁻¹ := by
  -- the statement in either order of the cones
  obtain ⟨e₁, e₂, hker, hform⟩ : ∃ e₁ e₂ : P, θ.ker = Subgroup.closure {e₁, e₂} ∧
      ∀ z ∈ Subgroup.closure {x * y, h}, θ z = 1 →
        ∃ (w : P) (n : ℤ), z = w * ⁅e₁, e₂⁆ ^ n * w⁻¹ := by
    have hs : q = 3 ∧ r = 2 ∨ q = 4 ∧ r = 2 → r = 2 ∧ q = 3 ∨ r = 3 ∧ q = 3 ∨ r = 2 ∧ q = 4 := by
      omega
    by_cases hord : q = 3 ∧ r = 2 ∨ q = 4 ∧ r = 2
    · obtain ⟨e₁, e₂, hker, hform⟩ := hP.symm.exists_witness (hs hord) hb ha hh
        (by rwa [map_mul, mul_comm, ← map_mul])
      refine ⟨e₁, e₂, hker, fun z hz hθz => ?_⟩
      have hz' : x⁻¹ * z * x ∈ Subgroup.closure {y * x, h} := by
        have hle : Subgroup.closure {x * y, h} ≤
            (Subgroup.closure {y * x, h}).comap (MulAut.conj x⁻¹).toMonoidHom := by
          rw [Subgroup.closure_le]
          rintro u (rfl | hu')
          · refine Subgroup.subset_closure (Or.inl ?_)
            simp
          · refine Subgroup.subset_closure (Or.inr ?_)
            have := (hP.commute_fibre x⁻¹).eq
            simp [Set.mem_singleton_iff.1 hu', this, mul_assoc]
        simpa using hle hz
      obtain ⟨w, n, hw⟩ := hform _ hz' (by simp [hθz])
      refine ⟨x * w, n, ?_⟩
      rw [show x * w * ⁅e₁, e₂⁆ ^ n * (x * w)⁻¹ = x * (w * ⁅e₁, e₂⁆ ^ n * w⁻¹) * x⁻¹ by group,
        ← hw]
      group
    · exact hP.exists_witness (by omega) ha hb hh hu
  have hmem : ∀ g ∈ ({g₁, g₂} : Set P), g ∈ θ.ker := fun g hg => hK ▸ Subgroup.subset_closure hg
  obtain ⟨d, -, s, hd⟩ := exists_conj_commutator_of_le_closure hfree
    (hK ▸ hker ▸ Subgroup.subset_closure (Or.inl rfl) : e₁ ∈ Subgroup.closure {g₁, g₂})
    (hK ▸ hker ▸ Subgroup.subset_closure (Or.inr rfl) : e₂ ∈ Subgroup.closure {g₁, g₂})
    (by rw [← hK, hker])
  obtain ⟨w, n, hw⟩ := hform z hz hθz
  -- the conjugate of the basis is a basis of the kernel
  set k := c * w * d
  have hk : ∀ g, k * g * k⁻¹ ∈ θ.ker ↔ g ∈ θ.ker := fun g => by simp [MonoidHom.mem_ker]
  have hconj : lift ![k * g₁ * k⁻¹, k * g₂ * k⁻¹] =
      (MulAut.conj k).toMonoidHom.comp (lift ![g₁, g₂]) :=
    FreeGroup.ext_hom _ _ fun i => by fin_cases i <;> simp
  have hle : θ.ker ≤ Subgroup.closure {k * g₁ * k⁻¹, k * g₂ * k⁻¹} := by
    intro g hg
    have h1 : k⁻¹ * g * k ∈ θ.ker := by simpa [MonoidHom.mem_ker] using hg
    rw [hK] at h1
    have := Subgroup.mem_map_of_mem (MulAut.conj k).toMonoidHom h1
    rw [MonoidHom.map_closure, Set.image_pair] at this
    simpa [mul_assoc] using this
  obtain ⟨d', hd', s', hd''⟩ := exists_conj_commutator_of_le_closure hfree
    (hK.le ((hk g₁).2 (hmem _ (Or.inl rfl)))) (hK.le ((hk g₂).2 (hmem _ (Or.inr rfl))))
    (hK ▸ hle)
  refine ⟨d', hK ▸ hd', s' * (s * n), ?_⟩
  have he : k * ⁅g₁, g₂⁆ * k⁻¹ = ⁅k * g₁ * k⁻¹, k * g₂ * k⁻¹⁆ :=
    conjugate_commutatorElement g₁ g₂ k
  calc c * z * c⁻¹ = k * ⁅g₁, g₂⁆ ^ (s * n) * k⁻¹ := by
        rw [hw, hd, conj_zpow, ← zpow_mul]
        simp [k, mul_assoc]
    _ = d' * ⁅g₁, g₂⁆ ^ (s' * (s * n)) * d'⁻¹ := by
        rw [← conj_zpow, he, hd'', conj_zpow, ← zpow_mul]

/-- **The boundary element is trivial** if its image has finite order and that of the commutator
of the basis has not. -/
theorem eq_one_of_isOfFinOrder_map (hP : IsTwoConeGroup q r a b x y h)
    (hc : (q = 2 ∧ r = 3 ∨ q = 3 ∧ r = 2) ∨ (q = 3 ∧ r = 3) ∨ (q = 2 ∧ r = 4 ∨ q = 4 ∧ r = 2))
    (ha : IsCoprime (q : ℤ) a) (hb : IsCoprime (r : ℤ) b) {θ : P →* Multiplicative ℤ}
    (hh : θ h ≠ 1) (hu : IsCoprime (θ (x * y)).toAdd (θ h).toAdd) {g₁ g₂ : P}
    (hfree : Injective (lift ![g₁, g₂])) (hK : θ.ker = Subgroup.closure {g₁, g₂}) {z c : P}
    (hz : c * z * c⁻¹ ∈ Subgroup.closure {x * y, h}) (hθz : θ z = 1) {Q : Type v} [Group Q]
    (π : P →* Q) (hinf : ¬IsOfFinOrder ⁅π g₁, π g₂⁆) (hfin : IsOfFinOrder (π z)) : z = 1 := by
  obtain ⟨d, -, n, hn⟩ := hP.exists_conj_eq_commutator_zpow hc ha hb hh hu hfree hK hz
    (by simp [hθz]) c⁻¹
  have hn' : z = d * ⁅g₁, g₂⁆ ^ n * d⁻¹ := by
    rw [← hn]
    group
  suffices n = 0 by simp [hn', this]
  by_contra hne
  refine hinf ?_
  have h1 : IsOfFinOrder (⁅π g₁, π g₂⁆ ^ n) := by
    rw [← map_commutatorElement, ← map_zpow]
    have := (MulAut.conj (π d)⁻¹).toMonoidHom.isOfFinOrder hfin
    simpa [hn', mul_assoc] using this
  obtain ⟨k, hk, h2⟩ := isOfFinOrder_iff_zpow_eq_one.1 h1
  exact isOfFinOrder_iff_zpow_eq_one.2 ⟨n * k, mul_ne_zero hne hk, by rw [zpow_mul, h2]⟩

end IsTwoConeGroup

end Manifold3
