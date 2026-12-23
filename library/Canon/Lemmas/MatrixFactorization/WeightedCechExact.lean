/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.WeightedCechLeading

/-!
# Maps of modules with weights whose cone is exact

Let a map of modules with weights commute with the differentials, which square to zero, and send
the vectors of each weight that occurs to those of a weight that goes with it, maybe for another
monoid.  If the cone of the map is exact in these weights, the map is bijective on the Čech
homology: a pair that the cone kills is cleared one set of indices after the other, in the
sections of its weight.  When the map shifts all weights by a character it is enough that the cone
is exact on the modules themselves.  This contains the inclusions with exact quotient and the
surjections with exact kernel.

## Main results

* `LocalizedCech.WeightedModule.exists_cone_primitive`: the Čech complex of the cone is exact.
* `LocalizedCech.WeightedModule.IsExactConeOn.nonempty_homology_equiv`,
  `LocalizedCech.WeightedModule.nonempty_homology_equiv_of_exact_cone`: the homologies agree.
-/

noncomputable section

open Finset MatrixFactorization MvPolynomial

namespace LocalizedCech

namespace WeightedModule

variable {ι : Type} [LinearOrder ι] {Γ Γ' : Type*} [CommMonoid Γ] [CommMonoid Γ']
  {χ : ι → Γ →* ℂˣ} {δ : Γ →* ℂˣ} {χ' : ι → Γ' →* ℂˣ} {δ' : Γ' →* ℂˣ}
  {A : WeightedModule χ δ} {B : WeightedModule χ' δ'}
  {f : A.carrier →ₗ[MvPolynomial ι ℂ] B.carrier}

variable (f) in
/-- Every pair killed by the cone of a map is one of its boundaries. -/
def IsExactCone : Prop :=
  ∀ a b, A.differential a = 0 → f a = B.differential b →
    ∃ a' b', A.differential a' = a ∧ f a' + B.differential b' = b

variable (f) in
/-- In the weights used by the sections of the weight `c` on `I` and their shifts by the
differential, the map goes to those used for `c'` and its cone is exact. -/
def IsExactConeOn (I : Finset ι) (c : Γ →* ℂˣ) (c' : Γ' →* ℂˣ) : Prop :=
  ∀ J ∈ cover I, ∀ (j : ℤ) (k : ℕ),
    Set.MapsTo f (A.weightSpace (c * δ ^ j * weightProd χ J ^ k))
      (B.weightSpace (c' * δ' ^ j * weightProd χ' J ^ k)) ∧
    ∀ a ∈ A.weightSpace (c * δ ^ j * weightProd χ J ^ k),
      ∀ b ∈ B.weightSpace (c' * δ' ^ (j + 1) * weightProd χ' J ^ k),
        A.differential a = 0 → f a = B.differential b →
          ∃ a' ∈ A.weightSpace (c * δ ^ (j + 1) * weightProd χ J ^ k),
            ∃ b' ∈ B.weightSpace (c' * δ' ^ (j + 2) * weightProd χ' J ^ k),
              A.differential a' = a ∧ f a' + B.differential b' = b

omit [LinearOrder ι] in
/-- The differential intertwines up to the inverse of its character. -/
theorem intertwinesUpTo_differential (M : WeightedModule χ δ) :
    IntertwinesUpTo M.action M.action δ⁻¹ (M.differential.restrictScalars ℂ) := fun s m => by
  rw [LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply, M.differential_action,
    smul_smul]
  simp [(δ s).ne_zero]

variable {I : Finset ι} {c : Γ →* ℂˣ} {c' : Γ' →* ℂˣ}

omit [LinearOrder ι] in
theorem IsExactConeOn.shift (h : IsExactConeOn f I c c') (i : ℤ) :
    IsExactConeOn f I (c * δ ^ i) (c' * δ' ^ i) := fun J hJ j k => by
  obtain ⟨h₁, h₂⟩ := h J hJ (i + j) k
  have e₁ : ∀ j, c * δ ^ i * δ ^ j = c * δ ^ (i + j) := fun j =>
    MonoidHom.ext fun s => by simp [zpow_add, mul_assoc]
  have e₂ : ∀ j, c' * δ' ^ i * δ' ^ j = c' * δ' ^ (i + j) := fun j =>
    MonoidHom.ext fun s => by simp [zpow_add, mul_assoc]
  rw [e₁, e₁, e₂, e₂, e₂, ← add_assoc, ← add_assoc]
  exact ⟨h₁, h₂⟩

omit [LinearOrder ι] in
theorem IsExactConeOn.shift_one (h : IsExactConeOn f I c c') :
    IsExactConeOn f I (c * δ) (c' * δ') := by
  have h₁ := h.shift 1
  rwa [show c * δ ^ (1 : ℤ) = c * δ from MonoidHom.ext fun s => by simp,
    show c' * δ' ^ (1 : ℤ) = c' * δ' from MonoidHom.ext fun s => by simp] at h₁

theorem IsExactConeOn.cochainMap_mem_graded (h : IsExactConeOn f I c c') {x : A.Cochain}
    (hx : x ∈ A.graded I c) : cochainMap f x ∈ B.graded I c' := by
  refine ⟨fun J hJ => by rw [cochainMap_apply, hx.1 J hJ, map_zero], fun J => ?_⟩
  by_cases hJ : J ∈ cover I
  · obtain ⟨k, m, hm, hk⟩ := hx.2 J
    refine ⟨k, f m, ?_, by rw [cochainMap_apply, ← map_smul, hk, localMap_toLocal]⟩
    exact B.weightSpace_congr (fun s => by simp) ((h J hJ J.card k).1
      (A.weightSpace_congr (fun s => by simp) hm))
  · rw [cochainMap_apply, hx.1 J hJ, map_zero]
    exact Submodule.zero_mem _

/-- A pair of sections of the weights in question that the cone kills is a boundary of such
sections. -/
theorem exists_local_primitive (h : IsExactConeOn f I c c') {J : Finset ι} (hJ : J ∈ cover I)
    (j : ℤ) {a : A.Local J} (ha : a ∈ A.localWeight J (c * δ ^ j)) {b : B.Local J}
    (hb : b ∈ B.localWeight J (c' * δ' ^ (j + 1))) (ha0 : A.localOp J A.differential a = 0)
    (hab : IsLocalizedModule.map (Submonoid.powers (indexProd J)) (A.toLocal J) (B.toLocal J) f a =
      B.localOp J B.differential b) :
    ∃ a' ∈ A.localWeight J (c * δ ^ (j + 1)), ∃ b' ∈ B.localWeight J (c' * δ' ^ (j + 2)),
      A.localOp J A.differential a' = a ∧
        IsLocalizedModule.map (Submonoid.powers (indexProd J)) (A.toLocal J) (B.toLocal J) f a' +
          B.localOp J B.differential b' = b := by
  obtain ⟨k, m, hm, hk⟩ := ha
  obtain ⟨l, n, hn, hl⟩ := hb
  set P : MvPolynomial ι ℂ := indexProd J with hP
  have hm0 : A.toLocal J (A.differential m) = 0 := by
    rw [← localEnd_apply (fun i => (X i : MvPolynomial ι ℂ)) A.toLocal J A.differential, ← hk,
      map_smul]
    exact (congrArg (P ^ k • ·) ha0).trans (smul_zero _)
  have hmn : B.toLocal J (P ^ l • f m - P ^ k • B.differential n) = 0 := by
    rw [map_sub, map_smul, map_smul, ← localMap_toLocal f J m, ← hk, map_smul, hab,
      ← localEnd_apply (fun i => (X i : MvPolynomial ι ℂ)) B.toLocal J B.differential, ← hl,
      map_smul, smul_comm, sub_self]
  obtain ⟨⟨_, q, rfl⟩, hq⟩ :=
    (IsLocalizedModule.eq_zero_iff (Submonoid.powers P) (A.toLocal J)).1 hm0
  obtain ⟨⟨_, q', rfl⟩, hq'⟩ :=
    (IsLocalizedModule.eq_zero_iff (Submonoid.powers P) (B.toLocal J)).1 hmn
  simp only [Submonoid.smul_def, smul_sub, sub_eq_zero] at hq hq'
  set r := k + l + q + q' with hr
  obtain ⟨a₀, ha₀, b₀, hb₀, hda, hdb⟩ := (h J hJ j r).2 (P ^ (l + q + q') • m)
    (A.weightSpace_congr (fun s => by simp [hr, pow_add, mul_assoc])
      (A.smul_pow_mem_weightSpace J (l + q + q') hm))
    (P ^ (k + q + q') • n)
    (B.weightSpace_congr (fun s => by simp [hr, pow_add, mul_assoc, mul_left_comm])
      (B.smul_pow_mem_weightSpace J (k + q + q') hn))
    (by rw [map_smul, show l + q + q' = l + q' + q by omega, pow_add, mul_smul, hq, smul_zero])
    (by rw [map_smul, map_smul, show l + q + q' = q + (q' + l) by omega,
      show k + q + q' = q + (q' + k) by omega, pow_add, pow_add, pow_add, pow_add, mul_smul,
      mul_smul, mul_smul, mul_smul, hq'])
  obtain ⟨a', ha'⟩ := A.exists_smul_pow_eq J r a₀
  obtain ⟨b', hb'⟩ := B.exists_smul_pow_eq J r b₀
  refine ⟨a', ⟨r, a₀, ha₀, ha'⟩, b', ⟨r, b₀, hb₀, hb'⟩,
    A.smul_pow_injective J r ?_, B.smul_pow_injective J r ?_⟩
  · show P ^ r • _ = P ^ r • a
    rw [← map_smul, ha', localEnd_apply, hda, map_smul, ← hk, smul_smul, ← pow_add]
    congr 2
    omega
  · show P ^ r • _ = P ^ r • b
    rw [smul_add, ← map_smul, ← map_smul, ha', hb', localMap_toLocal, localEnd_apply, ← map_add,
      hdb, map_smul, ← hl, smul_smul, ← pow_add]
    congr 2
    omega

/-- The cover differential squares to zero. -/
theorem coverDifferential_sq (M : WeightedModule χ δ) (hM : M.differential * M.differential = 0)
    {x : M.Cochain} (hx : ∀ J ∉ cover I, x J = 0) :
    M.coverDifferential I (M.coverDifferential I x) = 0 := by
  rw [coverDifferential_coverDifferential (x := 0) (u := 0) (by rw [hM, zero_mul]) hx]
  funext J
  simp [cochainMap_apply]

/-- Where a cochain vanishes on the smaller sets, the differential of the cover is that of the
sections. -/
theorem coverDifferential_apply_of_vanishes (M : WeightedModule χ δ) {x : M.Cochain}
    (hx : ∀ J ∉ cover I, x J = 0) {k : ℕ} (hlow : ∀ J ∈ cover I, J.card < k → x J = 0)
    {J : Finset ι} (hJ : J ∈ cover I) (hk : J.card ≤ k) :
    M.coverDifferential I x J =
      (-1 : MvPolynomial ι ℂ) ^ J.card • M.localOp J M.differential (x J) := by
  rw [coverDifferential_apply, proj_apply_of_mem hJ, LocalizedCech.differential_apply,
    Finset.sum_eq_zero fun i hi => ?_, add_zero]
  have h0 : x (J.erase i) = 0 := by
    by_cases h : J.erase i ∈ cover I
    · exact hlow _ h (by have := Finset.card_erase_lt_of_mem hi; omega)
    · exact hx _ h
  rw [h0, map_zero, smul_zero]

/-- **The Čech complex of an exact cone is exact.** -/
theorem exists_cone_primitive (hA : A.differential * A.differential = 0)
    (hB : B.differential * B.differential = 0) (hex : IsExactConeOn f I c c')
    (hd : ∀ m, f (A.differential m) = B.differential (f m)) {a : A.Cochain}
    (ha : a ∈ A.graded I c)
    {b : B.Cochain} (hb : b ∈ B.graded I (c' * δ')) (ha0 : A.coverDifferential I a = 0)
    (hab : cochainMap f a = B.coverDifferential I b) :
    ∃ a' ∈ A.graded I (c * δ), ∃ b' ∈ B.graded I (c' * δ' * δ'),
      A.coverDifferential I a' = a ∧ cochainMap f a' + B.coverDifferential I b' = b := by
  suffices h : ∀ k, ∃ a' ∈ A.graded I (c * δ), ∃ b' ∈ B.graded I (c' * δ' * δ'),
      ∀ J ∈ cover I, J.card < k → (a - A.coverDifferential I a') J = 0 ∧
        (b - cochainMap f a' - B.coverDifferential I b') J = 0 by
    obtain ⟨a', ha', b', hb', hk⟩ := h (I.card + 1)
    have hout : ∀ J ∉ cover I, (a - A.coverDifferential I a') J = 0 ∧
        (b - cochainMap f a' - B.coverDifferential I b') J = 0 := fun J hJ => by
      simp [ha.1 J hJ, hb.1 J hJ, (A.coverDifferential_mem_graded I ha').1 J hJ,
        (B.coverDifferential_mem_graded I hb').1 J hJ, cochainMap_apply, ha'.1 J hJ]
    have hall : ∀ J, (a - A.coverDifferential I a') J = 0 ∧
        (b - cochainMap f a' - B.coverDifferential I b') J = 0 := fun J => by
      by_cases hJ : J ∈ cover I
      · exact hk J hJ (Nat.lt_succ_of_le (Finset.card_le_card hJ.2))
      · exact hout J hJ
    refine ⟨a', ha', b', hb', funext fun J => (sub_eq_zero.1 (hall J).1).symm, funext fun J => ?_⟩
    have h2 := (hall J).2
    simp only [Pi.sub_apply] at h2
    rw [sub_sub, sub_eq_zero] at h2
    exact h2.symm
  intro k
  induction k with
  | zero => exact ⟨0, zero_mem _, 0, zero_mem _, fun J _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨a', ha', b', hb', hk⟩ := ih
    set r := a - A.coverDifferential I a' with hr
    set s := b - cochainMap f a' - B.coverDifferential I b' with hs
    have hfa : cochainMap f a' ∈ B.graded I (c' * δ') := by
      exact (hex.shift_one).cochainMap_mem_graded ha'
    have hrg : r ∈ A.graded I c := sub_mem ha (A.coverDifferential_mem_graded I ha')
    have hsg : s ∈ B.graded I (c' * δ') :=
      sub_mem (sub_mem hb hfa) (B.coverDifferential_mem_graded I hb')
    have hr0 : A.coverDifferential I r = 0 := by
      rw [hr, map_sub, ha0, coverDifferential_sq A hA ha'.1, sub_self]
    have hrs : cochainMap f r = B.coverDifferential I s := by
      rw [hr, hs, map_sub, hab, cochainMap_coverDifferential hd, map_sub, map_sub,
        coverDifferential_sq B hB hb'.1, sub_zero]
    have hloc : ∀ J, ∃ x : A.Local J, x ∈ A.localWeight J (c * δ * δ ^ J.card) ∧ ∃ y : B.Local J,
        y ∈ B.localWeight J (c' * δ' * δ' * δ' ^ J.card) ∧
        ((J ∉ cover I ∨ J.card ≠ k) → x = 0 ∧ y = 0) ∧ (J ∈ cover I → J.card = k →
          (-1 : MvPolynomial ι ℂ) ^ J.card • A.localOp J A.differential x = r J ∧
          IsLocalizedModule.map (Submonoid.powers (indexProd J)) (A.toLocal J) (B.toLocal J) f x +
            (-1 : MvPolynomial ι ℂ) ^ J.card • B.localOp J B.differential y = s J) := by
      intro J
      by_cases hJ : J ∈ cover I ∧ J.card = k
      swap
      · exact ⟨0, zero_mem _, 0, zero_mem _, fun _ => ⟨rfl, rfl⟩,
          fun h₁ h₂ => absurd ⟨h₁, h₂⟩ hJ⟩
      obtain ⟨hJ, hJk⟩ := hJ
      set σ : MvPolynomial ι ℂ := (-1) ^ J.card with hσ
      have hσσ : σ * σ = 1 := by rw [hσ, ← mul_pow]; simp
      have hd₀ : A.localOp J A.differential (r J) = 0 := by
        have h := coverDifferential_apply_of_vanishes A hrg.1 (fun J' h h' => (hk J' h h').1) hJ
          hJk.le
        rw [hr0, Pi.zero_apply] at h
        rw [← one_smul (MvPolynomial ι ℂ) (A.localOp J A.differential (r J)), ← hσσ, mul_smul, ← h,
          smul_zero]
      have hd₁ :
          IsLocalizedModule.map (Submonoid.powers (indexProd J)) (A.toLocal J) (B.toLocal J) f
          (r J) = σ • B.localOp J B.differential (s J) :=
        (congrFun hrs J).trans (coverDifferential_apply_of_vanishes B hsg.1
          (fun J' h h' => (hk J' h h').2) hJ hJk.le)
      have hσm : σ • r J ∈ A.localWeight J (c * δ ^ J.card) := by
        rcases neg_one_pow_eq_or (MvPolynomial ι ℂ) J.card with h | h <;> rw [hσ, h]
        · rw [one_smul]; exact hrg.2 J
        · rw [neg_one_smul]; exact neg_mem (hrg.2 J)
      obtain ⟨x, hx, y, hy, hxr, hys⟩ := exists_local_primitive hex hJ J.card
        ((congrArg (σ • r J ∈ A.localWeight J ·) (MonoidHom.ext fun s => by simp)).mp hσm)
        (show s J ∈ B.localWeight J (c' * δ' ^ ((J.card : ℤ) + 1)) from
          (congrArg (s J ∈ B.localWeight J ·)
            (MonoidHom.ext fun s => by
              simp [zpow_add_one, mul_assoc, mul_comm, mul_left_comm])).mp (hsg.2 J))
        (by rw [map_smul, hd₀, smul_zero])
        (by rw [map_smul, hd₁, smul_smul, hσσ, one_smul])
      have hy' : σ • y ∈ B.localWeight J (c' * δ' ^ ((J.card : ℤ) + 2)) := by
        rcases neg_one_pow_eq_or (MvPolynomial ι ℂ) J.card with h | h <;> rw [hσ, h]
        · rw [one_smul]; exact hy
        · rw [neg_one_smul]; exact neg_mem hy
      refine ⟨x, (congrArg (x ∈ A.localWeight J ·)
          (MonoidHom.ext fun s => by
            simp [zpow_add_one, mul_assoc, mul_comm, mul_left_comm])).mp hx,
        σ • y, (congrArg (σ • y ∈ B.localWeight J ·)
          (MonoidHom.ext fun s => by
            simp [zpow_add, pow_two, mul_assoc, mul_comm, mul_left_comm])).mp hy',
        fun h => (h.elim (· hJ) (· hJk)).elim, fun _ _ => ⟨?_, ?_⟩⟩
      · rw [hxr, smul_smul, hσσ, one_smul]
      · rw [map_smul, smul_smul, hσσ, one_smul, hys]
    choose x hx y hy hxy hmain using hloc
    have hxg : x ∈ A.graded I (c * δ) := ⟨fun J hJ => (hxy J (Or.inl hJ)).1, hx⟩
    have hyg : y ∈ B.graded I (c' * δ' * δ') := ⟨fun J hJ => (hxy J (Or.inl hJ)).2, hy⟩
    refine ⟨a' + x, add_mem ha' hxg, b' + y, add_mem hb' hyg, fun J hJ hlt => ?_⟩
    have hjk : J.card ≤ k := Nat.le_of_lt_succ hlt
    have hxlow : ∀ J' ∈ cover I, J'.card < k → x J' = 0 := fun J' _ h => (hxy J' (Or.inr h.ne)).1
    have hylow : ∀ J' ∈ cover I, J'.card < k → y J' = 0 := fun J' _ h => (hxy J' (Or.inr h.ne)).2
    have eA := coverDifferential_apply_of_vanishes A hxg.1 hxlow hJ hjk
    have eB := coverDifferential_apply_of_vanishes B hyg.1 hylow hJ hjk
    rw [map_add, map_add, map_add, ← sub_sub, ← hr,
      show b - (cochainMap f a' + cochainMap f x) -
          (B.coverDifferential I b' + B.coverDifferential I y) =
        s - cochainMap f x - B.coverDifferential I y by rw [hs]; abel]
    simp only [Pi.sub_apply, eA, eB, cochainMap_apply]
    rcases lt_or_eq_of_le hjk with hlt' | heq
    · obtain ⟨hx0, hy0⟩ := hxy J (Or.inr hlt'.ne)
      simp [hx0, hy0, (hk J hJ hlt').1, (hk J hJ hlt').2]
    · obtain ⟨e₁, e₂⟩ := hmain J hJ heq
      rw [e₁, sub_self, sub_sub, e₂, sub_self]
      exact ⟨rfl, rfl⟩

/-- **A map with exact cone is bijective on the homology.** -/
theorem IsExactConeOn.nonempty_homology_equiv (hA : A.differential * A.differential = 0)
    (hB : B.differential * B.differential = 0) (hex : IsExactConeOn f I c c')
    (hd : ∀ m, f (A.differential m) = B.differential (f m)) :
    Nonempty (A.Homology I c ≃ₗ[ℂ] B.Homology I c') := by
  let φ : A.cycles I c →ₗ[ℂ] B.Homology I c' :=
    Submodule.mkQ _ ∘ₗ ((cochainMap f).restrictScalars ℂ).restrict fun x hx =>
      ⟨hex.cochainMap_mem_graded hx.1, by
        show B.coverDifferential I (cochainMap f x) = 0
        rw [← cochainMap_coverDifferential hd, show A.coverDifferential I x = 0 from hx.2,
          map_zero]⟩
  have hcd : c * δ ^ (-1 : ℤ) * δ = c := MonoidHom.ext fun s => by simp
  have hcd' : c' * δ' ^ (-1 : ℤ) * δ' = c' := MonoidHom.ext fun s => by simp
  have hsurj : Function.Surjective φ := fun q => by
    induction q using Submodule.Quotient.induction_on with
    | _ y =>
      obtain ⟨a', ha', b', hb', ha0, hb0⟩ := exists_cone_primitive hA hB (hex.shift (-1)) hd
        (a := 0) (zero_mem _) ((congrArg ((y : B.Cochain) ∈ B.graded I ·) hcd').mpr y.2.1)
        (map_zero _) (by rw [map_zero]; exact y.2.2.symm)
      have hac : a' ∈ A.cycles I c := ⟨(congrArg (a' ∈ A.graded I ·) hcd).mp ha', ha0⟩
      refine ⟨⟨a', hac⟩, (Submodule.Quotient.eq _).2 (Submodule.mem_map.2 ⟨-b', ?_, ?_⟩)⟩
      · exact neg_mem ((congrArg (b' ∈ B.graded I ·) (congrArg (· * δ') hcd')).mp hb')
      · show B.coverDifferential I (-b') = cochainMap f a' - y
        rw [map_neg, ← hb0]
        abel
  have hker : (A.boundaries I c).submoduleOf (A.cycles I c) = LinearMap.ker φ := by
    ext x
    rw [LinearMap.mem_ker, Submodule.submoduleOf, Submodule.mem_comap, Submodule.subtype_apply,
      LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨z, hz, e⟩
      refine Submodule.mem_map.2 ⟨cochainMap f z, hex.shift_one.cochainMap_mem_graded hz, ?_⟩
      show B.coverDifferential I (cochainMap f z) = cochainMap f x
      rw [← cochainMap_coverDifferential hd, e]
    · rintro ⟨z, hz, e⟩
      obtain ⟨a', ha', -, -, e', -⟩ := exists_cone_primitive hA hB hex hd x.2.1 hz x.2.2 e.symm
      exact ⟨a', ha', e'⟩
  exact ⟨(Submodule.quotEquivOfEq _ _ hker).trans (LinearMap.quotKerEquivOfSurjective φ hsurj)⟩

section Shift

variable {B₁ : WeightedModule χ δ} {g : A.carrier →ₗ[MvPolynomial ι ℂ] B₁.carrier}
  {w : Γ →* ℂˣ}

omit [LinearOrder ι] in
/-- A map that shifts the weights and has an exact cone has one in every weight. -/
theorem IsExactCone.isExactConeOn (hex : IsExactCone g) (hw : ShiftsWeights g w) (I : Finset ι)
    (c : Γ →* ℂˣ) : IsExactConeOn g I c (c * w) := fun J _ j k => by
  refine ⟨fun m hm => B₁.weightSpace_congr (fun s => by simp [mul_assoc, mul_comm])
    (hw.map_mem hm), fun m hm n hn hm0 hmn => ?_⟩
  obtain ⟨a₀, b₀, ha₀, hb₀⟩ := hex m n hm0 hmn
  let e := c * δ ^ (j + 1) * weightProd χ J ^ k
  let e' := c * w * δ ^ (j + 2) * weightProd χ J ^ k
  refine ⟨weightProjection A.iSup_weightVectors (toCharacter e) a₀, weightProjection_mem _ _ _,
    weightProjection B₁.iSup_weightVectors (toCharacter e') b₀, weightProjection_mem _ _ _, ?_, ?_⟩
  · refine ((intertwinesUpTo_differential A).map_weightProjection A.iSup_weightVectors
      A.iSup_weightVectors _ a₀).trans ?_
    rw [LinearMap.restrictScalars_apply, ha₀]
    refine weightProjection_of_mem A.iSup_weightVectors fun s => ?_
    rw [hm s]
    congr 1
    simp [e, zpow_add_one₀]
    field_simp
  · have hf : IntertwinesUpTo A.action B₁.action w (g.restrictScalars ℂ) := hw
    let e₁ := c * w * δ ^ (j + 1) * weightProd χ J ^ k
    have h₁ := hf.map_weightProjection A.iSup_weightVectors B₁.iSup_weightVectors
      (toCharacter e) a₀
    have h₂ := (intertwinesUpTo_differential B₁).map_weightProjection B₁.iSup_weightVectors
      B₁.iSup_weightVectors (toCharacter e') b₀
    have he : toCharacter w * toCharacter e = toCharacter e₁ := MonoidHom.ext fun s => by
      simp [e, e₁, mul_assoc, mul_comm]
    have he' : toCharacter δ⁻¹ * toCharacter e' = toCharacter e₁ := MonoidHom.ext fun s => by
      simp [e', e₁, zpow_add₀]
      field_simp
    simp only [LinearMap.restrictScalars_apply, he, he'] at h₁ h₂
    rw [h₁, h₂, ← map_add, hb₀]
    exact weightProjection_of_mem B₁.iSup_weightVectors hn

/-- **Maps with exact cone are bijective on the homology of every weight.** -/
theorem nonempty_homology_equiv_of_exact_cone (hA : A.differential * A.differential = 0)
    (hB : B₁.differential * B₁.differential = 0) (hw : ShiftsWeights g w) (hex : IsExactCone g)
    (hd : ∀ m, g (A.differential m) = B₁.differential (g m)) (I : Finset ι) (c : Γ →* ℂˣ) :
    Nonempty (A.Homology I c ≃ₗ[ℂ] B₁.Homology I (c * w)) :=
  (hex.isExactConeOn hw I c).nonempty_homology_equiv hA hB hd

end Shift

end WeightedModule

end LocalizedCech

end
