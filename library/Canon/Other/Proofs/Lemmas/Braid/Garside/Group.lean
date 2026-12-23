import Canon.Other.Proofs.Lemmas.Braid.Garside.Monoid
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.GroupTheory.OreLocalization.Basic
import Mathlib.Algebra.Group.Commute.Units

/-!
# The group of a Garside monoid

A Garside monoid embeds in a group. In a group that it generates, its image gives an order
invariant under left translation with meets, joins and finite intervals.
-/

namespace Canon.Garside

universe u v

variable {M : Type u} [Monoid M] {G : Type v} [Group G]

/-- The properties of the positive cone `P` of a Garside group with Garside element `Δ`, for the
order in which `x` is below `y` when `x⁻¹ * y` lies in `P`. -/
structure IsGarsideSubmonoid (P : Submonoid G) (Δ : G) : Prop where
  delta_mem : Δ ∈ P
  eq_one_of_inv_mem : ∀ x ∈ P, x⁻¹ ∈ P → x = 1
  conj_mem : ∀ x ∈ P, Δ⁻¹ * x * Δ ∈ P
  conj_mem' : ∀ x ∈ P, Δ * x * Δ⁻¹ ∈ P
  exists_zpow_le : ∀ g, ∃ k : ℤ, (Δ ^ k)⁻¹ * g ∈ P
  exists_le_zpow : ∀ g, ∃ k : ℤ, g⁻¹ * Δ ^ k ∈ P
  finite_interval : ∀ g h, {x | g⁻¹ * x ∈ P ∧ x⁻¹ * h ∈ P}.Finite
  exists_glb : ∀ g h, ∃ m, m⁻¹ * g ∈ P ∧ m⁻¹ * h ∈ P ∧
    ∀ d, d⁻¹ * g ∈ P → d⁻¹ * h ∈ P → d⁻¹ * m ∈ P
  exists_lub : ∀ g h, ∃ m, g⁻¹ * m ∈ P ∧ h⁻¹ * m ∈ P ∧
    ∀ d, g⁻¹ * d ∈ P → h⁻¹ * d ∈ P → m⁻¹ * d ∈ P

namespace IsGarsideMonoid

variable {Δ : M}

/-- Every element moves past a power of `Δ`. -/
theorem exists_mul_pow_eq (h : IsGarsideMonoid Δ) :
    ∀ (k : ℕ) (b : M), ∃ a, a * Δ ^ k = Δ ^ k * b := by
  intro k
  induction k with
  | zero => exact fun b => ⟨b, by simp⟩
  | succ k ih =>
    intro b
    obtain ⟨c, hc⟩ := ih b
    obtain ⟨d, hd⟩ := h.exists_eq_mul c
    exact ⟨d, by rw [pow_succ', ← mul_assoc, hd, mul_assoc, hc, mul_assoc]⟩

/-- A Garside monoid embeds in a group, that of its left fractions. -/
theorem exists_group_embedding (h : IsGarsideMonoid Δ) :
    ∃ (H : Type u) (_ : Group H) (f : M →* H), Function.Injective f := by
  classical
  have ore : ∀ (r : M) (s : (⊤ : Submonoid M)), ∃ (a : M) (b : (⊤ : Submonoid M)),
      (b : M) * r = a * s := by
    intro r s
    obtain ⟨k, y, hy⟩ := h.exists_mul_eq_pow (s : M)
    obtain ⟨w, hw⟩ := h.exists_mul_pow_eq k r
    exact ⟨w * y, ⟨Δ ^ k, trivial⟩, by rw [mul_assoc, hy, hw]⟩
  choose num den hnum using ore
  let _ : OreLocalization.OreSet (⊤ : Submonoid M) :=
    { ore_right_cancel := fun r₁ r₂ s e => ⟨1, by rw [h.mul_right_cancel _ _ _ e]⟩
      oreNum := num
      oreDenom := den
      ore_eq := hnum }
  refine ⟨(OreLocalization (⊤ : Submonoid M) M)ˣ, inferInstance,
    MonoidHom.mk' (fun x => OreLocalization.numeratorUnit ⟨x, trivial⟩) ?_, ?_⟩
  · exact fun x y => Units.ext OreLocalization.mul_div_one.symm
  · intro x y e
    have e' : x /ₒ (1 : (⊤ : Submonoid M)) = y /ₒ (1 : (⊤ : Submonoid M)) :=
      congrArg Units.val e
    obtain ⟨u, v, huv, huv'⟩ := OreLocalization.oreDiv_eq_iff.1 e'
    simp only [Submonoid.coe_one, mul_one] at huv'
    rw [Submonoid.smul_def, smul_eq_mul, smul_eq_mul, ← huv'] at huv
    exact (h.mul_left_cancel _ _ _ huv).symm

/-- A map to a group through which all maps to groups factor is injective. -/
theorem injective_of_factors (h : IsGarsideMonoid Δ) (j : M →* G)
    (hj : ∀ (H : Type u) [Group H] (f : M →* H), ∃ φ : G →* H, φ.comp j = f) :
    Function.Injective j := by
  obtain ⟨H, hH, f, hf⟩ := h.exists_group_embedding
  obtain ⟨φ, hφ⟩ := hj H f
  refine Function.Injective.of_comp (f := φ) ?_
  rw [← MonoidHom.coe_comp, hφ]
  exact hf

/-- The image of a Garside monoid in a group that it generates, when the map is injective. -/
theorem toSubmonoid (h : IsGarsideMonoid Δ) (j : M →* G) (hinj : Function.Injective j)
    (hgen : Subgroup.closure (Set.range j) = ⊤) :
    IsGarsideSubmonoid (MonoidHom.mrange j) (j Δ) := by
  have hconj : ∀ x ∈ MonoidHom.mrange j, (j Δ)⁻¹ * x * j Δ ∈ MonoidHom.mrange j := by
    rintro _ ⟨a, rfl⟩
    obtain ⟨b, hb⟩ := h.exists_mul_eq a
    exact ⟨b, by rw [mul_assoc, ← map_mul j a, hb, map_mul, inv_mul_cancel_left]⟩
  have hconj' : ∀ x ∈ MonoidHom.mrange j, j Δ * x * (j Δ)⁻¹ ∈ MonoidHom.mrange j := by
    rintro _ ⟨b, rfl⟩
    obtain ⟨a, ha⟩ := h.exists_eq_mul b
    exact ⟨a, by rw [← map_mul, ← ha, map_mul, mul_inv_cancel_right]⟩
  have hpow : ∀ (k : ℤ), ∀ x ∈ MonoidHom.mrange j,
      (j Δ) ^ k * x * ((j Δ) ^ k)⁻¹ ∈ MonoidHom.mrange j := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      intro x hx
      have := hconj' _ (ih x hx)
      rw [add_comm (k : ℤ) 1, zpow_add, zpow_one]
      simpa [mul_assoc] using this
    | pred k ih =>
      intro x hx
      have := hconj _ (ih x hx)
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one]
      simpa [mul_assoc] using this
  have hle : ∀ g, ∃ k : ℤ, ((j Δ) ^ k)⁻¹ * g ∈ MonoidHom.mrange j := by
    intro g
    induction (hgen ▸ Subgroup.mem_top g : g ∈ Subgroup.closure (Set.range j))
      using Subgroup.closure_induction_left with
    | one => exact ⟨0, by simp⟩
    | mul_left x hx y _ ih =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨k, hk⟩ := ih
      refine ⟨k, ?_⟩
      have := mul_mem (hpow (-k) _ ⟨a, rfl⟩) hk
      simpa [mul_assoc, zpow_neg] using this
    | inv_mul_cancel x hx y _ ih =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨k, hk⟩ := ih
      obtain ⟨m, b, hb⟩ := h.exists_mul_eq_pow a
      refine ⟨k - (m : ℤ), ?_⟩
      have := mul_mem (hpow (-k) _ ⟨b, rfl⟩) hk
      have hb' : (j a)⁻¹ = ((j Δ) ^ (m : ℤ))⁻¹ * j b := by
        rw [eq_inv_mul_iff_mul_eq, zpow_natCast, ← map_pow, ← hb, map_mul, mul_assoc,
          mul_inv_cancel, mul_one]
      have e : ((j Δ) ^ (k - (m : ℤ)))⁻¹ * ((j a)⁻¹ * y) =
          (j Δ) ^ (-k) * j b * ((j Δ) ^ (-k))⁻¹ * (((j Δ) ^ k)⁻¹ * y) := by
        rw [hb', sub_eq_neg_add, zpow_add, zpow_neg, zpow_neg]
        simp [mul_assoc]
      rwa [e]
  have hcommon : ∀ g g' : G, ∃ k : ℤ, ∃ a b : M, g = (j Δ) ^ k * j a ∧ g' = (j Δ) ^ k * j b := by
    intro g g'
    obtain ⟨k, a, ha⟩ := hle g
    obtain ⟨l, b, hb⟩ := hle g'
    refine ⟨min k l, Δ ^ (k - min k l).toNat * a, Δ ^ (l - min k l).toNat * b, ?_, ?_⟩
    · rw [map_mul, map_pow, ← zpow_natCast, Int.toNat_of_nonneg (by omega), ha, ← mul_assoc,
        ← zpow_add, add_sub_cancel, mul_inv_cancel_left]
    · rw [map_mul, map_pow, ← zpow_natCast, Int.toNat_of_nonneg (by omega), hb, ← mul_assoc,
        ← zpow_add, add_sub_cancel, mul_inv_cancel_left]
  have hrel : ∀ a b : M, (j a)⁻¹ * j b ∈ MonoidHom.mrange j ↔ a ∣ b := by
    refine fun a b => ⟨fun ⟨c, hc⟩ => ⟨c, hinj ?_⟩, fun ⟨c, hc⟩ => ⟨c, ?_⟩⟩
    · rw [map_mul, hc, mul_inv_cancel_left]
    · rw [hc, map_mul, inv_mul_cancel_left]
  refine ⟨⟨Δ, rfl⟩, ?_, hconj, hconj', hle, fun g => ?_, fun g g' => ?_, fun g g' => ?_,
    fun g g' => ?_⟩
  · rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    have : a * b = 1 := hinj (by rw [map_mul, hb, mul_inv_cancel, map_one])
    rw [h.eq_one_of_mul_eq_one _ _ this, map_one]
  · obtain ⟨k, hk⟩ := hle g⁻¹
    refine ⟨-k, ?_⟩
    have := hpow k _ hk
    simpa [zpow_neg] using this
  · obtain ⟨k, a, b, rfl, rfl⟩ := hcommon g g'
    refine ((h.finite_dvd b).image fun c => (j Δ) ^ k * j c).subset ?_
    rintro x ⟨⟨c, hc⟩, hxb⟩
    refine ⟨a * c, (hrel _ _).1 ?_,
      by simp only [map_mul, hc, ← mul_assoc, mul_inv_cancel, one_mul]⟩
    have hx : x = (j Δ) ^ k * j (a * c) := by
      rw [map_mul, hc, ← mul_assoc, mul_inv_cancel_left]
    rw [hx] at hxb
    simpa [mul_assoc] using hxb
  · obtain ⟨k, a, b, rfl, rfl⟩ := hcommon g g'
    obtain ⟨d, hda, hdb, hd⟩ := h.exists_gcd a b
    refine ⟨(j Δ) ^ k * j d, ?_, ?_, fun e hea heb => ?_⟩
    · simpa [mul_assoc] using (hrel d a).2 hda
    · simpa [mul_assoc] using (hrel d b).2 hdb
    obtain ⟨l, c, hc⟩ := hle e
    have he : e = (j Δ) ^ l * j c := by rw [hc, mul_inv_cancel_left]
    rcases le_total k l with hkl | hlk
    · obtain ⟨i, rfl⟩ := Int.le.dest hkl
      have he' : e = (j Δ) ^ k * j (Δ ^ i * c) := by
        rw [he, map_mul, map_pow, zpow_add, zpow_natCast, mul_assoc]
      subst he'
      have h₁ : Δ ^ i * c ∣ a := (hrel _ _).1 (by simpa [mul_assoc] using hea)
      have h₂ : Δ ^ i * c ∣ b := (hrel _ _).1 (by simpa [mul_assoc] using heb)
      simpa [mul_assoc] using (hrel _ _).2 (hd _ h₁ h₂)
    · obtain ⟨i, rfl⟩ := Int.le.dest hlk
      have hlift : ∀ z, (j Δ) ^ (l + i) * j z = (j Δ) ^ l * j (Δ ^ i * z) := fun z => by
        rw [map_mul, map_pow, zpow_add, zpow_natCast, mul_assoc]
      subst he
      obtain ⟨m, hma, hmb, hm⟩ := h.exists_gcd (Δ ^ i * a) (Δ ^ i * b)
      obtain ⟨r, hr⟩ := hm (Δ ^ i) (dvd_mul_right ..) (dvd_mul_right ..)
      have h₁ : c ∣ m := hm c ((hrel _ _).1 (by simpa [hlift, mul_assoc] using hea))
        ((hrel _ _).1 (by simpa [hlift, mul_assoc] using heb))
      have h₂ : r ∣ d := by
        obtain ⟨u, hu⟩ := hma
        obtain ⟨w, hw⟩ := hmb
        refine hd r ⟨u, h.mul_left_cancel (Δ ^ i) _ _ ?_⟩ ⟨w, h.mul_left_cancel (Δ ^ i) _ _ ?_⟩
        · rw [hu, hr, mul_assoc]
        · rw [hw, hr, mul_assoc]
      have h₃ : c ∣ Δ ^ i * d := dvd_trans h₁ (hr ▸ mul_dvd_mul_left _ h₂)
      simpa [hlift, mul_assoc] using (hrel _ _).2 h₃
  · obtain ⟨k, a, b, rfl, rfl⟩ := hcommon g g'
    obtain ⟨m, hma, hmb, hm⟩ := h.exists_lcm a b
    refine ⟨(j Δ) ^ k * j m, ?_, ?_, fun e hea heb => ?_⟩
    · simpa [mul_assoc] using (hrel a m).2 hma
    · simpa [mul_assoc] using (hrel b m).2 hmb
    obtain ⟨c, hc⟩ := hea
    have he : e = (j Δ) ^ k * j (a * c) := by
      rw [map_mul, hc, ← mul_assoc, mul_inv_cancel_left]
    subst he
    have h₂ : b ∣ a * c := (hrel _ _).1 (by simpa [mul_assoc] using heb)
    simpa [mul_assoc] using (hrel _ _).2 (hm _ (dvd_mul_right ..) h₂)

end IsGarsideMonoid

end Canon.Garside
