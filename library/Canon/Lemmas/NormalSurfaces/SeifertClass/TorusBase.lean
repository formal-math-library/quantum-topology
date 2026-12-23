/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.FibreOrder
import Canon.Lemmas.NormalSurfaces.SeifertClass.FibreSubgroup
import Canon.Lemmas.NormalSurfaces.SeifertClass.InvariantsUpToSign
import Canon.Lemmas.NormalSurfaces.SeifertClass.OrbifoldFacts

/-!
# Seifert groups over the torus without cone points

The orbifold group of the torus without cone points is commutative, so an isomorphism never
takes such a Seifert group to one whose orbifold group has no nontrivial cyclic normal subgroup.
The Seifert group is commutative exactly when `b = 0`, and otherwise its centre is the subgroup
of the fibre, so isomorphisms of two of them keep the fibre and multiply Euler numbers by a sign.

## Main results

* `NormalSurfaces.SeifertClass.isEmpty_torus_mulEquiv`: the mixed case.
* `NormalSurfaces.SeifertClass.eq_zero_iff_of_torus_mulEquiv`: `b = 0` is seen by the group.
* `NormalSurfaces.SeifertClass.exists_sign_torus`: the sign when `b ≠ 0`.
-/

open Subgroup

namespace NormalSurfaces.SeifertClass

variable {α α' : Fin 0 → ℕ} {β β' : Fin 0 → ℤ} {b b' : ℤ}

/-- The generators of the torus. -/
theorem torus_gen_cases (a : Gen true 1 0) :
    a = Sum.inr (0, false) ∨ a = Sum.inr (0, true) := by
  rcases a with i | ⟨j, x⟩
  · exact i.elim0
  · rw [Subsingleton.elim j 0]
    cases x
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- The relator of the torus is the commutator. -/
theorem baseWord_torus :
    baseWord true 1 0 = FreeGroup.of (Sum.inr ((0 : Fin 1), false)) *
      FreeGroup.of (Sum.inr (0, true)) * (FreeGroup.of (Sum.inr (0, false)))⁻¹ *
      (FreeGroup.of (Sum.inr (0, true)))⁻¹ := by
  simp [baseWord, surfaceWord, List.finRange]

/-- A presented group with commuting generators is commutative. -/
theorem commute_of_generators {X : Type*} {rels : Set (FreeGroup X)}
    (h : ∀ a a', Commute (PresentedGroup.of (rels := rels) a) (PresentedGroup.of a'))
    (x y : PresentedGroup rels) : Commute x y := by
  have hmem : ∀ z : PresentedGroup rels,
      z ∈ closure (Set.range (PresentedGroup.of (rels := rels))) := fun z => by
    rw [PresentedGroup.closure_range_of]
    trivial
  have hc := Subgroup.isMulCommutative_closure (k := Set.range (PresentedGroup.of (rels := rels)))
    (by rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩; exact h a a')
  exact congrArg Subtype.val (hc.is_comm.comm ⟨x, hmem x⟩ ⟨y, hmem y⟩)

/-- **The orbifold group of the torus is commutative.** -/
theorem commute_orbifold_torus (x y : OrbifoldGroup true 1 α) : Commute x y := by
  have hab : Commute (PresentedGroup.of (Sum.inr (0, false)) : OrbifoldGroup true 1 α)
      (PresentedGroup.of (Sum.inr (0, true))) := by
    have h1 := PresentedGroup.one_of_mem (rels := orbifoldRels true 1 α) (Set.mem_insert _ _)
    rw [baseWord_torus] at h1
    simp only [map_mul, map_inv, mul_inv_eq_iff_eq_mul, one_mul] at h1
    exact h1
  refine commute_of_generators (fun a a' => ?_) x y
  rcases torus_gen_cases a with rfl | rfl <;> rcases torus_gen_cases a' with rfl | rfl
  exacts [Commute.refl _, hab, hab.symm, Commute.refl _]

/-- **The mixed case.** A Seifert group over the torus is not one over a base group that is
infinite and has no nontrivial cyclic normal subgroup. -/
theorem isEmpty_torus_mulEquiv {ε : Bool} {g r : ℕ} {γ : Fin r → ℕ} {δ : Fin r → ℤ} {c : ℤ}
    [Infinite (OrbifoldGroup ε g γ)]
    (hQ : ∀ t : OrbifoldGroup ε g γ, (zpowers t).Normal → t = 1) :
    IsEmpty (SeifertGroup true 1 α β b ≃* SeifertGroup ε g γ δ c) := by
  refine ⟨fun φ => ?_⟩
  have hfib : φ (PresentedGroup.of none) ∈ (toOrbifold ε g γ δ c).ker := by
    rw [ker_toOrbifold]
    refine mem_zpowers_of_normal toOrbifold_surjective ker_toOrbifold hQ ?_
    rw [← MulEquiv.coe_toMonoidHom, ← MonoidHom.map_zpowers]
    exact normal_zpowers_fibre.map _ φ.surjective
  have hcomm : ∀ p q : OrbifoldGroup ε g γ, p * q = q * p := fun p q => by
    obtain ⟨x', rfl⟩ := toOrbifold_surjective (β := δ) (b := c) p
    obtain ⟨y', rfl⟩ := toOrbifold_surjective (β := δ) (b := c) q
    obtain ⟨x, rfl⟩ := φ.surjective x'
    obtain ⟨y, rfl⟩ := φ.surjective y'
    have h1 : x * y * (y * x)⁻¹ ∈ (toOrbifold true 1 α β b).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, map_mul, mul_inv_eq_one]
      exact commute_orbifold_torus _ _
    rw [ker_toOrbifold] at h1
    obtain ⟨m, hm⟩ := mem_zpowers_iff.1 h1
    have h2 : toOrbifold ε g γ δ c (φ (x * y * (y * x)⁻¹)) = 1 := by
      rw [← hm, map_zpow, map_zpow, MonoidHom.mem_ker.1 hfib, one_zpow]
    simp only [map_mul, map_inv, mul_inv_eq_one] at h2
    exact h2
  have hone : ∀ t : OrbifoldGroup ε g γ, t = 1 := fun t => hQ t ⟨fun n hn z => by
    rwa [hcomm z n, mul_inv_cancel_right]⟩
  have : Subsingleton (OrbifoldGroup ε g γ) := ⟨fun p q => by rw [hone p, hone q]⟩
  exact not_finite (OrbifoldGroup ε g γ)

/-- The fibre over the torus is central. -/
theorem commute_fibre_torus (x : SeifertGroup true 1 α β b) :
    Commute x (PresentedGroup.of none) := by
  have h1 := conj_fibre x
  have hw : orbifoldSign true 1 α = 1 := PresentedGroup.ext fun a => by
    rw [orbifoldSign, PresentedGroup.toGroup.of, MonoidHom.one_apply]
    rcases torus_gen_cases a with rfl | rfl <;> rfl
  rw [hw, MonoidHom.one_apply, Units.val_one, zpow_one, mul_inv_eq_iff_eq_mul] at h1
  exact h1

/-- The two generators of the torus commute up to `b` fibres. -/
theorem conj_torus_gen :
    (PresentedGroup.of (some (Sum.inr (0, false))) : SeifertGroup true 1 α β b) *
        PresentedGroup.of (some (Sum.inr (0, true))) *
        (PresentedGroup.of (some (Sum.inr (0, false))))⁻¹ =
      PresentedGroup.of none ^ b * PresentedGroup.of (some (Sum.inr (0, true))) := by
  have h1 := PresentedGroup.one_of_mem (rels := seifertRels true 1 α β b)
    (Or.inr (Set.mem_insert _ _))
  rw [baseWord_torus] at h1
  simp only [map_mul, map_inv, map_zpow, zpow_neg, mul_inv_eq_iff_eq_mul, one_mul] at h1
  rw [mul_inv_eq_iff_eq_mul]
  simpa [liftWord, fibreGen, PresentedGroup.of] using h1

/-- The infinite orbifold group of the torus. -/
theorem infinite_orbifold_torus : Infinite (OrbifoldGroup true 1 α) :=
  infinite_orbifoldGroup (fun i => i.elim0) (fun h => by simp at h) (fun h => by simp at h)
    fun _ h => by simp at h

/-- **The centre over the torus is the subgroup of the fibre unless `b = 0`.** -/
theorem center_torus (hb : b ≠ 0) :
    center (SeifertGroup true 1 α β b) = zpowers (PresentedGroup.of none) := by
  have := infinite_orbifold_torus (α := α)
  have hh := injective_zpow_iff_not_isOfFinOrder.2
    (not_isOfFinOrder_fibre (β := β) (b := b) (fun i : Fin 0 => i.elim0)
      (fun i => i.elim0) (ε := true) (g := 1) (α := α))
  refine le_antisymm (fun x hx => ?_) (zpowers_le.2 (mem_center_iff.2 fun y =>
    (commute_fibre_torus y).eq))
  set h : SeifertGroup true 1 α β b := PresentedGroup.of none
  set A : SeifertGroup true 1 α β b := PresentedGroup.of (some (Sum.inr (0, false)))
  set B : SeifertGroup true 1 α β b := PresentedGroup.of (some (Sum.inr (0, true)))
  have hAB : A * B * A⁻¹ = h ^ b * B := conj_torus_gen
  have hBA : B * A * B⁻¹ = h ^ (-b) * A := by
    rw [zpow_neg, eq_inv_mul_iff_mul_eq, ← mul_assoc, ← mul_assoc, ← hAB]
    group
  -- every element is a product of powers of the two generators and the fibre
  have hmem : toOrbifold true 1 α β b x ∈
      closure ({toOrbifold true 1 α β b A, toOrbifold true 1 α β b B} : Set _) := by
    suffices hle : (⊤ : Subgroup (OrbifoldGroup true 1 α)) ≤
        closure {toOrbifold true 1 α β b A, toOrbifold true 1 α β b B} from hle (mem_top _)
    rw [← PresentedGroup.closure_range_of]
    refine closure_mono ?_
    rintro _ ⟨a, rfl⟩
    rcases torus_gen_cases a with rfl | rfl
    · exact Or.inl (by simp only [A, toOrbifold, PresentedGroup.toGroup.of]; rfl)
    · exact Or.inr (Set.mem_singleton_iff.2 (by
        simp only [B, toOrbifold, PresentedGroup.toGroup.of]; rfl))
  obtain ⟨m, n, hmn⟩ : ∃ m n : ℤ, toOrbifold true 1 α β b A ^ m * toOrbifold true 1 α β b B ^ n =
      toOrbifold true 1 α β b x := by
    generalize toOrbifold true 1 α β b x = q at hmem ⊢
    induction hmem using closure_induction with
    | mem z hz =>
      rcases hz with rfl | rfl
      · exact ⟨1, 0, by simp⟩
      · exact ⟨0, 1, by simp⟩
    | one => exact ⟨0, 0, by simp⟩
    | mul z z' _ _ hz hz' =>
      obtain ⟨m, n, rfl⟩ := hz
      obtain ⟨m', n', rfl⟩ := hz'
      refine ⟨m + m', n + n', ?_⟩
      rw [zpow_add, zpow_add]
      exact ((commute_orbifold_torus _ _).mul_mul_mul_comm _ _).symm
    | inv z _ hz =>
      obtain ⟨m, n, rfl⟩ := hz
      exact ⟨-m, -n, by rw [mul_inv_rev, zpow_neg, zpow_neg]; exact commute_orbifold_torus _ _⟩
  have hk : (A ^ m * B ^ n)⁻¹ * x ∈ (toOrbifold true 1 α β b).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_zpow, map_zpow, hmn, inv_mul_cancel]
  rw [ker_toOrbifold] at hk
  obtain ⟨k, hk⟩ := mem_zpowers_iff.1 hk
  rw [eq_inv_mul_iff_mul_eq] at hk
  have hhk : ∀ z : SeifertGroup true 1 α β b, ∀ j : ℤ, Commute z (h ^ j) := fun z j =>
    (commute_fibre_torus z).zpow_right j
  have hpow : ∀ (z w : SeifertGroup true 1 α β b) (c j : ℤ), z * w * z⁻¹ = h ^ c * w →
      z * w ^ j * z⁻¹ = h ^ (c * j) * w ^ j := fun z w c j e => by
    rw [← conj_zpow, e, (hhk w c).symm.mul_zpow, ← zpow_mul]
  have hzero : ∀ j : ℤ, h ^ (b * j) = 1 → j = 0 := fun j e => by
    have := hh (show h ^ (b * j) = h ^ (0 : ℤ) by rw [e, zpow_zero])
    exact (mul_eq_zero.1 this).resolve_left hb
  have hn : n = 0 := by
    refine hzero n ?_
    have h1 : A * x * A⁻¹ = x := mul_inv_eq_of_eq_mul (mem_center_iff.1 hx A)
    rw [← hk, show A * (A ^ m * B ^ n * h ^ k) * A⁻¹ =
      A ^ m * (A * B ^ n * A⁻¹) * (A * h ^ k * A⁻¹) by group, hpow A B b n hAB,
      mul_inv_eq_of_eq_mul (hhk A k).eq, ← mul_assoc, (hhk (A ^ m) (b * n)).eq] at h1
    rw [mul_assoc (h ^ (b * n)), mul_assoc (h ^ (b * n))] at h1
    exact mul_eq_right.1 h1
  have hm : m = 0 := by
    refine hzero m ?_
    have h1 : B * x * B⁻¹ = x := mul_inv_eq_of_eq_mul (mem_center_iff.1 hx B)
    rw [← hk, show B * (A ^ m * B ^ n * h ^ k) * B⁻¹ =
      (B * A ^ m * B⁻¹) * B ^ n * (B * h ^ k * B⁻¹) by group, hpow B A (-b) m hBA,
      mul_inv_eq_of_eq_mul (hhk B k).eq, mul_assoc (h ^ (-b * m)), mul_assoc (h ^ (-b * m))] at h1
    have h2 := mul_eq_right.1 h1
    rwa [neg_mul, zpow_neg, inv_eq_one] at h2
  rw [← hk, hm, hn, zpow_zero, zpow_zero, one_mul, one_mul]
  exact Subgroup.zpow_mem _ (mem_zpowers _) k

/-- The Seifert group over the torus is commutative exactly when `b = 0`. -/
theorem commute_iff_torus : (∀ x y : SeifertGroup true 1 α β b, x * y = y * x) ↔ b = 0 := by
  constructor
  · intro hc
    have := infinite_orbifold_torus (α := α)
    have h1 := conj_torus_gen (α := α) (β := β) (b := b)
    rw [hc, inv_mul_cancel_left, right_eq_mul] at h1
    exact injective_zpow_iff_not_isOfFinOrder.2
      (not_isOfFinOrder_fibre (fun i : Fin 0 => i.elim0) (fun i => i.elim0))
      (h1.trans (zpow_zero _).symm)
  · rintro rfl
    have h1 := conj_torus_gen (α := α) (β := β) (b := 0)
    rw [zpow_zero, one_mul, mul_inv_eq_iff_eq_mul] at h1
    refine fun x y => (commute_of_generators (fun a a' => ?_) x y).eq
    rcases a with _ | a <;> rcases a' with _ | a'
    · exact Commute.refl _
    · exact (commute_fibre_torus _).symm
    · exact commute_fibre_torus _
    · rcases torus_gen_cases a with rfl | rfl <;> rcases torus_gen_cases a' with rfl | rfl
      exacts [Commute.refl _, h1, h1.symm, Commute.refl _]

/-- **`b = 0` is seen by the group.** -/
theorem eq_zero_iff_of_torus_mulEquiv
    (φ : SeifertGroup true 1 α β b ≃* SeifertGroup true 1 α' β' b') : b = 0 ↔ b' = 0 := by
  rw [← commute_iff_torus (α := α) (β := β), ← commute_iff_torus (α := α') (β := β')]
  exact ⟨fun h x y => φ.symm.injective (by simp [h]), fun h x y => φ.injective (by simp [h])⟩

/-- **The sign over the torus.** -/
theorem exists_sign_torus (hb : b ≠ 0)
    (φ : SeifertGroup true 1 α β b ≃* SeifertGroup true 1 α' β' b') :
    ∃ (eQ : OrbifoldGroup true 1 α ≃* OrbifoldGroup true 1 α') (s d : ℤˣ),
      (∀ x, eQ (toOrbifold true 1 α β b x) = toOrbifold true 1 α' β' b' (φ x)) ∧
      φ (PresentedGroup.of none) = PresentedGroup.of none ^ (s : ℤ) ∧
      (∀ q, orbifoldSign true 1 α' (eQ q) = orbifoldSign true 1 α q) ∧
      (∀ Φ : FreeGroup (Gen true 1 0) →* FreeGroup (Gen true 1 0),
        (∀ u, PresentedGroup.mk _ (Φ u) = eQ (PresentedGroup.mk _ u)) →
        ∀ χ, IsEquivariant (wordSign true 1 0)
            (relators (fun j => FreeGroup.of (cone j)) α' (baseWord true 1 0)) χ →
          eulerNumber (fun i => FreeGroup.of (cone i)) α (baseWord true 1 0) (fun u => χ (Φ u)) =
            (d : ℤ) * eulerNumber (fun j => FreeGroup.of (cone j)) α' (baseWord true 1 0) χ) ∧
      (s * d = 1 → b = b') := by
  have hb' : b' ≠ 0 := fun e => hb ((eq_zero_iff_of_torus_mulEquiv φ).2 e)
  have := infinite_orbifold_torus (α := α)
  have := infinite_orbifold_torus (α := α')
  have hh' := not_isOfFinOrder_fibre (ε := true) (g := 1) (α := α') (β := β') (b := b')
    (fun i => i.elim0) fun i => i.elim0
  have hmap : (zpowers (PresentedGroup.of none : SeifertGroup true 1 α β b)).map φ.toMonoidHom =
      zpowers (PresentedGroup.of none) := by
    rw [← center_torus hb, ← center_torus hb']
    ext y
    obtain ⟨x, rfl⟩ := φ.surjective y
    simp [mem_map, mem_center_iff, ← map_mul, φ.injective.eq_iff, φ.surjective.forall]
  obtain ⟨eQ, heQ⟩ := exists_baseEquiv_of_map toOrbifold_surjective ker_toOrbifold
    toOrbifold_surjective ker_toOrbifold φ hmap
  obtain ⟨s, hs⟩ : ∃ s : ℤˣ,
      φ (PresentedGroup.of none) = PresentedGroup.of none ^ (s : ℤ) := by
    rw [MonoidHom.map_zpowers, MulEquiv.coe_toMonoidHom] at hmap
    rcases (zpowers_eq_zpowers_iff hh').1 hmap.symm with h | h
    · exact ⟨1, by simpa using h.symm⟩
    · exact ⟨-1, by simpa using h.symm⟩
  obtain ⟨d, hd, -, -, hb''⟩ := exists_degree_invariants
    (isConeTorsion_orbifoldGroup (fun i => i.elim0) fun i => i.elim0)
    (isConeTorsion_orbifoldGroup (fun i => i.elim0) fun i => i.elim0) hh'
    (fun h => by simp at h) (fun h => by simp at h) (fun i => i.elim0) (fun i => i.elim0) heQ hs
  exact ⟨eQ, s, d, heQ, hs, orbifoldSign_baseEquiv heQ hs hh', hd, fun e => (hb'' e).1⟩

end NormalSurfaces.SeifertClass
