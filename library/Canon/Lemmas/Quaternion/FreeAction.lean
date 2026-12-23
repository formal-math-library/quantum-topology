/-
A finite group of isometries of four-space acting freely keeps a fibration by circles.
-/
import Canon.Lemmas.Quaternion.FiniteSubgroups
import Mathlib.GroupTheory.Index

/-!
# Free finite groups of isometries of the quaternions

A finite group of linear isometries of the quaternions that fixes no vector but `0` consists of
maps `x ↦ ± p x q̄`. The pole count for the two groups of the factors shows that one of them keeps
a pair of poles. So after a change of coordinates each element of the group commutes or
anticommutes with multiplication by `i` from the left: the circles of that multiplication are
kept.

## Main results

* `Quaternion.exists_axis_fst_or_snd`: one of the two factors keeps a pair of poles.
* `Quaternion.exists_coordinates_keep_circles`: the coordinates.
-/

open Metric
open scoped Quaternion

noncomputable section

namespace Quaternion

/-- The unit quaternions form a group. -/
local instance unitGroup' : Group (sphere (0 : ℍ[ℝ]) 1) := Metric.unitSphere.instGroup

theorem re_eq_zero_of_mul_self {u : ℍ[ℝ]} (hu : u * u = -1) : u.re = 0 := by
  by_contra h
  have e1 := congrArg (fun z : ℍ[ℝ] => z.imI) hu
  have e2 := congrArg (fun z : ℍ[ℝ] => z.imJ) hu
  have e3 := congrArg (fun z : ℍ[ℝ] => z.imK) hu
  have e0 := congrArg (fun z : ℍ[ℝ] => z.re) hu
  simp at e0 e1 e2 e3
  have h1 : u.imI = 0 := mul_left_cancel₀ h (show u.re * u.imI = u.re * 0 by linarith)
  have h2 : u.imJ = 0 := mul_left_cancel₀ h (show u.re * u.imJ = u.re * 0 by linarith)
  have h3 : u.imK = 0 := mul_left_cancel₀ h (show u.re * u.imK = u.re * 0 by linarith)
  rw [h1, h2, h3] at e0
  nlinarith [mul_self_nonneg u.re]

theorem re_eq_zero_of_conj_eq_neg {b : sphere (0 : ℍ[ℝ]) 1} {u : ℍ[ℝ]} (hu : u * u = -1)
    (h : (b : ℍ[ℝ]) * u * star (b : ℍ[ℝ]) = -u) : (b : ℍ[ℝ]).re = 0 := by
  have hu0 := re_eq_zero_of_mul_self hu
  have hbu : (b : ℍ[ℝ]) * u = -(u * b) := by
    rw [← neg_mul, ← h, mul_assoc, star_mul_sphere, mul_one]
  by_contra hb
  have e1 := congrArg (fun z : ℍ[ℝ] => z.imI) hbu
  have e2 := congrArg (fun z : ℍ[ℝ] => z.imJ) hbu
  have e3 := congrArg (fun z : ℍ[ℝ] => z.imK) hbu
  simp [hu0] at e1 e2 e3
  have h1 : u.imI = 0 :=
    mul_left_cancel₀ hb (show (b : ℍ[ℝ]).re * u.imI = (b : ℍ[ℝ]).re * 0 by linarith)
  have h2 : u.imJ = 0 :=
    mul_left_cancel₀ hb (show (b : ℍ[ℝ]).re * u.imJ = (b : ℍ[ℝ]).re * 0 by linarith)
  have h3 : u.imK = 0 :=
    mul_left_cancel₀ hb (show (b : ℍ[ℝ]).re * u.imK = (b : ℍ[ℝ]).re * 0 by linarith)
  have e0 := congrArg (fun z : ℍ[ℝ] => z.re) hu
  simp [hu0, h1, h2, h3] at e0

/-- A group keeps the pair of poles `±u`. -/
def KeepsPoles (A : Subgroup (sphere (0 : ℍ[ℝ]) 1)) : Prop :=
  ∃ u : ℍ[ℝ], u * u = -1 ∧ ∀ a ∈ A, (a : ℍ[ℝ]) * u * star (a : ℍ[ℝ]) = u ∨
    (a : ℍ[ℝ]) * u * star (a : ℍ[ℝ]) = -u

theorem isSign_iff {a : sphere (0 : ℍ[ℝ]) 1} : IsSign a ↔ a = 1 ∨ a = -1 := by
  simp [IsSign, Subtype.ext_iff]

theorem not_isSign_of_mul_self {a : sphere (0 : ℍ[ℝ]) 1} (ha : (a : ℍ[ℝ]) * a = -1) :
    ¬ IsSign a := fun h => by
  rcases h with h | h <;> rw [h] at ha
  · rw [one_mul] at ha
    exact ne_neg_of_mul_self (u := (Complex.I : ℍ[ℝ])) (by ext <;> simp)
      (by rw [← mul_one (Complex.I : ℍ[ℝ]), ← mul_neg, ← ha])
  · rw [neg_mul_neg, one_mul] at ha
    exact ne_neg_of_mul_self (u := (Complex.I : ℍ[ℝ])) (by ext <;> simp)
      (by rw [← mul_one (Complex.I : ℍ[ℝ]), ← mul_neg, ← ha])

theorem isSign_of_mul_self {a : sphere (0 : ℍ[ℝ]) 1} (ha : (a : ℍ[ℝ]) * a = 1) : IsSign a :=
  mul_self_eq_one_iff.1 ha

/-- Without a square root of `-1`, the kernel in the second factor is the signs. -/
theorem isSign_of_mem_inr
    (G : Subgroup (sphere (0 : ℍ[ℝ]) 1 × sphere (0 : ℍ[ℝ]) 1)) [Finite G]
    (hneg₂ : ((1 : sphere (0 : ℍ[ℝ]) 1), (-1 : sphere (0 : ℍ[ℝ]) 1)) ∈ G)
    (hno : ∀ b : sphere (0 : ℍ[ℝ]) 1, ((1 : sphere (0 : ℍ[ℝ]) 1), b) ∈ G →
      (b : ℍ[ℝ]) * b ≠ -1)
    (hnB : ¬ KeepsPoles (G.map (MonoidHom.snd _ _))) :
    ∀ b ∈ G.comap (MonoidHom.inr (sphere (0 : ℍ[ℝ]) 1) (sphere (0 : ℍ[ℝ]) 1)), IsSign b := by
  classical
  let B₀ := G.comap (MonoidHom.inr (sphere (0 : ℍ[ℝ]) 1) (sphere (0 : ℍ[ℝ]) 1))
  have : Finite B₀ := Finite.of_injective (fun b : B₀ => (⟨(1, b.1), b.2⟩ : G))
    fun a b h => Subtype.ext (congrArg (fun z : G => z.1.2) h)
  intro b hb
  by_contra hbs
  rcases exists_axis_or_card B₀ hneg₂ with ⟨u, hu, hconj⟩ | ⟨e, he, -⟩
  · have hcomm : ∀ y ∈ B₀, (y : ℍ[ℝ]) * u = u * y := fun y hy => by
      rcases hconj y hy with h | h
      · exact (conj_eq_iff_commute y u).1 h
      refine absurd ?_ (hno y hy)
      obtain ⟨hy0, hyn⟩ := And.intro (re_eq_zero_of_conj_eq_neg hu h) (norm_eq_of_mem_sphere y)
      exact mul_self_eq_neg_one hy0 hyn
    refine hnB ⟨u, hu, ?_⟩
    rintro g ⟨z, hz, rfl⟩
    have hmem : z.2 * b * z.2⁻¹ ∈ B₀ := by
      show ((1 : sphere (0 : ℍ[ℝ]) 1), z.2 * b * z.2⁻¹) ∈ G
      have h := G.mul_mem (G.mul_mem hz (show ((1 : sphere (0 : ℍ[ℝ]) 1), b) ∈ G from hb))
        (G.inv_mem hz)
      rwa [show z * ((1 : sphere (0 : ℍ[ℝ]) 1), b) * z⁻¹ = (1, z.2 * b * z.2⁻¹) from
        Prod.ext (show z.1 * 1 * z.1⁻¹ = 1 by rw [mul_one, mul_inv_cancel]) rfl] at h
    have hns : ¬ IsSign (z.2 * b * z.2⁻¹) := fun h => by
      rcases isSign_iff.1 h with h | h
      · exact hbs (isSign_iff.2 (Or.inl (conj_eq_one_iff.1 h)))
      · refine hbs (isSign_iff.2 (Or.inr ?_))
        rw [mul_inv_eq_iff_eq_mul, neg_one_mul, ← mul_neg_one] at h
        exact mul_left_cancel h
    refine eq_or_neg_of_pole hns ((conj_mul_conj _ u u).trans
      (by rw [hu, mul_neg, mul_one, neg_mul, mul_star_sphere])) ?_ hu (hcomm _ hmem)
    show ((z.2 * b * z.2⁻¹ : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]) * ((z.2 : ℍ[ℝ]) * u * star (z.2 : ℍ[ℝ]))
      = (z.2 : ℍ[ℝ]) * u * star (z.2 : ℍ[ℝ]) * (z.2 * b * z.2⁻¹ : sphere (0 : ℍ[ℝ]) 1)
    rw [Metric.unitSphere.coe_mul, Metric.unitSphere.coe_mul, coe_inv_eq_star, conj_mul_conj,
      conj_mul_conj, hcomm b hb]
  · obtain ⟨y, hy, hy'⟩ := exists_mul_self_eq_neg_one_mem B₀
      (by rcases he with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> norm_num)
    exact hno y hy hy'

/-- Counting a group of pairs by the first factor. -/
theorem card_eq_mul_inr {S : Type*} [Group S] (G : Subgroup (S × S)) :
    Nat.card G = Nat.card (G.map (MonoidHom.fst S S)) * Nat.card (G.comap (MonoidHom.inr S S)) := by
  let f := (MonoidHom.fst S S).comp G.subtype
  have hr : f.range = G.map (MonoidHom.fst S S) := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  let e : f.ker ≃ G.comap (MonoidHom.inr S S) :=
    { toFun := fun z => ⟨z.1.1.2, by
        have h : z.1.1.1 = 1 := z.2
        show ((1 : S), z.1.1.2) ∈ G
        rw [← h]; exact z.1.2⟩
      invFun := fun b => ⟨⟨(1, b.1), b.2⟩, rfl⟩
      left_inv := fun z => Subtype.ext (Subtype.ext (Prod.ext (show z.1.1.1 = 1 from z.2).symm rfl))
      right_inv := fun b => rfl }
  rw [← hr, ← Nat.card_congr e, ← f.ker.card_mul_index, Subgroup.index_ker, mul_comm]

/-- Counting a group of pairs by the second factor. -/
theorem card_eq_mul_inl {S : Type*} [Group S] (G : Subgroup (S × S)) :
    Nat.card G = Nat.card (G.map (MonoidHom.snd S S)) * Nat.card (G.comap (MonoidHom.inl S S)) := by
  let σ := (MulEquiv.prodComm : S × S ≃* S × S)
  have h := card_eq_mul_inr (G.map σ.toMonoidHom)
  rw [Subgroup.map_map] at h
  have h' : (G.map σ.toMonoidHom).comap (MonoidHom.inr S S) = G.comap (MonoidHom.inl S S) := by
    ext x
    constructor
    · rintro ⟨z, hz, hzx⟩
      show (x, 1) ∈ G
      rw [← show z = (x, 1) from Prod.ext (congrArg Prod.snd hzx) (congrArg Prod.fst hzx)]
      exact hz
    · exact fun hx => ⟨(x, 1), hx, rfl⟩
  rw [h', Subgroup.card_map_of_injective σ.injective] at h
  exact h

/-- A kernel of four elements in the first factor gives a pair of poles. -/
theorem keepsPoles_fst_of_card_le
    (G : Subgroup (sphere (0 : ℍ[ℝ]) 1 × sphere (0 : ℍ[ℝ]) 1)) [Finite G]
    (hneg₁ : ((-1 : sphere (0 : ℍ[ℝ]) 1), (1 : sphere (0 : ℍ[ℝ]) 1)) ∈ G)
    {w : sphere (0 : ℍ[ℝ]) 1} (hw : (w : ℍ[ℝ]) * w = -1)
    (hwG : (w, (1 : sphere (0 : ℍ[ℝ]) 1)) ∈ G)
    (hcard : 4 ≤ Nat.card (G.comap (MonoidHom.inl (sphere (0 : ℍ[ℝ]) 1) (sphere (0 : ℍ[ℝ]) 1))) →
      Nat.card (G.comap (MonoidHom.inl (sphere (0 : ℍ[ℝ]) 1) (sphere (0 : ℍ[ℝ]) 1))) ≤ 4) :
    KeepsPoles (G.map (MonoidHom.fst _ _)) := by
  classical
  let A₀ := G.comap (MonoidHom.inl (sphere (0 : ℍ[ℝ]) 1) (sphere (0 : ℍ[ℝ]) 1))
  have : Finite A₀ := Finite.of_injective (fun a : A₀ => (⟨(a.1, 1), a.2⟩ : G))
    fun a b h => Subtype.ext (congrArg (fun z : G => z.1.1) h)
  have h2 := not_isSign_of_mul_self hw
  have ha2 : w ∈ A₀ := hwG
  have hfour : ({1, -1, w, -w} : Set (sphere (0 : ℍ[ℝ]) 1)).ncard = 4 := by
    have hne1 : (1 : sphere (0 : ℍ[ℝ]) 1) ≠ -1 := fun h =>
      not_isSign_of_mul_self hw (by
        have := congrArg (fun z : sphere (0 : ℍ[ℝ]) 1 => (z : ℍ[ℝ]).re) h
        simp at this
        linarith)
    have hne2 : ∀ x : sphere (0 : ℍ[ℝ]) 1, IsSign x → x ≠ w := fun x hx h => h2 (h ▸ hx)
    have hne3 : ∀ x : sphere (0 : ℍ[ℝ]) 1, IsSign x → x ≠ -w := fun x hx h => h2 (by
      rcases isSign_iff.1 hx with rfl | rfl
      · exact isSign_iff.2 (Or.inr (by rw [h, neg_neg]))
      · exact isSign_iff.2 (Or.inl (neg_injective h).symm))
    rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair]
    · exact fun h => ne_neg_of_mul_self hw (congrArg Subtype.val h)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hne2 _ (isSign_iff.2 (Or.inr rfl)), hne3 _ (isSign_iff.2 (Or.inr rfl))⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hne1, hne2 _ (isSign_iff.2 (Or.inl rfl)), hne3 _ (isSign_iff.2 (Or.inl rfl))⟩
  have hsub : ({1, -1, w, -w} : Set (sphere (0 : ℍ[ℝ]) 1)) ⊆ A₀ := by
    rintro x (rfl | rfl | rfl | rfl)
    exacts [A₀.one_mem, hneg₁, ha2, neg_one_mul (w) ▸ A₀.mul_mem hneg₁ ha2]
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [hfour, ← Nat.card_coe_set_eq] at hle
  change 4 ≤ Nat.card A₀ at hle
  have hall := Set.eq_of_subset_of_ncard_le hsub
    (by rw [hfour, ← Nat.card_coe_set_eq]; exact hcard hle) (Set.toFinite _)
  refine ⟨_, hw, ?_⟩
  rintro g ⟨z, hzg, rfl⟩
  have hmem : z.1 * w * z.1⁻¹ ∈ A₀ := by
    show (z.1 * w * z.1⁻¹, (1 : sphere (0 : ℍ[ℝ]) 1)) ∈ G
    have h := G.mul_mem (G.mul_mem hzg (show (w, (1 : sphere (0 : ℍ[ℝ]) 1)) ∈ G from ha2))
      (G.inv_mem hzg)
    rwa [show z * (w, (1 : sphere (0 : ℍ[ℝ]) 1)) * z⁻¹ = (z.1 * w * z.1⁻¹, 1) from
      Prod.ext rfl (show z.2 * 1 * z.2⁻¹ = 1 by rw [mul_one, mul_inv_cancel])] at h
  rw [← SetLike.mem_coe, ← hall] at hmem
  have he : ((z.1 * w * z.1⁻¹ : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]) =
      (z.1 : ℍ[ℝ]) * (w : ℍ[ℝ]) * star (z.1 : ℍ[ℝ]) := by
    rw [Metric.unitSphere.coe_mul, Metric.unitSphere.coe_mul, coe_inv_eq_star]
  rcases hmem with h | h | h | h
  · exact absurd (isSign_iff.2 (Or.inl (conj_eq_one_iff.1 h))) h2
  · refine absurd (isSign_iff.2 (Or.inr ?_)) h2
    rw [mul_inv_eq_iff_eq_mul, neg_one_mul, ← mul_neg_one] at h
    exact mul_left_cancel h
  · exact Or.inl (he.symm.trans (congrArg Subtype.val h))
  · exact Or.inr (he.symm.trans (congrArg Subtype.val h))

/-- The pairs with equal real parts are trivial: the asymmetric case. -/
theorem keepsPoles_fst_or_snd_of_noSquareRoot
    (G : Subgroup (sphere (0 : ℍ[ℝ]) 1 × sphere (0 : ℍ[ℝ]) 1)) [Finite G]
    (hneg₁ : ((-1 : sphere (0 : ℍ[ℝ]) 1), (1 : sphere (0 : ℍ[ℝ]) 1)) ∈ G)
    (hneg₂ : ((1 : sphere (0 : ℍ[ℝ]) 1), (-1 : sphere (0 : ℍ[ℝ]) 1)) ∈ G)
    (hfree : ∀ z ∈ G, (z.1 : ℍ[ℝ]).re = (z.2 : ℍ[ℝ]).re → IsSign z.1)
    (hno : ∀ b : sphere (0 : ℍ[ℝ]) 1, ((1 : sphere (0 : ℍ[ℝ]) 1), b) ∈ G →
      (b : ℍ[ℝ]) * b ≠ -1) :
    KeepsPoles (G.map (MonoidHom.fst _ _)) ∨ KeepsPoles (G.map (MonoidHom.snd _ _)) := by
  classical
  let A := G.map (MonoidHom.fst (sphere (0 : ℍ[ℝ]) 1) (sphere (0 : ℍ[ℝ]) 1))
  let B := G.map (MonoidHom.snd (sphere (0 : ℍ[ℝ]) 1) (sphere (0 : ℍ[ℝ]) 1))
  let A₀ := G.comap (MonoidHom.inl (sphere (0 : ℍ[ℝ]) 1) (sphere (0 : ℍ[ℝ]) 1))
  let B₀ := G.comap (MonoidHom.inr (sphere (0 : ℍ[ℝ]) 1) (sphere (0 : ℍ[ℝ]) 1))
  have : Finite A := Finite.of_surjective _ ((MonoidHom.fst _ _).subgroupMap_surjective G)
  have : Finite B := Finite.of_surjective _ ((MonoidHom.snd _ _).subgroupMap_surjective G)
  have : Finite A₀ := Finite.of_injective (fun a : A₀ => (⟨(a.1, 1), a.2⟩ : G))
    fun a b h => Subtype.ext (congrArg (fun z : G => z.1.1) h)
  have : Finite B₀ := Finite.of_injective (fun b : B₀ => (⟨(1, b.1), b.2⟩ : G))
    fun a b h => Subtype.ext (congrArg (fun z : G => z.1.2) h)
  have hA : (-1 : sphere (0 : ℍ[ℝ]) 1) ∈ A := ⟨_, hneg₁, rfl⟩
  have hB : (-1 : sphere (0 : ℍ[ℝ]) 1) ∈ B := ⟨_, hneg₂, rfl⟩
  rcases exists_axis_or_card A hA with h | ⟨c, hc, hord⟩
  · exact Or.inl h
  rcases exists_axis_or_card B hB with h | ⟨d, hd, -⟩
  · exact Or.inr h
  by_contra hnone
  push Not at hnone
  obtain ⟨hnA, hnB⟩ := hnone
  have hB₀ := isSign_of_mem_inr G hneg₂ hno hnB
  obtain ⟨s, hs, hs2⟩ := exists_mul_self_eq_neg_one_mem B
    (by rcases hd with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> norm_num)
  obtain ⟨⟨a, s'⟩, hz, hs'⟩ := hs
  change s' = s at hs'
  subst hs'
  -- powers of the first factor that are signs
  have hpow : ∀ m : ℕ, IsSign (a ^ m) → IsSign (s' ^ m) := fun m h => by
    have hm : (a ^ m, s' ^ m) ∈ G := G.pow_mem hz m
    rcases isSign_iff.1 h with h | h <;> rw [h] at hm
    · exact hB₀ _ hm
    · have h' := G.mul_mem hneg₁ hm
      exact hB₀ _ (show ((1 : sphere (0 : ℍ[ℝ]) 1), s' ^ m) ∈ G by simpa using h')
  have hns' : ¬ IsSign s' := not_isSign_of_mul_self hs2
  have ha : ¬ IsSign a := fun h => hns' (by simpa using hpow 1 (by simpa using h))
  have h2 : ¬ IsSign (a ^ 2) := fun h => by
    rcases h with h | h <;> rw [Metric.unitSphere.coe_pow, sq] at h
    · exact ha (isSign_of_mul_self h)
    · exact ha (hfree _ hz ((re_eq_zero_of_mul_self h).trans (re_eq_zero_of_mul_self hs2).symm))
  have hsodd : ∀ m : ℕ, Odd m → ¬ IsSign (s' ^ m) := fun m ⟨k, hk⟩ h => by
    have he : ((s' ^ m : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]) =
        (-1 : ℍ[ℝ]) ^ k * (s' : ℍ[ℝ]) := by
      rw [Metric.unitSphere.coe_pow, hk, pow_succ, pow_mul, sq, hs2]
    unfold IsSign at h
    rw [he] at h
    rcases neg_one_pow_eq_or ℍ[ℝ] k with e | e <;> rw [e] at h
    · exact hns' (by rw [one_mul] at h; exact h)
    · rw [neg_one_mul, neg_eq_iff_eq_neg, neg_inj] at h
      exact hns' h.symm
  obtain ⟨rfl, hAc⟩ : c = 4 ∧ Nat.card A = 48 := by
    rcases hord a ⟨_, hz, rfl⟩ ha with h | h | h
    · exact absurd h h2
    · exact absurd (hpow 3 h) (hsodd 3 (by decide))
    · rcases hc with ⟨rfl, hA'⟩ | h' | ⟨rfl, hA'⟩
      · exact absurd (hpow 3 h) (hsodd 3 (by decide))
      · exact h'
      · exact absurd (hpow 5 h) (hsodd 5 (by decide))
  have ha2 : a ^ 2 ∈ A₀ := by
    show (a ^ 2, (1 : sphere (0 : ℍ[ℝ]) 1)) ∈ G
    have h := G.mul_mem (G.pow_mem hz 2) hneg₂
    have hs1 : s' ^ 2 = -1 := Subtype.ext (by simp [sq, hs2])
    simpa [hs1] using h
  have hG₁ := card_eq_mul_inr G
  have hG₂ := card_eq_mul_inl G
  have hB₀c : Nat.card B₀ ≤ 2 := by
    have hinj : Function.Injective fun x : B₀ =>
        (⟨x.1, isSign_iff.1 (hB₀ _ x.2)⟩ : ({1, -1} : Set (sphere (0 : ℍ[ℝ]) 1))) :=
      fun x y h => Subtype.ext (congrArg Subtype.val h :)
    refine (Nat.card_le_card_of_injective _ hinj).trans ?_
    rw [Nat.card_coe_set_eq]
    exact (Set.ncard_insert_le _ _).trans (by simp)
  have hw : ((a ^ 2 : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]) * (a ^ 2 : sphere (0 : ℍ[ℝ]) 1) = -1 := by
    have h4 : IsSign (a ^ 4) := by
      rcases hord a ⟨_, hz, rfl⟩ ha with h | h | h
      exacts [absurd h h2, absurd (hpow 3 h) (hsodd 3 (by decide)), h]
    rw [← Metric.unitSphere.coe_mul, ← pow_add]
    refine h4.resolve_left fun h => h2 (isSign_of_mul_self ?_)
    rw [← Metric.unitSphere.coe_mul, ← pow_add]
    exact h
  refine hnA (keepsPoles_fst_of_card_le G hneg₁ hw ha2 fun hle => ?_)
  show Nat.card A₀ ≤ 4
  change 4 ≤ Nat.card A₀ at hle
  have e1 : Nat.card G = Nat.card A * Nat.card B₀ := hG₁
  have e2 : Nat.card G = Nat.card B * Nat.card A₀ := hG₂
  rw [hAc] at e1
  rcases hd with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] at e2 <;> omega

/-- **One factor keeps a pair of poles.** -/
theorem exists_axis_fst_or_snd
    (G : Subgroup (sphere (0 : ℍ[ℝ]) 1 × sphere (0 : ℍ[ℝ]) 1)) [Finite G]
    (hneg₁ : ((-1 : sphere (0 : ℍ[ℝ]) 1), (1 : sphere (0 : ℍ[ℝ]) 1)) ∈ G)
    (hneg₂ : ((1 : sphere (0 : ℍ[ℝ]) 1), (-1 : sphere (0 : ℍ[ℝ]) 1)) ∈ G)
    (hfree : ∀ z ∈ G, (z.1 : ℍ[ℝ]).re = (z.2 : ℍ[ℝ]).re → IsSign z.1 ∧ IsSign z.2) :
    KeepsPoles (G.map (MonoidHom.fst _ _)) ∨ KeepsPoles (G.map (MonoidHom.snd _ _)) := by
  by_cases hno : ∀ b : sphere (0 : ℍ[ℝ]) 1, ((1 : sphere (0 : ℍ[ℝ]) 1), b) ∈ G →
      (b : ℍ[ℝ]) * b ≠ -1
  · exact keepsPoles_fst_or_snd_of_noSquareRoot G hneg₁ hneg₂ (fun z hz h => (hfree z hz h).1) hno
  push Not at hno
  obtain ⟨b, hb, hb2⟩ := hno
  let σ := (MulEquiv.prodComm :
    sphere (0 : ℍ[ℝ]) 1 × sphere (0 : ℍ[ℝ]) 1 ≃* sphere (0 : ℍ[ℝ]) 1 × sphere (0 : ℍ[ℝ]) 1)
  have : Finite (G.map σ.toMonoidHom) :=
    Finite.of_surjective _ (σ.toMonoidHom.subgroupMap_surjective G)
  have h := keepsPoles_fst_or_snd_of_noSquareRoot (G.map σ.toMonoidHom) ⟨_, hneg₂, rfl⟩
    ⟨_, hneg₁, rfl⟩ (by rintro _ ⟨z, hz, rfl⟩ hre; exact (hfree z hz hre.symm).2) ?_
  · rw [Subgroup.map_map, Subgroup.map_map] at h
    exact h.symm
  rintro a ⟨z, hz, hza⟩ ha2
  have e1 : z.2 = 1 := congrArg Prod.fst hza
  have e2 : z.1 = a := congrArg Prod.snd hza
  have hab : (a, b) ∈ G := by
    have hza' : z = (a, 1) := Prod.ext e2 e1
    have h' := G.mul_mem hz hb
    rw [hza'] at h'
    simpa using h'
  exact not_isSign_of_mul_self ha2
    (hfree _ hab ((re_eq_zero_of_mul_self ha2).trans (re_eq_zero_of_mul_self hb2).symm)).1

/-- **Coordinates in which a free finite group keeps the circles.** -/
theorem exists_coordinates_keep_circles (Γ : Subgroup (ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])) [Finite Γ]
    (hfree : ∀ γ ∈ Γ, ∀ x : ℍ[ℝ], x ≠ 0 → γ x = x → γ = 1) :
    ∃ e : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], ∀ γ ∈ Γ, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ x,
      e (γ (e.symm ((Complex.I : ℍ[ℝ]) * x))) =
        s • ((Complex.I : ℍ[ℝ]) * e (γ (e.symm x))) := by
  classical
  let G : Subgroup (sphere (0 : ℍ[ℝ]) 1 × sphere (0 : ℍ[ℝ]) 1) :=
    { carrier := {z | ∃ γ ∈ Γ, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
        ∀ x, (z.1 : ℍ[ℝ]) * x * star (z.2 : ℍ[ℝ]) = s • γ x}
      one_mem' := ⟨1, Γ.one_mem, 1, Or.inl rfl, fun x => by simp⟩
      mul_mem' := by
        rintro z z' ⟨γ, hγ, s, hs, h⟩ ⟨γ', hγ', s', hs', h'⟩
        refine ⟨γ * γ', Γ.mul_mem hγ hγ', s * s', ?_, fun x => ?_⟩
        · rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> simp
        · rw [LinearIsometryEquiv.coe_mul, Function.comp_apply, mul_smul, ← map_smul, ← h', ← h]
          simp [star_mul, mul_assoc]
      inv_mem' := by
        rintro z ⟨γ, hγ, s, hs, h⟩
        refine ⟨γ⁻¹, Γ.inv_mem hγ, s, hs, fun x => γ.injective ?_⟩
        rw [map_smul, LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.apply_symm_apply]
        have h' := h ((z⁻¹.1 : ℍ[ℝ]) * x * star (z⁻¹.2 : ℍ[ℝ]))
        rw [Prod.fst_inv, Prod.snd_inv, coe_inv_eq_star, coe_inv_eq_star, star_star,
          ← mul_assoc, ← mul_assoc, mul_star_sphere, one_mul, mul_assoc, mul_star_sphere,
          mul_one] at h'
        rw [Prod.fst_inv, Prod.snd_inv, coe_inv_eq_star, coe_inv_eq_star, star_star]
        conv_rhs => rw [h', smul_smul]
        rcases hs with rfl | rfl <;> simp }
  have hfix : ∀ γ ∈ Γ, ∀ s : ℝ, (s = 1 ∨ s = -1) → ∀ x : ℍ[ℝ], x ≠ 0 → s • γ x = x →
      ∀ y, s • γ y = y := by
    intro γ hγ s hs x hx hfx y
    rcases hs with rfl | rfl
    · rw [one_smul] at hfx ⊢
      rw [hfree γ hγ x hx hfx]
      rfl
    · rw [neg_one_smul, neg_eq_iff_eq_neg] at hfx
      have hsq : γ * γ = 1 := hfree _ (Γ.mul_mem hγ hγ) x hx (by
        rw [LinearIsometryEquiv.coe_mul, Function.comp_apply, hfx, map_neg, hfx, neg_neg])
      rw [neg_one_smul, neg_eq_iff_eq_neg]
      by_contra hy
      have hz : y + γ y ≠ 0 := fun h => hy (eq_neg_of_add_eq_zero_right h)
      have hg : γ = 1 := hfree γ hγ _ hz (by
        rw [map_add, ← Function.comp_apply (f := γ) (g := γ), ← LinearIsometryEquiv.coe_mul, hsq,
          LinearIsometryEquiv.coe_one, id_eq, add_comm])
      rw [hg, LinearIsometryEquiv.coe_one, id_eq, eq_neg_iff_add_eq_zero, ← two_smul ℝ x,
        smul_eq_zero] at hfx
      exact hx (hfx.resolve_left two_ne_zero)
  have hpair : ∀ z ∈ G, (z.1 : ℍ[ℝ]).re = (z.2 : ℍ[ℝ]).re → IsSign z.1 ∧ IsSign z.2 := by
    rintro z ⟨γ, hγ, s, hs, h⟩ hre
    obtain ⟨x, hx, hxe⟩ := exists_ne_zero_mul_eq_mul z.1 z.2 hre
    have hfx : s • γ x = x := by rw [← h, hxe, mul_assoc, mul_star_sphere, mul_one]
    rcases eq_or_neg_of_forall_mul_star fun y => (h y).trans (hfix γ hγ s hs x hx hfx y) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [⟨Or.inl h1, Or.inl h2⟩, ⟨Or.inr h1, Or.inr h2⟩]
  have : Finite G := by
    suffices h : (G : Set (sphere (0 : ℍ[ℝ]) 1 × sphere (0 : ℍ[ℝ]) 1)).Finite from h.to_subtype
    have hsub : (G : Set (sphere (0 : ℍ[ℝ]) 1 × sphere (0 : ℍ[ℝ]) 1)) ⊆
        ⋃ γ : Γ, ⋃ s ∈ ({1, -1} : Set ℝ),
          {z | ∀ x, (z.1 : ℍ[ℝ]) * x * star (z.2 : ℍ[ℝ]) = s • γ.1 x} := by
      rintro z ⟨γ, hγ, s, hs, h⟩
      exact Set.mem_iUnion.2 ⟨⟨γ, hγ⟩, Set.mem_biUnion (by simpa using hs) h⟩
    refine (Set.finite_iUnion fun γ => (Set.toFinite _).biUnion fun s _ => ?_).subset hsub
    rcases Set.eq_empty_or_nonempty {z : sphere (0 : ℍ[ℝ]) 1 × sphere (0 : ℍ[ℝ]) 1 |
        ∀ x, (z.1 : ℍ[ℝ]) * x * star (z.2 : ℍ[ℝ]) = s • γ.1 x} with h | ⟨z₀, hz₀⟩
    · rw [h]; exact Set.finite_empty
    refine ((Set.finite_singleton (-z₀.1, -z₀.2)).insert z₀).subset fun z hz => ?_
    have hd : ∀ x, ((z₀.1⁻¹ * z.1 : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]) * x *
        star ((z₀.2⁻¹ * z.2 : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]) = x := fun x => by
      rw [Metric.unitSphere.coe_mul, Metric.unitSphere.coe_mul, coe_inv_eq_star, coe_inv_eq_star,
        star_mul, star_star]
      calc star (z₀.1 : ℍ[ℝ]) * z.1 * x * (star (z.2 : ℍ[ℝ]) * z₀.2)
          = star (z₀.1 : ℍ[ℝ]) * ((z.1 : ℍ[ℝ]) * x * star (z.2 : ℍ[ℝ])) * z₀.2 := by
            simp only [mul_assoc]
        _ = x := by
            rw [hz x, ← hz₀ x, ← mul_assoc, ← mul_assoc, star_mul_sphere, one_mul, mul_assoc,
              star_mul_sphere, mul_one]
    rcases eq_or_neg_of_forall_mul_star hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (Prod.ext (inv_mul_eq_one.1 (Subtype.ext h1)).symm
        (inv_mul_eq_one.1 (Subtype.ext h2)).symm)
    · refine Or.inr (Prod.ext ?_ ?_)
      · have e : z₀.1⁻¹ * z.1 = -1 := Subtype.ext h1
        rw [inv_mul_eq_iff_eq_mul, mul_neg_one] at e
        exact e
      · have e : z₀.2⁻¹ * z.2 = -1 := Subtype.ext h2
        rw [inv_mul_eq_iff_eq_mul, mul_neg_one] at e
        exact e
  have hcover : ∀ γ ∈ Γ, ∃ z ∈ G, ∀ x, (z.1 : ℍ[ℝ]) * x * star (z.2 : ℍ[ℝ]) = γ x := by
    intro γ hγ
    obtain ⟨p, q, h | h⟩ := exists_isometry_eq γ
    · exact ⟨(p, q), ⟨γ, hγ, 1, Or.inl rfl, fun x => by rw [one_smul, h]⟩, fun x => (h x).symm⟩
    · obtain ⟨x, hx, hfx⟩ := exists_fixed_star p q
      obtain rfl := hfree γ hγ x hx ((h x).trans hfx)
      exact ⟨1, G.one_mem, fun y => by simp⟩
  have hn₁ : ((-1 : sphere (0 : ℍ[ℝ]) 1), (1 : sphere (0 : ℍ[ℝ]) 1)) ∈ G :=
    ⟨1, Γ.one_mem, -1, Or.inr rfl, fun x => by simp⟩
  have hn₂ : ((1 : sphere (0 : ℍ[ℝ]) 1), (-1 : sphere (0 : ℍ[ℝ]) 1)) ∈ G :=
    ⟨1, Γ.one_mem, -1, Or.inr rfl, fun x => by simp⟩
  have hswap : ∀ (c : sphere (0 : ℍ[ℝ]) 1) (u : ℍ[ℝ]),
      (c : ℍ[ℝ]) * (Complex.I : ℍ[ℝ]) * star (c : ℍ[ℝ]) = u →
      ∀ p : sphere (0 : ℍ[ℝ]) 1, ((p : ℍ[ℝ]) * u * star (p : ℍ[ℝ]) = u ∨
        (p : ℍ[ℝ]) * u * star (p : ℍ[ℝ]) = -u) →
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ y, star (c : ℍ[ℝ]) * p * c * ((Complex.I : ℍ[ℝ]) * y) =
        s • ((Complex.I : ℍ[ℝ]) * (star (c : ℍ[ℝ]) * p * c * y)) := by
    intro c u hcu p hp
    have e1 : (c : ℍ[ℝ]) * (Complex.I : ℍ[ℝ]) = u * c := by
      rw [← hcu, mul_assoc _ (star (c : ℍ[ℝ])), star_mul_sphere, mul_one]
    have e2 : star (c : ℍ[ℝ]) * u = (Complex.I : ℍ[ℝ]) * star (c : ℍ[ℝ]) := by
      rw [← hcu, ← mul_assoc, ← mul_assoc, star_mul_sphere, one_mul]
    obtain ⟨s, hs, hps⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ (p : ℍ[ℝ]) * u = s • (u * p) := by
      rcases hp with h | h
      · exact ⟨1, Or.inl rfl, by rw [one_smul]; exact (conj_eq_iff_commute p u).1 h⟩
      · refine ⟨-1, Or.inr rfl, ?_⟩
        rw [neg_one_smul, ← neg_mul, ← h, mul_assoc, star_mul_sphere, mul_one]
    refine ⟨s, hs, fun y => ?_⟩
    calc star (c : ℍ[ℝ]) * p * c * ((Complex.I : ℍ[ℝ]) * y)
        = star (c : ℍ[ℝ]) * ((p : ℍ[ℝ]) * u) * c * y := by
          rw [← mul_assoc (star (c : ℍ[ℝ]) * p * c), mul_assoc _ (c : ℍ[ℝ]) (Complex.I : ℍ[ℝ]), e1]
          simp only [mul_assoc]
      _ = s • (star (c : ℍ[ℝ]) * u * p * c * y) := by
          rw [hps, mul_smul_comm, smul_mul_assoc, smul_mul_assoc]
          simp only [mul_assoc]
      _ = s • ((Complex.I : ℍ[ℝ]) * (star (c : ℍ[ℝ]) * p * c * y)) := by
          rw [e2]; simp only [mul_assoc]
  have hconj : ∀ u : ℍ[ℝ], u * u = -1 → ∃ c : sphere (0 : ℍ[ℝ]) 1,
      (c : ℍ[ℝ]) * (Complex.I : ℍ[ℝ]) * star (c : ℍ[ℝ]) = u := fun u hu => exists_conj_imI_eq hu
  let Lmul : sphere (0 : ℍ[ℝ]) 1 → (ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) := fun c =>
    (⟨LinearMap.mulLeft ℝ (star (c : ℍ[ℝ])), fun x => by
      rw [LinearMap.mulLeft_apply, norm_mul, norm_star, norm_eq_of_mem_sphere, one_mul]⟩ :
      ℍ[ℝ] →ₗᵢ[ℝ] ℍ[ℝ]).toLinearIsometryEquiv rfl
  have hLmul : ∀ c x, Lmul c x = star (c : ℍ[ℝ]) * x := fun c x => rfl
  have hLsymm : ∀ c x, (Lmul c).symm x = (c : ℍ[ℝ]) * x := fun c x => by
    refine (Lmul c).injective ?_
    rw [LinearIsometryEquiv.apply_symm_apply, hLmul, ← mul_assoc, star_mul_sphere, one_mul]
  rcases exists_axis_fst_or_snd G hn₁ hn₂ hpair with ⟨u, hu, hA⟩ | ⟨u, hu, hB⟩
  · obtain ⟨c, hc⟩ := hconj u hu
    refine ⟨Lmul c, fun γ hγ => ?_⟩
    obtain ⟨z, hz, h⟩ := hcover γ hγ
    obtain ⟨s, hs, hsy⟩ := hswap c u hc z.1 (hA z.1 ⟨z, hz, rfl⟩)
    refine ⟨s, hs, fun x => ?_⟩
    simp only [hLmul, hLsymm, ← h]
    have := congrArg (· * star (z.2 : ℍ[ℝ])) (hsy x)
    simp only [smul_mul_assoc, mul_assoc] at this ⊢
    exact this
  · obtain ⟨c, hc⟩ := hconj u hu
    let e : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
      ((⟨{ toFun := star, map_add' := star_add, map_smul' := fun r x => by ext <;> simp },
        norm_star⟩ : ℍ[ℝ] →ₗᵢ[ℝ] ℍ[ℝ]).toLinearIsometryEquiv rfl).trans (Lmul c)
    have he : ∀ x, e x = star (c : ℍ[ℝ]) * star x := fun x => rfl
    have hes : ∀ x, e.symm x = star ((c : ℍ[ℝ]) * x) := fun x => by
      refine e.injective ?_
      rw [LinearIsometryEquiv.apply_symm_apply, he, star_star, ← mul_assoc, star_mul_sphere,
        one_mul]
    refine ⟨e, fun γ hγ => ?_⟩
    obtain ⟨z, hz, h⟩ := hcover γ hγ
    obtain ⟨s, hs, hsy⟩ := hswap c u hc z.2 (hB z.2 ⟨z, hz, rfl⟩)
    refine ⟨s, hs, fun x => ?_⟩
    simp only [he, hes, ← h, star_mul, star_star]
    have := congrArg (· * star (z.1 : ℍ[ℝ])) (hsy x)
    simp only [smul_mul_assoc, mul_assoc] at this ⊢
    exact this

end Quaternion

end
