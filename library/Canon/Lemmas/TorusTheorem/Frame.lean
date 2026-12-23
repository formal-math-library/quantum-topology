/-
Bases of free abelian subgroups of rank two.
-/
import Canon.Lemmas.TorusTheorem.Cut
import Mathlib.RingTheory.Int.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Bases of free abelian subgroups of rank two

A frame of a subgroup is a pair of elements in which each element is written once. A subgroup
has finite index in a framed one unless it lies on the first axis of some frame.
-/

open Set

namespace TorusTheorem

variable {G : Type*} [Group G]

/-- Two commuting elements in which each element of `A` is written exactly once. -/
structure Frame (A : Subgroup G) where
  /-- The first axis. -/
  a : G
  /-- The second axis. -/
  b : G
  a_mem : a ∈ A
  b_mem : b ∈ A
  comm : Commute a b
  exists_eq : ∀ x ∈ A, ∃ i j : ℤ, x = a ^ i * b ^ j
  unique : ∀ i j : ℤ, a ^ i * b ^ j = 1 → i = 0 ∧ j = 0

namespace Frame

variable {A : Subgroup G} (F : Frame A)

/-- The element with given coordinates. -/
def elt (i j : ℤ) : G := F.a ^ i * F.b ^ j

/-- Elements with coordinates lie in the subgroup. -/
theorem elt_mem (i j : ℤ) : F.elt i j ∈ A :=
  A.mul_mem (A.zpow_mem F.a_mem i) (A.zpow_mem F.b_mem j)

/-- Coordinates add. -/
theorem elt_mul (i j k l : ℤ) : F.elt i j * F.elt k l = F.elt (i + k) (j + l) := by
  simp only [elt, zpow_add]
  rw [mul_assoc (F.a ^ i), ← mul_assoc (F.b ^ j), (F.comm.zpow_zpow k j).eq.symm]
  simp only [mul_assoc]

/-- The origin. -/
theorem elt_zero : F.elt 0 0 = 1 := by simp [elt]

/-- Coordinates are negated by inversion. -/
theorem elt_inv (i j : ℤ) : (F.elt i j)⁻¹ = F.elt (-i) (-j) :=
  inv_eq_of_mul_eq_one_right (by rw [elt_mul, add_neg_cancel, add_neg_cancel, elt_zero])

/-- Coordinates are multiplied by powers. -/
theorem elt_zpow (i j n : ℤ) : F.elt i j ^ n = F.elt (i * n) (j * n) := by
  simp only [elt]
  rw [(F.comm.zpow_zpow i j).mul_zpow, ← zpow_mul, ← zpow_mul]

/-- The first axis in coordinates. -/
theorem a_zpow (i : ℤ) : F.a ^ i = F.elt i 0 := by simp [elt]

/-- The second axis in coordinates. -/
theorem b_zpow (j : ℤ) : F.b ^ j = F.elt 0 j := by simp [elt]

/-- An element has one pair of coordinates. -/
theorem elt_injective {i j k l : ℤ} (h : F.elt i j = F.elt k l) : i = k ∧ j = l := by
  have h1 : F.elt (i - k) (j - l) = 1 := by
    rw [sub_eq_add_neg, sub_eq_add_neg, ← elt_mul, ← elt_inv, h, mul_inv_cancel]
  obtain ⟨hi, hj⟩ := F.unique _ _ h1
  exact ⟨by omega, by omega⟩

/-- Every element has coordinates. -/
theorem exists_elt {x : G} (hx : x ∈ A) : ∃ i j, x = F.elt i j := F.exists_eq x hx

include F in
/-- A framed subgroup is abelian. -/
theorem commute {x y : G} (hx : x ∈ A) (hy : y ∈ A) : Commute x y := by
  obtain ⟨i, j, rfl⟩ := F.exists_elt hx
  obtain ⟨k, l, rfl⟩ := F.exists_elt hy
  show _ = _
  rw [elt_mul, elt_mul, add_comm i, add_comm j]

/-- An element of the subgroup with a nonzero power on the first axis lies on it. -/
theorem mem_zpowers_of_zpow_mem {x : G} (hx : x ∈ A) {n : ℤ} (hn : n ≠ 0)
    (h : x ^ n ∈ Subgroup.zpowers F.a) : x ∈ Subgroup.zpowers F.a := by
  obtain ⟨i, j, rfl⟩ := F.exists_elt hx
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 h
  rw [elt_zpow, a_zpow] at hm
  obtain rfl : j = 0 := (mul_eq_zero.1 (F.elt_injective hm).2.symm).resolve_right hn
  exact Subgroup.mem_zpowers_iff.2 ⟨i, F.a_zpow i⟩

include F in
/-- An element of the subgroup other than the identity has infinite order. -/
theorem not_isOfFinOrder {x : G} (hx : x ∈ A) (h1 : x ≠ 1) : ¬ IsOfFinOrder x := by
  rw [isOfFinOrder_iff_zpow_eq_one]
  rintro ⟨n, hn, h⟩
  obtain ⟨i, j, rfl⟩ := F.exists_elt hx
  rw [elt_zpow] at h
  obtain ⟨hi, hj⟩ := F.unique _ _ h
  rw [(mul_eq_zero.1 hi).resolve_right hn, (mul_eq_zero.1 hj).resolve_right hn] at h1
  exact h1 F.elt_zero

/-- The frame with the second axis reversed. -/
def flip : Frame A where
  a := F.a
  b := F.b⁻¹
  a_mem := F.a_mem
  b_mem := A.inv_mem F.b_mem
  comm := F.comm.inv_right
  exists_eq x hx := by
    obtain ⟨i, j, rfl⟩ := F.exists_elt hx
    exact ⟨i, -j, by simp [elt]⟩
  unique i j h := by
    obtain ⟨hi, hj⟩ := F.unique i (-j) (by simpa using h)
    exact ⟨hi, by omega⟩

/-- Coordinates in the flipped frame. -/
theorem flip_elt (i j : ℤ) : F.flip.elt i j = F.elt i (-j) := by simp [elt, flip]

/-- The frame with the axes exchanged. -/
def swap : Frame A where
  a := F.b
  b := F.a
  a_mem := F.b_mem
  b_mem := F.a_mem
  comm := F.comm.symm
  exists_eq x hx := by
    obtain ⟨i, j, rfl⟩ := F.exists_elt hx
    exact ⟨j, i, (F.comm.zpow_zpow i j).eq⟩
  unique i j h := by
    obtain ⟨hj, hi⟩ := F.unique j i (by rwa [(F.comm.zpow_zpow j i).eq])
    exact ⟨hi, hj⟩

/-- Coordinates in the swapped frame. -/
theorem swap_elt (i j : ℤ) : F.swap.elt i j = F.elt j i := (F.comm.zpow_zpow j i).eq.symm

/-- A conjugate subgroup has the conjugate frame. -/
def conj (g : G) : Frame (A.map (MulAut.conj g).toMonoidHom) where
  a := MulAut.conj g F.a
  b := MulAut.conj g F.b
  a_mem := ⟨F.a, F.a_mem, rfl⟩
  b_mem := ⟨F.b, F.b_mem, rfl⟩
  comm := F.comm.map (MulAut.conj g)
  exists_eq := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, j, rfl⟩ := F.exists_elt hx
    refine ⟨i, j, ?_⟩
    show MulAut.conj g (F.elt i j) = _
    simp only [elt, map_mul, map_zpow]
  unique i j h := by
    rw [← map_zpow, ← map_zpow, ← map_mul] at h
    exact F.unique i j ((MulAut.conj g).injective (by rw [h, map_one]))

include F in
/-- A framed subgroup is free abelian of rank two. -/
theorem nonempty_mulEquiv : Nonempty (A ≃* Multiplicative (ℤ × ℤ)) := by
  let f : Multiplicative (ℤ × ℤ) →* A :=
    { toFun := fun p => ⟨F.elt p.toAdd.1 p.toAdd.2, F.elt_mem _ _⟩
      map_one' := Subtype.ext (by simp [elt_zero])
      map_mul' := fun p q => Subtype.ext (by simp [elt_mul]) }
  refine ⟨(MulEquiv.ofBijective f ⟨fun p q h => ?_, fun x => ?_⟩).symm⟩
  · obtain ⟨h1, h2⟩ := F.elt_injective (congrArg Subtype.val h)
    exact Multiplicative.toAdd.injective (Prod.ext h1 h2)
  · obtain ⟨i, j, hx⟩ := F.exists_elt x.2
    exact ⟨Multiplicative.ofAdd (i, j), Subtype.ext hx.symm⟩

end Frame

/-- A free abelian subgroup of rank two has a frame with any unimodular axes. -/
theorem exists_frame_of_det {A : Subgroup G} (e : A ≃* Multiplicative (ℤ × ℤ)) {p q r s : ℤ}
    (hdet : p * s - q * r = 1) : ∃ F : Frame A,
      F.a = (e.symm (Multiplicative.ofAdd (p, q)) : G) ∧
        F.b = (e.symm (Multiplicative.ofAdd (r, s)) : G) := by
  let φ : Multiplicative (ℤ × ℤ) →* G := A.subtype.comp e.symm.toMonoidHom
  have hφ : Function.Injective φ := A.subtype_injective.comp e.symm.injective
  have hlin : ∀ i j : ℤ, φ (Multiplicative.ofAdd (p, q)) ^ i * φ (Multiplicative.ofAdd (r, s)) ^ j
      = φ (Multiplicative.ofAdd (p * i + r * j, q * i + s * j)) := fun i j => by
    rw [← map_zpow φ, ← map_zpow φ, ← map_mul φ]
    congr 1
    exact Multiplicative.toAdd.injective (by simp [mul_comm])
  refine ⟨{ a := φ (Multiplicative.ofAdd (p, q))
            b := φ (Multiplicative.ofAdd (r, s))
            a_mem := (e.symm _).2
            b_mem := (e.symm _).2
            comm := (Commute.all _ _).map φ
            exists_eq := fun x hx => ?_
            unique := fun i j h => ?_ }, rfl, rfl⟩
  · set m := (e ⟨x, hx⟩).toAdd.1 with hm
    set n := (e ⟨x, hx⟩).toAdd.2 with hn
    refine ⟨s * m - r * n, p * n - q * m, ?_⟩
    rw [hlin, show p * (s * m - r * n) + r * (p * n - q * m) = m by linear_combination m * hdet,
      show q * (s * m - r * n) + s * (p * n - q * m) = n by linear_combination n * hdet, hm, hn]
    simp [φ]
  · rw [hlin, ← map_one φ, ← ofAdd_zero] at h
    have h' := Prod.ext_iff.1 (Multiplicative.ofAdd.injective (hφ h))
    simp only [Prod.fst_zero, Prod.snd_zero] at h'
    exact ⟨by linear_combination s * h'.1 - r * h'.2 - i * hdet,
      by linear_combination p * h'.2 - q * h'.1 - j * hdet⟩

/-- A free abelian subgroup of rank two has a frame. -/
theorem nonempty_frame {A : Subgroup G} (e : A ≃* Multiplicative (ℤ × ℤ)) : Nonempty (Frame A) :=
  let ⟨F, _⟩ := exists_frame_of_det e (p := 1) (q := 0) (r := 0) (s := 1) (by ring)
  ⟨F⟩

/-- A subgroup covered by finitely many translates of another has finite index over it. -/
theorem relIndex_ne_zero_of_cover {H K : Subgroup G} {s : Set G} (hs : s.Finite)
    (h : ∀ x ∈ H, ∃ f ∈ s, x * f⁻¹ ∈ K) : K.relIndex H ≠ 0 := by
  classical
  have key : ∀ x : H, ∃ f ∈ s, (x⁻¹ : G) * f⁻¹ ∈ K := fun x => h _ (H.inv_mem x.2)
  choose f hfs hf using key
  have hfin : Finite s := hs.to_subtype
  have : Finite (H ⧸ K.subgroupOf H) := by
    refine Finite.of_injective (fun q => (⟨f q.out, hfs _⟩ : s)) fun q q' hq => ?_
    have hff : f q.out = f q'.out := congrArg Subtype.val hq
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', QuotientGroup.eq,
      Subgroup.mem_subgroupOf]
    push_cast
    have h2 := K.mul_mem (hf q.out) (K.inv_mem (hf q'.out))
    rw [hff] at h2
    simpa [mul_assoc] using h2
  exact (Subgroup.finiteIndex_of_finite_quotient (H := K.subgroupOf H)).index_ne_zero

/-- A subgroup with a nonzero power of the first axis and an element off it has finite index. -/
theorem Frame.relIndex_ne_zero {A : Subgroup G} (F : Frame A) {S : Subgroup G} {m i j : ℤ}
    (hm : m ≠ 0) (hmS : F.a ^ m ∈ S) (hj : j ≠ 0) (hxS : F.elt i j ∈ S) :
    S.relIndex A ≠ 0 := by
  set N := m * j with hN
  have hN0 : N ≠ 0 := mul_ne_zero hm hj
  rw [F.a_zpow] at hmS
  have h1 : ∀ k, F.elt (N * k) 0 ∈ S := fun k => by
    have := S.zpow_mem hmS (j * k)
    rwa [F.elt_zpow, zero_mul, show m * (j * k) = N * k by ring] at this
  have h2 : ∀ l, F.elt 0 (N * l) ∈ S := fun l => by
    have h4 : F.elt (-(i * (m * l))) 0 ∈ S := by
      have := S.zpow_mem hmS (-(i * l))
      rwa [F.elt_zpow, zero_mul, show m * -(i * l) = -(i * (m * l)) by ring] at this
    have := S.mul_mem h4 (S.zpow_mem hxS (m * l))
    rwa [F.elt_zpow, F.elt_mul, neg_add_cancel, zero_add, show j * (m * l) = N * l by ring]
      at this
  refine relIndex_ne_zero_of_cover
    (s := (fun p : ℤ × ℤ => F.elt p.1 p.2) ''
      (Set.Ico 0 |N| ×ˢ Set.Ico 0 |N|))
    (((finite_Ico 0 |N|).prod (finite_Ico 0 |N|)).image _) fun x hx => ?_
  obtain ⟨k, l, rfl⟩ := F.exists_elt hx
  refine ⟨F.elt (k % N) (l % N), mem_image_of_mem (fun p : ℤ × ℤ => F.elt p.1 p.2)
    (show (k % N, l % N) ∈ Set.Ico 0 |N| ×ˢ Set.Ico 0 |N| from
      ⟨⟨Int.emod_nonneg _ hN0, Int.emod_lt_abs _ hN0⟩,
        ⟨Int.emod_nonneg _ hN0, Int.emod_lt_abs _ hN0⟩⟩), ?_⟩
  have hk : N * (k / N) = k + -(k % N) := by linarith [Int.mul_ediv_add_emod k N]
  have hl : N * (l / N) = l + -(l % N) := by linarith [Int.mul_ediv_add_emod l N]
  have := S.mul_mem (h1 (k / N)) (h2 (l / N))
  rw [F.elt_inv, F.elt_mul]
  rwa [F.elt_mul, add_zero, zero_add, hk, hl] at this

/-- A subgroup lies on the first axis of a frame of `A` or has finite index in `A`. -/
theorem exists_frame_or_relIndex_ne_zero {A S : Subgroup G}
    (e : A ≃* Multiplicative (ℤ × ℤ)) (hS : S ≤ A) :
    (∃ F : Frame A, S ≤ Subgroup.zpowers F.a) ∨ S.relIndex A ≠ 0 := by
  by_cases hbot : S = ⊥
  · obtain ⟨F⟩ := nonempty_frame e
    exact Or.inl ⟨F, hbot ▸ bot_le⟩
  obtain ⟨x, hxS, hx1⟩ := Subgroup.bot_or_exists_ne_one S |>.resolve_left hbot
  set m := (e ⟨x, hS hxS⟩).toAdd.1 with hm
  set n := (e ⟨x, hS hxS⟩).toAdd.2 with hn
  have hg : 0 < Int.gcd m n := Nat.pos_of_ne_zero fun h0 => hx1 <| by
    obtain ⟨h1, h2⟩ := Int.gcd_eq_zero_iff.1 h0
    have : e ⟨x, hS hxS⟩ = 1 := Multiplicative.toAdd.injective (Prod.ext h1 h2)
    exact congrArg Subtype.val (e.injective (this.trans (map_one e).symm))
  obtain ⟨p, q, hco, hp, hq⟩ := Int.exists_gcd_one hg
  obtain ⟨s, r, hbez⟩ := Int.isCoprime_iff_gcd_eq_one.2 hco
  obtain ⟨F, hFa, -⟩ := exists_frame_of_det e (p := p) (q := q) (r := -r) (s := s)
    (by linear_combination hbez)
  have hxa : F.a ^ (Int.gcd m n : ℤ) = x := by
    rw [hFa, ← SubgroupClass.coe_zpow, ← map_zpow, ← ofAdd_zsmul]
    have : Multiplicative.ofAdd ((Int.gcd m n : ℤ) • (p, q)) = e ⟨x, hS hxS⟩ :=
      Multiplicative.toAdd.injective <| Prod.ext
        (by simp only [toAdd_ofAdd, Prod.smul_mk, smul_eq_mul, ← hm]; linear_combination -hp)
        (by simp only [toAdd_ofAdd, Prod.smul_mk, smul_eq_mul, ← hn]; linear_combination -hq)
    rw [this, e.symm_apply_apply]
  by_cases hle : S ≤ Subgroup.zpowers F.a
  · exact Or.inl ⟨F, hle⟩
  obtain ⟨y, hyS, hy⟩ := SetLike.not_le_iff_exists.1 hle
  obtain ⟨i, j, rfl⟩ := F.exists_elt (hS hyS)
  refine Or.inr (F.relIndex_ne_zero (m := (Int.gcd m n : ℤ)) (by omega) (hxa ▸ hxS)
    (fun hj => hy ?_) hyS)
  exact Subgroup.mem_zpowers_iff.2 ⟨i, by rw [hj, F.a_zpow]⟩

/-- Of two free abelian subgroups of rank two, one inside the other, the smaller has finite
index. -/
theorem relIndex_ne_zero_of_equiv {A S : Subgroup G} (e : A ≃* Multiplicative (ℤ × ℤ))
    (f : S ≃* Multiplicative (ℤ × ℤ)) (hS : S ≤ A) : S.relIndex A ≠ 0 := by
  rcases exists_frame_or_relIndex_ne_zero e hS with ⟨F, hF⟩ | h
  · obtain ⟨F'⟩ := nonempty_frame f
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (hF F'.a_mem)
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (hF F'.b_mem)
    have : F'.elt n (-m) = 1 := by
      simp only [Frame.elt]
      rw [← hm, ← hn, ← zpow_mul, ← zpow_mul, ← zpow_add, show m * n + n * -m = 0 by ring,
        zpow_zero]
    obtain ⟨hn0, hm0⟩ := F'.unique _ _ this
    have ha : F'.elt 1 0 = F'.elt 0 0 := by
      rw [F'.elt_zero, ← F'.a_zpow, zpow_one, ← hm, show m = 0 by omega, zpow_zero]
    exact absurd (F'.elt_injective ha).1 one_ne_zero
  · exact h

end TorusTheorem
