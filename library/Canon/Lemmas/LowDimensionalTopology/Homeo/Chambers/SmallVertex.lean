/-
The groups of small vertices: recognising their standard forms.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.SmallEnds
import Canon.Lemmas.LowDimensionalTopology.Fibred.Vertical.Basic
import Canon.Lemmas.LowDimensionalTopology.Mirror.Reflection
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Forms of small vertices

The group of a small vertex has one of three forms.  A torsion free group that is not commutative
and has a lattice of index two is a Klein vertex.  The mirror group of a group without involution
whose one mirrored subgroup is everything is a mirrored cusp.  The mirror group of an infinite
cyclic group with mirrored subgroup of index two is a Moebius vertex.

## Main results

* `LowDimensionalTopology.Fibred.IsLatticeBasis.exists_isKleinVertex`.
* `LowDimensionalTopology.MirrorGroup.isMirroredCusp`.
* `LowDimensionalTopology.MirrorGroup.exists_isMoebiusVertex`.
* `LowDimensionalTopology.MirrorGroup.not_commute_pow`: three letters give no large commutative subgroup.

This file contains lemmas and auxiliary definitions only.
-/

open LowDimensionalTopology.GraphSystems DihedralGroup

namespace LowDimensionalTopology.Fibred.IsLatticeBasis

variable {G : Type*} [Group G] {E : Subgroup G} {x y : G}

/-- A change of basis by a matrix of determinant of absolute value one. -/
theorem change (h : IsLatticeBasis E x y) {a b c d : ℤ}
    (he : (a * d - b * c) * (a * d - b * c) = 1) :
    IsLatticeBasis E (x ^ a * y ^ b) (x ^ c * y ^ d) := by
  have hc := h.commute
  have hpow : ∀ m n : ℤ, (x ^ a * y ^ b) ^ m * (x ^ c * y ^ d) ^ n =
      x ^ (a * m + c * n) * y ^ (b * m + d * n) := fun m n => by
    rw [(hc.zpow_zpow a b).mul_zpow, (hc.zpow_zpow c d).mul_zpow, ← zpow_mul, ← zpow_mul,
      ← zpow_mul, ← zpow_mul, h.pow_mul_pow]
  refine ⟨h.commute_of_mem ((h.mem_iff _).2 ⟨a, b, rfl⟩) ((h.mem_iff _).2 ⟨c, d, rfl⟩),
    fun z => ⟨fun hz => ?_, fun ⟨m, n, hz⟩ => (h.mem_iff z).2 ⟨_, _, hz.trans (hpow m n)⟩⟩,
    fun m n hmn => ?_⟩
  · obtain ⟨M, N, rfl⟩ := (h.mem_iff z).1 hz
    refine ⟨(a * d - b * c) * (d * M - c * N), (a * d - b * c) * (a * N - b * M), ?_⟩
    rw [hpow]
    congr 2
    · linear_combination -M * he
    · linear_combination -N * he
  · rw [hpow] at hmn
    obtain ⟨h1, h2⟩ := h.eq_zero _ _ hmn
    constructor
    · linear_combination -m * he + (a * d - b * c) * (d * h1 - c * h2)
    · linear_combination -n * he + (a * d - b * c) * (a * h2 - b * h1)

/-- The basis may be changed so that a given element is a power of its first vector. -/
theorem exists_change (h : IsLatticeBasis E x y) {z : G} (hz : z ∈ E) :
    ∃ v w : G, ∃ k : ℤ, IsLatticeBasis E v w ∧ z = v ^ k := by
  obtain ⟨m, n, rfl⟩ := (h.mem_iff z).1 hz
  by_cases h0 : m = 0 ∧ n = 0
  · exact ⟨x, y, 0, h, by simp [h0.1, h0.2]⟩
  have hg : 0 < Int.gcd m n := Int.gcd_pos_iff.2 (by omega)
  obtain ⟨m', n', hco, hm, hn⟩ := Int.exists_gcd_one hg
  obtain ⟨p, q, hpq⟩ := Int.isCoprime_iff_gcd_eq_one.2 hco
  refine ⟨x ^ m' * y ^ n', x ^ (-q) * y ^ p, Int.gcd m n,
    h.change (by linear_combination (m' * p - n' * -q + 1) * hpq), ?_⟩
  rw [(h.commute.zpow_zpow _ _).mul_zpow, ← zpow_mul, ← zpow_mul, ← hm, ← hn]

/-- **A group without involution that is not commutative and has a lattice of index two is a
Klein vertex.** -/
theorem exists_isKleinVertex (h : IsLatticeBasis E x y) (hE : E.index = 2)
    (hinv : ∀ z : G, z * z = 1 → z = 1) (hcomm : ∃ a b : G, ¬ Commute a b) :
    ∃ a t : G, IsKleinVertex E a t := by
  obtain ⟨g, hg⟩ : ∃ g, g ∉ E := by
    by_contra! hall
    obtain ⟨a, b, hab⟩ := hcomm
    exact hab (h.commute_of_mem (hall a) (hall b))
  -- a basis with the square of `g` on the first axis
  obtain ⟨v, w, k, hb, hk⟩ := h.exists_change (Subgroup.mul_self_mem_of_index_two hE g)
  have hk0 : k ≠ 0 := fun e => hg (by
    rw [hinv g (by rw [hk, e, zpow_zero])]
    exact one_mem E)
  have hcomb : ∀ m n : ℤ, v ^ m * w ^ n ∈ E := fun m n => (hb.mem_iff _).2 ⟨m, n, rfl⟩
  -- the action of `g` in this basis
  obtain ⟨p, q, hpq⟩ := (hb.mem_iff _).1 (conj_mem_of_index_two hE hb.left_mem g)
  obtain ⟨rfl, rfl⟩ : p = 1 ∧ q = 0 := by
    have e : v ^ k * w ^ (0 : ℤ) = v ^ (p * k) * w ^ (q * k) := by
      rw [zpow_zero, mul_one, zpow_mul, zpow_mul, ← (hb.commute.zpow_zpow p q).mul_zpow, ← hpq,
        conj_zpow, ← hk]
      group
    obtain ⟨e1, e2⟩ := hb.exponents_eq e
    exact ⟨mul_right_cancel₀ hk0 (e1.symm.trans (one_mul k).symm),
      (mul_eq_zero.1 e2.symm).resolve_right hk0⟩
  have hgv : g * v * g⁻¹ = v := by simpa using hpq
  obtain ⟨c, d, hcd⟩ := (hb.mem_iff _).1 (conj_mem_of_index_two hE hb.right_mem g)
  have hact : ∀ m n : ℤ, g * (v ^ m * w ^ n) * g⁻¹ = v ^ (m + c * n) * w ^ (d * n) := fun m n => by
    calc g * (v ^ m * w ^ n) * g⁻¹ = (g * v * g⁻¹) ^ m * (g * w * g⁻¹) ^ n := by
          rw [conj_zpow, conj_zpow]; group
      _ = _ := by
        rw [hgv, hcd, (hb.commute.zpow_zpow c d).mul_zpow, ← zpow_mul, ← zpow_mul, ← mul_assoc,
          ← zpow_add]
  have hd : c + c * d = 0 ∧ d * d = 1 := by
    have e : g * (g * w * g⁻¹) * g⁻¹ = v ^ (c + c * d) * w ^ (d * d) := by rw [hcd, hact]
    have e' : g * (g * w * g⁻¹) * g⁻¹ = v ^ (0 : ℤ) * w ^ (1 : ℤ) := by
      rw [zpow_zero, one_mul, zpow_one,
        show g * (g * w * g⁻¹) * g⁻¹ = g * g * w * (g * g)⁻¹ by group,
        (hb.commute_of_mem (Subgroup.mul_self_mem_of_index_two hE g) hb.right_mem).eq,
        mul_inv_cancel_right]
    exact hb.exponents_eq (e.symm.trans e')
  obtain rfl : d = -1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hd.2 with rfl | rfl
    · -- otherwise the group is commutative
      exfalso
      obtain rfl : c = 0 := by linarith [hd.1]
      obtain ⟨a, b, hab⟩ := hcomm
      have hgE : ∀ z ∈ E, Commute g z := fun z hz => by
        obtain ⟨m, n, rfl⟩ := (hb.mem_iff z).1 hz
        have e := hact m n
        rw [zero_mul, add_zero, one_mul] at e
        exact eq_mul_of_mul_inv_eq e
      have hall : ∀ z, ∃ u ∈ E, ∃ i : ℤ, z = u * g ^ i := fun z => by
        by_cases hz : z ∈ E
        · exact ⟨z, hz, 0, by simp⟩
        · exact ⟨z * g⁻¹, mul_inv_mem_of_index_two hE hg hz, 1, by simp⟩
      obtain ⟨u, hu, i, rfl⟩ := hall a
      obtain ⟨u', hu', j, rfl⟩ := hall b
      exact hab (((h.commute_of_mem hu hu').mul_right ((hgE u hu).symm.zpow_right j)).mul_left
        (((hgE u' hu').zpow_left i).mul_right (Commute.zpow_zpow_self g i j)))
    · rfl
  -- the squares outside
  have hsq : ∀ i j : ℤ, g * (v ^ j * w ^ i) * (g * (v ^ j * w ^ i)) = v ^ (2 * j + c * i + k) :=
    fun i j => by
      calc g * (v ^ j * w ^ i) * (g * (v ^ j * w ^ i))
          = g * (v ^ j * w ^ i) * g⁻¹ * (g * g * (v ^ j * w ^ i)) := by group
        _ = v ^ (j + c * i + (k + j)) * w ^ (-1 * i + i) := by
          rw [hact, hk, ← mul_assoc (v ^ k), ← zpow_add, hb.pow_mul_pow]
        _ = _ := by
          rw [neg_one_mul, neg_add_cancel, zpow_zero, mul_one]
          congr 1; ring
  have hne : ∀ i j : ℤ, 2 * j + c * i + k ≠ 0 := fun i j e => by
    have e' := hinv _ (by rw [hsq i j, e, zpow_zero])
    exact hg (eq_inv_of_mul_eq_one_left e' ▸ inv_mem (hcomb j i))
  have hkodd : k = 2 * (k / 2) + 1 := by
    rcases Int.emod_two_eq_zero_or_one k with e | e
    · exact absurd (by omega) (hne 0 (-(k / 2)))
    · omega
  have hceven : c = 2 * (c / 2) := by
    rcases Int.emod_two_eq_zero_or_one c with e | e
    · omega
    · exact absurd (by omega) (hne 1 (-((c + k) / 2)))
  set l := k / 2
  set r := c / 2
  refine ⟨v ^ (-r) * w, g * (v ^ (-l) * w ^ (0 : ℤ)), hE, ?_, fun hm => ?_, ?_⟩
  · rw [hsq, mul_zero, add_zero, show 2 * -l + k = 1 by omega]
    simpa using hb.change (a := -r) (b := 1) (c := 1) (d := 0) (by ring)
  · exact hg ((Subgroup.mul_mem_cancel_right E (hcomb (-l) 0)).1 hm)
  · calc g * (v ^ (-l) * w ^ (0 : ℤ)) * (v ^ (-r) * w) * (g * (v ^ (-l) * w ^ (0 : ℤ)))⁻¹
        = g * (v ^ (-l) * (v ^ (-r) * w ^ (1 : ℤ)) * v ^ l) * g⁻¹ := by group
      _ = g * (v ^ (-r) * w ^ (1 : ℤ)) * g⁻¹ := by
        rw [(hb.commute_of_mem (zpow_mem hb.left_mem (-l)) (hcomb (-r) 1)).eq,
          mul_assoc _ _ (v ^ l), ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
      _ = v ^ r * w ^ (-1 : ℤ) := by
        rw [hact]
        congr 2
        omega
      _ = _ := by
        rw [mul_inv_rev, ← zpow_neg, neg_neg, zpow_neg_one]
        exact ((hb.commute.zpow_left r).inv_right).eq

end LowDimensionalTopology.Fibred.IsLatticeBasis

namespace LowDimensionalTopology.MirrorGroup

variable {G ι : Type*} [Group G] {H : ι → Subgroup G}

/-- **The mirror group of one subgroup that is everything is a mirrored cusp.** -/
theorem isMirroredCusp (hu : ∀ i j : ι, i = j) (j : ι) (hH : H j = ⊤)
    (hG : ∀ g : G, g * g = 1 → g = 1) :
    Fibred.IsMirroredCusp (incl H).range (mirror H j) := by
  have hr : mirror H j ∉ (incl H).range := by
    rintro ⟨g, hg⟩
    have := congrArg (parity H) hg
    rw [parity_incl, parity_mirror] at this
    exact absurd this (by decide)
  refine ⟨Subgroup.index_eq_two_iff_exists_notMem_and'.2 ⟨_, hr, fun x => ?_⟩, hr,
    mirror_mul_self H j, ?_, ?_⟩
  · induction x using induction_left H with
    | one => exact Or.inr (one_mem _)
    | incl_mul g x ih =>
      rw [← mul_assoc, ← (commute_mirror H (hH ▸ Subgroup.mem_top g)).eq, mul_assoc]
      exact ih.imp (mul_mem ⟨g, rfl⟩) (mul_mem ⟨g, rfl⟩)
    | mirror_mul i x ih =>
      rw [hu i j, ← mul_assoc, mirror_mul_self, one_mul]
      exact ih.symm
  · rintro _ ⟨g, rfl⟩
    exact (commute_mirror H (hH ▸ Subgroup.mem_top g)).symm
  · rintro _ ⟨g, rfl⟩ e
    rw [← map_mul, ← map_one (incl H)] at e
    rw [hG g (injective_incl H e), map_one]

/-- **The mirror group of an infinite cyclic group with mirrored subgroup of index two is a
Moebius vertex.** -/
theorem exists_isMoebiusVertex (hu : ∀ i j : ι, i = j) (j : ι) (e : Multiplicative ℤ ≃* G)
    (hH : H j = Subgroup.zpowers (e (Multiplicative.ofAdd 1) * e (Multiplicative.ofAdd 1))) :
    ∃ κ : AnnulusEnd →* MirrorGroup H,
      Fibred.IsMoebiusVertex κ (incl H (e (Multiplicative.ofAdd 1))) ∧
      κ (Multiplicative.ofAdd 1, 1) =
        incl H (e (Multiplicative.ofAdd 1) * e (Multiplicative.ofAdd 1)) ∧
      κ (1, sr 0) = mirror H j := by
  set t := e (Multiplicative.ofAdd 1)
  set T := incl H t
  set a := mirror H j
  set b := T * a * T⁻¹
  have htn : ∀ g : G, ∃ n : ℤ, g = t ^ n := fun g => ⟨(e.symm g).toAdd, by
    rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd, e.apply_symm_apply]⟩
  have haT : Commute (T * T) a := by
    rw [← map_mul]
    exact commute_mirror H (hH ▸ Subgroup.mem_zpowers _)
  have ha : a * a = 1 := mirror_mul_self H j
  have hb : b * b = 1 := by
    calc b * b = T * (a * a) * T⁻¹ := by simp only [b]; group
      _ = 1 := by rw [ha, mul_one, mul_inv_cancel]
  have hbT : T * b * T⁻¹ = a := by
    calc T * b * T⁻¹ = T * T * a * (T * T)⁻¹ := by simp only [b]; group
      _ = a := by rw [haT.eq, mul_inv_cancel_right]
  have hTb : Commute (T * T) b :=
    ((Commute.refl T).mul_left (Commute.refl T) |>.mul_right haT).mul_right
      ((Commute.refl T).mul_left (Commute.refl T)).inv_right
  let π := Fibred.dihedralLift a b ha hb
  have hπ : ∀ d, Commute (T * T) (π d) := by
    rintro (i | i)
    · exact (haT.mul_right hTb).zpow_right _
    · exact haT.mul_right ((haT.mul_right hTb).zpow_right _)
  let κ : AnnulusEnd →* MirrorGroup H :=
    MonoidHom.noncommCoprod (zpowersHom _ (T * T)) π fun m d => by
      rw [zpowersHom_apply]
      exact (hπ d).zpow_left _
  have hκ : ∀ z d, κ (z, d) = (T * T) ^ z.toAdd * π d := fun z d => rfl
  have hsr : π (sr 0) = a := by
    show Fibred.dihedralLift a b ha hb (sr ((0 : ℤ) : ZMod 0)) = a
    rw [Fibred.dihedralLift_sr, zpow_zero, mul_one]
  -- conjugation by the generator
  have hπT : ∀ d, T * π d * T⁻¹ = π (pairMap (-1) d) := by
    have hab : T * (a * b) * T⁻¹ = (a * b)⁻¹ := by
      rw [mul_inv_rev, inv_eq_of_mul_eq_one_right ha, inv_eq_of_mul_eq_one_right hb]
      calc T * (a * b) * T⁻¹ = T * a * T⁻¹ * (T * b * T⁻¹) := by group
        _ = b * a := by rw [hbT]
    rintro (i | i) <;> change ℤ at i
    · show T * (a * b) ^ i * T⁻¹ = (a * b) ^ (-i)
      rw [zpow_neg, ← inv_zpow, ← hab, conj_zpow]
    · show T * (a * (a * b) ^ i) * T⁻¹ = a * (a * b) ^ (1 - i)
      rw [sub_eq_add_neg, zpow_add, zpow_one, ← inv_zpow', ← hab, conj_zpow, mul_assoc a b,
        ← mul_assoc a a, ha, one_mul]
      simp only [b]
      group
  have hconj : ∀ y, T * κ y * T⁻¹ = κ (annulusMap 1 (-1) y) := fun ⟨z, d⟩ => by
    rw [annulusMap_apply, hκ, hκ, Units.val_one, zpow_one, ← hπT]
    have hc : Commute T ((T * T) ^ z.toAdd) :=
      ((Commute.refl T).mul_right (Commute.refl T)).zpow_right _
    rw [← mul_assoc, hc.eq, mul_assoc, mul_assoc, mul_assoc]
  have hTT : T * T = κ (Multiplicative.ofAdd 1, 1) := by
    rw [hκ, toAdd_ofAdd, zpow_one, map_one, mul_one]
  have hπbase : ∀ d, toBase H (π d) = 1 := by
    have ha' : toBase H a = 1 := toBase_mirror H j
    rintro (i | i) <;> change ℤ at i
    · show toBase H (Fibred.dihedralLift a b ha hb _) = 1
      rw [Fibred.dihedralLift_r]; simp [b, ha', map_zpow]
    · show toBase H (Fibred.dihedralLift a b ha hb _) = 1
      rw [Fibred.dihedralLift_sr]; simp [b, ha', map_zpow]
  have hbase : ∀ z d, toBase H (κ (z, d)) = t ^ (2 * z.toAdd) := fun z d => by
    rw [hκ, map_mul, map_zpow, map_mul, hπbase, mul_one, toBase_incl, zpow_mul, zpow_two]
  have hpow : ∀ n : ℤ, t ^ n = e (Multiplicative.ofAdd n) := fun n => by
    rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]
  have hT : T ∉ κ.range := by
    rintro ⟨⟨z, d⟩, hz⟩
    have h1 := congrArg (toBase H) hz
    rw [hbase, toBase_incl, hpow] at h1
    have h2 : 2 * z.toAdd = 1 := Multiplicative.ofAdd.injective (e.injective h1)
    omega
  refine ⟨κ, ⟨?_, ?_, hT, hTT, hconj⟩, by rw [← hTT, map_mul], ?_⟩
  · -- injective: the mirror and its conjugate generate an infinite dihedral group
    let ψ : MirrorGroup H →* DihedralGroup 0 :=
      lift ((zpowersHom _ (sr 1)).comp e.symm.toMonoidHom) (fun _ => sr 0) (fun _ => sr_mul_self 0)
        fun i g hg => by
          rw [hu i j, hH, Subgroup.mem_zpowers_iff] at hg
          obtain ⟨n, rfl⟩ := hg
          rw [map_zpow, map_mul]
          simp [t]
    have hψT : ψ T = sr 1 := by simp [ψ, T, t]
    have hψa : ψ a = sr 0 := lift_mirror _ _ _ _ j
    have hψ : ∀ d, ψ (π d) = match d with
        | r i => r (2 * i)
        | sr i => sr (2 * i) := by
      have hψab : ψ (a * b) = r 2 := by
        simp only [b, map_mul, map_inv, hψT, hψa, inv_sr, sr_mul_sr, r_mul_sr]
        norm_num
      rintro (i | i)
      · show ψ ((a * b) ^ (show ℤ from i)) = _
        rw [map_zpow, hψab, r_zpow]
        rfl
      · show ψ (a * (a * b) ^ (show ℤ from i)) = _
        rw [map_mul, map_zpow, hψab, hψa, r_zpow, sr_mul_r, zero_add]
        rfl
    refine (injective_iff_map_eq_one _).2 fun ⟨z, d⟩ hzd => ?_
    have h1 := congrArg (toBase H) hzd
    rw [hbase, map_one, hpow, ← map_one e] at h1
    have h2 : 2 * z.toAdd = 0 := Multiplicative.ofAdd.injective (e.injective h1)
    obtain rfl : z = 1 := Multiplicative.toAdd.injective (show z.toAdd = 0 by omega)
    rw [hκ, toAdd_one, zpow_zero, one_mul] at hzd
    have h3 := (hψ d).symm.trans ((congrArg ψ hzd).trans ψ.map_one)
    rcases d with i | i
    · have h4 : 2 * i = (0 : ZMod 0) := r.inj h3
      rw [show i = 0 from ((mul_eq_zero (M₀ := ℤ)).1 h4).resolve_left two_ne_zero]
      rfl
    · cases h3
  · refine Subgroup.index_eq_two_iff_exists_notMem_and'.2 ⟨T, hT, fun x => ?_⟩
    have hnorm : ∀ n : ℤ, ∀ y ∈ κ.range, incl H (t ^ n) * y ∈ κ.range ∨
        T * (incl H (t ^ n) * y) ∈ κ.range := fun n y hy => by
      rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · left
        rw [zpow_add, ← Commute.mul_zpow (Commute.refl t), map_zpow, map_mul, hTT]
        exact mul_mem (zpow_mem (MonoidHom.mem_range.2 ⟨_, rfl⟩) _) hy
      · right
        have e : T * incl H (t ^ (2 * m + 1)) = (T * T) ^ (m + 1) := by
          rw [map_zpow, ← zpow_one_add, ← zpow_two, ← zpow_mul]
          congr 1
          ring
        rw [← mul_assoc, e, hTT]
        exact mul_mem (zpow_mem (MonoidHom.mem_range.2 ⟨_, rfl⟩) _) hy
    induction x using induction_left H with
    | one => exact Or.inr (one_mem _)
    | incl_mul g x ih =>
      obtain ⟨n, rfl⟩ := htn g
      rcases ih with hx | hx
      · have e : incl H (t ^ n) * x = incl H (t ^ (n - 1)) * (T * x) := by
          rw [← mul_assoc, ← map_mul, zpow_sub_one, inv_mul_cancel_right]
        rw [e]
        exact (hnorm (n - 1) _ hx).symm
      · exact (hnorm n x hx).symm
    | mirror_mul i x ih =>
      rw [hu i j]
      have hmem : a ∈ κ.range := ⟨(1, sr 0), by rw [hκ, toAdd_one, zpow_zero, one_mul, hsr]⟩
      have hmem' : T * a * T⁻¹ ∈ κ.range := by
        obtain ⟨y, hy⟩ := hmem
        exact ⟨_, (hconj y).symm.trans (by rw [hy])⟩
      refine ih.imp (fun hx => ?_) (mul_mem hmem)
      rw [show T * (a * x) = T * a * T⁻¹ * (T * x) by group]
      exact mul_mem hmem' hx
  · rw [hκ, toAdd_one, zpow_zero, one_mul, hsr]

/-- Powers of the products of a reflection with two others do not commute. -/
theorem not_commute_pow {s s₁ s₂ : Letter H} (h₁ : s ≠ s₁) (h₂ : s ≠ s₂) (h₁₂ : s₁ ≠ s₂) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) :
    ¬ Commute ((reflection H s * reflection H s₁) ^ m)
      ((reflection H s * reflection H s₂) ^ n) := by
  intro hc
  let w : Letter H → ℕ → List (Letter H) := fun u k => (List.replicate k [s, u]).flatten
  have hval : ∀ u k, wordVal H (w u k) = (reflection H s * reflection H u) ^ k := fun u k => by
    induction k with
    | zero => simp [w]
    | succ k ih =>
      simp only [w, List.replicate_succ, List.flatten_cons, wordVal_append, pow_succ'] at ih ⊢
      rw [ih]
      simp
  -- both products are reduced words that begin with the same letter and differ at the second
  have hred : ∀ u v, s ≠ u → s ≠ v → ∀ p q, IsReducedWord (w u p ++ w v q) := by
    intro u v hu hv p q
    induction p with
    | zero =>
      induction q with
      | zero => exact List.isChain_nil
      | succ q ih =>
        cases q with
        | zero => simpa [w, IsReducedWord, List.isChain_cons_cons] using hv
        | succ q =>
          simp only [w, IsReducedWord, List.replicate_succ, List.flatten_cons, List.cons_append,
            List.nil_append, List.replicate_zero, List.flatten_nil] at ih ⊢
          exact List.isChain_cons_cons.2 ⟨hv, List.isChain_cons_cons.2 ⟨hv.symm, ih⟩⟩
    | succ p ih =>
      simp only [w, IsReducedWord, List.replicate_succ, List.flatten_cons, List.cons_append,
        List.nil_append] at ih ⊢
      cases p with
      | zero =>
        cases q with
        | zero => simpa [List.isChain_cons_cons] using hu
        | succ q =>
          simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append,
            List.replicate_zero, List.flatten_nil] at ih ⊢
          exact List.isChain_cons_cons.2 ⟨hu, List.isChain_cons_cons.2 ⟨hu.symm, ih⟩⟩
      | succ p =>
        simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append]
          at ih ⊢
        exact List.isChain_cons_cons.2 ⟨hu, List.isChain_cons_cons.2 ⟨hu.symm, ih⟩⟩
  have e : wordVal H (w s₁ m ++ w s₂ n) = wordVal H (w s₂ n ++ w s₁ m) := by
    simp only [wordVal_append, hval]
    exact hc
  have e' := congrArg word (congrArg (· * incl H 1) e)
  simp only [word_wordVal_mul_incl (hred _ _ h₁ h₂ m n),
    word_wordVal_mul_incl (hred _ _ h₂ h₁ n m)] at e'
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp [w, List.replicate_succ, h₁₂] at e'

end LowDimensionalTopology.MirrorGroup
