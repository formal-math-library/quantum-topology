/-
Isometries of hyperbolic lattices lie in every group with transvections and plane isometries.
-/
import Canon.Lemmas.SimplyConnectedFour.Isometry.Orbit
import Canon.Lemmas.SimplyConnectedFour.Isometry.System
import Mathlib.Data.Fintype.Card

/-!
# Isometries of sums of hyperbolic planes

Let a group contain the transvections along every vector of a hyperbolic pair and the isometries
fixing the orthogonal of one pair.  An isometry fixing the orthogonal of a system of pairs is
corrected pair by pair, so it lies in the group; so does one fixing the orthogonal of a system
and a vector of square `±1`, if the group also has the reflections in such vectors.

## Main definitions

* `IntegralForm.IsWallGroup`: the hypotheses on the group.
* `IntegralForm.HasReflections`: the reflections in non-characteristic vectors of square `ε`.

## Main results

* `IntegralForm.IsWallGroup.mem_of_hull`: isometries of a hyperbolic summand.
* `IntegralForm.IsWallGroup.mem_of_hull_sup`: with a further vector of square `±1`.
-/

namespace IntegralForm

variable {V : Type*} [AddCommGroup V]

/-- A group of isometries with all transvections and all isometries of single planes. -/
structure IsWallGroup (B : LinearMap.BilinForm ℤ V) (G : Subgroup (V ≃ₗ[ℤ] V)) : Prop where
  le : G ≤ isometries B
  trans : ∀ {u w : V}, IsPair B u w → HasTransvections B G ⊤ u
  plane : ∀ {u w : V}, IsPair B u w → ∀ g ∈ isometries B,
    (∀ z, B z u = 0 → B z w = 0 → g z = z) → g ∈ G

/-- The group contains the reflections in the vectors of square `ε` which pair to one with a
vector of even square. -/
def HasReflections (B : LinearMap.BilinForm ℤ V) (G : Subgroup (V ≃ₗ[ℤ] V)) (ε : ℤ) : Prop :=
  ∀ v, B v v = ε → (∃ w, Even (B w w) ∧ B v w = 1) → ∀ g ∈ isometries B,
    (∀ z, B z v = 0 → g z = z) → g ∈ G

variable {B : LinearMap.BilinForm ℤ V} {G : Subgroup (V ≃ₗ[ℤ] V)} {L : Submodule ℤ V}

/-- Two pairs of a system are two planes with their transvections. -/
theorem IsWallGroup.twoPlanes (hW : IsWallGroup B G) (hB : B.IsSymm) {ι : Type*} {a b : ι → V}
    (h : IsSystem B L a b) {i j : ι} (hij : i ≠ j) : TwoPlanes B G L (a i) (b i) (a j) (b j) :=
  have tr : ∀ i, HasTransvections B G L (a i) ∧ HasTransvections B G L (b i) := fun i =>
    ⟨(hW.trans (h.pair i)).mono le_top, (hW.trans ((h.pair i).symm hB)).mono le_top⟩
  ⟨h.pair i, h.pair j, (h.orth i j hij).1, (h.orth i j hij).2.1, (h.orth i j hij).2.2.1,
    (h.orth i j hij).2.2.2, h.mem i, h.mem j, tr i, tr j⟩

/-- An isometry of a submodule spanned by pairs lies in the group. -/
private theorem mem_of_system (hW : IsWallGroup B G) (hB : B.IsSymm)
    (hU : Function.Bijective fun x => B x) (n : ℕ) :
    ∀ {L : Submodule ℤ V} {a b : Fin n → V}, IsUnimodularSub B L → IsSystem B L a b →
      (∀ x ∈ L, x ∈ perp B (Set.range a ∪ Set.range b) → x = 0) →
      ∀ h ∈ isometries B, Fixes B L h → h ∈ G := by
  induction n with
  | zero =>
    intro L a b _ _ hL h _ hfix
    suffices h = 1 by rw [this]; exact G.one_mem
    refine LinearEquiv.ext fun z => hfix.1 z fun y hy => ?_
    rw [hL y hy (mem_perp_system.2 fun i => i.elim0)]
    simp
  | succ n ih =>
    intro L a b hLu hs hL h hh hfix
    rcases n with - | n
    · refine hW.plane (hs.pair 0) h hh fun z hza hzb => hfix.1 z fun y hy => ?_
      have hy' := hL _ (L.sub_mem hy (alongSystem_mem hs.mem y)) (hs.sub_alongSystem_mem hB y)
      rw [sub_eq_zero] at hy'
      rw [hy', alongSystem_apply]
      simp [hza, hzb]
    · have T := hW.twoPlanes hB hs (i := 0) (j := 1) (by simp)
      obtain ⟨g, hg, hgL, hgu, hgw⟩ := T.exists_map_pair hB hW.le (hfix.apply_mem (hs.mem 0).1)
        (hfix.apply_mem (hs.mem 0).2) ((hs.pair 0).map hh)
      suffices g * h ∈ G by simpa using G.mul_mem (G.inv_mem hg) this
      have hi : g * h ∈ isometries B := (isometries B).mul_mem (hW.le hg) hh
      refine ih (a := a ∘ Fin.succ) (b := b ∘ Fin.succ)
        (hLu.inf_perp_pair hB (hs.pair 0) (hs.mem 0).1 (hs.mem 0).2)
        ⟨fun i => hs.pair i.succ, fun i => ?_,
          fun i j hij => hs.orth _ _ (fun e => hij (Fin.succ_inj.1 e))⟩
        (fun x hx hxp => hL x hx.1 (mem_perp_system.2 fun i => ?_)) _ hi
        (hLu.fixes_inf_pair hB hU hi (hgL.mul hfix) (hs.pair 0) (hs.mem 0).1 (hs.mem 0).2 hgu hgw)
      · have o := hs.orth i.succ 0 (Fin.succ_ne_zero i)
        exact ⟨⟨(hs.mem _).1, by rintro z (rfl | rfl); exacts [o.1, o.2.1]⟩,
          ⟨(hs.mem _).2, by rintro z (rfl | rfl); exacts [o.2.2.1, o.2.2.2]⟩⟩
      · cases i using Fin.cases with
        | zero => exact ⟨hx.2 _ (Or.inl rfl), hx.2 _ (Or.inr rfl)⟩
        | succ i => exact mem_perp_system.1 hxp i

variable {ι : Type*} [Fintype ι] {a b : ι → V}

/-- **An isometry of a sum of hyperbolic planes** lies in the group. -/
theorem IsWallGroup.mem_of_hull (hW : IsWallGroup B G) (hB : B.IsSymm)
    (hU : Function.Bijective fun x => B x) (hs : IsSystem B L a b) {h : V ≃ₗ[ℤ] V}
    (hh : h ∈ isometries B) (hfix : Fixes B (hull B a b) h) : h ∈ G := by
  let e := (Fintype.equivFin ι).symm
  refine mem_of_system hW hB hU _ (a := a ∘ e) (b := b ∘ e) (hs.isUnimodularSub_hull hB hU)
    ((⟨hs.pair, fun i => IsSystem.mem_hull hB i, hs.orth⟩ : IsSystem B _ a b).comp e.injective)
    (fun x hx hxp => hs.eq_zero_of_mem_hull hB hU hx (mem_perp_system.2 fun i => ?_)) h hh hfix
  have h' := mem_perp_system.1 hxp (e.symm i)
  simpa using h'

/-- **An isometry of a sum of planes and a vector of square `±1`** lies in the group. -/
theorem IsWallGroup.mem_of_hull_sup (hW : IsWallGroup B G) (hB : B.IsSymm)
    (hU : Function.Bijective fun x => B x) (hs : IsSystem B L a b) (hcard : 2 ≤ Fintype.card ι)
    {c : V} {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (hcc : B c c = ε)
    (hc : c ∈ perp B (hull B a b : Set V)) (href : HasReflections B G ε)
    (hwit : ∃ w, Even (B w w) ∧ B c w = 1) {h : V ≃ₗ[ℤ] V} (hh : h ∈ isometries B)
    (hfix : Fixes B (hull B a b ⊔ Submodule.span ℤ {c}) h) : h ∈ G := by
  classical
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> rfl
  set K := hull B a b ⊔ Submodule.span ℤ {c}
  have hle : hull B a b ≤ K := le_sup_left
  have hcK : c ∈ K := Submodule.mem_sup_right (Submodule.mem_span_singleton_self c)
  have hsK : IsSystem B K a b :=
    ⟨hs.pair, fun i => ⟨hle (IsSystem.mem_hull hB i).1, hle (IsSystem.mem_hull hB i).2⟩, hs.orth⟩
  have hKu : IsUnimodularSub B K := (hs.isUnimodularSub_hull hB hU).sup_unit hB hεε hcc hc
  have hdec : ∀ x ∈ K, ∃ l ∈ hull B a b, ∃ t : ℤ, l + t • c = x := fun x hx => by
    obtain ⟨l, hl, y, hy, hxy⟩ := Submodule.mem_sup.1 hx
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hy
    exact ⟨l, hl, t, hxy⟩
  -- `c` pairs evenly with the even vectors
  have hdivc : ∀ x ∈ K, Even (B x x) → (2 : ℤ) ∣ B c x := fun x hx hev => by
    obtain ⟨l, hl, t, rfl⟩ := hdec x hx
    obtain ⟨k, hk⟩ := hs.even_sq hB hU hl
    obtain ⟨m, hm⟩ := hev
    simp [hcc, hc l hl, hB.eq l c, hk] at hm ⊢
    have ht : Even (t * t * ε) := ⟨m - k, by linarith⟩
    refine (Int.even_mul.1 ht).elim (fun h2 => ?_) fun h2 => ?_
    · exact ((Int.even_mul.1 h2).elim id id).two_dvd.mul_right _
    · rcases hε with rfl | rfl <;> simp at h2
  obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card hcard
  have T := hW.twoPlanes hB hsK hij
  have hsplit : ∀ r ∈ K, B r (a i) = 0 → B r (b i) = 0 →
      (∀ x ∈ K, B x (a i) = 0 → B x (b i) = 0 → Even (B x x) → (2 : ℤ) ∣ B r x) →
      ∃ (y : V) (t : ℤ), y ∈ K ∧ B y (a i) = 0 ∧ B y (b i) = 0 ∧ Even (B y y) ∧
        r = t • c + (2 : ℤ) • y := by
    intro r hr hra hrb hdiv
    obtain ⟨l, hl, t, rfl⟩ := hdec r hr
    have hca : ∀ k, B c (a k) = 0 ∧ B c (b k) = 0 := fun k =>
      ⟨hc _ (IsSystem.mem_hull hB k).1, hc _ (IsSystem.mem_hull hB k).2⟩
    simp [(hca i).1, (hca i).2] at hra hrb
    have hev : ∀ k, ∃ p q : ℤ, B l (b k) = 2 * p ∧ B l (a k) = 2 * q := fun k => by
      rcases eq_or_ne k i with rfl | hki
      · exact ⟨0, 0, by simp [hrb], by simp [hra]⟩
      obtain ⟨p, hp⟩ := hdiv (b k) (hsK.mem k).2 (hsK.orth k i hki).2.2.1
        (hsK.orth k i hki).2.2.2 (by simp [(hs.pair k).right])
      obtain ⟨q, hq⟩ := hdiv (a k) (hsK.mem k).1 (hsK.orth k i hki).1 (hsK.orth k i hki).2.1
        (by simp [(hs.pair k).left])
      exact ⟨p, q, by simpa [(hca k).2] using hp, by simpa [(hca k).1] using hq⟩
    choose p q hp hq using hev
    set y := ∑ k, (p k • a k + q k • b k)
    have hyh : y ∈ hull B a b := Submodule.sum_mem _ fun k _ => Submodule.add_mem _
      (Submodule.smul_mem _ _ (IsSystem.mem_hull hB k).1)
      (Submodule.smul_mem _ _ (IsSystem.mem_hull hB k).2)
    have hly : l = (2 : ℤ) • y := by
      conv_lhs => rw [hs.eq_alongSystem hB hU hl, alongSystem_apply]
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [hp, hq, smul_add, smul_smul, smul_smul]
    refine ⟨y, t, hle hyh, ?_, ?_, hs.even_sq hB hU hyh, ?_⟩
    · simpa [hly] using hra
    · simpa [hly] using hrb
    · rw [hly, add_comm]
  obtain ⟨g, hg, hgK, hor⟩ : ∃ g ∈ G, Fixes B K g ∧ (g (h c) = c ∨ g (h c) = -c) := by
    have hor := T.reach_characteristic hB hW.le hcK hε hcc (hc _ (IsSystem.mem_hull hB i).1)
      (hc _ (IsSystem.mem_hull hB i).2) hsplit (hfix.apply_mem hcK) ((hh c c).trans hcc)
      (fun x hx hev => by
        have h' := hdivc (h.symm x) (hfix.inv.apply_mem hx)
          (by rwa [← hh, h.apply_symm_apply])
        rwa [← hh, h.apply_symm_apply] at h')
      ⟨h ((2 * ε) • c), hfix.apply_mem (K.smul_mem _ hcK), by
        rw [hh]; exact ⟨2 * ε, by simp [hcc]; linear_combination (4 * ε) * hεε⟩,
        by rw [hh]; simp [hcc]; linear_combination 2 * hεε⟩
    rcases hor with ⟨g, hg, hgK, he⟩ | ⟨g, hg, hgK, he⟩
    exacts [⟨g, hg, hgK, Or.inl he⟩, ⟨g, hg, hgK, Or.inr he⟩]
  -- after correcting `c` only planes are left
  have key : ∀ k ∈ isometries B, Fixes B K k → k c = c → k ∈ G := fun k hk hkK hkc => by
    refine hW.mem_of_hull hB hU hs hk
      ((hs.isUnimodularSub_hull hB hU).fixes_of hB hU hk fun z hz => ?_)
    have h' := hkK.1 (z - (ε * B z c) • c) fun x hx => by
      obtain ⟨l, hl, t, rfl⟩ := hdec x hx
      simp [hz l hl, hc l hl, hcc, mul_left_comm]
      linear_combination -(t * B z c) * hεε
    rwa [map_sub, map_zsmul, hkc, sub_left_inj] at h'
  suffices g * h ∈ G by simpa using G.mul_mem (G.inv_mem hg) this
  have hi : g * h ∈ isometries B := (isometries B).mul_mem (hW.le hg) hh
  rcases hor with hgc | hgc
  · exact key _ hi (hgK.mul hfix) hgc
  -- the reflection in `c`
  let r : V →ₗ[ℤ] V := LinearMap.id - (2 * ε) • (B.flip c).smulRight c
  have hr : ∀ y, r y = y - (2 * ε * B y c) • c := fun y => by simp [r, mul_smul]; module
  have hrr : ∀ y, r (r y) = y := fun y => by
    rw [hr, hr]
    simp [hcc]
    rw [show 2 * ε * (B y c - 2 * ε * B y c * ε) = -(2 * ε * B y c) by
      linear_combination (-4 * ε * B y c) * hεε]
    simp
  let R : V ≃ₗ[ℤ] V := LinearEquiv.ofLinearMap r r (LinearMap.ext hrr) (LinearMap.ext hrr)
  have hR : R ∈ isometries B := fun x y => by
    show B (r x) (r y) = B x y
    simp [hr, hcc, hB.eq c y]
    linear_combination (4 * ε * (B x c * B y c)) * hεε
  have hRK : Fixes B K R := ⟨fun z hz => by
    show r z = z
    simp [hr, hz c hcK], fun y => by
    show r y - y ∈ K
    rw [hr, sub_sub_cancel_left]
    exact K.neg_mem (K.smul_mem _ hcK)⟩
  have hRG : R ∈ G := href c hcc hwit R hR fun z hz => by
    show r z = z
    simp [hr, hz]
  suffices R * (g * h) ∈ G by simpa using G.mul_mem (G.inv_mem hRG) this
  refine key _ ((isometries B).mul_mem hR hi) (hRK.mul (hgK.mul hfix)) ?_
  show r (g (h c)) = c
  rw [hgc, map_neg, hr, hcc]
  rw [show 2 * ε * ε = 2 by linear_combination 2 * hεε]
  module

end IntegralForm
