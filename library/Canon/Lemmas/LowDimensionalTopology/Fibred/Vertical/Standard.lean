/-
The fibre, torsion, the ends and two squares at a vertical vertex.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.Vertical.Basic
import Canon.Lemmas.LowDimensionalTopology.Fibred.Vertical.Shape
import Canon.Lemmas.LowDimensionalTopology.Mirror.Rigidity
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Squares

/-!
# Standard facts at vertical vertices

The fibre is kept or inverted and has infinite order, the even part has no torsion and the ends
are injective with even translations and odd reflections.  Two squares of even elements do not
commute when the base is large or when a chain shows three different reflections.

## Main results

* `LowDimensionalTopology.Fibred.conj_vIncl_fibre`, `LowDimensionalTopology.Fibred.eq_one_of_isOfFinOrder_even`.
* `LowDimensionalTopology.Fibred.parity_verticalTorusEnd`, `LowDimensionalTopology.Fibred.injective_verticalAnnulusEnd`.
* `LowDimensionalTopology.Fibred.IsVerticalShape.periph_period`: the circle of a chain has no short period.
* `LowDimensionalTopology.Fibred.IsVerticalShape.exists_not_commute_sq`.
* `LowDimensionalTopology.Fibred.exists_not_commute_sq_of_isLarge`,
  `LowDimensionalTopology.Fibred.exists_not_commute_sq_of_chain`.
-/

open NormalSurfaces.SeifertClass LowDimensionalTopology.SeifertBordered LowDimensionalTopology.GraphSystems
open DihedralGroup

namespace LowDimensionalTopology.MirrorGroup

variable {G ι : Type*} [Group G] {H : ι → Subgroup G}

/-- A product of two different reflections has infinite order. -/
theorem reflection_mul_zpow_eq_one {s t : Letter H} (hst : s ≠ t) {k : ℤ}
    (h : (reflection H s * reflection H t) ^ k = 1) : k = 0 := by
  suffices hn : ∀ n : ℕ, (reflection H s * reflection H t) ^ n = 1 → n = 0 by
    rcases Int.natAbs_eq k with hk | hk
    · rw [hk, zpow_natCast] at h
      have := hn _ h
      omega
    · rw [hk, zpow_neg, inv_eq_one, zpow_natCast] at h
      have := hn _ h
      omega
  intro n hn
  have hl : IsReducedWord [s, t] := List.isChain_pair.2 hst
  have h1 := word_wordVal_mul_incl (isReducedWord_flatten_replicate hl (by simpa using hst.symm) n)
    (1 : G)
  rw [wordVal_flatten_replicate, wordVal_cons, wordVal_cons, wordVal_nil, mul_one, hn, map_one,
    one_mul, ← map_one (incl H), word_incl] at h1
  cases n with
  | zero => rfl
  | succ n => simp [List.replicate_succ] at h1

/-- Two squares of products of reflections do not commute when three reflections differ. -/
theorem not_commute_sq_of_reflections {s t u : Letter H} (hst : s ≠ t) (htu : t ≠ u) (hsu : s ≠ u) :
    ¬ Commute (reflection H s * reflection H t * (reflection H s * reflection H t))
      (reflection H t * reflection H u * (reflection H t * reflection H u)) := fun h => by
  have hl : IsReducedWord [s, t, s, u, t, u] := by
    simp [IsReducedWord, hst, hst.symm, htu, htu.symm, hsu]
  have hl' : IsReducedWord [t, u, t, u, s, t, s, t] := by
    simp [IsReducedWord, hst, hst.symm, htu, htu.symm, hsu.symm]
  have e1 : wordVal H [s, t, s, u, t, u] =
      reflection H s * reflection H t * (reflection H s * reflection H t) *
        (reflection H t * reflection H u * (reflection H t * reflection H u)) := by
    simp only [wordVal_cons, wordVal_nil, mul_one]
    simp only [mul_assoc]
    rw [← mul_assoc (reflection H t) (reflection H t), reflection_mul_self, one_mul]
  have e2 : wordVal H [t, u, t, u, s, t, s, t] =
      reflection H t * reflection H u * (reflection H t * reflection H u) *
        (reflection H s * reflection H t * (reflection H s * reflection H t)) := by
    simp only [wordVal_cons, wordVal_nil, mul_one, mul_assoc]
  have h1 := word_wordVal_mul_incl hl (1 : G)
  have h2 := word_wordVal_mul_incl hl' (1 : G)
  rw [e1, h.eq, ← e2, h2] at h1
  simp at h1

end LowDimensionalTopology.MirrorGroup

namespace LowDimensionalTopology.Fibred

open MirrorGroup (Letter reflection)

variable {ε : Bool} {g r n : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ} {full : Fin n → Bool}
  {len : Fin n → ℕ}

/-- **The fibre is kept or inverted** by the orientation character of the base. -/
theorem conj_vIncl_fibre (x : VerticalGroup ε g α β full len) :
    x * vIncl fibre * x⁻¹ =
      vIncl fibre ^ ((sign (MirrorGroup.toBase _ x) : ℤˣ) : ℤ) := by
  induction x using MirrorGroup.induction_left with
  | one => simp
  | incl_mul b y ih =>
    rw [show vIncl b * y * vIncl fibre * (vIncl b * y)⁻¹ =
        vIncl b * (y * vIncl fibre * y⁻¹) * (vIncl b)⁻¹ by group, ih, ← conj_zpow,
      show (vIncl b : VerticalGroup ε g α β full len) * vIncl fibre * (vIncl b)⁻¹ =
        vIncl (b * fibre * b⁻¹) by simp only [map_mul, map_inv],
      conj_fibre_bordered, map_zpow, ← zpow_mul]
    simp
  | mirror_mul p y ih =>
    have hc : vMirror p * vIncl fibre * (vMirror p : VerticalGroup ε g α β full len)⁻¹ =
        vIncl fibre := by
      rw [← (MirrorGroup.commute_mirror _ (fibre_mem_reflectionSubgroup p)).eq,
          mul_inv_cancel_right]
    rw [show vMirror p * y * vIncl fibre * (vMirror p * y)⁻¹ =
        vMirror p * (y * vIncl fibre * y⁻¹) * (vMirror p)⁻¹ by group, ih, ← conj_zpow, hc]
    simp

/-- The fibre is kept or inverted. -/
theorem conj_vIncl_fibre_eq (x : VerticalGroup ε g α β full len) :
    x * vIncl fibre * x⁻¹ = vIncl fibre ∨ x * vIncl fibre * x⁻¹ = (vIncl fibre)⁻¹ := by
  rw [conj_vIncl_fibre]
  rcases Int.units_eq_one_or (sign (MirrorGroup.toBase _ x)) with h | h <;> simp [h]

/-- The fibre of a vertical vertex has infinite order. -/
theorem vIncl_fibre_zpow_eq_one (hn : 0 < n) (hα : ∀ i, α i ≠ 0) {k : ℤ}
    (h : (vIncl fibre : VerticalGroup ε g α β full len) ^ k = 1) : k = 0 := by
  rw [← map_zpow, ← map_one (vIncl (ε := ε) (g := g) (α := α) (β := β) (full := full)
    (len := len))] at h
  exact fibre_zpow_eq_one hα hn (MirrorGroup.injective_incl _ h)

/-- **The even part of a vertical vertex has no torsion.** -/
theorem eq_one_of_isOfFinOrder_even (hn : 0 < n) (hα : ∀ i, α i ≠ 0)
    (hco : ∀ i, IsCoprime (α i : ℤ) (β i)) {x : VerticalGroup ε g α β full len}
    (hev : MirrorGroup.parity _ x = 1) (hx : IsOfFinOrder x) : x = 1 :=
  MirrorGroup.eq_one_of_isOfFinOrder_of_parity
    (fun _ => eq_one_of_isOfFinOrder hn hα hco) hx hev

/-- The translations of a torus end are even. -/
theorem parity_verticalTorusEnd (j : Fin n) (v : TorusEnd) :
    MirrorGroup.parity _ (verticalTorusEnd j v : VerticalGroup ε g α β full len) = 1 :=
  MirrorGroup.parity_incl _ _

/-- The reflections of a chain are named by letters. -/
theorem chainRefl_eq_reflection {j : Fin n} (h : 0 < len j) (i : ℤ) :
    (chainRefl h i : VerticalGroup ε g α β full len) =
      reflection (reflectionSubgroup ε g α β full len) ⟨⟨j, chainIndex h i⟩,
        QuotientGroup.mk (periph j ^ (i / (len j : ℤ)))⟩ := by
  rw [MirrorGroup.reflection_mk]
  rfl

/-- A chain repeats only where a power of its circle lies over the fibre. -/
theorem exists_of_chainRefl_eq {j : Fin n} (h : 0 < len j) (hf : full j = false) {i l : ℤ}
    (e : (chainRefl h i : VerticalGroup ε g α β full len) = chainRefl h l) :
    ∃ d : ℤ, l - i = d * len j ∧
      (periph j : BorderedGroup ε g n α β) ^ d ∈ Subgroup.zpowers fibre := by
  have hP : ∀ k : ℤ, (chainRefl h k : VerticalGroup ε g α β full len) =
      vIncl (periph j ^ (k / (len j : ℤ))) * vMirror ⟨j, chainIndex h k⟩ *
        (vIncl (periph j ^ (k / (len j : ℤ))))⁻¹ := fun _ => rfl
  set a := i / (len j : ℤ) with ha
  set b := l / (len j : ℤ) with hb
  have hx := MirrorGroup.eq_and_mem_of_conj_mirror (H := reflectionSubgroup ε g α β full len)
    (x := (vIncl (periph j ^ b))⁻¹ * vIncl (periph j ^ a)) (j := ⟨j, chainIndex h i⟩)
    (k := ⟨j, chainIndex h l⟩) (by
      calc _ = (vIncl (periph j ^ b))⁻¹ * chainRefl h i * vIncl (periph j ^ b) := by
            rw [hP i, ← ha]; group
        _ = _ := by rw [e, hP l, ← hb]; group)
  obtain ⟨h1, h2⟩ := hx
  have hmod : i % (len j : ℤ) = l % (len j : ℤ) := by
    have hi := congrArg (fun p : Σ j, Fin (len j) => ((p.2 : ℕ) : ℤ)) h1
    simp only [chainIndex] at hi
    rwa [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))] at hi
  refine ⟨b - a, ?_, ?_⟩
  · have e1 := Int.emod_add_mul_ediv i (len j : ℤ)
    have e2 := Int.emod_add_mul_ediv l (len j : ℤ)
    rw [← ha] at e1
    rw [← hb] at e2
    linear_combination -hmod - e2 + e1
  · rw [map_mul, map_inv, MirrorGroup.toBase_incl, MirrorGroup.toBase_incl,
      reflectionSubgroup, hf, if_neg (by simp), ← zpow_neg, ← zpow_add] at h2
    rw [show b - a = -(-b + a) by ring, zpow_neg]
    exact inv_mem h2

/-- Nearby reflections of a chain differ when its circle has no short period. -/
theorem chainRefl_ne {j : Fin n} (h : 0 < len j) (hf : full j = false)
    (hper : ∀ d : ℤ, (periph j : BorderedGroup ε g n α β) ^ d ∈ Subgroup.zpowers fibre →
      d = 0 ∨ 3 ≤ |d| * len j) {i l : ℤ} (hil : i ≠ l) (hnear : |l - i| ≤ 2) :
    (chainRefl h i : VerticalGroup ε g α β full len) ≠ chainRefl h l := fun e => by
  obtain ⟨d, hd, hmem⟩ := exists_of_chainRefl_eq h hf e
  rcases hper d hmem with rfl | h3
  · exact hil (by linear_combination -hd)
  · rw [hd, abs_mul, Nat.abs_cast] at hnear
    omega

variable {j : Fin n} (h : 0 < len j) (i : ℤ)

/-- **A chain end is injective.** -/
theorem injective_verticalAnnulusEnd (hα : ∀ i, α i ≠ 0) (hf : full j = false)
    (hper : ∀ d : ℤ, (periph j : BorderedGroup ε g n α β) ^ d ∈ Subgroup.zpowers fibre →
      d = 0 ∨ 3 ≤ |d| * len j) :
    Function.Injective (verticalAnnulusEnd h i : AnnulusEnd →* VerticalGroup ε g α β full len) := by
  refine (injective_iff_map_eq_one _).2 fun ⟨t, y⟩ hy => ?_
  rw [show ((t, y) : AnnulusEnd) = (t, 1) * (1, y) by simp, _root_.map_mul,
    verticalAnnulusEnd_central] at hy
  have hne := chainRefl_ne h hf hper (i := i) (l := i + 1) (by omega) (by simp)
  have hrot : ∀ k : ℤ, (verticalAnnulusEnd h i (1, DihedralGroup.r (Int.cast k : ZMod 0)) :
      VerticalGroup ε g α β full len) = (chainRefl h i * chainRefl h (i + 1)) ^ k := fun k => by
    rw [show ((1, DihedralGroup.r (Int.cast k : ZMod 0)) : AnnulusEnd) =
        ((1, sr 0) * (1, sr 1)) ^ k by simp, map_zpow,
      _root_.map_mul, verticalAnnulusEnd_sr_zero, verticalAnnulusEnd_sr_one]
  have hbase : ∀ k : ℤ, MirrorGroup.toBase _
      ((chainRefl h k : VerticalGroup ε g α β full len)) = 1 := fun k => by
    simp [chainRefl]
  rcases y with k | k
  · obtain ⟨k, rfl⟩ := ZMod.intCast_surjective k
    rw [hrot] at hy
    have h1 := congrArg (MirrorGroup.toBase _) hy
    rw [_root_.map_mul, map_zpow, map_zpow, _root_.map_mul, hbase, hbase, mul_one,
        one_zpow, mul_one,
      MirrorGroup.toBase_incl, map_one] at h1
    have ht : t.toAdd = 0 := fibre_zpow_eq_one hα j.pos h1
    rw [ht, zpow_zero, one_mul, chainRefl_eq_reflection, chainRefl_eq_reflection] at hy
    have hk := MirrorGroup.reflection_mul_zpow_eq_one (fun e => hne (by
      rw [chainRefl_eq_reflection, chainRefl_eq_reflection, e])) hy
    have ht' : t = 1 := Multiplicative.toAdd.injective (by rw [ht, toAdd_one])
    rw [hk, ht', Int.cast_zero, r_zero, Prod.mk_one_one]
  · exfalso
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective k
    rw [show ((1, sr (Int.cast k : ZMod 0)) : AnnulusEnd) = (1, sr 0) *
        (1, DihedralGroup.r (Int.cast k : ZMod 0)) by simp,
      _root_.map_mul, hrot, verticalAnnulusEnd_sr_zero] at hy
    have h1 := congrArg (MirrorGroup.parity _) hy
    simp [chainRefl,
      show (Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1) = 1 by decide] at h1

/-- The translations of a chain end are even and its reflections odd. -/
theorem parity_verticalAnnulusEnd (t : Multiplicative ℤ) (k : ZMod 0) :
    MirrorGroup.parity _ (verticalAnnulusEnd h i (t, 1) : VerticalGroup ε g α β full len) = 1 ∧
      MirrorGroup.parity _ (verticalAnnulusEnd h i (1, sr k) : VerticalGroup ε g α β full len) =
        Multiplicative.ofAdd 1 := by
  refine ⟨by simp [verticalAnnulusEnd_central], ?_⟩
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective k
  rw [show ((1, sr (Int.cast k : ZMod 0)) : AnnulusEnd) = (1, sr 0) *
      ((1, sr 0) * (1, sr 1)) ^ k by simp]
  rw [_root_.map_mul (verticalAnnulusEnd h i), map_zpow, _root_.map_mul (verticalAnnulusEnd h i),
    verticalAnnulusEnd_sr_zero, verticalAnnulusEnd_sr_one]
  simp [chainRefl,
    show (Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1) = 1 by decide]

omit h i in
/-- **Two squares do not commute over a large base.** -/
theorem exists_not_commute_sq_of_isLarge (hL : IsLarge ε g n α) :
    ∃ a b : VerticalGroup ε g α β full len, MirrorGroup.parity _ a = 1 ∧
      MirrorGroup.parity _ b = 1 ∧ ¬ Commute (a * a) (b * b) := by
  obtain ⟨a, b, hab⟩ := hL.exists_not_commute_sq (β := β)
  refine ⟨vIncl a, vIncl b, MirrorGroup.parity_incl _ _, MirrorGroup.parity_incl _ _,
      fun hc => hab ?_⟩
  simpa only [_root_.map_mul, MirrorGroup.toBase_incl] using hc.map (MirrorGroup.toBase _)

omit h i in
/-- Three different reflections give two squares that do not commute. -/
theorem exists_not_commute_sq_of_letters {s t u : Letter (reflectionSubgroup ε g α β full len)}
    (hst : s ≠ t) (htu : t ≠ u) (hsu : s ≠ u) :
    ∃ a b : VerticalGroup ε g α β full len, MirrorGroup.parity _ a = 1 ∧
      MirrorGroup.parity _ b = 1 ∧ ¬ Commute (a * a) (b * b) :=
  ⟨_, _, by rw [_root_.map_mul, MirrorGroup.parity_reflection,
      MirrorGroup.parity_reflection]; decide,
    by rw [_root_.map_mul, MirrorGroup.parity_reflection, MirrorGroup.parity_reflection]; decide,
    MirrorGroup.not_commute_sq_of_reflections hst htu hsu⟩

omit i in
include h in
/-- **Two squares do not commute beside a chain.** -/
theorem exists_not_commute_sq_of_chain (hf : full j = false)
    (hper : ∀ d : ℤ, (periph j : BorderedGroup ε g n α β) ^ d ∈ Subgroup.zpowers fibre →
      d = 0 ∨ 3 ≤ |d| * len j) :
    ∃ a b : VerticalGroup ε g α β full len, MirrorGroup.parity _ a = 1 ∧
      MirrorGroup.parity _ b = 1 ∧ ¬ Commute (a * a) (b * b) := by
  have key : ∀ i l : ℤ, i ≠ l → |l - i| ≤ 2 →
      (chainRefl h i : VerticalGroup ε g α β full len) ≠ chainRefl h l := fun i l =>
    chainRefl_ne h hf hper
  have k01 := key 0 1 (by omega) (by simp)
  have k12 := key 1 2 (by omega) (by simp)
  have k02 := key 0 2 (by omega) (by simp)
  rw [chainRefl_eq_reflection, chainRefl_eq_reflection] at k01 k12 k02
  exact exists_not_commute_sq_of_letters (fun e => k01 (congrArg _ e))
    (fun e => k12 (congrArg _ e)) (fun e => k02 (congrArg _ e))

omit h i in
/-- A disc with two cones of order two maps onto the infinite dihedral group, the fibre to one
and the circle to a translation. -/
theorem exists_dihedralHom {α : Fin 2 → ℕ} (β : Fin 2 → ℤ) (h2 : ∀ i, α i = 2) :
    ∃ F : BorderedGroup true 0 1 α β →* DihedralGroup 0,
      F fibre = 1 ∧ F (periph 0) = DihedralGroup.r (-1) := by
  let f : Option (Gen true 0 (2 + 1)) → DihedralGroup 0 := fun a => a.elim 1
    (Sum.elim (Fin.append ![sr 0, sr 1] ![DihedralGroup.r (-1)]) fun p => p.1.elim0)
  have hh : FreeGroup.lift f fibreGen = 1 := by simp [fibreGen, f]
  refine ⟨PresentedGroup.toGroup (f := f) (rels := borderedRels true 0 1 α β) fun W hW => ?_,
    PresentedGroup.toGroup.of _, (PresentedGroup.toGroup.of _).trans
      (by simp [f, Fin.append, Fin.addCases])⟩
  rcases hW with ⟨a, rfl⟩ | rfl | ⟨i, rfl⟩
  · simp [hh]
  · rw [lift_baseWord_bordered, surfaceWord_eq]
    simp [f, List.ofFn_succ, Fin.append, Fin.addCases]
  · rw [map_mul, map_pow, map_zpow, hh, FreeGroup.lift_apply_of, one_zpow, mul_one, h2]
    fin_cases i <;> simp [f, pow_two, Fin.append, Fin.addCases]

omit h i in
/-- **The circle of a chain has no short period.** -/
theorem IsVerticalShape.periph_period (hS : IsVerticalShape ε g α β full len) {j : Fin n}
    (hj : Chained full len j) (d : ℤ)
    (hd : (periph j : BorderedGroup ε g n α β) ^ d ∈ Subgroup.zpowers fibre) :
    d = 0 ∨ 3 ≤ |d| * len j := by
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 hd
  by_cases hbig : 2 ≤ n ∨ IsLarge ε g n α
  · exact Or.inl (periph_fibre_zpow_eq_one hS.ne_zero hbig (j := j) (p := d) (q := -m)
      (by rw [zpow_neg, hm, mul_inv_cancel])).1
  push Not at hbig
  obtain ⟨hn, hL⟩ := hbig
  obtain rfl : n = 1 := by have := hS.bordered; omega
  obtain rfl : j = 0 := Subsingleton.elim _ _
  cases ε
  · obtain ⟨rfl, rfl⟩ : g = 1 ∧ r = 0 := by
      have := hS.crosscap rfl
      by_contra hgr
      exact hL ⟨hS.bordered, hS.two_le, hS.crosscap, fun _ _ => by omega, fun e => by simp at e,
        fun e => by simp at e⟩
    obtain ⟨F, hF, hFp⟩ := exists_abelHom (A := Multiplicative ℤ) false 1 (α := α) β
      (fun _ => 1) (fun _ : Fin 1 => Multiplicative.ofAdd (-2)) (Multiplicative.ofAdd 1)
      (fun i => i.elim0) (by decide)
    have e := congrArg (fun x => (F x).toAdd) hm
    simp [hF, hFp] at e
    exact Or.inl (by omega)
  · obtain rfl : g = 0 := by
      by_contra hg
      exact hL ⟨hS.bordered, hS.two_le, hS.crosscap, fun e => by simp at e,
        fun _ e => absurd e hg, fun _ e => absurd e hg⟩
    obtain rfl | rfl | ⟨rfl, h2⟩ : r = 0 ∨ r = 1 ∨ (r = 2 ∧ ∀ i, α i = 2) := by
      rcases r with _ | _ | _ | r
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · refine Or.inr (Or.inr ⟨rfl, fun i => ?_⟩)
        by_contra hi
        exact hL ⟨hS.bordered, hS.two_le, hS.crosscap, fun e => by simp at e, fun _ _ => by omega,
          fun _ _ _ _ => ⟨i, by have := hS.two_le i; omega⟩⟩
      · exact absurd ⟨hS.bordered, hS.two_le, hS.crosscap, fun e => by simp at e,
          fun _ _ => by omega, fun _ _ _ e => by omega⟩ hL
    · refine or_iff_not_imp_left.2 fun hd0 => ?_
      have h3 : 3 ≤ len 0 := by simpa using hS.solid rfl rfl rfl (zero_le_one' ℕ) 0
      have h1 := mul_le_mul (Int.one_le_abs hd0) (Int.ofNat_le.2 h3) (by omega) (abs_nonneg d)
      omega
    · obtain ⟨F, hF, hFp⟩ := exists_abelHom (A := Multiplicative (ZMod (α 0))) true 0 (α := α) β
        (fun _ => Multiplicative.ofAdd 1) (fun _ : Fin 1 => Multiplicative.ofAdd (-1)) 1
        (fun i => by
          obtain rfl : i = 0 := Subsingleton.elim _ _
          exact Multiplicative.toAdd.injective (by simp))
        (by simp)
      have e := congrArg (fun x => (F x).toAdd) hm
      simp [hF, hFp] at e
      refine or_iff_not_imp_left.2 fun hd0 => ?_
      have hdvd : ((α 0 : ℕ) : ℤ) ∣ |d| :=
          (dvd_abs _ _).2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
      have h1 := mul_le_mul_of_nonneg_right (Int.le_of_dvd (abs_pos.2 hd0) hdvd)
        (Int.natCast_nonneg (len 0))
      have h3 : ((3 : ℕ) : ℤ) ≤ ((α 0 * len 0 : ℕ) : ℤ) :=
        Int.ofNat_le.2 (by simpa using hS.solid rfl rfl rfl le_rfl 0)
      push_cast at h3
      omega
    · obtain ⟨F, hF, hFp⟩ := exists_dihedralHom β h2
      have e := congrArg F hm
      rw [map_zpow, map_zpow, hF, hFp, one_zpow, r_zpow] at e
      rw [DihedralGroup.one_def, DihedralGroup.r.injEq] at e
      rw [neg_one_mul, eq_comm, neg_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd] at e
      exact Or.inl (zero_dvd_iff.1 (by exact_mod_cast e))

omit h i in
/-- **The even part of a vertical vertex has two squares that do not commute.** -/
theorem IsVerticalShape.exists_not_commute_sq (hS : IsVerticalShape ε g α β full len) :
    ∃ a b : VerticalGroup ε g α β full len, MirrorGroup.parity _ a = 1 ∧
      MirrorGroup.parity _ b = 1 ∧ ¬ Commute (a * a) (b * b) := by
  rcases hS.large_or_chained with hL | ⟨j, hj⟩
  · exact exists_not_commute_sq_of_isLarge hL
  · exact exists_not_commute_sq_of_chain hj.2 hj.1 (hS.periph_period hj)

end LowDimensionalTopology.Fibred
