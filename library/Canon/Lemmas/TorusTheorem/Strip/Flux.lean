/-
The flux of a strip function along a plane.
-/
import Canon.Lemmas.TorusTheorem.Strip.Basic
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Rat.Defs

/-!
# Functions of strips and their flux

A strip between planes fixed by `g` gives a function `ν` on the group and a function `Φ` on the
planes off a set `E`, both invariant under `g`, such that each right translation changes `ν`, and
each plane off `E` disagrees with it, on finitely many cosets of the powers of `g` only.  Along a
line of an element independent of `g` the function is eventually constant in both directions.  If
`E` is a single plane then `Φ` is constant, as cuts for cyclic subgroups are trivial; so on a
strip between two planes the two constants differ at each of them.

## Main results

* `TorusTheorem.IsStrip.exists_eventually_eq`: the ends of a line.
* `TorusTheorem.IsStrip.val_eq_of_singleton`: one exceptional plane is none.
* `TorusTheorem.IsStrip.flux_ne`: the flux does not vanish.
-/

open Set

namespace TorusTheorem

variable {G W : Type*} [Group G] [MulAction G W]

/-- A strip function for `g` with exceptional planes `E`. -/
structure IsStrip (g : G) (E : Set W) (ν : G → ℚ) (Φ : W → ℚ) : Prop where
  map_mul : ∀ x, ν (g * x) = ν x
  map_smul : ∀ w, w ∉ E → Φ (g • w) = Φ w
  smul_eq : ∀ w ∈ E, g • w = w
  jump : ∀ s, CosetFinite (Subgroup.zpowers g) {x | ν (x * s) ≠ ν x}
  near : ∀ u, CosetFinite (Subgroup.zpowers g) {x | x • u ∉ E ∧ ν x ≠ Φ (x • u)}

namespace IsStrip

variable {g a : G} {E : Set W} {ν : G → ℚ} {Φ : W → ℚ}

/-- The function does not change under the powers of `g`. -/
theorem map_zpow_mul (h : IsStrip g E ν Φ) (i : ℤ) (x : G) : ν (g ^ i * x) = ν x := by
  induction i using Int.induction_on generalizing x with
  | zero => simp
  | succ n ih => rw [zpow_add_one, mul_assoc, ih, h.map_mul]
  | pred n ih =>
    rw [zpow_sub_one, mul_assoc, ih]
    simpa using (h.map_mul (g⁻¹ * x)).symm

/-- Right translation is not seen far out on a line. -/
theorem finite_ne (h : IsStrip g E ν Φ) (ha : Independent g a) (y s : G) :
    {n : ℤ | ν (a ^ n * y * s) ≠ ν (a ^ n * y)}.Finite :=
  ha.finite_setOf_mem (h.jump s) y

/-- Far out on a line the value does not depend on the base point. -/
theorem finite_ne_base (h : IsStrip g E ν Φ) (ha : Independent g a) (f : G) :
    {n : ℤ | ν (a ^ n * f) ≠ ν (a ^ n)}.Finite := by
  simpa using h.finite_ne ha 1 f

/-- Each end of a line has a value. -/
theorem exists_eventually_eq (h : IsStrip g E ν Φ) (ha : Independent g a) :
    ∃ c : ℚ, ∃ N : ℤ, ∀ n, N ≤ n → ν (a ^ n) = c := by
  obtain ⟨M, hM⟩ := (h.finite_ne ha 1 a).bddAbove
  refine ⟨ν (a ^ (M + 1)), M + 1, fun n hn => ?_⟩
  induction n, hn using Int.leInduction with
  | base => rfl
  | succ k hk ih =>
    rw [← ih]
    by_contra hne
    have : k ≤ M := hM (show ν (a ^ k * 1 * a) ≠ ν (a ^ k * 1) by simpa [zpow_add_one] using hne)
    omega

/-- The lines of the elements fixing a plane off the exceptional set tend to its value. -/
theorem finite_ne_val (h : IsStrip g E ν Φ) (ha : Independent g a) {u : W} (hu : a • u = u)
    (huE : u ∉ E) : {n : ℤ | ν (a ^ n) ≠ Φ u}.Finite := by
  have hfix : ∀ n : ℤ, a ^ n • u = u := fun n =>
    (MulAction.stabilizer G u).zpow_mem hu n
  refine (ha.finite_setOf_mem (h.near u) 1).subset fun n hn => ?_
  simpa [hfix, huE] using hn

/-- **One exceptional plane is none.**  A strip function with one exceptional plane has the same
value at all other planes. -/
theorem val_eq_of_singleton (hS : IsPlaneSystem G W) (hg : g ≠ 1) {p : W}
    (h : IsStrip g {p} ν Φ) (hap : a • p = p) (ha : Independent g a) {u v : W} (hu : u ≠ p)
    (hv : v ≠ p) : Φ u = Φ v := by
  classical
  have hgp : g • p = p := h.smul_eq p rfl
  have hc : Commute a g := commute_of_smul_eq hS hap hgp
  have hcg : ∀ (i : ℤ) (x : G), a * (g ^ i * x) = g ^ i * (a * x) := fun i x => by
    rw [← mul_assoc, (hc.zpow_right i).eq, mul_assoc]
  have hfix : ∀ {w}, w ≠ p → ∀ (n : ℤ), a ^ n • w ≠ p := fun hw n e =>
    hw (MulAction.injective (a ^ n) (e.trans ((MulAction.stabilizer G p).zpow_mem hap n).symm))
  let Ψ : W → ℚ := fun w => if w = p then 0 else Φ (a • w) - Φ w
  have hΨ : ∀ w, Ψ (g • w) = Ψ w := fun w => by
    by_cases hw : w = p
    · simp [Ψ, hw, hgp]
    · have hgw : g • w ≠ p := fun e => hw (MulAction.injective g (e.trans hgp.symm))
      have haw : a • w ≠ p := fun e => hw (MulAction.injective a (e.trans hap.symm))
      simp only [Ψ, if_neg hw, if_neg hgw]
      rw [show a • g • w = g • a • w by rw [smul_smul, smul_smul, hc.eq],
        h.map_smul _ haw, h.map_smul _ hw]
  have hnear : ∀ w, CosetFinite (Subgroup.zpowers g) {x | ν (a * x) - ν x ≠ Ψ (x • w)} := by
    intro w
    refine ((((h.near w).mul_left (y := a⁻¹) fun c hc' => ?_).union (h.near w)).union
      (cosetFinite_smul_eq hS hg hgp hap ha w (P := fun x => ν (a * x) ≠ ν x)
        (fun i x hx => ?_) fun f => ?_)).mono fun x hx => ?_
    · obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hc'
      exact (hc.zpow_right i).inv_left
    · rwa [hcg, h.map_zpow_mul, h.map_zpow_mul] at hx
    · refine ((h.finite_ne_base ha f).union (((h.finite_ne ha 1 a).union
        ((h.finite_ne_base ha f).preimage (add_left_injective (1 : ℤ)).injOn)))).subset
        fun n hn => ?_
      by_contra hno
      simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, Set.mem_preimage, not_not,
        mul_one] at hno
      refine hn ?_
      rw [← mul_assoc, ← zpow_one_add, add_comm, hno.2.2, zpow_add_one, hno.2.1, hno.1]
    · by_cases hxw : x • w = p
      · refine Or.inr ⟨hxw, fun e => hx ?_⟩
        simp [Ψ, hxw, e]
      · simp only [Set.mem_union, Set.mem_ofPred_eq, inv_inv]
        by_contra hno
        simp only [not_or, not_and, not_not, Set.mem_singleton_iff] at hno
        refine hx ?_
        have hax : (a * x) • w ≠ p := fun e => hxw
          (MulAction.injective a ((mul_smul a x w).symm.trans (e.trans hap.symm)))
        simp only [Ψ, if_neg hxw]
        rw [hno.1.1 hax, hno.1.2 hxw, mul_smul]
  have hzpow : ∀ (i : ℤ) (w : W), Ψ (g ^ i • w) = Ψ w := fun i => by
    induction i using Int.induction_on with
    | zero => simp
    | succ n ih => intro w; rw [zpow_add_one, mul_smul, ih, hΨ]
    | pred n ih =>
      intro w
      rw [zpow_sub_one, mul_smul, ih]
      simpa using (hΨ (g⁻¹ • w)).symm
  have hcut : IsCut (Subgroup.zpowers g) {w | Ψ w ≠ 0} := by
    refine ⟨fun c hc' w => ?_, fun w w' => ?_⟩
    · obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hc'
      simp [hzpow]
    · obtain ⟨T, hT⟩ := (hnear w).union (hnear w')
      refine ⟨T, fun x hx => hT x (by_contra fun hno => hx ?_)⟩
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hno ⊢
      rw [← hno.1, ← hno.2]
  have hzero : ∀ {w}, w ≠ p → Φ (a • w) = Φ w := fun {w} hw => by
    rcases hS.eq_empty_or_univ _ _ hcut with e | e
    · have := eq_empty_iff_forall_notMem.1 e w
      simpa [Ψ, hw, sub_eq_zero] using this
    · exact ((Set.eq_univ_iff_forall.1 e p) (by simp [Ψ])).elim
  have hinv : ∀ {w}, w ≠ p → ∀ n : ℤ, Φ (a ^ n • w) = Φ w := fun {w} hw n => by
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih => rw [add_comm, zpow_one_add, mul_smul, hzero (hfix hw k), ih]
    | pred k ih =>
      have e : a ^ (-(k : ℤ)) = a * a ^ (-(k : ℤ) - 1) := by rw [← zpow_one_add]; congr 1; ring
      rw [e, mul_smul, hzero (hfix hw _)] at ih
      exact ih
  have key : ∀ {w}, w ≠ p → {n : ℤ | ν (a ^ n) ≠ Φ w}.Finite := fun {w} hw => by
    refine (ha.finite_setOf_mem (h.near w) 1).subset fun n hn => ?_
    simpa [hfix hw n, hinv hw n] using hn
  obtain ⟨n, hn⟩ := ((key hu).union (key hv)).infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
  exact hn.1.symm.trans hn.2

/-- **The flux.**  On a strip between two planes which does not have one value at all others,
the ends of a line over one of them have different values. -/
theorem flux_ne (hS : IsPlaneSystem G W) (hg : g ≠ 1) {p q : W}
    (h : IsStrip g {p, q} ν Φ)
    (hne : ∃ u v, u ∉ ({p, q} : Set W) ∧ v ∉ ({p, q} : Set W) ∧ Φ u ≠ Φ v)
    (haq : a • q = q) (ha : Independent g a) {c d : ℚ} {N : ℤ} (hc : ∀ n, N ≤ n → ν (a ^ n) = c)
    (hd : ∀ n, N ≤ n → ν (a ^ (-n)) = d) : c ≠ d := by
  classical
  rintro rfl
  have hgp : g • p = p := h.smul_eq p (by simp)
  have hgq : g • q = q := h.smul_eq q (by simp)
  have hfin : {n : ℤ | ν (a ^ n) ≠ c}.Finite :=
    (Set.finite_Icc (-N) N).subset fun n hn => by
      refine ⟨?_, ?_⟩ <;> by_contra hlt <;> refine hn ?_
      · simpa using hd (-n) (by omega)
      · exact hc n (by omega)
  let Φ' : W → ℚ := fun w => if w = q then c else Φ w
  have h' : IsStrip g {p} ν Φ' :=
    { map_mul := h.map_mul
      map_smul := fun w hw => by
        by_cases hwq : w = q
        · simp [Φ', hwq, hgq]
        · have : g • w ≠ q := fun e => hwq (MulAction.injective g (e.trans hgq.symm))
          simp only [Φ', if_neg hwq, if_neg this]
          exact h.map_smul w (by simpa [hwq] using hw)
      smul_eq := fun w hw => h.smul_eq w (by simp [Set.mem_singleton_iff.1 hw])
      jump := h.jump
      near := fun u => by
        refine ((h.near u).union (cosetFinite_smul_eq hS hg hgq haq ha u
          (P := fun x => ν x ≠ c) (fun i x hx => by rwa [h.map_zpow_mul] at hx) fun f =>
            ((h.finite_ne_base ha f).union hfin).subset fun n hn => ?_)).mono fun x hx => ?_
        · by_contra hno
          simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hno
          exact hn (hno.1.trans hno.2)
        · by_cases hxq : x • u = q
          · exact Or.inr ⟨hxq, by simpa [Φ', hxq] using hx.2⟩
          · exact Or.inl ⟨by simpa [hxq] using hx.1, by simpa [Φ', hxq] using hx.2⟩ }
  obtain ⟨b, hbp, hb⟩ := exists_independent hS hgp
  obtain ⟨u, v, hu, hv, huv⟩ := hne
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu hv
  refine huv ?_
  simpa [Φ', hu.2, hv.2] using h'.val_eq_of_singleton hS hg hbp hb hu.1 hv.1

end IsStrip

end TorusTheorem
