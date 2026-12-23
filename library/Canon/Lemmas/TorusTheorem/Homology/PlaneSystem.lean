/-
The plane system of a lifted complex.
-/
import Canon.Lemmas.TorusTheorem.Homology.Cycles
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Int.Interval
import Mathlib.Data.Rat.Floor
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Linarith

/-!
# The plane system of a lifted complex

The cycle of a cut bounds exactly when the cut is trivial. So cuts for cyclic groups are trivial,
and as the cycles modulo a free abelian group of rank two are told by their degree, its cuts are
unique up to the side and are kept by elements commuting with it. A cycle of degree one has a
potential, and this potential has no period, so a level set of it is a cut that is not trivial.

## Main results

* `TorusTheorem.Incidence.isPlaneSystem`: the plane system.
-/

open Finsupp Set

namespace TorusTheorem

namespace Incidence

variable {G W : Type} [Group G] [MulAction G W] {C : Incidence G W}

/-- The invariant chain of a chain of orbits translated by an element commuting with the subgroup
is the translated invariant chain. -/
theorem lift_push_smul {H : Subgroup G} {c : G} (hc : ∀ h ∈ H, c * h = h * c) {k : ℕ}
    (f : C.Cell k →₀ ℚ) :
    C.lift H (push (C.cls H) (push (c • ·) f)) =
      fun x => C.lift H (push (C.cls H) f) (c⁻¹ • x) := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => funext x; simp [lift]
  | add f f' h h' =>
    funext x
    have e := congrArg₂ (· + ·) (congrFun h x) (congrFun h' x)
    simpa [lift, mapDomain_add] using e
  | single y r =>
    funext x
    simp only [lift, Finsupp.lmapDomain_apply, mapDomain_single, single_apply]
    refine if_congr ?_ rfl rfl
    rw [cls_eq_iff, cls_eq_iff]
    refine exists_congr fun h => and_congr_right fun hh => ?_
    rw [eq_inv_smul_iff, smul_smul, smul_smul, hc h hh]

variable (hC : C.IsGood)

include hC

/-- A potential whose jump bounds is constant on the planes. -/
theorem eq_of_dorb_eq {H : Subgroup G} {n : C.Cell 3 → ℚ} {P : W → ℚ}
    {v : C.Orb H 3 →₀ ℚ} (hv : C.lift H (C.dorb H 2 v) = C.jump n P) :
    ∀ w w', P w = P w' := by
  obtain ⟨k, -, hk⟩ := hC.connected (fun q => n q - C.lift H v q / C.weight q) P (by
    funext t
    have := congrFun hv t
    rw [← dhat_lift] at this
    simp only [jump, dhat, mul_sub, sub_mul, Finset.sum_sub_distrib] at this ⊢
    simp only [mul_div_cancel₀ _ (hC.weight_ne_zero _), this, Pi.zero_apply]
    ring)
  exact fun w w' => (hk w).trans (hk w').symm

omit hC in
/-- The value of the indicator of a set tells membership. -/
theorem mem_iff_of_indicator_eq {Z : Set W} {w w' : W}
    (h : Z.indicator (1 : W → ℚ) w = Z.indicator 1 w') : w ∈ Z ↔ w' ∈ Z := by
  by_cases h1 : w ∈ Z <;> by_cases h2 : w' ∈ Z <;> simp [h1, h2] at h ⊢

/-- **Cuts for cyclic subgroups are trivial.** -/
theorem eq_empty_or_univ (htf : ∀ g : G, g ≠ 1 → ¬ IsOfFinOrder g) (H : Subgroup G) [IsCyclic H]
    {Z : Set W} (hZ : IsCut H Z) : Z = ∅ ∨ Z = univ := by
  obtain ⟨a, rfl⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq_top H).1 ‹_›
  by_cases ha : a = 1
  · subst ha
    exact hC.trivial_cut Z (by rwa [Subgroup.zpowers_one_eq_bot] at hZ)
  have hfree : ∀ n : ℤ, a ^ n = 1 → n = 0 := fun n hn => by_contra fun hne =>
    htf a ha (isOfFinOrder_iff_zpow_eq_one.2 ⟨n, hne, hn⟩)
  obtain ⟨n, c, hc, hd, -⟩ := exists_cycle_of_isCut hC hZ
  obtain ⟨v, rfl⟩ := exists_dorb_eq_of_zpowers hC hfree hd
  have hP := eq_of_dorb_eq hC hc
  refine (Z.eq_empty_or_nonempty).imp_right fun ⟨w, hw⟩ => eq_univ_iff_forall.2 fun w' => ?_
  exact (mem_iff_of_indicator_eq (hP w w')).1 hw

variable {A : Subgroup G} (B : Frame A)

include B

/-- **Cuts for a free abelian group of rank two are unique up to the side.** -/
theorem eq_or_eq_compl {Z Z' : Set W} (hZ : IsCut A Z) (hZ' : IsCut A Z') (hne : Z.Nonempty)
    (huniv : Z ≠ univ) (hne' : Z'.Nonempty) (huniv' : Z' ≠ univ) : Z' = Z ∨ Z' = Zᶜ := by
  obtain ⟨n, c, hc, hd, -⟩ := exists_cycle_of_isCut hC hZ
  obtain ⟨n', c', hc', hd', -⟩ := exists_cycle_of_isCut hC hZ'
  obtain ⟨e, he⟩ := exists_hasDegree B hd
  obtain ⟨e', he'⟩ := exists_hasDegree B hd'
  obtain ⟨r, r', hr, h0⟩ : ∃ r r' : ℚ, (r ≠ 0 ∨ r' ≠ 0) ∧ r * e + r' * e' = 0 := by
    by_cases h : e = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [h]⟩
    · exact ⟨e', -e, Or.inr (neg_ne_zero.2 h), by ring⟩
  obtain ⟨v, hv⟩ := exists_dorb_eq_of_hasDegree hC B (h0 ▸ HasDegree.linear B he he' r r')
  have hP := eq_of_dorb_eq hC (n := fun q => r * n q + r' * n' q)
    (P := fun w => r * Z.indicator 1 w + r' * Z'.indicator 1 w) (v := v) (by
      rw [hv, jump_linear, ← hc, ← hc']
      funext t
      simp [lift])
  have hiff : ∀ {Z : Set W}, Z.Nonempty → Z ≠ univ → ∃ w w', w ∈ Z ∧ w' ∉ Z :=
    fun {Z} ⟨w, hw⟩ h => ⟨w, _, hw, ((ne_univ_iff_exists_notMem Z).1 h).choose_spec⟩
  obtain ⟨u, u', hu, hu'⟩ := hiff hne huniv
  obtain ⟨w, w', hw, hw'⟩ := hiff hne' huniv'
  by_cases hr' : r' = 0
  · subst hr'
    have h : r = 0 := by simpa [hu, hu'] using hP u u'
    exact absurd h (hr.resolve_right (not_not.2 rfl))
  have key : ∀ p q, (p ∈ Z ↔ q ∈ Z) → (p ∈ Z' ↔ q ∈ Z') := fun p q h => by
    refine mem_iff_of_indicator_eq (mul_left_cancel₀ hr' ?_)
    have e := hP p q
    rwa [show Z.indicator (1 : W → ℚ) p = Z.indicator 1 q by
      by_cases hq : q ∈ Z <;> simp [hq, h],
      add_right_inj] at e
  by_cases hwZ : w ∈ Z
  · left
    have hw'Z : w' ∉ Z := fun h => hw' ((key w w' (iff_of_true hwZ h)).1 hw)
    ext p
    by_cases hp : p ∈ Z
    · exact iff_of_true ((key w p (iff_of_true hwZ hp)).1 hw) hp
    · exact iff_of_false (fun h => hw' ((key p w' (iff_of_false hp hw'Z)).1 h)) hp
  · right
    have hw'Z : w' ∈ Z := by_contra fun h => hw' ((key w w' (iff_of_false hwZ h)).1 hw)
    ext p
    rw [mem_compl_iff]
    by_cases hp : p ∈ Z
    · exact iff_of_false (fun h => hw' ((key p w' (iff_of_true hp hw'Z)).1 h)) (not_not.2 hp)
    · exact iff_of_true ((key w p (iff_of_false hwZ hp)).1 hw) hp

/-- **An element commuting with the group keeps its cuts.** -/
theorem smul_mem_iff {Z : Set W} (hZ : IsCut A Z) {c : G} (hc : ∀ h ∈ A, c * h = h * c) (w : W) :
    c • w ∈ Z ↔ w ∈ Z := by
  obtain ⟨n, z, hz, hd, -⟩ := exists_cycle_of_isCut hC hZ
  obtain ⟨z₀, rfl⟩ := push_cls_surjective z
  obtain ⟨e, he⟩ := exists_hasDegree B hd
  have hsum : 1 * e + (-1) * e = 0 := by ring
  obtain ⟨v, hv⟩ := exists_dorb_eq_of_hasDegree hC B
    (hsum ▸ HasDegree.linear B (HasDegree.smul B hc he) he 1 (-1))
  set P : W → ℚ := Z.indicator 1
  have hP := eq_of_dorb_eq hC (n := fun q => 1 * n (c⁻¹ • q) + (-1) * n q)
    (P := fun w => 1 * P (c⁻¹ • w) + (-1) * P w) (v := v) (by
      rw [hv, jump_linear]
      funext t
      have h1 := congrFun (lift_push_smul hc z₀) t
      rw [hz, ← jump_smul] at h1
      simp only [lift] at h1
      rw [← h1, ← hz]
      simp [lift])
  have h1 := hP w (c • w)
  by_contra hne
  simp only [inv_smul_smul, P] at h1
  by_cases hw : w ∈ Z
  · have hcw : c • w ∉ Z := fun h => hne (iff_of_true h hw)
    by_cases hcw' : c⁻¹ • w ∈ Z <;> simp [hw, hcw, hcw'] at h1
    norm_num at h1
  · have hcw : c • w ∈ Z := by_contra fun h => hne (iff_of_false h hw)
    by_cases hcw' : c⁻¹ • w ∈ Z <;> simp [hw, hcw, hcw'] at h1
    norm_num at h1

/-- **A potential has no period**: the thresholds of a potential with a period would be
nontrivial cuts for the cyclic kernel of the period. -/
theorem period_eq_zero (htf : ∀ g : G, g ≠ 1 → ¬ IsOfFinOrder g) {n : C.Cell 3 → ℚ} {P : W → ℚ}
    (F : Finset (C.Cell 2)) (hF : ∀ t, C.jump n P t ≠ 0 → ∃ h ∈ A, ∃ r ∈ F, h • r = t)
    (χ : G → ℚ) (hχ : ∀ h ∈ A, ∀ w, P (h • w) = P w + χ h) : ∀ h ∈ A, χ h = 0 := by
  classical
  obtain ⟨w₀⟩ := hC.nonempty_plane
  have hmul : ∀ g ∈ A, ∀ h ∈ A, χ (g * h) = χ g + χ h := fun g hg h hh => by
    have h1 := hχ _ (A.mul_mem hg hh) w₀
    rw [mul_smul, hχ g hg, hχ h hh] at h1
    linarith
  have hone : χ 1 = 0 := by
    have := hmul 1 A.one_mem 1 A.one_mem
    rw [mul_one] at this
    linarith
  have hinv : ∀ g ∈ A, χ g⁻¹ = -χ g := fun g hg => by
    have := hmul g hg g⁻¹ (A.inv_mem hg)
    rw [mul_inv_cancel, hone] at this
    linarith
  have hzpow : ∀ g ∈ A, ∀ m : ℤ, χ (g ^ m) = m * χ g := by
    intro g hg m
    induction m using Int.induction_on with
    | zero => simp [hone]
    | succ k ih => rw [zpow_add_one, hmul _ (A.zpow_mem hg _) g hg, ih]; push_cast; ring
    | pred k ih =>
      rw [zpow_sub_one, hmul _ (A.zpow_mem hg _) _ (A.inv_mem hg), ih, hinv g hg]
      push_cast; ring
  have hlin : ∀ m k : ℤ, χ (B.a ^ m * B.b ^ k) = m * χ B.a + k * χ B.b := fun m k => by
    rw [hmul _ (A.zpow_mem B.a_mem _) _ (A.zpow_mem B.b_mem _), hzpow B.a B.a_mem,
      hzpow B.b B.b_mem]
  suffices h : χ B.a = 0 ∧ χ B.b = 0 by
    intro g hg
    obtain ⟨m, k, rfl⟩ := B.exists_eq g hg
    simp [hlin, h.1, h.2]
  by_contra hne
  -- the kernel is infinite cyclic
  let K : Subgroup G :=
    { carrier := {h | h ∈ A ∧ χ h = 0}
      one_mem' := ⟨A.one_mem, hone⟩
      mul_mem' := fun {g h} hg hh => ⟨A.mul_mem hg.1 hh.1, by rw [hmul g hg.1 h hh.1, hg.2, hh.2,
        add_zero]⟩
      inv_mem' := fun {g} hg => ⟨A.inv_mem hg.1, by rw [hinv g hg.1, hg.2, neg_zero]⟩ }
  choose cm ck hcoord using fun h : K => B.exists_elt h.2.1
  have hadd : ∀ x y : K, cm (x * y) = cm x + cm y ∧ ck (x * y) = ck x + ck y := fun x y => by
    refine B.elt_injective ?_
    rw [← hcoord, Subgroup.coe_mul, hcoord x, hcoord y, B.elt_mul]
  have hker : ∀ x : K, cm x * χ B.a + ck x * χ B.b = 0 := fun x => by
    rw [← hlin, ← Frame.elt, ← hcoord]
    exact x.2.2
  have : IsCyclic K := by
    by_cases hb : χ B.b = 0
    · have ha : χ B.a ≠ 0 := fun ha => hne ⟨ha, hb⟩
      have hm : ∀ x, cm x = 0 := fun x => by simpa [hb, ha] using hker x
      refine isCyclic_of_injective (G' := Multiplicative ℤ)
        (MonoidHom.mk' (fun x => Multiplicative.ofAdd (ck x)) fun x y => by
          simp [(hadd x y).2]) fun x y h => Subtype.ext ?_
      rw [hcoord x, hcoord y, hm x, hm y, Multiplicative.ofAdd.injective h]
    · refine isCyclic_of_injective (G' := Multiplicative ℤ)
        (MonoidHom.mk' (fun x => Multiplicative.ofAdd (cm x)) fun x y => by
          simp [(hadd x y).1]) fun x y h => Subtype.ext ?_
      have hm : cm x = cm y := Multiplicative.ofAdd.injective h
      have hk : (ck x : ℚ) * χ B.b = ck y * χ B.b := by
        have hx := hker x
        have hy := hker y
        rw [hm] at hx
        linarith
      rw [hcoord x, hcoord y, hm, Int.cast_injective (mul_right_cancel₀ hb hk)]
  -- the values of the period lie in B.a lattice
  obtain ⟨N, p, q, hN, hp, hq⟩ : ∃ N p q : ℤ, 0 < N ∧ χ B.a * N = p ∧ χ B.b * N = q :=
    ⟨(χ B.a).den * (χ B.b).den, (χ B.a).num * (χ B.b).den, (χ B.b).num * (χ B.a).den,
      mul_pos (Int.natCast_pos.2 (χ B.a).den_pos) (Int.natCast_pos.2 (χ B.b).den_pos), by
        push_cast; rw [← mul_assoc, Rat.mul_den_eq_num], by
        push_cast; rw [mul_comm ((χ B.a).den : ℚ), ← mul_assoc, Rat.mul_den_eq_num]⟩
  have hlat : ∀ h ∈ A, ∃ i : ℤ, χ h * N = i := fun h hh => by
    obtain ⟨m, k, rfl⟩ := B.exists_eq h hh
    exact ⟨m * p + k * q, by rw [hlin, add_mul, mul_assoc, hp, mul_assoc, hq]; push_cast; ring⟩
  have hcut : ∀ s : ℚ, IsCut K {w | s < P w} := fun s => by
    refine ⟨fun h hh w => by simp [hχ h hh.1, hh.2], fun w w' => ?_⟩
    obtain ⟨F', hF'⟩ := exists_finset_of_ne hC F hF (.inr w) (.inr w')
    let sel : ℤ → G := fun i => if hi : ∃ h ∈ A, χ h * N = i then hi.choose else 1
    let I : G → Finset ℤ := fun f =>
      Finset.Icc (⌊(s - max (P (f • w)) (P (f • w'))) * N⌋) ⌈(s - min (P (f • w)) (P (f • w'))) * N⌉
    refine ⟨F'.biUnion fun f => (I f).image fun i => sel i * f, fun g hg => ?_⟩
    have hgne : P (g • w) ≠ P (g • w') := fun e => hg (by simp [e])
    obtain ⟨f, hf, hgf⟩ := hF' g hgne
    obtain ⟨i, hi⟩ := hlat _ hgf
    have hsplit : ∀ u, P (g • u) = P (f • u) + χ (g * f⁻¹) := fun u => by
      rw [← hχ _ hgf, ← mul_smul, inv_mul_cancel_right]
    have hex : ∃ h ∈ A, χ h * N = i := ⟨_, hgf, hi⟩
    refine ⟨sel i * f, Finset.mem_biUnion.2 ⟨f, hf, Finset.mem_image_of_mem _ ?_⟩, ?_⟩
    · simp only [Set.mem_ofPred_eq, hsplit] at hg
      have hlo : s - max (P (f • w)) (P (f • w')) ≤ χ (g * f⁻¹) := by
        by_contra! hlt
        exact hg (iff_of_false
          (by linarith [le_max_left (P (f • w)) (P (f • w'))])
          (by linarith [le_max_right (P (f • w)) (P (f • w'))]))
      have hhi : χ (g * f⁻¹) ≤ s - min (P (f • w)) (P (f • w')) := by
        by_contra! hlt
        exact hg (iff_of_true
          (by linarith [min_le_left (P (f • w)) (P (f • w'))])
          (by linarith [min_le_right (P (f • w)) (P (f • w'))]))
      have hN' : (0 : ℚ) ≤ N := by exact_mod_cast hN.le
      refine Finset.mem_Icc.2 ⟨Int.floor_le_iff.2 ?_, Int.le_ceil_iff.2 ?_⟩
      · nlinarith
      · nlinarith
    · have hs : sel i ∈ A ∧ χ (sel i) * N = i := by
        simp only [sel, dif_pos hex]
        exact hex.choose_spec
      rw [mul_inv_rev, ← mul_assoc]
      refine ⟨A.mul_mem hgf (A.inv_mem hs.1), ?_⟩
      rw [hmul _ hgf _ (A.inv_mem hs.1), hinv _ hs.1]
      have hNne : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
      have := mul_right_cancel₀ hNne (hi.trans hs.2.symm)
      rw [this, add_neg_cancel]
  have hconst : ∀ w w', P w ≤ P w' := fun w w' => by
    by_contra! hlt
    rcases eq_empty_or_univ hC htf K (hcut (P w')) with e | e
    · exact Set.eq_empty_iff_forall_notMem.1 e w hlt
    · exact lt_irrefl (P w') (show w' ∈ {u | P w' < P u} from Set.eq_univ_iff_forall.1 e w')
  refine hne ⟨?_, ?_⟩
  · linarith [hconst (B.a • w₀) w₀, hconst w₀ (B.a • w₀), hχ B.a B.a_mem w₀]
  · linarith [hconst (B.b • w₀) w₀, hconst w₀ (B.b • w₀), hχ B.b B.b_mem w₀]

/-- **A free abelian group of rank two has a cut that is not trivial.** -/
theorem exists_isCut (htf : ∀ g : G, g ≠ 1 → ¬ IsOfFinOrder g) :
    ∃ Z : Set W, IsCut A Z ∧ Z.Nonempty ∧ Z ≠ univ := by
  classical
  obtain ⟨z, hz, hdeg⟩ := exists_hasDegree_one hC B
  obtain ⟨n, P, hnP⟩ := hC.exists_potential (C.lift A z) (by
    rw [dhat_lift, hz]; rfl)
  have hF : ∀ t, C.jump n P t ≠ 0 → ∃ h ∈ A, ∃ r ∈ z.support.image Quotient.out, h • r = t :=
    fun t ht => by
      rw [hnP] at ht
      obtain ⟨hh, hx⟩ := shift_spec (H := A) t
      exact ⟨_, hh, _, Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.2 ht), hx⟩
  have hshift : ∀ h ∈ A, ∃ k : ℚ, (∀ q, n (h • q) = n q + k) ∧ ∀ w, P (h • w) = P w + k := by
    intro h hh
    obtain ⟨k, hk, hk'⟩ := hC.connected (fun q => 1 * n (h • q) + (-1) * n q)
      (fun w => 1 * P (h • w) + (-1) * P w) (by
        rw [jump_linear]
        funext t
        have h1 := jump_smul h⁻¹ n P t (C := C)
        simp only [inv_inv] at h1
        rw [h1, hnP, lift, lift, cls_smul hh, Pi.zero_apply]
        ring)
    exact ⟨k, fun q => by have := hk q; linarith, fun w => by have := hk' w; linarith⟩
  choose χ hn hP using hshift
  let χ' : G → ℚ := fun h => if hh : h ∈ A then χ h hh else 0
  have h0 := period_eq_zero hC B htf _ hF χ' fun h hh w => by simp [χ', dif_pos hh, hP h hh w]
  have hχ : ∀ h (hh : h ∈ A), χ h hh = 0 := fun h hh => by simpa [χ', dif_pos hh] using h0 h hh
  obtain ⟨w₀⟩ := hC.nonempty_plane
  refine ⟨{w | P w ∈ ({P w₀} : Set ℚ)},
    isCut_level hC _ hF (fun h hh w => by rw [hP h hh, hχ, add_zero]) _, ⟨w₀, rfl⟩, fun he => ?_⟩
  obtain ⟨v, hv⟩ := exists_dorb_eq_jump hC hnP.symm (fun w => Set.eq_univ_iff_forall.1 he w)
    (fun h hh q => by rw [hn h hh, hχ, add_zero])
  rw [← hv] at hdeg
  exact one_ne_zero (HasDegree.eq_zero_of_dorb_eq B hdeg)

omit B in
/-- **A good lifted complex gives a plane system.** -/
theorem isPlaneSystem (htf : ∀ g : G, g ≠ 1 → ¬ IsOfFinOrder g)
    (hst : ∀ w : W, Nonempty (MulAction.stabilizer G w ≃* Multiplicative (ℤ × ℤ))) :
    IsPlaneSystem G W where
  torsion_free := htf
  stabilizer_equiv := hst
  eq_empty_or_univ H _ _ hZ := eq_empty_or_univ hC htf H hZ
  eq_or_eq_compl A e Z Z' hZ hZ' h1 h2 h3 h4 := by
    obtain ⟨B⟩ := nonempty_frame e
    exact eq_or_eq_compl hC B hZ hZ' h1 h2 h3 h4
  smul_mem_iff A e Z hZ c hc w := by
    obtain ⟨B⟩ := nonempty_frame e
    exact smul_mem_iff hC B hZ hc w
  exists_isCut A e := by
    obtain ⟨B⟩ := nonempty_frame e
    exact exists_isCut hC B htf

end Incidence

end TorusTheorem
