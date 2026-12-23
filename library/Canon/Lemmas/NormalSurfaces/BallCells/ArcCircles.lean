/-
Arcs with two at each end make circles.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Topology.UnitInterval

/-!
# Circles made of arcs

Finitely many arcs which meet in their ends only, each end being an end of exactly two of them,
are disjoint circles.

* `NormalSurfaces.exists_circles_of_arcs`: the circles.

This file contains lemmas and auxiliary definitions only.
-/

open Set Topology

namespace NormalSurfaces

variable {X κ : Type*} [TopologicalSpace X]

/-- The start of an arc run through forwards, or backwards. -/
def arcEnd (e : κ → unitInterval → X) (d : κ × Bool) : X := e d.1 (bif d.2 then 1 else 0)

/-- An arc run through forwards, or backwards. -/
noncomputable def arcPath (e : κ → unitInterval → X) (d : κ × Bool) (s : ℝ) : X :=
  e d.1 (Set.projIcc 0 1 zero_le_one (bif d.2 then 1 - s else s))

/-- The arcs of an orbit, one to each unit of the parameter. -/
noncomputable def chainPath (e : κ → unitInterval → X) (σ : Equiv.Perm (κ × Bool)) (d : κ × Bool)
    (t : ℝ) : X :=
  arcPath e ((σ ^ ⌊t⌋) d) (Int.fract t)

variable {e : κ → unitInterval → X}

omit [TopologicalSpace X] in
/-- An oriented arc begins at its start. -/
theorem arcPath_zero (d : κ × Bool) : arcPath e d 0 = arcEnd e d := by
  obtain ⟨k, _ | _⟩ := d <;> simp [arcPath, arcEnd, Set.projIcc_left, Set.projIcc_right]

omit [TopologicalSpace X] in
/-- An oriented arc stops at the start of the reversed one. -/
theorem arcPath_one (d : κ × Bool) : arcPath e d 1 = arcEnd e (d.1, !d.2) := by
  obtain ⟨k, _ | _⟩ := d <;> simp [arcPath, arcEnd, Set.projIcc_left, Set.projIcc_right]

/-- An oriented arc is continuous. -/
theorem continuous_arcPath (hc : ∀ k, Continuous (e k)) (d : κ × Bool) :
    Continuous (arcPath e d) := by
  obtain ⟨k, _ | _⟩ := d <;> unfold arcPath <;> simp only [cond_true, cond_false]
  · exact (hc k).comp continuous_projIcc
  · exact (hc k).comp (continuous_projIcc.comp (continuous_const.sub continuous_id))

omit [TopologicalSpace X] in
/-- An oriented arc fills its arc. -/
theorem image_arcPath (d : κ × Bool) : arcPath e d '' Icc 0 1 = range (e d.1) := by
  refine Subset.antisymm (image_subset_iff.2 fun s _ => mem_range_self _) ?_
  rintro _ ⟨u, rfl⟩
  refine ⟨bif d.2 then 1 - (u : ℝ) else u, ?_, ?_⟩
  · cases d.2 <;> simp only [cond_true, cond_false, mem_Icc] <;>
      constructor <;> linarith [u.2.1, u.2.2]
  · unfold arcPath
    cases d.2 <;> simp [Set.projIcc_val]

omit [TopologicalSpace X] in
/-- An oriented arc has no double point. -/
theorem injOn_arcPath (hinj : ∀ k, Function.Injective (e k)) (d : κ × Bool) :
    InjOn (arcPath e d) (Icc 0 1) := by
  intro s hs t ht h
  have h' := hinj d.1 h
  cases hd : d.2 <;> simp only [hd, cond_true, cond_false] at h'
  · rw [projIcc_of_mem _ hs, projIcc_of_mem _ ht] at h'
    exact congrArg Subtype.val h'
  · rw [projIcc_of_mem _ ⟨by linarith [hs.2], by linarith [hs.1]⟩,
      projIcc_of_mem _ ⟨by linarith [ht.2], by linarith [ht.1]⟩] at h'
    have h'' : 1 - s = 1 - t := congrArg Subtype.val h'
    linarith

section Perm

variable {α : Type*} {f m : Equiv.Perm α} (hf2 : f * f = 1) (hm2 : m * m = 1)
include hf2 hm2

/-- Of two involutions the first reverses the powers of their product. -/
private theorem involution_conj_zpow (i : ℤ) (d : α) :
    f (((m * f) ^ i) d) = ((m * f) ^ (-i)) (f d) := by
  have h1 : f * (m * f) = (m * f)⁻¹ * f := by
    rw [eq_inv_mul_iff_mul_eq]
    calc m * f * (f * (m * f)) = m * (f * f) * (m * f) := by simp only [mul_assoc]
      _ = (m * m) * f := by rw [hf2, mul_one, mul_assoc]
      _ = f := by rw [hm2, one_mul]
  have h2 : SemiconjBy f (m * f) (m * f)⁻¹ := h1
  exact congrArg (fun π : Equiv.Perm α => π d)
    (show f * (m * f) ^ i = (m * f) ^ (-i) * f by rw [← inv_zpow', (h2.zpow_right i).eq])

/-- No orbit of the product of two involutions without fixed points joins a point and its
image under the first. -/
private theorem zpow_apply_ne_involution (hfne : ∀ d, f d ≠ d) (hmne : ∀ d, m d ≠ d) (d : α)
    (i : ℤ) : ((m * f) ^ i) d ≠ f d := by
  intro h
  set σ := m * f with hσ
  have hconj' := involution_conj_zpow hf2 hm2
  rcases Int.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · refine hfne ((σ ^ j) d) ?_
    rw [hconj', ← h, ← Equiv.Perm.mul_apply, ← zpow_add, show -j + (j + j) = j by ring]
  · refine hmne ((σ ^ j) d |> f) ?_
    have e1 : f ((σ ^ (j + 1)) d) = (σ ^ j) d := by
      rw [hconj', ← h, ← Equiv.Perm.mul_apply, ← zpow_add,
        show -(j + 1) + (2 * j + 1) = j by ring]
    calc m (f ((σ ^ j) d)) = (σ ^ (j + 1)) d := by
          rw [add_comm, zpow_add, zpow_one]; rfl
      _ = f (f ((σ ^ (j + 1)) d)) := (congrArg (fun π : Equiv.Perm _ => π _) hf2).symm
      _ = f ((σ ^ j) d) := by rw [e1]

end Perm

omit [TopologicalSpace X] in
/-- An arc parameter which is an end and is not one is zero. -/
private theorem eq_zero_of_projIcc_end (w : κ × Bool) (r : ℝ)
    (hw : Set.projIcc 0 1 zero_le_one (bif w.2 then 1 - r else r) = 0 ∨
      Set.projIcc 0 1 zero_le_one (bif w.2 then 1 - r else r) = 1)
    (h0 : 0 ≤ r) (h1 : r < 1) : r = 0 := by
  cases hw2 : w.2 <;> simp only [hw2, cond_true, cond_false] at hw
  · rw [projIcc_of_mem _ ⟨h0, h1.le⟩] at hw
    rcases hw with e' | e' <;> have := congrArg Subtype.val e' <;> simp at this <;>
      linarith
  · rw [projIcc_of_mem _ ⟨by linarith, by linarith⟩] at hw
    rcases hw with e' | e' <;> have := congrArg Subtype.val e' <;> simp at this <;>
      linarith

variable {σ : Equiv.Perm (κ × Bool)}

omit [TopologicalSpace X] in
/-- On a unit interval the chain runs through one arc. -/
private theorem chainPath_eqOn (hnext : ∀ d, arcPath e d 1 = arcPath e (σ d) 0) (d : κ × Bool)
    (i : ℤ) : EqOn (chainPath e σ d) (fun t => arcPath e ((σ ^ i) d) (t - i))
      (Icc (i : ℝ) (i + 1)) := by
  intro t ht
  rcases ht.2.eq_or_lt with rfl | hlt
  · show chainPath e σ d _ = arcPath e _ _
    rw [chainPath, show (i : ℝ) + 1 = ((i + 1 : ℤ) : ℝ) by push_cast; ring, Int.floor_intCast,
      Int.fract_intCast, show ((i + 1 : ℤ) : ℝ) - i = 1 by push_cast; ring, hnext,
      add_comm i 1, zpow_add, zpow_one]
    rfl
  · have hi : ⌊t⌋ = i := Int.floor_eq_iff.2 ⟨ht.1, hlt⟩
    show chainPath e σ d t = arcPath e _ _
    rw [chainPath, hi, Int.fract, hi]

/-- The chain of arcs is continuous. -/
private theorem continuous_chainPath (hc : ∀ k, Continuous (e k))
    (hnext : ∀ d, arcPath e d 1 = arcPath e (σ d) 0) (d : κ × Bool) :
    Continuous (chainPath e σ d) := by
  have hlf : LocallyFinite fun i : ℤ => Icc (i : ℝ) (i + 1) := fun x => by
    refine ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith),
      (finite_Icc (⌊x⌋ - 3) (⌊x⌋ + 3)).subset ?_⟩
    rintro i ⟨y, hy, hy'⟩
    have h1 := Int.floor_le x
    have h2 := Int.lt_floor_add_one x
    constructor <;> rw [← @Int.cast_le ℝ] <;> push_cast <;>
      linarith [hy.1, hy.2, hy'.1, hy'.2]
  refine hlf.continuous (eq_univ_of_forall fun t => mem_iUnion.2 ⟨⌊t⌋, Int.floor_le t,
    (Int.lt_floor_add_one t).le⟩) (fun i => isClosed_Icc) fun i => ?_
  exact ((continuous_arcPath hc _).comp
    (continuous_id.sub continuous_const)).continuousOn.congr (chainPath_eqOn hnext d i)

omit [TopologicalSpace X] in
/-- The chain fills the arcs of its orbit. -/
private theorem range_chainPath (hnext : ∀ d, arcPath e d 1 = arcPath e (σ d) 0) (d : κ × Bool) :
    range (chainPath e σ d) = ⋃ i : ℤ, range (e ((σ ^ i) d).1) := by
  refine Subset.antisymm ?_ (iUnion_subset fun i => ?_)
  · rintro _ ⟨t, rfl⟩
    exact mem_iUnion.2 ⟨⌊t⌋, mem_range_self _⟩
  · rw [← image_arcPath]
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨(i : ℝ) + s, ?_⟩
    refine (chainPath_eqOn hnext d i ⟨by linarith [hs.1], by linarith [hs.2]⟩).trans ?_
    simp

section Orbit

variable {f m : Equiv.Perm (κ × Bool)} (hσ : σ = m * f) (hf : ∀ d : κ × Bool, f d = (d.1, !d.2))
  (huniq : ∀ d d', d' ≠ d ∧ arcEnd e d' = arcEnd e d → d' = m d)
  (hoff : ∀ k l, k ≠ l → ∀ s t, e k s = e l t → (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1))
include hσ hf huniq hoff

omit [TopologicalSpace X] in
/-- A chain has no double point within its period. -/
private theorem injOn_chainPath (hinj : ∀ k, Function.Injective (e k))
    (hne : ∀ d (i : ℤ), (σ ^ i) d ≠ f d) (d : κ × Bool) {n : ℕ}
    (hinjn : ∀ i j : ℤ, 0 ≤ i → i < n → 0 ≤ j → j < n → (σ ^ i) d = (σ ^ j) d → i = j) :
    InjOn (chainPath e σ d) (Ico 0 (n : ℝ)) := by
  intro s hs t ht h
  have hb : ∀ {u}, u ∈ Ico 0 (n : ℝ) → 0 ≤ ⌊u⌋ ∧ ⌊u⌋ < (n : ℤ) := fun hu =>
    ⟨Int.floor_nonneg.2 hu.1, Int.floor_lt.2 (by exact_mod_cast hu.2)⟩
  have hfr : ∀ u : ℝ, Int.fract u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩
  change arcPath e _ _ = arcPath e _ _ at h
  have key : (σ ^ ⌊s⌋) d = (σ ^ ⌊t⌋) d := by
    set u := (σ ^ ⌊s⌋) d
    set v := (σ ^ ⌊t⌋) d
    have hv : v = (σ ^ (⌊t⌋ - ⌊s⌋)) u := by
      rw [← Equiv.Perm.mul_apply, ← zpow_add, sub_add_cancel]
    by_cases huv : u.1 = v.1
    · by_contra hne'
      refine hne u (⌊t⌋ - ⌊s⌋) (hv.symm.trans ?_)
      rw [hf]
      refine Prod.ext huv.symm ?_
      rcases Bool.eq_or_eq_not v.2 u.2 with e' | e'
      · exact absurd (Prod.ext huv e'.symm) hne'
      · exact e'
    · obtain ⟨h1, h2⟩ := hoff _ _ huv _ _ h
      rw [eq_zero_of_projIcc_end u _ h1 (Int.fract_nonneg s) (Int.fract_lt_one s),
        eq_zero_of_projIcc_end v _ h2 (Int.fract_nonneg t) (Int.fract_lt_one t), arcPath_zero,
        arcPath_zero] at h
      exfalso
      have hvm : v = m u := huniq u v ⟨fun e' => huv (e' ▸ rfl), h.symm⟩
      refine hne u (⌊t⌋ - ⌊s⌋ - 1) ?_
      have hinv : (σ ^ (-1 : ℤ)) v = f u := by
        rw [hvm, zpow_neg_one, Equiv.Perm.inv_eq_iff_eq]
        rw [hσ, Equiv.Perm.mul_apply, hf, hf, Bool.not_not]
      rw [sub_eq_neg_add (⌊t⌋ - ⌊s⌋), zpow_add, Equiv.Perm.mul_apply, ← hv, hinv]
  have hij := hinjn _ _ (hb hs).1 (hb hs).2 (hb ht).1 (hb ht).2 key
  rw [key] at h
  have := injOn_arcPath hinj _ (hfr s) (hfr t) h
  rw [← Int.floor_add_fract s, ← Int.floor_add_fract t, hij, this]

omit [TopologicalSpace X] in
/-- Orbits of arcs that meet are equal. -/
private theorem orbit_eq_of_meet (hconj' : ∀ (i : ℤ) d, f ((σ ^ i) d) = (σ ^ (-i)) (f d))
    {d d' : κ × Bool}
    (h : ((⋃ i : ℤ, range (e ((σ ^ i) d).1)) ∩ ⋃ i : ℤ, range (e ((σ ^ i) d').1)).Nonempty) :
    (⋃ i : ℤ, range (e ((σ ^ i) d).1)) = ⋃ i : ℤ, range (e ((σ ^ i) d').1) := by
  set C : κ × Bool → Set X := fun d => ⋃ i : ℤ, range (e ((σ ^ i) d).1)
  show C d = C d'
  have hshift : ∀ d (j : ℤ), C ((σ ^ j) d) = C d := fun d j => by
    refine Subset.antisymm (iUnion_subset fun i => ?_) (iUnion_subset fun i => ?_)
    · rw [← Equiv.Perm.mul_apply, ← zpow_add]
      exact subset_iUnion (fun i : ℤ => range (e ((σ ^ i) d).1)) (i + j)
    · refine subset_trans ?_ (subset_iUnion (fun l : ℤ => range (e ((σ ^ l) ((σ ^ j) d)).1))
        (i - j))
      rw [← Equiv.Perm.mul_apply, ← zpow_add, sub_add_cancel]
  have hrev : ∀ d, C (f d) = C d := fun d => by
    refine Subset.antisymm (iUnion_subset fun i => ?_) (iUnion_subset fun i => ?_)
    · rw [show (σ ^ i) (f d) = f ((σ ^ (-i)) d) by rw [hconj', neg_neg], hf]
      exact subset_iUnion (fun i : ℤ => range (e ((σ ^ i) d).1)) (-i)
    · refine subset_trans ?_ (subset_iUnion (fun l : ℤ => range (e ((σ ^ l) (f d)).1)) (-i))
      rw [← hconj', hf]
  have harc : ∀ {d k}, range (e k) ⊆ C d → ∀ b, (∃ i : ℤ, ((σ ^ i) d).1 = k) →
      C (k, b) = C d := by
    rintro d k - b ⟨i, rfl⟩
    rcases Bool.eq_or_eq_not b ((σ ^ i) d).2 with e' | e'
    · rw [show (((σ ^ i) d).1, b) = (σ ^ i) d from Prod.ext rfl e', hshift]
    · rw [show (((σ ^ i) d).1, b) = f ((σ ^ i) d) by
        rw [hf]; exact Prod.ext rfl e', hrev, hshift]
  obtain ⟨x, hx, hx'⟩ := h
  obtain ⟨i, s, hs⟩ := mem_iUnion.1 hx
  obtain ⟨j, t, ht⟩ := mem_iUnion.1 hx'
  set k := ((σ ^ i) d).1
  set l := ((σ ^ j) d').1
  have hk := fun b => harc (d := d) (k := k) (subset_iUnion_of_subset i subset_rfl) b ⟨i, rfl⟩
  have hl := fun b => harc (d := d') (k := l) (subset_iUnion_of_subset j subset_rfl) b ⟨j, rfl⟩
  by_cases hkl : k = l
  · rw [← hk true, ← hl true, hkl]
  obtain ⟨h1, h2⟩ := hoff k l hkl s t (hs.trans ht.symm)
  obtain ⟨b, rfl⟩ : ∃ b : Bool, s = bif b then 1 else 0 := by
    rcases h1 with rfl | rfl
    exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
  obtain ⟨b', rfl⟩ : ∃ b : Bool, t = bif b then 1 else 0 := by
    rcases h2 with rfl | rfl
    exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
  have hlb : ((l, b') : κ × Bool) = m (k, b) :=
    huniq (k, b) (l, b') ⟨fun e' => hkl (congrArg Prod.fst e').symm, ht.trans hs.symm⟩
  rw [← hk b, ← hl b', hlb, ← hrev (k, b)]
  have : m (k, b) = (σ ^ (1 : ℤ)) (f (k, b)) := by
    rw [zpow_one, hσ, Equiv.Perm.mul_apply, hf, hf, Bool.not_not]
  rw [this, hshift]

end Orbit

/-- **Arcs with two at each end make disjoint circles.** -/
theorem exists_circles_of_arcs [Finite κ] (hc : ∀ k, Continuous (e k))
    (hinj : ∀ k, Function.Injective (e k))
    (hoff : ∀ k l, k ≠ l → ∀ s t, e k s = e l t → (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1))
    (hends : ∀ d : κ × Bool, ∃! d', d' ≠ d ∧ arcEnd e d' = arcEnd e d) :
    ∃ (m : ℕ) (Γ : Fin m → Set X),
      (∀ i, ∃ γ : Circle → X, Continuous γ ∧ Function.Injective γ ∧ range γ = Γ i) ∧
        (Pairwise fun i j => Disjoint (Γ i) (Γ j)) ∧ ⋃ i, Γ i = ⋃ k, range (e k) := by
  classical
  choose mate hmate huniq using hends
  have hmm : Function.Involutive mate := fun d =>
    (huniq (mate d) d ⟨(hmate d).1.symm, (hmate d).2.symm⟩).symm
  have hflip : Function.Involutive fun d : κ × Bool => (d.1, !d.2) := fun d => by simp
  set f : Equiv.Perm (κ × Bool) := hflip.toPerm _
  set m : Equiv.Perm (κ × Bool) := hmm.toPerm _
  set σ : Equiv.Perm (κ × Bool) := m * f
  have hfne : ∀ d, f d ≠ d := fun d h => by
    have := congrArg Prod.snd h
    exact Bool.not_ne_self d.2 this
  have hmne : ∀ d, m d ≠ d := fun d => (hmate d).1
  have hf2 : f * f = 1 := Equiv.ext hflip
  have hm2 : m * m = 1 := Equiv.ext hmm
  have hne := zpow_apply_ne_involution hf2 hm2 hfne hmne
  have hperiod : ∀ d, ∃ n : ℕ, 0 < n ∧ (σ ^ (n : ℤ)) d = d ∧
      ∀ i j : ℤ, 0 ≤ i → i < n → 0 ≤ j → j < n → (σ ^ i) d = (σ ^ j) d → i = j := by
    intro d
    have hmem : d ∈ Function.periodicPts σ :=
      σ.injective.mem_periodicPts d
    refine ⟨Function.minimalPeriod σ d, Function.minimalPeriod_pos_of_mem_periodicPts hmem, ?_,
      fun i j hi hi' hj hj' h => ?_⟩
    · rw [zpow_natCast, Equiv.Perm.coe_pow]
      exact Function.iterate_minimalPeriod
    · lift i to ℕ using hi
      lift j to ℕ using hj
      rw [zpow_natCast, zpow_natCast, Equiv.Perm.coe_pow, Equiv.Perm.coe_pow] at h
      exact_mod_cast (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
        (by exact_mod_cast hi') (by exact_mod_cast hj')).1 h
  have hnext : ∀ d, arcPath e d 1 = arcPath e (σ d) 0 := fun d => by
    rw [arcPath_one, arcPath_zero]
    exact (hmate (f d)).2.symm
  set C : κ × Bool → Set X := fun d => ⋃ i : ℤ, range (e ((σ ^ i) d).1)
  have hcircle : ∀ d, ∃ γ : Circle → X, Continuous γ ∧ Function.Injective γ ∧ range γ = C d := by
    intro d
    obtain ⟨n, hn, hnd, hinjn⟩ := hperiod d
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hper : Function.Periodic (chainPath e σ d) (n : ℝ) := fun t => by
      show chainPath e σ d (t + n) = chainPath e σ d t
      rw [chainPath, chainPath, Int.floor_add_natCast, Int.fract_add_natCast, zpow_add,
        Equiv.Perm.mul_apply, hnd]
    have hinjF := injOn_chainPath (e := e) rfl (fun _ => rfl) huniq hoff hinj hne d hinjn
    have : Fact (0 < (n : ℝ)) := ⟨hn'⟩
    refine ⟨hper.lift ∘ (AddCircle.homeomorphCircle hn'.ne').symm,
      (continuous_quot_lift _ (continuous_chainPath hc hnext d)).comp (Homeomorph.continuous _),
      Function.Injective.comp ?_ (Homeomorph.injective _), ?_⟩
    · intro x y hxy
      obtain ⟨s, hs, rfl⟩ := (AddCircle.eq_coe_Ico x)
      obtain ⟨t, ht, rfl⟩ := (AddCircle.eq_coe_Ico y)
      rw [hper.lift_coe, hper.lift_coe] at hxy
      rw [hinjF hs ht hxy]
    · rw [(Homeomorph.surjective _).range_comp,
        show C d = range (chainPath e σ d) from (range_chainPath hnext d).symm]
      exact (QuotientAddGroup.mk_surjective.range_comp _).symm
  -- circles that meet are equal
  have hmeet : ∀ d d', (C d ∩ C d').Nonempty → C d = C d' := fun d d' =>
    orbit_eq_of_meet (e := e) rfl (fun _ => rfl) huniq hoff (involution_conj_zpow hf2 hm2)
  obtain ⟨N', ⟨φ⟩⟩ := Finite.exists_equiv_fin (range C)
  refine ⟨N', fun i => (φ.symm i).1, fun i => ?_, fun i j hij => ?_, ?_⟩
  · obtain ⟨d, hd⟩ := (φ.symm i).2
    show ∃ γ : Circle → X, _ ∧ _ ∧ range γ = (φ.symm i).1
    rw [← hd]
    exact hcircle d
  · refine not_not.1 fun hd => hij (φ.symm.injective (Subtype.ext ?_))
    obtain ⟨d, hd1⟩ := (φ.symm i).2
    obtain ⟨d', hd2⟩ := (φ.symm j).2
    rw [← hd1, ← hd2]
    refine hmeet d d' (not_disjoint_iff_nonempty_inter.1 ?_)
    rwa [hd1, hd2]
  · refine Subset.antisymm (iUnion_subset fun i => ?_) (iUnion_subset fun k => ?_)
    · obtain ⟨d, hd⟩ := (φ.symm i).2
      rw [← hd]
      exact iUnion_subset fun j => subset_iUnion (fun k => range (e k)) _
    · refine subset_iUnion_of_subset (φ ⟨C (k, false), mem_range_self _⟩) ?_
      rw [Equiv.symm_apply_apply]
      exact subset_iUnion_of_subset 0 subset_rfl

end NormalSurfaces
