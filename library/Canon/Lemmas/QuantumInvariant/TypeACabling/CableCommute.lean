/-
Braids inside the cables pass through a cabled braid, also in the skein algebra.
-/
import Canon.Lemmas.QuantumInvariant.TypeACabling.BundleBraid
import Canon.Lemmas.Braid.GridPosition
import Canon.Lemmas.Braid.GammaGroup.Shift
import Canon.Lemmas.QuantumInvariant.TypeACabling.SkeinOperator
import Mathlib.Data.Finset.NoncommProd

/-!
# Braids inside the cables of a cabled braid

A braid inside the cable `a` before a cabled braid is the same braid inside that cable after it
(`QuantumInvariant.shiftHom_mul_cableBraid`).  In the skein algebra of braids the cables carry
copies `Homfly.SkeinAlgebra.shiftAlg` of the algebras on fewer strands, and under a trace one
idempotent in one slot of each cycle does as much as idempotents in all slots
(`QuantumInvariant.map_noncommProd_mul_eq`).
-/

namespace Homfly.SkeinAlgebra

variable {K : Type*} [Field K] (t x : K) {k N : ℕ}

/-- The skein algebra on `k` strands inside the one on `N` strands, from the strand `o` on. -/
noncomputable def shiftAlg (o : ℕ) (h : o + k ≤ N) :
    SkeinAlgebra K t x k →ₐ[K] SkeinAlgebra K t x N :=
  lift t x ((ofBraid t x).comp (Braid.BraidGroup.shiftHom o h)) fun i => by
    simp only [MonoidHom.comp_apply, map_inv, Braid.BraidGroup.shiftHom_σ]
    exact ofBraid_skein t x _

/-- The class of a braid moved to the strands from `o` on. -/
theorem shiftAlg_ofBraid (o : ℕ) (h : o + k ≤ N) (β : Braid.BraidGroup k) :
    shiftAlg t x o h (ofBraid t x β) = ofBraid t x (Braid.BraidGroup.shiftHom o h β) :=
  lift_ofBraid t x _ _ β

/-- An element moved by a shift commutes past a braid class as soon as the braids do. -/
theorem shiftAlg_mul_ofBraid {o o' : ℕ} (h : o + k ≤ N) (h' : o' + k ≤ N)
    {T : Braid.BraidGroup N}
    (hT : ∀ β, Braid.BraidGroup.shiftHom o h β * T = T * Braid.BraidGroup.shiftHom o' h' β)
    (u : SkeinAlgebra K t x k) :
    shiftAlg t x o h u * ofBraid t x T = ofBraid t x T * shiftAlg t x o' h' u := by
  have e : (LinearMap.mulRight K (ofBraid t x T)).comp (shiftAlg t x o h).toLinearMap =
      (LinearMap.mulLeft K (ofBraid t x T)).comp (shiftAlg t x o' h').toLinearMap :=
    QuantumInvariant.skein_linearMap_ext fun β => by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulRight_apply,
        LinearMap.mulLeft_apply, shiftAlg_ofBraid, ← map_mul, hT]
  exact LinearMap.congr_fun e u

/-- Elements moved to disjoint sets of strands commute. -/
theorem commute_shiftAlg {o o' l : ℕ} (h : o + k ≤ N) (h' : o' + l ≤ N) (hd : o + k ≤ o')
    (u : SkeinAlgebra K t x k) (u' : SkeinAlgebra K t x l) :
    Commute (shiftAlg t x o h u) (shiftAlg t x o' h' u') := by
  have key : ∀ T, Commute (shiftAlg t x o h u)
      (ofBraid t x (Braid.BraidGroup.shiftHom o' h' T)) := fun T =>
    shiftAlg_mul_ofBraid t x h h (fun β => (Braid.commute_shiftHom h h' hd β T).eq) u
  have e : (LinearMap.mulLeft K (shiftAlg t x o h u)).comp (shiftAlg t x o' h').toLinearMap =
      (LinearMap.mulRight K (shiftAlg t x o h u)).comp (shiftAlg t x o' h').toLinearMap :=
    QuantumInvariant.skein_linearMap_ext fun β => by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulRight_apply,
        LinearMap.mulLeft_apply, shiftAlg_ofBraid]
      exact (key β).eq
  exact LinearMap.congr_fun e u'

end Homfly.SkeinAlgebra

namespace Homfly

/-- The value of a closure is a trace. -/
theorem skeinTrace_mul_comm {K : Type*} [Field K] (x v s : Kˣ) (n : ℕ)
    (a b : SkeinAlgebra K (x : K)⁻¹ ((s : K) - (s : K)⁻¹) n) :
    skeinTrace x v s n (a * b) = skeinTrace x v s n (b * a) := by
  rw [skeinTrace_apply, skeinTrace_apply, map_mul (skeinToHecke x s n),
    map_mul (skeinToHecke x s n),
    HeckeAlgebraB.Induced.family_comm]

end Homfly

namespace QuantumInvariant

open Braid ArtinFamily

/-- The crossing of two bundles commutes with what commutes with the generators in it. -/
theorem commute_blockProd_of_forall {G : Type*} [Group G] {s : ℕ → G} {x : G} {m n : ℕ}
    (h : ∀ l, l + 1 < m + n → Commute x (s l)) : Commute x (ArtinFamily.blockProd s m n) := by
  induction m with
  | zero => rw [blockProd_zero_left]; exact Commute.one_right x
  | succ m ih =>
    rw [blockProd_succ_left]
    refine (ih fun l hl => h l (by omega)).mul_right (descProd_commute fun i hi => ?_)
    exact h (m + i) (by omega)

variable {n : ℕ} (s : Fin n → ℕ) {N : ℕ} (hN : ∑ a, s a = N)

/-- A braid inside a cable passes through a positive letter. -/
theorem shiftHom_mul_cableStep_true (e : Fin n ≃ Fin n) (i : Fin (n - 1)) (a : Fin n)
    (β : BraidGroup (s a)) :
    SemiconjBy (cableStep s hN e (i, true))
      (BraidGroup.shiftHom (cableOffset s (e.trans (slotSwap i)) a)
        (cableOffset_add_le hN _ _) β)
      (BraidGroup.shiftHom (cableOffset s e a) (cableOffset_add_le hN _ _) β) := by
  induction β using BraidGroup.induction_σ with
  | one => simp only [map_one, SemiconjBy.one_right]
  | mul x y hx hy => simp only [map_mul]; exact hx.mul_right hy
  | inv x hx => simp only [map_inv]; exact hx.inv_right
  | gen j =>
    have hB : cableStep s hN e (i, true) = bundleBraid s (id ∘ e.symm) N i :=
      cableStep_true s id hN e i
    have hoff : ∀ f : Fin n ≃ Fin n,
        cableOffset s f a = bundleOffset s (id ∘ f.symm) (f a) :=
      fun f => (bundleOffset_eq_cableOffset s id f a).symm
    set κ : Fin n → Fin n := id ∘ e.symm with hκ
    set p : Fin n := ⟨i.val, by omega⟩
    set q : Fin n := ⟨i.val + 1, by omega⟩
    set o := bundleOffset s κ p with ho
    have hq : bundleOffset s κ q = o + s (κ p) := bundleOffset_succ s κ p
    have hend : o + s (κ p) + s (κ q) ≤ N := by
      have := bundleOffset_add_le_sum s κ q
      rw [hq, show ∑ l, s (κ l) = N from (Equiv.sum_comp e.symm s).trans hN] at this
      exact this
    have hp' : bundleOffset s (κ ∘ slotSwap i) p = o :=
      bundleOffset_comp_slotSwap s κ i (show p.val ≠ i.val + 1 from Nat.ne_of_lt (Nat.lt_succ_self _))
    have hq' : bundleOffset s (κ ∘ slotSwap i) q = o + s (κ q) := by
      rw [show bundleOffset s (κ ∘ slotSwap i) q = bundleOffset s (κ ∘ slotSwap i) p +
          s ((κ ∘ slotSwap i) p) from bundleOffset_succ s _ p, hp']
      exact congrArg (fun x => o + s (κ x)) (Equiv.swap_apply_left _ _)
    have he' : id ∘ (e.trans (slotSwap i)).symm = κ ∘ slotSwap i := funext fun x => by
      simp [hκ, slotSwap]
    have hlt := j.isLt
    have h1 := cableOffset_add_le hN e a
    have h2 := cableOffset_add_le hN (e.trans (slotSwap i)) a
    rw [BraidGroup.shiftHom_σ, BraidGroup.shiftHom_σ,
      ← BraidGroup.σNat_of_lt (show cableOffset s (e.trans (slotSwap i)) a + j.val < N - 1 by omega),
      ← BraidGroup.σNat_of_lt (show cableOffset s e a + j.val < N - 1 by omega), hB, hoff, hoff,
      he', ← hκ, Equiv.trans_apply]
    have hsa : s a = s (κ (e a)) := by simp [hκ]
    have hrel := ((BraidGroup.σNat_rel N).shifted o).mono
      (show s (κ p) + s (κ q) - 1 ≤ N - 1 - o by omega)
    show ArtinFamily.blockProd (shift o (BraidGroup.σNat N)) (s (κ q)) (s (κ p)) * _ =
      _ * ArtinFamily.blockProd (shift o (BraidGroup.σNat N)) (s (κ q)) (s (κ p))
    rcases eq_or_ne (e a) p with hc | hc
    · rw [hc, show slotSwap i p = q from Equiv.swap_apply_left _ _, hq', ← ho]
      have := hrel.mul_blockProd' (m := s (κ q)) (n := s (κ p)) (i := j.val)
        (by have : s a = s (κ p) := hsa.trans (congrArg (fun l => s (κ l)) hc); omega) (by omega)
      simpa only [shift_apply, Nat.add_assoc] using this.symm
    rcases eq_or_ne (e a) q with hc' | hc'
    · rw [hc', show slotSwap i q = p from Equiv.swap_apply_right _ _, hp', hq]
      have := hrel.mul_blockProd (m := s (κ q)) (n := s (κ p)) (i := j.val)
        (by have : s a = s (κ q) := hsa.trans (congrArg (fun l => s (κ l)) hc'); omega) (by omega)
      simpa only [shift_apply, Nat.add_assoc] using this.symm
    · rw [show slotSwap i (e a) = e a from Equiv.swap_apply_of_ne_of_ne hc hc',
        bundleOffset_comp_slotSwap s κ i fun h => hc' (Fin.ext h)]
      refine ((commute_blockProd_of_forall fun l hl => ?_).symm).eq
      have hne : (e a).val ≠ i.val := fun h => hc (Fin.ext h)
      have hne' : (e a).val ≠ i.val + 1 := fun h => hc' (Fin.ext h)
      have hb := bundleOffset_add_le_sum s κ (e a)
      rw [show ∑ l, s (κ l) = N from (Equiv.sum_comp e.symm s).trans hN] at hb
      refine (BraidGroup.σNat_rel N).commute (by omega) (by omega) ?_
      rcases lt_or_gt_of_ne hne with h | h
      · have hb' := bundleOffset_add_le s κ (j := e a) (l := p.val) h
        left
        omega
      · have hb' := bundleOffset_add_le s κ (j := q) (l := (e a).val)
          (show i.val + 1 < (e a).val by omega)
        rw [hq] at hb'
        right
        omega

/-- **A braid inside a cable passes through a cabled braid.** -/
theorem shiftHom_mul_cableBraid : ∀ (w : List (Fin (n - 1) × Bool)) (e : Fin n ≃ Fin n) (a : Fin n)
    (β : BraidGroup (s a)),
    SemiconjBy (cableBraid s hN w e)
      (BraidGroup.shiftHom (cableOffset s (e.trans (strandPerm w)) a)
        (cableOffset_add_le hN _ _) β)
      (BraidGroup.shiftHom (cableOffset s e a) (cableOffset_add_le hN _ _) β) := by
  intro w
  induction w with
  | nil =>
    intro e a β
    exact SemiconjBy.one_left _
  | cons l w ih =>
    intro e a β
    obtain ⟨i, b⟩ := l
    have he : e.trans (strandPerm ((i, b) :: w)) = (e.trans (slotSwap i)).trans (strandPerm w) :=
      Equiv.ext fun x => rfl
    simp only [he]
    refine SemiconjBy.mul_left ?_ (ih (e.trans (slotSwap i)) a β)
    cases b with
    | true => exact shiftHom_mul_cableStep_true s hN e i a β
    | false =>
      have hee : (e.trans (slotSwap i)).trans (slotSwap i) = e := Equiv.ext fun x => by
        simp [slotSwap]
      have h := shiftHom_mul_cableStep_true s hN (e.trans (slotSwap i)) i a β
      simp only [hee] at h
      rw [show cableStep s hN e (i, false) = (cableStep s hN (e.trans (slotSwap i)) (i, true))⁻¹ by
        rw [cableStep, cableStep, cond_false, cond_true, hee]]
      exact h.inv_symm_left

/-- When the cables of a cycle are equally wide, the cable at the end of the strand `a` begins
where the cable of the slot that it ends in begins. -/
theorem cableOffset_trans_strandPerm (w : List (Fin (n - 1) × Bool))
    (hs : ∀ a, s (strandPerm w a) = s a) (a : Fin n) :
    cableOffset s ((Equiv.refl _).trans (strandPerm w)) a =
      cableOffset s (Equiv.refl _) (strandPerm w a) := by
  have hκ : s ∘ (strandPerm w).symm = s := funext fun l =>
    ((hs _).symm.trans (congrArg s ((strandPerm w).apply_symm_apply l)))
  have h1 := bundleOffset_eq_cableOffset (id : ℕ → ℕ) s
    ((Equiv.refl _).trans (strandPerm w)) a
  have h2 := bundleOffset_eq_cableOffset (id : ℕ → ℕ) s (Equiv.refl _) (strandPerm w a)
  simp only [id_eq] at h1 h2
  rw [← h1, ← h2, Equiv.refl_trans, hκ]
  rfl

/-- **One idempotent in each cycle.**  For commuting idempotents that a permutation carries
through `T`, a trace sees only the ones at points that meet every cycle. -/
theorem map_noncommProd_mul_eq {A M : Type*} [Monoid A] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (tr : A → M) (htr : ∀ a b, tr (a * b) = tr (b * a)) (T : A) (y : ι → A)
    (hc : Pairwise fun a b => Commute (y a) (y b)) (hy : ∀ a, y a * y a = y a)
    (π : Equiv.Perm ι) (hT : ∀ a, y a * T = T * y (π a)) (R : Finset ι)
    (hR : ∀ a, ∃ r ∈ R, π.SameCycle r a) :
    tr (Finset.univ.noncommProd y (hc.set_pairwise _) * T) =
      tr (R.noncommProd y (hc.set_pairwise _) * T) := by
  suffices key : ∀ S : Finset ι, R ⊆ S → (∀ a ∈ S, a ∉ R → π a ∈ S) →
      tr (S.noncommProd y (hc.set_pairwise _) * T) =
        tr (R.noncommProd y (hc.set_pairwise _) * T) from
    key _ (Finset.subset_univ _) fun _ _ _ => Finset.mem_univ _
  intro S
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ k ih =>
    intro hRS hS
    by_cases hne : S = R
    · rw [hne]
    obtain ⟨a, ha, haR, hprev⟩ : ∃ a ∈ S, a ∉ R ∧ (π⁻¹ a ∈ S → π⁻¹ a ∈ R) := by
      by_contra hcon
      push Not at hcon
      obtain ⟨a, haS, haR⟩ : ∃ a ∈ S, a ∉ R := by
        by_contra h
        push Not at h
        exact hne (Finset.Subset.antisymm h hRS)
      have hall : ∀ k : ℕ, (π⁻¹ ^ k) a ∈ S ∧ (π⁻¹ ^ k) a ∉ R := by
        intro k
        induction k with
        | zero => exact ⟨haS, haR⟩
        | succ k hk => rw [pow_succ', Equiv.Perm.mul_apply]; exact hcon _ hk.1 hk.2
      obtain ⟨r, hr, hra⟩ := hR a
      obtain ⟨k, hk⟩ := (Equiv.Perm.sameCycle_inv.2 hra.symm).exists_nat_pow_eq
      exact (hall k).2 (hk ▸ hr)
    have hπa : π a ∈ S.erase a := by
      refine Finset.mem_erase.2 ⟨fun h => ?_, hS a ha haR⟩
      obtain ⟨r, hr, hra⟩ := hR a
      exact haR ((hra.symm.eq_of_left h) ▸ hr)
    have hsplit : S.noncommProd y (hc.set_pairwise _) =
        (S.erase a).noncommProd y (hc.set_pairwise _) * y a :=
      (Finset.noncommProd_erase_mul S ha y (hc.set_pairwise _)).symm
    have habs : y (π a) * (S.erase a).noncommProd y (hc.set_pairwise _) =
        (S.erase a).noncommProd y (hc.set_pairwise _) := by
      rw [← Finset.mul_noncommProd_erase (S.erase a) hπa y (hc.set_pairwise _), ← mul_assoc,
        hy]
    rw [hsplit, mul_assoc, hT, ← mul_assoc, htr, ← mul_assoc, habs]
    refine ih _ (hn ▸ Finset.card_erase_lt_of_mem ha) _ rfl
      (fun r hr => Finset.mem_erase.2 ⟨fun h => haR (h ▸ hr), hRS hr⟩) fun b hb hbR => ?_
    obtain ⟨hba, hbS⟩ := Finset.mem_erase.1 hb
    refine Finset.mem_erase.2 ⟨fun h => hbR ?_, hS b hbS hbR⟩
    have : π⁻¹ a = b := by rw [← h]; simp
    exact this ▸ hprev (this ▸ hbS)

end QuantumInvariant
