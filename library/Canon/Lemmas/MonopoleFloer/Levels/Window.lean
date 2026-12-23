/-
Counting the generators of one action.
-/
import Canon.Lemmas.MonopoleFloer.Levels.Counterpart
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Counting the generators of one action

Two complexes that are close and have the same matrix have equally many generators of a given action
in each degree, if no other generator has nearly this action.

## Main results

* `MonopoleFloer.LevelComplex.IsCounterpart.ncard_eq`
-/

open Finsupp

namespace MonopoleFloer.LevelComplex.IsCounterpart

variable {N : ℕ} {R : Type*} [CommRing R] {G : Type*} {A : G → ℝ} {n n' : G → G → R} {a c η b ρ : ℝ}
  {S : Set ℤ} {k : ℤ} {d d' : G → ZMod N} {K K' : LevelComplex N R} {w : G → K.Generator}
  {w' : G → K'.Generator} {ε ε' : G → Rˣ}

/-- A generator of low level is the counterpart of one of nearly the same action. -/
theorem exists_abs_le (hK : IsCounterpart A n d S a η K w ε) (hk : k ∈ S) {x : K.Generator}
    (hx : K.degree x = k) (h : K.level x k ≤ a - η) :
    ∃ m, A m ≤ a ∧ w m = x ∧ |K.level x k - A m| ≤ η := by
  obtain ⟨m, hm, rfl⟩ := hK.exists_eq hk hx h
  exact ⟨m, hm, rfl, hK.abs_level_sub_le hm hk ((hK.degree_eq hm).symm.trans hx)⟩

variable [Nontrivial R]

private theorem ncard_le (hA : ∀ b, {m | A m ≤ b}.Finite) (hn : ∀ p m, n p m ≠ 0 → A m < A p)
    (hη : 0 ≤ η) (hρ : 6 * η < ρ) (hb : ∀ m, A m ≠ b → ρ < |A m - b|) (ha : b + ρ ≤ a)
    (hc : b + ρ ≤ c) (hk : k ∈ S) (hk' : k - 1 ∈ S) (hk'' : k + 1 ∈ S)
    (hK : IsCounterpart A n d S a η K w ε) (hK' : IsCounterpart A n' d' S a η K' w' ε')
    (h : IsClose S c η K K') :
    {m | A m = b ∧ d m = k}.ncard ≤ {m | A m = b ∧ d' m = k}.ncard := by
  obtain ⟨F, F', H, -, hF, hF', hH, -⟩ := h
  have hb' {m : G} (hm : A m ≠ b) (hm' : A m ≤ b + ρ) : A m < b - ρ := by
    obtain h | h := lt_abs.1 (hb m hm) <;> linarith
  have hfin (d : G → ZMod N) : {m | A m = b ∧ d m = k}.Finite :=
    (hA b).subset fun m hm => hm.1.le
  let _ := (hfin d).fintype
  let _ := (hfin d').fintype
  let ι : ({m | A m = b ∧ d m = k} →₀ R) →ₗ[R] (K.Generator →₀ R) :=
    lmapDomain R R fun m => w m
  let π : (K'.Generator →₀ R) →ₗ[R] ({m | A m = b ∧ d' m = k} → R) :=
    LinearMap.pi fun m => lapply (w' m)
  have hi : Function.Injective (π ∘ₗ F ∘ₗ ι) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hwa (m : {m | A m = b ∧ d m = k}) : A m ≤ a := m.2.1.le.trans (by linarith)
    have hwi {m m' : {m | A m = b ∧ d m = k}} (e : w m = w m') : m = m' :=
      Subtype.ext (hK.injOn (hwa m) (hwa m') e)
    have hx0 (m : {m | A m = b ∧ d m = k}) : ι x (w m) = x m :=
      mapDomain_apply (fun _ _ => hwi) x m
    have hw (m : {m | A m = b ∧ d m = k}) : K.degree (w m) = k :=
      (hK.degree_eq (hwa m)).trans m.2.2
    have hw' (m : {m | A m = b ∧ d m = k}) : |K.level (w m) k - b| ≤ η := by
      have h := hK.abs_level_sub_le (hwa m) hk m.2.2
      rwa [m.2.1] at h
    have hz (m : {m | A m = b ∧ d m = k}) {e : ℝ} (he : e < b - η) {z}
        (hz : z ∈ K.chainsBelow k e) : z (w m) = 0 :=
      notMem_support_iff.1 fun h => by
        have h1 := (hz h).2
        have h2 := neg_le_of_abs_le (hw' m)
        linarith
    -- the levels of the chain, of its image and of its boundary
    have h1 : ι x ∈ K.chainsBelow k (b + η) := fun y hy => by
      classical
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 (mapDomain_support hy)
      exact ⟨hw m, by linarith [le_of_abs_le (hw' m)]⟩
    have h2 : F (ι x) ∈ K'.chainsBelow k (b - ρ + η) := fun y hy => by
      obtain ⟨h2, h3⟩ := hF.mem_chainsBelow hk (by linarith) h1 hy
      obtain ⟨m, hm, rfl, h4⟩ := hK'.exists_abs_le hk h2 (by linarith)
      have h5 := abs_le.1 h4
      refine ⟨h2, ?_⟩
      by_cases hmb : A m = b
      · refine absurd ?_ (mem_support_iff.1 hy)
        exact congrFun hx ⟨m, hmb, (hK'.degree_eq hm).symm.trans h2⟩
      · linarith [hb' hmb (by linarith)]
    have h3 := hF'.mem_chainsBelow hk (by linarith) h2
    have h4 (x) : K.differential (ι x) ∈ K.chainsBelow (k - 1) (b - ρ + η) := by
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy =>
        rw [map_add, map_add]
        exact add_mem hx hy
      | single m r =>
        have h : ι (single m r) = r • single (w m) 1 := by
          rw [smul_single, smul_eq_mul, mul_one]
          exact mapDomain_single
        rw [h, map_smul]
        refine Submodule.smul_mem _ _ fun y hy => ?_
        obtain ⟨p, hp, rfl⟩ : ∃ p, A p ≤ a ∧ w p = y := by
          by_contra! h
          exact mem_support_iff.1 hy (hK.differential_eq_zero (hwa m) h)
        have h0 : A p < b := by
          refine (hn m p fun h => mem_support_iff.1 hy ?_).trans_eq m.2.1
          rw [hK.differential_apply (hwa m) hp, h, mul_zero]
        have h4 : K.degree (w p) = (k - 1 : ℤ) := by
          rw [Int.cast_sub, Int.cast_one, ← hw m]
          exact K.differential_mem _ hy
        have h5 := le_of_abs_le (hK.abs_level_sub_le hp hk' ((hK.degree_eq hp).symm.trans h4))
        exact ⟨h4, by linarith [hb' h0.ne (by linarith)]⟩
    have h5 := hH.mem_chainsBelow hk' (by rwa [sub_add_cancel]) (by linarith) (h4 x)
    rw [sub_add_cancel] at h5
    have h6 := hH.mem_chainsBelow hk hk'' (by linarith) h1
    have h7 (m : {m | A m = b ∧ d m = k}) : K.differential (H (ι x)) (w m) = 0 := by
      have h : K.chainsBelow (k + 1) (b + η + 2 * η) ≤
          LinearMap.ker (lapply (R := R) (w m) ∘ₗ K.differential) := by
        rw [chainsBelow, supported_eq_span_single, Submodule.span_le]
        rintro _ ⟨y, ⟨hy, hy'⟩, rfl⟩
        obtain ⟨p, hp, rfl, h8⟩ := hK.exists_abs_le hk'' hy (by linarith)
        change K.differential (single (w p) 1) (w m) = 0
        rw [hK.differential_apply hp (hwa m)]
        by_cases h0 : n p m = 0
        · rw [h0, mul_zero]
        · have h9 := m.2.1.symm.trans_lt (hn p m h0)
          linarith [hb' h9.ne' (by linarith [(abs_le.1 h8).1])]
      exact h h6
    ext m
    have h8 := DFunLike.congr_fun (hH.sub_eq hk hk' hk'' (K.chainsBelow_le k _ h1)) (w m)
    rw [Finsupp.sub_apply, Finsupp.add_apply, h7, hz m (by linarith) h5, LinearMap.comp_apply,
      hz m (by linarith) h3, hx0, zero_sub, add_zero, neg_eq_zero] at h8
    exact h8
  have h1 := LinearMap.finrank_le_finrank_of_injective hi
  rwa [Module.finrank_finsupp_self, Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Nat.card_coe_set_eq] at h1

/-- **Counting generators of one action**: close complexes have equally many in each degree. -/
theorem ncard_eq (hA : ∀ b, {m | A m ≤ b}.Finite) (hn : ∀ p m, n p m ≠ 0 → A m < A p)
    (hn' : ∀ p m, n' p m ≠ 0 → A m < A p) (hη : 0 ≤ η) (hρ : 6 * η < ρ)
    (hb : ∀ m, A m ≠ b → ρ < |A m - b|) (ha : b + ρ ≤ a) (hc : b + ρ ≤ c) (hk : k ∈ S)
    (hk' : k - 1 ∈ S) (hk'' : k + 1 ∈ S) (hK : IsCounterpart A n d S a η K w ε)
    (hK' : IsCounterpart A n' d' S a η K' w' ε') (h : IsClose S c η K K') :
    {m | A m = b ∧ d m = k}.ncard = {m | A m = b ∧ d' m = k}.ncard :=
  le_antisymm (ncard_le hA hn hη hρ hb ha hc hk hk' hk'' hK hK' h)
    (ncard_le hA hn' hη hρ hb ha hc hk hk' hk'' hK' hK h.symm)

end MonopoleFloer.LevelComplex.IsCounterpart
