/-
The count of a sphere from the triviality of its cocycles.
-/
import Canon.Lemmas.SpineCalculus.Sweep.Growth
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Euler characteristic two

In a connected closed surface made of triangles in which every cocycle modulo two on the edges is
a coboundary, the vertices and the triangles are two more than the edges: the incidence maps form
an exact sequence that ends in a line on both sides.

## Main results

* `SpineCalculus.card_add_card_eq_of_potentials`: the count.
-/

open Finset Module

namespace SpineCalculus

variable {F E V : Type*} [Fintype F] [Fintype E] [Fintype V] [DecidableEq F] [DecidableEq E]
  [DecidableEq V]

/-- Connected triangles, two at each edge, whose cocycles modulo two are coboundaries, have the
count of a sphere. -/
theorem card_add_card_eq_of_potentials [Nonempty F] [Nonempty V] (sides : F → Finset E)
    (ends : E → Finset V) (hends : ∀ e, (ends e).card = 2)
    (hat : ∀ t v, ((sides t).filter (v ∈ ends ·)).card = 0 ∨
      ((sides t).filter (v ∈ ends ·)).card = 2)
    (htwo : ∀ e, (univ.filter (e ∈ sides ·)).card = 2)
    (hedge : ∀ v, ∃ e, v ∈ ends e)
    (hmeet : ∀ t, ∀ e ∈ sides t, ∀ e' ∈ sides t, ∃ v, v ∈ ends e ∧ v ∈ ends e')
    (hlinked : IsLinkedSet (fun t t' => ∃ e, e ∈ sides t ∧ e ∈ sides t') univ)
    (hpot : ∀ c : E → ZMod 2, (∀ t, ∑ e ∈ sides t, c e = 0) →
      ∃ s : V → ZMod 2, ∀ e, c e = ∑ v ∈ ends e, s v) :
    Fintype.card V + Fintype.card F = Fintype.card E + 2 := by
  classical
  have htwice : ∀ x : ZMod 2, x + x = 0 := by decide
  let d₀ : (V → ZMod 2) →ₗ[ZMod 2] E → ZMod 2 :=
    { toFun := fun s e => ∑ v ∈ ends e, s v
      map_add' := fun s s' => funext fun e => by simp [sum_add_distrib]
      map_smul' := fun c s => funext fun e => by simp [mul_sum] }
  let d₁ : (E → ZMod 2) →ₗ[ZMod 2] F → ZMod 2 :=
    { toFun := fun c t => ∑ e ∈ sides t, c e
      map_add' := fun c c' => funext fun t => by simp [sum_add_distrib]
      map_smul' := fun a c => funext fun t => by simp [mul_sum] }
  let total : (F → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x => ∑ t, x t
      map_add' := fun x y => by simp [sum_add_distrib]
      map_smul' := fun a x => by simp [mul_sum] }
  have hexact : LinearMap.ker d₁ = LinearMap.range d₀ := by
    refine le_antisymm (fun c hc => ?_) ?_
    · obtain ⟨s, hs⟩ := hpot c fun t => congrFun (LinearMap.mem_ker.1 hc) t
      exact ⟨s, funext fun e => (hs e).symm⟩
    · rintro _ ⟨s, rfl⟩
      refine LinearMap.mem_ker.2 (funext fun t => ?_)
      change ∑ e ∈ sides t, ∑ v ∈ ends e, s v = 0
      rw [sum_congr rfl fun e _ => show ∑ v ∈ ends e, s v = ∑ v, if v ∈ ends e then s v else 0
        by simp]
      rw [sum_comm]
      refine sum_eq_zero fun v _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      rcases hat t v with h | h <;> simp [h, show (2 : ZMod 2) = 0 from rfl]
  -- the functions with equal values at the two ends of every edge are the constants
  have hker₀ : LinearMap.ker d₀ = Submodule.span (ZMod 2) {fun _ => 1} := by
    refine le_antisymm (fun s hs => ?_) (Submodule.span_le.2 (by
      rintro _ rfl
      exact LinearMap.mem_ker.2 (funext fun e => by
        simp [d₀, hends e, show (2 : ZMod 2) = 0 from rfl])))
    have heq : ∀ e, ∀ u ∈ ends e, ∀ v ∈ ends e, s u = s v := fun e u hu v hv => by
      have h : ∑ w ∈ ends e, s w = 0 := congrFun (LinearMap.mem_ker.1 hs) e
      obtain ⟨a, b, hab, he⟩ := card_eq_two.1 (hends e)
      rw [he, sum_pair hab] at h
      have key : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
      rw [he, mem_insert, mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
        first | rfl | exact key _ _ h | exact (key _ _ h).symm
    obtain ⟨v₀⟩ := ‹Nonempty V›
    let C := univ.filter fun t : F => ∀ e ∈ sides t, ∀ v ∈ ends e, s v = s v₀
    have hspread : ∀ {t e}, e ∈ sides t → ∀ u ∈ ends e, s u = s v₀ → t ∈ C := fun {t e} he u hu h =>
      mem_filter.2 ⟨mem_univ _, fun e' he' v hv => by
        obtain ⟨w, hw, hw'⟩ := hmeet t e he e' he'
        rw [heq e' v hv w hw', heq e w hw u hu, h]⟩
    have hface : ∀ e, ∃ t, e ∈ sides t := fun e => by
      obtain ⟨t, ht⟩ := card_pos.1 (by rw [htwo e]; decide : 0 < (univ.filter (e ∈ sides ·)).card)
      exact ⟨t, (mem_filter.1 ht).2⟩
    obtain ⟨e₀, he₀⟩ := hedge v₀
    obtain ⟨t₀, ht₀⟩ := hface e₀
    have hC : C = univ := by
      by_contra h
      obtain ⟨a, ha, b, hb, e, hae, hbe⟩ := hlinked C (subset_univ _) ⟨t₀, hspread ht₀ v₀ he₀ rfl⟩
        (sdiff_nonempty.2 fun h' => h (univ_subset_iff.1 h'))
      obtain ⟨u, hu⟩ := card_pos.1 (by rw [hends e]; decide : 0 < (ends e).card)
      exact (mem_sdiff.1 hb).2 (hspread hbe u hu ((mem_filter.1 ha).2 e hae u hu))
    refine Submodule.mem_span_singleton.2 ⟨s v₀, funext fun v => ?_⟩
    obtain ⟨e, he⟩ := hedge v
    obtain ⟨t, ht⟩ := hface e
    simp [(mem_filter.1 (hC.ge (mem_univ t))).2 e ht v he]
  -- the images of the edge functions are the triangle functions of even total
  have hrange : LinearMap.range d₁ = LinearMap.ker total := by
    refine le_antisymm ?_ fun x hx => ?_
    · rintro _ ⟨c, rfl⟩
      refine LinearMap.mem_ker.2 ?_
      change ∑ t, ∑ e ∈ sides t, c e = 0
      rw [sum_comm' (t' := univ) (s' := fun e => univ.filter (e ∈ sides ·)) (by simp)]
      exact sum_eq_zero fun e _ => by
        rw [sum_const, htwo e, two_nsmul, htwice]
    · obtain ⟨t₀⟩ := ‹Nonempty F›
      let D := univ.filter fun t : F =>
        (Pi.single t 1 - Pi.single t₀ 1 : F → ZMod 2) ∈ LinearMap.range d₁
      have hD : D = univ := by
        by_contra h
        have ht₀ : t₀ ∈ D := mem_filter.2 ⟨mem_univ _, by
          rw [sub_self]
          exact Submodule.zero_mem _⟩
        obtain ⟨a, ha, b, hb, e, hae, hbe⟩ := hlinked D (subset_univ _) ⟨t₀, ht₀⟩
          (sdiff_nonempty.2 fun h' => h (univ_subset_iff.1 h'))
        have hab : a ≠ b := fun h => (mem_sdiff.1 hb).2 (h ▸ ha)
        refine (mem_sdiff.1 hb).2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
        have hpair : univ.filter (e ∈ sides ·) = ({a, b} : Finset F) :=
          (eq_of_subset_of_card_le (by simp [insert_subset_iff, hae, hbe])
            (by rw [htwo e, card_pair hab])).symm
        have hd : d₁ (Pi.single e 1) = Pi.single b 1 - Pi.single a 1 := funext fun t => by
          change ∑ e' ∈ sides t, (Pi.single e 1 : E → ZMod 2) e' = _
          have hiff : e ∈ sides t ↔ t = a ∨ t = b := by
            simpa using Finset.ext_iff.1 hpair t
          rw [sum_pi_single']
          by_cases hta : t = a
          · subst hta
            simp [hae, hab]
          · by_cases htb : t = b
            · subst htb
              simp [hbe, hta]
            · simp [hiff, hta, htb]
        have := (LinearMap.range d₁).add_mem ⟨_, hd⟩ (mem_filter.1 ha).2
        rwa [sub_add_sub_cancel] at this
      have hx0 : ∑ t, x t = 0 := hx
      have : x = ∑ t, x t • (Pi.single t 1 - Pi.single t₀ 1 : F → ZMod 2) := by
        simp only [smul_sub, sum_sub_distrib]
        rw [← sum_smul, hx0, zero_smul, sub_zero]
        exact pi_eq_sum_univ' x
      rw [this]
      exact Submodule.sum_mem _ fun t _ =>
        Submodule.smul_mem _ _ (mem_filter.1 (hD.ge (mem_univ t))).2
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h₀ := LinearMap.finrank_range_add_finrank_ker (K := ZMod 2) d₀
  have h₁ := LinearMap.finrank_range_add_finrank_ker (K := ZMod 2) d₁
  have h₂ := LinearMap.finrank_range_add_finrank_ker (K := ZMod 2) total
  have htot : LinearMap.range total = ⊤ := LinearMap.range_eq_top.2 fun y => by
    obtain ⟨t⟩ := ‹Nonempty F›
    exact ⟨Pi.single t y, by simp [total]⟩
  have hone : (fun _ => 1 : V → ZMod 2) ≠ 0 := fun h => by
    obtain ⟨v⟩ := ‹Nonempty V›
    exact one_ne_zero (congrFun h v)
  rw [hker₀, finrank_span_singleton hone, finrank_pi] at h₀
  rw [hexact, hrange, finrank_pi] at h₁
  rw [htot, finrank_top, finrank_self, finrank_pi] at h₂
  omega

end SpineCalculus
