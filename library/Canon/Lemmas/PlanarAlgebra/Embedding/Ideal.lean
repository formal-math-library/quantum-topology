/-
The ideal of boxes that factor through two strings fewer.
-/
import Canon.Lemmas.PlanarAlgebra.Embedding.Act
import Mathlib.LinearAlgebra.Span.Basic

/-!
# The basic-construction ideal

In a subfactor calculus `through k` is the span of the composites from `k` strings to `k` strings
through `k - 2` strings.  It is a two-sided ideal, stable under adding a
string; the sandwich of two cups side by side between boxes with an added string lies in it.
A box that is orthogonal to it kills every box coming from fewer strings.
-/

noncomputable section

namespace PlanarEmbedding

variable {W : Bool → Type*} [∀ s, AddCommGroup (W s)] [∀ s, Module ℂ (W s)]

namespace SliceCalculus

variable (K : SliceCalculus W)

/-- The span of the composites from `k` strings to `k` strings through `k - 2` strings, and zero
for `k ≤ 1`. -/
def through : ℕ → Submodule ℂ (W false)
  | n + 2 => Submodule.span ℂ {z | ∃ f ∈ K.gr false (n + 2 + n), ∃ g ∈ K.gr false (n + (n + 2)),
      K.act (n + 2) n f g = z}
  | _ => ⊥

/-- The composites through `n` strings lie in `through (n + 2)`. -/
theorem act_mem_through {n : ℕ} {f g : W false} (hf : f ∈ K.gr false (n + 2 + n))
    (hg : g ∈ K.gr false (n + (n + 2))) : K.act (n + 2) n f g ∈ K.through (n + 2) :=
  Submodule.subset_span ⟨f, hf, g, hg, rfl⟩

/-- The ideal consists of boxes from `k` to `k` strings. -/
theorem through_le (k : ℕ) : K.through k ≤ K.gr false (k + k) :=
  match k with
  | 0 => bot_le
  | 1 => bot_le
  | _ + 2 => Submodule.span_le.2 fun _ ⟨_, hf, _, hg, e⟩ => e ▸ K.act_mem hf hg

/-- Composing on the left preserves the ideal. -/
theorem act_through {k : ℕ} {x z : W false} (hx : x ∈ K.gr false (k + k))
    (hz : z ∈ K.through k) : K.act k k x z ∈ K.through k :=
  match k, hx, hz with
  | 0, _, hz => by simp [(Submodule.mem_bot ℂ).1 hz]
  | 1, _, hz => by simp [(Submodule.mem_bot ℂ).1 hz]
  | n + 2, hx, hz => by
    refine (Submodule.span_le (p := (K.through (n + 2)).comap (K.act (n + 2) (n + 2) x))).2 ?_ hz
    rintro _ ⟨f, hf, g, hg, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, ← K.act_assoc hx hf hg]
    exact K.act_mem_through (K.act_mem hx hf) hg

/-- Composing on the right preserves the ideal. -/
theorem through_act {k : ℕ} {x z : W false} (hx : x ∈ K.gr false (k + k))
    (hz : z ∈ K.through k) : K.act k k z x ∈ K.through k :=
  match k, hx, hz with
  | 0, _, hz => by simp [(Submodule.mem_bot ℂ).1 hz]
  | 1, _, hz => by simp [(Submodule.mem_bot ℂ).1 hz]
  | n + 2, hx, hz => by
    refine (Submodule.span_le
      (p := (K.through (n + 2)).comap ((K.act (n + 2) (n + 2)).flip x))).2 ?_ hz
    rintro _ ⟨f, hf, g, hg, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.flip_apply, K.act_assoc hf hg hx]
    exact K.act_mem_through hf (K.act_mem hg hx)

/-- Adding a string on the right carries the ideal into the next one. -/
theorem cup_mem_through {k : ℕ} {z : W false} (hz : z ∈ K.through k) :
    K.cup k z ∈ K.through (k + 1) :=
  match k, hz with
  | 0, hz => by simp [(Submodule.mem_bot ℂ).1 hz]
  | 1, hz => by simp [(Submodule.mem_bot ℂ).1 hz]
  | n + 2, hz => by
    refine (Submodule.span_le (p := (K.through (n + 3)).comap (K.cup (n + 2)))).2 ?_ hz
    rintro _ ⟨f, hf, g, hg, rfl⟩
    have hf' : K.cup (n + 2) f ∈ K.gr false (n + 1 + 2 + (n + 1)) := by
      convert K.cup_mem hf (p := n + 2) (by omega) using 2; omega
    have hg' : K.cup n g ∈ K.gr false (n + 1 + (n + 1 + 2)) := by
      convert K.cup_mem hg (p := n) (by omega) using 2; omega
    have key : K.act (n + 3) (n + 1) (K.cup (n + 2) f) (K.cup n g) =
        K.cup (n + 2) (K.act (n + 2) n f g) := by
      rw [K.cup_act hf (r := n + 3) (by convert hg' using 2)]
      exact K.act_cup ⟨n + 1, by omega⟩ hf hg (q := 0) (Nat.zero_le _)
    rw [SetLike.mem_coe, Submodule.mem_comap, ← key]
    exact K.act_mem_through hf' hg'

/-- The unnormalised last Jones projection on `n + 2` strings: two cups side by side. -/
def doubleCup (n : ℕ) : W false :=
  K.cup n (K.cup n (K.idn false n))

/-- The two cups side by side are a box with `n + 2` output and input strings. -/
theorem doubleCup_mem (n : ℕ) : K.doubleCup n ∈ K.gr false (n + 2 + (n + 2)) := by
  rw [doubleCup]
  convert K.cup_mem (p := n) (K.cup_mem (p := n) (K.idn_mem n) (by omega)) (by omega) using 2
  omega

/-- The sandwich of the double cup between two boxes with a string added is their composite
through `n` strings. -/
theorem act_doubleCup {n : ℕ} {x y : W false} (hx : x ∈ K.gr false (n + 1 + (n + 1)))
    (hy : y ∈ K.gr false (n + 1 + (n + 1))) :
    K.act (n + 2) (n + 2) (K.cup (n + 1) x)
        (K.act (n + 2) (n + 2) (K.doubleCup n) (K.cup (n + 1) y)) =
      K.act (n + 2) n x y := by
  have hY : K.cup (n + 1) y ∈ K.gr false (n + 1 + (n + 3)) := by
    convert K.cup_mem hy (p := n + 1) (by omega) using 2; omega
  have hI : K.cup n (K.idn false n) ∈ K.gr false (n + (n + 2)) := by
    convert K.cup_mem (K.idn_mem n) (p := n) (by omega) using 2
    omega
  have step : K.act (n + 2) (n + 2) (K.doubleCup n) (K.cup (n + 1) y) = K.cup n y := by
    rw [doubleCup, K.cup_act_left hI (r := n + 2) (by convert hY using 2; omega) le_rfl, act_succ,
      ← idn_succ, K.idn_act hY, K.cap_cup_succ hy (by omega)]
  have hx' : x ∈ K.gr false (n + 1 + (n + 1)) := hx
  rw [step, K.cup_act hx' (r := n + 2) (by convert K.cup_mem hy (p := n) (by omega) using 2; omega)]
  exact K.act_cup_self ⟨n + 1, by omega⟩ hx (r := n + 2) (by convert hy using 2; omega)

/-- The identity lying in the ideal is the same as the ideal being everything. -/
theorem through_eq_gr_of_idn_mem {k : ℕ} (h : K.idn false k ∈ K.through k) :
    K.through k = K.gr false (k + k) := by
  refine le_antisymm (K.through_le k) fun x hx => ?_
  rw [← K.act_idn hx ⟨k, rfl⟩]
  exact K.act_through hx h

/-- Finite depth propagates: once the ideal is everything it stays everything. -/
theorem through_succ_eq_gr {k : ℕ} (h : K.through k = K.gr false (k + k)) :
    K.through (k + 1) = K.gr false (k + 1 + (k + 1)) :=
  K.through_eq_gr_of_idn_mem (K.cup_mem_through (h ▸ K.idn_mem k))

/-- From some level on, finite depth holds at every level. -/
theorem through_eq_gr_of_le {k l : ℕ} (h : K.through k = K.gr false (k + k)) (hkl : k ≤ l) :
    K.through l = K.gr false (l + l) := by
  induction hkl with
  | refl => exact h
  | step _ ih => exact K.through_succ_eq_gr ih

end SliceCalculus

namespace SubfactorCalculus

variable (K : SubfactorCalculus W)

/-- A box whose composite with its reflection closes to nothing is zero. -/
theorem eq_zero_of_adj_act {a b : ℕ} {x : W false} (hpar : Even (a + b))
    (hx : x ∈ K.gr false (a + b))
    (h : K.coeff (K.contract 0 b (K.act b a (K.adj x) x)) = 0) : x = 0 := by
  obtain ⟨n, hn⟩ := hpar
  by_contra hne
  obtain ⟨r, hr, he⟩ := K.positive (n := n) (hn ▸ hx) hne
  have e1 := K.contract_add b a 0 (K.ins 0 (K.adj x) x)
  have e2 := K.contract_add n n 0 (K.ins 0 (K.adj x) x)
  rw [Nat.zero_add] at e1 e2
  rw [Nat.add_comm b a, hn, e2] at e1
  rw [SliceCalculus.act_apply, ← e1] at h
  rw [SliceCalculus.contract, SliceCalculus.contract, he] at h
  exact hr.ne' (by exact_mod_cast h)

/-- A box killed by every element of the ideal kills every box from two strings fewer. -/
theorem act_eq_zero_of_through {n : ℕ} {p F : W false} (hp : p ∈ K.gr false (n + 2 + (n + 2)))
    (h : ∀ z ∈ K.through (n + 2), K.act (n + 2) (n + 2) p z = 0)
    (hF : F ∈ K.gr false (n + 2 + n)) : K.act (n + 2) (n + 2) p F = 0 := by
  have hpF : K.act (n + 2) (n + 2) p F ∈ K.gr false (n + 2 + n) := K.act_mem hp hF
  have hF' : K.adj F ∈ K.gr false (n + (n + 2)) := by rw [Nat.add_comm]; exact K.adj_mem hF
  have hx : K.adj (K.act (n + 2) (n + 2) p F) ∈ K.gr false (n + (n + 2)) := by
    rw [Nat.add_comm]; exact K.adj_mem hpF
  have hadj : K.adj (K.act (n + 2) (n + 2) p F) =
      K.act n (n + 2) (K.adj F) (K.adj p) := K.adj_act ⟨n + 1, by omega⟩ hp hF
  have hzero : K.act (n + 2) n (K.act (n + 2) (n + 2) p F)
      (K.adj (K.act (n + 2) (n + 2) p F)) = 0 := by
    rw [hadj, K.act_assoc hp hF (r := n + 2) (K.act_mem hF' (K.adj_mem hp)),
      ← K.act_assoc hF hF' (r := n + 2) (K.adj_mem hp)]
    exact h _ (K.through_act (K.adj_mem hp) (K.act_mem_through hF hF'))
  have h0 : K.adj (K.act (n + 2) (n + 2) p F) = 0 := by
    refine K.eq_zero_of_adj_act (a := n) (b := n + 2) ⟨n + 1, by omega⟩ hx ?_
    rw [K.adj_adj, hzero, map_zero, map_zero]
  rw [← K.adj_adj (K.act (n + 2) (n + 2) p F), h0, map_zero]

/-- A box killed by every element of the ideal kills every box coming from fewer strings, in
particular the composites that pass through them. -/
theorem act_eq_zero_of_lt {j i : ℕ} {p f : W false}
    (hp : p ∈ K.gr false (j + 2 * (i + 1) + (j + 2 * (i + 1))))
    (h : ∀ z ∈ K.through (j + 2 * (i + 1)),
      K.act (j + 2 * (i + 1)) (j + 2 * (i + 1)) p z = 0)
    (hf : f ∈ K.gr false (j + 2 * (i + 1) + j)) :
    K.act (j + 2 * (i + 1)) (j + 2 * (i + 1)) p f = 0 := by
  induction i generalizing j f with
  | zero => exact K.act_eq_zero_of_through hp h hf
  | succ i ih =>
    set k := j + 2 * (i + 1 + 1) with hk
    have hk2 : j + 2 + 2 * (i + 1) = k := by omega
    have hF : K.cup k f ∈ K.gr false (k + (j + 2)) := by
      convert K.cup_mem hf (p := k) (by omega) using 2; omega
    have hkill : K.act k k p (K.cup k f) = 0 := by
      have := ih (j := j + 2) (f := K.cup k f)
      rw [hk2] at this
      exact this hp h hF
    have hcap := K.act_cap (q := 0) (r := j) hp (y := K.cup k f)
      (by convert hF using 2; omega) (Nat.zero_le _)
    rw [Nat.add_zero, hkill, map_zero, K.cap_cup_self hf (by omega), map_smul] at hcap
    exact (smul_eq_zero.1 hcap).resolve_left (by exact_mod_cast K.δ_pos.ne')

end SubfactorCalculus

end PlanarEmbedding

end
