/-
The coloured paths with even petals are the colourings of a chain of rings.
-/
import Canon.Bridge.Proofs.WRT.SO3Form.EvenBasis
import Canon.WRT.Colouring

/-!
# Coloured paths with even petals

A coloured path runs through a row of `g` petals from the colour `0` to the colour `0`; every petal
is met twice.  The path and the petals are the edges of a banded graph, a chain of `g` rings with
two ends: the vertex `t` joins the pieces `t` and `t + 1` of the path and the petal `t / 2`, and the
two ends of the path lie at banded points.  At the level `2 m + 1` the colourings of this graph with
the colour `0` at both banded points are the coloured paths with even petals.

## Main definitions

* `Published3.Links.EvenPath.ends`, `Published3.Links.EvenPath.leg`: the chain of rings.
* `Published3.Links.EvenPath.colouring`: the colours of a coloured path.

## Main results

* `Published3.Links.EvenPath.bijective_colouring`: the coloured paths with even petals are the
  colourings of the chain of rings.
-/

namespace Published3.Links.EvenPath

open Canon Canon.TL

variable {m g : ℕ}

/-- The three edges at the vertex `t` of the chain of rings: two pieces of the path and a petal. -/
def ends (g : ℕ) (t : Fin (2 * g)) : Fin 3 → Fin g ⊕ Fin (2 * g + 1) :=
  ![Sum.inr t.castSucc, Sum.inl ⟨(t : ℕ) / 2, by omega⟩, Sum.inr t.succ]

/-- The two ends of the path. -/
def leg (g : ℕ) (b : Bool) : Fin g ⊕ Fin (2 * g + 1) :=
  Sum.inr (if b then Fin.last _ else 0)

/-- The truncated Clebsch–Gordan coefficients at `2 m - 1` are those of the admissible triples at
the level `2 m + 1`. -/
theorem truncatedCG_eq_one_iff (hm : 1 ≤ m) (a b c : ℕ) :
    truncatedCG (2 * m - 1) a b c = 1 ↔
      TuraevViro.Admissible (WRT.colourLevel (2 * m + 1)) a b c := by
  rw [WRT.colourLevel, if_pos ⟨m, rfl⟩]
  unfold truncatedCG TuraevViro.Admissible
  rw [Nat.even_iff]
  split_ifs with h <;> simp only [true_iff, false_iff] <;> omega

/-- Along a path from `0` to `0` through even petals all colours are even. -/
theorem even_path (x : WRT.EvenPath m g) (t : Fin (2 * g + 1)) : Even (x.1.1.2 t : ℕ) := by
  obtain ⟨h0, -, h⟩ := (Finset.mem_filter.1 x.1.2).2
  induction t using Fin.induction with
  | zero => rw [h0]; exact Even.zero
  | succ t ih =>
    have hp := x.2 ⟨(t : ℕ) / 2, by omega⟩
    have ht : truncatedCG (2 * m - 1) (x.1.1.2 t.castSucc)
      (x.1.1.1 ⟨(t : ℕ) / 2, by omega⟩) (x.1.1.2 t.succ) = 1 := h t
    unfold truncatedCG at ht
    rw [Nat.even_iff] at *
    split_ifs at ht
    omega

/-- The colours of a coloured path on the edges of the chain of rings. -/
def colouring (x : WRT.EvenPath m g) : Fin g ⊕ Fin (2 * g + 1) → ℕ :=
  Sum.elim (fun j => x.1.1.1 j) fun t => x.1.1.2 t

/-- The colours of a coloured path with even petals colour the chain of rings. -/
theorem colouring_mem (hm : 1 ≤ m) (x : WRT.EvenPath m g) :
    colouring x ∈ WRT.colourings (2 * m + 1) (ends g) (leg g) fun _ => 0 := by
  obtain ⟨h0, h1, h⟩ := (Finset.mem_filter.1 x.1.2).2
  refine ⟨?_, fun t => (truncatedCG_eq_one_iff hm _ _ _).1 (h t), ?_⟩
  · rw [WRT.colourLevel, if_pos ⟨m, rfl⟩]
    rintro (j | t)
    · exact ⟨by have := (x.1.1.1 j).isLt; simp only [colouring, Sum.elim_inl]; omega,
        fun _ => x.2 j⟩
    · exact ⟨by have := (x.1.1.2 t).isLt; simp only [colouring, Sum.elim_inr]; omega,
        fun _ => even_path x t⟩
  · rintro (_ | _)
    exacts [h0, h1]

/-- **Coloured paths with even petals are colourings.**  They are the colourings, at the level
`2 m + 1`, of the chain of `g` rings whose two ends have the colour `0`. -/
theorem bijective_colouring (hm : 1 ≤ m) (g : ℕ) :
    Function.Bijective fun x : WRT.EvenPath m g => (⟨colouring x, colouring_mem hm x⟩ :
      WRT.colourings (2 * m + 1) (ends g) (leg g) fun _ => 0) := by
  refine ⟨fun x y e => ?_, fun ⟨σ, h1, h2, h3⟩ => ?_⟩
  · have h := congrFun (congrArg Subtype.val e)
    refine Subtype.ext (Subtype.ext (Prod.ext (funext fun j => Fin.ext ?_)
      (funext fun t => Fin.ext ?_)))
    exacts [h (.inl j), h (.inr t)]
  · have hN : WRT.colourLevel (2 * m + 1) = 2 * m + 1 := if_pos ⟨m, rfl⟩
    have hj (j : Fin g) : σ (.inl j) < 2 * m - 1 := by
      have h := h1 (.inl j)
      rw [hN] at h
      have he := h.2 ⟨m, rfl⟩
      rw [Nat.even_iff] at he
      omega
    have ht (t : Fin (2 * g + 1)) : σ (.inr t) < 2 * m - 1 + 1 := by
      have h := (h1 (.inr t)).1
      rw [hN] at h
      omega
    refine ⟨⟨⟨(fun j => ⟨_, hj j⟩, fun t => ⟨_, ht t⟩), Finset.mem_filter.2 ⟨Finset.mem_univ _,
      h3 false, h3 true, fun t => (truncatedCG_eq_one_iff hm _ _ _).2 (h2 t)⟩⟩,
      fun j => (h1 (.inl j)).2 ⟨m, rfl⟩⟩, Subtype.ext (funext ?_)⟩
    rintro (j | t) <;> rfl

end Published3.Links.EvenPath
