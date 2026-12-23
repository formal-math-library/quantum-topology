/-
Webs whose half-edges at a vertex may leave in the same direction seen along the framing.
-/
import Canon.Skein.SLn.Web
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Loose `n`-webs

On the page an `n`-web is a framed graph whose half-edges at every vertex carry a cyclic order, and
no condition is put on the directions in which they leave, except that they are transversal to the
framing.  In the library they leave in different directions seen along the framing, and the order is
that of the directions.  This file has the webs without the condition on the directions, the loose
webs, and the deformations through them, in which half-edges at a vertex may pass over each other.

## Main definitions

* `Skein.IsLooseWebParam n c e`: the circles `c` and edges `e` parametrise a loose `n`-web.
* `Skein.LooseMove n c e e'`: the edges `e` are moved to the edges `e'` through loose webs, their
  ends being fixed.

## Main results

* `Skein.isWebParam_iff_isLooseWebParam`: the webs of the library are the loose webs whose
  half-edges at every vertex leave in different directions.
* `Skein.LooseMove.trans`: moves are composed.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {nC nE : ℕ}

/-- The circles `c i` and edges `e j` parametrise a **loose** `n`-web: the conditions are those of
`Skein.IsWebParam`, but for the last one. At a vertex exactly `n` ends lie, all heads or all tails,
with the same framing, and nothing is asked of their directions, except that every one of them is
transversal to the framing.

See more: le-yu-quantum-traces-sl p.28 -/
def IsLooseWebParam (n : ℕ) (c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) : Prop :=
  (∀ i, IsFramedCurve (c i) univ ∧ (∀ t, c i (t + 1) = c i t) ∧
    ∀ t, (c i t).proj.1 ∈ I.interior S) ∧
  (∀ j, IsFramedCurve (e j) (Icc 0 1) ∧
    ∀ t ∈ Ioo (0 : ℝ) 1, (e j t).proj.1 ∈ I.interior S) ∧
  (∀ i i' t t', (c i t).proj = (c i' t').proj → i = i' ∧ ∃ k : ℤ, t' = t + k) ∧
  (∀ i j t, ∀ t' ∈ Icc (0 : ℝ) 1, (c i t).proj ≠ (e j t').proj) ∧
  (∀ j j', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
    (e j t).proj = (e j' t').proj →
      (j = j' ∧ t = t') ∨ ((t = 0 ∨ t = 1) ∧ (t' = 0 ∨ t' = 1) ∧
        (e j t).proj.1 ∈ I.interior S)) ∧
  (∀ x, (endFrame e x).proj.1 ∈ I.boundary S →
    ∃ r : ℝ, 0 < r ∧ endFraming e x = (0, r)) ∧
  (∀ x y, (endFrame e x).proj.1 ∈ I.boundary S → (endFrame e y).proj.1 ∈ I.boundary S →
    connectedComponentIn (I.boundary S) (endFrame e x).proj.1 =
      connectedComponentIn (I.boundary S) (endFrame e y).proj.1 →
    (endFrame e x).proj.2 = (endFrame e y).proj.2 → x = y) ∧
  ∀ x, (endFrame e x).proj.1 ∈ I.interior S →
    {y | (endFrame e y).proj = (endFrame e x).proj}.ncard = n ∧
    ∀ y, (endFrame e y).proj = (endFrame e x).proj → y.2 = x.2 ∧ endFrame e y = endFrame e x

variable {n : ℕ} {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}

/-- The webs of the library are the loose webs whose half-edges at every vertex leave in different
directions, seen along the framing. -/
theorem isWebParam_iff_isLooseWebParam :
    IsWebParam n c e ↔ IsLooseWebParam n c e ∧
      ∀ x, (endFrame e x).proj.1 ∈ I.interior S → ∀ y,
        (endFrame e y).proj = (endFrame e x).proj → y ≠ x → ∀ a r : ℝ, 0 < a →
          endVelocity e y ≠ a • endVelocity e x + r • endFraming e x := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, fun x hx => ⟨(h8 x hx).1, fun y hy =>
      ⟨((h8 x hx).2 y hy).1, ((h8 x hx).2 y hy).2.1⟩⟩⟩, fun x hx y hy hne =>
        ((h8 x hx).2 y hy).2.2.resolve_left hne⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, h9⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, fun x hx => ⟨(h8 x hx).1, fun y hy =>
      ⟨((h8 x hx).2 y hy).1, ((h8 x hx).2 y hy).2, or_iff_not_imp_left.2 (h9 x hx y hy)⟩⟩⟩

/-- Different half-edges with the same end are half-edges at a vertex. -/
theorem IsLooseWebParam.mem_interior (h : IsLooseWebParam n c e) {x y : Fin nE × Bool}
    (hxy : (endFrame e y).proj = (endFrame e x).proj) (hyx : y ≠ x) :
    (endFrame e x).proj.1 ∈ I.interior S := by
  by_contra hn
  have hb : (endFrame e x).proj.1 ∈ I.boundary S := by rwa [← I.compl_interior]
  exact hyx (h.2.2.2.2.2.2.1 y x (by rwa [hxy]) hb (by rw [hxy]) (by rw [hxy]))

/-- The edges `e` can be moved to the edges `e'` through loose webs with the circles `c`, while
their ends with the framings there are fixed. -/
def LooseMove (n : ℕ) (c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e e' : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) : Prop :=
  ∃ F : ℝ → Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ),
    (∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun p : ℝ × ℝ => (F p.1 j p.2).proj)
        (univ ×ˢ Icc 0 1) ∧
      ContinuousOn (fun p : ℝ × ℝ => F p.1 j p.2) (univ ×ˢ Icc 0 1)) ∧
    F 0 = e ∧ F 1 = e' ∧
    ∀ u ∈ Icc (0 : ℝ) 1, IsLooseWebParam n c (F u) ∧ ∀ x, endFrame (F u) x = endFrame e x

variable {e' e'' : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}

/-- A move ends at a loose web with the same ends. -/
theorem LooseMove.endFrame_eq (h : LooseMove n c e e') (x : Fin nE × Bool) :
    endFrame e' x = endFrame e x := by
  obtain ⟨F, -, -, rfl, h⟩ := h
  exact (h 1 (right_mem_Icc.2 zero_le_one)).2 x

/-- A move run through at another speed, which is constant at the ends, is smooth. -/
theorem contMDiffOn_reparam {F : ℝ → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hF : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun p : ℝ × ℝ => (F p.1 p.2).proj)
        (univ ×ˢ Icc 0 1) ∧
      ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (univ ×ˢ Icc 0 1)) {T : ℝ → ℝ}
    (hT : ContDiff ℝ ∞ T) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun p : ℝ × ℝ => (F (T p.1) p.2).proj)
        (univ ×ˢ Icc 0 1) ∧
      ContinuousOn (fun p : ℝ × ℝ => F (T p.1) p.2) (univ ×ˢ Icc 0 1) := by
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => (T p.1, p.2) := (hT.comp contDiff_fst).prodMk contDiff_snd
  exact ⟨hF.1.comp h.contMDiff.contMDiffOn fun p hp => ⟨mem_univ _, hp.2⟩,
    hF.2.comp h.continuous.continuousOn fun p hp => ⟨mem_univ _, hp.2⟩⟩

/-- **Moves are composed.** -/
theorem LooseMove.trans (h : LooseMove n c e e') (h' : LooseMove n c e' e'') :
    LooseMove n c e e'' := by
  have he' := h.endFrame_eq
  obtain ⟨F, hF, hF0, hF1, hFl⟩ := h
  obtain ⟨G, hG, hG0, hG1, hGl⟩ := h'
  let T : ℝ → ℝ := fun u => Real.smoothTransition (3 * u)
  let T' : ℝ → ℝ := fun u => Real.smoothTransition (3 * u - 2)
  have hT : ContDiff ℝ ∞ T := Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have hT' : ContDiff ℝ ∞ T' :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  let K : ℝ → Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) := fun u =>
    if u ≤ 1 / 2 then F (T u) else G (T' u)
  have hK : ∀ u < 2 / 3, K u = F (T u) := fun u hu => by
    by_cases h2 : u ≤ 1 / 2
    · exact if_pos h2
    · rw [show K u = G (T' u) from if_neg h2, show T' u = 0 from
        Real.smoothTransition.zero_of_nonpos (by linarith), show T u = 1 from
        Real.smoothTransition.one_of_one_le (by linarith), hG0, hF1]
  have hK' : ∀ u, 1 / 3 < u → K u = G (T' u) := fun u hu => by
    by_cases h2 : u ≤ 1 / 2
    · rw [show K u = F (T u) from if_pos h2, show T' u = 0 from
        Real.smoothTransition.zero_of_nonpos (by linarith), show T u = 1 from
        Real.smoothTransition.one_of_one_le (by linarith), hG0, hF1]
    · exact if_neg h2
  have hloc : ∀ p : ℝ × ℝ, (∀ᶠ q in 𝓝 p, K q.1 = F (T q.1)) ∨ ∀ᶠ q in 𝓝 p, K q.1 = G (T' q.1) :=
    fun p => by
      rcases lt_or_ge p.1 (2 / 3) with h2 | h2
      · exact .inl ((continuous_fst.tendsto p).eventually ((gt_mem_nhds h2).mono hK))
      · exact .inr ((continuous_fst.tendsto p).eventually
          ((lt_mem_nhds (show 1 / 3 < p.1 by linarith)).mono hK'))
  refine ⟨K, fun j => ⟨fun p hp => ?_, fun p hp => ?_⟩, ?_, ?_, fun u hu => ?_⟩
  · rcases hloc p with h2 | h2
    · exact ((contMDiffOn_reparam (F := fun u => F u j) (hF j) hT).1 p hp).congr_of_eventuallyEq
        (nhdsWithin_le_nhds (h2.mono fun q hq => congrArg (fun L => (L j q.2).proj) hq))
        (congrArg (fun L => (L j p.2).proj) h2.self_of_nhds)
    · exact ((contMDiffOn_reparam (F := fun u => G u j) (hG j) hT').1 p hp).congr_of_eventuallyEq
        (nhdsWithin_le_nhds (h2.mono fun q hq => congrArg (fun L => (L j q.2).proj) hq))
        (congrArg (fun L => (L j p.2).proj) h2.self_of_nhds)
  · rcases hloc p with h2 | h2
    · exact ((contMDiffOn_reparam (F := fun u => F u j) (hF j) hT).2 p hp).congr_of_eventuallyEq
        (nhdsWithin_le_nhds (h2.mono fun q hq => congrArg (fun L => L j q.2) hq))
        (congrArg (fun L => L j p.2) h2.self_of_nhds)
    · exact ((contMDiffOn_reparam (F := fun u => G u j) (hG j) hT').2 p hp).congr_of_eventuallyEq
        (nhdsWithin_le_nhds (h2.mono fun q hq => congrArg (fun L => L j q.2) hq))
        (congrArg (fun L => L j p.2) h2.self_of_nhds)
  · rw [hK _ (by norm_num), show T 0 = 0 from Real.smoothTransition.zero_of_nonpos (by norm_num),
      hF0]
  · rw [hK' _ (by norm_num), show T' 1 = 1 from Real.smoothTransition.one_of_one_le (by norm_num),
      hG1]
  · rcases lt_or_ge u (2 / 3) with h2 | h2
    · rw [hK _ h2]
      exact hFl _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    · rw [hK' _ (by linarith)]
      have h3 := hGl (T' u) ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
      exact ⟨h3.1, fun x => (h3.2 x).trans (he' x)⟩

end Skein

end
