/-
Exchanging crossing chords for cheaper ones.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.Chords.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith

/-!
# Exchanging crossing chords

If the chords of an invariant unlinked family do not connect all points, a chord between two
classes can be added to it: crossings with the family are removed by moving one end along a
crossed chord, and crossings with translates by passing to a cheaper chord, for an invariant cost
with Ptolemy's identity on crossing pairs.

## Main definitions and results

* `LowDimensionalTopology.Lerf.Chords.Cost`: an invariant cost of pairs with Ptolemy's identity.
* `LowDimensionalTopology.Lerf.Chords.Family.exists_unlinked_of_not_eqvGen`: the chord that can be added.
-/

open Set Relation

namespace LowDimensionalTopology.Lerf.Chords

variable {G V : Type*} [Group G] [MulAction G V] {K : Circle G V}

namespace Circle

variable {a b c d e f : V}

/-- Crossing pairs have no common end. -/
theorem Linked.ne (h : K.Linked a b c d) : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨K.ne₁₂ h1, (K.ne₂₃ h2).symm, (K.ne₂₃ h1).symm, K.ne₁₂ h2⟩
  · exact ⟨(K.ne₂₃ h2).symm, K.ne₁₂ h1, K.ne₁₂ h2, (K.ne₂₃ h1).symm⟩

/-- Moving an end along a crossed chord creates no crossing with chords that miss that chord. -/
theorem Linked.of_left (hL : K.Linked a b c d) (hu : ¬ K.Linked c d e f)
    (h : K.Linked a c e f) : K.Linked a b e f := by
  wlog h' : K.cyc a e c ∧ K.cyc c f a generalizing e f
  · exact K.linked_swap₂.1 (this (fun hl => hu (K.linked_swap₂.1 hl)) (K.linked_swap₂.1 h)
      (h.resolve_left h'))
  obtain ⟨he, hf⟩ := h'
  rcases hL with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine Or.inl ⟨K.trans he h1, ?_⟩
    have hcda : K.cyc c d a := K.rot (K.trans h1 (K.rot' h2))
    have hdec : K.cyc d e c := (K.trans_left (K.rot hcda) he).2
    by_cases hfd : f = d
    · exact hfd ▸ h2
    rcases K.total (K.ne₁₂ hf) hfd (K.ne₁₂ hcda) with h3 | h3
    · exact absurd (Or.inr ⟨h3, hdec⟩) hu
    · have h5 : K.cyc c d f := K.rot' h3
      exact (K.trans_left h2 (K.trans' h5 hf)).2
  · refine Or.inl ⟨?_, (K.trans_left h2 hf).2⟩
    have hcad : K.cyc c a d := K.rot' (K.trans h1 (K.rot' h2))
    have hcfd : K.cyc c f d := K.trans hf hcad
    by_cases hed : e = d
    · exact hed ▸ h1
    rcases K.total (K.ne₁₂ he) hed (K.ne₁₂ h1) with h3 | h3
    · exact K.trans h3 h1
    · exact absurd (Or.inr ⟨hcfd, K.trans' (K.rot' h3) he⟩) hu

end Circle

/-- An invariant symmetric cost of pairs, finite below every bound at every point, with Ptolemy's
identity on crossing pairs. -/
structure Cost (K : Circle G V) where
  /-- The cost of a pair. -/
  toFun : V → V → ℝ
  pos : ∀ {a b}, a ≠ b → 0 < toFun a b
  smul : ∀ (g : G) (a b : V), toFun (g • a) (g • b) = toFun a b
  finite_le : ∀ (a : V) (C : ℝ), {b | toFun a b ≤ C}.Finite
  ptolemy : ∀ {a b c d}, K.Linked a b c d →
    toFun a b * toFun c d = toFun a c * toFun b d + toFun a d * toFun b c

namespace Family

variable (M : Family K) {a b c d x y : V}

/-- The group permutes the classes of the chords. -/
theorem eqvGen_smul (g : G) (h : EqvGen M.adj a b) : EqvGen M.adj (g • a) (g • b) := by
  induction h with
  | rel _ _ h => exact .rel _ _ ((M.smul_iff g).2 h)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂

/-- A pair crosses finitely many chords of a family. -/
theorem finite_crossed (a b : V) :
    {p : V × V | M.adj p.1 p.2 ∧ K.Linked a b p.1 p.2}.Finite := by
  obtain ⟨Q, hQ⟩ := K.orbits
  refine ((Q.finite_toSet.biUnion fun q _ => (M.finite_adj q).biUnion fun r _ =>
    (K.finite_setOf_linked_smul a b q r).image fun g => (g • q, g • r))).subset ?_
  rintro ⟨c, d⟩ ⟨hcd, hl⟩
  obtain ⟨g, q, hq, rfl⟩ := hQ c
  refine mem_biUnion hq (mem_biUnion (x := g⁻¹ • d) ?_ ⟨g, ?_, by simp⟩)
  · show M.adj q (g⁻¹ • d)
    rwa [← M.smul_iff g, smul_inv_smul]
  · show K.Linked a b (g • q) (g • g⁻¹ • d)
    rwa [smul_inv_smul]

/-- Some pair between two classes crosses no chord of the family. -/
theorem exists_not_linked (h : ¬ EqvGen M.adj x y) :
    ∃ a b, ¬ EqvGen M.adj a b ∧ ∀ c d, M.adj c d → ¬ K.Linked a b c d := by
  induction hn : {p : V × V | M.adj p.1 p.2 ∧ K.Linked x y p.1 p.2}.ncard
    using Nat.strong_induction_on generalizing x y with
  | _ n ih =>
  subst hn
  by_contra hne
  obtain ⟨c, d, hcd, hl⟩ : ∃ c d, M.adj c d ∧ K.Linked x y c d := by
    by_contra hno
    exact hne ⟨x, y, h, fun c d hcd hl => hno ⟨c, d, hcd, hl⟩⟩
  have step : ∀ {u v : V}, K.Linked u v c d →
      {p : V × V | M.adj p.1 p.2 ∧ K.Linked u c p.1 p.2}.ncard <
        {p : V × V | M.adj p.1 p.2 ∧ K.Linked u v p.1 p.2}.ncard := fun huv =>
    ncard_lt_ncard ⟨fun p hp => ⟨hp.1, huv.of_left (M.unlinked hcd hp.1) hp.2⟩,
      fun hsub => (hsub (a := (c, d)) ⟨hcd, huv⟩).2.ne.2.2.1 rfl⟩ (M.finite_crossed _ _)
  by_cases hxc : EqvGen M.adj x c
  · have hyc : ¬ EqvGen M.adj y c := fun hy => h (hxc.trans _ _ _ hy.symm)
    refine hne (ih _ ?_ hyc rfl)
    refine (step (K.linked_swap₁.1 hl)).trans_eq (congrArg _ ?_)
    ext p
    exact and_congr_right fun _ => K.linked_swap₁
  · exact hne (ih _ (step hl) hxc rfl)

/-- If the family does not connect all points, some pair between two classes crosses neither a
chord of the family nor a translate of itself. -/
theorem exists_unlinked_of_not_eqvGen (L : Cost K) (h : ¬ EqvGen M.adj x y) :
    ∃ a b, ¬ EqvGen M.adj a b ∧ (∀ c d, M.adj c d → ¬ K.Linked a b c d) ∧
      ∀ g : G, ¬ K.Linked a b (g • a) (g • b) := by
  set P : Set (V × V) :=
    {p | ¬ EqvGen M.adj p.1 p.2 ∧ ∀ c d, M.adj c d → ¬ K.Linked p.1 p.2 c d}
  have hP : ∀ (g : G) {a b : V}, (a, b) ∈ P → (g • a, g • b) ∈ P := fun g a b hab =>
    ⟨fun he => hab.1 (by simpa using M.eqvGen_smul g⁻¹ he), fun c d hcd hl => hab.2 (g⁻¹ • c)
      (g⁻¹ • d) ((M.smul_iff _).2 hcd) (by
        rw [← K.linked_smul g⁻¹] at hl
        simpa using hl)⟩
  obtain ⟨a₀, b₀, h₀⟩ := M.exists_not_linked h
  obtain ⟨Q, hQ⟩ := K.orbits
  set F : Set (V × V) :=
    ⋃ q ∈ Q, (fun b => (q, b)) '' {b | L.toFun q b ≤ L.toFun a₀ b₀ ∧ (q, b) ∈ P}
  have hmem : ∀ {a b : V}, (a, b) ∈ P → L.toFun a b ≤ L.toFun a₀ b₀ →
      ∃ p ∈ F, L.toFun p.1 p.2 = L.toFun a b := by
    intro a b hab hle
    obtain ⟨g, q, hq, rfl⟩ := hQ a
    have hL : L.toFun q (g⁻¹ • b) = L.toFun (g • q) b := by
      rw [← L.smul g, smul_inv_smul]
    exact ⟨(q, g⁻¹ • b), mem_biUnion hq
      ⟨g⁻¹ • b, ⟨hL.trans_le hle, by simpa using hP g⁻¹ hab⟩, rfl⟩, hL⟩
  have hF : F.Finite := Q.finite_toSet.biUnion fun q _ =>
    ((L.finite_le q _).subset fun b hb => hb.1).image _
  obtain ⟨p₀, hp₀, hp₀L⟩ := hmem h₀ le_rfl
  obtain ⟨⟨a, b⟩, hab, hmin⟩ := Set.exists_min_image F (fun p => L.toFun p.1 p.2) hF ⟨p₀, hp₀⟩
  obtain ⟨q, -, b', hb', he⟩ := mem_iUnion₂.1 hab
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  have hle : ∀ {u v : V}, (u, v) ∈ P → L.toFun q b' ≤ L.toFun u v := by
    intro u v huv
    rcases le_total (L.toFun u v) (L.toFun a₀ b₀) with h1 | h1
    · obtain ⟨p, hp, hpL⟩ := hmem huv h1
      exact hpL ▸ hmin p hp
    · exact hb'.1.trans h1
  refine ⟨q, b', hb'.2.1, hb'.2.2, fun g hl => ?_⟩
  have hg := hP g hb'.2
  obtain ⟨n1, n2, n3, n4⟩ := hl.ne
  have hm : 0 < L.toFun q b' := L.pos fun e => hb'.2.1 (by rw [e]; exact .refl _)
  have hside : ∀ {u v s t : V}, (u, v) ∈ P → (s, t) ∈ P → K.Linked u v s t →
      ¬ EqvGen M.adj u s → (u, s) ∈ P := fun huv hst hl hne =>
    ⟨hne, fun e f hef hc => huv.2 e f hef (hl.of_left (hst.2 e f hef) hc)⟩
  have hba : (b', q) ∈ P :=
    ⟨fun he => hb'.2.1 he.symm, fun c d hcd hl => hb'.2.2 c d hcd (K.linked_swap₁.1 hl)⟩
  have hgs : (g • b', g • q) ∈ P := hP g hba
  have heq := L.ptolemy hl
  rw [L.smul] at heq
  have p1 := mul_pos (L.pos n1) (L.pos n4)
  have p2 := mul_pos (L.pos n2) (L.pos n3)
  rcases em (EqvGen M.adj q (g • q) ∨ EqvGen M.adj b' (g • b')) with h1 | h1
  · obtain ⟨m1, m2⟩ : ¬ EqvGen M.adj q (g • b') ∧ ¬ EqvGen M.adj b' (g • q) := by
      rcases h1 with h1 | h1
      · exact ⟨fun h2 => hg.1 (h1.symm.trans _ _ _ h2),
          fun h2 => hb'.2.1 (h1.trans _ _ _ h2.symm)⟩
      · exact ⟨fun h2 => hb'.2.1 (h2.trans _ _ _ h1.symm),
          fun h2 => hg.1 (h2.symm.trans _ _ _ h1)⟩
    have k1 := hle (hside hb'.2 hgs (K.linked_swap₂.1 hl) m1)
    have k2 := hle (hside hba hg (K.linked_swap₁.1 hl) m2)
    nlinarith [mul_le_mul k1 k2 hm.le (L.pos n2).le]
  · rw [not_or] at h1
    have k1 := hle (hside hb'.2 hg hl h1.1)
    have k2 := hle (hside hba hgs (K.linked_swap₂.1 (K.linked_swap₁.1 hl)) h1.2)
    nlinarith [mul_le_mul k1 k2 hm.le (L.pos n1).le]

end Family

end LowDimensionalTopology.Lerf.Chords
