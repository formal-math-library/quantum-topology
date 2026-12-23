/-
The curves of a toric Calabi-Yau threefold and their finitely many combinations in a class.
-/
import Canon.AlgebraicGeometry.GromovWitten.VertexGluing
import Canon.Lemmas.TopologicalVertex.SkewExpansion
import Canon.Lemmas.TopologicalVertex.Gluing.Triangles
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Data.Set.Finite.List

/-!
# Curves and effective classes

A side of a triangle lies in at most one other triangle, so a choice of sources identifies the
sides of the triangles that are interior with two copies of the chosen sides.  The height function
gives every curve a positive degree, so a class has finitely many decompositions into effective
classes and finitely many labellings.

## Main results

* `GromovWitten.ToricTriangulation.adjacent_unique`: the other triangle of a side is unique.
* `GromovWitten.ToricTriangulation.finite_setOf_list_sum_eq`: finitely many decompositions.
* `GromovWitten.ToricTriangulation.finite_setOf_labelling`: finitely many labellings of a class.
-/

noncomputable section

open Finset

namespace GromovWitten.ToricTriangulation

variable (X : ToricTriangulation)

/-- The interior sides are finitely many. -/
instance : Fintype X.InteriorSide :=
  letI := fun p : (Fin X.numTriangles × Fin 3) × (Fin X.numTriangles × Fin 3) =>
    Classical.propDecidable (X.Adjacent p.1 p.2)
  Subtype.fintype _

/-- The classes of the curves are in the second homology. -/
theorem invariantCurveMonoid_le : X.invariantCurveMonoid ≤ X.secondHomology.toAddSubmonoid :=
  AddSubmonoid.closure_le.2 (Set.range_subset_iff.2 (X.curveClass_mem_secondHomology))

/-- Sides with the same two ends in the same order are the same. -/
theorem eq_of_vertex_eq {a b : Fin X.numTriangles × Fin 3}
    (h0 : X.vertex a.1 a.2 = X.vertex b.1 b.2)
    (h1 : X.vertex a.1 (a.2 + 1) = X.vertex b.1 (b.2 + 1)) : a = b := by
  obtain ⟨h, hh⟩ := X.exists_height
  obtain ⟨σ, i⟩ := a
  obtain ⟨τ, j⟩ := b
  simp only at h0 h1
  by_cases hst : σ = τ
  · subst hst
    rw [X.vertex_injective σ h0]
  exfalso
  have hout : ∀ {σ τ : Fin X.numTriangles} {i j : Fin 3}, σ ≠ τ →
      X.vertex σ i = X.vertex τ j → X.vertex σ (i + 1) = X.vertex τ (j + 1) →
      X.vertex τ (j + 2) ∉ Set.range (X.vertex σ) := by
    rintro σ τ i j hne e0 e1 ⟨k, hk⟩
    refine hne (X.range_injective ?_)
    refine (Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.finite_range _)).symm
    · rintro _ ⟨m, rfl⟩
      have key : ∀ a b : Fin 3, b = a ∨ b = a + 1 ∨ b = a + 2 := by decide
      rcases key j m with rfl | rfl | rfl
      · exact ⟨_, e0⟩
      · exact ⟨_, e1⟩
      · exact ⟨k, hk⟩
    · simp [Set.ncard_range_of_injective, X.vertex_injective _]
  obtain ⟨a, b, c, hon, hoff⟩ := hh σ
  obtain ⟨a', b', c', hon', hoff'⟩ := hh τ
  have hσ := X.det_rotate σ i
  have hτ := X.det_rotate τ j
  have s := hoff τ (j + 2) (hout hst h0 h1)
  have s' := hoff' σ (i + 2) (hout (Ne.symm hst) h0.symm h1.symm)
  have u0 := hon i
  have u1 := hon (i + 1)
  have u2 := hon (i + 2)
  have v0 := hon' j
  have v1 := hon' (j + 1)
  have v2 := hon' (j + 2)
  rw [← h0, ← h1] at hτ
  rw [← h0] at v0
  rw [← h1] at v1
  simp only [planeDet, Prod.fst_sub, Prod.snd_sub] at hσ hτ
  generalize X.vertex σ i = p at *
  generalize X.vertex σ (i + 1) = p' at *
  generalize X.vertex σ (i + 2) = r at *
  generalize X.vertex τ (j + 2) = r' at *
  generalize h p = hp at *
  generalize h p' = hp' at *
  generalize h r = hr at *
  generalize h r' = hr' at *
  set A := a - a'
  set B := b - b'
  have e1 : A * (p'.1 - p.1) + B * (p'.2 - p.2) = 0 := by
    simp only [A, B]; linear_combination u1 - u0 - v1 + v0
  have e2 : A * (r'.1 - r.1) + B * (r'.2 - r.2) = 0 := by
    have hd : (p'.1 - p.1) * (r'.2 - r.2) = (p'.2 - p.2) * (r'.1 - r.1) := by
      linear_combination hτ - hσ
    have ha : ((A * (r'.1 - r.1) + B * (r'.2 - r.2))) * (p'.1 - p.1) = 0 := by
      linear_combination (r'.1 - r.1) * e1 + B * hd
    have hb : ((A * (r'.1 - r.1) + B * (r'.2 - r.2))) * (p'.2 - p.2) = 0 := by
      linear_combination (r'.2 - r.2) * e1 - A * hd
    linear_combination (r.2 - p.2) * ha - (r.1 - p.1) * hb -
      (A * (r'.1 - r.1) + B * (r'.2 - r.2)) * hσ
  simp only [A, B] at e2
  linarith

/-- **The other triangle of a side is unique.** -/
theorem adjacent_unique {a b b' : Fin X.numTriangles × Fin 3} (h : X.Adjacent a b)
    (h' : X.Adjacent a b') : b = b' :=
  X.eq_of_vertex_eq (h.2.symm.trans h'.2) (h.1.symm.trans h'.1)

variable {X}

/-- An interior side is given by its source. -/
theorem InteriorSide.ext_source {e e' : X.InteriorSide} (h : e.source = e'.source) : e = e' := by
  obtain ⟨⟨a, b⟩, hab⟩ := e
  obtain ⟨⟨a', b'⟩, hab'⟩ := e'
  obtain rfl : a = a' := h
  exact Subtype.ext (Prod.ext rfl (X.adjacent_unique hab hab'))

/-- The side at one of the two ends of a side. -/
def sideEnd (e : X.InteriorSide) (b : Bool) : Fin X.numTriangles × Fin 3 :=
  cond b e.target e.source

/-- **The ends of the chosen sides are distinct.** -/
theorem sideEnd_injective (S : X.SourceChoice) :
    Function.Injective fun x : S.sides × Bool => sideEnd (x.1 : X.InteriorSide) x.2 := by
  rintro ⟨⟨e, he⟩, b⟩ ⟨⟨e', he'⟩, b'⟩ h
  have hswap : ∀ e e' : X.InteriorSide, e ∈ S.sides → e' ∈ S.sides → e.source ≠ e'.target :=
    fun e e' he he' h => (S.mem_iff_swap_notMem e').1 he'
      (InteriorSide.ext_source (e := e'.swap) (e' := e) h.symm ▸ he)
  cases b <;> cases b'
  · exact Prod.ext (Subtype.ext (InteriorSide.ext_source h)) rfl
  · exact absurd h (hswap e e' he he')
  · exact absurd h.symm (hswap e' e he' he)
  · refine Prod.ext (Subtype.ext ?_) rfl
    have := InteriorSide.ext_source (e := e.swap) (e' := e'.swap) h
    exact Subtype.ext (Prod.ext (congrArg (fun x => x.1.2) this) (congrArg (fun x => x.1.1) this))

/-- Every interior side is an end of a chosen one. -/
theorem exists_sideEnd (S : X.SourceChoice) {a b : Fin X.numTriangles × Fin 3}
    (h : X.Adjacent a b) : ∃ x : S.sides × Bool, sideEnd (x.1 : X.InteriorSide) x.2 = a := by
  let e : X.InteriorSide := ⟨(a, b), h⟩
  by_cases he : e ∈ S.sides
  · exact ⟨(⟨e, he⟩, false), rfl⟩
  · exact ⟨(⟨e.swap, by
      by_contra hs
      exact he ((S.mem_iff_swap_notMem e).2 hs)⟩, true), rfl⟩

variable (X)

/-- A degree of classes that is positive on the curves. -/
def curveDegree : (ℤ × ℤ →₀ ℤ) →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ (X.exists_degree_pos).choose

/-- The curves have positive degree. -/
theorem curveDegree_pos (e : X.InteriorSide) : 0 < X.curveDegree (curveClass e) :=
  (X.exists_degree_pos).choose_spec e

/-- An effective class is a combination of the curves with coefficients at most its degree. -/
theorem exists_eq_sum_curveClass {c : ℤ × ℤ →₀ ℤ} (hc : c ∈ X.invariantCurveMonoid) :
    ∃ n : X.InteriorSide → ℕ, c = ∑ e, n e • curveClass e ∧
      ∀ e, (n e : ℤ) ≤ X.curveDegree c := by
  classical
  suffices ∃ n : X.InteriorSide → ℕ, c = ∑ e, n e • curveClass e by
    obtain ⟨n, rfl⟩ := this
    refine ⟨n, rfl, fun e => ?_⟩
    rw [map_sum]
    refine le_trans ?_ (single_le_sum (fun e _ => ?_) (mem_univ e))
    · rw [map_nsmul, nsmul_eq_mul]
      exact le_mul_of_one_le_right (by positivity) (X.curveDegree_pos e)
    · rw [map_nsmul]
      exact nsmul_nonneg (X.curveDegree_pos e).le _
  induction hc using AddSubmonoid.closure_induction with
  | mem c hc =>
    obtain ⟨e, rfl⟩ := hc
    exact ⟨Pi.single e 1, by simp [Pi.single_apply]⟩
  | zero => exact ⟨0, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨n, rfl⟩ := ha
    obtain ⟨m, rfl⟩ := hb
    exact ⟨n + m, by simp [add_smul, sum_add_distrib]⟩

/-- Effective classes other than `0` have positive degree. -/
theorem curveDegree_pos_of_mem {c : ℤ × ℤ →₀ ℤ} (hc : c ∈ X.invariantCurveMonoid) (h0 : c ≠ 0) :
    0 < X.curveDegree c := by
  obtain ⟨n, rfl, hn⟩ := X.exists_eq_sum_curveClass hc
  by_contra hle
  exact h0 (sum_eq_zero fun e _ => by
    rw [show n e = 0 by have := hn e; omega, zero_smul])

/-- Finitely many effective classes have a bounded degree. -/
theorem finite_setOf_degree_le (D : ℤ) :
    {c | c ∈ X.invariantCurveMonoid ∧ X.curveDegree c ≤ D}.Finite := by
  refine ((Set.Finite.pi fun _ : X.InteriorSide => Set.finite_Iic D.toNat).image
    fun n => ∑ e, n e • curveClass e).subset ?_
  rintro c ⟨hc, hD⟩
  obtain ⟨n, rfl, hn⟩ := X.exists_eq_sum_curveClass hc
  exact ⟨n, fun e _ => show n e ≤ D.toNat by have := hn e; omega, rfl⟩

/-- The degree of one summand of a decomposition. -/
theorem curveDegree_le_of_mem {l : List (ℤ × ℤ →₀ ℤ)} (hl : ∀ c ∈ l, c ∈ X.invariantCurveMonoid)
    {c : ℤ × ℤ →₀ ℤ} (hc : c ∈ l) : X.curveDegree c ≤ X.curveDegree l.sum := by
  rw [map_list_sum]
  refine List.single_le_sum (fun x hx => ?_) _ (List.mem_map_of_mem hc)
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
  rcases eq_or_ne d 0 with rfl | h
  · simp
  · exact (X.curveDegree_pos_of_mem (hl d hd) h).le

/-- The number of the summands of a decomposition. -/
theorem length_le_curveDegree {l : List (ℤ × ℤ →₀ ℤ)} (hl : ∀ c ∈ l, c ∈ X.invariantCurveMonoid)
    (h0 : (0 : ℤ × ℤ →₀ ℤ) ∉ l) : (l.length : ℤ) ≤ X.curveDegree l.sum := by
  induction l with
  | nil => simp
  | cons c l ih =>
    simp only [List.mem_cons, not_or] at h0
    have := ih (fun d hd => hl d (List.mem_cons_of_mem _ hd)) h0.2
    have := X.curveDegree_pos_of_mem (hl c (List.mem_cons_self ..)) (Ne.symm h0.1)
    simp only [List.length_cons, List.sum_cons, map_add]
    push_cast
    omega

/-- **A class has finitely many decompositions into effective classes other than `0`.** -/
theorem finite_setOf_list_sum_eq (β : ℤ × ℤ →₀ ℤ) :
    {l : List (ℤ × ℤ →₀ ℤ) | (∀ c ∈ l, c ∈ X.invariantCurveMonoid) ∧
      (0 : ℤ × ℤ →₀ ℤ) ∉ l ∧ l.sum = β}.Finite := by
  have := (X.finite_setOf_degree_le (X.curveDegree β)).to_subtype
  refine ((List.finite_length_le _ (X.curveDegree β).toNat).image
    (List.map (Subtype.val : {c | c ∈ X.invariantCurveMonoid ∧ X.curveDegree c ≤ X.curveDegree β} → _))).subset
    ?_
  rintro l ⟨hl, h0, rfl⟩
  have hlen := X.length_le_curveDegree hl h0
  refine ⟨l.pmap Subtype.mk fun c hc => ⟨hl c hc, X.curveDegree_le_of_mem hl hc⟩, ?_, ?_⟩
  · simp only [Set.mem_ofPred_eq, List.length_pmap]
    omega
  · rw [List.map_pmap, List.pmap_eq_map, List.map_id']

/-- **A class has finitely many labellings.** -/
theorem finite_setOf_labelling (S : X.SourceChoice) (β : ℤ × ℤ →₀ ℤ) :
    {L | X.IsGluingLabelling L ∧ labellingClass S L = β}.Finite := by
  classical
  refine (Set.Finite.pi fun _ : Fin X.numTriangles × Fin 3 =>
    TopologicalVertex.finite_setOf_card_le (X.curveDegree β).toNat).subset ?_
  rintro L ⟨hL, hβ⟩ a -
  rw [Set.mem_ofPred_eq]
  by_cases h : ∃ b, X.Adjacent a b
  · obtain ⟨b, hab⟩ := h
    obtain ⟨⟨⟨e, he⟩, t⟩, rfl⟩ := exists_sideEnd S hab
    have hcard : (L (sideEnd e t)).card = (L e.source).card := by
      cases t
      · rfl
      · exact (congrArg YoungDiagram.card (hL.2 _ _ e.2)).trans (Finset.card_map _)
    have hsum : labellingClass S L = ∑ e ∈ univ.filter (· ∈ S.sides),
        (L e.source).card • curveClass e := by
      rw [labellingClass, finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
      exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
    have hle : ((L e.source).card : ℤ) ≤ X.curveDegree β := by
      rw [← hβ, hsum, map_sum]
      refine le_trans ?_ (single_le_sum (fun f _ => ?_)
        (mem_filter.2 ⟨mem_univ e, he⟩))
      · rw [map_nsmul, nsmul_eq_mul]
        exact le_mul_of_one_le_right (by positivity) (X.curveDegree_pos e)
      · rw [map_nsmul]
        exact nsmul_nonneg (X.curveDegree_pos f).le _
    dsimp only
    rw [hcard]
    omega
  · push Not at h
    rw [hL.1 a h]
    exact Nat.zero_le _

end GromovWitten.ToricTriangulation
