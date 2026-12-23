/-
The covering of a glued space given by a cocycle on its edges.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.EndPair
import Canon.Lemmas.Topology.TetrahedralGluing.Hausdorff
import Canon.Lemmas.Topology.TetrahedralGluing.Interiors
import Mathlib.Topology.Covering.Quotient
import Mathlib.Analysis.Convex.StdSimplex

/-!
# Coverings from edge cocycles

An edge cocycle of a gluing with values in an abelian group `A` gives to every two corners of a
tetrahedron an element of `A`, additive on corners and the same on the two sides of a face.  It
glues copies of the tetrahedra, one for each element of `A`, to a gluing on which `A` acts.  When
no edge is glued to itself reversed and `A` is finite, the action is free and the projection is a
covering map of the glued space.

This file contains lemmas and auxiliary definitions only.
-/

open Equiv

namespace NormalSurfaces

open TetrahedralGluing

/-- A cochain on the oriented edges of the tetrahedra that is closed on each triangle and agrees
across the faces. -/
structure IsEdgeCocycle {τ : Type} (g : TetrahedralGluing τ) {A : Type*} [AddCommGroup A]
    (c : τ → Fin 4 → Fin 4 → A) : Prop where
  /-- Two sides of a triangle add up to the third. -/
  add : ∀ t i j k, c t i j + c t j k = c t i k
  /-- Glued edges have one value. -/
  glued : ∀ f i j, i ≠ f.2 → j ≠ f.2 →
    c (g.partner f).1 (g.vertexMap f i) (g.vertexMap f j) = c f.1 i j

/-- A cocycle is exact when it is the difference of a function on the vertices. -/
def IsExactCocycle {τ : Type} (g : TetrahedralGluing τ) {A : Type*} [AddCommGroup A]
    (c : τ → Fin 4 → Fin 4 → A) : Prop :=
  ∃ u : τ → Fin 4 → A, (∀ f i, i ≠ f.2 → u (g.partner f).1 (g.vertexMap f i) = u f.1 i) ∧
    ∀ t i j, c t i j = u t j - u t i

namespace IsEdgeCocycle

variable {τ : Type} {g : TetrahedralGluing τ} {A : Type} [AddCommGroup A]
  {c : τ → Fin 4 → Fin 4 → A} (hc : IsEdgeCocycle g c)

/-- The change of sheet across a face. -/
def shift (_ : IsEdgeCocycle g c) (f : τ × Fin 4) : A :=
  c f.1 0 (f.2 + 1) - c (g.partner f).1 0 (g.vertexMap f (f.2 + 1))

/-- The change of sheet can be read at any corner of the face. -/
theorem shift_eq {f : τ × Fin 4} {i : Fin 4} (hi : i ≠ f.2) :
    hc.shift f = c f.1 0 i - c (g.partner f).1 0 (g.vertexMap f i) := by
  have hne : f.2 + 1 ≠ f.2 := by simp
  rw [shift, ← hc.add f.1 0 i (f.2 + 1),
    ← hc.add (g.partner f).1 0 (g.vertexMap f i) (g.vertexMap f (f.2 + 1)), hc.glued f _ _ hi hne]
  abel

/-- The changes of sheet across a face and back cancel. -/
theorem shift_partner (f : τ × Fin 4) : hc.shift f + hc.shift (g.partner f) = 0 := by
  have hne : f.2 + 1 ≠ f.2 := by simp
  have hne' : g.vertexMap f (f.2 + 1) ≠ (g.partner f).2 := by
    rw [← g.vertexMap_self f]
    exact (g.vertexMap f).injective.ne hne
  rw [hc.shift_eq hne, hc.shift_eq hne', g.partner_partner, g.vertexMap_partner,
    Perm.inv_def, Equiv.symm_apply_apply]
  abel

/-- The gluing of the copies of the tetrahedra. -/
def cover : TetrahedralGluing (τ × A) where
  partner F := (((g.partner (F.1.1, F.2)).1, F.1.2 + hc.shift (F.1.1, F.2)),
    (g.partner (F.1.1, F.2)).2)
  vertexMap F := g.vertexMap (F.1.1, F.2)
  partner_partner F := by
    obtain ⟨⟨t, a⟩, i⟩ := F
    have h := hc.shift_partner (t, i)
    simp [g.partner_partner, add_assoc, h]
  partner_ne F h := g.partner_ne (F.1.1, F.2)
    (Prod.ext (congrArg (fun G => G.1.1) h) (congrArg (fun G => G.2) h))
  vertexMap_self F := g.vertexMap_self (F.1.1, F.2)
  vertexMap_partner F := g.vertexMap_partner (F.1.1, F.2)

/-- A point of the covering from a tetrahedron, a sheet and a point of the simplex. -/
abbrev sheetPoint (t : τ) (a : A) (x : stdSimplex ℝ (Fin 4)) : hc.cover.space :=
  Quot.mk _ ⟨(t, a), x⟩

/-- The projection of the covering. -/
def proj : hc.cover.space → g.space :=
  Quot.lift (fun p => Quot.mk g.Glued ⟨p.1.1, p.2⟩) fun _ _ ⟨i, hi, hq, hx⟩ =>
    Quot.sound ⟨i, hi, congrArg Prod.fst hq, hx⟩

/-- Glued points are glued in the sheets that differ by the shift. -/
theorem exists_sheetPoint_of_glued {p q : Σ _ : τ, stdSimplex ℝ (Fin 4)} (h : g.Glued p q)
    (a : A) : ∃ b, hc.sheetPoint p.1 a p.2 = hc.sheetPoint q.1 b q.2 := by
  obtain ⟨i, hi, hq, hx⟩ := h
  exact ⟨a + hc.shift (p.1, i), Quot.sound ⟨i, hi, Prod.ext hq rfl, hx⟩⟩

/-- Points with one projection differ by a sheet. -/
theorem exists_eq_sheetPoint {p q : Σ _ : τ, stdSimplex ℝ (Fin 4)}
    (h : Quot.mk g.Glued p = Quot.mk g.Glued q) (a : A) :
    ∃ b, hc.sheetPoint p.1 a p.2 = hc.sheetPoint q.1 b q.2 := by
  let S : Set (Σ _ : τ, stdSimplex ℝ (Fin 4)) :=
    {r | ∃ b, hc.sheetPoint p.1 a p.2 = hc.sheetPoint r.1 b r.2}
  refine TetrahedralGluing.mem_of_mk_eq (S := S) (fun r hr s hrs => ?_) ⟨a, rfl⟩ h
  obtain ⟨b, hb⟩ := hr
  obtain ⟨b', hb'⟩ := hc.exists_sheetPoint_of_glued hrs b
  exact ⟨b', hb.trans hb'⟩

/-- The translation of the sheets. -/
def translate (b : A) : hc.cover.space → hc.cover.space :=
  Quot.lift (fun p => hc.sheetPoint p.1.1 (b + p.1.2) p.2) fun _ _ ⟨i, hi, hq, hx⟩ =>
    Quot.sound ⟨i, hi, by rw [← hq]; simp only [cover, add_assoc], hx⟩

/-- The group of the sheets acts on the covering by translation. -/
@[implicit_reducible]
def deckAction : MulAction (Multiplicative A) hc.cover.space where
  smul b := hc.translate b.toAdd
  one_smul p := by
    induction p using Quot.ind with
    | _ p => exact congrArg (hc.sheetPoint p.1.1 · p.2) (zero_add _)
  mul_smul b b' p := by
    induction p using Quot.ind with
    | _ p => exact congrArg (hc.sheetPoint p.1.1 · p.2) (add_assoc _ _ _)

/-- **The sheets over a point are different** when no edge is glued to itself reversed. -/
theorem eq_of_sheetPoint_eq (hrev : g.HasNoReversedEdge) {t : τ} {a a' : A}
    {x : stdSimplex ℝ (Fin 4)} (h : hc.sheetPoint t a x = hc.sheetPoint t a' x) : a = a' := by
  by_cases h1 : ∃ z, ∀ k, (x : Fin 4 → ℝ) k = 0 → k = z
  · obtain ⟨z, hz⟩ := h1
    by_cases h0 : ∀ k, (x : Fin 4 → ℝ) k ≠ 0
    · exact congrArg Prod.snd (Sigma.mk.inj_iff.1
        (TetrahedralGluing.eq_of_mk_eq_of_interior (p := ⟨(t, a), x⟩) h0 h)).1
    push Not at h0
    obtain ⟨k, hk⟩ := h0
    have hzz : (x : Fin 4 → ℝ) z = 0 := hz k hk ▸ hk
    set m : Σ _ : τ × A, stdSimplex ℝ (Fin 4) :=
      ⟨(hc.cover.partner ((t, a), z)).1, relabelPoint (hc.cover.vertexMap ((t, a), z))⁻¹ x⟩
      with hm
    have hm0 : ∀ k, (m.2 : Fin 4 → ℝ) k = 0 → k = (g.partner (t, z)).2 := fun k hk => by
      rw [← g.vertexMap_self (t, z)]
      have := hz _ hk
      simpa [cover, Perm.inv_def, Equiv.symm_apply_eq] using this
    have hmem : (⟨(t, a'), x⟩ : Σ _ : τ × A, stdSimplex ℝ (Fin 4)) ∈
        ({⟨(t, a), x⟩, m} : Set _) := by
      refine TetrahedralGluing.mem_of_mk_eq (fun p hp q hpq => ?_) (Or.inl rfl) h
      rcases hp with rfl | rfl
      · exact Or.inr (eq_of_glued_of_unique hz hpq)
      · have hp' : ∀ k, (m.2 : Fin 4 → ℝ) k = 0 → k = (hc.cover.partner ((t, a), z)).2 := hm0
        refine Or.inl ((eq_of_glued_of_unique hp' hpq).trans ?_)
        simp only [hm, Prod.mk.eta, hc.cover.partner_partner, hc.cover.vertexMap_partner]
        refine Sigma.ext rfl (heq_of_eq ?_)
        ext c
        simp
    rcases hmem with e | e
    · exact (congrArg (fun p : Σ _ : τ × A, stdSimplex ℝ (Fin 4) => p.1.2) e).symm
    · have ht : t = (g.partner (t, z)).1 :=
        congrArg (fun p : Σ _ : τ × A, stdSimplex ℝ (Fin 4) => p.1.1) e
      have hx : x = m.2 := eq_of_heq (Sigma.mk.inj_iff.1 e).2
      exact absurd (Prod.ext ht.symm (hm0 z (by rw [← hx]; exact hzz)).symm)
        (g.partner_ne (t, z))
  · push Not at h1
    obtain ⟨i₀, hi₀⟩ : ∃ i, (x : Fin 4 → ℝ) i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact zero_ne_one ((Finset.sum_eq_zero fun i _ => hall i).symm.trans x.2.2)
    obtain ⟨z, hz, -⟩ := h1 i₀
    obtain ⟨z', hz', hzz'⟩ := h1 z
    have key : ∀ z z' i : Fin 4, z' ≠ z → z ≠ i → z' ≠ i →
        ∃ l, l ≠ z ∧ l ≠ z' ∧ ∀ k, k = z ∨ k = z' ∨ k = i ∨ k = l := by decide
    obtain ⟨l, -, -, hl⟩ := key z z' i₀ hzz' (fun e => hi₀ (e ▸ hz)) (fun e => hi₀ (e ▸ hz'))
    obtain ⟨j₀, hj₀, hsupp⟩ : ∃ j, (x : Fin 4 → ℝ) j ≠ 0 ∧
        ∀ k, (x : Fin 4 → ℝ) k ≠ 0 → k = i₀ ∨ k = j := by
      by_cases hxl : (x : Fin 4 → ℝ) l = 0
      · refine ⟨i₀, hi₀, fun k hk => Or.inl ?_⟩
        rcases hl k with rfl | rfl | rfl | rfl <;> first | rfl | exact absurd ‹_› hk
      · refine ⟨l, hxl, fun k hk => ?_⟩
        rcases hl k with rfl | rfl | e | e
        · exact absurd hz hk
        · exact absurd hz' hk
        · exact Or.inl e
        · exact Or.inr e
    let S : Set (Σ _ : τ × A, stdSimplex ℝ (Fin 4)) :=
      {q | ∃ e : Perm (Fin 4), (∀ k, (q.2 : Fin 4 → ℝ) (e k) = (x : Fin 4 → ℝ) k) ∧
        g.endPair (q.1.1, e i₀, e j₀) = g.endPair (t, i₀, j₀) ∧
        q.1.2 + c q.1.1 0 (e i₀) = a + c t 0 i₀}
    have hS : (⟨(t, a'), x⟩ : Σ _ : τ × A, stdSimplex ℝ (Fin 4)) ∈ S := by
      refine TetrahedralGluing.mem_of_mk_eq ?_ ⟨1, fun _ => rfl, rfl, rfl⟩ h
      rintro ⟨⟨s, b⟩, y⟩ ⟨e, hy, hpair, hval⟩ ⟨⟨s', b'⟩, y'⟩ ⟨d, hd, hs, hy'⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs
      have hdi : d ≠ e i₀ := fun h => hi₀ ((hy i₀).symm.trans (h ▸ hd))
      have hdj : d ≠ e j₀ := fun h => hj₀ ((hy j₀).symm.trans (h ▸ hd))
      refine ⟨g.vertexMap (s, d) * e, fun k => (hy' (e k)).trans (hy k), ?_, ?_⟩
      · exact (g.endPair_map hdi hdj).trans hpair
      · rw [← hval]
        simp only [Perm.mul_apply]
        rw [hc.shift_eq (f := (s, d)) hdi.symm]
        abel
    obtain ⟨e, hy, hpair, hval⟩ := hS
    rcases hsupp (e i₀) (fun h => hi₀ ((hy i₀).symm.trans h)) with ei | ei
    · rw [ei] at hval
      exact (add_right_cancel hval).symm
    · rcases eq_or_ne j₀ i₀ with ej | ej
      · rw [ei, ej] at hval
        exact (add_right_cancel hval).symm
      · rcases hsupp (e j₀) (fun h => hj₀ ((hy j₀).symm.trans h)) with ej' | ej'
        · rw [ei, ej'] at hpair
          exact absurd hpair.symm (hrev t i₀ j₀ ej.symm)
        · exact absurd (e.injective (ei.trans ej'.symm)) ej.symm

/-- **The projection of the covering is a covering map with the group of the sheets.** -/
theorem isQuotientCoveringMap_proj [Finite τ] [Finite A] (hrev : g.HasNoReversedEdge) :
    let _ := hc.deckAction
    IsQuotientCoveringMap hc.proj (Multiplicative A) := by
  let _ := hc.deckAction
  have := g.t2Space_space
  have := hc.cover.t2Space_space
  have := hc.cover.compactSpace_space
  have : ContinuousConstSMul (Multiplicative A) hc.cover.space :=
    ⟨fun b => continuous_quot_lift _ (continuous_quot_mk.comp (continuous_sigma fun q =>
      (continuous_sigmaMk (σ := fun _ : τ × A => stdSimplex ℝ (Fin 4))
        (i := (q.1, b.toAdd + q.2)))))⟩
  have hcont : Continuous hc.proj :=
    continuous_quot_lift _ (continuous_quot_mk.comp (continuous_sigma fun q =>
      (continuous_sigmaMk (σ := fun _ : τ => stdSimplex ℝ (Fin 4)) (i := q.1))))
  have hsurj : Function.Surjective hc.proj := by
    rintro ⟨⟨t, x⟩⟩
    exact ⟨hc.sheetPoint t 0 x, rfl⟩
  have hq : Topology.IsQuotientMap hc.proj :=
    hcont.isClosedMap.isQuotientMap hcont hsurj
  have hcancel : IsCancelSMul (Multiplicative A) hc.cover.space :=
    isCancelSMul_iff_eq_one_of_smul_eq.2 fun b p h => by
      obtain ⟨⟨⟨t, a⟩, x⟩, rfl⟩ := Quot.exists_rep p
      refine Multiplicative.toAdd.injective ?_
      have h' : b.toAdd + a = a := hc.eq_of_sheetPoint_eq hrev h
      simpa using h'
  refine hq.isQuotientCoveringMap_of_properlyDiscontinuousSMul fun {p q} => ?_
  constructor
  · intro h
    induction p using Quot.ind with
    | _ p =>
      induction q using Quot.ind with
      | _ q =>
        obtain ⟨⟨s, a⟩, x⟩ := p
        obtain ⟨⟨t, b⟩, y⟩ := q
        obtain ⟨b', hb'⟩ := hc.exists_eq_sheetPoint (p := ⟨s, x⟩) (q := ⟨t, y⟩) h a
        exact ⟨Multiplicative.ofAdd (b' - b),
          (congrArg (hc.sheetPoint t · y) (sub_add_cancel b' b)).trans hb'.symm⟩
  · rintro ⟨b, rfl⟩
    induction q using Quot.ind with
    | _ q => rfl

end IsEdgeCocycle

end NormalSurfaces
