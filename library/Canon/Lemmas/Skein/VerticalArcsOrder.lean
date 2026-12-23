/-
Vertical bands over a family of arcs: two families of heights with the same order are isotopic,
and two arcs that meet only at their ends, one above the other, are a stack.
-/
import Canon.Lemmas.Skein.VerticalArcLift
import Canon.Lemmas.Skein.MullerAlgebra
import Canon.Skein.TangleMonoid

/-!
# Vertical bands over several arcs

A finite family of arcs of a surface, with a height function and a half-width for each of them,
gives a family of vertical bands in the thickened surface.  When the bands are separated by
their heights wherever two arcs meet, and at any two ends over one connected component of the
end locus, they parametrise a boundary tangle.  This file shows that the isotopy class of the
tangle depends only on which of the two bands is the upper one at each such place: the heights
and the half-widths are changed along a straight line.

For two arcs that meet only at their ends, the first above the second wherever they meet, the
tangle is the stack of the first arc on the second, so its class in the skein algebra of a
marked surface is the product of the classes of the two arcs.

## Main definitions and statements

* `Skein.arcsTangle h`: the boundary tangle without states whose components are the rectangles
  of a parametrisation `h` without closed bands.
* `Skein.isotopic_arcsTangle_verticalBand`: vertical bands over the same arcs whose heights are
  in the same order are isotopic.
* `Skein.mk_eq_mul_of_two_verticalArcs`: the class of two vertical arcs, the first above the
  second, is the product of their classes.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S}

/-- The boundary tangle without states whose components are the rectangles `a j`. -/
def arcsTangle {m : ℕ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (h : IsTangleParam I X (fun i : Fin 0 => i.elim0) a) : StatedTangle I X Unit :=
  ⟨(bandSystemSet (fun i : Fin 0 => i.elim0) a, bandEnds a fun _ _ => ()),
    ⟨0, m, fun i => i.elim0, a, fun _ _ => (), h, rfl, rfl⟩⟩

/-- The points of the tangle of a family of rectangles are the points of the rectangles. -/
theorem arcsTangle_bands {m : ℕ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (h : IsTangleParam I X (fun i : Fin 0 => i.elim0) a) :
    (arcsTangle h).1.1 = ⋃ j, a j '' bandRect := by
  change bandSystemSet (fun i : Fin 0 => i.elim0) a = _
  rw [bandSystemSet, bandSet_fin_zero, empty_union, arcBandSet]

/-- A combination of two positive numbers with weights `1 - u` and `u`, for `u` between `0` and
`1`, is positive. -/
theorem convexCombination_pos {u x y : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hx : 0 < x) (hy : 0 < y) :
    0 < (1 - u) * x + u * y := by
  rcases hu.1.eq_or_lt with rfl | h0
  · simpa using hx
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hu.2]) hx.le) (mul_pos h0 hy)

/-- **Vertical bands over the same arcs, with heights in the same order, are isotopic.**  Let
`γ j` be arcs of a surface, smooth with nonzero velocity on `[0, 1]`, that meet the boundary
exactly at their two ends, which lie in the end locus.  Let `(η, r)` and `(η', r')` be two
choices of height functions and half-widths such that, wherever two arcs meet or an arc meets
itself, and at any two ends over one connected component of the end locus, the two bands are
separated by their heights for both choices, with the same band above.  Then both families of
vertical bands are boundary tangles, and the two tangles are isotopic. -/
theorem isotopic_arcsTangle_verticalBand {m : ℕ} {γ : Fin m → ℝ → S} {η η' : Fin m → ℝ → ℝ}
    {r r' : Fin m → ℝ}
    (hγ : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (γ j) (Icc 0 1))
    (hγ' : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) I (γ j) (Icc 0 1) t ≠ 0)
    (hη : ∀ j, ContDiffOn ℝ ∞ (η j) (Icc 0 1)) (hη' : ∀ j, ContDiffOn ℝ ∞ (η' j) (Icc 0 1))
    (hr : ∀ j, 0 < r j) (hr' : ∀ j, 0 < r' j)
    (hbd : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (γ j t ∈ I.boundary S ↔ t = 0 ∨ t = 1))
    (hX : ∀ j, γ j 0 ∈ X ∧ γ j 1 ∈ X)
    (hinj : ∀ j j', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, γ j t = γ j' t' →
      (j = j' ∧ t = t') ∨
        (r j + r j' < η j t - η j' t' ∧ r' j + r' j' < η' j t - η' j' t') ∨
        (r j + r j' < η j' t' - η j t ∧ r' j + r' j' < η' j' t' - η' j t))
    (hht : ∀ j j', ∀ t ∈ ({0, 1} : Set ℝ), ∀ t' ∈ ({0, 1} : Set ℝ),
      connectedComponentIn X (γ j t) = connectedComponentIn X (γ j' t') →
      (j = j' ∧ t = t') ∨
        (r j + r j' < η j t - η j' t' ∧ r' j + r' j' < η' j t - η' j' t') ∨
        (r j + r j' < η j' t' - η j t ∧ r' j + r' j' < η' j' t' - η' j t)) :
    ∃ (h : IsTangleParam I X (fun i : Fin 0 => i.elim0)
        fun j => verticalBand (γ j) (η j) (r j))
      (h' : IsTangleParam I X (fun i : Fin 0 => i.elim0)
        fun j => verticalBand (γ j) (η' j) (r' j)),
      (arcsTangle h).IsotopicB (arcsTangle h') := by
  have hgap : ∀ (u : ℝ), u ∈ Icc (0 : ℝ) 1 → ∀ j j' t t',
      ((r j + r j' < η j t - η j' t' ∧ r' j + r' j' < η' j t - η' j' t') ∨
        (r j + r j' < η j' t' - η j t ∧ r' j + r' j' < η' j' t' - η' j t)) →
      ((1 - u) * r j + u * r' j) + ((1 - u) * r j' + u * r' j') <
        |((1 - u) * η j t + u * η' j t) - ((1 - u) * η j' t' + u * η' j' t')| := by
    intro u hu j j' t t' h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := convexCombination_pos hu (sub_pos.2 h1) (sub_pos.2 h2)
      exact lt_abs.2 (Or.inl (by linarith))
    · have := convexCombination_pos hu (sub_pos.2 h1) (sub_pos.2 h2)
      exact lt_abs.2 (Or.inr (by linarith))
  have hfam : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam I X (fun i : Fin 0 => i.elim0)
      (fun j => verticalBand (γ j) (fun t => (1 - u) * η j t + u * η' j t)
        ((1 - u) * r j + u * r' j)) := by
    intro u hu
    refine isTangleParam_verticalArcs (γ := γ)
      (η := fun j t => (1 - u) * η j t + u * η' j t) (r := fun j => (1 - u) * r j + u * r' j)
      (isBandFamily_fin_zero _ _) ?_ hγ hγ'
      (fun j => (contDiffOn_const.mul (hη j)).add (contDiffOn_const.mul (hη' j)))
      (fun j => convexCombination_pos hu (hr j) (hr' j)) ?_ hbd hX ?_
    · rw [bandSet_fin_zero]
      exact disjoint_bot_left
    · intro j j' t ht t' ht' e
      rcases hinj j j' t ht t' ht' e with h | h
      · exact Or.inl h
      · exact Or.inr (hgap u hu j j' t t' h)
    · intro j j' t ht t' ht' e
      rcases hht j j' t ht t' ht' e with h | h
      · exact Or.inl h
      · exact Or.inr (hgap u hu j j' t t' h)
  have e0 : (fun j => verticalBand (γ j) (fun t => (1 - (0 : ℝ)) * η j t + 0 * η' j t)
      ((1 - (0 : ℝ)) * r j + 0 * r' j)) = fun j => verticalBand (γ j) (η j) (r j) := by
    simp only [sub_zero, one_mul, zero_mul, add_zero]
  have e1 : (fun j => verticalBand (γ j) (fun t => (1 - (1 : ℝ)) * η j t + 1 * η' j t)
      ((1 - (1 : ℝ)) * r j + 1 * r' j)) = fun j => verticalBand (γ j) (η' j) (r' j) := by
    simp only [sub_self, zero_mul, one_mul, zero_add]
  have h : IsTangleParam I X (fun i : Fin 0 => i.elim0)
      fun j => verticalBand (γ j) (η j) (r j) := by
    have := hfam 0 (left_mem_Icc.2 zero_le_one)
    rwa [e0] at this
  have h' : IsTangleParam I X (fun i : Fin 0 => i.elim0)
      fun j => verticalBand (γ j) (η' j) (r' j) := by
    have := hfam 1 (right_mem_Icc.2 zero_le_one)
    rwa [e1] at this
  refine ⟨h, h', 0, m, fun _ i => i.elim0,
    fun u j => verticalBand (γ j) (fun t => (1 - u) * η j t + u * η' j t)
      ((1 - u) * r j + u * r' j),
    fun _ _ => (), ⟨fun i => i.elim0, fun j => ?_⟩, hfam, ?_, ?_⟩
  · have hsub : (univ : Set ℝ) ×ˢ bandRect ⊆ (fun p : ℝ × ℝ × ℝ => p.2.1) ⁻¹' Icc (0 : ℝ) 1 :=
      fun p hp => hp.2.1
    have hfst : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun p : ℝ × ℝ × ℝ => γ j p.2.1)
        (univ ×ˢ bandRect) :=
      (hγ j).comp (contDiff_fst.comp contDiff_snd).contMDiff.contMDiffOn hsub
    have hη1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => η j p.2.1) (univ ×ˢ bandRect) :=
      (hη j).comp (contDiff_fst.comp contDiff_snd).contDiffOn hsub
    have hη2 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => η' j p.2.1) (univ ×ˢ bandRect) :=
      (hη' j).comp (contDiff_fst.comp contDiff_snd).contDiffOn hsub
    have hsnd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ =>
        ((1 - p.1) * η j p.2.1 + p.1 * η' j p.2.1) + ((1 - p.1) * r j + p.1 * r' j) * p.2.2)
        (univ ×ˢ bandRect) := by
      have ha : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => 1 - p.1) := by fun_prop
      have hb : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => p.1) := by fun_prop
      have hc : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => ((1 - p.1) * r j + p.1 * r' j) * p.2.2) := by
        fun_prop
      exact ((ha.contDiffOn.mul hη1).add (hb.contDiffOn.mul hη2)).add hc.contDiffOn
    exact hfst.prodMk hsnd.contMDiffOn
  · simp only [sub_zero, one_mul, zero_mul, add_zero]
    rfl
  · simp only [sub_self, zero_mul, one_mul, zero_add]
    rfl

/-! ### Two arcs that meet only at their ends -/

section TwoArcs

variable {γ₁ γ₂ : ℝ → S} {η₁ η₂ : ℝ → ℝ} {r : ℝ}

/-- The data of two arcs as a family indexed by `Fin 2`: the hypotheses of
`Skein.isotopic_arcsTangle_verticalBand` for the two arcs `γ₁`, `γ₂` with the heights `η₁`, `η₂`
and one half-width `r`, against the constant heights `(e + e⁻¹) / 2` and `-(e + e⁻¹) / 2` with
the half-width `(e - e⁻¹) / 2`. -/
theorem exists_isotopic_two_verticalArcs
    (hγ₁ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ₁ (Icc 0 1)) (hγ₂ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ₂ (Icc 0 1))
    (hγ₁' : ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) I γ₁ (Icc 0 1) t ≠ 0)
    (hγ₂' : ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) I γ₂ (Icc 0 1) t ≠ 0)
    (hinj₁ : InjOn γ₁ (Icc 0 1)) (hinj₂ : InjOn γ₂ (Icc 0 1))
    (hbd₁ : ∀ t ∈ Icc (0 : ℝ) 1, (γ₁ t ∈ I.boundary S ↔ t = 0 ∨ t = 1))
    (hbd₂ : ∀ t ∈ Icc (0 : ℝ) 1, (γ₂ t ∈ I.boundary S ↔ t = 0 ∨ t = 1))
    (hX₁ : γ₁ 0 ∈ X ∧ γ₁ 1 ∈ X) (hX₂ : γ₂ 0 ∈ X ∧ γ₂ 1 ∈ X)
    (hcomp₁ : connectedComponentIn X (γ₁ 0) ≠ connectedComponentIn X (γ₁ 1))
    (hcomp₂ : connectedComponentIn X (γ₂ 0) ≠ connectedComponentIn X (γ₂ 1))
    (hmeet : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, γ₁ t = γ₂ t' →
      t ∈ ({0, 1} : Set ℝ) ∧ t' ∈ ({0, 1} : Set ℝ))
    (hη₁ : ContDiffOn ℝ ∞ η₁ (Icc 0 1)) (hη₂ : ContDiffOn ℝ ∞ η₂ (Icc 0 1)) (hr : 0 < r)
    (hsep : ∀ t ∈ ({0, 1} : Set ℝ), ∀ t' ∈ ({0, 1} : Set ℝ),
      connectedComponentIn X (γ₁ t) = connectedComponentIn X (γ₂ t') → η₂ t' + r < η₁ t - r) :
    ∃ (h : IsTangleParam I X (fun i : Fin 0 => i.elim0)
        fun j : Fin 2 => verticalBand (![γ₁, γ₂] j) (![η₁, η₂] j) r)
      (h' : IsTangleParam I X (fun i : Fin 0 => i.elim0)
        fun j : Fin 2 => verticalBand (![γ₁, γ₂] j)
          (![fun _ => (Real.exp 1 + Real.exp (-1)) / 2,
            fun _ => -((Real.exp 1 + Real.exp (-1)) / 2)] j)
          ((Real.exp 1 - Real.exp (-1)) / 2)),
      (arcsTangle h).IsotopicB (arcsTangle h') := by
  have he : Real.exp (-1) < Real.exp 1 := Real.exp_lt_exp.2 (by norm_num)
  have he0 : 0 < Real.exp (-1) := Real.exp_pos _
  have key : ∀ t ∈ ({0, 1} : Set ℝ), ∀ t' ∈ ({0, 1} : Set ℝ),
      connectedComponentIn X (γ₁ t) = connectedComponentIn X (γ₂ t') →
      r + r < η₁ t - η₂ t' ∧
        (Real.exp 1 - Real.exp (-1)) / 2 + (Real.exp 1 - Real.exp (-1)) / 2 <
          (Real.exp 1 + Real.exp (-1)) / 2 - -((Real.exp 1 + Real.exp (-1)) / 2) := by
    intro t ht t' ht' e
    exact ⟨by linarith [hsep t ht t' ht' e], by linarith⟩
  have h01 : ∀ t ∈ ({0, 1} : Set ℝ), t ∈ Icc (0 : ℝ) 1 := by
    rintro t (rfl | rfl)
    · exact left_mem_Icc.2 zero_le_one
    · exact right_mem_Icc.2 zero_le_one
  refine isotopic_arcsTangle_verticalBand (γ := ![γ₁, γ₂]) (η := ![η₁, η₂]) (r := fun _ => r)
    (η' := ![fun _ => (Real.exp 1 + Real.exp (-1)) / 2,
      fun _ => -((Real.exp 1 + Real.exp (-1)) / 2)])
    (r' := fun _ => (Real.exp 1 - Real.exp (-1)) / 2)
    (Fin.forall_fin_two.2 ⟨hγ₁, hγ₂⟩) (Fin.forall_fin_two.2 ⟨hγ₁', hγ₂'⟩)
    (Fin.forall_fin_two.2 ⟨hη₁, hη₂⟩)
    (Fin.forall_fin_two.2 ⟨contDiffOn_const, contDiffOn_const⟩) (fun _ => hr)
    (fun _ => by linarith) (Fin.forall_fin_two.2 ⟨hbd₁, hbd₂⟩) (Fin.forall_fin_two.2 ⟨hX₁, hX₂⟩)
    ?_ ?_
  · refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · intro t ht t' ht' e
      exact Or.inl ⟨rfl, hinj₁ ht ht' e⟩
    · intro t ht t' ht' e
      obtain ⟨h1, h2⟩ := hmeet t ht t' ht' e
      exact Or.inr (Or.inl (key t h1 t' h2 (by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e
        rw [e])))
    · intro t ht t' ht' e
      obtain ⟨h1, h2⟩ := hmeet t' ht' t ht e.symm
      exact Or.inr (Or.inr (key t' h1 t h2 (by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e
        rw [e])))
    · intro t ht t' ht' e
      exact Or.inl ⟨rfl, hinj₂ ht ht' e⟩
  · refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · rintro t (rfl | rfl) t' (rfl | rfl) e
      · exact Or.inl ⟨rfl, rfl⟩
      · exact absurd e hcomp₁
      · exact absurd e.symm hcomp₁
      · exact Or.inl ⟨rfl, rfl⟩
    · intro t ht t' ht' e
      exact Or.inr (Or.inl (key t ht t' ht' e))
    · intro t ht t' ht' e
      exact Or.inr (Or.inr (key t' ht' t ht e.symm))
    · rintro t (rfl | rfl) t' (rfl | rfl) e
      · exact Or.inl ⟨rfl, rfl⟩
      · exact absurd e hcomp₂
      · exact absurd e.symm hcomp₂
      · exact Or.inl ⟨rfl, rfl⟩

/-- Pushing the band of height `0` and half-width `1` over a curve to the positive heights gives
the band between the heights `e⁻¹` and `e`. -/
theorem image_up_band {F : Type*} (γ : ℝ → F) :
    Prod.map id Height.up '' {p : F × ℝ | ∃ t ∈ Icc (0 : ℝ) 1, p.1 = γ t ∧ |p.2 - 0| ≤ 1} =
      {p | ∃ t ∈ Icc (0 : ℝ) 1, p.1 = γ t ∧
        |p.2 - (Real.exp 1 + Real.exp (-1)) / 2| ≤ (Real.exp 1 - Real.exp (-1)) / 2} := by
  ext ⟨z, h⟩
  constructor
  · rintro ⟨⟨z', h'⟩, ⟨t, ht, e, hb⟩, hh⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hh
    rw [sub_zero, abs_le] at hb
    refine ⟨t, ht, e, abs_le.2 ⟨?_, ?_⟩⟩
    · have : Real.exp (-1) ≤ Real.exp h' := Real.exp_le_exp.2 hb.1
      change _ ≤ Real.exp h' - _
      linarith
    · have : Real.exp h' ≤ Real.exp 1 := Real.exp_le_exp.2 hb.2
      change Real.exp h' - _ ≤ _
      linarith
  · rintro ⟨t, ht, e, hb⟩
    rw [abs_le] at hb
    have h1 : Real.exp (-1) ≤ h := by linarith [hb.1]
    have h2 : h ≤ Real.exp 1 := by linarith [hb.2]
    have hpos : 0 < h := (Real.exp_pos _).trans_le h1
    refine ⟨(z, Real.log h), ⟨t, ht, e, ?_⟩, ?_⟩
    · rw [sub_zero, abs_le]
      exact ⟨(Real.le_log_iff_exp_le hpos).2 h1, (Real.log_le_iff_le_exp hpos).2 h2⟩
    · exact Prod.ext rfl (Real.exp_log hpos)

/-- Pushing the band of height `0` and half-width `1` over a curve to the negative heights gives
the band between the heights `-e` and `-e⁻¹`. -/
theorem image_down_band {F : Type*} (γ : ℝ → F) :
    Prod.map id Height.down '' {p : F × ℝ | ∃ t ∈ Icc (0 : ℝ) 1, p.1 = γ t ∧ |p.2 - 0| ≤ 1} =
      {p | ∃ t ∈ Icc (0 : ℝ) 1, p.1 = γ t ∧
        |p.2 - -((Real.exp 1 + Real.exp (-1)) / 2)| ≤ (Real.exp 1 - Real.exp (-1)) / 2} := by
  ext ⟨z, h⟩
  constructor
  · rintro ⟨⟨z', h'⟩, ⟨t, ht, e, hb⟩, hh⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hh
    rw [sub_zero, abs_le] at hb
    refine ⟨t, ht, e, abs_le.2 ⟨?_, ?_⟩⟩
    · have : Real.exp (-h') ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith [hb.1])
      change _ ≤ -Real.exp (-h') - _
      linarith
    · have : Real.exp (-1) ≤ Real.exp (-h') := Real.exp_le_exp.2 (by linarith [hb.2])
      change -Real.exp (-h') - _ ≤ _
      linarith
  · rintro ⟨t, ht, e, hb⟩
    rw [abs_le] at hb
    have h1 : Real.exp (-1) ≤ -h := by linarith [hb.2]
    have h2 : -h ≤ Real.exp 1 := by linarith [hb.1]
    have hpos : 0 < -h := (Real.exp_pos _).trans_le h1
    refine ⟨(z, -Real.log (-h)), ⟨t, ht, e, ?_⟩, ?_⟩
    · rw [sub_zero, abs_le]
      exact ⟨by linarith [(Real.log_le_iff_le_exp hpos).2 h2],
        by linarith [(Real.le_log_iff_exp_le hpos).2 h1]⟩
    · refine Prod.ext rfl ?_
      change -Real.exp (- -Real.log (-h)) = h
      rw [neg_neg, Real.exp_log hpos, neg_neg]

/-- Two vertical arcs that meet only at their ends, the end of the first band above the end of
the second wherever two ends lie over one connected component of the end locus, are a boundary
tangle: there is a tangle whose points are the points of the two bands. -/
theorem exists_tangle_two_verticalArcs
    (hγ₁ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ₁ (Icc 0 1)) (hγ₂ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ₂ (Icc 0 1))
    (hγ₁' : ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) I γ₁ (Icc 0 1) t ≠ 0)
    (hγ₂' : ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) I γ₂ (Icc 0 1) t ≠ 0)
    (hinj₁ : InjOn γ₁ (Icc 0 1)) (hinj₂ : InjOn γ₂ (Icc 0 1))
    (hbd₁ : ∀ t ∈ Icc (0 : ℝ) 1, (γ₁ t ∈ I.boundary S ↔ t = 0 ∨ t = 1))
    (hbd₂ : ∀ t ∈ Icc (0 : ℝ) 1, (γ₂ t ∈ I.boundary S ↔ t = 0 ∨ t = 1))
    (hX₁ : γ₁ 0 ∈ X ∧ γ₁ 1 ∈ X) (hX₂ : γ₂ 0 ∈ X ∧ γ₂ 1 ∈ X)
    (hcomp₁ : connectedComponentIn X (γ₁ 0) ≠ connectedComponentIn X (γ₁ 1))
    (hcomp₂ : connectedComponentIn X (γ₂ 0) ≠ connectedComponentIn X (γ₂ 1))
    (hmeet : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, γ₁ t = γ₂ t' →
      t ∈ ({0, 1} : Set ℝ) ∧ t' ∈ ({0, 1} : Set ℝ))
    (hη₁ : ContDiffOn ℝ ∞ η₁ (Icc 0 1)) (hη₂ : ContDiffOn ℝ ∞ η₂ (Icc 0 1)) (hr : 0 < r)
    (hsep : ∀ t ∈ ({0, 1} : Set ℝ), ∀ t' ∈ ({0, 1} : Set ℝ),
      connectedComponentIn X (γ₁ t) = connectedComponentIn X (γ₂ t') → η₂ t' + r < η₁ t - r) :
    ∃ T : StatedTangle I X Unit,
      T.1.1 = {p | ∃ t ∈ Icc (0 : ℝ) 1, p.1 = γ₁ t ∧ |p.2 - η₁ t| ≤ r} ∪
        {p | ∃ t ∈ Icc (0 : ℝ) 1, p.1 = γ₂ t ∧ |p.2 - η₂ t| ≤ r} := by
  obtain ⟨h, -, -⟩ := exists_isotopic_two_verticalArcs hγ₁ hγ₂ hγ₁' hγ₂' hinj₁ hinj₂ hbd₁
    hbd₂ hX₁ hX₂ hcomp₁ hcomp₂ hmeet hη₁ hη₂ hr hsep
  refine ⟨arcsTangle h, ?_⟩
  rw [arcsTangle_bands]
  ext x
  simp only [mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    mem_union, image_verticalBand_bandRect _ _ hr]

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S] (o : Manifold.Orientation I S)
  (R : Type*) [CommRing R] (q : Rˣ)

/-- **Two vertical arcs, the first above the second, are a product.**  Let `γ₁` and `γ₂` be arcs
of a surface, smooth with nonzero velocity and injective on `[0, 1]`, that meet the boundary
exactly at their ends, which lie in the end locus `X`; the two ends of each arc lie over
different connected components of `X`, and the two arcs meet only at their ends.  Let a tangle
`T` be the union of the vertical bands of half-width `r` over the two arcs at the heights `η₁`
and `η₂`, the end of the first band lying above the end of the second band wherever two ends
lie over one connected component of `X`.  Then the bands of height `0` and half-width `1` over
the two arcs are boundary tangles, and in the skein algebra of the marked surface the class of
`T` is the product of the class of the first and the class of the second. -/
theorem mk_eq_mul_of_two_verticalArcs
    (hγ₁ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ₁ (Icc 0 1)) (hγ₂ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ₂ (Icc 0 1))
    (hγ₁' : ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) I γ₁ (Icc 0 1) t ≠ 0)
    (hγ₂' : ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) I γ₂ (Icc 0 1) t ≠ 0)
    (hinj₁ : InjOn γ₁ (Icc 0 1)) (hinj₂ : InjOn γ₂ (Icc 0 1))
    (hbd₁ : ∀ t ∈ Icc (0 : ℝ) 1, (γ₁ t ∈ I.boundary S ↔ t = 0 ∨ t = 1))
    (hbd₂ : ∀ t ∈ Icc (0 : ℝ) 1, (γ₂ t ∈ I.boundary S ↔ t = 0 ∨ t = 1))
    (hX₁ : γ₁ 0 ∈ X ∧ γ₁ 1 ∈ X) (hX₂ : γ₂ 0 ∈ X ∧ γ₂ 1 ∈ X)
    (hcomp₁ : connectedComponentIn X (γ₁ 0) ≠ connectedComponentIn X (γ₁ 1))
    (hcomp₂ : connectedComponentIn X (γ₂ 0) ≠ connectedComponentIn X (γ₂ 1))
    (hmeet : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, γ₁ t = γ₂ t' →
      t ∈ ({0, 1} : Set ℝ) ∧ t' ∈ ({0, 1} : Set ℝ))
    (hη₁ : ContDiffOn ℝ ∞ η₁ (Icc 0 1)) (hη₂ : ContDiffOn ℝ ∞ η₂ (Icc 0 1)) (hr : 0 < r)
    (hsep : ∀ t ∈ ({0, 1} : Set ℝ), ∀ t' ∈ ({0, 1} : Set ℝ),
      connectedComponentIn X (γ₁ t) = connectedComponentIn X (γ₂ t') → η₂ t' + r < η₁ t - r)
    {T : StatedTangle I X Unit}
    (hT : T.1.1 = {p | ∃ t ∈ Icc (0 : ℝ) 1, p.1 = γ₁ t ∧ |p.2 - η₁ t| ≤ r} ∪
      {p | ∃ t ∈ Icc (0 : ℝ) 1, p.1 = γ₂ t ∧ |p.2 - η₂ t| ≤ r}) :
    ∃ (h₁ : IsTangleParam I X (fun i : Fin 0 => i.elim0)
        (fun _ : Fin 1 => verticalBand γ₁ (fun _ => 0) 1))
      (h₂ : IsTangleParam I X (fun i : Fin 0 => i.elim0)
        (fun _ : Fin 1 => verticalBand γ₂ (fun _ => 0) 1)),
      MullerSkein.mk o X R q T =
        MullerSkein.mk o X R q (arcTangle h₁ () ()) *
          MullerSkein.mk o X R q (arcTangle h₂ () ()) := by
  obtain ⟨h, h', hiso⟩ := exists_isotopic_two_verticalArcs hγ₁ hγ₂ hγ₁' hγ₂' hinj₁ hinj₂ hbd₁
    hbd₂ hX₁ hX₂ hcomp₁ hcomp₂ hmeet hη₁ hη₂ hr hsep
  have hρ : 0 < (Real.exp 1 - Real.exp (-1)) / 2 := by
    have : Real.exp (-1) < Real.exp 1 := Real.exp_lt_exp.2 (by norm_num)
    linarith
  have h₁ : IsTangleParam I X (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand γ₁ (fun _ => 0) 1) :=
    isTangleParam_verticalArc _ hγ₁ hγ₁' contDiffOn_const one_pos hinj₁ hbd₁ hX₁.1 hX₁.2
      (fun e => absurd e hcomp₁)
  have h₂ : IsTangleParam I X (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand γ₂ (fun _ => 0) 1) :=
    isTangleParam_verticalArc _ hγ₂ hγ₂' contDiffOn_const one_pos hinj₂ hbd₂ hX₂.1 hX₂.2
      (fun e => absurd e hcomp₂)
  have hT' : T = arcsTangle h := by
    refine StatedTangle.ext_of_fst_eq ?_
    rw [hT, arcsTangle_bands]
    ext x
    simp only [mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      mem_union, image_verticalBand_bandRect _ _ hr]
  have hstack : arcsTangle h' = (arcTangle h₁ () ()).stack (arcTangle h₂ () ()) := by
    refine StatedTangle.ext_of_fst_eq ?_
    change _ = Prod.map id Height.up '' (arcTangle h₁ () ()).1.1 ∪
      Prod.map id Height.down '' (arcTangle h₂ () ()).1.1
    rw [arcsTangle_bands, arcTangle_bands, arcTangle_bands,
      image_verticalBand_bandRect _ _ one_pos, image_verticalBand_bandRect _ _ one_pos,
      image_up_band, image_down_band]
    ext x
    simp only [mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      mem_union, image_verticalBand_bandRect _ _ hρ]
  refine ⟨h₁, h₂, ?_⟩
  rw [hT', MullerSkein.mk_eq_of_isotopic o X R q hiso, hstack, MullerSkein.mk_mul_mk]

end TwoArcs

end Skein
