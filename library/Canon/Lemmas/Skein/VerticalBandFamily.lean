/-
Vertical bands over a system of closed curves form a family of bands.
-/
import Canon.Skein.FramedLink
import Canon.Lemmas.Skein.VerticalBand
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Vertical bands as framed links

The vertical bands over a system of smooth closed curves in a surface `F`, with heights that
separate the curves wherever they meet, form a family of bands in `F × ℝ` in the sense of
`Skein.IsBandFamily`, hence a framed link.

## Main results

* `Skein.isBandFamily_verticalBand`: the general statement, for immersed curves with heights.
* `Skein.isBandFamily_verticalBand_const`: simple closed curves at constant heights, the heights
  of two curves that meet being separated.
* `Skein.bandSet_verticalBand_const`: the set swept out in the second case is a union of products
  of a curve with an interval of heights.
* `Skein.isBandFamily_verticalBand_lerp`, `Skein.contMDiff_verticalBand_lerp`: two systems of
  constant heights over the same curves, in the same vertical order wherever two curves meet, are
  joined by a smooth family of such systems.
* `Skein.exists_isBandFamily_iUnion_prod_Icc`: a union of products of simple closed curves with
  intervals of heights is swept out by bands.
* `Skein.FramedLink.bandIsotopic_of_iUnion_prod_Icc`: two framed links of this form over the same
  curves, in the same vertical order wherever two curves meet, are joined by an isotopy of bands.
* `Skein.FramedLink.bandIsotopic_of_curve_family`: an isotopy of systems of disjoint simple closed
  curves of `F` gives an isotopy of bands between the framed links over them.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- A point of `F × ℝ` is an interior point exactly when its first coordinate is an interior
point of `F`. -/
theorem isInteriorPoint_prod_real_iff {p : F × ℝ} :
    (I.prod 𝓘(ℝ, ℝ)).IsInteriorPoint p ↔ I.IsInteriorPoint p.1 := by
  have h : p ∈ (I.prod 𝓘(ℝ, ℝ)).interior (F × ℝ) ↔ p.1 ∈ I.interior F := by
    rw [ModelWithCorners.interior_prod, Set.mem_prod,
      ModelWithCorners.interior_eq_univ (I := 𝓘(ℝ, ℝ)) (M := ℝ)]
    simp
  exact h

/-- Vertical bands over a system of closed curves form a family of bands.  The curves `γ i` are
smooth immersed curves of period `1` in the interior of `F`, the heights `h i` are smooth of
period `1`, and the `i`-th band has half-height `r i > 0`.  Whenever two parameters give the same
point of `F`, either they are parameters of the same curve differing by an integer, or the
heights there differ by more than `r i + r j`. -/
theorem isBandFamily_verticalBand {n : ℕ} {γ : Fin n → ℝ → F} {h : Fin n → ℝ → ℝ}
    {r : Fin n → ℝ} (hr : ∀ i, 0 < r i) (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i))
    (hh : ∀ i, ContDiff ℝ ∞ (h i)) (hγp : ∀ i, Function.Periodic (γ i) 1)
    (hhp : ∀ i, Function.Periodic (h i) 1) (himm : ∀ i t, mfderiv 𝓘(ℝ, ℝ) I (γ i) t ≠ 0)
    (hsep : ∀ i j t t', γ i t = γ j t' →
      (i = j ∧ ∃ k : ℤ, t' = t + k) ∨ r i + r j < |h i t - h j t'|)
    (hint : ∀ i t, I.IsInteriorPoint (γ i t)) :
    IsBandFamily (I.prod 𝓘(ℝ, ℝ)) fun i => verticalBand (γ i) (h i) (r i) := by
  refine ⟨fun i => contMDiff_verticalBand (hγ i) (hh i) (r i),
    fun i s t => verticalBand_add_period (hγp i) (hhp i) (r i) s t,
    fun i s t _ => mfderiv_verticalBand_injective (hr i).ne'
      ((hγ i).mdifferentiableAt (by simp)) ((hh i).differentiable (by simp) _) (himm i s),
    fun i j s t s' t' ht ht' heq => ?_, fun i s t _ => ?_⟩
  · have h1 : γ i s = γ j s' := congrArg Prod.fst heq
    have h2 : h i s + r i * t = h j s' + r j * t' := congrArg Prod.snd heq
    rcases hsep i j s s' h1 with ⟨rfl, k, hk⟩ | hlt
    · have hht : h i s' = h i s := by
        rw [hk]
        simpa using (hhp i).int_mul k s
      refine ⟨rfl, ?_, k, hk⟩
      rw [hht] at h2
      exact mul_left_cancel₀ (hr i).ne' (add_left_cancel h2)
    · exfalso
      have h3 : h i s - h j s' = r j * t' - r i * t := by linarith
      rw [h3] at hlt
      rw [abs_le] at ht ht'
      have h4 : |r j * t' - r i * t| ≤ r i + r j := by
        rw [abs_le]
        constructor <;>
          nlinarith [mul_nonneg (hr i).le (sub_nonneg.2 ht.2),
            mul_nonneg (hr i).le (sub_nonneg.2 ht.1), mul_nonneg (hr j).le (sub_nonneg.2 ht'.2),
            mul_nonneg (hr j).le (sub_nonneg.2 ht'.1)]
      linarith
  · exact isInteriorPoint_prod_real_iff.2 (hint i s)

/-- Vertical bands of constant heights over simple closed curves form a family of bands.  The
curves `γ i` are smooth immersed curves of period `1` in the interior of `F`, each injective up
to its period; the `i`-th band has height `m i` and half-height `r i > 0`, and whenever two
different curves meet, their intervals of heights are disjoint. -/
theorem isBandFamily_verticalBand_const {n : ℕ} {γ : Fin n → ℝ → F} {m r : Fin n → ℝ}
    (hr : ∀ i, 0 < r i) (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i))
    (hγp : ∀ i, Function.Periodic (γ i) 1)
    (himm : ∀ i t, mfderiv 𝓘(ℝ, ℝ) I (γ i) t ≠ 0)
    (hinj : ∀ i t t', γ i t = γ i t' → ∃ k : ℤ, t' = t + k)
    (hsep : ∀ i j, i ≠ j → (∃ t t', γ i t = γ j t') → r i + r j < |m i - m j|)
    (hint : ∀ i t, I.IsInteriorPoint (γ i t)) :
    IsBandFamily (I.prod 𝓘(ℝ, ℝ)) fun i => verticalBand (γ i) (fun _ => m i) (r i) := by
  refine isBandFamily_verticalBand hr hγ (fun _ => contDiff_const) hγp (fun _ _ => rfl) himm
    (fun i j t t' e => ?_) hint
  by_cases hij : i = j
  · subst hij
    exact Or.inl ⟨rfl, hinj i t t' e⟩
  · exact Or.inr (hsep i j hij ⟨t, t', e⟩)

omit [TopologicalSpace F] in
/-- The set swept out by vertical bands of constant heights `m i` and half-heights `r i > 0` over
a system of curves is the union of the products of the `i`-th curve with the interval
`[m i - r i, m i + r i]` of heights. -/
theorem bandSet_verticalBand_const {n : ℕ} (γ : Fin n → ℝ → F) (m : Fin n → ℝ) {r : Fin n → ℝ}
    (hr : ∀ i, 0 < r i) :
    bandSet (fun i => verticalBand (γ i) (fun _ => m i) (r i)) =
      ⋃ i, range (γ i) ×ˢ Icc (m i - r i) (m i + r i) := by
  ext ⟨x, y⟩
  simp only [bandSet, mem_ofPred_eq, verticalBand_apply, Prod.mk.injEq, mem_prod, mem_iUnion,
    mem_range, mem_Icc]
  constructor
  · rintro ⟨i, s, t, ht, rfl, rfl⟩
    rw [abs_le] at ht
    refine ⟨i, ⟨s, rfl⟩, ?_, ?_⟩ <;> nlinarith [ht.1, ht.2, hr i]
  · rintro ⟨i, ⟨s, rfl⟩, h1, h2⟩
    refine ⟨i, s, (y - m i) / r i, ?_, rfl, ?_⟩
    · rw [abs_le]
      constructor
      · rw [le_div_iff₀ (hr i)]; linarith
      · rw [div_le_iff₀ (hr i)]; linarith
    · field_simp [(hr i).ne']
      ring

omit [TopologicalSpace F] in
/-- The set swept out by vertical bands of one constant height `m` and one half-height `r > 0`
over a system of curves is the product of the union of the curves with the interval
`[m - r, m + r]` of heights. -/
theorem bandSet_verticalBand_const_const {n : ℕ} (γ : Fin n → ℝ → F) (m : ℝ) {r : ℝ}
    (hr : 0 < r) :
    bandSet (fun i => verticalBand (γ i) (fun _ => m) r) =
      (⋃ i, range (γ i)) ×ˢ Icc (m - r) (m + r) := by
  rw [bandSet_verticalBand_const γ (fun _ => m) (r := fun _ => r) fun _ => hr, iUnion_prod_const]

/-- Interpolating between two systems of vertical bands of constant heights over the same simple
closed curves gives a system of bands at every time `u ∈ [0, 1]`, provided that wherever two
different curves meet, their intervals of heights are disjoint and in the same order in both
systems. -/
theorem isBandFamily_verticalBand_lerp {n : ℕ} {γ : Fin n → ℝ → F} {m₀ m₁ r₀ r₁ : Fin n → ℝ}
    (hr₀ : ∀ i, 0 < r₀ i) (hr₁ : ∀ i, 0 < r₁ i) (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i))
    (hγp : ∀ i, Function.Periodic (γ i) 1)
    (himm : ∀ i t, mfderiv 𝓘(ℝ, ℝ) I (γ i) t ≠ 0)
    (hinj : ∀ i t t', γ i t = γ i t' → ∃ k : ℤ, t' = t + k)
    (hsep : ∀ i j, i ≠ j → (∃ t t', γ i t = γ j t') →
      (m₀ i + r₀ i < m₀ j - r₀ j ∧ m₁ i + r₁ i < m₁ j - r₁ j) ∨
        (m₀ j + r₀ j < m₀ i - r₀ i ∧ m₁ j + r₁ j < m₁ i - r₁ i))
    (hint : ∀ i t, I.IsInteriorPoint (γ i t)) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsBandFamily (I.prod 𝓘(ℝ, ℝ)) fun i =>
      verticalBand (γ i) (fun _ => (1 - u) * m₀ i + u * m₁ i) ((1 - u) * r₀ i + u * r₁ i) := by
  have hu0 : 0 ≤ u := hu.1
  have hu1 : 0 ≤ 1 - u := sub_nonneg.2 hu.2
  have key : ∀ a b : ℝ, 0 < a → 0 < b → 0 < (1 - u) * a + u * b := by
    intro a b ha hb
    rcases hu0.eq_or_lt with h0 | h0
    · rw [← h0]; simpa using ha
    · have := mul_pos h0 hb
      have := mul_nonneg hu1 ha.le
      linarith
  refine isBandFamily_verticalBand_const (m := fun i => (1 - u) * m₀ i + u * m₁ i)
    (r := fun i => (1 - u) * r₀ i + u * r₁ i) (fun i => key _ _ (hr₀ i) (hr₁ i)) hγ hγp himm hinj
    (fun i j hij hmeet => ?_) hint
  rcases hsep i j hij hmeet with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have := key _ _ (sub_pos.2 h0) (sub_pos.2 h1)
    rw [abs_sub_comm, lt_abs]
    left
    linarith
  · have := key _ _ (sub_pos.2 h0) (sub_pos.2 h1)
    rw [lt_abs]
    left
    linarith

/-- The interpolation between two vertical bands of constant heights over one smooth curve is
smooth in the time and the point of the plane together. -/
theorem contMDiff_verticalBand_lerp {γ : ℝ → F} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (m₀ m₁ r₀ r₁ : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ fun q : ℝ × ℝ × ℝ =>
      verticalBand γ (fun _ => (1 - q.1) * m₀ + q.1 * m₁) ((1 - q.1) * r₀ + q.1 * r₁) q.2 :=
  contMDiff_verticalBand_family (γ := fun q : ℝ × ℝ => γ q.2)
    (hγ.comp (contMDiff_iff_contDiff.2 contDiff_snd))
    (h := fun q : ℝ × ℝ => (1 - q.1) * m₀ + q.1 * m₁) (by fun_prop)
    (r := fun u => (1 - u) * r₀ + u * r₁) (by fun_prop)

/-- The union of the products of simple closed curves `γ i` with intervals `[a i, b i]` of
heights is swept out by a family of bands, when the intervals of any two different curves that
meet are disjoint.  The curves are smooth immersed curves of period `1` in the interior of `F`,
each injective up to its period. -/
theorem exists_isBandFamily_iUnion_prod_Icc {n : ℕ} {γ : Fin n → ℝ → F} {a b : Fin n → ℝ}
    (hab : ∀ i, a i < b i) (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i))
    (hγp : ∀ i, Function.Periodic (γ i) 1)
    (himm : ∀ i t, mfderiv 𝓘(ℝ, ℝ) I (γ i) t ≠ 0)
    (hinj : ∀ i t t', γ i t = γ i t' → ∃ k : ℤ, t' = t + k)
    (hsep : ∀ i j, i ≠ j → (∃ t t', γ i t = γ j t') → b i < a j ∨ b j < a i)
    (hint : ∀ i t, I.IsInteriorPoint (γ i t)) :
    ∃ (k : ℕ) (β : Fin k → ℝ × ℝ → F × ℝ), IsBandFamily (I.prod 𝓘(ℝ, ℝ)) β ∧
      (⋃ i, range (γ i) ×ˢ Icc (a i) (b i)) = bandSet β := by
  refine ⟨n, fun i => verticalBand (γ i) (fun _ => (a i + b i) / 2) ((b i - a i) / 2),
    isBandFamily_verticalBand_const (m := fun i => (a i + b i) / 2)
      (r := fun i => (b i - a i) / 2) (fun i => by linarith [hab i]) hγ hγp himm hinj
      (fun i j hij hmeet => ?_) hint, ?_⟩
  · rcases hsep i j hij hmeet with h | h
    · rw [abs_sub_comm, lt_abs]
      left
      linarith
    · rw [lt_abs]
      left
      linarith
  · rw [bandSet_verticalBand_const γ (fun i => (a i + b i) / 2) (r := fun i => (b i - a i) / 2)
      fun i => by linarith [hab i]]
    refine iUnion_congr fun i => ?_
    congr 2 <;> ring

/-- Two framed links in `F × ℝ` made of the same simple closed curves `γ i` of `F`, thickened to
intervals `[a i, b i]`, respectively `[a' i, b' i]`, of heights, are joined by an isotopy of
bands, provided that wherever two different curves meet, their intervals are disjoint and in the
same order in both links. -/
theorem FramedLink.bandIsotopic_of_iUnion_prod_Icc {L L' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    {n : ℕ} {γ : Fin n → ℝ → F} {a b a' b' : Fin n → ℝ} (hab : ∀ i, a i < b i)
    (hab' : ∀ i, a' i < b' i) (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i))
    (hγp : ∀ i, Function.Periodic (γ i) 1)
    (himm : ∀ i t, mfderiv 𝓘(ℝ, ℝ) I (γ i) t ≠ 0)
    (hinj : ∀ i t t', γ i t = γ i t' → ∃ k : ℤ, t' = t + k)
    (hsep : ∀ i j, i ≠ j → (∃ t t', γ i t = γ j t') →
      (b i < a j ∧ b' i < a' j) ∨ (b j < a i ∧ b' j < a' i))
    (hint : ∀ i t, I.IsInteriorPoint (γ i t))
    (hL : (L : Set (F × ℝ)) = ⋃ i, range (γ i) ×ˢ Icc (a i) (b i))
    (hL' : (L' : Set (F × ℝ)) = ⋃ i, range (γ i) ×ˢ Icc (a' i) (b' i)) :
    L.BandIsotopic L' := by
  refine ⟨n, fun u i => verticalBand (γ i)
      (fun _ => (1 - u) * ((a i + b i) / 2) + u * ((a' i + b' i) / 2))
      ((1 - u) * ((b i - a i) / 2) + u * ((b' i - a' i) / 2)),
    fun i => contMDiff_verticalBand_lerp (hγ i) _ _ _ _, fun u hu => ?_, ?_, ?_⟩
  · refine isBandFamily_verticalBand_lerp (m₀ := fun i => (a i + b i) / 2)
      (m₁ := fun i => (a' i + b' i) / 2) (r₀ := fun i => (b i - a i) / 2)
      (r₁ := fun i => (b' i - a' i) / 2) (fun i => by linarith [hab i])
      (fun i => by linarith [hab' i]) hγ hγp himm hinj (fun i j hij hmeet => ?_) hint hu
    rcases hsep i j hij hmeet with ⟨h, h'⟩ | ⟨h, h'⟩
    · left
      constructor <;> linarith
    · right
      constructor <;> linarith
  · rw [hL]
    have := bandSet_verticalBand_const γ (fun i => (a i + b i) / 2)
      (r := fun i => (b i - a i) / 2) fun i => by linarith [hab i]
    simp only [sub_zero, one_mul, zero_mul, add_zero]
    rw [this]
    refine iUnion_congr fun i => ?_
    congr 2 <;> ring
  · rw [hL']
    have := bandSet_verticalBand_const γ (fun i => (a' i + b' i) / 2)
      (r := fun i => (b' i - a' i) / 2) fun i => by linarith [hab' i]
    simp only [sub_self, one_mul, zero_mul, zero_add]
    rw [this]
    refine iUnion_congr fun i => ?_
    congr 2 <;> ring

/-- Two framed links in `F × ℝ` made of systems of simple closed curves of `F`, thickened to the
same interval `[a, b]` of heights, are joined by an isotopy of bands as soon as the two systems
of curves are joined by a smooth family `γ u` of systems of pairwise disjoint simple closed
curves, `u ∈ [0, 1]`: the curves `γ u i` have period `1`, depend smoothly on `u` and the
parameter together, are immersed, jointly injective up to the period, and lie in the interior of
`F`. -/
theorem FramedLink.bandIsotopic_of_curve_family {L L' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    {n : ℕ} {γ : ℝ → Fin n → ℝ → F} {a b : ℝ} (hab : a < b)
    (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => γ q.1 i q.2)
    (hγp : ∀ u i, Function.Periodic (γ u i) 1)
    (himm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, mfderiv 𝓘(ℝ, ℝ) I (γ u i) t ≠ 0)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j t t', γ u i t = γ u j t' → i = j ∧ ∃ k : ℤ, t' = t + k)
    (hint : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, I.IsInteriorPoint (γ u i t))
    (hL : (L : Set (F × ℝ)) = (⋃ i, range (γ 0 i)) ×ˢ Icc a b)
    (hL' : (L' : Set (F × ℝ)) = (⋃ i, range (γ 1 i)) ×ˢ Icc a b) :
    L.BandIsotopic L' := by
  have hr : 0 < (b - a) / 2 := by linarith
  have hset : ∀ u, bandSet (fun i => verticalBand (γ u i) (fun _ => (a + b) / 2) ((b - a) / 2)) =
      (⋃ i, range (γ u i)) ×ˢ Icc a b := by
    intro u
    rw [bandSet_verticalBand_const_const (fun i => γ u i) ((a + b) / 2) hr]
    congr 2 <;> ring
  refine ⟨n, fun u i => verticalBand (γ u i) (fun _ => (a + b) / 2) ((b - a) / 2),
    fun i => ?_, fun u hu => ?_, by rw [hL, hset], by rw [hL', hset]⟩
  · exact contMDiff_verticalBand_family (γ := fun q : ℝ × ℝ => γ q.1 i q.2) (hγ i)
      (h := fun _ => (a + b) / 2) contDiff_const (r := fun _ => (b - a) / 2) contDiff_const
  · have hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ u i) := fun i =>
      (hγ i).comp (contMDiff_iff_contDiff.2 (contDiff_const.prodMk contDiff_id) :
        ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun t : ℝ => (u, t))
    exact isBandFamily_verticalBand_const (m := fun _ => (a + b) / 2)
      (r := fun _ => (b - a) / 2) (fun _ => hr) hsm (hγp u) (himm u hu)
      (fun i t t' e => (hinj u hu i i t t' e).2)
      (fun i j hij ⟨t, t', e⟩ => absurd (hinj u hu i j t t' e).1 hij) (hint u hu)

end Skein
