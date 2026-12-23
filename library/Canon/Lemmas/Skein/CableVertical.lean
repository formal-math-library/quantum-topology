/-
Parallel cables of vertical bands in a thickened surface.
-/
import Canon.Lemmas.Skein.Cable
import Canon.Lemmas.Skein.CablePower
import Canon.Lemmas.Skein.ThreadSum
import Canon.Lemmas.Skein.VerticalBandFamily
import Canon.Skein.CurveClass
import Canon.Lemmas.Skein.CurveClassInterior

/-!
# Parallel cables of vertical bands

In a thickened surface `F × ℝ`, the parallel cable of a system of vertical bands of constant
heights over curves of `F` consists of vertical bands over the same curves: the `k i` parallel
copies of the `i`-th curve lie over it at `k i` different intervals of heights.

## Main results

* `Skein.coe_cable_verticalBand_const`: the underlying set of the parallel cable of vertical bands
  of constant heights.
* `Skein.coe_cable_verticalBand_knot`: for one curve it is the product of the curve with a union
  of `k` intervals of heights.
* `Skein.mk_cable_verticalBand_eq_pow`: in the skein algebra of a surface, `k` parallel copies
  of a simple closed curve framed vertically represent the `k`-th power of its class.
* `Skein.threadSum_mk_cable_verticalBand`: threading a polynomial along such a curve is
  evaluating the polynomial at its class.
-/

open scoped Manifold ContDiff
open Set Polynomial

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The parallel cable of vertical bands of constant heights `m i` and half-heights `r i > 0`
over a system of curves: the union, over `i`, of the products of the `i`-th curve with the `k i`
intervals of heights that are the images of the parallel strips under `t ↦ m i + r i * t`. -/
theorem coe_cable_verticalBand_const [T2Space F] [IsManifold I ∞ F] {n : ℕ} {γ : Fin n → ℝ → F}
    {m r : Fin n → ℝ}
    (hr : ∀ i, 0 < r i)
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) fun i => verticalBand (γ i) (fun _ => m i) (r i))
    (k : Fin n → ℕ) :
    ((cable (I.prod 𝓘(ℝ, ℝ)) (fun i => verticalBand (γ i) (fun _ => m i) (r i)) k :
        FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) : Set (F × ℝ)) =
      ⋃ i, range (γ i) ×ˢ ⋃ j ∈ Finset.range (k i),
        Icc (m i + r i * (stripCentre (k i) j - stripWidth (k i)))
          (m i + r i * (stripCentre (k i) j + stripWidth (k i))) := by
  rw [coe_cable hb k]
  ext ⟨x, y⟩
  simp only [mem_ofPred_eq, verticalBand_apply, Prod.mk.injEq, mem_iUnion, mem_prod, mem_range,
    Finset.mem_range, mem_Icc, exists_prop]
  constructor
  · rintro ⟨i, s, t, ⟨j, hj, ht⟩, rfl, rfl⟩
    change |t - stripCentre (k i) j| ≤ stripWidth (k i) at ht
    rw [abs_le] at ht
    refine ⟨i, ⟨s, rfl⟩, j, hj, ?_, ?_⟩ <;> nlinarith [ht.1, ht.2, hr i]
  · rintro ⟨i, ⟨s, rfl⟩, j, hj, h1, h2⟩
    refine ⟨i, s, (y - m i) / r i, ⟨j, hj, ?_⟩, rfl, ?_⟩
    · change |(y - m i) / r i - stripCentre (k i) j| ≤ stripWidth (k i)
      rw [abs_le]
      constructor
      · rw [le_sub_iff_add_le, le_div_iff₀ (hr i)]
        nlinarith
      · rw [sub_le_iff_le_add, div_le_iff₀ (hr i)]
        nlinarith
    · field_simp [(hr i).ne']
      exact add_sub_cancel _ _

/-- The parallel cable of one vertical band of constant height `m` and half-height `r > 0` over
a curve `γ`, with `k` copies: the product of the curve with `k` intervals of heights. -/
theorem coe_cable_verticalBand_knot [T2Space F] [IsManifold I ∞ F] {γ : ℝ → F} {m r : ℝ}
    (hr : 0 < r)
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => verticalBand γ (fun _ => m) r)
    (k : ℕ) :
    ((cable (I.prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => verticalBand γ (fun _ => m) r) (fun _ => k) :
        FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) : Set (F × ℝ)) =
      range γ ×ˢ ⋃ j ∈ Finset.range k,
        Icc (m + r * (stripCentre k j - stripWidth k)) (m + r * (stripCentre k j + stripWidth k)) := by
  rw [coe_cable_verticalBand_const (γ := fun _ : Fin 1 => γ) (m := fun _ => m) (r := fun _ => r)
    (fun _ => hr) hb fun _ => k]
  ext p
  simp

/-- The parallel cable of the vertical band of half-height `1` at height `0` over a curve `γ`,
with `k` copies: the product of the curve with the `k` parallel strips. -/
theorem coe_cable_verticalBand_standard [T2Space F] [IsManifold I ∞ F] {γ : ℝ → F}
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => verticalBand γ (fun _ => 0) 1)
    (k : ℕ) :
    ((cable (I.prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => verticalBand γ (fun _ => 0) 1) (fun _ => k) :
        FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) : Set (F × ℝ)) = range γ ×ˢ parallelStrip k := by
  rw [coe_cable hb]
  ext ⟨x, y⟩
  simp only [mem_ofPred_eq, verticalBand_apply, Prod.mk.injEq, mem_prod, mem_range, zero_add,
    one_mul]
  constructor
  · rintro ⟨-, s, t, ht, rfl, rfl⟩
    exact ⟨⟨s, rfl⟩, ht⟩
  · rintro ⟨⟨s, rfl⟩, hy⟩
    exact ⟨0, s, y, hy, rfl, rfl⟩

/-- The vertical band of half-height `1` at height `0` over a simple closed curve is a family of
one band, and the vertical annulus that it sweeps out is a framed link. -/
theorem isBandFamily_verticalBand_standard [T2Space F] [IsManifold I ∞ F] {γ : ℝ → F}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hγp : Function.Periodic γ 1) (himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0)
    (hinj : ∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k) (hint : ∀ t, I.IsInteriorPoint (γ t)) :
    IsBandFamily (I.prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => verticalBand γ (fun _ => 0) 1) ∧
      ((FramedLink.ofSet (I.prod 𝓘(ℝ, ℝ)) (range γ ×ˢ Icc (-1 : ℝ) 1) :
        FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) : Set (F × ℝ)) =
        bandSet fun _ : Fin 1 => verticalBand γ (fun _ => 0) 1 := by
  have hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => verticalBand γ (fun _ => 0) 1 :=
    isBandFamily_verticalBand_const (γ := fun _ : Fin 1 => γ) (m := fun _ => 0) (r := fun _ => 1)
      (fun _ => one_pos) (fun _ => hγ) (fun _ => hγp) (fun _ => himm) (fun _ => hinj)
      (fun i j hij => absurd (Subsingleton.elim i j) hij) (fun _ => hint)
  have hs : bandSet (fun _ : Fin 1 => verticalBand γ (fun _ => 0) 1) =
      range γ ×ˢ Icc (-1 : ℝ) 1 := by
    rw [bandSet_verticalBand_const_const (fun _ : Fin 1 => γ) 0 one_pos, iUnion_const, zero_sub,
      zero_add]
  exact ⟨hb, (FramedLink.coe_ofSet ⟨1, _, hb, hs.symm⟩).trans hs.symm⟩

variable [FiniteDimensional ℝ E] [IsManifold I ∞ F]

/-- In the skein algebra of a surface, the class of `k` parallel copies of a simple closed curve
framed vertically is the `k`-th power of the class of the curve. -/
theorem mk_cable_verticalBand_eq_pow [T2Space F] (o : Manifold.Orientation I F) (R : Type*)
    [CommRing R]
    (A : Rˣ) {γ : ℝ → F} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hγp : Function.Periodic γ 1)
    (himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0) (hinj : ∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k)
    (hint : ∀ t, I.IsInteriorPoint (γ t)) (k : ℕ) :
    SkeinModule.mk (thickenedOrientation o) R A
        (cable (I.prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => verticalBand γ (fun _ => 0) 1) fun _ => k) =
      curveClass o R A (range γ) ^ k := by
  obtain ⟨hb, hK⟩ := isBandFamily_verticalBand_standard hγ hγp himm hinj hint
  have hK' : ((FramedLink.ofSet (I.prod 𝓘(ℝ, ℝ)) (range γ ×ˢ Icc (-1 : ℝ) 1) :
      FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) : Set (F × ℝ)) = range γ ×ˢ Icc (-1 : ℝ) 1 := by
    rw [hK, bandSet_verticalBand_const_const (fun _ : Fin 1 => γ) 0 one_pos, iUnion_const,
      zero_sub, zero_add]
  rw [curveClass_of_forall_isInteriorPoint o R A (by rintro _ ⟨t, rfl⟩; exact hint t)]
  exact mk_prod_parallelStrip_eq_pow o R A hγ hγp himm hinj hint hK' k _
    (coe_cable_verticalBand_standard hb k)

/-- Threading a polynomial along a simple closed curve of a surface framed vertically is
evaluating the polynomial at the class of the curve in the skein algebra.  Threading is written
out as the sum `threadSum` of classes of parallel cables. -/
theorem threadSum_mk_cable_verticalBand [T2Space F] (o : Manifold.Orientation I F) (R : Type*)
    [CommRing R]
    (A : Rˣ) {γ : ℝ → F} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hγp : Function.Periodic γ 1)
    (himm : ∀ t, mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0) (hinj : ∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k)
    (hint : ∀ t, I.IsInteriorPoint (γ t)) (p : R[X]) :
    threadSum (fun _ : Fin 1 => p) (fun k => SkeinModule.mk (thickenedOrientation o) R A
        (cable (I.prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => verticalBand γ (fun _ => 0) 1) k)) =
      aeval (curveClass o R A (range γ)) p := by
  rw [threadSum_unique, aeval_def, eval₂_eq_sum]
  simp only [mk_cable_verticalBand_eq_pow o R A hγ hγp himm hinj hint, Algebra.smul_def]

end Skein
