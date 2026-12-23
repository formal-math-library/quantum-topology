/-
Inner points of triangles as disc points.
-/
import Canon.Lemmas.Topology.PiecewiseLinear.SimpleModels
import Canon.Lemmas.Topology.PiecewiseLinear.CubeEmbedding
import Canon.Topology.PiecewiseLinear.Shadow.Embedding
import Canon.Lemmas.Port.Manifold.PL.Face

/-!
# Disc points in triangles

A set that is, near an inner point of a triangle, that triangle, has a disc neighbourhood there.

## Main results

* `Geometry.SimplicialComplex.mem_discPoints_of_openFace`: the disc neighbourhood.
-/

noncomputable section

open Set Topology Port SpineModel

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X U : Set E} {t : Finset E} {x : E}

/-- An inner point of a triangle of `X` near which `X` is the triangle is a disc point. -/
theorem mem_discPoints_of_openFace [DecidableEq E] (ht : AffineIndependent ℝ ((↑) : t → E))
    (htc : t.card = 3) (hx : x ∈ openFace t) (htX : convexHull ℝ (t : Set E) ⊆ X)
    (hU : U ∈ 𝓝[X] x) (hUt : U ∩ X ⊆ convexHull ℝ (t : Set E)) : x ∈ discPoints X := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 htc
  obtain ⟨w, hw, hw1, hwx⟩ := hx
  have hsum : ∀ {M : Type _} [AddCommMonoid M] (f : E → M),
      ∑ y ∈ ({a, b, c} : Finset E), f y = f a + f b + f c := fun f => by
    simp [hab, hac, hbc, add_assoc]
  have hsumE : ∀ f : E → E, ∑ y ∈ ({a, b, c} : Finset E), f y = f a + f b + f c := fun f => by
    simp [hab, hac, hbc, add_assoc]
  rw [hsum] at hw1
  rw [hsumE] at hwx
  obtain ⟨ha, hb, hc'⟩ : 0 < w a ∧ 0 < w b ∧ 0 < w c :=
    ⟨hw a (by simp), hw b (by simp), hw c (by simp)⟩
  set δ := min (min (w a) (w b)) (w c) / 2 with hδdef
  have hδ : 0 < δ := by positivity
  have hδa : δ ≤ w a := by linarith [min_le_left (min (w a) (w b)) (w c), min_le_left (w a) (w b)]
  have hδb : δ ≤ w b := by linarith [min_le_left (min (w a) (w b)) (w c), min_le_right (w a) (w b)]
  have hδc : 2 * δ ≤ w c := by linarith [min_le_right (min (w a) (w b)) (w c)]
  -- the coordinates on the triangle
  obtain ⟨g, hg⟩ := exists_affine_interpolation ht
    fun y => (![if y = a then 1 else 0, if y = b then 1 else 0] : Fin 2 → ℝ)
  have hgy : ∀ v : E → ℝ, v a + v b + v c = 1 →
      g (v a • a + v b • b + v c • c) = ![v a, v b] := fun v hv => by
    have h := affine_sum_smul (t := ({a, b, c} : Finset E)) g (w := v) (by rw [hsum]; exact hv)
    rw [hsumE, hsum, hg a (by simp), hg b (by simp), hg c (by simp)] at h
    rw [h]
    ext i
    fin_cases i <;> simp [hab.symm, hac.symm, hbc.symm, hab]
  let L : (Fin 3 → ℝ) →ₗ[ℝ] E :=
    (LinearMap.proj 0 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ).smulRight (δ • (a - c)) +
      (LinearMap.proj 1 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ).smulRight (δ • (b - c))
  let A : (Fin 3 → ℝ) →ᵃ[ℝ] E := AffineMap.const ℝ _ x + L.toAffineMap
  have hA : ∀ q, A q = (w a + δ * q 0) • a + (w b + δ * q 1) • b +
      (w c - δ * q 0 - δ * q 1) • c := fun q => by
    simp [A, L, ← hwx]
    module
  have hw' : ∀ q : Fin 3 → ℝ,
      (w a + δ * q 0) + (w b + δ * q 1) + (w c - δ * q 0 - δ * q 1) = 1 := fun q => by linarith
  have hgA : ∀ q, g (A q) = ![w a + δ * q 0, w b + δ * q 1] := fun q => by
    rw [hA]
    have := hgy (fun y => if y = a then w a + δ * q 0 else if y = b then w b + δ * q 1
      else w c - δ * q 0 - δ * q 1) (by simpa [hab.symm, hac.symm, hbc.symm] using hw' q)
    simpa [hab.symm, hac.symm, hbc.symm] using this
  have hgx : g x = ![w a, w b] := hwx ▸ hgy w hw1
  have hAinj : InjOn A disc := fun p hp q hq h => by
    have h' : (![w a + δ * p 0, w b + δ * p 1] : Fin 2 → ℝ) = ![w a + δ * q 0, w b + δ * q 1] := by
      rw [← hgA, h, hgA]
    ext i
    fin_cases i
    · simpa [hδ.ne'] using congrFun h' 0
    · simpa [hδ.ne'] using congrFun h' 1
    · exact hp.1.trans hq.1.symm
  have hmem : ∀ q ∈ disc, A q ∈ convexHull ℝ ((({a, b, c} : Finset E)) : Set E) := by
    rintro q ⟨-, h0, h1⟩
    rw [abs_le] at h0 h1
    have i1 := mul_le_mul_of_nonneg_left h0.1 hδ.le
    have i2 := mul_le_mul_of_nonneg_left h0.2 hδ.le
    have i3 := mul_le_mul_of_nonneg_left h1.1 hδ.le
    have i4 := mul_le_mul_of_nonneg_left h1.2 hδ.le
    refine Finset.mem_convexHull'.2 ⟨fun y => if y = a then w a + δ * q 0
      else if y = b then w b + δ * q 1 else w c - δ * q 0 - δ * q 1, fun y _ => ?_, ?_, ?_⟩
    · dsimp only
      split_ifs <;> linarith
    · simpa [hsum, hab.symm, hac.symm, hbc.symm] using hw' q
    · simp [hsumE, hA, hab.symm, hac.symm, hbc.symm]
  have hdisc : IsCompactPolyhedron disc := disc_eq_Icc ▸ isCompactPolyhedron_Icc _ _
  have hxX : x ∈ X := htX (Finset.mem_convexHull'.2 ⟨w, fun y hy => (hw y hy).le,
    by rw [hsum]; exact hw1, by rw [hsumE]; exact hwx⟩)
  refine ⟨hxX, A, isPLEmbeddingOn_affine hdisc A hAinj, by simp [hA, ← hwx],
    fun y ⟨q, hq, hy⟩ => hy ▸ htX (hmem q hq), ?_⟩
  have hnear : g ⁻¹' Metric.ball (g x) δ ∈ 𝓝 x :=
    g.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hδ)
  filter_upwards [mem_nhdsWithin_of_mem_nhds hnear, hU, self_mem_nhdsWithin] with y hyb hyU hyX
  obtain ⟨v, -, hv1, hvy⟩ := Finset.mem_convexHull'.1 (hUt ⟨hyU, hyX⟩)
  rw [hsum] at hv1
  rw [hsumE] at hvy
  rw [mem_preimage, ← hvy, hgy v hv1, hgx, mem_ball_iff_norm,
    pi_norm_lt_iff hδ] at hyb
  have h0 := hyb 0
  have h1 := hyb 1
  simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs] at h0 h1
  refine ⟨![(v a - w a) / δ, (v b - w b) / δ, 0], ⟨rfl, ?_, ?_⟩, ?_⟩
  · simp [abs_div, abs_of_pos hδ, div_le_one hδ, h0.le]
  · simp [abs_div, abs_of_pos hδ, div_le_one hδ, h1.le]
  · rw [hA, ← hvy]
    simp [mul_div_cancel₀ _ hδ.ne']
    congr 2
    linarith

end Geometry.SimplicialComplex
