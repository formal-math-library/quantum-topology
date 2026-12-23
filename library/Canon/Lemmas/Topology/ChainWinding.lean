/-
The winding of a chain of segments that bounds triangles.
-/
import Canon.Lemmas.HandleCalculus.LineField.TriangleTurning
import Canon.Lemmas.Topology.LogHalfPlanes
import Mathlib.Analysis.Convex.Combination

/-!
# Chains that bound triangles

A chain of segments in the plane with the same boundary values as the sides of finitely many
positive triangles, none of which has an inner point in another, winds once round every point of
the triangles off the chain and not at all round the points outside them.

## Main results

* `Complex.sum_segTurn_chain_eq`: the winding about a point of the triangles.
* `Complex.sum_segTurn_chain_eq_zero`: the winding about a point outside.
-/

open Set Metric Filter Topology
open scoped Real

noncomputable section

namespace Complex

/-- The turning of a segment about `q`, made odd in the direction. -/
def oddTurn (q u v : ℂ) : ℝ :=
  (segTurn (fun z => z - q) u v - segTurn (fun z => z - q) v u) / 2

/-- Off the segment it is the turning. -/
theorem oddTurn_eq {q u v : ℂ} (h : q ∉ segment ℝ u v) :
    oddTurn q u v = segTurn (fun z => z - q) u v := by
  rw [oddTurn, segTurn_symm (F := fun z => z - q) (by fun_prop)
    fun z hz => sub_ne_zero.2 fun (e : z = q) => h (e ▸ hz)]
  ring

/-- Along a segment the turning depends continuously on the point it is about. -/
theorem continuousOn_segTurn_sub (u v : ℂ) :
    ContinuousOn (fun q => segTurn (fun z => z - q) u v) (segment ℝ u v)ᶜ := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_im.comp (continuous_logChange
    (G := fun p : unitInterval × ((segment ℝ u v)ᶜ : Set ℂ) =>
      AffineMap.lineMap u v (p.1 : ℝ) - (p.2 : ℂ)) ?_ fun p e => p.2.2 ?_)
  · simp only [AffineMap.lineMap_apply_module]
    fun_prop
  · exact (segment_eq_image_lineMap ℝ u v).symm.subset ⟨_, p.1.2, sub_eq_zero.1 e⟩

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {a b c : ι → ℂ} {x y : κ → ℂ}
  (hchain : ∀ φ : ℂ → ℂ → ℝ, (∀ u v, φ v u = -φ u v) →
    ∑ k, φ (x k) (y k) = ∑ i, (φ (a i) (b i) + φ (b i) (c i) + φ (c i) (a i)))
  {q : ℂ}

include hchain

/-- Off the segments of the chain its winding is that of the triangles. -/
theorem sum_segTurn_chain (hq : ∀ k, q ∉ segment ℝ (x k) (y k)) :
    ∑ k, segTurn (fun z => z - q) (x k) (y k) =
      ∑ i, (oddTurn q (a i) (b i) + oddTurn q (b i) (c i) + oddTurn q (c i) (a i)) := by
  rw [← hchain (oddTurn q) fun u v => by simp only [oddTurn]; ring]
  exact Finset.sum_congr rfl fun k _ => (oddTurn_eq (hq k)).symm

/-- **Round a point outside the triangles** the chain does not wind. -/
theorem sum_segTurn_chain_eq_zero (hq : ∀ k, q ∉ segment ℝ (x k) (y k))
    (hout : ∀ i, q ∉ convexHull ℝ {a i, b i, c i}) :
    ∑ k, segTurn (fun z => z - q) (x k) (y k) = 0 := by
  rw [sum_segTurn_chain hchain hq]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hoff : ∀ {u v : ℂ}, u ∈ ({a i, b i, c i} : Set ℂ) → v ∈ ({a i, b i, c i} : Set ℂ) →
      q ∉ segment ℝ u v := fun hu hv h => hout i (segment_subset_convexHull hu hv h)
  rw [oddTurn_eq (hoff (by simp) (by simp)), oddTurn_eq (hoff (by simp) (by simp)),
    oddTurn_eq (hoff (by simp) (by simp))]
  exact segTurn_triangle (F := fun z => z - q) (by fun_prop)
    fun z hz => sub_ne_zero.2 fun (e : z = q) => hout i (e ▸ hz)

/-- **Round a point of the triangles** off the chain the chain winds once. -/
theorem sum_segTurn_chain_eq (hpos : ∀ i, 0 < triangleDet (a i) (b i) (c i))
    (hdisj : ∀ i j, j ≠ i → ∀ α β γ : ℝ, 0 < α → 0 < β → 0 < γ → α + β + γ = 1 →
      α • a i + β • b i + γ • c i ∉ convexHull ℝ {a j, b j, c j})
    (hq : ∀ k, q ∉ segment ℝ (x k) (y k)) {i : ι} (hi : q ∈ convexHull ℝ {a i, b i, c i}) :
    ∑ k, segTurn (fun z => z - q) (x k) (y k) = 2 * π := by
  classical
  set W := fun p => ∑ k, segTurn (fun z => z - p) (x k) (y k)
  have hopen : IsOpen (⋂ k, (segment ℝ (x k) (y k))ᶜ) := isOpen_iInter_of_finite fun k => by
    rw [segment_eq_image_lineMap]
    exact ((isCompact_Icc.image AffineMap.lineMap_continuous).isClosed).isOpen_compl
  have hW : ContinuousOn W (⋂ k, (segment ℝ (x k) (y k))ᶜ) :=
    continuousOn_finsetSum _ fun k _ =>
      (continuousOn_segTurn_sub (x k) (y k)).mono (iInter_subset _ k)
  -- near the point and inside its triangle the chain winds once
  have hinner : ∀ α β γ : ℝ, 0 < α → 0 < β → 0 < γ → α + β + γ = 1 →
      α • a i + β • b i + γ • c i ∈ ⋂ k, (segment ℝ (x k) (y k))ᶜ →
        W (α • a i + β • b i + γ • c i) = 2 * π := by
    intro α β γ hα hβ hγ hsum hp
    set p := α • a i + β • b i + γ • c i
    simp only [W]
    rw [sum_segTurn_chain hchain fun k => mem_iInter.1 hp k, Finset.sum_eq_single i]
    · have hoff : ∀ {u v : ℂ}, segment ℝ u v ⊆ {z | triangleDet u v z = 0} := fun {u v} z hz => by
        rw [segment_eq_image_lineMap] at hz
        obtain ⟨t, -, rfl⟩ := hz
        exact triangleDet_lineMap u v t
      have hab : triangleDet (a i) (b i) p = γ * triangleDet (a i) (b i) (c i) := by
        simp only [p, show α = 1 - β - γ by linarith, triangleDet_eq]
        simp
        ring
      have hbc : triangleDet (b i) (c i) p = α * triangleDet (a i) (b i) (c i) := by
        simp only [p, show β = 1 - α - γ by linarith, triangleDet_eq]
        simp
        ring
      have hca : triangleDet (c i) (a i) p = β * triangleDet (a i) (b i) (c i) := by
        simp only [p, show γ = 1 - α - β by linarith, triangleDet_eq]
        simp
        ring
      have hD := hpos i
      rw [oddTurn_eq (fun h => (mul_pos hγ hD).ne' (hab.symm.trans (hoff h))),
        oddTurn_eq (fun h => (mul_pos hα hD).ne' (hbc.symm.trans (hoff h))),
        oddTurn_eq (fun h => (mul_pos hβ hD).ne' (hca.symm.trans (hoff h)))]
      have hd : triangleDet (a i - p) (b i - p) (c i - p) = triangleDet (a i) (b i) (c i) := by
        simp [triangleDet_eq]
      have := sign_mul_segTurn_triangle (a := AffineMap.id ℝ ℂ - AffineMap.const ℝ ℂ p)
        (u := a i) (v := b i) (w := c i) hα hβ hγ hsum (by
          simp only [AffineMap.coe_sub, Pi.sub_apply, AffineMap.id_apply, AffineMap.const_apply,
            smul_sub]
          simp only [p, show α = 1 - β - γ by linarith]
          module) (by simpa [hd] using hD.ne')
      simpa [hd, Real.sign_of_pos hD, AffineMap.coe_sub, Pi.sub_def] using this
    · intro j _ hj
      have hout := hdisj i j hj α β γ hα hβ hγ hsum
      have hoff : ∀ {u v : ℂ}, u ∈ ({a j, b j, c j} : Set ℂ) → v ∈ ({a j, b j, c j} : Set ℂ) →
          p ∉ segment ℝ u v := fun hu hv h => hout (segment_subset_convexHull hu hv h)
      rw [oddTurn_eq (hoff (by simp) (by simp)), oddTurn_eq (hoff (by simp) (by simp)),
        oddTurn_eq (hoff (by simp) (by simp))]
      exact segTurn_triangle (F := fun z => z - p) (by fun_prop)
        fun z hz h0 => hout (sub_eq_zero.1 h0 ▸ hz : p ∈ _)
    · exact fun h => absurd (Finset.mem_univ i) h
  have hqU : q ∈ ⋂ k, (segment ℝ (x k) (y k))ᶜ := mem_iInter.2 hq
  obtain ⟨l, m, n, hl, hm, hn, hlmn, rfl⟩ : ∃ l m n : ℝ, 0 ≤ l ∧ 0 ≤ m ∧ 0 ≤ n ∧
      l + m + n = 1 ∧ q = l • a i + m • b i + n • c i := by
    refine convexHull_min (t := {z | ∃ l m n : ℝ, 0 ≤ l ∧ 0 ≤ m ∧ 0 ≤ n ∧ l + m + n = 1 ∧
      z = l • a i + m • b i + n • c i}) ?_ ?_ hi
    · rintro z (rfl | rfl | rfl)
      · exact ⟨1, 0, 0, by norm_num, le_rfl, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 1, 0, le_rfl, by norm_num, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 0, 1, le_rfl, le_rfl, by norm_num, by norm_num, by simp⟩
    · rintro p ⟨l, m, n, hl, hm, hn, he, rfl⟩ p' ⟨l', m', n', hl', hm', hn', he', rfl⟩ s t hs ht hst
      exact ⟨s * l + t * l', s * m + t * m', s * n + t * n', by positivity, by positivity,
        by positivity, by linear_combination s * he + t * he' + hst, by module⟩
  let P : ℝ → ℂ := fun s => ((1 - s) * l + s / 3) • a i + ((1 - s) * m + s / 3) • b i +
    ((1 - s) * n + s / 3) • c i
  have hPc : Continuous P := by fun_prop
  have hP0 : P 0 = l • a i + m • b i + n • c i := by simp [P]
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), W (P s) = 2 * π := by
    filter_upwards [nhdsWithin_le_nhds (hPc.continuousAt.preimage_mem_nhds
      (hP0.symm ▸ hopen.mem_nhds hqU)), Ioc_mem_nhdsGT one_pos] with s hs hs01
    exact hinner _ _ _ (by nlinarith [hs01.1, hs01.2]) (by nlinarith [hs01.1, hs01.2])
      (by nlinarith [hs01.1, hs01.2]) (by linear_combination (1 - s) * hlmn) hs
  have hWq : ContinuousAt W (P 0) := by rw [hP0]; exact hW.continuousAt (hopen.mem_nhds hqU)
  have hlim : Tendsto (fun s => W (P s)) (𝓝[>] (0 : ℝ)) (𝓝 (W (P 0))) :=
    ((hWq.comp hPc.continuousAt).tendsto).mono_left nhdsWithin_le_nhds
  have := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun s hs => hs.symm))
  simpa [W, hP0] using this

end Complex

end
