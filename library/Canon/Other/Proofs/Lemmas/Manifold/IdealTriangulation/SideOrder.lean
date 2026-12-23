import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.FaceLift
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.RimLoop
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.SideProgress
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.TriangleSymmetry

/-!
# The order along the sides of maps of the triangle

Disjoint arcs from one side of the triangle do not interleave. So an injective map of the triangle
without vertices that keeps the inside and turns the sides runs along each side forwards: chords
from two points of a side to the other two sides would go to interleaved arcs.

## Main results

* `Canon.IsFaceArc.false_of_interleaved_of_ends`: arcs from one side with interleaved ends meet.
* `Canon.lt_of_mapsTo_sides`: an injective map turning the sides keeps the order along them.
-/

noncomputable section

open Set Function

namespace Canon

/-- Over `n + i + (0, 1)` the rim runs along the side `n + i`. -/
lemma rimPeriodic_sidePath (n i : Fin 3) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    rimPeriodic ((n : ℕ) + (i : ℕ) + s) = sidePath (n + i) s := by
  have key : ∀ k : Fin 3, rimPeriodic ((k : ℕ) + s) = sidePath k s := fun k => by
    obtain ⟨h₀, h₁⟩ := hs
    have hk : ((k : ℕ) : ℝ) + 1 ≤ 3 := by exact_mod_cast Nat.succ_le_of_lt k.isLt
    have hk0 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
    rw [rimPeriodic_eq_rimPath ⟨by linarith, by linarith⟩, rimPath]
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat, zero_add] at * <;>
      split_ifs <;> first | (exfalso; linarith) | (congr 1; ring) | rfl
  obtain ⟨q, e⟩ : ∃ q, ((n + i : Fin 3) : ℕ) + 3 * q = (n : ℕ) + i :=
    ⟨_, by rw [Fin.val_add]; exact Nat.mod_add_div _ 3⟩
  rw [← Nat.cast_add, ← e, ← key (n + i)]
  exact rimPeriodic_eq_iff.2 ⟨q, by push_cast; ring⟩

/-- Disjoint arcs from one side do not interleave. -/
lemma IsFaceArc.false_of_interleaved_of_ends {u v : ℝ → EuclideanPlane} (hu : IsFaceArc u)
    (hv : IsFaceArc v) (hd : Disjoint (u '' Icc 0 1) (v '' Icc 0 1)) {n i j : Fin 3}
    {s s' t t' : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hs' : s' ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (ht' : t' ∈ Ioo (0 : ℝ) 1) (e₀ : u 0 = sidePath n s) (e₁ : u 1 = sidePath (n + i) s')
    (d₀ : v 0 = sidePath n t) (d₁ : v 1 = sidePath (n + j) t') (hi : i ≠ 0) (hst : s < t)
    (h : (i : ℕ) + s' < (j : ℕ) + t') : False := by
  have r₀ : ∀ {r : ℝ}, r ∈ Ioo (0 : ℝ) 1 → rimPeriodic ((n : ℕ) + r) = sidePath n r := fun hr => by
    simpa using rimPeriodic_sidePath n 0 hr
  have hi' : (1 : ℝ) ≤ (i : ℕ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 fun e => hi (Fin.ext e)
  have hj : ((j : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  obtain ⟨r, hr, hrx⟩ := hu.exists_mem_of_interleaved hv (a := (n : ℕ) + s)
    (b := (n : ℕ) + (i : ℕ) + s') (c := (n : ℕ) + t) (d := (n : ℕ) + (j : ℕ) + t')
    (by rw [e₀, r₀ hs]) (by rw [e₁, rimPeriodic_sidePath n i hs'])
    (by rw [d₀, r₀ ht]) (by rw [d₁, rimPeriodic_sidePath n j ht'])
    (by linarith) (by linarith [hs'.1, ht.2]) (by linarith) (by linarith [ht'.2, hs.1])
  exact hd.notMem_of_mem_left hrx (mem_image_of_mem v hr)

/-- The straight segment between points of two different sides is an arc across the triangle. -/
lemma isFaceArc_segment {k l : Fin 3} (hkl : k ≠ l) {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    IsFaceArc fun u : ℝ => (1 - u) • sidePath k s + u • sidePath l t := by
  have hk : sidePath k s ∈ stdTriangleSide k := sidePath_image k ▸ mem_image_of_mem _ hs
  have hl : sidePath l t ∈ stdTriangleSide l := sidePath_image l ▸ mem_image_of_mem _ ht
  have hne : sidePath k s ≠ sidePath l t := fun e =>
    (disjoint_stdTriangleSide hkl).notMem_of_mem_left hk (e ▸ hl)
  refine ⟨by fun_prop, fun u _ v _ e => ?_, fun u hu => ?_, k, l, hkl, by simpa using hk,
    by simpa using hl⟩
  · by_contra huv
    refine hne (smul_right_injective EuclideanPlane (sub_ne_zero.2 huv) ?_)
    linear_combination (norm := module) -e
  · refine mem_stdTriangleInterior_iff_coord.2 fun j => ?_
    have e : stdTriangleCoord j ((1 - u) • sidePath k s + u • sidePath l t) =
        (1 - u) * stdTriangleCoord j (sidePath k s) + u * stdTriangleCoord j (sidePath l t) := by
      fin_cases j <;> simp [stdTriangleCoord]; ring
    rw [e, stdTriangleCoord_sidePath, stdTriangleCoord_sidePath]
    have h₁ := mul_pos (sub_pos.2 hu.2) hs.1
    have h₂ := mul_pos (sub_pos.2 hu.2) (sub_pos.2 hs.2)
    have h₃ := mul_pos hu.1 ht.1
    have h₄ := mul_pos hu.1 (sub_pos.2 ht.2)
    fin_cases k <;> fin_cases l <;> simp at hkl <;> fin_cases j <;>
      simp at h₁ h₂ h₃ h₄ ⊢ <;> linarith

/-- **An injective map of the triangle that keeps the inside and turns the sides keeps the order
along each side.** -/
theorem lt_of_mapsTo_sides {h : EuclideanPlane → EuclideanPlane}
    (hc : ContinuousOn h truncatedTriangle) (hinj : InjOn h truncatedTriangle)
    (hm : MapsTo h stdTriangleInterior stdTriangleInterior) {d : Fin 3}
    (hs : ∀ k, MapsTo h (stdTriangleSide k) (stdTriangleSide (k + d))) {k : Fin 3}
    {s s' t t' : ℝ} (hs₁ : s ∈ Ioo (0 : ℝ) 1) (hs₂ : s' ∈ Ioo (0 : ℝ) 1) (ht₁ : t ∈ Ioo (0 : ℝ) 1)
    (ht₂ : t' ∈ Ioo (0 : ℝ) 1) (e : h (sidePath k s) = sidePath (k + d) t)
    (e' : h (sidePath k s') = sidePath (k + d) t') (hlt : s < s') : t < t' := by
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hmem : ∀ m : Fin 3, ∀ {r : ℝ}, r ∈ Ioo (0 : ℝ) 1 → sidePath m r ∈ stdTriangleSide m :=
    fun m r hr => sidePath_image m ▸ mem_image_of_mem _ hr
  have hne : ∀ i : Fin 3, i ≠ 0 → k ≠ k + i := fun i hi e => hi (left_eq_add.1 e)
  have hnd : ∀ i : Fin 3, i ≠ 0 → k + d ≠ k + i + d := fun i hi e =>
    hne i hi (add_right_cancel e)
  let A : Fin 3 → ℝ → ℝ → EuclideanPlane := fun i r u =>
    (1 - u) • sidePath k r + u • sidePath (k + i) (1 / 2)
  have hA : ∀ i, i ≠ 0 → ∀ {r : ℝ}, r ∈ Ioo (0 : ℝ) 1 → IsFaceArc (A i r) := fun i hi r hr =>
    isFaceArc_segment (hne i hi) hr hhalf
  have hAt : ∀ i, i ≠ 0 → ∀ {r : ℝ}, r ∈ Ioo (0 : ℝ) 1 →
      MapsTo (A i r) (Icc 0 1) truncatedTriangle := fun i hi r hr u hu => by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hu with rfl | rfl | hu'
    · simpa [A] using stdTriangleSide_subset_truncatedTriangle k (hmem k hr)
    · simpa [A] using stdTriangleSide_subset_truncatedTriangle (k + i) (hmem (k + i) hhalf)
    · exact stdTriangleInterior_subset_truncatedTriangle ((hA i hi hr).mapsTo hu')
  have harc : ∀ i, i ≠ 0 → ∀ {r : ℝ}, r ∈ Ioo (0 : ℝ) 1 → IsFaceArc (h ∘ A i r) :=
    fun i hi r hr => ⟨hc.comp (hA i hi hr).continuousOn (hAt i hi hr),
      hinj.comp (hA i hi hr).injOn (hAt i hi hr), hm.comp (hA i hi hr).mapsTo, k + d, k + i + d,
      hnd i hi, by simpa [A] using hs k (hmem k hr),
      by simpa [A] using hs (k + i) (hmem (k + i) hhalf)⟩
  have hdis : Disjoint ((h ∘ A 1 s') '' Icc 0 1) ((h ∘ A 2 s) '' Icc 0 1) := by
    rw [image_comp, image_comp]
    refine Disjoint.image ?_ hinj (mapsTo_iff_image_subset.1 (hAt 1 (by decide) hs₂))
      (mapsTo_iff_image_subset.1 (hAt 2 (by decide) hs₁))
    rw [disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, ev⟩
    have hco : ∀ j, stdTriangleCoord j (A 2 s v) = stdTriangleCoord j (A 1 s' u) := fun j => by
      rw [ev]
    have lin : ∀ j (x y : EuclideanPlane) (c : ℝ), stdTriangleCoord j ((1 - c) • x + c • y) =
        (1 - c) * stdTriangleCoord j x + c * stdTriangleCoord j y := fun j x y c => by
      fin_cases j <;> simp [stdTriangleCoord]; ring
    have h₁ := hco (k + 1)
    have h₂ := hco (k + 2)
    simp only [A, lin, stdTriangleCoord_sidePath] at h₁ h₂
    have := hu.1
    have := hu.2
    have := mul_le_mul_of_nonneg_left hlt.le (sub_nonneg.2 hu.2)
    fin_cases k <;> simp [Fin.ext_iff] at h₁ h₂ <;>
      (obtain rfl : v = u := by linarith) <;>
      rcases hu.2.lt_or_eq with h | rfl <;> nlinarith
  obtain ⟨τ, hτ, eτ⟩ := (sidePath_image (k + 1 + d)).superset (hs (k + 1) (hmem (k + 1) hhalf))
  obtain ⟨υ, hυ, eυ⟩ := (sidePath_image (k + 2 + d)).superset (hs (k + 2) (hmem (k + 2) hhalf))
  refine lt_of_not_ge fun hle => ?_
  have htne : t' ≠ t := fun h' => hlt.ne (sidePath_injective k (hinj
    (stdTriangleSide_subset_truncatedTriangle k (hmem k hs₁))
    (stdTriangleSide_subset_truncatedTriangle k (hmem k hs₂)) (by rw [e, e', h'])))
  have hlt' : t' < t := lt_of_le_of_ne hle htne
  refine (harc 1 (by decide) hs₂).false_of_interleaved_of_ends (harc 2 (by decide) hs₁) hdis
    (n := k + d) (i := 1) (j := 2) ht₂ hτ ht₁ hυ ?_ ?_ ?_ ?_ (by decide) hlt' ?_
  · simpa [A] using e'
  · simpa [A, add_right_comm k d 1] using eτ.symm
  · simpa [A] using e
  · simpa [A, add_right_comm k d 2] using eυ.symm
  · have := hτ.2
    have := hυ.1
    norm_num
    linarith

end Canon

end
