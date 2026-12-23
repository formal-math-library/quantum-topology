/-
The offset from the flat discs near a point as a linear function.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.FlatDiscSides
import Canon.Lemmas.Links5.Proofs.CutAlongDiscs.Slide

/-!
# The offset near the flat discs

At a point nearer than one half to a flat disc, one linear function of the weights reads the
offsets from the disc in all tetrahedra there, up to a sign in each.  It is the same function at
the points close by, and at the points of the segment across the disc.

## Main definitions and results

* `Links5.IsOffset`: the linear function reads the offsets at a point.
* `Links5.exists_isOffset`: it exists near the discs.
* `Links5.IsOffset.isOffset_slide`: it is the same along the segment across the disc.
* `Links5.IsOffset.exists_sign`: it is unique there up to a sign.
-/

open Set Function Topology Filter NormalSurface NormalSurfaces NormalSurfaces.Retriangulate
open NormalSurfaces.Haken.Hierarchy Manifold3 AbstractSimplicialComplex

noncomputable section

namespace Links5

variable {d : ℕ × List (List ℕ)} {m : ℕ} {V : Fin m → Fin 4 → Fin (d.1 + 1)}
  {x : Fin m × Fin 10 → ℕ} {w p : Fin (d.1 + 1) → ℝ}

/-- In every tetrahedron at `p` the linear function with the values `w` at the vertices is, up to a
sign, the offset from a flat disc nearer than one half. -/
def IsOffset (V : Fin m → Fin 4 → Fin (d.1 + 1)) (x : Fin m × Fin 10 → ℕ)
    (w p : Fin (d.1 + 1) → ℝ) : Prop :=
  ∀ (t : Fin m) (v : stdSimplex ℝ (Fin 4)), placeMap V t v = p →
    ∃ (k : Fin 7) (j : ℕ) (σ : ℝ), j < x (t, k.castLE (by norm_num)) ∧
      |discLevel x t k v - (j + 1)| < 1 / 2 ∧ |σ| = 1 ∧ ∀ u : stdSimplex ℝ (Fin 4),
        ∑ i, placeMap V t u i * w i = σ * (discLevel x t k u - (j + 1))

/-- A point whose labels are among those of a point of a tetrahedron lies in the tetrahedron. -/
theorem exists_placeMap_eq (hV : ∀ t, Injective (V t)) {t : Fin m} {v : stdSimplex ℝ (Fin 4)}
    {q : Fin (d.1 + 1) → ℝ} (hq : q ∈ stdSimplex ℝ (Fin (d.1 + 1)))
    (h : ∀ i, placeMap V t v i = 0 → q i = 0) : ∃ u : stdSimplex ℝ (Fin 4), placeMap V t u = q := by
  have hmem : q ∈ closedFace (tetraSet V t) := ⟨hq, fun i hi => h i
    (placeMap_apply_of_notMem t _ fun b e => hi ((mem_tetraSet V).2 ⟨b, e⟩))⟩
  rw [← image_placeMap_eq_closedFace hV] at hmem
  obtain ⟨u, -, hu⟩ := hmem
  exact ⟨u, hu⟩

/-- The weights of a point of a tetrahedron. -/
theorem placeMap_mem_stdSimplex (hV : ∀ t, Injective (V t)) (t : Fin m)
    (v : stdSimplex ℝ (Fin 4)) : placeMap V t v ∈ stdSimplex ℝ (Fin (d.1 + 1)) :=
  ((image_placeMap_eq_closedFace hV t).subset (mem_image_of_mem _ (mem_univ v))).1

/-- **Near the flat discs the offsets are one linear function.** -/
theorem exists_isOffset (hx : IsLabelledNumbers V x) {t : Fin m} {v : stdSimplex ℝ (Fin 4)}
    (hspace : tetrahedraSpace d = ⋃ t, (fun v : stdSimplex ℝ (Fin 4) => placeMap V t v) '' univ)
    (hv : v ∈ flatBand x t {r | |r| < 1 / 2}) : ∃ w, IsOffset V x w (placeMap V t v) := by
  have hV := hx.label_injective
  obtain ⟨k, j, hj, hlt⟩ := hv
  have hF := hx.numbers.isFlatCoordinates
  -- the point of the disc on the segment across it
  set v₀ := discMove x t k (j + 1 + 0) v
  have h0 : discLevel x t k v₀ = j + 1 + 0 :=
    hF.discLevel_discMove (t := (t, false)) hj hlt (by norm_num)
  let p₀ : tetrahedraSpace d :=
    ⟨placeMap V t v₀, hspace ▸ mem_iUnion.2 ⟨t, v₀, mem_univ _, rfl⟩⟩
  obtain ⟨L, hL⟩ := LowDimensionalTopology.Tower.exists_linear_sides hx (p := p₀)
    ⟨t, v₀, ⟨k, j, hj, by simp [h0]⟩, rfl⟩
  have hLw : ∀ q : Fin (d.1 + 1) → ℝ, ∑ i, q i * L (Pi.single i 1) = L q := fun q => by
    conv_rhs => rw [← Finset.univ_sum_single q, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  obtain ⟨-, k₁, j₁, σ₁, hj₁, h₁, hσ₁, hL₁⟩ := hL t v₀ rfl
  obtain ⟨rfl, rfl⟩ := hx.numbers.eq_of_near hj₁ hj (by rw [h₁]; norm_num) (by rw [h0]; norm_num)
  have hLp : |L (placeMap V t v)| < 1 / 2 := by
    rw [hL₁ v, abs_mul, hσ₁, one_mul]
    exact hlt
  refine ⟨fun i => L (Pi.single i 1), fun t' v' hv' => ?_⟩
  obtain ⟨u, hu⟩ := exists_placeMap_eq hV (t := t') (v := v') (placeMap_mem_stdSimplex hV t v₀)
    fun i hi => by
      by_cases hb : ∃ b, V t b = i
      · obtain ⟨b, rfl⟩ := hb
        rw [hv', placeMap_apply_label hV] at hi
        rw [placeMap_apply_label hV]
        exact discMove_eq_zero hi
      · exact placeMap_apply_of_notMem t _ (not_exists.1 hb)
  obtain ⟨-, k', j', σ, hj', -, hσ, hL'⟩ := hL t' u hu
  refine ⟨k', j', σ, hj', ?_, hσ, fun u => (hLw _).trans (hL' u)⟩
  rwa [← hv', hL', abs_mul, hσ, one_mul] at hLp

namespace IsOffset

variable (hx : IsLabelledNumbers V x) (h : IsOffset V x w p)
include hx h

/-- The function is at least one in absolute value at the corners of the tetrahedra. -/
theorem one_le {t : Fin m} {v : stdSimplex ℝ (Fin 4)} (hv : placeMap V t v = p) (b : Fin 4) :
    1 ≤ |w (V t b)| := by
  obtain ⟨k, j, σ, hj, -, hσ, hu⟩ := h t v hv
  have hb := hu ⟨Pi.single b 1, single_mem_stdSimplex ℝ b⟩
  have hs := hx.numbers.isFlatCoordinates.isLevelSplit (t, false) k
  have hw : discLevel x t k (Pi.single b 1) = discWeight x t k b := by
    simp [discLevel_eq_sum, Pi.single_apply]
  have hp : ∑ i, placeMap V t (Pi.single b 1) i * w i = w (V t b) := by
    rw [show placeMap V t (Pi.single b 1) = Pi.single (V t b) 1 by
      simp [placeMap, Pi.single_apply]]
    simp [Pi.single_apply]
  have hb' : w (V t b) = σ * (discWeight x t k b - (j + 1)) := by
    rw [← hw, ← hp]
    exact hb
  rw [hb', abs_mul, hσ, one_mul]
  have hj' : (j : ℝ) + 1 ≤ x (t, k.castLE (by norm_num)) := by exact_mod_cast Nat.succ_le_of_lt hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  by_cases hk : b ∈ separatedCorners k
  · have h1 : discWeight x t k b ≤ 0 := hs.nonpos b hk
    rw [abs_of_neg (by linarith)]
    linarith
  · have h1 : (x (t, k.castLE (by norm_num)) : ℝ) + 1 ≤ discWeight x t k b := hs.le b hk
    rw [abs_of_pos (by linarith)]
    linarith

/-- The point can be slid along the segment across the disc. -/
theorem isBetween {t : Fin m} {v : stdSimplex ℝ (Fin 4)} (hv : placeMap V t v = p) :
    IsBetween w p ∧ |∑ i, p i * w i| < 1 / 2 := by
  obtain ⟨h0, h1⟩ := placeMap_mem_stdSimplex hx.label_injective t v
  obtain ⟨k, j, σ, hj, hlt, hσ, hu⟩ := h t v hv
  have hlt' : |∑ i, p i * w i| < 1 / 2 := by
    rw [← hv, hu, abs_mul, hσ, one_mul]
    exact hlt
  refine ⟨⟨hv ▸ h0, hv ▸ h1, fun i hi => ?_, hlt'.trans (by norm_num)⟩, hlt'⟩
  by_cases hb : ∃ b, V t b = i
  · obtain ⟨b, rfl⟩ := hb
    exact h.one_le hx hv b
  · exact absurd (hv ▸ placeMap_apply_of_notMem t _ (not_exists.1 hb)) hi

/-- The function is the same along the segment across the disc. -/
theorem isOffset_slide {t : Fin m} {v : stdSimplex ℝ (Fin 4)} (hv : placeMap V t v = p) {c : ℝ}
    (hc : |c| < 1 / 2) : IsOffset V x w (slide w p c) ∧
      ∃ u : stdSimplex ℝ (Fin 4), placeMap V t u = slide w p c := by
  have hV := hx.label_injective
  have hb := (h.isBetween hx hv).1
  have hc1 : |c| < 1 := hc.trans (by norm_num)
  have hs := hb.isBetween_slide hc1
  refine ⟨fun t' u hu => ?_, exists_placeMap_eq hV ⟨hs.nonneg, hs.sum_eq⟩ fun i hi =>
    (hb.slide_eq_zero_iff hc1).2 (hv ▸ hi)⟩
  obtain ⟨v', hv'⟩ := exists_placeMap_eq hV (t := t') (v := u) ⟨hb.nonneg, hb.sum_eq⟩ fun i hi =>
    (hb.slide_eq_zero_iff hc1).1 (hu ▸ hi)
  obtain ⟨k, j, σ, hj, -, hσ, hL⟩ := h t' v' hv'
  refine ⟨k, j, σ, hj, ?_, hσ, hL⟩
  have := congrArg abs (hL u)
  rw [hu, hb.level_slide, abs_mul, hσ, one_mul] at this
  rwa [← this]

/-- Two such functions at a point differ by a sign on the segment across the disc. -/
theorem exists_sign {w' : Fin (d.1 + 1) → ℝ} (h' : IsOffset V x w' p) {t : Fin m}
    {v : stdSimplex ℝ (Fin 4)} (hv : placeMap V t v = p) : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∑ i, p i * w' i = s * ∑ i, p i * w i ∧
        ∀ c, slide w' p c = slide w p (s * c) := by
  obtain ⟨k, j, σ, hj, hlt, hσ, hL⟩ := h t v hv
  obtain ⟨k', j', σ', hj', hlt', hσ', hL'⟩ := h' t v hv
  obtain ⟨rfl, rfl⟩ := hx.numbers.eq_of_near hj' hj hlt' hlt
  have hcorner : ∀ (w : Fin (d.1 + 1) → ℝ) b,
      ∑ i, placeMap V t (Pi.single b 1) i * w i = w (V t b) := fun w b => by
    rw [show placeMap V t (Pi.single b 1) = Pi.single (V t b) 1 by
      simp [placeMap, Pi.single_apply]]
    simp [Pi.single_apply]
  have hsupp : ∀ i, p i ≠ 0 → ∃ b, V t b = i := fun i hi => by
    by_contra hb
    exact hi (hv ▸ placeMap_apply_of_notMem t _ (not_exists.1 hb))
  have hpair : ∀ b, w' (V t b) * σ = w (V t b) * σ' := fun b => by
    have h1 := hL ⟨Pi.single b 1, single_mem_stdSimplex ℝ b⟩
    have h2 := hL' ⟨Pi.single b 1, single_mem_stdSimplex ℝ b⟩
    rw [← hcorner w', ← hcorner w]
    refine (congrArg (· * σ) h2).trans (Eq.trans ?_ (congrArg (· * σ') h1).symm)
    ring
  have hsum : ∀ {w₁ w₂ : Fin (d.1 + 1) → ℝ}, (∀ i, p i ≠ 0 → w₁ i = w₂ i) →
      ∑ i, p i * w₁ i = ∑ i, p i * w₂ i := fun hw => Finset.sum_congr rfl fun i _ => by
    rcases eq_or_ne (p i) 0 with h0 | h0
    · simp [h0]
    · rw [hw i h0]
  have hσ0 : σ ≠ 0 := by rintro rfl; simp at hσ
  rcases abs_eq_abs.1 (hσ'.trans hσ.symm) with rfl | rfl
  · have hw : ∀ i, p i ≠ 0 → w' i = w i := fun i hi => by
      obtain ⟨b, rfl⟩ := hsupp i hi
      exact mul_right_cancel₀ hσ0 (hpair b)
    exact ⟨1, Or.inl rfl, by rw [hsum hw, one_mul], fun c => by rw [slide_congr hw, one_mul]⟩
  · have hw : ∀ i, p i ≠ 0 → w' i = (-w) i := fun i hi => by
      obtain ⟨b, rfl⟩ := hsupp i hi
      exact mul_right_cancel₀ hσ0 ((hpair b).trans (by rw [Pi.neg_apply]; ring))
    refine ⟨-1, Or.inr rfl, by rw [hsum hw]; simp, fun c => ?_⟩
    rw [slide_congr hw, ← (h.isBetween hx hv).1.slide_neg, neg_one_mul, neg_neg]

end IsOffset

/-- A linear function of the weights is continuous. -/
theorem continuous_level (w : Fin (d.1 + 1) → ℝ) :
    Continuous fun q : tetrahedraSpace d => ∑ i, (q : Fin (d.1 + 1) → ℝ) i * w i :=
  continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).mul continuous_const

/-- The function is the same at the points close by. -/
theorem IsOffset.eventually (hx : IsLabelledNumbers V x) {p : tetrahedraSpace d}
    (hspace : tetrahedraSpace d = ⋃ t, (fun v : stdSimplex ℝ (Fin 4) => placeMap V t v) '' univ)
    (h : IsOffset V x w p) : ∀ᶠ q : tetrahedraSpace d in 𝓝 p, IsOffset V x w q := by
  obtain ⟨t, v, -, hv⟩ := by simpa only [hspace, mem_iUnion, mem_image] using p.2
  have hp := (h.isBetween hx hv).2
  filter_upwards [(isOpen_lt (continuous_level w).abs continuous_const).mem_nhds hp,
    eventually_forall_mem_image_placeMap (V := V) p] with q hq hqp t' u hu
  obtain ⟨v', -, hv'⟩ := hqp t' ⟨u, mem_univ _, hu⟩
  obtain ⟨k, j, σ, hj, -, hσ, hL⟩ := h t' v' hv'
  refine ⟨k, j, σ, hj, ?_, hσ, hL⟩
  have := congrArg abs (hL u)
  rw [hu, abs_mul, hσ, one_mul] at this
  exact this ▸ hq

end Links5
