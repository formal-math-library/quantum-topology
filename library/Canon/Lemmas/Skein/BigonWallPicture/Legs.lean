/-
The legs of the box: their shape in the zones and their order.
-/
import Canon.Lemmas.Skein.BigonWallPicture
import Canon.Lemmas.Skein.BigonBoxProfile

/-!
# The legs of the box

The leg `Skein.Bigon.legPt e` over a point `e = (y, h)` of a wall of the strip is a curve over
the height of the box.  Between the levels `1/9` and `8/9` it is the vertical line through
`(boxSigmoid y, -boxTanh h)`; below the level `1/18` and above the level `17/18` it is the
vertical line through `(boxSigmoid h, 0)`.  Two legs over points in order (the second coordinate
and the height increase together) have different first coordinates at every level, so the legs
of an ordered list stand from left to right in the order of the list.
-/

open scoped ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.Bigon

/-! ### The legs in the zones -/

/-- The third coordinate of a leg is the level. -/
@[simp]
theorem legPt_snd_snd (e : ℝ × ℝ) (z : ℝ) : (legPt e z).2.2 = z :=
  rfl

/-- Away from the faces the leg is the vertical line through `(boxSigmoid y, -boxTanh h)`. -/
theorem legPt_of_mem {z : ℝ} (hz : z ∈ Icc (1 / 9 : ℝ) (8 / 9)) (e : ℝ × ℝ) :
    legPt e z = (boxSigmoid e.1, -boxTanh e.2, z) := by
  rw [legPt, boxCut_of_mem hz]
  simp

/-- Near the bottom face the leg is the vertical line through `(boxSigmoid h, 0)`. -/
theorem legPt_of_le {z : ℝ} (hz : z ≤ 1 / 18) (e : ℝ × ℝ) :
    legPt e z = (boxSigmoid e.2, 0, z) := by
  rw [legPt, boxCut_of_le hz]
  simp

/-- Near the top face the leg is the vertical line through `(boxSigmoid h, 0)`. -/
theorem legPt_of_ge {z : ℝ} (hz : 17 / 18 ≤ z) (e : ℝ × ℝ) :
    legPt e z = (boxSigmoid e.2, 0, z) := by
  rw [legPt, boxCut_of_ge hz]
  simp

/-- The first coordinate of a leg lies strictly between `0` and `1`. -/
theorem legPt_fst_mem_Ioo (e : ℝ × ℝ) (z : ℝ) : (legPt e z).1 ∈ Ioo (0 : ℝ) 1 := by
  have hc := boxCut_mem_Icc z
  have h1 := boxSigmoid_mem_Ioo e.1
  have h2 := boxSigmoid_mem_Ioo e.2
  show (1 - boxCut z) * boxSigmoid e.1 + boxCut z * boxSigmoid e.2 ∈ Ioo (0 : ℝ) 1
  rcases eq_or_lt_of_le hc.1 with h0 | h0
  · rw [← h0]
    simpa using h1
  · constructor
    · have := mul_pos h0 h2.1
      have := mul_nonneg (sub_nonneg.2 hc.2) h1.1.le
      linarith
    · have := mul_lt_mul_of_pos_left h2.2 h0
      have := mul_le_mul_of_nonneg_left h1.2.le (sub_nonneg.2 hc.2)
      linarith

/-- A leg is a smooth curve. -/
theorem contDiff_legPt (e : ℝ × ℝ) : ContDiff ℝ ∞ (legPt e) :=
  (((contDiff_const.sub contDiff_boxCut).mul contDiff_const).add
    (contDiff_boxCut.mul contDiff_const)).prodMk
    (((contDiff_const.sub contDiff_boxCut).mul contDiff_const).neg.prodMk contDiff_id)

/-! ### Legs in order -/

/-- Two legs over points in order have different first coordinates at every level: the leg over
the point with the smaller second coordinate and the smaller height is on the left. -/
theorem legPt_fst_lt {e e' : ℝ × ℝ} (h₁ : e.1 < e'.1) (h₂ : e.2 < e'.2) (z : ℝ) :
    (legPt e z).1 < (legPt e' z).1 := by
  have hc := boxCut_mem_Icc z
  have h1 := strictMono_boxSigmoid h₁
  have h2 := strictMono_boxSigmoid h₂
  show (1 - boxCut z) * boxSigmoid e.1 + boxCut z * boxSigmoid e.2 <
    (1 - boxCut z) * boxSigmoid e'.1 + boxCut z * boxSigmoid e'.2
  rcases eq_or_lt_of_le hc.1 with h0 | h0
  · rw [← h0]
    simpa using h1
  · have := mul_lt_mul_of_pos_left h2 h0
    have := mul_le_mul_of_nonneg_left h1.le (sub_nonneg.2 hc.2)
    linarith

/-- The legs of an ordered list stand from left to right at every level. -/
theorem IsOrdered.pairwise_legPt {E : List (ℝ × ℝ)} (hE : IsOrdered E) (z : ℝ) :
    (E.map legPt).Pairwise fun γ γ' => (γ z).1 < (γ' z).1 :=
  List.pairwise_map.2 (hE.imp fun h => legPt_fst_lt h.1 h.2 z)

/-- The legs of an ordered list, numbered along the list, stand from left to right at every
level. -/
theorem IsOrdered.strictMono_legPt {E : List (ℝ × ℝ)} (hE : IsOrdered E) (z : ℝ) :
    StrictMono fun k : Fin E.length => (legPt (E.get k) z).1 := fun i j hij =>
  have h := List.pairwise_iff_get.1 hE i j hij
  legPt_fst_lt h.1 h.2 z

/-! ### The set of the legs -/

theorem mem_legs {E : List (ℝ × ℝ)} {p : ℝ × ℝ × ℝ} :
    p ∈ legs E ↔ ∃ e ∈ E, p = legPt e p.2.2 :=
  Iff.rfl

/-- The points of a leg over a point of the list are points of the legs. -/
theorem legPt_mem_legs {E : List (ℝ × ℝ)} {e : ℝ × ℝ} (he : e ∈ E) (z : ℝ) :
    legPt e z ∈ legs E :=
  ⟨e, he, rfl⟩

/-- The points of the legs at the level `z`. -/
theorem mem_legs_iff_of_level {E : List (ℝ × ℝ)} {p : ℝ × ℝ × ℝ} {z : ℝ} (hp : p.2.2 = z) :
    p ∈ legs E ↔ ∃ e ∈ E, p = legPt e z := by
  rw [mem_legs, hp]

/-- The legs over a concatenation of two lists. -/
theorem legs_append (E E' : List (ℝ × ℝ)) : legs (E ++ E') = legs E ∪ legs E' := by
  ext p
  simp only [mem_legs, List.mem_append, mem_union]
  constructor
  · rintro ⟨e, he | he, h⟩
    · exact Or.inl ⟨e, he, h⟩
    · exact Or.inr ⟨e, he, h⟩
  · rintro (⟨e, he, h⟩ | ⟨e, he, h⟩)
    · exact ⟨e, Or.inl he, h⟩
    · exact ⟨e, Or.inr he, h⟩

/-- The set of the legs is closed. -/
theorem isClosed_legs (E : List (ℝ × ℝ)) : IsClosed (legs E) := by
  have e : legs E = ⋃ e ∈ {e | e ∈ E}, {p : ℝ × ℝ × ℝ | p = legPt e p.2.2} := by
    ext p
    simp only [mem_legs, mem_iUnion, mem_ofPred_eq, exists_prop]
  rw [e]
  exact (List.finite_toSet E).isClosed_biUnion fun e _ =>
    isClosed_eq continuous_id
      ((contDiff_legPt e).continuous.comp (continuous_snd.comp continuous_snd))

/-- Near a point which is not at the abscissa of a leg at its level there are no points of the
legs. -/
theorem legs_eventually_notMem {E : List (ℝ × ℝ)} {q : ℝ × ℝ × ℝ}
    (h : ∀ e ∈ E, (legPt e q.2.2).1 ≠ q.1) : ∀ᶠ p in 𝓝 q, p ∉ legs E :=
  (isClosed_legs E).isOpen_compl.mem_nhds fun ⟨e, he, hq⟩ => h e he (congrArg Prod.fst hq).symm

end Skein.Bigon
