/-
The class of a string of a string link in the complement of the other strings.
-/
import Canon.Tangle.Longitude
import Canon.Lemmas.Tangle.Box
import Canon.Lemmas.Tangle.ComplementPaths
import Canon.Lemmas.Tangle.LongitudeLoop

/-!
# The class of a string in the complement of the other strings

For a string `j` of a string link `L`, the complement of the other strings contains the
complement of `L` and the string itself. The string, closed through the faces of the box, is a
loop in it. The loop of every parallel of the string is homotopic to this loop there: the
parallel is moved back to the string through curves that miss the other strings.
-/

open Set unitInterval

noncomputable section

namespace TangleB

variable {n : ℕ}

/-- The complement, in the box of `L`, of the strings of `L` other than the `j`-th. -/
def othersComplement (L : TangleB n 0) (j : Fin n) : Set (ℝ × ℝ × ℝ) :=
  {q | q ∈ Icc (0 : ℝ) L.width ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) L.height) ∧
    ∀ l, l ≠ j → q ∉ L.arc l '' Icc (0 : ℝ) 1}

/-- The complement of a string link lies in the complement of the strings other than the
`j`-th. -/
theorem complement_subset_othersComplement (L : TangleB n 0) (j : Fin n) :
    L.complement ⊆ L.othersComplement j := fun _ hq =>
  ⟨hq.1, fun l _ hl => hq.2 (Or.inl (mem_iUnion.2 ⟨l, hl⟩))⟩

/-- The points of a string lie in the complement of the other strings. -/
theorem arc_mem_othersComplement (L : TangleB n 0) (j : Fin n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    L.arc j t ∈ L.othersComplement j := by
  refine ⟨⟨?_, ?_, L.arc_snd_snd_mem_Icc j ht⟩, fun l hl hm => ?_⟩
  · exact ⟨(L.arc_fst_mem_Ioo j ht).1.le, (L.arc_fst_mem_Ioo j ht).2.le⟩
  · rcases eq_zero_or_eq_one_or_mem_Ioo ht with rfl | rfl | h
    · rw [(L.arc_zero_mem j).2.2.1]; constructor <;> norm_num
    · rw [(L.arc_one_mem j).2.2.1]; constructor <;> norm_num
    · exact ⟨(L.arc_mem_openBox j t h).2.2.1.le, (L.arc_mem_openBox j t h).2.2.2.1.le⟩
  · obtain ⟨t', ht', he⟩ := hm
    exact hl (L.arc_injective l j t' ht' t ht he).1

/-- The inclusion of the complement of a string link into the complement of the strings other
than the `j`-th. -/
def othersInclusion (L : TangleB n 0) (j : Fin n) : C(L.complement, L.othersComplement j) :=
  ⟨Set.inclusion (L.complement_subset_othersComplement j), continuous_inclusion _⟩

/-- A point of the front face of the box, and a point of the top or of the bottom face off the
plane `y = 0`, lies in the complement of the strings other than the `j`-th. -/
theorem mem_othersComplement_of_face (L : TangleB n 0) (j : Fin n) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ) L.width ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) L.height))
    (hb : q.2.1 = -1 ∨ ((q.2.2 = 0 ∨ q.2.2 = L.height) ∧ q.2.1 ≠ 0)) :
    q ∈ L.othersComplement j :=
  L.complement_subset_othersComplement j (L.mem_complement_of_face hq hb)

/-- A segment in the top or in the bottom face between two points of the complement of the other
strings that lie in front of the plane `y = 0` or on it, not both on it, lies in the complement
of the other strings. -/
theorem segPoint_mem_othersComplement {L : TangleB n 0} {j : Fin n} {x y : ℝ × ℝ × ℝ}
    (hx : x ∈ L.othersComplement j) (hy : y ∈ L.othersComplement j)
    (hz : (x.2.2 = 0 ∧ y.2.2 = 0) ∨ (x.2.2 = L.height ∧ y.2.2 = L.height))
    (hx0 : x.2.1 ≤ 0) (hy0 : y.2.1 ≤ 0) (hne : x.2.1 < 0 ∨ y.2.1 < 0) (t : I) :
    segPoint x y t ∈ L.othersComplement j := by
  by_cases h : (segPoint x y t).2.1 = 0
  · have h' : (1 - (t : ℝ)) * x.2.1 + t * y.2.1 = 0 := h
    have h1 : (1 - (t : ℝ)) * x.2.1 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 t.2.2) hx0
    have h2 : (t : ℝ) * y.2.1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos t.2.1 hy0
    rcases hne with hx1 | hy1
    · have h3 : (1 - (t : ℝ)) * x.2.1 = 0 := by linarith
      have ht : (t : ℝ) = 1 := by
        rcases mul_eq_zero.1 h3 with h4 | h4
        · linarith
        · linarith
      have : segPoint x y t = y := by ext <;> simp [segPoint, ht]
      rw [this]
      exact hy
    · have h3 : (t : ℝ) * y.2.1 = 0 := by linarith
      have ht : (t : ℝ) = 0 := by
        rcases mul_eq_zero.1 h3 with h4 | h4
        · exact h4
        · linarith
      have : segPoint x y t = x := by ext <;> simp [segPoint, ht]
      rw [this]
      exact hx
  · refine L.mem_othersComplement_of_face j (segPoint_mem_box hx.1 hy.1 t.2) (Or.inr ⟨?_, h⟩)
    rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      show (1 - (t : ℝ)) * x.2.2 + t * y.2.2 = 0
      rw [h1, h2]; ring
    · right
      show (1 - (t : ℝ)) * x.2.2 + t * y.2.2 = L.height
      rw [h1, h2]; ring

namespace IsStringLink

variable {p : Fin n → ℝ} {L : TangleB n 0}

/-- The point below the base point on the bottom face lies in the complement of the other
strings. -/
theorem belowBase_mem (hL : L.IsStringLink p) (j : Fin n) :
    ((L.width / 2, -1, 0) : ℝ × ℝ × ℝ) ∈ L.othersComplement j :=
  have hw : L.width = 1 := hL.1
  L.mem_othersComplement_of_face j
    ⟨⟨by rw [hw]; norm_num, by rw [hw]; norm_num⟩, ⟨le_refl _, by norm_num⟩, le_refl _,
      L.height_pos.le⟩
    (Or.inl rfl)

/-- The base point lies in the complement of the other strings. -/
theorem base_mem (L : TangleB n 0) (j : Fin n) :
    ((L.width / 2, -1, L.height) : ℝ × ℝ × ℝ) ∈ L.othersComplement j :=
  (L.othersInclusion j L.basePoint).2

/-- The segment in the top face from the base point to the point `(p j, -e, height)`, in the
complement of the strings other than the `j`-th. -/
def topSeg (j : Fin n) {e : ℝ} (he : 0 ≤ e)
    (hP : ((p j, -e, L.height) : ℝ × ℝ × ℝ) ∈ L.othersComplement j) :
    Path (L.othersInclusion j L.basePoint) (⟨(p j, -e, L.height), hP⟩ : L.othersComplement j) :=
  segPath (L.width / 2, -1, L.height) (p j, -e, L.height) fun t =>
    segPoint_mem_othersComplement (base_mem L j) hP (Or.inr ⟨rfl, rfl⟩)
      (by norm_num) (by simpa using he) (Or.inl (by norm_num)) t

/-- The segment in the bottom face from the point `(p j, -e, 0)` to the point below the base
point, in the complement of the strings other than the `j`-th. -/
def bottomSeg (hL : L.IsStringLink p) (j : Fin n) {e : ℝ} (he : 0 ≤ e)
    (hP : ((p j, -e, 0) : ℝ × ℝ × ℝ) ∈ L.othersComplement j) :
    Path (⟨(p j, -e, 0), hP⟩ : L.othersComplement j) ⟨(L.width / 2, -1, 0), hL.belowBase_mem j⟩ :=
  segPath (p j, -e, 0) (L.width / 2, -1, 0) fun t =>
    segPoint_mem_othersComplement hP (hL.belowBase_mem j) (Or.inl ⟨rfl, rfl⟩) (by simpa using he)
      (by norm_num) (Or.inr (by norm_num)) t

/-- The segment in the front face from the point below the base point up to the base point. -/
def frontSeg (hL : L.IsStringLink p) (j : Fin n) :
    Path (⟨(L.width / 2, -1, 0), hL.belowBase_mem j⟩ : L.othersComplement j)
      (L.othersInclusion j L.basePoint) :=
  segPath (L.width / 2, -1, 0) (L.width / 2, -1, L.height) fun t =>
    L.mem_othersComplement_of_face j
      (segPoint_mem_box (hL.belowBase_mem j).1 (base_mem L j).1 t.2)
      (Or.inl (by show (1 - (t : ℝ)) * (-1) + t * (-1) = -1; ring))

/-- A curve in the complement of the strings other than the `j`-th, as a path between its end
points. -/
def curvePath {j : Fin n} (γ : C(I, ℝ × ℝ × ℝ)) (hγ : ∀ t, γ t ∈ L.othersComplement j)
    {x y : ℝ × ℝ × ℝ} (h0 : γ 0 = x) (h1 : γ 1 = y) :
    Path (⟨x, h0 ▸ hγ 0⟩ : L.othersComplement j) ⟨y, h1 ▸ hγ 1⟩ :=
  ⟨⟨fun t => ⟨γ t, hγ t⟩, by fun_prop⟩, Subtype.ext h0, Subtype.ext h1⟩

/-- The loop, in the complement of the strings other than the `j`-th, of a curve `γ` that runs
from the point `(p j, -e, height)` of the top face to the point `(p j, -e, 0)` of the bottom
face: from the base point through the top face to the initial point of `γ`, along `γ`, through
the bottom face to the point below the base point, and up the front face. -/
def curveLoop (hL : L.IsStringLink p) (j : Fin n) {e : ℝ} (he : 0 ≤ e)
    (γ : C(I, ℝ × ℝ × ℝ)) (hγ : ∀ t, γ t ∈ L.othersComplement j)
    (h0 : γ 0 = (p j, -e, L.height)) (h1 : γ 1 = (p j, -e, 0)) :
    Path (L.othersInclusion j L.basePoint) (L.othersInclusion j L.basePoint) :=
  (topSeg j he (h0 ▸ hγ 0)).trans <| (curvePath γ hγ h0 h1).trans <|
    (hL.bottomSeg j he (h1 ▸ hγ 1)).trans (hL.frontSeg j)

/-- The loop of the `j`-th string in the complement of the other strings: from the base point
through the top face to the initial point of the string, along the string, through the bottom
face to the point below the base point, and up the front face. -/
def strandLoop (hL : L.IsStringLink p) (j : Fin n) :
    Path (L.othersInclusion j L.basePoint) (L.othersInclusion j L.basePoint) :=
  hL.curveLoop j (le_refl 0)
    ⟨fun t : I => L.arc j t, (L.arc_contDiff j).continuous.comp continuous_subtype_val⟩
    (fun t => L.arc_mem_othersComplement j t.2) (by simp [(hL.2 j).1]) (by simp [(hL.2 j).2])

/-- The loops `curveLoop` of two curves that agree at every time, with equal offsets `e = e'`, are
equal. -/
theorem curveLoop_congr (hL : L.IsStringLink p) (j : Fin n) {e e' : ℝ} (he : 0 ≤ e)
    (he' : 0 ≤ e') {γ γ' : C(I, ℝ × ℝ × ℝ)} (hγ : ∀ t, γ t ∈ L.othersComplement j)
    (hγ' : ∀ t, γ' t ∈ L.othersComplement j)
    (h0 : γ 0 = (p j, -e, L.height)) (h1 : γ 1 = (p j, -e, 0))
    (h0' : γ' 0 = (p j, -e', L.height)) (h1' : γ' 1 = (p j, -e', 0))
    (hee : e = e') (hγγ : ∀ t, γ t = γ' t) :
    hL.curveLoop j he γ hγ h0 h1 = hL.curveLoop j he' γ' hγ' h0' h1' := by
  subst hee
  obtain rfl : γ = γ' := ContinuousMap.ext hγγ
  rfl

/-- The loops of the curves of a continuous family in the complement of the strings other than
the `j`-th, whose end points slide along the segments from `(p j, 0, height)` and `(p j, 0, 0)`
to the front, are homotopic. -/
theorem curveLoop_homotopic (hL : L.IsStringLink p) (j : Fin n) {d : ℝ} (hd : 0 ≤ d)
    (K : C(I × I, ℝ × ℝ × ℝ)) (hK : ∀ s t, K (s, t) ∈ L.othersComplement j)
    (hK0 : ∀ s : I, K (s, 0) = (p j, -(s * d), L.height))
    (hK1 : ∀ s : I, K (s, 1) = (p j, -(s * d), 0)) :
    (hL.curveLoop j (mul_nonneg (0 : I).2.1 hd) ⟨fun t => K (0, t), by fun_prop⟩ (hK 0) (hK0 0)
      (hK1 0)).Homotopic
      (hL.curveLoop j (mul_nonneg (1 : I).2.1 hd) ⟨fun t => K (1, t), by fun_prop⟩ (hK 1)
        (hK0 1) (hK1 1)) := by
  refine ⟨{ toFun := fun q => hL.curveLoop j (mul_nonneg q.1.2.1 hd)
              ⟨fun t => K (q.1, t), by fun_prop⟩ (hK q.1) (hK0 q.1) (hK1 q.1) q.2
            continuous_toFun := ?_
            map_zero_left := fun t => rfl
            map_one_left := fun t => rfl
            prop' := ?_ }⟩
  · have c1 : Continuous ↿(fun s : I => topSeg (p := p) (L := L) j (mul_nonneg s.2.1 hd)
        (hK0 s ▸ hK s 0)) := by
      show Continuous fun q : I × I => (⟨segPoint (L.width / 2, -1, L.height)
        (p j, -(q.1 * d), L.height) q.2, _⟩ : L.othersComplement j)
      refine Continuous.subtype_mk ?_ _
      unfold segPoint
      fun_prop
    have c2 : Continuous ↿(fun s : I => curvePath (j := j) (⟨fun t => K (s, t), by fun_prop⟩ :
        C(I, ℝ × ℝ × ℝ)) (hK s) (hK0 s) (hK1 s)) := by
      show Continuous fun q : I × I => (⟨K (q.1, q.2), _⟩ : L.othersComplement j)
      refine Continuous.subtype_mk ?_ _
      fun_prop
    have c3 : Continuous ↿(fun s : I => hL.bottomSeg j (mul_nonneg s.2.1 hd)
        (hK1 s ▸ hK s 1)) := by
      show Continuous fun q : I × I => (⟨segPoint (p j, -(q.1 * d), 0)
        (L.width / 2, -1, 0) q.2, _⟩ : L.othersComplement j)
      refine Continuous.subtype_mk ?_ _
      unfold segPoint
      fun_prop
    have c4 : Continuous ↿(fun _ : I => hL.frontSeg j) := by
      show Continuous fun q : I × I => hL.frontSeg j q.2
      fun_prop
    exact Path.trans_continuous_family _ c1 _
      (Path.trans_continuous_family _ c2 _ (Path.trans_continuous_family _ c3 _ c4))
  · intro s t ht
    rcases ht with rfl | rfl
    · simp
    · simp

variable {j : Fin n} {d : ℝ} {c : C(I, ℝ × ℝ × ℝ)}

/-- Two concatenations of four paths in two sets of points of space, whose pieces agree as
curves in space, agree as curves in space. -/
theorem _root_.TangleB.trans_trans_trans_val_eq {S S' : Set (ℝ × ℝ × ℝ)} {a b c d e : S}
    {a' b' c' d' e' : S'} (γ₁ : Path a b) (γ₂ : Path b c) (γ₃ : Path c d) (γ₄ : Path d e)
    (γ₁' : Path a' b') (γ₂' : Path b' c') (γ₃' : Path c' d') (γ₄' : Path d' e')
    (h₁ : ∀ t, (γ₁ t).1 = (γ₁' t).1) (h₂ : ∀ t, (γ₂ t).1 = (γ₂' t).1)
    (h₃ : ∀ t, (γ₃ t).1 = (γ₃' t).1) (h₄ : ∀ t, (γ₄ t).1 = (γ₄' t).1) (t : I) :
    ((γ₁.trans (γ₂.trans (γ₃.trans γ₄))) t).1 = ((γ₁'.trans (γ₂'.trans (γ₃'.trans γ₄'))) t).1 := by
  simp only [Path.trans_apply]
  split_ifs
  · exact h₁ _
  · exact h₂ _
  · exact h₃ _
  · exact h₄ _

/-- The image of the loop of a parallel in the complement of the other strings is the loop of
the parallel there. -/
theorem longitudeLoop_map (hL : L.IsStringLink p) (hc : L.IsParallel p j d c) :
    (hL.longitudeLoop hc).map (L.othersInclusion j).continuous =
      hL.curveLoop j hc.1.le c
        (fun t => L.complement_subset_othersComplement j (hc.mem_complement t)) hc.apply_zero
        hc.apply_one := by
  refine Path.ext (funext fun t => Subtype.ext ?_)
  show ((hL.longitudeLoop hc t : L.complement) : ℝ × ℝ × ℝ) = _
  exact trans_trans_trans_val_eq (S := L.complement) (S' := L.othersComplement j) _ _ _ _ _ _ _ _
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) t

/-- In the complement of the other strings, the loop of a parallel of a string is homotopic to
the loop of the string. -/
theorem longitudeLoop_map_homotopic (hL : L.IsStringLink p) (hc : L.IsParallel p j d c) :
    ((hL.longitudeLoop hc).map (L.othersInclusion j).continuous).Homotopic (hL.strandLoop j) := by
  rw [hL.longitudeLoop_map hc]
  obtain ⟨hd, -, K, hK0, hK1, hKe, hKc⟩ := id hc
  have hK : ∀ s t : I, K (s, t) ∈ L.othersComplement j := by
    intro s t
    rcases eq_or_lt_of_le s.2.1 with h0 | h0
    · have hs : s = 0 := Subtype.ext h0.symm
      rw [hs, hK0 t]
      exact L.arc_mem_othersComplement j t.2
    · exact L.complement_subset_othersComplement j (hKc s t h0)
  have key := hL.curveLoop_homotopic j hd.le K hK (fun s => (hKe s).1) (fun s => (hKe s).2)
  have e0 := hL.curveLoop_congr j (mul_nonneg (0 : I).2.1 hd.le) (le_refl 0)
    (γ := ⟨fun t => K (0, t), by fun_prop⟩)
    (γ' := ⟨fun t : I => L.arc j t, (L.arc_contDiff j).continuous.comp continuous_subtype_val⟩)
    (hK 0) (fun t => L.arc_mem_othersComplement j t.2) ((hKe 0).1) ((hKe 0).2)
    (by simp [(hL.2 j).1]) (by simp [(hL.2 j).2]) (by simp) (fun t => hK0 t)
  have e1 := hL.curveLoop_congr j (mul_nonneg (1 : I).2.1 hd.le) hd.le
    (γ := ⟨fun t => K (1, t), by fun_prop⟩) (γ' := c)
    (hK 1) (fun t => L.complement_subset_othersComplement j (hc.mem_complement t)) ((hKe 1).1)
    ((hKe 1).2) hc.apply_zero hc.apply_one (by simp) (fun t => hK1 t)
  rw [e0, e1] at key
  exact key.symm

/-- The meridian loop of a string lies in the top face, on the front edge or at distance at most
the gap from the initial point of the string in the direction of the `x`-axis. -/
theorem meridianLoop_shape (hL : L.IsStringLink p) (i : Fin n) (t : I) :
    ((hL.meridianLoop i t : L.complement) : ℝ × ℝ × ℝ).2.2 = L.height ∧
      (((hL.meridianLoop i t : L.complement) : ℝ × ℝ × ℝ).2.1 = -1 ∨
        |((hL.meridianLoop i t : L.complement) : ℝ × ℝ × ℝ).1 - p i| ≤ gap p i) := by
  have hg := gap_pos hL.point_injective hL.point_mem i
  have hmem := mem_range_self (f := hL.meridianLoop i) t
  change _ ∈ range (Path.trans _ (Path.trans _ (Path.trans _ (Path.trans _ _)))) at hmem
  have key : ∀ {X : Type} [TopologicalSpace X] {a b c : X} (γ₁ : Path a b) (γ₂ : Path b c)
      (x : X), x ∈ range (γ₁.trans γ₂) → x ∈ range γ₁ ∨ x ∈ range γ₂ := fun γ₁ γ₂ x hx =>
    (Set.ext_iff.1 (Path.trans_range γ₁ γ₂) x).1 hx
  have hz : ∀ s : I, (1 - (s : ℝ)) * L.height + s * L.height = L.height := fun s => by ring
  rcases key _ _ _ hmem with ⟨s, hs⟩ | hmem
  · rw [← hs]
    refine ⟨hz s, Or.inl ?_⟩
    show (1 - (s : ℝ)) * (-1) + s * (-1) = -1
    ring
  rcases key _ _ _ hmem with ⟨s, hs⟩ | hmem
  · rw [← hs]
    refine ⟨hz s, Or.inr ?_⟩
    show |(1 - (s : ℝ)) * (p i - gap p i) + s * (p i - gap p i) - p i| ≤ gap p i
    rw [show (1 - (s : ℝ)) * (p i - gap p i) + s * (p i - gap p i) - p i = -gap p i by ring,
      abs_neg, abs_of_pos hg]
  rcases key _ _ _ hmem with ⟨s, hs⟩ | hmem
  · rw [← hs]
    refine ⟨hz s, Or.inr ?_⟩
    show |(1 - (s : ℝ)) * (p i - gap p i) + s * (p i + gap p i) - p i| ≤ gap p i
    rw [show (1 - (s : ℝ)) * (p i - gap p i) + s * (p i + gap p i) - p i =
      (2 * s - 1) * gap p i by ring, abs_mul, abs_of_pos hg]
    have : |2 * (s : ℝ) - 1| ≤ 1 := abs_le.2 ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
    nlinarith
  rcases key _ _ _ hmem with ⟨s, hs⟩ | ⟨s, hs⟩
  · rw [← hs]
    refine ⟨hz s, Or.inr ?_⟩
    show |(1 - (s : ℝ)) * (p i + gap p i) + s * (p i + gap p i) - p i| ≤ gap p i
    rw [show (1 - (s : ℝ)) * (p i + gap p i) + s * (p i + gap p i) - p i = gap p i by ring,
      abs_of_pos hg]
  · rw [← hs]
    refine ⟨hz s, Or.inl ?_⟩
    show (1 - (s : ℝ)) * (-1) + s * (-1) = -1
    ring

/-- In the complement of the other strings the meridian loop of a string is homotopic to the
constant loop: it is pushed to the front edge of the top face, past the initial point of the
string, and contracted there. -/
theorem meridianLoop_map_homotopic_refl (hL : L.IsStringLink p) (j : Fin n) :
    ((hL.meridianLoop j).map (L.othersInclusion j).continuous).Homotopic (Path.refl _) := by
  have hg := gap_pos hL.point_injective hL.point_mem j
  let γ' : Path (L.othersInclusion j L.basePoint) (L.othersInclusion j L.basePoint) :=
    { toFun := fun t => ⟨(((hL.meridianLoop j t : L.complement) : ℝ × ℝ × ℝ).1, -1, L.height),
        L.mem_othersComplement_of_face j ⟨(hL.meridianLoop j t).2.1.1, ⟨le_refl _, by norm_num⟩,
          L.height_pos.le, le_refl _⟩ (Or.inl rfl)⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        fun_prop
      source' := by
        apply Subtype.ext
        simp only [Path.source]
        rfl
      target' := by
        apply Subtype.ext
        simp only [Path.target]
        rfl }
  refine (homotopic_of_segPoint_mem _ γ' fun t s => ?_).trans
    (homotopic_refl_of_segPoint_mem γ' fun t s => ?_)
  · obtain ⟨hz, hy⟩ := hL.meridianLoop_shape j t
    refine ⟨segPoint_mem_box (hL.meridianLoop j t).2.1 (γ' t).2.1 s.2, fun l hl hm => ?_⟩
    obtain ⟨t', ht', he⟩ := hm
    have hz' : (L.arc l t').2.2 = L.height := by
      rw [he]
      show (1 - (s : ℝ)) * ((hL.meridianLoop j t : L.complement) : ℝ × ℝ × ℝ).2.2 +
        s * L.height = L.height
      rw [hz]
      ring
    rcases L.eq_zero_or_eq_one_of_arc_snd_snd_eq_height l ht' hz' with rfl | rfl
    · rw [(hL.2 l).1] at he
      have hx : p l = (1 - (s : ℝ)) * ((hL.meridianLoop j t : L.complement) : ℝ × ℝ × ℝ).1 +
          s * ((hL.meridianLoop j t : L.complement) : ℝ × ℝ × ℝ).1 := congrArg Prod.fst he
      have hy0 : (0 : ℝ) = (1 - (s : ℝ)) *
          ((hL.meridianLoop j t : L.complement) : ℝ × ℝ × ℝ).2.1 + s * (-1) :=
        congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) he
      rcases hy with hy | hy
      · rw [hy] at hy0
        linarith
      · have h1 := gap_le p j (x := p l) (Or.inr (Or.inr ⟨l, hl, rfl⟩))
        have h2 : p l = ((hL.meridianLoop j t : L.complement) : ℝ × ℝ × ℝ).1 := by
          rw [hx]; ring
        rw [← h2] at hy
        linarith
    · rw [(hL.2 l).2] at hz'
      exact L.height_pos.ne hz'
  · exact L.mem_othersComplement_of_face j
      (segPoint_mem_box (γ' t).2.1 (base_mem L j).1 s.2)
      (Or.inl (by show (1 - (s : ℝ)) * (-1) + s * (-1) = -1; ring))

/-- The meridians of a string link in the group of the complement of the strings other than the
`j`-th: the meridians followed by the homomorphism that the inclusion of the complement of the
string link induces. -/
def othersMeridianHom (hL : L.IsStringLink p) (j : Fin n) : FreeGroup (Fin n) →*
    (FundamentalGroup ↥(L.othersComplement j) (L.othersInclusion j L.basePoint))ᵐᵒᵖ :=
  (MonoidHom.op (FundamentalGroup.map (L.othersInclusion j) L.basePoint)).comp hL.meridianHom

/-- The meridian of a string is trivial in the group of the complement of the other strings. -/
theorem othersMeridianHom_of_self (hL : L.IsStringLink p) (j : Fin n) :
    hL.othersMeridianHom j (FreeGroup.of j) = 1 := by
  have h : FundamentalGroup.map (L.othersInclusion j) L.basePoint
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (hL.meridianLoop j))) = 1 := by
    rw [FundamentalGroup.one_def]
    exact Path.Homotopic.Quotient.eq.2 (hL.meridianLoop_map_homotopic_refl j)
  simp only [othersMeridianHom, MonoidHom.comp_apply, meridianHom_of]
  show MulOpposite.op (FundamentalGroup.map (L.othersInclusion j) L.basePoint
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (hL.meridianLoop j)))) = 1
  rw [h]
  rfl

/-- In the group of the complement of the strings other than the `j`-th, the image of a word in
the meridians does not change when the letters `x_j` are deleted from the word. -/
theorem othersMeridianHom_lift_delete (hL : L.IsStringLink p) (j : Fin n)
    (w : FreeGroup (Fin n)) :
    hL.othersMeridianHom j
      (FreeGroup.lift (fun i => if i = j then (1 : FreeGroup (Fin n)) else FreeGroup.of i) w) =
      hL.othersMeridianHom j w := by
  have h : (hL.othersMeridianHom j).comp
      (FreeGroup.lift fun i => if i = j then (1 : FreeGroup (Fin n)) else FreeGroup.of i) =
      hL.othersMeridianHom j := by
    ext i
    by_cases hi : i = j
    · subst hi
      simp [othersMeridianHom_of_self]
    · simp [hi]
  exact DFunLike.congr_fun h w

/-- A longitude word of a string represents, in the group of the complement of the other
strings, the class of the loop of the string, modulo the same term of the lower central
series. -/
theorem IsZeroFramedLongitudeWord.othersMeridianHom_inv_mul_strandLoop_mem {hL : L.IsStringLink p}
    {k : ℕ} {w : FreeGroup (Fin n)} (h : hL.IsZeroFramedLongitudeWord k j w) :
    (hL.othersMeridianHom j w)⁻¹ * MulOpposite.op
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (hL.strandLoop j))) ∈
        (⊤ : Subgroup (FundamentalGroup ↥(L.othersComplement j)
          (L.othersInclusion j L.basePoint))ᵐᵒᵖ).lowerCentralSeries k := by
  obtain ⟨-, d, c, hc, hmem⟩ := h
  have h1 := Subgroup.map_top_lowerCentralSeries_le
    (MonoidHom.op (FundamentalGroup.map (L.othersInclusion j) L.basePoint)) k
    (Subgroup.mem_map_of_mem _ hmem)
  have h2 : FundamentalGroup.map (L.othersInclusion j) L.basePoint
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (hL.longitudeLoop hc))) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (hL.strandLoop j)) :=
    Path.Homotopic.Quotient.eq.2 (hL.longitudeLoop_map_homotopic hc)
  rw [map_mul, map_inv] at h1
  have h3 : (MonoidHom.op (FundamentalGroup.map (L.othersInclusion j) L.basePoint))
      (MulOpposite.op (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (hL.longitudeLoop hc)))) =
      MulOpposite.op (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (hL.strandLoop j))) := by
    show MulOpposite.op _ = _
    rw [← h2]
    rfl
  rw [h3] at h1
  exact h1

end IsStringLink

end TangleB
