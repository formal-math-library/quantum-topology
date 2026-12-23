import Canon.Other.Proofs.Lemmas.FiniteType.Finger.Drawing
import Canon.Other.Proofs.Lemmas.FiniteType.PureBraid.Negligible

/-!
# Braids inside the layers between two fingers

A short box about the middle height meets the arcs with two fingers in straight strands, one in
each of the wider positions. A pure braid put there is a braid among the layers, so between two
fingers a negligible braid may be left out up to the moves of the relation.
-/

noncomputable section

open Set Function
open scoped ContDiff Topology Manifold

namespace Canon

variable {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M] {c a : ℕ}

/-- The class of a type of links under equivalence by some moves. -/
def ProperLinkType.moveClass (G : ProperLink J M c a → ProperLink J M c a → Prop) :
    ProperLinkType J M c a → Quot fun g g' : ProperLink J M c a => g.IsMoveEquivalent G g' :=
  Quot.lift (Quot.mk _) fun _ _ h => Quot.sound (.rel _ _ (Or.inr
    ((Relation.EqvGen.is_equivalence _).eqvGen_iff.1 (.rel _ _ h))))

lemma ProperLinkType.moveClass_type (G : ProperLink J M c a → ProperLink J M c a → Prop)
    (L : ProperLink J M c a) : L.type.moveClass G = Quot.mk _ L := rfl

namespace BraidWord.Finger

open Layer

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {m : ℕ}

/-- The heights of three blocks, the middle one in a short interval about `1 / 2`. -/
def middle : Fin 6 → ℝ := ![2 / 3, 11 / 20, 11 / 20, 9 / 20, 9 / 20, 1 / 3]

/-- The short box about the middle height across all the wider positions. -/
def insetBox (m : ℕ) : V → V :=
  coordMap (fun x => x * ((m + 1) / (m + 5))) fun z => 9 / 20 + z / 10

lemma middle_values : middle 0 = 2 / 3 ∧ middle 1 = 11 / 20 ∧ middle 2 = 11 / 20 ∧
    middle 3 = 9 / 20 ∧ middle 4 = 9 / 20 ∧ middle 5 = 1 / 3 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

lemma isLayout_middle (a b c : List (Layer (m + 4))) : IsLayout a b c middle := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp only [middle, Matrix.cons_val] <;>
    norm_num

lemma insetBox_facts (m : ℕ) :
    ContDiff ℝ ∞ (insetBox m) ∧ Injective (insetBox m) ∧
      (∀ x : V, Bijective (fderiv ℝ (insetBox m) x)) ∧
      IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) (insetBox m) ∧
      Topology.IsOpenEmbedding (insetBox m) ∧ insetBox m '' box (m + 4) ⊆ box m := by
  have hκ : (0 : ℝ) < (m + 1) / (m + 5) := by positivity
  have hκ' : ((m : ℝ) + 1) / (m + 5) * (m + 5) = m + 1 :=
    div_mul_cancel₀ _ (by positivity)
  have ha : ContDiff ℝ ∞ fun x : ℝ => x * (((m : ℝ) + 1) / (m + 5)) := by fun_prop
  have hb : ContDiff ℝ ∞ fun z : ℝ => 9 / 20 + z / 10 := by fun_prop
  have hd : ∀ x : V, 0 < deriv (fun x : ℝ => x * (((m : ℝ) + 1) / (m + 5))) (x 0) *
      deriv (fun z : ℝ => 9 / 20 + z / 10) (x 2) := fun x => by
    have h₁ := (((hasDerivAt_id' (x 0)).mul_const (((m : ℝ) + 1) / (m + 5)))).deriv
    have h₂ := (((hasDerivAt_id' (x 2)).div_const 10).const_add (9 / 20)).deriv
    rw [h₁, h₂]
    positivity
  have hinj : Injective (insetBox m) := coordMap_injective
    (fun x y e => mul_right_cancel₀ hκ.ne' e) fun x y e => by simpa using e
  refine ⟨contDiff_coordMap ha hb, hinj, fun x => ?_, isOrientationPreserving_coordMap ha hb hd,
    ?_, ?_⟩
  · exact (LinearEquiv.ofIsUnitDet (v := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis)
      (v' := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis)
      (f := (fderiv ℝ (insetBox m) x).toLinearMap)
      (by rw [LinearMap.det_toMatrix, insetBox, det_fderiv_coordMap ha hb]
          exact (hd x).ne'.isUnit)).bijective
  · let E : V ≃ₜ V :=
      { toFun := insetBox m
        invFun := coordMap (fun x => x / (((m : ℝ) + 1) / (m + 5))) fun z => (z - 9 / 20) * 10
        left_inv := fun x => by
          ext i; fin_cases i <;> simp [insetBox, coordMap]
          field_simp
        right_inv := fun x => by
          ext i; fin_cases i <;> simp [insetBox, coordMap]
          field_simp
        continuous_toFun := (contDiff_coordMap ha hb).continuous
        continuous_invFun := (contDiff_coordMap (by fun_prop) (by fun_prop)).continuous }
    exact E.isOpenEmbedding
  · rintro _ ⟨v, ⟨⟨x₀, x₁⟩, hy, ⟨z₀, z₁⟩⟩, rfl⟩
    push_cast at x₁
    refine ⟨⟨?_, ?_⟩, by simpa [insetBox, coordMap] using hy, ?_⟩
    · simpa [insetBox, coordMap] using mul_nonneg x₀ hκ.le
    · simp [insetBox, coordMap]
      nlinarith
    · simp [insetBox, coordMap]
      constructor <;> linarith

/-- In the short interval the blocks are straight or the middle list, elsewhere the middle list
does not show. -/
lemma blockStrands_middle {pre post v : List (Layer (m + 4))} (hv : bottom v = 1)
    (j : Fin (m + 4)) (z : ℝ) :
    (z ∉ Icc (9 / 20 : ℝ) (11 / 20) →
      blockStrands pre v post middle j z = blockStrands pre [] post middle j z) ∧
    (z ∈ Icc (9 / 20 : ℝ) (11 / 20) → blockStrands pre v post middle j z =
      layerPoint v (bottom pre j) (v.length * (1 - 10 * (z - 9 / 20))) z) := by
  obtain ⟨-, t₁, t₂, t₃, t₄, -⟩ := middle_values
  refine ⟨fun hz => ?_, fun hz => ?_⟩
  · simp only [mem_Icc, not_and_or, not_le] at hz
    rcases hz with hz | hz
    · rw [blockStrands_third (isLayout_middle _ _ _) j (by rw [t₃]; exact hz.le),
        blockStrands_third (isLayout_middle _ _ _) j (by rw [t₃]; exact hz.le), hv]
      simp [Layer.bottom]
    · rw [blockStrands_first (isLayout_middle _ _ _) j (by rw [t₂]; exact hz.le),
        blockStrands_first (isLayout_middle _ _ _) j (by rw [t₂]; exact hz.le)]
  · rw [blockStrands_second (isLayout_middle _ _ _) j (by rw [t₁]; exact hz.2)
      (by rw [t₄]; exact hz.1), t₂, t₃]
    congr 1
    simp [depth]
    ring_nf
    simp

/-- A point of a finger at a height in the short interval is on one of its strands. -/
lemma finger_band (S : Fin (m + 4) → ℝ → V) (R P N : Fin (m + 4)) {t : ℝ}
    (h : height t ∈ Icc (9 / 20 : ℝ) (11 / 20)) :
    ∃ j, finger S R P N height t = S j (height t) ∧
      ∀ S' : Fin (m + 4) → ℝ → V, finger S' R P N height t = S' j (height t) := by
  rcases le_or_gt t (7 / 24) with h₁ | h₁
  · exact ⟨P, finger_first h₁, fun _ => finger_first h₁⟩
  rcases le_or_gt (17 / 24) t with h₄ | h₄
  · exact ⟨R, finger_last h₄, fun _ => finger_last h₄⟩
  rcases lt_or_ge t (3 / 8) with h₂ | h₂
  · linarith [(height_cap_mem ⟨h₁.le, h₂.le⟩).1, h.2]
  rcases le_or_gt t (5 / 8) with h₃ | h₃
  · exact ⟨N, finger_middle ⟨h₂, h₃⟩, fun _ => finger_middle ⟨h₂, h₃⟩⟩
  · linarith [(height_cup_mem ⟨h₃.le, h₄.le⟩).2, h.1]

/-- Each strand is run through in the short interval. -/
lemma finger_cover (S : Fin (m + 4) → ℝ → V) (R P N : Fin (m + 4)) {z : ℝ}
    (h : z ∈ Icc (9 / 20 : ℝ) (11 / 20)) {j : Fin (m + 4)} (hj : j = R ∨ j = P ∨ j = N) :
    ∃ t ∈ Icc (0 : ℝ) 1, finger S R P N height t = S j z := by
  rcases hj with rfl | rfl | rfl
  · have ht : (17 / 24 : ℝ) ≤ (2 * z + 3) / 5 := by linarith [h.1]
    refine ⟨(2 * z + 3) / 5, ⟨by linarith, by linarith [h.2]⟩, ?_⟩
    rw [finger_last ht, height_last ht, window_of_le (by norm_num) (by linarith [h.2])]
    congr 1
    ring
  · have ht : 2 * z / 5 ≤ (7 / 24 : ℝ) := by linarith [h.2]
    refine ⟨2 * z / 5, ⟨by linarith [h.1], by linarith⟩, ?_⟩
    rw [finger_first ht, height_first ht, window_of_ge (by norm_num) (by linarith [h.1])]
    congr 1
    ring
  · have ht : (3 / 2 - z) / 2 ∈ Icc (3 / 8 : ℝ) (5 / 8) := ⟨by linarith [h.2], by linarith [h.1]⟩
    refine ⟨(3 / 2 - z) / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    rw [finger_middle ht, height_middle ht]
    congr 1
    ring

/-- The arcs with two fingers. -/
private abbrev arcs (S : Fin (m + 4) → ℝ → V) : Fin m → ℝ → V :=
  drawing S (leftArc true S) (rightArc true S)

lemma arcs_band {S S' : Fin (m + 4) → ℝ → V} (hS : ∀ j z, S j z 2 = z)
    (hout : ∀ j, ∀ z ∉ Icc (9 / 20 : ℝ) (11 / 20), S' j z = S j z) (p : Fin m) (t : ℝ) :
    (arcs S' p t = arcs S p t ∧ arcs S p t 2 ∉ Icc (9 / 20 : ℝ) (11 / 20)) ∨
      ∃ j, ∃ z ∈ Icc (9 / 20 : ℝ) (11 / 20),
        arcs S p t = narrow m (S j z) ∧ arcs S' p t = narrow m (S' j z) := by
  have hfin : ∀ R P N : Fin (m + 4),
      (finger S' R P N height t = finger S R P N height t ∧
        finger S R P N height t 2 ∉ Icc (9 / 20 : ℝ) (11 / 20)) ∨
      ∃ j, ∃ z ∈ Icc (9 / 20 : ℝ) (11 / 20),
        finger S R P N height t = S j z ∧ finger S' R P N height t = S' j z := by
    intro R P N
    by_cases hz : height t ∈ Icc (9 / 20 : ℝ) (11 / 20)
    · obtain ⟨j, e, e'⟩ := finger_band S R P N hz
      exact Or.inr ⟨j, _, hz, e, e' S'⟩
    · refine Or.inl ⟨by simp only [finger, hout _ _ hz], ?_⟩
      simpa [finger, hS] using hz
  have key : (wide S' (leftArc true S') (rightArc true S') p t =
        wide S (leftArc true S) (rightArc true S) p t ∧
      wide S (leftArc true S) (rightArc true S) p t 2 ∉ Icc (9 / 20 : ℝ) (11 / 20)) ∨
      ∃ j, ∃ z ∈ Icc (9 / 20 : ℝ) (11 / 20),
        wide S (leftArc true S) (rightArc true S) p t = S j z ∧
          wide S' (leftArc true S') (rightArc true S') p t = S' j z := by
    simp only [wide, leftArc, rightArc, if_true]
    split_ifs
    · exact hfin _ _ _
    · exact hfin _ _ _
    · by_cases hz : t ∈ Icc (9 / 20 : ℝ) (11 / 20)
      · exact Or.inr ⟨_, t, hz, rfl, rfl⟩
      · exact Or.inl ⟨hout _ _ hz, by rwa [hS]⟩
  rcases key with ⟨e, hz⟩ | ⟨j, z, hz, e, e'⟩
  · exact Or.inl ⟨by simp only [arcs, drawing, e], by simpa [arcs, drawing, narrow] using hz⟩
  · exact Or.inr ⟨j, z, hz, by simp only [arcs, drawing, e], by simp only [arcs, drawing, e']⟩

lemma arcs_cover (hm : 2 ≤ m) (S : Fin (m + 4) → ℝ → V) (j : Fin (m + 4)) {z : ℝ}
    (hz : z ∈ Icc (9 / 20 : ℝ) (11 / 20)) :
    ∃ p, ∃ t ∈ Icc (0 : ℝ) 1, arcs S p t = narrow m (S j z) := by
  have hj := j.isLt
  by_cases h₁ : (j : ℕ) ≤ 2
  · obtain ⟨t, ht, e⟩ := finger_cover S (col m 2) (col m 1) (col m 0) hz (j := j) (by
      rcases (by omega : (j : ℕ) = 2 ∨ (j : ℕ) = 1 ∨ (j : ℕ) = 0) with h | h | h <;>
        simp [Fin.ext_iff, col, h])
    exact ⟨⟨0, by omega⟩, t, ht, by simp [arcs, drawing, wide, leftArc, e]⟩
  by_cases h₂ : m + 1 ≤ (j : ℕ)
  · obtain ⟨t, ht, e⟩ := finger_cover S (col m (m + 1)) (col m (m + 2)) (col m (m + 3)) hz (j := j)
      (by
        rcases (by omega : (j : ℕ) = m + 1 ∨ (j : ℕ) = m + 2 ∨ (j : ℕ) = m + 3) with h | h | h <;>
          simp [Fin.ext_iff, col, h])
    refine ⟨⟨m - 1, by omega⟩, t, ht, ?_⟩
    simp only [arcs, drawing, wide, rightArc, if_true]
    rw [if_neg (by omega), if_pos (by omega), e]
  · refine ⟨⟨(j : ℕ) - 2, by omega⟩, z, ⟨by linarith [hz.1], by linarith [hz.2]⟩, ?_⟩
    simp only [arcs, drawing, wide]
    rw [if_neg (by omega), if_neg (by omega)]
    congr 2
    exact Fin.ext (by simp [col]; omega)

lemma narrow_layerPoint (v : List (Layer (m + 4))) (q : Fin (m + 4)) {z : ℝ}
    (hz : z ∈ Icc (9 / 20 : ℝ) (11 / 20)) :
    narrow m (layerPoint v q (v.length * (1 - 10 * (z - 9 / 20))) z) =
      insetBox m (Layer.strands v q (10 * (z - 9 / 20))) := by
  rw [narrow_of_mem m (by
    constructor <;> simp [layerPoint] <;> linarith [hz.1, hz.2])]
  ext i
  fin_cases i <;> simp [layerPoint, insetBox, coordMap, Layer.strands, Layer.graph]

lemma narrow_straight_band (q : Fin (m + 4)) {z : ℝ} (hz : z ∈ Icc (9 / 20 : ℝ) (11 / 20)) :
    narrow m (layerPoint ([] : List (Layer (m + 4))) q 0 z) =
      insetBox m (strand ([] : BraidWord (m + 4)) q (10 * (z - 9 / 20))) := by
  rw [narrow_of_mem m (by
    constructor <;> simp [layerPoint] <;> linarith [hz.1, hz.2]), BraidWord.strand_nil]
  ext i
  fin_cases i <;> simp [layerPoint, insetBox, coordMap, x, y]

variable {e : V → M} {L : ProperLink J M c a}

/-- The braids in the short box are the braids between the layers on its two sides. -/
theorem exists_insetBox (h : SeesBraidIn e ([] : BraidWord m) L) (hm : 2 ≤ m)
    {pre post : List (Layer (m + 4))} (hpre : IsSigned pre) (hpost : IsSigned post)
    (hl : FitsLeft true (bottom (pre ++ post))) (hr : FitsRight true (bottom (pre ++ post)))
    (hi : FixesInner (bottom (pre ++ post))) :
    ∃ (L' : ProperLink J M c a) (h' : SeesBraidIn (e ∘ insetBox m) ([] : BraidWord (m + 4)) L'),
      ∀ v : List (Layer (m + 4)), IsSigned v → bottom v = 1 →
        h'.relinkClass (Layer.strands v) = fingerClass h true true (pre ++ v ++ post) := by
  obtain ⟨hΦs, hΦi, hΦd, -, hΦo, hsub⟩ := insetBox_facts m
  obtain ⟨t₀, -, -, -, -, t₅⟩ := middle_values
  have hwide : ∀ v, IsSigned v → IsWideStrands (blockStrands pre v post middle)
      (bottom (pre ++ v ++ post)) := fun v hv =>
    isWideStrands_blockStrands hpre hv hpost (isLayout_middle _ _ _) t₀.le t₅.ge
  set S := blockStrands pre [] post middle
  have hS : IsWideStrands S (bottom (pre ++ [] ++ post)) := hwide [] fun _ hl' =>
    absurd hl' List.not_mem_nil
  have hP : IsArcs (arcs S) := isArcs_drawing_arcs hS hm (by simpa using hl) (by simpa using hr)
    (by simpa using hi)
  have hband : ∀ (j : Fin (m + 4)) {z : ℝ}, z ∈ Icc (9 / 20 : ℝ) (11 / 20) →
      narrow m (S j z) =
        insetBox m (strand ([] : BraidWord (m + 4)) (bottom pre j) (10 * (z - 9 / 20))) :=
    fun j z hz => by
      simp only [S]
      rw [(blockStrands_middle (v := []) (by simp [Layer.bottom]) j z).2 hz]
      simpa using narrow_straight_band (bottom pre j) hz
  have hunit : ∀ {z : ℝ}, z ∈ Icc (9 / 20 : ℝ) (11 / 20) →
      10 * (z - 9 / 20) ∈ Icc (0 : ℝ) 1 := fun hz => by
    constructor <;> linarith [hz.1, hz.2]
  have hzbox : ∀ {w : V}, w ∈ insetBox m '' box (m + 4) → w 2 ∈ Icc (9 / 20 : ℝ) (11 / 20) := by
    rintro _ ⟨v, ⟨-, -, z₀, z₁⟩, rfl⟩
    simp [insetBox, coordMap]
    constructor <;> linarith
  have hin : (⋃ p, arcs S p '' Icc 0 1) ∩ insetBox m '' box (m + 4) =
      insetBox m '' geometricBraid ([] : BraidWord (m + 4)) := by
    refine Subset.antisymm ?_ ?_
    · rintro w ⟨hw, hwb⟩
      obtain ⟨p, t, ht, rfl⟩ := mem_iUnion.1 hw
      rcases arcs_band hS.height (fun _ _ _ => rfl) p t with ⟨-, hz⟩ | ⟨j, z, hz, e₁, -⟩
      · exact absurd (hzbox hwb) hz
      · rw [e₁, hband j hz]
        exact mem_image_of_mem _ (mem_iUnion.2 ⟨_, _, hunit hz, rfl⟩)
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨q, u, hu, rfl⟩ := mem_iUnion.1 hw
      refine ⟨?_, mem_image_of_mem _ (geometricBraid_subset_box _
        (mem_iUnion.2 ⟨q, u, hu, rfl⟩))⟩
      have hz : 9 / 20 + u / 10 ∈ Icc (9 / 20 : ℝ) (11 / 20) := by
        constructor <;> linarith [hu.1, hu.2]
      obtain ⟨p, t, ht, e₁⟩ := arcs_cover hm S ((bottom pre).symm q) hz
      refine mem_iUnion.2 ⟨p, t, ht, ?_⟩
      rw [e₁, hband _ hz, Equiv.apply_symm_apply]
      congr 2
      ring
  have h' := h.seesBraidIn_arcsLink hP hΦo hΦs hΦd hsub hin
  refine ⟨_, h', fun v hv hbv => ?_⟩
  have hQs := hwide v hv
  have hb : bottom (pre ++ v ++ post) = bottom (pre ++ post) := by simp [bottom_append, hbv]
  have hQ : IsArcs (arcs (blockStrands pre v post middle)) :=
    isArcs_drawing_arcs hQs hm (hb ▸ hl) (hb ▸ hr) (hb ▸ hi)
  rw [h.arcsClass_insert hP hQ hsub h' (isStrands_strands v hbv hv) fun p t _ => ?_]
  · rw [fingerClass, slab_eq_blockStrands]
    exact arcsClass_layouts h hm hpre hv hpost (hb ▸ hl) (hb ▸ hr) (hb ▸ hi) (isLayout_middle _ _ _)
      (isLayout_contiguous _ _ _ (by norm_num : (1 / 3 : ℝ) < 2 / 3))
      ⟨t₀.le, (contiguous_bounds _ _ _).1⟩ ⟨t₅.ge, (contiguous_bounds _ _ _).2⟩
  rcases arcs_band hS.height (fun j z hz => (blockStrands_middle hbv j z).1 hz) p t
    with ⟨e₁, hz⟩ | ⟨j, z, hz, e₁, e₂⟩
  · exact Or.inl ⟨fun hw => hz (hzbox hw), e₁⟩
  · refine Or.inr ⟨bottom pre j, _, hunit hz, by rw [e₁, hband j hz], ?_⟩
    rw [e₂, (blockStrands_middle hbv j z).2 hz, narrow_layerPoint v _ hz]

variable {o : ManifoldOrientation J M} {G : ProperLink J M c a → ProperLink J M c a → Prop}

/-- Between two fingers a negligible braid may be left out. -/
theorem moveClass_fingerClass_negligible (h : SeesBraidIn e ([] : BraidWord m) L)
    (hpos : Skein.IsPositiveEmbedding o e) (hm : 2 ≤ m)
    {pre post : List (Layer (m + 4))} (hpre : IsSigned pre) (hpost : IsSigned post)
    (hl : FitsLeft true (bottom (pre ++ post))) (hr : FitsRight true (bottom (pre ++ post)))
    (hi : FixesInner (bottom (pre ++ post))) {v : BraidWord (m + 4)}
    (hv : IsNegligible o G (BraidGroup.ofWord v)) :
    (fingerClass h true true (pre ++ Layer.ofWord v ++ post)).moveClass G =
      (fingerClass h true true (pre ++ post)).moveClass G := by
  obtain ⟨L', h', hL'⟩ := exists_insetBox h hm hpre hpost hl hr hi
  obtain ⟨hΦs, hΦi, -, hΦp, -, -⟩ := insetBox_facts m
  have hpos' : Skein.IsPositiveEmbedding o (e ∘ insetBox m) :=
    Skein.isPositiveEmbedding_of_isOrientationPreserving (hpos.2.1.comp hΦs.contMDiff)
      (hpos.1.injective.comp hΦi)
      (hpos.isOrientationPreserving.comp hΦp (hpos.2.1.mdifferentiable (by simp))
        (hΦs.contMDiff.mdifferentiable (by simp)))
  have hbv : bottom (Layer.ofWord v) = 1 := by rw [bottom_ofWord, hv.1, inv_one]
  have hnil : IsSigned ([] : List (Layer (m + 4))) := fun l hl' => absurd hl' List.not_mem_nil
  have hwv : widen le_rfl v = Layer.ofWord v := by simp [widen]
  have s₁ : IsStrands (Layer.strands ([] ++ widen le_rfl v ++ [])) :=
    isStrands_strands _ (by simp [hwv, hbv]) (show IsSigned _ by simpa [hwv] using isSigned_ofWord v)
  have s₀ : IsStrands (Layer.strands (([] : List (Layer (m + 4))) ++ [])) :=
    isStrands_strands _ (by simp [Layer.bottom]) (show IsSigned _ by simp [hnil])
  have hblock := h'.isMoveEquivalent_block hpos' le_rfl hv.1 (fun g g' => hv.2 v rfl g g') hnil hnil
    (by simp [Layer.bottom]) s₁ s₀
  have e₁ := hL' _ (isSigned_ofWord v) hbv
  have e₀ := hL' [] hnil (by simp [Layer.bottom])
  rw [List.append_nil] at e₀
  rw [← e₁, ← e₀]
  have c₁ : h'.relinkClass (Layer.strands (Layer.ofWord v)) = (h'.relinkLink s₁).type := by
    rw [← h'.relinkClass_eq s₁]; simp [hwv]
  have c₀ : h'.relinkClass (Layer.strands ([] : List (Layer (m + 4)))) =
      (h'.relinkLink s₀).type := by
    rw [← h'.relinkClass_eq s₀]; simp
  rw [c₁, c₀]
  exact Quot.sound hblock

end BraidWord.Finger

end Canon
