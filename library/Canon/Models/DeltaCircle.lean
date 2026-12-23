import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.Instances.AddCircle.Real

open Set Topology

namespace DeltaCircle

/-- The circle is the additive circle of period one. -/
local instance factZeroLtOne : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

/-- The point of `Δ¹` with barycentric coordinates `(1 - s, s)`. -/
noncomputable def pt (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) : stdSimplex ℝ (Fin 2) :=
  ⟨![1 - s, s], fun i ↦ by fin_cases i <;> simp [h0, h1], by simp [Fin.sum_univ_two]⟩

/-- The second coordinate of `pt s` is `s`. -/
theorem pt_one (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) : pt s h0 h1 1 = s := rfl

/-- The first coordinate of `pt s` is `1 - s`. -/
theorem pt_zero (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) : pt s h0 h1 0 = 1 - s := rfl

/-- A point of `Δ¹` is determined by its second coordinate. -/
theorem eq_of_one_eq {t s : stdSimplex ℝ (Fin 2)} (h : t 1 = s 1) : t = s := by
  have ht := stdSimplex.add_eq_one t
  have hs := stdSimplex.add_eq_one s
  refine stdSimplex.ext (funext fun i ↦ ?_)
  fin_cases i
  · change t 0 = s 0
    linarith
  · exact h

/-- The point `Δ⁰` lies in its own open simplex: its one coordinate is `1`. -/
theorem pos_zero (t : stdSimplex ℝ (Fin (0 + 1))) : ∀ i, 0 < t i := fun i ↦ by
  have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
  have h := stdSimplex.sum_eq_one t
  rw [Fintype.sum_subsingleton _ i] at h
  rw [h]
  exact one_pos

/-- Maps out of `Δ⁰` are constant. -/
theorem subsingleton_zero : Subsingleton (stdSimplex ℝ (Fin (0 + 1))) :=
  inferInstanceAs (Subsingleton (stdSimplex ℝ (Fin 1)))

/-- The open `1`-simplex: both coordinates positive, i.e. `0 < t₁ < 1`. -/
theorem pos_one_iff (t : stdSimplex ℝ (Fin (1 + 1))) :
    (∀ i, 0 < t i) ↔ 0 < t 1 ∧ t 1 < 1 := by
  have h := stdSimplex.add_eq_one (S := ℝ) t
  constructor
  · intro ht
    have := ht 0
    exact ⟨ht 1, by linarith⟩
  · rintro ⟨h1, h2⟩ i
    fin_cases i
    · change 0 < t 0
      linarith
    · exact h1

/-- The continuous map `t ↦ (a + b t₁) mod 1` from `Δ¹` to the circle. -/
noncomputable def arc (a b : ℝ) : C(stdSimplex ℝ (Fin (1 + 1)), AddCircle (1 : ℝ)) :=
  ⟨fun t ↦ ((a + b * t 1 : ℝ) : AddCircle (1 : ℝ)),
    (AddCircle.continuous_mk' 1).comp (continuous_const.add (continuous_const.mul
      ((continuous_apply 1).comp continuous_subtype_val)))⟩

/-- The value of `arc a b` at `t` is the class of `a + b t₁`. -/
theorem arc_apply (a b : ℝ) (t : stdSimplex ℝ (Fin (1 + 1))) :
    arc a b t = ((a + b * t 1 : ℝ) : AddCircle (1 : ℝ)) := rfl

/-- Two reals in `[0, 1)` with the same class modulo `1` are equal. -/
theorem coe_inj {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hy0 : 0 ≤ y) (hy1 : y < 1)
    (h : (x : AddCircle (1 : ℝ)) = y) : x = y :=
  (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) ⟨hx0, by linarith⟩ ⟨hy0, by linarith⟩).1 h

/-- Every point of the circle is the class of a real in `[0, 1)`. -/
theorem exists_coe (x : AddCircle (1 : ℝ)) : ∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧ (b : AddCircle (1 : ℝ)) = x :=
  let ⟨b, hb, e⟩ := AddCircle.eq_coe_Ico x
  ⟨b, hb.1, hb.2, e⟩

/-- A space covered by the images of finitely many maps out of compact spaces into it, when it is
Hausdorff, carries their weak topology. -/
theorem isOpen_of_cover {ι : Type} [Finite ι] {K : ι → Type} [∀ i, TopologicalSpace (K i)]
    [∀ i, CompactSpace (K i)] {Y : Type} [TopologicalSpace Y] [T2Space Y] (f : ∀ i, C(K i, Y))
    (hcov : ∀ y, ∃ i k, f i k = y) (A : Set Y) (h : ∀ i, IsOpen (f i ⁻¹' A)) : IsOpen A := by
  have hA : Aᶜ = ⋃ i, f i '' (f i ⁻¹' Aᶜ) := by
    ext y
    simp only [mem_iUnion, mem_image, mem_preimage]
    constructor
    · intro hy
      obtain ⟨i, k, rfl⟩ := hcov y
      exact ⟨i, k, hy, rfl⟩
    · rintro ⟨i, k, hk, rfl⟩
      exact hk
  rw [← isClosed_compl_iff, hA]
  exact isClosed_iUnion_of_finite fun i ↦
    (((h i).isClosed_compl.isCompact).image (f i).continuous).isClosed

/-- The simplices of `circleOne`: one vertex, one edge. -/
def circleOneSimplex : ℕ → Type
  | 0 => Unit
  | 1 => Unit
  | _ + 2 => Empty

/-- The characteristic maps of `circleOne`: the vertex `0` and the edge `t ↦ t₁ mod 1`. -/
noncomputable def circleOneCharMap :
    ∀ n, circleOneSimplex n → C(stdSimplex ℝ (Fin (n + 1)), AddCircle (1 : ℝ))
  | 0, _ => ContinuousMap.const _ 0
  | 1, _ => arc 0 1
  | _ + 2, α => Empty.elim α

/-- The open image of the vertex is the point `0`. -/
theorem circleOne_mem_zero (x : AddCircle (1 : ℝ)) :
    x ∈ circleOneCharMap 0 () '' {t | ∀ i, 0 < t i} ↔ x = 0 := by
  constructor
  · rintro ⟨t, -, rfl⟩; rfl
  · rintro rfl
    exact ⟨stdSimplex.vertex 0, pos_zero _, rfl⟩

/-- The open image of the edge is the set of classes of `0 < s < 1`. -/
theorem circleOne_mem_one (x : AddCircle (1 : ℝ)) :
    x ∈ circleOneCharMap 1 () '' {t | ∀ i, 0 < t i} ↔
      ∃ s : ℝ, 0 < s ∧ s < 1 ∧ (s : AddCircle (1 : ℝ)) = x := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨h1, h2⟩ := (pos_one_iff t).1 ht
    exact ⟨t 1, h1, h2, by simp [circleOneCharMap, arc_apply]⟩
  · rintro ⟨s, h1, h2, rfl⟩
    refine ⟨pt s h1.le h2.le, (pos_one_iff _).2 ⟨h1, h2⟩, ?_⟩
    simp [circleOneCharMap, arc_apply, pt_one]

/-- Field (i), first half, for `circleOne`. -/
theorem circleOne_injOn (n : ℕ) (α : circleOneSimplex n) :
    InjOn (circleOneCharMap n α) {t | ∀ i, 0 < t i} := by
  rcases n with _ | _ | n
  · exact fun a _ b _ _ ↦ subsingleton_zero.elim a b
  · intro a ha b hb h
    obtain ⟨ha1, ha2⟩ := (pos_one_iff a).1 ha
    obtain ⟨hb1, hb2⟩ := (pos_one_iff b).1 hb
    refine eq_of_one_eq (coe_inj ha1.le ha2 hb1.le hb2 ?_)
    simpa [circleOneCharMap, arc_apply] using h
  · exact (α : Empty).elim

/-- Field (i), second half, for `circleOne`: every point lies in exactly one open cell. -/
theorem circleOne_existsUnique (x : AddCircle (1 : ℝ)) :
    ∃! p : Σ n, circleOneSimplex n, x ∈ circleOneCharMap p.1 p.2 '' {t | ∀ i, 0 < t i} := by
  obtain ⟨b, hb0, hb1, rfl⟩ := exists_coe x
  rcases hb0.eq_or_lt with rfl | hb
  · refine ⟨⟨0, ()⟩, (circleOne_mem_zero _).2 (by simp), ?_⟩
    rintro ⟨_ | _ | n, q⟩ hq
    · rfl
    · obtain ⟨s, h1, h2, e⟩ := (circleOne_mem_one _).1 hq
      have := coe_inj h1.le h2 le_rfl one_pos e
      linarith
    · exact (q : Empty).elim
  · refine ⟨⟨1, ()⟩, (circleOne_mem_one _).2 ⟨b, hb, hb1, rfl⟩, ?_⟩
    rintro ⟨_ | _ | n, q⟩ hq
    · have e := (circleOne_mem_zero _).1 hq
      have := coe_inj hb0 hb1 le_rfl one_pos (by simpa using e)
      linarith
    · rfl
    · exact (q : Empty).elim

/-- Field (ii) for `circleOne`: both ends of the edge are the vertex. -/
theorem circleOne_face (n : ℕ) (α : circleOneSimplex (n + 1)) (i : Fin (n + 2)) :
    ∃ β : circleOneSimplex n, ∀ t, circleOneCharMap (n + 1) α
      (stdSimplex.map (Fin.succAbove i) t) = circleOneCharMap n β t := by
  rcases n with _ | n
  · refine ⟨(), fun t ↦ ?_⟩
    rw [subsingleton_zero.elim t (stdSimplex.vertex 0), stdSimplex.map_vertex]
    change ((0 + 1 * (stdSimplex.vertex (S := ℝ) (i.succAbove 0) : Fin 2 → ℝ) 1 : ℝ) :
      AddCircle (1 : ℝ)) = 0
    fin_cases i
    · simp
    · simp
  · exact (α : Empty).elim

/-- Field (iii) for `circleOne`: the circle has the weak topology of its cells. -/
theorem circleOne_isOpen_iff (A : Set (AddCircle (1 : ℝ))) :
    IsOpen A ↔ ∀ n (α : circleOneSimplex n), IsOpen (circleOneCharMap n α ⁻¹' A) := by
  refine ⟨fun hA n α ↦ hA.preimage (circleOneCharMap n α).continuous, fun h ↦ ?_⟩
  refine isOpen_of_cover (ι := Unit) (fun _ ↦ circleOneCharMap 1 ()) (fun y ↦ ?_) A
    (fun _ ↦ h 1 ())
  obtain ⟨b, hb0, hb1, rfl⟩ := exists_coe y
  exact ⟨(), pt b hb0 hb1.le, by simp [circleOneCharMap, arc_apply, pt_one]⟩

/-- The edge of `circleOne` is a loop: it starts and ends at the vertex. -/
theorem circleOne_edge_vertex (k : Fin 2) :
    circleOneCharMap 1 () (stdSimplex.vertex k) = 0 := by
  change ((0 + 1 * (stdSimplex.vertex (S := ℝ) k : Fin 2 → ℝ) 1 : ℝ) : AddCircle (1 : ℝ)) = 0
  fin_cases k
  · simp
  · simp

/-- The edge map of `circleOne` is not injective: its two ends meet. -/
theorem circleOne_edge_not_injective : ¬ Function.Injective (circleOneCharMap 1 ()) := fun h ↦
  absurd (stdSimplex.vertex_injective (h ((circleOne_edge_vertex 0).trans
    (circleOne_edge_vertex 1).symm))) (by decide)

/-- The simplices of `circleTwo`: two vertices, two edges. -/
def circleTwoSimplex : ℕ → Type
  | 0 => Fin 2
  | 1 => Fin 2
  | _ + 2 => Empty

/-- The characteristic maps of `circleTwo`: the vertices `k / 2` and the edges
`t ↦ k / 2 + t₁ / 2`, for `k = 0, 1`. -/
noncomputable def circleTwoCharMap :
    ∀ n, circleTwoSimplex n → C(stdSimplex ℝ (Fin (n + 1)), AddCircle (1 : ℝ))
  | 0, k => ContinuousMap.const _ ((((show Fin 2 from k) : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ))
  | 1, k => arc (((show Fin 2 from k) : ℝ) / 2) (1 / 2)
  | _ + 2, α => Empty.elim α

/-- The open image of the vertex `k` is the point `k / 2`. -/
theorem circleTwo_mem_zero (x : AddCircle (1 : ℝ)) (k : Fin 2) :
    x ∈ circleTwoCharMap 0 k '' {t | ∀ i, 0 < t i} ↔
      x = (((k : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ)) := by
  constructor
  · rintro ⟨t, -, rfl⟩; rfl
  · rintro rfl
    exact ⟨stdSimplex.vertex 0, pos_zero _, rfl⟩

/-- The open image of the edge `k` is the set of classes of `k / 2 < c < k / 2 + 1 / 2`. -/
theorem circleTwo_mem_one (x : AddCircle (1 : ℝ)) (k : Fin 2) :
    x ∈ circleTwoCharMap 1 k '' {t | ∀ i, 0 < t i} ↔
      ∃ s : ℝ, 0 < s ∧ s < 1 ∧ (((k : ℝ) / 2 + 1 / 2 * s : ℝ) : AddCircle (1 : ℝ)) = x := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨h1, h2⟩ := (pos_one_iff t).1 ht
    exact ⟨t 1, h1, h2, rfl⟩
  · rintro ⟨s, h1, h2, rfl⟩
    exact ⟨pt s h1.le h2.le, (pos_one_iff _).2 ⟨h1, h2⟩, rfl⟩

/-- Each edge of `circleTwo` is injective on all of `Δ¹`. -/
theorem circleTwo_injective (k : Fin 2) : Function.Injective (circleTwoCharMap 1 k) := by
  intro a b h
  have ha0 := stdSimplex.zero_le a 1
  have ha1 := stdSimplex.le_one a 1
  have hb0 := stdSimplex.zero_le b 1
  have hb1 := stdSimplex.le_one b 1
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
  have hk1 : (k : ℝ) ≤ 1 := by
    have := k.isLt
    exact_mod_cast Nat.lt_succ_iff.1 this
  have e := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := (k : ℝ) / 2)
    (x := (k : ℝ) / 2 + 1 / 2 * a 1) (y := (k : ℝ) / 2 + 1 / 2 * b 1)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩).1 h
  exact eq_of_one_eq (by linarith)

/-- Field (i), first half, for `circleTwo`. -/
theorem circleTwo_injOn (n : ℕ) (α : circleTwoSimplex n) :
    InjOn (circleTwoCharMap n α) {t | ∀ i, 0 < t i} := by
  rcases n with _ | _ | n
  · exact fun a _ b _ _ ↦ subsingleton_zero.elim a b
  · exact (circleTwo_injective α).injOn
  · exact (α : Empty).elim

/-- The characteristic maps of `circleTwo` are embeddings. -/
theorem circleTwo_isEmbedding (n : ℕ) (α : circleTwoSimplex n) :
    IsEmbedding (circleTwoCharMap n α) := by
  rcases n with _ | _ | n
  · have := subsingleton_zero
    exact IsEmbedding.of_subsingleton _
  · exact ((circleTwoCharMap 1 α).continuous.isClosedEmbedding
      (circleTwo_injective α)).isEmbedding
  · exact (α : Empty).elim

/-- The open cells of `circleTwo` through the class of `b ∈ [0, 1)`: the vertex `k` iff
`b = k / 2`. -/
theorem circleTwo_coe_mem_zero {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) (k : Fin 2) :
    (b : AddCircle (1 : ℝ)) ∈ circleTwoCharMap 0 k '' {t | ∀ i, 0 < t i} ↔ b = (k : ℝ) / 2 := by
  rw [circleTwo_mem_zero]
  have hk : 0 ≤ (k : ℝ) / 2 ∧ (k : ℝ) / 2 < 1 := by fin_cases k <;> norm_num
  exact ⟨coe_inj hb0 hb1 hk.1 hk.2, fun h ↦ by rw [h]⟩

/-- The open cells of `circleTwo` through the class of `b ∈ [0, 1)`: the edge `k` iff
`k / 2 < b < k / 2 + 1 / 2`. -/
theorem circleTwo_coe_mem_one {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) (k : Fin 2) :
    (b : AddCircle (1 : ℝ)) ∈ circleTwoCharMap 1 k '' {t | ∀ i, 0 < t i} ↔
      (k : ℝ) / 2 < b ∧ b < (k : ℝ) / 2 + 1 / 2 := by
  rw [circleTwo_mem_one]
  have hk : 0 ≤ (k : ℝ) / 2 ∧ (k : ℝ) / 2 ≤ 1 / 2 := by fin_cases k <;> norm_num
  constructor
  · rintro ⟨s, h1, h2, e⟩
    have := coe_inj (by linarith) (by linarith) hb0 hb1 e
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    exact ⟨2 * (b - (k : ℝ) / 2), by linarith, by linarith, by congr 1; ring⟩

/-- Field (i), second half, for `circleTwo`: every point lies in exactly one open cell. -/
theorem circleTwo_existsUnique (x : AddCircle (1 : ℝ)) :
    ∃! p : Σ n, circleTwoSimplex n, x ∈ circleTwoCharMap p.1 p.2 '' {t | ∀ i, 0 < t i} := by
  obtain ⟨b, hb0, hb1, rfl⟩ := exists_coe x
  have key0 := circleTwo_coe_mem_zero hb0 hb1
  have key1 := circleTwo_coe_mem_one hb0 hb1
  have uniq : ∀ p : Σ n, circleTwoSimplex n,
      (b : AddCircle (1 : ℝ)) ∈ circleTwoCharMap p.1 p.2 '' {t | ∀ i, 0 < t i} →
      ∀ q : Σ n, circleTwoSimplex n,
      (b : AddCircle (1 : ℝ)) ∈ circleTwoCharMap q.1 q.2 '' {t | ∀ i, 0 < t i} → q = p := by
    rintro ⟨_ | _ | n, p⟩ hp ⟨_ | _ | m, q⟩ hq
    all_goals first
      | exact (p : Empty).elim
      | exact (q : Empty).elim
      | skip
    all_goals change Fin 2 at p q
    · have h1 := (key0 p).1 hp
      have h2 := (key0 q).1 hq
      fin_cases p <;> fin_cases q <;> first | rfl | (exfalso; norm_num at h1 h2; linarith)
    · have h1 := (key0 p).1 hp
      have h2 := (key1 q).1 hq
      exfalso
      fin_cases p <;> fin_cases q <;> norm_num at h1 h2 <;> linarith
    · have h1 := (key1 p).1 hp
      have h2 := (key0 q).1 hq
      exfalso
      fin_cases p <;> fin_cases q <;> norm_num at h1 h2 <;> linarith
    · have h1 := (key1 p).1 hp
      have h2 := (key1 q).1 hq
      fin_cases p <;> fin_cases q <;> first | rfl | (exfalso; norm_num at h1 h2; linarith)
  rcases hb0.eq_or_lt with rfl | h0
  · exact ⟨⟨0, (0 : Fin 2)⟩, (key0 0).2 (by norm_num), fun q hq ↦ uniq _
      ((key0 0).2 (by norm_num)) q hq⟩
  rcases lt_trichotomy b (1 / 2) with h | rfl | h
  · have hm := (key1 0).2 (by norm_num; exact ⟨h0, h⟩)
    exact ⟨⟨1, (0 : Fin 2)⟩, hm, fun q hq ↦ uniq ⟨1, (0 : Fin 2)⟩ hm q hq⟩
  · have hm := (key0 1).2 (by norm_num)
    exact ⟨⟨0, (1 : Fin 2)⟩, hm, fun q hq ↦ uniq ⟨0, (1 : Fin 2)⟩ hm q hq⟩
  · have hm := (key1 1).2 (by norm_num; exact ⟨h, hb1⟩)
    exact ⟨⟨1, (1 : Fin 2)⟩, hm, fun q hq ↦ uniq ⟨1, (1 : Fin 2)⟩ hm q hq⟩

/-- The vertices of the edge `k` of `circleTwo`: it runs from `k / 2` to `k / 2 + 1 / 2`. -/
theorem circleTwo_edge_vertex (k j : Fin 2) :
    circleTwoCharMap 1 k (stdSimplex.vertex j) =
      ((((k : ℝ) / 2 + 1 / 2 * (j : ℝ)) : ℝ) : AddCircle (1 : ℝ)) := by
  change ((((k : ℝ) / 2 + 1 / 2 * (stdSimplex.vertex (S := ℝ) j : Fin 2 → ℝ) 1) : ℝ) :
    AddCircle (1 : ℝ)) = _
  fin_cases j <;> simp

/-- Field (ii) for `circleTwo`: the ends of each edge are the two vertices. -/
theorem circleTwo_face (n : ℕ) (α : circleTwoSimplex (n + 1)) (i : Fin (n + 2)) :
    ∃ β : circleTwoSimplex n, ∀ t, circleTwoCharMap (n + 1) α
      (stdSimplex.map (Fin.succAbove i) t) = circleTwoCharMap n β t := by
  rcases n with _ | n
  · change Fin 2 at α
    refine ⟨(α + i.succAbove 0 : Fin 2), fun t ↦ ?_⟩
    rw [subsingleton_zero.elim t (stdSimplex.vertex 0), stdSimplex.map_vertex,
      circleTwo_edge_vertex]
    change _ = ((((α + i.succAbove 0 : Fin 2) : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ))
    fin_cases α <;> fin_cases i <;> norm_num
  · exact (α : Empty).elim

/-- Field (iii) for `circleTwo`: the circle has the weak topology of its cells. -/
theorem circleTwo_isOpen_iff (A : Set (AddCircle (1 : ℝ))) :
    IsOpen A ↔ ∀ n (α : circleTwoSimplex n), IsOpen (circleTwoCharMap n α ⁻¹' A) := by
  refine ⟨fun hA n α ↦ hA.preimage (circleTwoCharMap n α).continuous, fun h ↦ ?_⟩
  refine isOpen_of_cover (ι := Fin 2) (fun k ↦ circleTwoCharMap 1 k) (fun y ↦ ?_) A
    (fun k ↦ h 1 k)
  obtain ⟨b, hb0, hb1, rfl⟩ := exists_coe y
  rcases le_or_gt b (1 / 2) with h | h
  · refine ⟨(0 : Fin 2), pt (2 * b) (by linarith) (by linarith), ?_⟩
    change (((((0 : Fin 2) : ℕ) : ℝ) / 2 + 1 / 2 * (2 * b) : ℝ) : AddCircle (1 : ℝ)) = b
    congr 1
    simp only [Fin.val_zero, Nat.cast_zero]
    ring
  · refine ⟨(1 : Fin 2), pt (2 * b - 1) (by linarith) (by linarith), ?_⟩
    change (((((1 : Fin 2) : ℕ) : ℝ) / 2 + 1 / 2 * (2 * b - 1) : ℝ) : AddCircle (1 : ℝ)) = b
    congr 1
    simp only [Fin.val_one, Nat.cast_one]
    ring

/-- The two edges of `circleTwo` have the same pair of endpoints `{0, 1/2}` but are different maps:
the lower one passes through `1/4`, the upper one does not. -/
theorem circleTwo_edges_ne :
    circleTwoCharMap 1 (0 : Fin 2) ≠ circleTwoCharMap 1 (1 : Fin 2) := by
  intro h
  have e := DFunLike.congr_fun h (pt (1 / 2) (by norm_num) (by norm_num))
  change (((((0 : Fin 2) : ℕ) : ℝ) / 2 + 1 / 2 * (1 / 2) : ℝ) : AddCircle (1 : ℝ)) =
    (((((1 : Fin 2) : ℕ) : ℝ) / 2 + 1 / 2 * (1 / 2) : ℝ) : AddCircle (1 : ℝ)) at e
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one] at e
  have := coe_inj (by norm_num) (by norm_num) (by norm_num) (by norm_num) e
  norm_num at this

/-- The lower edge of `circleTwo` runs from `0` to `1/2`, the upper one from `1/2` to `1 = 0`:
the two edges have the same set of vertices `{0, 1/2}`. -/
theorem circleTwo_range_vertex_eq :
    (range fun k : Fin 2 ↦ circleTwoCharMap 1 (0 : Fin 2) (stdSimplex.vertex k)) =
      range fun k : Fin 2 ↦ circleTwoCharMap 1 (1 : Fin 2) (stdSimplex.vertex k) := by
  have e : ∀ k j : Fin 2, circleTwoCharMap 1 k (stdSimplex.vertex j) =
      (((((k : ℕ) : ℝ) / 2 + 1 / 2 * ((j : ℕ) : ℝ)) : ℝ) : AddCircle (1 : ℝ)) :=
    circleTwo_edge_vertex
  have h1 : ((1 : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) := by
    rw [AddCircle.coe_period]; rfl
  ext x
  simp only [mem_range, Fin.exists_fin_two, e, Fin.val_zero, Fin.val_one, Nat.cast_zero,
    Nat.cast_one]
  norm_num
  rw [h1]
  push_cast
  tauto

/-- The circle is not discrete: it is connected and has more than one point. -/
theorem not_discreteTopology : ¬ DiscreteTopology (AddCircle (1 : ℝ)) := fun _ ↦ by
  have h : ((0 : ℝ) : AddCircle (1 : ℝ)) = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) :=
    PreconnectedSpace.constant inferInstance continuous_id
  have := coe_inj le_rfl one_pos (by norm_num) (by norm_num) h
  norm_num at this

end DeltaCircle
