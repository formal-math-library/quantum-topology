/-
Pieces of itineraries which return to the side they come from.
-/
import Canon.Lemmas.MarkedSurface.ArcCurve.Itinerary
import Canon.Lemmas.MarkedSurface.ArcCurve.Push

/-!
# Returning pieces

A piece of an itinerary returns when both its ends lie on one closed side.  Two loops end the
reduction of itineraries: a loop inside one closed face, and the monogon of two returning pieces
about the common end of two glued sides.

## Main definitions and results

* `MarkedSurface.Itinerary.Returns`, `MarkedSurface.Itinerary.width`.
* `MarkedSurface.IsFaceLoop`, `MarkedSurface.Itinerary.IsMonogon`.
* `MarkedSurface.Itinerary.exists_splice`: consecutive pieces replaced by one.
* `MarkedSurface.Itinerary.notMem_ends_of_minimal`: no end lies under the narrowest returning
  piece.
-/

open Set Metric Topology Surface Surface.TriangleDisc

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S} {F E : Type*}
  {T : Surface.IdealTriangulation {x : S // x ∉ M} F E}

variable (T) in
/-- A loop at a corner which runs inside one open face. -/
def IsFaceLoop (C : Set S) : Prop :=
  ∃ (g : F) (J : Set ℂ) (i : Fin 3), Jordan.IsJordanCurve J ∧
    J ⊆ ball (0 : ℂ) 1 ∪ {corner i} ∧ corner i ∈ J ∧ C = discMap T g '' J

namespace Itinerary

variable (P : Itinerary T)

/-- Both ends of the piece lie on one closed side. -/
def Returns (j : ℕ) : Prop :=
  ∃ k : Fin 3, P.start j ∈ sideArc k '' Icc (0 : ℝ) 1 ∧ P.finish j ∈ sideArc k '' Icc (0 : ℝ) 1

/-- The distance of the coordinates of the two ends of a piece. -/
noncomputable def width (j : ℕ) : ℝ :=
  ∑ i, |coord (P.start j) i - coord (P.finish j) i|

/-- Two pieces, each returning to a corner, about the common end of two glued sides. -/
def IsMonogon : Prop :=
  P.n = 1 ∧ ∃ (k l : Fin 3) (t : ℝ), 0 < t ∧ t < 1 ∧ (P.face 0, k) ≠ (P.face 1, l) ∧
    T.side (P.face 0) k = T.side (P.face 1) l ∧ P.finish 0 = sideArc k t ∧
    P.start 1 = sideArc l (1 - t) ∧
    (P.start 0 = corner k ∧ P.finish 1 = corner (l + 1) ∨
      P.start 0 = corner (k + 1) ∧ P.finish 1 = corner l)

/-- The width of a piece between two points of one side. -/
theorem width_eq {j : ℕ} {k : Fin 3} {u v : ℝ} (hs : P.start j = sideArc k u)
    (he : P.finish j = sideArc k v) : P.width j = 2 * |u - v| := by
  simp only [width, hs, he, coord_sideArc]
  fin_cases k <;> simp [sideAt, Fin.sum_univ_three, abs_sub_comm v u] <;> ring

/-- The reversed pieces have the same widths. -/
theorem width_reverse (j : ℕ) : P.reverse.width j = P.width (P.n - j) :=
  Finset.sum_congr rfl fun _ _ => abs_sub_comm _ _

/-- The reversed pieces return alike. -/
theorem returns_reverse_iff (j : ℕ) : P.reverse.Returns j ↔ P.Returns (P.n - j) :=
  exists_congr fun _ => and_comm

/-- An end of a piece which is no corner is no end of another piece in the same face. -/
theorem eq_of_mem_ends {i j : ℕ} (hi : i ≤ P.n) (hj : j ≤ P.n) (hf : P.face i = P.face j) {x : ℂ}
    (hx : x ∈ ({P.start i, P.finish i} : Set ℂ)) (hx' : x ∈ ({P.start j, P.finish j} : Set ℂ))
    (hc : x ∉ range corner) : i = j := by
  have hs : ∀ m, P.start m = x → m ≠ 0 := by
    rintro m rfl rfl
    exact hc P.start_mem
  have he : ∀ m ≤ P.n, P.finish m = x → m < P.n := fun m hm h =>
    lt_of_le_of_ne hm fun e => hc (h ▸ e ▸ P.finish_mem)
  rcases hx with h | h <;> rcases hx' with h' | h'
  · exact P.eq_of_start_eq (hs i h.symm) hi hj hf (h.symm.trans h')
  · exact absurd (h'.symm.trans h) (P.finish_ne_start (he j hj h'.symm) hi hf.symm)
  · exact absurd (h.symm.trans h') (P.finish_ne_start (he i hi h.symm) hj hf)
  · exact P.eq_of_finish_eq (he i hi h.symm) hj hf (h.symm.trans h')

/-- A first end on an open side follows a last end at the glued point. -/
theorem exists_pred_of_start_eq {j : ℕ} (hj : j ≤ P.n) {f : F} {k l : Fin 3} {s : ℝ} (h0 : 0 < s)
    (h1 : s < 1) (hs : P.start j = sideArc l s) (hne : (f, k) ≠ (P.face j, l))
    (hside : T.side f k = T.side (P.face j) l) :
    ∃ i, i + 1 = j ∧ P.face i = f ∧ P.finish i = sideArc k (1 - s) := by
  have hj0 : j ≠ 0 := by
    rintro rfl
    exact sideArc_notMem_range_corner l h0 h1 (hs ▸ P.start_mem)
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  obtain ⟨k₁, l₁, t, -, -, hne₁, hside₁, hk₁, hl₁⟩ := P.exists_link i hj
  obtain ⟨rfl, rfl⟩ := sideArc_eq_sideArc h0 h1 (hs.symm.trans hl₁)
  rcases T.side_le_two (P.face (i + 1), l) (P.face i, k₁) (f, k) hside₁.symm
    (hside₁.trans hside.symm) with h | h | h
  · exact absurd h.symm hne₁
  · obtain ⟨hf, hk⟩ := Prod.mk.inj h
    exact ⟨i, rfl, hf, by rw [hk₁, hk, sub_sub_cancel]⟩
  · exact absurd h.symm hne

/-- A last end on an open side precedes a first end at the glued point. -/
theorem exists_succ_of_finish_eq {j : ℕ} (hj : j ≤ P.n) {f : F} {k l : Fin 3} {s : ℝ} (h0 : 0 < s)
    (h1 : s < 1) (hs : P.finish j = sideArc l s) (hne : (f, k) ≠ (P.face j, l))
    (hside : T.side f k = T.side (P.face j) l) :
    j < P.n ∧ P.face (j + 1) = f ∧ P.start (j + 1) = sideArc k (1 - s) := by
  have hjn : j < P.n := lt_of_le_of_ne hj fun e =>
    sideArc_notMem_range_corner l h0 h1 (hs ▸ e ▸ P.finish_mem)
  obtain ⟨k₁, l₁, t, -, -, hne₁, hside₁, hk₁, hl₁⟩ := P.exists_link j hjn
  obtain ⟨rfl, rfl⟩ := sideArc_eq_sideArc h0 h1 (hs.symm.trans hk₁)
  rcases T.side_le_two (P.face j, l) (P.face (j + 1), l₁) (f, k) hside₁
    (hside₁.symm.trans hside.symm) with h | h | h
  · exact absurd h hne₁
  · obtain ⟨hf, hk⟩ := Prod.mk.inj h
    exact ⟨hjn, hf, by rw [hl₁, hk]⟩
  · exact absurd h.symm hne

/-- The pieces outside a range of indices. -/
noncomputable def outside (i₀ i₁ : ℕ) : Set S :=
  ⋃ j ∈ {j | j ≤ P.n ∧ (j < i₀ ∨ i₁ < j)}, discMap T (P.face j) '' P.arc j

/-- **Replacing consecutive pieces by one.** -/
theorem exists_splice {i₀ i₁ : ℕ} (h : i₀ < i₁) (hi₁ : i₁ ≤ P.n) {s : ℂ} {A : Set ℂ}
    (hs : i₀ = 0 ∧ s ∈ range corner ∨ s = P.start i₀ ∧ P.face i₀ = P.face i₁)
    (hA : Jordan.IsArc A s (P.finish i₁)) (hAb : A ⊆ ball (0 : ℂ) 1 ∪ {s, P.finish i₁})
    (hAd : ∀ j ≤ P.n, (j < i₀ ∨ i₁ < j) → P.face j = P.face i₁ →
      A ∩ P.arc j ⊆ sphere (0 : ℂ) 1) :
    ∃ Q : Itinerary T, Q.n < P.n ∧
      Q.carrier = P.outside i₀ i₁ ∪ discMap T (P.face i₁) '' A := by
  obtain ⟨d, rfl⟩ : ∃ d, i₁ = i₀ + d := ⟨i₁ - i₀, by omega⟩
  let σ : ℕ → ℕ := fun j => if j < i₀ then j else j + d
  have hσ0 : σ i₀ = i₀ + d := if_neg (lt_irrefl _)
  have hσn : ∀ j ≤ P.n - d, σ j ≤ P.n := fun j hj => by
    simp only [σ]
    split_ifs <;> omega
  have hσo : ∀ j, j ≠ i₀ → σ j < i₀ ∨ i₀ + d < σ j := fun j hj => by
    simp only [σ]
    split_ifs <;> omega
  have hσi : ∀ i j, σ i = σ j → i = j := fun i j hij => by
    simp only [σ] at hij
    split_ifs at hij <;> omega
  refine ⟨{
    n := P.n - d
    face := fun j => P.face (σ j)
    start := fun j => if j = i₀ then s else P.start (σ j)
    finish := fun j => P.finish (σ j)
    arc := fun j => if j = i₀ then A else P.arc (σ j)
    isArc := fun j hj => by
      split_ifs with he
      · rw [he, hσ0]
        exact hA
      · exact P.isArc _ (hσn j hj)
    subset_disc := fun j hj => by
      split_ifs with he
      · rw [he, hσ0]
        exact hAb
      · exact P.subset_disc _ (hσn j hj)
    start_mem := by
      split_ifs with he
      · rcases hs with ⟨-, hc⟩ | ⟨rfl, -⟩
        · exact hc
        · exact he ▸ P.start_mem
      · simp only [σ, if_pos (Nat.pos_of_ne_zero (Ne.symm he))]
        exact P.start_mem
    finish_mem := by
      have e : σ (P.n - d) = P.n := by
        simp only [σ]
        split_ifs <;> omega
      rw [e]
      exact P.finish_mem
    exists_link := fun j hj => by
      have hjn : σ j < P.n := by
        simp only [σ]
        split_ifs <;> omega
      by_cases he : j + 1 = i₀
      · rcases hs with ⟨h0, -⟩ | ⟨rfl, hf⟩
        · omega
        · have e : σ j = j := by
            simp only [σ]
            split_ifs <;> omega
          obtain ⟨k, l, t, h0, h1, hne, hside, hk, hl⟩ := P.exists_link j (e ▸ hjn)
          rw [he] at hne hside hl
          exact ⟨k, l, t, h0, h1, by rwa [e, he, hσ0, ← hf], by rwa [e, he, hσ0, ← hf],
            by rwa [e], by rwa [if_pos he]⟩
      · have e : σ (j + 1) = σ j + 1 := by
          simp only [σ]
          split_ifs <;> omega
        rw [if_neg he, e]
        exact P.exists_link (σ j) hjn
    inter_subset := fun i hi j hj hij hf => by
      split_ifs with h1 h2 h2
      · exact absurd (h1.trans h2.symm) hij
      · refine hAd _ (hσn j hj) (hσo j h2) ?_
        rw [← hf, h1, hσ0]
      · rw [inter_comm]
        refine hAd _ (hσn i hi) (hσo i h1) ?_
        rw [hf, h2, hσ0]
      · exact P.inter_subset _ (hσn i hi) _ (hσn j hj) (fun e => hij (hσi i j e)) hf
    crossing_injective := fun i hi j hj hij => by
      have hb : ∀ m < P.n - d, σ m < P.n := fun m hm => by
        simp only [σ]
        split_ifs <;> omega
      exact hσi i j (P.crossing_injective _ (hb i hi) _ (hb j hj) hij) },
    show P.n - d < P.n by omega, ?_⟩
  ext x
  simp only [carrier, outside, mem_iUnion, exists_prop, mem_union, mem_ofPred_eq]
  constructor
  · rintro ⟨j, hj, hx⟩
    by_cases he : j = i₀
    · subst he
      rw [if_pos rfl, hσ0] at hx
      exact Or.inr hx
    · rw [if_neg he] at hx
      exact Or.inl ⟨σ j, ⟨hσn j hj, hσo j he⟩, hx⟩
  · rintro (⟨m, ⟨hm, hmo⟩, hx⟩ | hx)
    · refine ⟨if m < i₀ then m else m - d, by split_ifs <;> omega, ?_⟩
      have e : σ (if m < i₀ then m else m - d) = m := by
        simp only [σ]
        split_ifs <;> omega
      rw [e, if_neg]
      · exact hx
      · split_ifs <;> omega
    · exact ⟨i₀, by omega, by rwa [if_pos rfl, hσ0]⟩

/-- A corner at a parameter of a closed side is at one of its ends. -/
theorem eq_zero_or_one_of_mem_range_corner {k : Fin 3} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hc : sideArc k t ∈ range corner) : t = 0 ∨ t = 1 := by
  by_contra hne
  push Not at hne
  exact sideArc_notMem_range_corner k (lt_of_le_of_ne ht.1 hne.1.symm)
    (lt_of_le_of_ne ht.2 hne.2) hc

/-- **No end lies under the narrowest returning piece.**  In a straight itinerary no piece of the
same face has an end strictly between the ends of a returning piece of least width. -/
theorem notMem_ends_of_minimal (hst : P.IsStraight) {i : ℕ} (hi : i ≤ P.n) {k : Fin 3} {u v : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (hs : P.start i = sideArc k u)
    (he : P.finish i = sideArc k v) (hmin : ∀ j ≤ P.n, P.Returns j → P.width i ≤ P.width j)
    {j : ℕ} (hj : j ≤ P.n) (hf : P.face j = P.face i) {t : ℝ} (ht : min u v < t)
    (ht' : t < max u v) : sideArc k t ∉ ({P.start j, P.finish j} : Set ℂ) := by
  intro hmem
  rcases eq_or_ne j i with rfl | hji
  · rw [hs, he] at hmem
    rcases hmem with h | h <;> have := sideArc_injective k h <;> subst this
    · rcases le_total t v with h | h <;> simp [h] at ht ht'
    · rcases le_total u t with h | h <;> simp [h] at ht ht'
  obtain ⟨D, rfl, hDa, hDb⟩ :=
    exists_capData k (le_min hu.1 hv.1) (ht.trans ht') (max_le hu.2 hv.2)
  have hchord : segment ℝ D.left D.right = P.arc i := by
    rw [hst i hi, hs, he, CapData.left, CapData.right, hDa, hDb]
    rcases le_total u v with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, segment_symm]
  have htpos : 0 < D.form (sideArc D.k t) := D.form_pos ⟨hDa ▸ ht, hDb ▸ ht'⟩
  -- the other end
  obtain ⟨z, hz1, hseg, hret⟩ : ∃ z, ‖z‖ = 1 ∧ P.arc j = segment ℝ (sideArc D.k t) z ∧
      ∀ w ∈ Icc D.a D.b, z = sideArc D.k w → P.width j = 2 * |t - w| ∧ P.Returns j := by
    rcases hmem with h | h
    · refine ⟨P.finish j, P.norm_finish hj, by rw [hst j hj, h], fun w hw hzw => ⟨P.width_eq h.symm
        hzw, D.k, h ▸ ⟨t, ?_, rfl⟩, hzw ▸ ⟨w, ?_, rfl⟩⟩⟩
      · exact ⟨le_trans (le_min hu.1 hv.1) ht.le, ht'.le.trans (max_le hu.2 hv.2)⟩
      · exact Icc_subset_Icc D.nonneg D.le_one hw
    · refine ⟨P.start j, P.norm_start hj, by rw [hst j hj, h, segment_symm], fun w hw hzw => ⟨by
        rw [P.width_eq hzw h.symm, abs_sub_comm], D.k, hzw ▸ ⟨w, ?_, rfl⟩, h ▸ ⟨t, ?_, rfl⟩⟩⟩
      · exact Icc_subset_Icc D.nonneg D.le_one hw
      · exact ⟨le_trans (le_min hu.1 hv.1) ht.le, ht'.le.trans (max_le hu.2 hv.2)⟩
  by_cases hza : z ∈ D.arc
  · obtain ⟨w, hw, rfl⟩ := hza
    obtain ⟨hwid, hR⟩ := hret w hw rfl
    have hle := hmin j hj hR
    rw [hwid, P.width_eq hs he] at hle
    have hlt : |t - w| < max u v - min u v := by
      rw [abs_sub_lt_iff]
      rw [hDa, hDb] at hw
      constructor <;> linarith [hw.1, hw.2]
    rw [max_sub_min_eq_abs'] at hlt
    linarith
  · have htn : ‖sideArc D.k t‖ = 1 := D.norm_of_mem_arc ⟨t, ⟨hDa ▸ ht.le, hDb ▸ ht'.le⟩, rfl⟩
    obtain ⟨q, hqn, -, hqc, hqj, -⟩ :=
      D.exists_mem_chord htn.le hz1.le htpos (D.form_neg hz1 hza)
    exact hqn.ne (mem_sphere_zero_iff_norm.1
      (P.inter_subset i hi j hj hji.symm hf.symm ⟨hchord ▸ hqc, hseg.symm ▸ hqj⟩))

end Itinerary

end MarkedSurface
