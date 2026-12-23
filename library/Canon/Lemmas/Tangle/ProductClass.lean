import Canon.Lemmas.Tangle.Straighten
import Canon.Lemmas.Tangle.ProductWords
import Canon.Lemmas.Tangle.TransversalSingle
import Canon.Lemmas.Tangle.EndInvariants

/-!
# The product of two classes of tangles

The product of two isotopy classes of tangles is defined whenever the word of signs on the bottom
line of the first is the word on the top line of the second.  This file proves the existence
part:

* `TangleB.exists_fixedEndIsotopic_isProduct`: two tangles of the same width, whose end points on
  the bottom line of the first and on the top line of the second match, with the same
  directions, can be deformed with fixed end points into tangles that have a product in the
  sense of `TangleB.IsProduct`; their arcs are made transversal to the faces, their ends are
  straightened, and the straightened tangles are glued.
* `TangleB.exists_isotopic_isProduct`: two tangles with matching words are isotopic to tangles
  that have a product; the width of the first is rescaled by an increasing diffeomorphism of the
  line that carries its end points on the bottom line to the end points of the second on its
  top line (`TangleB.exists_isIncrDiffeo_ends_match`).

Both are first proved for tangles whose arcs are not tangent to the top and bottom faces at
their end points (`TangleB.exists_fixedEndIsotopic_isProduct_of_transversal`,
`TangleB.exists_isotopic_isProduct_of_transversal`).
-/

open Set
open scoped ContDiff

namespace TangleB

variable {a₁ c₁ a₂ c₂ : ℕ}

/-- The positive multiples of two vertical vectors that point the same way are the same. -/
theorem exists_pos_smul_iff_of_vertical {w₁ w₂ : ℝ × ℝ × ℝ} (h₁ : w₁.1 = 0 ∧ w₁.2.1 = 0)
    (h₂ : w₂.1 = 0 ∧ w₂.2.1 = 0) (h : 0 < w₁.2.2 * w₂.2.2) (v : ℝ × ℝ × ℝ) :
    (∃ k : ℝ, 0 < k ∧ v = k • w₁) ↔ ∃ k : ℝ, 0 < k ∧ v = k • w₂ := by
  have key : ∀ {w₁ w₂ : ℝ × ℝ × ℝ}, w₁.1 = 0 ∧ w₁.2.1 = 0 → w₂.1 = 0 ∧ w₂.2.1 = 0 →
      0 < w₁.2.2 * w₂.2.2 → (∃ k : ℝ, 0 < k ∧ v = k • w₁) → ∃ k : ℝ, 0 < k ∧ v = k • w₂ := by
    rintro w₁ w₂ h₁ h₂ h ⟨k, hk, rfl⟩
    have hd : w₂.2.2 ≠ 0 := fun h0 => by simp [h0] at h
    have hq : 0 < w₁.2.2 / w₂.2.2 := by
      have e : w₁.2.2 / w₂.2.2 = w₁.2.2 * w₂.2.2 / (w₂.2.2 * w₂.2.2) := by field_simp
      rw [e]
      exact div_pos h (mul_self_pos.2 hd)
    refine ⟨k * (w₁.2.2 / w₂.2.2), mul_pos hk hq, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · simp [h₁.1, h₂.1]
    · simp [h₁.2, h₂.2]
    · simp only [Prod.smul_snd, smul_eq_mul]
      field_simp
  exact ⟨key h₁ h₂ h, key h₂ h₁ (by rwa [mul_comm])⟩

/-- For two tangles with straight ends which are vertical at their end points, the condition on
the ends in `TangleB.IsProduct` holds as soon as the end points of the first on its bottom line
are the end points of the second on its top line, with the same directions. -/
theorem ends_iff_of_hasStraightEnds {S₁ : TangleB a₁ c₁} {S₂ : TangleB a₂ c₂}
    (h₁ : S₁.HasStraightEnds) (h₂ : S₂.HasStraightEnds)
    (hv₁ : ∀ i, ((deriv (S₁.arc i) 0).1 = 0 ∧ (deriv (S₁.arc i) 0).2.1 = 0) ∧
      (deriv (S₁.arc i) 1).1 = 0 ∧ (deriv (S₁.arc i) 1).2.1 = 0)
    (hv₂ : ∀ i, ((deriv (S₂.arc i) 0).1 = 0 ∧ (deriv (S₂.arc i) 0).2.1 = 0) ∧
      (deriv (S₂.arc i) 1).1 = 0 ∧ (deriv (S₂.arc i) 1).2.1 = 0)
    (hup : ∀ x, (∃ i, S₁.arc i 0 = (x, 0, 0)) ↔ ∃ i, S₂.arc i 1 = (x, 0, S₂.height))
    (hdown : ∀ x, (∃ i, S₁.arc i 1 = (x, 0, 0)) ↔ ∃ i, S₂.arc i 0 = (x, 0, S₂.height))
    (x : ℝ) (v : ℝ × ℝ × ℝ) :
    ((x, 0, 0), v) ∈ S₁.orientedCarrier ↔ ((x, 0, S₂.height), v) ∈ S₂.orientedCarrier := by
  have z : ∀ {p q : ℝ × ℝ × ℝ}, p = q → p.2.2 = q.2.2 := fun e => congrArg (fun q => q.2.2) e
  rw [S₁.mem_orientedCarrier_face_iff (Or.inl rfl), S₂.mem_orientedCarrier_face_iff (Or.inr rfl)]
  constructor
  · rintro ⟨i, t, rfl | rfl, hp, hk⟩
    · obtain ⟨i', hp'⟩ := (hup x).1 ⟨i, hp⟩
      have d₁ := (h₁.deriv_snd_snd i).1 (z hp)
      have d₂ := (h₂.deriv_snd_snd i').2.2.2 (z hp')
      exact ⟨i', 1, Or.inr rfl, hp',
        (exists_pos_smul_iff_of_vertical (hv₁ i).1 (hv₂ i').2 (mul_pos d₁ d₂) v).1 hk⟩
    · obtain ⟨i', hp'⟩ := (hdown x).1 ⟨i, hp⟩
      have d₁ := (h₁.deriv_snd_snd i).2.2.1 (z hp)
      have d₂ := (h₂.deriv_snd_snd i').2.1 (z hp')
      exact ⟨i', 0, Or.inl rfl, hp',
        (exists_pos_smul_iff_of_vertical (hv₁ i).2 (hv₂ i').1 (mul_pos_of_neg_of_neg d₁ d₂) v).1
          hk⟩
  · rintro ⟨i', t, rfl | rfl, hp', hk⟩
    · obtain ⟨i, hp⟩ := (hdown x).2 ⟨i', hp'⟩
      have d₁ := (h₁.deriv_snd_snd i).2.2.1 (z hp)
      have d₂ := (h₂.deriv_snd_snd i').2.1 (z hp')
      exact ⟨i, 1, Or.inr rfl, hp,
        (exists_pos_smul_iff_of_vertical (hv₁ i).2 (hv₂ i').1 (mul_pos_of_neg_of_neg d₁ d₂) v).2
          hk⟩
    · obtain ⟨i, hp⟩ := (hup x).2 ⟨i', hp'⟩
      have d₁ := (h₁.deriv_snd_snd i).1 (z hp)
      have d₂ := (h₂.deriv_snd_snd i').2.2.2 (z hp')
      exact ⟨i, 0, Or.inl rfl, hp,
        (exists_pos_smul_iff_of_vertical (hv₁ i).1 (hv₂ i').2 (mul_pos d₁ d₂) v).2 hk⟩

/-- Two tangles of the same width whose arcs are not tangent to the faces at their end points,
and whose end points on the bottom line of the first and on the top line of the second match,
with the same directions, can be deformed with fixed end points into tangles that have a
product. -/
theorem exists_fixedEndIsotopic_isProduct_of_transversal {T₁ : TangleB a₁ c₁}
    {T₂ : TangleB a₂ c₂} (hw : T₁.width = T₂.width)
    (ht₁ : ∀ i, (deriv (T₁.arc i) 0).2.2 ≠ 0 ∧ (deriv (T₁.arc i) 1).2.2 ≠ 0)
    (ht₂ : ∀ i, (deriv (T₂.arc i) 0).2.2 ≠ 0 ∧ (deriv (T₂.arc i) 1).2.2 ≠ 0)
    (hup : ∀ x, (∃ i, T₁.arc i 0 = (x, 0, 0)) ↔ ∃ i, T₂.arc i 1 = (x, 0, T₂.height))
    (hdown : ∀ x, (∃ i, T₁.arc i 1 = (x, 0, 0)) ↔ ∃ i, T₂.arc i 0 = (x, 0, T₂.height)) :
    ∃ (S₁ : TangleB a₁ c₁) (S₂ : TangleB a₂ c₂) (m n : ℕ) (T : TangleB m n),
      T₁.FixedEndIsotopic S₁ ∧ T₂.FixedEndIsotopic S₂ ∧ IsProduct S₁ S₂ T := by
  obtain ⟨S₁, hi₁, hs₁, he₁, hv₁⟩ := exists_fixedEndIsotopic_hasStraightEnds T₁ ht₁
  obtain ⟨S₂, hi₂, hs₂, he₂, hv₂⟩ := exists_fixedEndIsotopic_hasStraightEnds T₂ ht₂
  have hh : S₂.height = T₂.height := hi₂.height_eq.symm
  have hends := ends_iff_of_hasStraightEnds hs₁ hs₂ hv₁ hv₂
    (fun x => by
      simp only [fun i => (he₁ i).1, fun i => (he₂ i).2, hh]
      exact hup x)
    (fun x => by
      simp only [fun i => (he₁ i).2, fun i => (he₂ i).1, hh]
      exact hdown x)
  obtain ⟨m, n, T, -, hT⟩ := exists_isProduct_of_hasStraightEnds
    (hi₁.width_eq.symm.trans (hw.trans hi₂.width_eq)) hends hs₁ hs₂
  exact ⟨S₁, S₂, m, n, T, hi₁, hi₂, hT⟩

/-- Two tangles of the same width whose end points on the bottom line of the first and on the
top line of the second match, with the same directions, can be deformed with fixed end points
into tangles that have a product. -/
theorem exists_fixedEndIsotopic_isProduct {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂}
    (hw : T₁.width = T₂.width)
    (hup : ∀ x, (∃ i, T₁.arc i 0 = (x, 0, 0)) ↔ ∃ i, T₂.arc i 1 = (x, 0, T₂.height))
    (hdown : ∀ x, (∃ i, T₁.arc i 1 = (x, 0, 0)) ↔ ∃ i, T₂.arc i 0 = (x, 0, T₂.height)) :
    ∃ (S₁ : TangleB a₁ c₁) (S₂ : TangleB a₂ c₂) (m n : ℕ) (T : TangleB m n),
      T₁.FixedEndIsotopic S₁ ∧ T₂.FixedEndIsotopic S₂ ∧ IsProduct S₁ S₂ T := by
  obtain ⟨R₁, hi₁, hw₁, -, he₁, ht₁⟩ := exists_fixedEndIsotopic_transversal T₁
  obtain ⟨R₂, hi₂, hw₂, hh₂, he₂, ht₂⟩ := exists_fixedEndIsotopic_transversal T₂
  obtain ⟨S₁, S₂, m, n, T, j₁, j₂, hT⟩ := exists_fixedEndIsotopic_isProduct_of_transversal
    (hw₁.trans (hw.trans hw₂.symm)) ht₁ ht₂
    (fun x => by
      simp only [fun i => (he₁ i).1, fun i => (he₂ i).2, hh₂]
      exact hup x)
    (fun x => by
      simp only [fun i => (he₁ i).2, fun i => (he₂ i).1, hh₂]
      exact hdown x)
  exact ⟨S₁, S₂, m, n, T, hi₁.trans j₁, hi₂.trans j₂, hT⟩

/-! ### Rescaling the width so that the ends match -/

/-- An increasing diffeomorphism of the line that is the identity up to `c` and carries a given
point above `c` to another given point above `c`. -/
theorem exists_isIncrDiffeo_apply_eq {c p q : ℝ} (hp : c < p) (hq : c < q) :
    ∃ g : ℝ → ℝ, IsIncrDiffeo g ∧ (∀ t ≤ c, g t = t) ∧ g p = q := by
  obtain ⟨b, hb, hbp, hbq⟩ : ∃ b : ℝ, c < b ∧ b < p ∧ b < q :=
    ⟨(c + min p q) / 2, by linarith [lt_min hp hq],
      by linarith [min_le_left p q, lt_min hp hq], by linarith [min_le_right p q, lt_min hp hq]⟩
  obtain ⟨m, hm, hmb⟩ : ∃ m : ℝ, 0 < m ∧ q - m * (p - c) = b :=
    ⟨(q - b) / (p - c), div_pos (by linarith) (by linarith), by
      rw [div_mul_cancel₀ _ (sub_pos.2 hp).ne']
      ring⟩
  have hd₁ : ∀ t, HasDerivAt (fun t : ℝ => q + m * (t - p)) m t := fun t => by
    simpa using (((hasDerivAt_id t).sub_const p).const_mul m).const_add q
  have hle : ∀ t ∈ Icc c b, (fun t : ℝ => t) t ≤ (fun t : ℝ => q + m * (t - p)) t := by
    intro t ht
    have h := mul_nonneg hm.le (sub_nonneg.2 ht.1)
    show t ≤ q + m * (t - p)
    linarith [ht.2]
  obtain ⟨g, hg, hgd, hg0, hg1⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le hb
    isOpen_univ isOpen_univ (subset_univ _) (subset_univ _)
    (contDiff_id : ContDiff ℝ ∞ fun t : ℝ => t).contDiffOn
    (show ContDiff ℝ ∞ fun t : ℝ => q + m * (t - p) by fun_prop).contDiffOn
    (fun t _ => by simp) (fun t _ => by rw [(hd₁ t).deriv]; exact hm) hle
  have hsurj : Function.Surjective g := by
    intro y
    by_cases hy : y ≤ c
    · exact ⟨y, hg0 y hy⟩
    · obtain ⟨t₁, ht₁b, ht₁y⟩ : ∃ t₁ : ℝ, b ≤ t₁ ∧ y ≤ q + m * (t₁ - p) :=
        ⟨max b ((y - q) / m + p), le_max_left _ _, by
          have h := mul_le_mul_of_nonneg_left (le_max_right b ((y - q) / m + p)) hm.le
          have h3 : m * ((y - q) / m + p) = y - q + m * p := by
            field_simp
          linarith⟩
      have h1 : g c ≤ y := by
        rw [hg0 c le_rfl]
        exact (not_le.1 hy).le
      have h2 : y ≤ g t₁ := by
        rw [hg1 t₁ ht₁b]
        exact ht₁y
      obtain ⟨t, -, ht⟩ := intermediate_value_Icc (hb.le.trans ht₁b)
        hg.continuous.continuousOn ⟨h1, h2⟩
      exact ⟨t, ht⟩
  refine ⟨g, ⟨hg, hgd, hsurj⟩, hg0, ?_⟩
  rw [hg1 p hbp.le]
  simp

/-- Increasing diffeomorphisms of the line carry any increasing list of points above `c` to any
other such list of the same length, while fixing the points up to `c`. -/
theorem exists_isIncrDiffeo_map_eq : ∀ (xs ys : List ℝ) (c : ℝ), xs.length = ys.length →
    (c :: xs).Pairwise (· < ·) → (c :: ys).Pairwise (· < ·) →
    ∃ g : ℝ → ℝ, IsIncrDiffeo g ∧ (∀ t ≤ c, g t = t) ∧ xs.map g = ys
  | [], [], _, _, _, _ => ⟨fun t => t, isIncrDiffeo_id, fun _ _ => rfl, rfl⟩
  | [], _ :: _, _, h, _, _ => by simp at h
  | _ :: _, [], _, h, _, _ => by simp at h
  | x :: xs, y :: ys, c, h, hx, hy => by
    rw [List.pairwise_cons] at hx hy
    obtain ⟨g₁, hg₁, hg₁c, hg₁x⟩ :=
      exists_isIncrDiffeo_apply_eq (hx.1 x (by simp)) (hy.1 y (by simp))
    have hx' : (y :: xs.map g₁).Pairwise (· < ·) := by
      have h' := hx.2.map g₁ (fun _ _ hab => hg₁.strictMono hab)
      rwa [List.map_cons, hg₁x] at h'
    obtain ⟨g₂, hg₂, hg₂c, hg₂m⟩ :=
      exists_isIncrDiffeo_map_eq (xs.map g₁) ys y (by simpa using h) hx' hy.2
    refine ⟨fun t => g₂ (g₁ t), hg₂.comp hg₁, fun t ht => ?_, ?_⟩
    · show g₂ (g₁ t) = t
      rw [hg₁c t ht, hg₂c t (ht.trans (hy.1 y (by simp)).le)]
    · have e : (x :: xs).map (fun t => g₂ (g₁ t)) = g₂ (g₁ x) :: (xs.map g₁).map g₂ := by
        simp [List.map_map, Function.comp_def]
      rw [e, hg₁x, hg₂c y le_rfl, hg₂m]

/-- The positions of the end points on a face of a box of width `w`, followed by `w`, form an
increasing list of positive numbers. -/
theorem pairwise_cons_map_fst_append {L : List (ℝ × Bool)} {w : ℝ} (hw : 0 < w)
    (hs : L.Pairwise fun p q => p.1 < q.1) (hpos : ∀ p ∈ L, 0 < p.1 ∧ p.1 < w) :
    ((0 : ℝ) :: (L.map Prod.fst ++ [w])).Pairwise (· < ·) := by
  rw [List.pairwise_cons, List.pairwise_append]
  refine ⟨fun a ha => ?_, List.pairwise_map.2 hs, List.pairwise_singleton _ _,
    fun a ha b hb => ?_⟩
  · rcases List.mem_append.1 ha with ha | ha
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
      exact (hpos p hp).1
    · rw [List.mem_singleton.1 ha]
      exact hw
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
    rw [List.mem_singleton.1 hb]
    exact (hpos p hp).2

/-- The end points of a tangle on a face of its box lie strictly between the two sides. -/
theorem fst_mem_Ioo_of_arc_eq (T : TangleB a₁ c₁) {i : Fin a₁} {s : Prop} [Decidable s]
    {x z : ℝ} (h : T.arc i (if s then 0 else 1) = (x, 0, z)) : 0 < x ∧ x < T.width := by
  have hmem : T.arc i (if s then 0 else 1) ∈ endLines T.width T.height := by
    split_ifs
    · exact T.arc_zero_mem i
    · exact T.arc_one_mem i
  rw [h] at hmem
  exact ⟨hmem.1, hmem.2.1⟩

/-- If the word of signs on the bottom line of one tangle is the word on the top line of
another, a rescaling of the width carries the end points of the first on its bottom line to the
end points of the second on its top line, with the same directions, and the width of the first
to that of the second. -/
theorem exists_isIncrDiffeo_ends_match (T₁ : TangleB a₁ c₁) (T₂ : TangleB a₂ c₂)
    (h : T₁.botWord = T₂.topWord) :
    ∃ f : ℝ → ℝ, IsIncrDiffeo f ∧ f 0 = 0 ∧ f T₁.width = T₂.width ∧
      ∀ (x : ℝ) (s : Bool), (∃ i, T₁.arc i (if s = false then 0 else 1) = (x, 0, 0)) ↔
        ∃ i, T₂.arc i (if s = true then 0 else 1) = (f x, 0, T₂.height) := by
  obtain ⟨L₁, hs₁, hm₁, hw₁⟩ := T₁.exists_list_faceWord_eq_map_snd false
  obtain ⟨L₂, hs₂, hm₂, hw₂⟩ := T₂.exists_list_faceWord_eq_map_snd true
  have hsnd : L₁.map Prod.snd = L₂.map Prod.snd := by
    rw [← hw₁, ← hw₂]
    exact h
  have hlen : L₁.length = L₂.length := by simpa using congrArg List.length hsnd
  have hpos₁ : ∀ p ∈ L₁, 0 < p.1 ∧ p.1 < T₁.width := by
    rintro ⟨x, s⟩ hp
    obtain ⟨i, hi⟩ := (hm₁ x s).1 hp
    exact T₁.fst_mem_Ioo_of_arc_eq hi
  have hpos₂ : ∀ p ∈ L₂, 0 < p.1 ∧ p.1 < T₂.width := by
    rintro ⟨x, s⟩ hp
    obtain ⟨i, hi⟩ := (hm₂ x s).1 hp
    exact T₂.fst_mem_Ioo_of_arc_eq hi
  obtain ⟨f, hf, hf0, hfm⟩ := exists_isIncrDiffeo_map_eq (L₁.map Prod.fst ++ [T₁.width])
    (L₂.map Prod.fst ++ [T₂.width]) 0 (by simp [hlen])
    (pairwise_cons_map_fst_append T₁.width_pos hs₁ hpos₁)
    (pairwise_cons_map_fst_append T₂.width_pos hs₂ hpos₂)
  rw [List.map_append] at hfm
  obtain ⟨e1, e2⟩ := List.append_inj hfm (by simp [hlen])
  have hfw : f T₁.width = T₂.width := by simpa using e2
  have hL : L₂ = L₁.map fun p => (f p.1, p.2) := by
    have z₂ : List.zip (L₂.map Prod.fst) (L₂.map Prod.snd) = L₂ := by
      rw [List.zip_map']
      simp
    rw [← z₂, ← e1, ← hsnd, List.map_map, List.zip_map']
    rfl
  refine ⟨f, hf, hf0 0 le_rfl, hfw, fun x s => ?_⟩
  have h1 := hm₁ x s
  have h2 := hm₂ (f x) s
  simp only [Bool.false_eq_true, if_false] at h1
  simp only [if_true] at h2
  rw [← h1, ← h2, hL, List.mem_map]
  constructor
  · intro hx
    exact ⟨(x, s), hx, rfl⟩
  · rintro ⟨⟨x', s'⟩, hx', e⟩
    obtain ⟨e1, rfl⟩ := Prod.mk.inj e
    rw [← hf.strictMono.injective e1]
    exact hx'

/-- A rescaling of the width only does not change the vertical components of the velocities
of the arcs. -/
theorem deriv_arc_snd_snd_of_arc_eq {T R : TangleB a₁ c₁} {f : ℝ → ℝ}
    (h : ∀ i t, R.arc i t = (f (T.arc i t).1, (T.arc i t).2.1, (T.arc i t).2.2)) (i : Fin a₁)
    (t : ℝ) : (deriv (R.arc i) t).2.2 = (deriv (T.arc i) t).2.2 := by
  rw [Curve.deriv_snd_snd ((R.arc_contDiff i).differentiable (by simp)).differentiableAt,
    Curve.deriv_snd_snd ((T.arc_contDiff i).differentiable (by simp)).differentiableAt]
  simp only [h]

/-- If the word of signs on the bottom line of one tangle is the word on the top line of
another, a rescaling of the width of the first makes its end points on its bottom line the end
points of the second on its top line, with the same directions; the rescaled tangle has the
width of the second, and none of its arcs is tangent to a face at an end point if this holds for
the first tangle. -/
theorem exists_isRescaling_ends_match {T₁ : TangleB a₁ c₁} (T₂ : TangleB a₂ c₂)
    (ht₁ : ∀ i, (deriv (T₁.arc i) 0).2.2 ≠ 0 ∧ (deriv (T₁.arc i) 1).2.2 ≠ 0)
    (h : T₁.botWord = T₂.topWord) :
    ∃ R : TangleB a₁ c₁, T₁.IsRescaling R ∧ R.width = T₂.width ∧
      (∀ i, (deriv (R.arc i) 0).2.2 ≠ 0 ∧ (deriv (R.arc i) 1).2.2 ≠ 0) ∧
      (∀ x, (∃ i, R.arc i 0 = (x, 0, 0)) ↔ ∃ i, T₂.arc i 1 = (x, 0, T₂.height)) ∧
      ∀ x, (∃ i, R.arc i 1 = (x, 0, 0)) ↔ ∃ i, T₂.arc i 0 = (x, 0, T₂.height) := by
  obtain ⟨f, hf, hf0, hfw, hm⟩ := exists_isIncrDiffeo_ends_match T₁ T₂ h
  obtain ⟨R, hR, hRw, hRarc⟩ : ∃ R : TangleB a₁ c₁, T₁.IsRescaling R ∧ R.width = f T₁.width ∧
      ∀ i t, R.arc i t = (f (T₁.arc i t).1, (T₁.arc i t).2.1, (T₁.arc i t).2.2) :=
    ⟨T₁.rescale f (fun t => t) hf isIncrDiffeo_id hf0 rfl,
      ⟨f, fun t => t, isRescalingVia_rescale T₁ hf isIncrDiffeo_id hf0 rfl⟩, rfl,
      fun _ _ => rfl⟩
  have htR : ∀ i, (deriv (R.arc i) 0).2.2 ≠ 0 ∧ (deriv (R.arc i) 1).2.2 ≠ 0 := by
    intro i
    rw [deriv_arc_snd_snd_of_arc_eq hRarc, deriv_arc_snd_snd_of_arc_eq hRarc]
    exact ht₁ i
  have hend : ∀ (x' : ℝ) (s : Bool),
      (∃ i, R.arc i (if s = false then 0 else 1) = (x', 0, 0)) ↔
        ∃ i, T₂.arc i (if s = true then 0 else 1) = (x', 0, T₂.height) := by
    intro x' s
    obtain ⟨x, rfl⟩ := hf.surjective x'
    rw [← hm x s]
    refine exists_congr fun i => ?_
    rw [hRarc]
    constructor
    · intro e
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      exact Prod.ext (hf.strictMono.injective e1) e2
    · intro e
      rw [e]
  exact ⟨R, hR, hRw.trans hfw, htR, fun x => by simpa using hend x false,
    fun x => by simpa using hend x true⟩

/-- If the word of signs on the bottom line of one tangle is the word on the top line of
another, a rescaling of the width of the second makes its end points on its top line the end
points of the first on its bottom line, with the same directions; the rescaled tangle has the
width of the first, and none of its arcs is tangent to a face at an end point if this holds for
the second tangle. -/
theorem exists_isRescaling_lower_ends_match (T₁ : TangleB a₁ c₁) {T₂ : TangleB a₂ c₂}
    (ht₂ : ∀ i, (deriv (T₂.arc i) 0).2.2 ≠ 0 ∧ (deriv (T₂.arc i) 1).2.2 ≠ 0)
    (h : T₁.botWord = T₂.topWord) :
    ∃ R : TangleB a₂ c₂, T₂.IsRescaling R ∧ T₁.width = R.width ∧
      (∀ i, (deriv (R.arc i) 0).2.2 ≠ 0 ∧ (deriv (R.arc i) 1).2.2 ≠ 0) ∧
      (∀ x, (∃ i, T₁.arc i 0 = (x, 0, 0)) ↔ ∃ i, R.arc i 1 = (x, 0, R.height)) ∧
      ∀ x, (∃ i, T₁.arc i 1 = (x, 0, 0)) ↔ ∃ i, R.arc i 0 = (x, 0, R.height) := by
  obtain ⟨f, hf, hf0, hfw, hm⟩ := exists_isIncrDiffeo_ends_match T₁ T₂ h
  have hg := hf.invFun
  have hg0 := hf.invFun_zero hf0
  obtain ⟨R, hR, hRw, hRh, hRarc⟩ : ∃ R : TangleB a₂ c₂, T₂.IsRescaling R ∧
      R.width = Function.invFun f T₂.width ∧ R.height = T₂.height ∧ ∀ i t, R.arc i t =
        (Function.invFun f (T₂.arc i t).1, (T₂.arc i t).2.1, (T₂.arc i t).2.2) :=
    ⟨T₂.rescale (Function.invFun f) (fun t => t) hg isIncrDiffeo_id hg0 rfl,
      ⟨_, fun t => t, isRescalingVia_rescale T₂ hg isIncrDiffeo_id hg0 rfl⟩, rfl, rfl,
      fun _ _ => rfl⟩
  have htR : ∀ i, (deriv (R.arc i) 0).2.2 ≠ 0 ∧ (deriv (R.arc i) 1).2.2 ≠ 0 := by
    intro i
    rw [deriv_arc_snd_snd_of_arc_eq hRarc, deriv_arc_snd_snd_of_arc_eq hRarc]
    exact ht₂ i
  have hend : ∀ (x : ℝ) (s : Bool),
      (∃ i, T₁.arc i (if s = false then 0 else 1) = (x, 0, 0)) ↔
        ∃ i, R.arc i (if s = true then 0 else 1) = (x, 0, R.height) := by
    intro x s
    rw [hm x s]
    refine exists_congr fun i => ?_
    rw [hRarc, hRh]
    constructor
    · intro e
      rw [e, hf.invFun_apply]
    · intro e
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      refine Prod.ext ?_ e2
      rw [← e1, hf.apply_invFun]
  refine ⟨R, hR, ?_, htR, fun x => by simpa using hend x false,
    fun x => by simpa using hend x true⟩
  rw [hRw, ← hfw, hf.invFun_apply]

/-! ### The product of two classes -/

/-- Two tangles with no arc tangent to the top or bottom face at an end point, such that the
word of signs on the bottom line of the first is the word on the top line of the second, are
isotopic to tangles that have a product. -/
theorem exists_isotopic_isProduct_of_transversal {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂}
    (ht₁ : ∀ i, (deriv (T₁.arc i) 0).2.2 ≠ 0 ∧ (deriv (T₁.arc i) 1).2.2 ≠ 0)
    (ht₂ : ∀ i, (deriv (T₂.arc i) 0).2.2 ≠ 0 ∧ (deriv (T₂.arc i) 1).2.2 ≠ 0)
    (h : T₁.botWord = T₂.topWord) :
    ∃ (S₁ : TangleB a₁ c₁) (S₂ : TangleB a₂ c₂) (m n : ℕ) (T : TangleB m n),
      T₁.IsotopicB S₁ ∧ T₂.IsotopicB S₂ ∧ IsProduct S₁ S₂ T := by
  obtain ⟨R, hR, hRw, htR, hup, hdown⟩ := exists_isRescaling_ends_match T₂ ht₁ h
  obtain ⟨S₁, S₂, m, n, T, hi₁, hi₂, hT⟩ :=
    exists_fixedEndIsotopic_isProduct_of_transversal hRw htR ht₂ hup hdown
  exact ⟨S₁, S₂, m, n, T, IsotopicB.of_rescaling hR hi₁, hi₂.isotopic, hT⟩

/-- **The product of two classes.**  If the word of signs on the bottom line of a tangle is the
word on the top line of another, there are a tangle isotopic to the first and a tangle isotopic
to the second that have a product. -/
theorem exists_isotopic_isProduct {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂}
    (h : T₁.botWord = T₂.topWord) :
    ∃ (S₁ : TangleB a₁ c₁) (S₂ : TangleB a₂ c₂) (m n : ℕ) (T : TangleB m n),
      T₁.IsotopicB S₁ ∧ T₂.IsotopicB S₂ ∧ IsProduct S₁ S₂ T := by
  obtain ⟨R₁, hi₁, -, -, -, ht₁⟩ := exists_fixedEndIsotopic_transversal T₁
  obtain ⟨R₂, hi₂, -, -, -, ht₂⟩ := exists_fixedEndIsotopic_transversal T₂
  obtain ⟨S₁, S₂, m, n, T, j₁, j₂, hT⟩ := exists_isotopic_isProduct_of_transversal ht₁ ht₂
    (by rw [← hi₁.isotopic.botWord_eq, ← hi₂.isotopic.topWord_eq]; exact h)
  exact ⟨S₁, S₂, m, n, T, hi₁.isotopic.trans j₁, hi₂.isotopic.trans j₂, hT⟩

end TangleB
