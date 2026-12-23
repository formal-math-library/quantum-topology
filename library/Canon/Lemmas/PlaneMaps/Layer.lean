/-
The strands of one layer of a drawing in the plane.
-/
import Canon.Lemmas.PlaneMaps.Picture

/-!
# The strands of a layer in the plane

In the figure of a layer the strands do not meet, but at the piece.

## Main definitions and results

* `CategoryTheory.PivotalCategoryB.layerPart`: the part of a layer with a given name.
* `CategoryTheory.PivotalCategoryB.eq_centre_of_mem_layerPart`: parts with different names meet at
  the piece only.
-/

open Set

universe z

namespace CategoryTheory.PivotalCategoryB

variable {E : Type z}

/-- The strands below and above a piece with the name `e`, where `r` and `s` are the names of the
strands below and above. -/
def layerPart (h p m n : ℕ) (r s : List E) (e : E) : Set ℂ :=
  (⋃ i ∈ {i : ℕ | r[i]? = some e}, segment ℝ (⟨i, h⟩ : ℂ) ⟨midPlace p m i, h + 1 / 2⟩) ∪
    ⋃ i ∈ {i : ℕ | s[i]? = some e}, segment ℝ (⟨midPlace p n i, h + 1 / 2⟩ : ℂ) ⟨i, h + 1⟩

/-- The points of a strand below a piece. -/
theorem mem_lower_iff {h p m i : ℕ} {x : ℂ} :
    x ∈ segment ℝ (⟨i, h⟩ : ℂ) ⟨midPlace p m i, h + 1 / 2⟩ ↔
      ∃ t ∈ Icc (0 : ℝ) 1, x = ⟨(1 - t) * i + t * midPlace p m i, h + t / 2⟩ := by
  rw [segment_eq_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t, ht, Complex.ext (by simp) ?_⟩
    simp
    ring
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t, ht, Complex.ext (by simp) ?_⟩
    simp
    ring

/-- The points of a strand above a piece. -/
theorem mem_upper_iff {h p n i : ℕ} {x : ℂ} :
    x ∈ segment ℝ (⟨midPlace p n i, h + 1 / 2⟩ : ℂ) ⟨i, h + 1⟩ ↔
      ∃ t ∈ Icc (0 : ℝ) 1, x = ⟨(1 - t) * i + t * midPlace p n i, h + 1 - t / 2⟩ := by
  rw [segment_symm, segment_eq_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t, ht, Complex.ext (by simp) ?_⟩
    simp
    ring
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t, ht, Complex.ext (by simp) ?_⟩
    simp
    ring

/-- The points of the strands with a given name. -/
theorem mem_layerPart_iff {h p m n : ℕ} {r s : List E} {e : E} {x : ℂ} :
    x ∈ layerPart h p m n r s e ↔
      (∃ (i : ℕ), r[i]? = some e ∧
        ∃ t ∈ Icc (0 : ℝ) 1, x = ⟨(1 - t) * i + t * midPlace p m i, h + t / 2⟩) ∨
      ∃ (i : ℕ), s[i]? = some e ∧
        ∃ t ∈ Icc (0 : ℝ) 1, x = ⟨(1 - t) * i + t * midPlace p n i, h + 1 - t / 2⟩ := by
  simp only [layerPart, mem_union, mem_iUnion, mem_ofPred_eq, exists_prop, mem_lower_iff,
    mem_upper_iff]

private theorem eq_one_of_place_eq {p m i j : ℕ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hij : i < j)
    (hx : (1 - t) * i + t * midPlace p m i = (1 - t) * j + t * midPlace p m j) :
    t = 1 ∧ i ∈ Ico p (p + m) ∧ j ∈ Ico p (p + m) := by
  have hm : midPlace p m i ≤ midPlace p m j := by
    unfold midPlace
    split_ifs <;> omega
  have hm' : (midPlace p m i : ℝ) ≤ midPlace p m j := Nat.cast_le.2 hm
  have hij' : (i : ℝ) < j := Nat.cast_lt.2 hij
  have h1 : t = 1 := by
    by_contra hne
    have h0 : 0 < 1 - t := by
      have := lt_of_le_of_ne ht.2 hne
      linarith
    have := mul_pos h0 (sub_pos.2 hij')
    have := mul_nonneg ht.1 (sub_nonneg.2 hm')
    linarith
  subst h1
  have h2 : midPlace p m i = midPlace p m j := by
    have : (midPlace p m i : ℝ) = midPlace p m j := by linarith
    exact_mod_cast this
  refine ⟨rfl, ?_⟩
  simp only [mem_Ico]
  unfold midPlace at h2
  split_ifs at h2 <;> omega

/-- Strands that meet on the way to a piece are one strand, or they meet at the piece. -/
theorem eq_or_eq_one_of_place_eq {p m i j : ℕ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hx : (1 - t) * i + t * midPlace p m i = (1 - t) * j + t * midPlace p m j) :
    i = j ∨ t = 1 ∧ i ∈ Ico p (p + m) ∧ j ∈ Ico p (p + m) := by
  rcases lt_trichotomy i j with h | h | h
  · exact .inr (eq_one_of_place_eq ht h hx)
  · exact .inl h
  · obtain ⟨h1, h2, h3⟩ := eq_one_of_place_eq ht h hx.symm
    exact .inr ⟨h1, h3, h2⟩

/-- A strand before a piece and one after it that meet half way are one strand, or they meet at the
piece. -/
theorem midPlace_eq_midPlace {p m n i j : ℕ} (h : midPlace p m i = midPlace p n j) :
    i = j ∧ i < p ∨ (i ∈ Ico p (p + m) ∧ j ∈ Ico p (p + n)) ∨
      p + m ≤ i ∧ p + n ≤ j ∧ i - (p + m) = j - (p + n) := by
  simp only [mem_Ico]
  unfold midPlace at h
  split_ifs at h <;> omega

private theorem getElem?_before {P M Q : List E} {i : ℕ} (h : i < P.length) :
    (P ++ (M ++ Q))[i]? = P[i]? :=
  List.getElem?_append_left h

private theorem mem_of_getElem? {P M Q : List E} {i : ℕ} {e : E}
    (h : i ∈ Ico P.length (P.length + M.length)) (he : (P ++ (M ++ Q))[i]? = some e) : e ∈ M := by
  obtain ⟨h1, h2⟩ := h
  rw [List.getElem?_append_right h1, List.getElem?_append_left (by omega)] at he
  exact List.mem_of_getElem? he

private theorem getElem?_after {P M Q : List E} {i : ℕ} (h : P.length + M.length ≤ i) :
    (P ++ (M ++ Q))[i]? = Q[i - (P.length + M.length)]? := by
  rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), Nat.sub_sub]

/-- The strands of a piece lead to it. -/
theorem midPlace_piece {p m i : ℕ} (h : i ∈ Ico p (p + m)) : midPlace p m i = p := by
  obtain ⟨h1, h2⟩ := h
  unfold midPlace
  split_ifs <;> omega

/-- Parts with different names meet at the piece only, and both are names at the piece. -/
theorem eq_centre_of_mem_layerPart {h : ℕ} {P M N Q : List E} {e e' : E} {x : ℂ} (he : e ≠ e')
    (hx : x ∈ layerPart h P.length M.length N.length (P ++ (M ++ Q)) (P ++ (N ++ Q)) e)
    (hx' : x ∈ layerPart h P.length M.length N.length (P ++ (M ++ Q)) (P ++ (N ++ Q)) e') :
    x = ⟨P.length, h + 1 / 2⟩ ∧ e ∈ M ++ N ∧ e' ∈ M ++ N := by
  rw [mem_layerPart_iff] at hx hx'
  have key : ∀ {e e' : E} {i j : ℕ} {t t' : ℝ}, e ≠ e' → (P ++ (M ++ Q))[i]? = some e →
      (P ++ (N ++ Q))[j]? = some e' → t ∈ Icc (0 : ℝ) 1 → t' ∈ Icc (0 : ℝ) 1 →
      (⟨(1 - t) * i + t * midPlace P.length M.length i, h + t / 2⟩ : ℂ) =
        ⟨(1 - t') * j + t' * midPlace P.length N.length j, h + 1 - t' / 2⟩ →
      (⟨(1 - t) * i + t * midPlace P.length M.length i, h + t / 2⟩ : ℂ) =
        ⟨P.length, h + 1 / 2⟩ ∧ e ∈ M ∧ e' ∈ N := by
    intro e e' i j t t' he hi hj ht ht' hxx
    obtain ⟨hre, him⟩ := Complex.ext_iff.1 hxx
    simp only at hre him
    have h1 : t = 1 := by linarith [ht.2, ht'.2]
    have h2 : t' = 1 := by linarith [ht.2, ht'.2]
    subst h1 h2
    have h3 : midPlace P.length M.length i = midPlace P.length N.length j := by
      have : (midPlace P.length M.length i : ℝ) = midPlace P.length N.length j := by linarith
      exact_mod_cast this
    rcases midPlace_eq_midPlace h3 with ⟨rfl, h4⟩ | ⟨h4, h5⟩ | ⟨h4, h5, h6⟩
    · rw [getElem?_before h4] at hi hj
      exact absurd (Option.some_injective _ (hi.symm.trans hj)) he
    · refine ⟨Complex.ext (by simp [midPlace_piece h4]) (by simp), mem_of_getElem? h4 hi,
        mem_of_getElem? h5 hj⟩
    · rw [getElem?_after h4] at hi
      rw [getElem?_after h5, ← h6] at hj
      exact absurd (Option.some_injective _ (hi.symm.trans hj)) he
  have same : ∀ {M : List E} {e e' : E} {i j : ℕ} {t t' y y' : ℝ}, e ≠ e' →
      (P ++ (M ++ Q))[i]? = some e → (P ++ (M ++ Q))[j]? = some e' → t ∈ Icc (0 : ℝ) 1 → t = t' →
      (⟨(1 - t) * i + t * midPlace P.length M.length i, y⟩ : ℂ) =
        ⟨(1 - t') * j + t' * midPlace P.length M.length j, y'⟩ →
      t = 1 ∧ (1 - t) * i + t * midPlace P.length M.length i = P.length ∧ e ∈ M ∧ e' ∈ M := by
    rintro M e e' i j t t' y y' he hi hj ht rfl hxx
    obtain ⟨hre, him⟩ := Complex.ext_iff.1 hxx
    rcases eq_or_eq_one_of_place_eq ht hre with rfl | ⟨rfl, h4, h5⟩
    · exact absurd (Option.some_injective _ (hi.symm.trans hj)) he
    · exact ⟨rfl, by simp [midPlace_piece h4], mem_of_getElem? h4 hi, mem_of_getElem? h5 hj⟩
  rcases hx with ⟨i, hi, t, ht, rfl⟩ | ⟨i, hi, t, ht, rfl⟩ <;>
    rcases hx' with ⟨j, hj, t', ht', hxx⟩ | ⟨j, hj, t', ht', hxx⟩
  · have h1 : t = t' := by
      have := congrArg Complex.im hxx
      simp only at this
      linarith
    obtain ⟨rfl, h3, h4, h5⟩ := same he hi hj ht h1 hxx
    exact ⟨Complex.ext h3 (by simp), List.mem_append_left _ h4, List.mem_append_left _ h5⟩
  · obtain ⟨h3, h4, h5⟩ := key he hi hj ht ht' hxx
    exact ⟨h3, List.mem_append_left _ h4, List.mem_append_right _ h5⟩
  · obtain ⟨h3, h4, h5⟩ := key he.symm hj hi ht' ht hxx.symm
    exact ⟨hxx.trans h3, List.mem_append_right _ h5, List.mem_append_left _ h4⟩
  · have h1 : t = t' := by
      have := congrArg Complex.im hxx
      simp only at this
      linarith
    obtain ⟨rfl, h3, h4, h5⟩ := same he hi hj ht h1 hxx
    refine ⟨Complex.ext h3 ?_, List.mem_append_right _ h4, List.mem_append_right _ h5⟩
    simp only
    ring

/-- A name of a strand through the piece is a name at the piece. -/
theorem mem_of_centre_mem_layerPart {h : ℕ} {P M N Q : List E} {e : E}
    (hx : (⟨P.length, h + 1 / 2⟩ : ℂ) ∈
      layerPart h P.length M.length N.length (P ++ (M ++ Q)) (P ++ (N ++ Q)) e) :
    e ∈ M ++ N := by
  have key : ∀ {M : List E} {i : ℕ} {t : ℝ}, (P ++ (M ++ Q))[i]? = some e → t = 1 →
      (P.length : ℝ) = (1 - t) * i + t * midPlace P.length M.length i → e ∈ M := by
    rintro M i t hi rfl hx
    have h1 : midPlace P.length M.length i = P.length := by
      have : (midPlace P.length M.length i : ℝ) = P.length := by linarith
      exact_mod_cast this
    refine mem_of_getElem? (P := P) (Q := Q) (i := i) ?_ hi
    simp only [mem_Ico]
    unfold midPlace at h1
    split_ifs at h1 <;> omega
  rw [mem_layerPart_iff] at hx
  rcases hx with ⟨i, hi, t, ht, hx⟩ | ⟨i, hi, t, ht, hx⟩
  · obtain ⟨h1, h2⟩ := Complex.ext_iff.1 hx
    simp only at h1 h2
    exact List.mem_append_left _ (key hi (by linarith) h1)
  · obtain ⟨h1, h2⟩ := Complex.ext_iff.1 hx
    simp only at h1 h2
    exact List.mem_append_right _ (key hi (by linarith) h1)

/-- A part of a layer lies between the heights of the layer and has at these the ends of its
strands. -/
theorem im_of_mem_layerPart {h p m n : ℕ} {r s : List E} {e : E} {x : ℂ}
    (hx : x ∈ layerPart h p m n r s e) :
    (h ≤ x.im ∧ x.im ≤ h + 1) ∧ (x.im = h → ∃ i : ℕ, r[i]? = some e ∧ x = ⟨i, h⟩) ∧
      (x.im = h + 1 → ∃ i : ℕ, s[i]? = some e ∧ x = ⟨i, h + 1⟩) := by
  rw [mem_layerPart_iff] at hx
  rcases hx with ⟨i, hi, t, ht, rfl⟩ | ⟨i, hi, t, ht, rfl⟩
  · refine ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, fun h1 => ⟨i, hi, ?_⟩, fun h1 => ?_⟩
    · simp only at h1
      have : t = 0 := by linarith
      subst this
      exact Complex.ext (by simp) (by simp)
    · simp only at h1
      linarith [ht.2]
  · refine ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, fun h1 => ?_, fun h1 => ⟨i, hi, ?_⟩⟩
    · simp only at h1
      linarith [ht.2]
    · simp only at h1
      have : t = 0 := by linarith
      subst this
      exact Complex.ext (by simp) (by simp)

/-- The ends of a strand below. -/
theorem lower_mem_layerPart {h p m n : ℕ} {r s : List E} {e : E} {i : ℕ} (hi : r[i]? = some e) :
    (⟨i, h⟩ : ℂ) ∈ layerPart h p m n r s e ∧
      (⟨midPlace p m i, h + 1 / 2⟩ : ℂ) ∈ layerPart h p m n r s e :=
  ⟨.inl (mem_biUnion hi (left_mem_segment _ _ _)), .inl (mem_biUnion hi (right_mem_segment _ _ _))⟩

/-- The ends of a strand above. -/
theorem upper_mem_layerPart {h p m n : ℕ} {r s : List E} {e : E} {i : ℕ} (hi : s[i]? = some e) :
    (⟨i, h + 1⟩ : ℂ) ∈ layerPart h p m n r s e ∧
      (⟨midPlace p n i, h + 1 / 2⟩ : ℂ) ∈ layerPart h p m n r s e :=
  ⟨.inr (mem_biUnion hi (right_mem_segment _ _ _)), .inr (mem_biUnion hi (left_mem_segment _ _ _))⟩

/-- A part of a layer is closed. -/
theorem isClosed_layerPart (h p m n : ℕ) (r s : List E) (e : E) :
    IsClosed (layerPart h p m n r s e) := by
  have hf : ∀ r : List E, {i : ℕ | r[i]? = some e}.Finite := fun r =>
    (Set.finite_Iio r.length).subset fun i hi => (List.getElem?_eq_some_iff.1 hi).1
  have hs : ∀ x y : ℂ, IsClosed (segment ℝ x y) := fun x y => by
    rw [segment_eq_image]
    exact (isCompact_Icc.image (by fun_prop)).isClosed
  exact ((hf r).isClosed_biUnion fun _ _ => hs _ _).union
    ((hf s).isClosed_biUnion fun _ _ => hs _ _)

/-- A layer is the union of its parts and the piece. -/
theorem layerPicture_eq (h p m n : ℕ) (r s : List E) :
    layerPicture h p m n r.length s.length =
      {(⟨p, h + 1 / 2⟩ : ℂ)} ∪ ⋃ e, layerPart h p m n r s e := by
  have key : ∀ (r : List E) (f : ℕ → Set ℂ),
      ⋃ i ∈ Iio r.length, f i = ⋃ e, ⋃ i ∈ {i : ℕ | r[i]? = some e}, f i := by
    intro r f
    ext x
    simp only [mem_iUnion, mem_Iio, exists_prop, mem_ofPred_eq]
    constructor
    · rintro ⟨i, hi, hx⟩
      exact ⟨r[i], i, List.getElem?_eq_getElem hi, hx⟩
    · rintro ⟨e, i, hi, hx⟩
      exact ⟨i, (List.getElem?_eq_some_iff.1 hi).1, hx⟩
  rw [layerPicture, key r, key s, union_assoc, ← iUnion_union_distrib]
  rfl

/-- The piece lies on the strands with its names. -/
theorem centre_mem_layerPart {h : ℕ} {P M N Q : List E} {e : E} (he : e ∈ M ++ N) :
    (⟨P.length, h + 1 / 2⟩ : ℂ) ∈
      layerPart h P.length M.length N.length (P ++ (M ++ Q)) (P ++ (N ++ Q)) e := by
  have key : ∀ M : List E, e ∈ M → ∃ i ∈ Ico P.length (P.length + M.length),
      (P ++ (M ++ Q))[i]? = some e := by
    intro M he
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    refine ⟨P.length + i, ⟨by omega, by omega⟩, ?_⟩
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  rcases List.mem_append.1 he with he | he
  · obtain ⟨i, hi, h1⟩ := key M he
    have := (lower_mem_layerPart (h := h) (p := P.length) (m := M.length) (n := N.length)
      (s := P ++ (N ++ Q)) h1).2
    rwa [midPlace_piece hi] at this
  · obtain ⟨i, hi, h1⟩ := key N he
    have := (upper_mem_layerPart (h := h) (p := P.length) (m := M.length) (n := N.length)
      (r := P ++ (M ++ Q)) h1).2
    rwa [midPlace_piece hi] at this

end CategoryTheory.PivotalCategoryB
