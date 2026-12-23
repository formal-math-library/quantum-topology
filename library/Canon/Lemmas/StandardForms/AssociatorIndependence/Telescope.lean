/-
The product of a twist carried down through all levels of a tangle diagram.
-/
import Canon.Lemmas.StandardForms.AssociatorIndependence.LevelStep
import Canon.Lemmas.StandardForms.AssociatorIndependence.Walk

/-!
# The telescope of a tangle diagram

For a twist given by a bundle, the product of the word of a cut passes one level after another
and turns the values of the twisted associator into those of the associator.

* `StandardForms.AssociatorIndependence.TangleDiagram.map_levels`.
-/

open StrandChord StrandChord.CompletedChordAlgebra GradedCompletion
open Kontsevich

namespace StandardForms.AssociatorIndependence

variable {R : Type*} [CommRing R]

/-- Forgetting the signs keeps the number of letters. -/
theorem length_unsigned (w : NonAssocWord Bool) :
    (Level.unsigned w).length = w.length := by
  induction w using WithOne.recOneCoe with
  | one => rfl
  | coe t =>
    induction t using FreeMagma.recOnMul with
    | ih1 x => rfl
    | ih2 x y hx hy => exact congrArg₂ (· + ·) hx hy

/-- Only the empty word has no letter. -/
theorem eq_one_of_length_eq_zero {α : Type*} {w : NonAssocWord α} (h : w.length = 0) : w = 1 := by
  induction w using WithOne.recOneCoe with
  | one => rfl
  | coe t => exact absurd h (Nat.ne_of_gt (FreeMagma.length_pos t))

namespace TangleDiagram

variable {u v : NonAssocWord Bool} {a c : ℕ} (T : TangleDiagram u v a c)

/-- The bracketing of a cut. -/
def cutWord (j : ℕ) : NonAssocWord Unit :=
  Level.unsigned ((u :: T.slices.map Level.bottom).getD j 1)

/-- The number of points on a cut. -/
theorem length_cutWord {j : ℕ} (hj : j ≤ T.slices.length) :
    (T.cutWord j).length = ((cutDirs u T.slices).getD j []).length := by
  have h : j < (u :: T.slices.map Level.bottom).length := by simp; omega
  rw [cutWord, length_unsigned, cutDirs, List.getD_eq_getElem _ _ h,
    List.getD_eq_getElem _ _ (by rw [List.length_map]; exact h), List.getElem_map,
    length_signList]

/-- The bracketing of the cut above a level. -/
theorem cutWord_above (j : Fin T.slices.length) : T.cutWord j = T.slices[j].shape.above := by
  rw [cutWord, ← T.joins, List.getD_eq_getElem _ _ (by simp),
    List.getElem_append_left (by simp), List.getElem_map]
  exact T.slices[j].unsigned_top

/-- The bracketing of the cut below a level. -/
theorem cutWord_below (j : Fin T.slices.length) :
    T.cutWord (j + 1) = T.slices[j].shape.below := by
  rw [cutWord, List.getD_cons_succ, List.getD_eq_getElem _ _ (by simp), List.getElem_map]
  exact T.slices[j].unsigned_bottom

/-- The bracketing of the bottom line. -/
theorem cutWord_last : T.cutWord T.slices.length = Level.unsigned v :=
  congrArg Level.unsigned T.getD_last

/-- The short strand at a point, `s₀` where there is none. -/
def pointAt (s₀ : T.Strand) (j q : ℕ) : T.Strand :=
  if h : (j, q) ∈ allPoints u T.slices then ⟨(j, q), h⟩ else s₀

/-- The short strand at a point of a cut. -/
theorem val_pointAt (s₀ : T.Strand) {j q : ℕ} (hj : j ≤ T.slices.length)
    (hq : q < (T.cutWord j).length) : (T.pointAt s₀ j q).1 = (j, q) := by
  rw [pointAt, dif_pos (T.mem_allPoints.2 ⟨hj, T.length_cutWord hj ▸ hq⟩)]

/-- Different points are different short strands. -/
theorem injOn_pointAt (s₀ : T.Strand) {j : ℕ} (hj : j ≤ T.slices.length) :
    Set.InjOn (T.pointAt s₀ j) (Set.Iio (T.cutWord j).length) := fun p hp q hq h => by
  have := congrArg Subtype.val h
  rw [T.val_pointAt s₀ hj hp, T.val_pointAt s₀ hj hq] at this
  exact (Prod.mk.inj this).2

/-- The short strands of a cut are the strands of its points. -/
theorem image_pointAt (s₀ : T.Strand) {j : ℕ} (hj : j ≤ T.slices.length) :
    T.pointAt s₀ j '' Set.Iio (T.cutWord j).length ⊆ {s | s.1.1 = j} := by
  rintro _ ⟨q, hq, rfl⟩
  rw [Set.mem_ofPred_eq, T.val_pointAt s₀ hj hq]

variable (P : Bundle R)

/-- The product of the word of a cut, on its short strands. -/
noncomputable def cutTree (s₀ : T.Strand) (j : ℕ) : (CompletedChordAlgebra R T.Strand)ˣ :=
  P.wordTree (wordLabel (T.pointAt s₀ j) (T.cutWord j))

/-- The product of the word of a cut lives on that cut. -/
theorem supportedOn_cutTree (s₀ : T.Strand) {j : ℕ} (hj : j ≤ T.slices.length) :
    SupportedOn R {s : T.Strand | s.1.1 = j} (T.cutTree P s₀ j).val := by
  refine (P.supportedOn_wordTree _).mono fun s hs => ?_
  rw [wordSupp_wordLabel, Finset.mem_coe] at hs
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hs
  exact T.image_pointAt s₀ hj ⟨q, Finset.mem_range.1 hq, rfl⟩

variable [Algebra ℚ R]

/-- The element of a level lives on the cut above it. -/
theorem supportedOn_levelValue (Φ : CompletedChordAlgebra R (Fin 3)) (j : Fin T.slices.length) :
    SupportedOn R {s : T.Strand | s.1.1 = (j : ℕ)} (T.levelValue Φ j) := by
  refine (supportedOn_pull _ _).mono fun s hs => ?_
  by_contra h
  exact hs (dif_neg fun hh => h hh.1)

/-- The element of a level is the value of its shape placed on the cut above it. -/
theorem placed_pointAt (s₀ : T.Strand) (Φ : CompletedChordAlgebra R (Fin 3))
    (j : Fin T.slices.length) :
    Bundle.placed Φ T.slices[j].shape (T.pointAt s₀ j) = T.levelValue Φ j := by
  have hw : T.slices[j].shape.width = (T.cutWord j).length :=
    (congrArg NonAssocWord.length (T.cutWord_above j)).symm
  have hinj : Set.InjOn (T.pointAt s₀ j) (Set.Iio T.slices[j].shape.width) :=
    hw ▸ T.injOn_pointAt s₀ j.2.le
  refine congrArg (fun f => pull R f _) (funext fun s => ?_)
  by_cases h : s.1.1 = (j : ℕ) ∧ s.1.2 < T.slices[j].shape.width
  · rw [dif_pos h, back_eq_some_iff hinj]
    exact Subtype.ext ((T.val_pointAt s₀ j.2.le (hw ▸ h.2)).trans (Prod.ext h.1.symm rfl))
  · rw [dif_neg h]
    refine Option.eq_none_iff_forall_ne_some.2 fun q hq => h ?_
    rw [back_eq_some_iff hinj] at hq
    rw [← hq, T.val_pointAt s₀ j.2.le (hw ▸ q.2)]
    exact ⟨rfl, q.2⟩

/-- The gluing of the short strands in the order of a reading, up to moves of the cuts of the
circles. -/
noncomputable def glueClass (w : Fin a ⊕ Fin c → List (ℕ × ℕ)) :
    CompletedChordAlgebra R T.Strand →ₗ[R] TangleSeries R a c :=
  TangleSeries.mk ∘ₗ glue R (T.piece w) T.turnAt

/-- **One level of the telescope.** -/
theorem map_levelValue (hread : ∀ w, T.IsReading w → T.glueClass w =
      (T.glueClass T.walk : CompletedChordAlgebra R T.Strand →ₗ[R] TangleSeries R a c))
    (φ : (CompletedChordAlgebra R (Fin 3))ˣ) (s₀ : T.Strand) (j : Fin T.slices.length)
    (X Q : CompletedChordAlgebra R T.Strand)
    (hX : ∀ x, SupportedOn R {s : T.Strand | s.1.1 = (j : ℕ) + 1} x → Commute x X)
    (hQ : ∀ x, SupportedOn R {s : T.Strand | s.1.1 = (j : ℕ)} x → Commute x Q) :
    T.glueClass T.walk
        (X * ((T.cutTree P s₀ j).val * T.levelValue (P.twisted φ).val j) * Q) =
      T.glueClass T.walk (X * (T.levelValue φ.val j * (T.cutTree P s₀ (j + 1)).val) * Q) := by
  obtain ⟨w, hw, hcut⟩ := T.exists_reading j
  obtain ⟨-, -, -, hcap, hcup⟩ := T.level_dirs j
  have hA : T.cutWord j = T.slices[j].shape.above := T.cutWord_above j
  have hB : T.cutWord (j + 1) = T.slices[j].shape.below := T.cutWord_below j
  have hva : ∀ q < T.slices[j].shape.above.length, (T.pointAt s₀ j q).1 = ((j : ℕ), q) :=
    fun q hq => T.val_pointAt s₀ j.2.le (hA ▸ hq)
  have hvb : ∀ q < T.slices[j].shape.below.length,
      (T.pointAt s₀ (j + 1) q).1 = ((j : ℕ) + 1, q) :=
    fun q hq => T.val_pointAt s₀ j.2 (hB ▸ hq)
  rw [← hread w hw, ← T.placed_pointAt s₀, ← T.placed_pointAt s₀, cutTree, cutTree, hA, hB,
    glueClass]
  refine P.map_level _ hw.piece_injective φ (hA ▸ T.injOn_pointAt s₀ j.2.le)
    (hB ▸ T.injOn_pointAt s₀ j.2) (fun m hm n hn h => ?_) (fun m hm hne => ?_) ?_ ?_ X Q
    (fun x hx => hQ x (hx.mono (hA ▸ T.image_pointAt s₀ j.2.le)))
    fun x hx => hX x (hx.mono (hB ▸ T.image_pointAt s₀ j.2))
  · have := congrArg (Prod.fst ∘ Subtype.val) h
    simp only [Function.comp_apply, hva m hm, hvb n hn] at this
    omega
  · exact joined_piece hw j hcut hm hne (hva m hm)
      (hvb _ (Level.Shape.simpleThrough_row hm hne).2.1)
  · intro t i hi e
    obtain ⟨n₁, n₂⟩ := T.nextPoint_cap j e
    have e2 := (Level.Shape.width_cap t i hi).2
    have hlt : i + 1 < T.slices[j].shape.below.length := by rw [e]; omega
    have v₁ := hvb i (by omega)
    have v₂ := hvb (i + 1) hlt
    have hd := hcap t i hi e
    cases hup : isUpAt u T.slices ((j : ℕ) + 1, i)
    · rw [hup, Bool.not_false] at hd
      refine Or.inr (hasCap_comp_glue hw.piece_injective (isCap_piece hw
        (by rw [v₂, v₁]; exact n₂ hd) (fun l _ hl => hcut l _ hl ?_)
        (by rw [v₂]; exact hd) (by rw [v₁]; exact hup)) _)
      exact ⟨(T.pointAt s₀ (j + 1) (i + 1)).2, Or.inl ⟨by rw [v₂], by rw [v₂]; exact hd⟩⟩
    · rw [hup, Bool.not_true] at hd
      refine Or.inl (hasCap_comp_glue hw.piece_injective (isCap_piece hw
        (by rw [v₁, v₂]; exact n₁ hup) (fun l _ hl => hcut l _ hl ?_)
        (by rw [v₁]; exact hup) (by rw [v₂]; exact hd)) _)
      exact ⟨(T.pointAt s₀ (j + 1) i).2, Or.inl ⟨by rw [v₁], by rw [v₁]; exact hup⟩⟩
  · intro t i hi e
    obtain ⟨n₁, n₂⟩ := T.nextPoint_cup j e
    have e1 := (Level.Shape.width_cup t i hi).1
    have hlt : i + 1 < T.slices[j].shape.above.length := by rw [e]; omega
    have v₁ := hva i (by omega)
    have v₂ := hva (i + 1) hlt
    have hd := hcup t i hi e
    cases hup : isUpAt u T.slices ((j : ℕ), i)
    · rw [hup, Bool.not_false] at hd
      refine Or.inr (hasCup_comp_glue hw.piece_injective (isCup_piece hw
        (by rw [v₁, v₂]; exact n₁ hup) (fun l _ hl => hcut l _ hl ?_)
        (by rw [v₁]; exact hup) (by rw [v₂]; exact hd)) _)
      exact ⟨(T.pointAt s₀ j i).2, Or.inr ⟨by rw [v₁], by rw [v₁]; exact hup⟩⟩
    · rw [hup, Bool.not_true] at hd
      refine Or.inl (hasCup_comp_glue hw.piece_injective (isCup_piece hw
        (by rw [v₂, v₁]; exact n₂ hd) (fun l _ hl => hcut l _ hl ?_)
        (by rw [v₂]; exact hd) (by rw [v₁]; exact hup)) _)
      exact ⟨(T.pointAt s₀ j (i + 1)).2, Or.inr ⟨by rw [v₂], by rw [v₂]; exact hd⟩⟩

/-- **The telescope.**  The values of the twisted associator are the values of the associator
with the inverse product of the top word above them and the product of the bottom word below. -/
theorem map_levels (hread : ∀ w, T.IsReading w → T.glueClass w =
      (T.glueClass T.walk : CompletedChordAlgebra R T.Strand →ₗ[R] TangleSeries R a c))
    (φ : (CompletedChordAlgebra R (Fin 3))ˣ) (s₀ : T.Strand) :
    T.glueClass T.walk (List.ofFn (T.levelValue (P.twisted φ).val)).prod =
      T.glueClass T.walk ((T.cutTree P s₀ 0)⁻¹.val * (List.ofFn (T.levelValue φ.val)).prod *
        (T.cutTree P s₀ T.slices.length).val) := by
  set A := List.ofFn (T.levelValue φ.val) with hA
  set B := List.ofFn (T.levelValue (P.twisted φ).val) with hB
  suffices H : ∀ k ≤ T.slices.length, T.glueClass T.walk B.prod = T.glueClass T.walk
      ((T.cutTree P s₀ 0)⁻¹.val * (A.take k).prod * (T.cutTree P s₀ k).val * (B.drop k).prod) by
    rw [H _ le_rfl, List.drop_eq_nil_of_le (by simp [hB]), List.prod_nil, mul_one,
      List.take_of_length_le (by simp [hA])]
  intro k
  induction k with
  | zero =>
    intro _
    rw [List.take_zero, List.prod_nil, mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      one_mul, List.drop_zero]
  | succ k ih =>
    intro hk
    rw [ih (by omega)]
    have hkA : k < A.length := by simp [hA]; omega
    have hkB : k < B.length := by simp [hB]; omega
    let j : Fin T.slices.length := ⟨k, hk⟩
    rw [List.take_succ_eq_append_getElem hkA, List.prod_append, List.prod_singleton,
      List.drop_eq_getElem_cons hkB, List.prod_cons]
    rw [show A[k] = T.levelValue φ.val j by simp [hA, j],
      show B[k] = T.levelValue (P.twisted φ).val j by simp [hB, j]]
    have key := T.map_levelValue P hread φ s₀ j ((T.cutTree P s₀ 0)⁻¹.val * (A.take k).prod)
      (B.drop (k + 1)).prod ?_ ?_
    · simp only [mul_assoc] at key ⊢
      exact key
    · intro x hx
      refine Commute.mul_right (Commute.units_inv_right ?_)
        (Commute.list_prod_right _ _ fun y hy => ?_)
      · exact commute_of_supportedOn_of_disjoint (Set.disjoint_left.2 fun s h₁ h₂ => by
          simp only [Set.mem_ofPred_eq] at h₁ h₂; omega) hx
          (T.supportedOn_cutTree P s₀ (Nat.zero_le _))
      · obtain ⟨i, hi, rfl⟩ := List.mem_take_iff_getElem.1 hy
        simp only [hA, List.getElem_ofFn]
        exact commute_of_supportedOn_of_disjoint (Set.disjoint_left.2 fun s h₁ h₂ => by
          simp only [Set.mem_ofPred_eq, j] at h₁ h₂; simp at hi; omega) hx
          (T.supportedOn_levelValue _ _)
    · intro x hx
      refine Commute.list_prod_right _ _ fun y hy => ?_
      obtain ⟨i, hi, rfl⟩ := List.mem_drop_iff_getElem.1 hy
      simp only [hB, List.getElem_ofFn]
      exact commute_of_supportedOn_of_disjoint (Set.disjoint_left.2 fun s h₁ h₂ => by
        simp only [Set.mem_ofPred_eq, j] at h₁ h₂; omega) hx (T.supportedOn_levelValue _ _)

end TangleDiagram

end StandardForms.AssociatorIndependence
