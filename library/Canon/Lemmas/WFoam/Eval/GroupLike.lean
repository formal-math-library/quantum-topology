import Canon.Lemmas.WFoam.Eval.Value
import Canon.Lemmas.WFoam.StrandMap.Coproduct
import Canon.Lemmas.WFoam.ArrowOnSkeleton
import Canon.WFoam.Expansion

/-!
# Group-like values

A series on strands inserted in a frame has as coproduct the inserted coproduct: removing
arrows from the filled frame is filling it with the diagram without these arrows. So the
value of a foam diagram is group-like when the series of all its boxes are.

## Main results

* `WFoamB.StrandDiagram.skeleton_fillIn`, `WFoamB.ArrowSpace.of_removeChords_fillIn`,
  `WFoamB.ArrowSpace.split_fillIn`.
* `WFoamB.ArrowSpace.isGroupLike_of_fillSeries`.
* `WFoamB.ArrowAlgebra.isGroupLike_boxProd`, `WFoamB.ArrowSpace.isGroupLike_of_value`.
-/

open scoped TensorProduct

namespace WFoamB

open Diagram

namespace ArrowAlgebra

variable {K : Type*} [Field K] {ι₂ ι₁ : Type} [Fintype ι₂] [Fintype ι₁]

theorem component_zero_placeSeries {k n : ℕ} (f : Fin k → Fin n) (hf : Function.Injective f)
    {X : Series K k} (hX : GradedCompletion.component (degreePart K k) 0 X = 1) :
    GradedCompletion.component (degreePart K n) 0 (placeSeries K f hf X) = 1 := by
  rw [component_placeSeries, hX, map_one]

/-- The product of boxes with leading term `1` has leading term `1`. -/
theorem component_zero_boxProd {n : ℕ} (e : BoxSlot ι₂ ι₁ ↪ Fin n) {X₂ : ι₂ → Series K 2}
    {X₁ : ι₁ → Series K 1} (h₂ : ∀ i, GradedCompletion.component (degreePart K 2) 0 (X₂ i) = 1)
    (h₁ : ∀ i, GradedCompletion.component (degreePart K 1) 0 (X₁ i) = 1) :
    GradedCompletion.component (degreePart K n) 0 (boxProd e X₂ X₁) = 1 := by
  refine Finset.noncommProd_induction _ _ _
    (fun X => GradedCompletion.component (degreePart K n) 0 X = 1) (fun X Y hX hY => ?_)
    GradedCompletion.component_zero_one fun a _ => ?_
  · rw [GradedCompletion.component_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hX,
      hY, one_mul]
  · rcases a with a | a
    · exact component_zero_placeSeries _ _ (h₂ a)
    · exact component_zero_placeSeries _ _ (h₁ a)

/-- The product of group-like boxes is group-like. -/
theorem isGroupLike_boxProd [CharZero K] {n : ℕ} (e : BoxSlot ι₂ ι₁ ↪ Fin n)
    {X₂ : ι₂ → Series K 2} {X₁ : ι₁ → Series K 1} (h₂ : ∀ i, StrandWords.IsGroupLike (X₂ i))
    (h₁ : ∀ i, StrandWords.IsGroupLike (X₁ i)) :
    StrandWords.IsGroupLike (boxProd e X₂ X₁) := by
  refine Finset.noncommProd_induction _ _ _ StrandWords.IsGroupLike
    (fun X Y hX hY => hX.mul hY) StrandWords.isGroupLike_one fun a _ => ?_
  rcases a with a | a
  · exact (h₂ a).placeSeries _
  · exact (h₁ a).placeSeries _

end ArrowAlgebra

namespace StrandDiagram

/-- Filling a frame keeps its skeleton. -/
theorem skeleton_fillIn {n : ℕ} (F : Diagram Unit) (D : StrandDiagram n) {τ : Type} :
    ((D.fillIn F).skeleton : Diagram τ) = F.skeleton := by
  unfold fillIn Diagram.skeleton Diagram.reword
  simp only [ends_mk, vertices_mk, caps_mk, strands_mk, loops_mk, List.map_map,
    Function.comp_def]
  have key : ∀ v : List Mark, (v.flatMap (slotWord fun i => (D.1 i).map endMark)).filter
      (fun x => decide (x = Mark.wen)) = v.filter fun x => decide (x = Mark.wen) := by
    intro v
    induction v with
    | nil => rfl
    | cons z v ih =>
      rw [List.flatMap_cons, List.filter_append, ih]
      rcases ArrowFlow.mark_cases z with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
      · change (if h : i < n then _ else []).filter _ ++ _ = _
        split_ifs <;> simp [endMark_ne_wen, List.filter_map, Function.comp_def,
          show Mark.over i ≠ Mark.wen from fun h => by cases h]
      · simp [slotWord, show Mark.under i ≠ Mark.wen from fun h => by cases h]
      · simp [slotWord]
  simp only [key]

end StrandDiagram

namespace ArrowSpace

open ArrowAlgebra StrandWords

variable {K : Type*} [Field K] (o : Bool) {n : ℕ}

/-- Removing arrows from a filled frame is filling it with fewer arrows. -/
theorem of_removeChords_fillIn {F : Diagram Unit} (hF : F.IsFrame n) (D : StrandDiagram n)
    (cs : List ℕ) :
    of K o (removeChords cs (D.fillIn F)) =
      fill K o F (wordClass K (keep (fun a => decide (a ∉ cs))
        fun i => FreeMonoid.ofList (D.1 i))) := by
  set w := keep (fun a => decide (a ∉ cs)) fun i => FreeMonoid.ofList (D.1 i) with hw
  have hc : Complete w := by
    refine ⟨?_, fun a => ?_⟩
    · rw [hw, letters_keep]
      exact D.2.nodup.filter _
    · rw [hw, letters_keep, List.mem_filter, List.mem_filter]
      refine and_congr ?_ Iff.rfl
      change Sum.inl a ∈ ArrowWord.ends D.1 ↔ Sum.inr a ∈ ArrowWord.ends D.1
      rw [D.2.mem_ends, D.2.mem_ends]
      rfl
  have hv := isValid_number hc
  rw [wordClass_eq_of_rename K hc (number w) hv, fill_of K o hF]
  set E := StrandDiagram.ofWord (ArrowWord.rename (number w) (toLists w)) with hE
  refine (of_eq_of_restrict o (StrandDiagram.valid_fillIn hF D)
    (StrandDiagram.valid_fillIn hF E) cs (number w) ?_).symm
  unfold StrandDiagram.fillIn
  rw [← reword_eq, Diagram.reword_reword, chords_reword]
  refine Diagram.reword_congr (fun v hmem => ?_) _
  clear hmem
  induction v with
  | nil => rfl
  | cons z v ih =>
    rw [List.flatMap_cons, List.flatMap_cons, Mark.restrict_append, ih]
    congr 1
    rcases ArrowFlow.mark_cases z with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
    · change (if h : i < n then _ else []) = Mark.restrict cs (number w) (if h : i < n then _ else [])
      split_ifs with hi
      · rw [hE, StrandDiagram.ofWord_val hv]
        unfold ArrowWord.rename Mark.restrict
        rw [hw, toLists_keep, List.filter_map, List.map_map, List.map_map]
        rw [List.filter_congr (q := Mark.survives cs ∘ endMark) fun x _ => by
          cases x <;> simp only [Function.comp_apply, endMark, Sum.elim_inl, Sum.elim_inr,
            Mark.survives_over, Mark.survives_under, id] <;> exact decide_eq_decide.2 Iff.rfl]
        exact List.map_congr_left fun x _ => (map_endMark _ x).symm
      · rfl
    · rfl
    · simp [Mark.restrict, slotWord, Mark.map]

/-- The coproduct of a filled frame is the filled coproduct. -/
theorem split_fillIn {F : Diagram Unit} (hF : F.IsFrame n) (D : StrandDiagram n) (p : ℕ) :
    split K o p (D.fillIn F) = TensorProduct.map (fill K o F) (fill K o F)
      (TensorProduct.map (degreeProj K n p) LinearMap.id (comul K n (ArrowAlgebra.of K D))) := by
  classical
  rw [comul_of, map_sum, map_sum, split, StrandDiagram.chords_fillIn,
    Finset.powersetCard_eq_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [Finset.mem_powerset] at hT
  rw [TensorProduct.map_tmul, LinearMap.id_apply]
  have hd : wordClass K (keep (inSet T) fun i => FreeMonoid.ofList (D.1 i)) ∈
      degreePart K n T.card := by
    have h := cls_mem_degreePart (K := K) (S := T)
      (x := MonoidAlgebra.single (keep (inSet T) fun i => FreeMonoid.ofList (D.1 i)) 1)
      (Submodule.subset_span ⟨_, letters_keep_inSet (letters_diagram D) hT, rfl⟩)
    rwa [cls_single, one_smul] at h
  rw [degreeProj_of_mem hd]
  split_ifs with hp
  · rw [TensorProduct.map_tmul, of_removeChords_fillIn o hF, of_removeChords_fillIn o hF]
    have hl : ∀ x ∈ StrandWords.letters fun i => FreeMonoid.ofList (D.1 i),
        Sum.elim id id x < D.degree := fun x hx => by
      rw [← Multiset.mem_coe, letters_diagram D, mem_endsOf] at hx
      exact Finset.mem_range.1 hx
    congr 2 <;> congr 1 <;> refine keep_congr fun x hx => decide_eq_decide.2 ?_
    · simp [hl x hx]
    · simp [hl x hx]
  · rw [TensorProduct.zero_tmul, map_zero]

/-- A series on strands with leading term `1` and group-like, inserted in a frame, is
group-like. -/
theorem isGroupLike_of_fillSeries {F : Diagram Unit} (hF : F.IsFrame n) {X : Series K n}
    (hX : StrandWords.IsGroupLike X)
    (h0 : GradedCompletion.component (degreePart K n) 0 X = 1)
    {s : (foamSig o).Kind} (hs : IsOnSkeleton o s F) {x : ∀ m, ArrowSpace K o s m}
    (hx : ∀ m, (x m).1 = fillSeries K o F X m) : IsGroupLike K o x := by
  classical
  refine ⟨⟨(1 : StrandDiagram n).fillIn F, StrandDiagram.valid_fillIn hF _, ?_, ?_, ?_⟩, ?_⟩
  · exact List.eq_nil_of_length_eq_zero ((StrandDiagram.chords_fillIn F _).trans (StrandDiagram.degree_empty n))
  · cases o <;> simpa only [IsOnSkeleton, StrandDiagram.skeleton_fillIn] using hs
  · rw [hx, fillSeries, h0, ← fill_of K o hF]
    congr 1
  have hrep : ∀ m, ∃ c : StrandDiagram n →₀ K, (∀ D ∈ c.support, D.degree = m) ∧
      Finsupp.linearCombination K (ArrowAlgebra.of K) c =
        GradedCompletion.component (degreePart K n) m X := fun m => by
    have h := GradedCompletion.component_mem (𝒜 := degreePart K n) m X
    rw [degreePart] at h
    refine Submodule.span_induction (p := fun y _ => ∃ c : StrandDiagram n →₀ K,
      (∀ D ∈ c.support, D.degree = m) ∧ Finsupp.linearCombination K (ArrowAlgebra.of K) c = y)
      ?_ ⟨0, by simp⟩ ?_ ?_ h
    · rintro _ ⟨D, hD, rfl⟩
      exact ⟨Finsupp.single D 1, fun E hE => by
        rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hE)]; exact hD, by simp⟩
    · rintro _ _ _ _ ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
      exact ⟨c + c', fun E hE => (Finset.mem_union.1 (Finsupp.support_add hE)).elim (hc E) (hc' E),
        map_add _ _ _⟩
    · rintro r _ _ ⟨c, hc, rfl⟩
      exact ⟨r • c, fun E hE => hc E (Finsupp.support_smul hE), map_smul _ _ _⟩
  choose c hc hcX using hrep
  refine ⟨fun m => (c m).mapDomain fun D => D.fillIn F, fun m => ?_, fun m d hd => ?_,
    fun p q => ?_⟩
  · rw [hx, fillSeries, ← hcX]
    change mk K o (Finsupp.mapDomain (fun D => StrandDiagram.fillIn F D) (c m)) = _
    induction c m using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, map_add, map_add, ha, hb]
    | single D r =>
      rw [Finsupp.mapDomain_single, Finsupp.linearCombination_single, map_smul,
        fill_of K o hF, ArrowSpace.of, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  · obtain ⟨D, hD, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hd)
    rw [StrandDiagram.chords_fillIn]
    exact hc m D hD
  · change (Finsupp.mapDomain (fun D => StrandDiagram.fillIn F D) (c (p + q))).sum
      (fun d r => r • split K o p d) = _
    rw [Finsupp.sum_mapDomain_index (h := fun d r => r • split K o p d)
      (fun _ => zero_smul K _) fun _ _ _ => add_smul _ _ _]
    simp only [split_fillIn o hF, ← map_smul]
    rw [← map_finsuppSum, ← map_finsuppSum, ← map_finsuppSum]
    simp only [← Finsupp.linearCombination_apply]
    rw [hcX, hX, map_sum, map_sum, Finset.sum_eq_single (p, q)]
    · rw [TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
        degreeProj_of_mem (GradedCompletion.component_mem _ _), if_pos rfl, hx, hx]
      rfl
    · intro ij hij hne
      rw [TensorProduct.map_tmul, degreeProj_of_mem (GradedCompletion.component_mem _ _),
        if_neg, TensorProduct.zero_tmul, map_zero]
      intro h
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      exact hne (Prod.ext h (by omega))
    · intro h
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 rfl : (p, q) ∈ Finset.antidiagonal (p + q)) h

/-- The skeleton of a frame of sites is the skeleton of the diagram. -/
theorem skeleton_frameWith {σ τ : Type} (ψ : Site → List (Fin n)) (d : Diagram σ) :
    ((d.frameWith ψ).skeleton : Diagram τ) = d.skeleton := by
  have hf : ∀ (a : Site), (siteWord ψ a).filter (fun x => decide (x = Mark.wen)) =
      if a = Sum.inl Mark.wen then [Mark.wen] else [] := by
    intro a
    rcases a with x | ε
    · by_cases hx : x = Mark.wen <;> simp [siteWord, hx, List.filter_map, Function.comp_def,
        show ∀ i : ℕ, Mark.over i ≠ Mark.wen from fun i h => by cases h]
    · simp [siteWord, List.filter_map, Function.comp_def,
        show ∀ i : ℕ, Mark.over i ≠ Mark.wen from fun i h => by cases h]
  have key : ∀ v : List Mark, ((v.map Sum.inl).flatMap (siteWord ψ)).filter
      (fun x => decide (x = Mark.wen)) = v.filter fun x => decide (x = Mark.wen) := by
    intro v
    induction v with
    | nil => rfl
    | cons z v ih =>
      rw [List.map_cons, List.flatMap_cons, List.filter_append, ih, hf]
      by_cases hz : z = Mark.wen <;> simp [hz]
  unfold Diagram.skeleton frameWith
  simp only [ends_mk, vertices_mk, caps_mk, strands_mk, loops_mk, List.map_map,
    Function.comp_def]
  congr 1
  · refine List.map_congr_left fun s _ => ?_
    simp [strandSites, hf, key, List.filter_append]
  · simp [key]

variable [CharZero K]

/-- The value of a valid diagram is group-like when every box series is group-like with
leading term `1`. -/
theorem isGroupLike_of_value (X : BoxValues K) {d : Diagram Bool} (hd : d.Valid)
    (h₂ : ∀ i, StrandWords.IsGroupLike (X.two d i))
    (h₁ : ∀ i, StrandWords.IsGroupLike (X.one d i))
    (h₂0 : ∀ i, GradedCompletion.component (degreePart K 2) 0 (X.two d i) = 1)
    (h₁0 : ∀ i, GradedCompletion.component (degreePart K 1) 0 (X.one d i) = 1)
    {s : (foamSig o).Kind} (hs : IsOnSkeleton o s d.skeleton) {x : ∀ m, ArrowSpace K o s m}
    (hx : ∀ m, (x m).1 = value K o X d m) : IsGroupLike K o x := by
  classical
  refine isGroupLike_of_fillSeries o (IsLabelling.isFrame
      (hd.isLabelling_slotAt.map (Fintype.equivFin _)))
    (isGroupLike_boxProd _ h₂ h₁) (component_zero_boxProd _ h₂0 h₁0) ?_ hx
  have hsk : ∀ {τ : Type}, ((d.skeleton : Diagram Unit).skeleton : Diagram τ) = d.skeleton := by
    intro τ
    simp [Diagram.skeleton, List.map_map, List.filter_filter, Function.comp_def]
  cases o <;> simpa only [IsOnSkeleton, skeleton_frameWith, hsk] using hs

end ArrowSpace

end WFoamB
