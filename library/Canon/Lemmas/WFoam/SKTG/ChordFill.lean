import Canon.Lemmas.WFoam.SKTG.AlphaRelators
import Canon.Lemmas.WFoam.Eval.CableFrame
import Canon.Lemmas.WFoam.Eval.Series

/-!
# Chord diagrams drawn in frames

A frame whose skeleton is that of a knotted trivalent graph carries the diagrams on strands as
chord diagrams, each arrow read as a chord. Under `α` the class of a combination drawn in a
frame is the frame filled with the sum over all directions of the chords. Insertion puts two
frames together and takes the side by side union in the slots, the unzip cables the slots of
the edge. So a sequence of classes drawn in frames is followed through these two operations by
the series of arrows that it gives under `α`.

## Main definitions

* `WFoamB.StrandDiagram.flipDirs`: some of the arrows turned round.
* `WFoamB.ChordSpace.fillChord`, `WFoamB.ChordSpace.sumDirs`: drawing in a frame, and the sum
  over all directions.
* `WFoamB.ChordSpace.HasSeries`: a sequence of classes drawn in a frame with a given image.

## Main results

* `WFoamB.ChordSpace.HasSeries.insert`, `WFoamB.ChordSpace.HasSeries.unzip`: the operations.
* `WFoamB.ChordSpace.HasSeries.mk_alphaLin`: the image under `α`.
-/

namespace WFoamB

open Diagram
open IsFoamOf (toFoam foamType)
open SKTG (Unzippable unzipWith flipMark Insertable)

namespace StrandDiagram

variable {n m p q : ℕ}

/-- The end of an arrow after the arrows in `T` are turned round. -/
def flipEnd (T : Finset ℕ) : ℕ ⊕ ℕ → ℕ ⊕ ℕ
  | Sum.inl a => if a ∈ T then Sum.inr a else Sum.inl a
  | Sum.inr a => if a ∈ T then Sum.inl a else Sum.inr a

theorem endMark_flipEnd (T : Finset ℕ) (z : ℕ ⊕ ℕ) :
    endMark (flipEnd T z) = flipMark T (endMark z) := by
  rcases z with a | a <;> by_cases h : a ∈ T <;> simp [flipEnd, endMark, flipMark, h]

theorem ends_flipEnd_perm (T : Finset ℕ) (D : StrandDiagram n) :
    (ArrowWord.ends fun i => (D.1 i).map (flipEnd T)).Perm
      ((List.range D.degree).flatMap fun a => [Sum.inl a, Sum.inr a]) := by
  unfold ArrowWord.ends
  rw [← List.map_flatMap]
  refine (D.2.map (flipEnd T)).trans ?_
  rw [List.map_flatMap]
  refine List.Perm.flatMap_left _ fun a _ => ?_
  by_cases h : a ∈ T
  · simpa [flipEnd, h] using List.Perm.swap _ _ _
  · simp [flipEnd, h]

/-- The arrows numbered in `T` turned round. -/
def flipDirs (T : Finset ℕ) (D : StrandDiagram n) : StrandDiagram n :=
  ⟨fun i => (D.1 i).map (flipEnd T), (ArrowWord.isValid_of_perm (ends_flipEnd_perm T D)).2⟩

theorem degree_flipDirs (T : Finset ℕ) (D : StrandDiagram n) :
    (flipDirs T D).degree = D.degree :=
  (ArrowWord.isValid_of_perm (ends_flipEnd_perm T D)).1

/-- Turning arrows round in a frame exchanges their marks. -/
theorem fillIn_flipDirs (T : Finset ℕ) (F : Diagram Unit) (D : StrandDiagram n) :
    (flipDirs T D).fillIn F = (D.fillIn F).mapMarks (flipMark T) := by
  unfold fillIn
  rw [degree_flipDirs, mapMarks_eq_reword, Diagram.reword_reword, Diagram.chords_reword]
  refine Diagram.reword_congr (fun w _ => ?_) _
  rw [List.map_flatMap]
  refine List.flatMap_congr fun z _ => ?_
  rcases ArrowFlow.mark_cases z with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
  · change (if h : i < n then _ else []) = (if h : i < n then _ else []).map _
    split_ifs
    · simp only [flipDirs, List.map_map]
      exact List.map_congr_left fun e _ => endMark_flipEnd T e
    · rfl
  · rfl
  · rfl

/-- Directions of two diagrams side by side. -/
theorem flipDirs_tensor (T : Finset ℕ) (D : StrandDiagram p) (E : StrandDiagram q)
    {T₁ T₂ : Finset ℕ} (h₁ : ∀ a < D.degree, a ∈ T ↔ a ∈ T₁)
    (h₂ : ∀ a < E.degree, a + D.degree ∈ T ↔ a ∈ T₂) :
    flipDirs T (D.tensor E) = (flipDirs T₁ D).tensor (flipDirs T₂ E) := by
  apply Subtype.ext
  change (fun i => ((D.tensor E).1 i).map (flipEnd T)) = _
  rw [tensor_val, tensor_val, degree_flipDirs]
  funext i
  induction i using Fin.addCases with
  | left i =>
    simp only [Fin.addCases_left, flipDirs]
    refine List.map_congr_left fun z hz => ?_
    have h := ArrowWord.IsValid.lt D.2 hz
    rcases z with a | a <;> simp [flipEnd, h₁ a h]
  | right i =>
    simp only [Fin.addCases_right, flipDirs, List.map_map]
    refine List.map_congr_left fun z hz => ?_
    have h := ArrowWord.IsValid.lt E.2 hz
    rcases z with a | a <;> by_cases ha : a ∈ T₂ <;>
      simp [flipEnd, Function.comp_apply, h₂ a h, ha]

/-- The slot words of a union on the marks of the first frame. -/
theorem slots_tensor_of_mem {F : Diagram Unit} (hF : F.IsFrame p) (D : StrandDiagram p)
    (E : StrandDiagram q) {x : Mark} (hx : x ∈ F.marks) :
    slots (D.tensor E) x = slots D x := by
  by_cases hw : x = Mark.wen
  · subst hw; rfl
  · obtain ⟨i, rfl⟩ := hF.eq_over hx hw
    change (if h : i.1 < p + q then _ else []) = if h : i.1 < p then _ else []
    rw [dif_pos (by omega), dif_pos i.2, tensor_val,
      show (⟨i.1, by omega⟩ : Fin (p + q)) = Fin.castAdd q i from rfl]
    simp only [Fin.addCases_left]

/-- Insertion of two filled frames is the filled insertion. -/
theorem fillIn_insert {F₁ F₂ : Diagram Unit} (h₁ : F₁.IsFrame p) (ε : End)
    (hε : (F₁.strandAt ε).isSome) (hi : Insertable F₂) (D : StrandDiagram p)
    (E : StrandDiagram q) :
    SKTG.insert ε (D.fillIn F₁) (E.fillIn F₂) = (D.tensor E).fillIn (SKTG.insert ε F₁ F₂) := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hε
  have hs' : (D.fillIn F₁).strandAt ε = some (s.1, s.2.1.flatMap (slots D), s.2.2) := by
    rw [fillIn, strandAt_reword, hs]
    rfl
  have hi' : Insertable (E.fillIn F₂) := by
    refine ⟨hi.1, ?_⟩
    rw [fillIn, isOut_reword, isOut_reword]
    exact hi.2
  have hb : (E.fillIn F₂).isOut (End.tangle 0) = F₂.isOut (End.tangle 0) := by
    rw [fillIn, isOut_reword]
  have hmem : s ∈ F₁.strands := List.mem_of_find?_eq_some hs
  have hw : s.2.1.flatMap (slots D) = s.2.1.flatMap (slots (D.tensor E)) :=
    List.flatMap_congr fun x hx => (slots_tensor_of_mem h₁ D E (mem_marks_of_mem_words
      (List.mem_append_left _ (List.mem_map.2 ⟨s, hmem, rfl⟩)) hx)).symm
  simp only [SKTG.insert, hs, hs', if_pos hi, if_pos hi', hb]
  rw [← fillIn_juxt h₁ D E, show (D.fillIn F₁).ends = F₁.ends from rfl, hw]
  set J := Diagram.juxt F₁ F₂
  have hfind : J.strands.find? (fun t : Strand => t.1 = ε ∨ t.2.2 = ε) = some s := by
    simp only [J, Diagram.juxt, strands_mk, List.find?_append]
    rw [show F₁.strands.find? (fun t : Strand => t.1 = ε ∨ t.2.2 = ε) = some s from hs]
    rfl
  have hJ : ((D.tensor E).fillIn J).strands.erase
      (s.1, s.2.1.flatMap (slots (D.tensor E)), s.2.2) =
      (J.strands.erase s).map fun t => (t.1, t.2.1.flatMap (slots (D.tensor E)), t.2.2) := by
    rw [fillIn, strands_reword]
    exact (map_erase_of_find? (fun t : Strand => (t.1, t.2.1.flatMap (slots (D.tensor E)), t.2.2))
      (fun t : Strand => decide (t.1 = ε ∨ t.2.2 = ε)) J.strands s hfind).symm
  rw [hJ]
  set i : ℕ := if F₂.isOut (End.tangle 0) then 1 else 0
  set new := (s.1, ([] : List Mark), End.tangle (F₁.ends + i)) ::
    (End.tangle (F₁.ends + (1 - i)), s.2.1, s.2.2) :: J.strands.erase s
  have e : ((D.tensor E).fillIn J).setStrands
      ((s.1, [], End.tangle (F₁.ends + i)) ::
        (End.tangle (F₁.ends + (1 - i)), s.2.1.flatMap (slots (D.tensor E)), s.2.2) ::
          (J.strands.erase s).map fun t => (t.1, t.2.1.flatMap (slots (D.tensor E)), t.2.2)) =
      (D.tensor E).fillIn (J.setStrands new) := by
    simp [fillIn, Diagram.reword, setStrands, new]
  rw [e, fillIn, fillIn, fuse_reword _ _ (fun _ _ => List.flatMap_append),
    fuse_reword _ _ (fun _ _ => List.flatMap_append), setEnds_reword]

/-- An unzip of a filled frame is the filled unzip. -/
theorem fillIn_unzipWith (v v' : ℕ) (w₀ w₁ : List Mark) (d : Diagram Unit)
    (E : StrandDiagram n) :
    E.fillIn (unzipWith v v' w₀ w₁ d) =
      unzipWith v v' (w₀.flatMap (slots E)) (w₁.flatMap (slots E)) (E.fillIn d) := by
  unfold fillIn
  cases hs : d.strandFrom (End.leg v 0) with
  | none =>
    rw [unzipWith, unzipWith, hs, strandFrom_reword, hs]
    rfl
  | some s =>
    have hs' := hs
    unfold Diagram.strandFrom at hs'
    have ex := map_erase_of_find? (fun t : Strand => (t.1, t.2.1.flatMap (slots E), t.2.2))
      (fun t : Strand => decide (t.1 = End.leg v 0)) d.strands s hs'
    rw [unzipWith, unzipWith, hs, strandFrom_reword, hs]
    simp only [Option.map_some, strands_reword]
    rw [← ex]
    set new := (End.leg v 1, w₀, End.leg v' 2) :: (End.leg v 2, w₁, End.leg v' 1) ::
      d.strands.erase s
    have e : (d.reword (fun w => w.flatMap (slots E)) (List.replicate E.degree ())).setStrands
        ((End.leg v 1, w₀.flatMap (slots E), End.leg v' 2) ::
          (End.leg v 2, w₁.flatMap (slots E), End.leg v' 1) ::
            (d.strands.erase s).map fun t => (t.1, t.2.1.flatMap (slots E), t.2.2)) =
        (d.setStrands new).reword (fun w => w.flatMap (slots E))
          (List.replicate E.degree ()) := by
      simp [Diagram.reword, setStrands, new]
    rw [e, fuse_reword _ _ (fun _ _ => List.flatMap_append),
      fuse_reword _ _ (fun _ _ => List.flatMap_append),
      fuse_reword _ _ (fun _ _ => List.flatMap_append),
      fuse_reword _ _ (fun _ _ => List.flatMap_append), mapEnds_reword]
    rfl

end StrandDiagram

namespace ChordSpace

open StrandDiagram ArrowAlgebra
open GradedCompletion (component)

variable (K : Type*) [Field K] {n m p q : ℕ}

/-- A frame on the skeleton of a knotted trivalent graph. -/
def IsChordFrame (F : Diagram Unit) (n : ℕ) : Prop :=
  F.IsFrame n ∧ F.caps = 0 ∧ Mark.wen ∉ F.marks ∧ (F.ends = 1 ∨ F.ends = 2)

theorem IsChordFrame.isChordDiagram {F : Diagram Unit} (hF : IsChordFrame F n)
    (D : StrandDiagram n) : ChordRel.IsChordDiagram (D.fillIn F) := by
  refine ⟨valid_fillIn hF.1 D, hF.2.1, fun h => ?_, hF.2.2.2⟩
  rw [StrandDiagram.fillIn, Diagram.marks_reword', List.mem_flatMap] at h
  obtain ⟨x, hx, hx'⟩ := h
  obtain ⟨i, rfl⟩ := hF.1.eq_over hx fun e => hF.2.2.1 (e ▸ hx)
  change Mark.wen ∈ (if h : i.1 < n then _ else []) at hx'
  rw [dif_pos i.2] at hx'
  obtain ⟨e, -, he⟩ := List.mem_map.1 hx'
  exact endMark_ne_wen e he

/-- Combinations of diagrams on strands as chord diagrams in a frame. -/
noncomputable def fillChord (F : Diagram Unit) : (StrandDiagram n →₀ K) →ₗ[K] Raw K :=
  Finsupp.linearCombination K fun D => of K (D.fillIn F)

/-- The sum over all ways to direct the arrows. -/
noncomputable def sumDirs : (StrandDiagram n →₀ K) →ₗ[K] ArrowAlgebra K n :=
  Finsupp.linearCombination K fun D =>
    ∑ T ∈ (Finset.range D.degree).powerset, ArrowAlgebra.of K (flipDirs T D)

/-- The union side by side, on combinations. -/
noncomputable def tensorComb :
    (StrandDiagram p →₀ K) →ₗ[K] (StrandDiagram q →₀ K) →ₗ[K] (StrandDiagram (p + q) →₀ K) :=
  Finsupp.linearCombination K fun D => Finsupp.linearCombination K fun E =>
    Finsupp.single (D.tensor E) 1

/-- The cabling along `f`, on combinations. -/
noncomputable def cableComb (f : Fin m → Fin n) :
    (StrandDiagram n →₀ K) →ₗ[K] (StrandDiagram m →₀ K) :=
  Finsupp.linearCombination K fun D =>
    ∑ L ∈ Finset.univ.filter (fun L : Fin D.degree ⊕ Fin D.degree → Fin m => IsLift f L D),
      Finsupp.single (liftTo f L D) 1

variable {K}

theorem sumDirs_tensorComb (x : StrandDiagram p →₀ K) (y : StrandDiagram q →₀ K) :
    sumDirs K (tensorComb K x y) = ArrowAlgebra.tensor K (sumDirs K x) (sumDirs K y) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | single D c =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single E e =>
      simp only [tensorComb, sumDirs, Finsupp.linearCombination_single, map_smul,
        LinearMap.smul_apply, map_sum, LinearMap.sum_apply, tensor_of, one_smul]
      rw [← Finset.smul_sum, smul_comm e c]
      congr 2
      rw [degree_tensor]
      rw [← Finset.sum_product']
      refine (Finset.sum_nbij' (fun T => ((Finset.range E.degree).filter fun a => a + D.degree ∈ T,
          (Finset.range D.degree).filter fun a => a ∈ T))
        (fun T => T.2 ∪ T.1.image (· + D.degree)) ?_ ?_ ?_ ?_ ?_)
      · exact fun T _ => Finset.mem_product.2
          ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _),
            Finset.mem_powerset.2 (Finset.filter_subset _ _)⟩
      · intro T hT
        simp only [Finset.mem_product, Finset.mem_powerset] at hT
        refine Finset.mem_powerset.2 (Finset.union_subset (hT.2.trans ?_) fun a ha => ?_)
        · exact Finset.range_mono (Nat.le_add_right _ _)
        · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
          have := Finset.mem_range.1 (hT.1 hb)
          exact Finset.mem_range.2 (by omega)
      · intro T hT
        have hT' := Finset.mem_powerset.1 hT
        ext a
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
        constructor
        · rintro (⟨-, h⟩ | ⟨b, ⟨-, h⟩, rfl⟩) <;> exact h
        · intro h
          have := Finset.mem_range.1 (hT' h)
          by_cases ha : a < D.degree
          · exact Or.inl ⟨ha, h⟩
          · exact Or.inr ⟨a - D.degree, ⟨by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩,
              by omega⟩
      · intro T hT
        simp only [Finset.mem_product, Finset.mem_powerset] at hT
        refine Prod.ext ?_ ?_
        · ext a
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
          constructor
          · rintro ⟨ha, h | ⟨b, hb, hab⟩⟩
            · have := Finset.mem_range.1 (hT.2 h)
              omega
            · obtain rfl : b = a := by omega
              exact hb
          · exact fun h => ⟨Finset.mem_range.1 (hT.1 h), Or.inr ⟨a, h, rfl⟩⟩
        · ext a
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
          constructor
          · rintro ⟨ha, h | ⟨b, hb, hab⟩⟩
            · exact h
            · omega
          · exact fun h => ⟨Finset.mem_range.1 (hT.2 h), Or.inl h⟩
      · intro T hT
        refine congrArg _ (flipDirs_tensor T D E (fun a ha => ?_) fun a ha => ?_)
        · simp [ha]
        · simp [ha]

theorem sumDirs_cableComb (f : Fin m → Fin n) (x : StrandDiagram n →₀ K) :
    sumDirs K (cableComb K f x) = cable K f (sumDirs K x) := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single D c =>
    simp only [cableComb, sumDirs, Finsupp.linearCombination_single, map_smul, map_sum, one_smul]
    congr 1
    rw [Finset.sum_congr rfl fun L hL => by rw [degree_liftTo (Finset.mem_filter.1 hL).2],
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [cable_of f _ (degree_flipDirs T D), liftSum]
    let σ : Fin D.degree ⊕ Fin D.degree → Fin D.degree ⊕ Fin D.degree := fun x =>
      if Sum.elim Fin.val Fin.val x ∈ T then x.swap else x
    have hσσ : ∀ x, σ (σ x) = x := by
      intro x
      rcases x with a | a <;> by_cases h : a.1 ∈ T <;> simp [σ, h]
    have hend : ∀ x, endOf (σ x) = flipEnd T (endOf x) := by
      intro x
      rcases x with a | a <;> by_cases h : a.1 ∈ T <;> simp [σ, h, endOf, flipEnd]
    have hat : ∀ (L : Fin D.degree ⊕ Fin D.degree → Fin m) (i : Fin n), ∀ z ∈ D.1 i,
        liftAt (L ∘ σ) (flipEnd T z) = liftAt L z := by
      intro L i z hz
      obtain ⟨x, rfl⟩ := exists_endOf_of_mem rfl hz
      rw [← hend, liftAt_endOf, liftAt_endOf, Function.comp_apply, hσσ]
    have hiff : ∀ L, IsLift f (L ∘ σ) (flipDirs T D) ↔ IsLift f L D := by
      intro L
      refine forall_congr' fun i => ?_
      change (∀ z ∈ (D.1 i).map (flipEnd T), _) ↔ _
      rw [List.forall_mem_map]
      exact forall₂_congr fun z hz => by rw [hat L i z hz]
    refine Finset.sum_nbij' (fun L => L ∘ σ) (fun L => L ∘ σ) ?_ ?_
      (fun L _ => funext fun x => congrArg L (hσσ x))
      (fun L _ => funext fun x => congrArg L (hσσ x)) ?_
    · exact fun L hL => Finset.mem_filter.2
        ⟨Finset.mem_univ _, (hiff L).2 (Finset.mem_filter.1 hL).2⟩
    · intro L hL
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (hiff _).1 ?_⟩
      rw [show (L ∘ σ) ∘ σ = L from funext fun x => congrArg L (hσσ x)]
      exact (Finset.mem_filter.1 hL).2
    · intro L hL
      have hL' := (Finset.mem_filter.1 hL).2
      refine congrArg _ (Subtype.ext ?_)
      change (fun i => ((liftTo f L D).1 i).map (flipEnd T)) = _
      rw [liftTo_val hL', liftTo_val ((hiff L).2 hL')]
      funext j
      change _ = ((D.1 (f j)).map (flipEnd T)).filter _
      rw [List.filter_map]
      refine congrArg _ (List.filter_congr fun z hz => ?_)
      rw [Function.comp_apply, hat L _ z hz]

/-- Insertion of classes drawn in frames. -/
theorem bin_fillChord {F₁ F₂ : Diagram Unit} (h₁ : IsChordFrame F₁ p) (h₂ : IsChordFrame F₂ q)
    (ε : End) (hε : (F₁.strandAt ε).isSome) (hi : Insertable F₂) (x : StrandDiagram p →₀ K)
    (y : StrandDiagram q →₀ K) :
    bin K (Sum.inl (Sum.inl ε)) (fillChord K F₁ x) (fillChord K F₂ y) =
      fillChord K (SKTG.insert ε F₁ F₂) (tensorComb K x y) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | single D c =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single E e =>
      simp only [fillChord, tensorComb, Finsupp.linearCombination_single, map_smul,
        LinearMap.smul_apply, one_smul]
      rw [bin_of K _ (h₁.isChordDiagram D) (h₂.isChordDiagram E), chordBinary, if_pos]
      · simp only [SKTG.glue, fillIn_insert h₁.1 ε hε hi D E]
        exact smul_comm _ _ _
      · refine ⟨?_, hi.1, ?_⟩
        · rw [fillIn, strandAt_reword, Option.isSome_map]
          exact hε
        · rw [fillIn, isOut_reword, isOut_reword]
          exact hi.2

/-- The unzip of a class drawn in a frame. -/
theorem aux_fillChord {F : Diagram Unit} (hF : IsChordFrame F n) {v v' : ℕ} {w : List Mark}
    (hs : F.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0))
    (hu : Unzippable v v' F) {f : Fin m → Fin n} {c₀ c₁ : Fin n → Fin m}
    (hfib : ∀ i j, f j = i ↔ j = c₀ i ∨ j = c₁ i)
    (hne : ∀ i : Fin n, Mark.over i.1 ∈ w → c₀ i ≠ c₁ i)
    (heq : ∀ i : Fin n, Mark.over i.1 ∉ w → c₀ i = c₁ i) (x : StrandDiagram n →₀ K) :
    aux K (Sum.inr (End.leg v 0)) (fillChord K F x) =
      fillChord K (unzipWith v v' (w.flatMap (renameSlots c₀)) (w.flatMap (renameSlots c₁))
        (F.reword (fun u => u.flatMap (renameSlots c₀)) (List.replicate m ())))
        (cableComb K f x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single D c =>
    simp only [fillChord, cableComb, Finsupp.linearCombination_single, map_smul, map_sum,
      one_smul]
    congr 1
    have hs' : (D.fillIn F).strandFrom (End.leg v 0) =
        some (End.leg v 0, w.flatMap (slots D), End.leg v' 0) := by
      rw [fillIn, strandFrom_reword, hs]
      rfl
    have hu' : Unzippable v v' (D.fillIn F) := by
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hu
      refine ⟨h1, h2, ?_, ?_, ?_, ?_⟩ <;>
        simp only [fillIn, isOut_reword, strandFrom_reword, Option.isSome_map] <;> assumption
    rw [aux_of K _ (hF.isChordDiagram D)]
    change (Submodule.Quotient.mk _ : ChordRel.Classes K) = _
    rw [ChordRel.mk_chordSum, ChordRel.evalTerms]
    simp only [chordUnary, chordUnzip, if_true, hs', chordUnzipFrom, true_and, if_pos hu',
      List.map_map]
    refine Eq.trans (congrArg List.sum (List.map_congr_left fun P _ => ?_))
      ((ArrowSpace.sum_liftTo_eq_sum_splitWord hF.1 (List.mem_of_find?_eq_some hs) hfib hne heq D
        fun a b => of K (unzipWith v v' a b (D.fillIn F))).symm.trans ?_)
    · simp [of, ChordRel.cls]
      rfl
    refine Finset.sum_congr rfl fun L hL => congrArg (of K) ?_
    have hL' := (Finset.mem_filter.1 hL).2
    rw [fillIn_unzipWith]
    have e : (liftTo f L D).fillIn
        (F.reword (fun w => w.flatMap (renameSlots c₀)) (List.replicate m ())) =
        F.reword (fun w => (w.flatMap (renameSlots c₀)).flatMap (slots (liftTo f L D)))
          (List.replicate D.degree ()) := by
      rw [fillIn, Diagram.reword_reword, degree_liftTo hL']
    rw [e]
    -- the unzip does not read the word of the edge
    have hcg : ∀ (d d' : Diagram Unit) t t', d.strandFrom (End.leg v 0) = some t →
        d'.strandFrom (End.leg v 0) = some t' →
        d.setStrands (d.strands.erase t) = d'.setStrands (d'.strands.erase t') →
        ∀ a b, unzipWith v v' a b d = unzipWith v v' a b d' := by
      intro d d' t t' ht ht' h a b
      have key : ∀ (d : Diagram Unit) (t : Strand), d.strandFrom (End.leg v 0) = some t →
          unzipWith v v' a b d = unzipWith v v' a b
            (d.setStrands ((End.leg v 0, [], End.leg v 0) :: d.strands.erase t)) := by
        intro d t ht
        unfold unzipWith
        rw [ht]
        simp [Diagram.strandFrom, setStrands]
      rw [key d t ht, key d' t' ht']
      have h' := congrArg (fun X : Diagram Unit =>
        X.setStrands ((End.leg v 0, [], End.leg v 0) :: X.strands)) h
      simpa [setStrands] using congrArg (unzipWith v v' a b) h'
    refine (hcg _ _ _ _ (by rw [strandFrom_reword, hs]; rfl)
      (by rw [fillIn, strandFrom_reword, hs]; rfl) ?_ _ _).symm
    have hfind : F.strands.find? (fun t : Strand => decide (t.1 = End.leg v 0)) =
        some (End.leg v 0, w, End.leg v' 0) := hs
    have this := ArrowSpace.erase_fillIn_renameSlots hF.1 hs hfib heq hL'
    have e₁ := fun φ : List Mark → List Mark => map_erase_of_find?
      (fun t : Strand => (t.1, φ t.2.1, t.2.2))
      (fun t : Strand => decide (t.1 = End.leg v 0)) F.strands _ hfind
    simp only [Diagram.reword, setStrands, strands_mk] at this
    rw [e₁ (fun u => (u.flatMap (renameSlots c₀)).flatMap (slots (liftTo f L D))),
      e₁ (fun u => u.flatMap (slots D))] at this
    simpa [fillIn, Diagram.reword, setStrands] using this

/-- A sequence of classes is drawn in the frame `F`, and `α` makes the series `X` of it. -/
def HasSeries (z : ℕ → Raw K) (F : Diagram Unit) (X : Series K n) : Prop :=
  ∀ d, ∃ x, z d = fillChord K F x ∧ sumDirs K x = component (degreePart K n) d X

/-- **Insertion.** -/
theorem HasSeries.insert {z z' : ℕ → Raw K} {F₁ F₂ : Diagram Unit} {X : Series K p}
    {Y : Series K q} (hX : HasSeries z F₁ X) (hY : HasSeries z' F₂ Y) (h₁ : IsChordFrame F₁ p)
    (h₂ : IsChordFrame F₂ q) (ε : End) (hε : (F₁.strandAt ε).isSome) (hi : Insertable F₂) :
    HasSeries (fun d => ∑ t ∈ Finset.antidiagonal d,
      bin K (Sum.inl (Sum.inl ε)) (z t.1) (z' t.2)) (SKTG.insert ε F₁ F₂)
      (tensorSeries X Y) := by
  intro d
  choose x hx hx' using hX
  choose y hy hy' using hY
  refine ⟨∑ t ∈ Finset.antidiagonal d, tensorComb K (x t.1) (y t.2), ?_, ?_⟩
  · rw [map_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [hx, hy, bin_fillChord h₁ h₂ ε hε hi]
  · rw [map_sum, component_tensorSeries]
    exact Finset.sum_congr rfl fun t _ => by rw [sumDirs_tensorComb, hx', hy']

/-- **Unzip.** -/
theorem HasSeries.unzip [CharZero K] {z : ℕ → Raw K} {F : Diagram Unit} {X : Series K n}
    (hX : HasSeries z F X) (hF : IsChordFrame F n) {v v' : ℕ} {w : List Mark}
    (hs : F.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0))
    (hu : Unzippable v v' F) {f : Fin m → Fin n} (c₀ c₁ : Fin n → Fin m)
    (hfib : ∀ i j, f j = i ↔ j = c₀ i ∨ j = c₁ i)
    (hne : ∀ i : Fin n, Mark.over i.1 ∈ w → c₀ i ≠ c₁ i)
    (heq : ∀ i : Fin n, Mark.over i.1 ∉ w → c₀ i = c₁ i) :
    HasSeries (fun d => aux K (Sum.inr (End.leg v 0)) (z d))
      (unzipWith v v' (w.flatMap (renameSlots c₀)) (w.flatMap (renameSlots c₁))
        (F.reword (fun u => u.flatMap (renameSlots c₀)) (List.replicate m ())))
      (cableSeries K f X) := by
  intro d
  obtain ⟨x, hx, hx'⟩ := hX d
  refine ⟨cableComb K f x, ?_, ?_⟩
  · beta_reduce
    rw [hx, aux_fillChord hF hs hu hfib hne heq]
  · rw [sumDirs_cableComb, hx', component_cableSeries]

/-- The foam of a filled frame. -/
theorem toFoam_fillIn (F : Diagram Unit) (D : StrandDiagram n) :
    toFoam (D.fillIn F) = D.fillIn (toFoam F) := by
  have h : ∀ v, foamType (D.fillIn F) v = foamType F v := fun v => by
    simp only [foamType, fillIn, strandFrom_reword, Option.isSome_map]
    rfl
  unfold toFoam
  rw [show foamType (D.fillIn F) = foamType F from funext h]
  simp [fillIn, Diagram.reword, mapEnds, setVertices, Function.comp_def]


/-- **The image under `α`** of a sequence drawn in a frame. -/
theorem HasSeries.mk_alphaLin {z : ℕ → Raw K} {F : Diagram Unit} {X : Series K n}
    (hX : HasSeries z F X) (hF : IsChordFrame F n) (hF' : (toFoam F).IsFrame n)
    {d : ℕ} {c : ChordRel.Diag →₀ K} (hc : mk K c = z d) :
    ArrowSpace.mk K true (IsCompatible.alphaLin K c) =
      ArrowSpace.fillSeries K true (toFoam F) X d := by
  obtain ⟨x, hx, hx'⟩ := hX d
  have hrep : mk K (x.sum fun D a => a • ChordRel.chordSum K [(1, D.fillIn F)]) = mk K c := by
    rw [hc, hx, map_finsuppSum, fillChord, Finsupp.linearCombination_apply]
    exact Finsupp.sum_congr fun D _ => map_smul _ _ _
  rw [← IsCompatible.mk_alphaLin_eq hrep, map_finsuppSum, map_finsuppSum]
  change _ = ArrowSpace.fill K true (toFoam F) (component (degreePart K n) d X)
  rw [← hx', sumDirs, Finsupp.linearCombination_apply, map_finsuppSum]
  refine Finsupp.sum_congr fun D _ => ?_
  simp only [map_smul, map_sum]
  congr 1
  rw [ChordRel.chordSum_singleton ⟨_, hF.isChordDiagram D⟩, IsCompatible.alphaLin,
    Finsupp.linearCombination_single, one_smul, map_sum, chords_fillIn]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [ArrowSpace.fill_of K true hF', fillIn_flipDirs, toFoam_fillIn]
  rfl

end ChordSpace

end WFoamB
