import Canon.Lemmas.WFoam.Unique.Crossing
import Canon.Lemmas.WFoam.Unique.CrossingEquations
import Canon.Lemmas.WFoam.Unique.CrossingSeries
import Canon.Lemmas.WFoam.Unique.PushCoproduct
import Canon.Lemmas.WFoam.CappedWen

/-!
# The values of an expansion on the positive crossing and the cap as series

The value of a group-like expansion on the positive crossing is the series `e^a` on the open
strands, the over strand first, and its value on the cap is a series on the capped strand with
invertible constant term. This is the uniqueness of the crossing in Lemma 4.10 of Bar-Natan and
Dancso, *Finite type invariants of w-knotted objects II*.

The two crossings cancel by R2, so the negative crossing has the value `e^{-a}`.

* `WFoamB.IsHomomorphicExpansion.crossing_value`,
  `WFoamB.IsHomomorphicExpansionOn.crossing_value`.
-/

open GradedCompletion (component)

namespace WFoamB

open Diagram

namespace ArrowSpace

open StrandsPush

variable (K : Type*) [Field K] (o : Bool)

/-- One slot on the capped strand is the placing on it. -/
theorem fill_frame_cap (x : ArrowAlgebra K 1) :
    fill K o (parallel true 1).frame x = capPlace K o x := by
  induction x using ArrowAlgebra.induction_of with
  | h0 => rw [map_zero, map_zero]
  | hadd a b ha hb => rw [map_add, map_add, ha, hb]
  | hof c D =>
    rw [map_smul, map_smul, fill_of K o ((parallel true 1).isFrame_frame (by decide)),
      fillIn_frame, skeleton_parallel, capPlace_of, CappedStrand.cappedWord_eq_place]
    congr 3
    exact funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl

/-- An open strand beside a capped one keeps what the cap does not kill. -/
theorem exists_comp_fill_openCapped :
    ∃ Φ : Raw K o →ₗ[K] ArrowAlgebra K 2 ⧸ ArrowAlgebra.underKilled K,
      ∀ x, Φ (fill K o openCappedShape.frame x) = Submodule.Quotient.mk x := by
  obtain ⟨Φ, hΦ⟩ := exists_comp_placeMap K o openCappedShape valid_openCappedShape
    (ArrowAlgebra.underKilled K).mkQ (by
      rintro D ⟨j, k, u, a, hj, e⟩
      obtain rfl : j = 1 := by
        fin_cases j
        · cases hj
        · rfl
      exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨D, u, a, e, rfl⟩))
  refine ⟨Φ, fun x => ?_⟩
  rw [fill_frame K o openCappedShape valid_openCappedShape]
  exact (hΦ 2 (Function.Embedding.refl _) x).trans (congrArg _
    (ArrowAlgebra.placeHom_id (Function.Embedding.refl (Fin 2)).injective x))

/-- A series of values on open parallel strands comes from a group-like series. -/
theorem exists_series_of_isGroupLike {n : ℕ} {s : (foamSig o).Kind} {y : ∀ m, ArrowSpace K o s m}
    (hs : IsOnSkeleton o s (strands false n)) (hg : IsGroupLike K o y) :
    ∃ X : ArrowAlgebra.Series K n, (fun m => (y m).1) = fillSeries K o (parallel false n).frame X ∧
      component _ 0 X = 1 ∧ StrandWords.IsGroupLike X := by
  choose X hX hy using fun m => part_le_map_placeMap_strands K o hs m (y m).2
  obtain ⟨h0, h⟩ := comul_eq_sum_of_isGroupLike hg hX fun m => (hy m).symm
  refine ⟨GradedCompletion.mk _ fun m => ⟨X m, hX m⟩, funext fun m => ?_, ?_, fun m => ?_⟩
  · change (y m).1 = fill K o (parallel false n).frame _
    rw [GradedCompletion.component_mk, fill_frame_parallel, hy]
  · rw [GradedCompletion.component_mk]
    exact h0
  · simp only [GradedCompletion.component_mk]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i j => X i ⊗ₜ[K] X j]
    exact h m

/-- A series of values on the capped strand comes from a series with invertible constant
term. -/
theorem exists_capSeries_of_isGroupLike {s : (foamSig o).Kind} {y : ∀ m, ArrowSpace K o s m}
    (hs : ∀ m, part K o s m ≤ (ArrowAlgebra.degreePart K 1 m).map (capPlace K o))
    (hg : IsGroupLike K o y) :
    ∃ (C : ArrowAlgebra.Series K 1) (c : K), c ≠ 0 ∧
      (fun m => (y m).1) = fillSeries K o (parallel true 1).frame C ∧
      component _ 0 C = c • 1 := by
  choose C hC hy using fun m => hs m (y m).2
  obtain ⟨c, hc⟩ := exists_eq_smul_one_of_mem_degreePart_zero (hC 0)
  obtain ⟨⟨d, hdv, hd0, -, hy0⟩, -⟩ := hg
  refine ⟨GradedCompletion.mk _ fun m => ⟨C m, hC m⟩, c, fun h => ?_, funext fun m => ?_, ?_⟩
  · refine of_ne_zero_of_chords_eq_nil K o hdv hd0 ?_
    rw [← hy0, ← hy 0, hc, h, zero_smul, map_zero]
  · change (y m).1 = fill K o (parallel true 1).frame _
    rw [GradedCompletion.component_mk, fill_frame_cap, hy]
  · rw [GradedCompletion.component_mk]
    exact hc

end ArrowSpace

namespace FoamValue

open ArrowSpace ArrowAlgebra StrandsPush

variable {κ γ : Type} {M : Diagram Bool → Diagram Bool → Prop}
  {u : κ → Diagram Bool → Diagram Bool} {G : γ → Diagram Bool} {K : Type*} [Field K] [CharZero K]
  {o : Bool} {c : κ → (End ⊕ End ⊕ End) ⊕ Unit}
  {Z : ∀ β : (presentedSig M u G).Kind, (presented M u G).Obj β → ℕ → Raw K o}
  {allowed : κ → Prop} (hZ : IsOpCompatible c allowed Z) (hM : ∀ a b, ORel a b → M a b)

include hZ hM in
/-- By CP and R3, a group-like series that begins with the arrow and is the value of the positive
crossing is `e^a`. -/
theorem eq_crossingSeries_of_hasValue {X : Series K 2}
    (hX : HasValue Z (crossing true) (fillSeries K o (parallel false 2).frame X))
    (hg : StrandWords.IsGroupLike X) (h0 : component (degreePart K 2) 0 X = 1)
    (h1 : component (degreePart K 2) 1 X = ArrowAlgebra.of K (StrandDiagram.arrow 0 1))
    {C : Series K 1} {r : K} (hC : HasValue Z cap (fillSeries K o (parallel true 1).frame C))
    (hr : component (degreePart K 1) 0 C = r • 1) (hr0 : r ≠ 0) :
    X = crossingSeries K true := by
  obtain ⟨Φ, hΦ⟩ := exists_comp_fill_openCapped K o
  refine eq_crossingSeries hg h0 h1 hr hr0 (fun d => ?_) (crossing_yangBaxter hZ hM hX)
  have e := congrArg Φ (congrFun (crossing_mul_cap hZ hM hX hC) d)
  simp only [fillSeries, hΦ] at e
  rw [map_sub]
  exact (Submodule.Quotient.eq _).1 e

/-- Two strands continued by two strands. -/
def pairWiringTwo : WiringDiagram [[false, false, true, true], [false, false, true, true]]
    [false, false, true, true] :=
  WiringDiagram.ofList [4, 5, 10, 11, 0, 1, 8, 9, 6, 7, 2, 3] 0 (by decide)

include hZ hM in
omit [CharZero K] in
/-- **The move R2**: the series of the two crossings cancel. -/
theorem crossing_mul_crossing_false {X Y : Series K 2}
    (hX : HasValue Z (crossing true) (fillSeries K o (parallel false 2).frame X))
    (hY : HasValue Z (crossing false) (fillSeries K o (parallel false 2).frame Y)) :
    X * Y = 1 := by
  have hF : (parallel false 2).frame.IsFrame 2 := (parallel false 2).isFrame_frame (by decide)
  have h1 := HasValue.append hZ hF hF hF pairWiringTwo ![0, 1] (by decide) (by decide +kernel)
    hX hY
  have h0 : HasValue Z (properOp (Diagram.rewire pairWiring) Diagram.empty)
      (fillSeries K o (parallel false 2).frame (1 : Series K 2)) :=
    hasValue_bare hZ hF pairWiring (by decide +kernel)
  have e := (h1.congr (Cong.of _ _ (hM _ _ (by decide +kernel)))).unique h0
  have hp : placeSeries K ![(0 : Fin 2), 1] (by decide) Y = Y :=
    (placeSeries_congr (by decide) (by decide) Y).trans (placeSeries_id (by decide) Y)
  rw [hp] at e
  refine GradedCompletion.ext fun d => injective_placeMap_strands K o ?_
  simpa only [fillSeries, fill_frame_parallel] using congrFun e d

include hZ hM in
/-- The negative crossing has the series `e^{-a}` when the positive one has `e^a`. -/
theorem eq_crossingSeries_false_of_hasValue {Y : Series K 2}
    (hX : HasValue Z (crossing true)
      (fillSeries K o (parallel false 2).frame (crossingSeries K true)))
    (hY : HasValue Z (crossing false) (fillSeries K o (parallel false 2).frame Y)) :
    Y = crossingSeries K false := by
  have h := crossing_mul_crossing_false hZ hM hX hY
  have h' : crossingSeries K false * crossingSeries K true = 1 := by
    simpa using crossing_mul_crossing_not (K := K) false
  calc Y = crossingSeries K false * crossingSeries K true * Y := by rw [h', one_mul]
    _ = crossingSeries K false := by rw [mul_assoc, h, mul_one]

end FoamValue

open ArrowSpace ArrowAlgebra StrandsPush FoamValue

/-- The arrow between two open strands is the crossing without sign. -/
theorem strandsPlace_arrow (K : Type*) [Field K] (o : Bool) :
    strandsPlace K o 2 false (ArrowAlgebra.of K (StrandDiagram.arrow 0 1)) =
      ArrowSpace.of K o (crossing ()) := by
  rw [strandsPlace_of]
  exact congrArg _ (by decide)

/-- **The values on the crossings**: a group-like expansion of orientable w-tangled foams that
is homomorphic for the wiring diagrams has `e^{±a}` on the crossings. -/
theorem IsHomomorphicExpansionOn.crossing_value {K : Type*} [Field K] [CharZero K]
    {P : Set oSkeletonSig.2.1} (hP : ∀ D, Sum.inl D ∈ P)
    {Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m}
    (hZ : IsHomomorphicExpansionOn K P Z)
    (hg : ∀ g, ArrowSpace.IsGroupLike K true (Z (wTFo.gen g).1 (wTFo.gen g).2)) (b : Bool) :
    (fun m => (Z _ (wTFo.gen (Sum.inl b)).2 m).1) =
      fillSeries K true (parallel false 2).frame (crossingSeries K b) := by
  obtain ⟨X, hX, h0, hgl⟩ := exists_series_of_isGroupLike K true (n := 2)
    (s := (wTFo.gen (Sum.inl true)).1) (Quot.sound (Cong.of _ _ (Or.inr ⟨by decide, rfl⟩))).symm
    (hg (Sum.inl true))
  obtain ⟨C, r, hr0, hC, hr⟩ := exists_capSeries_of_isGroupLike K true
    (part_cap_le_map_capPlace K) (hg (Sum.inr (Sum.inr ())))
  have hop := isOpCompatible_wTFo (fun _ => False) fun β a h => hZ.2 β a <| by
    rcases β with D | ⟨i, s⟩
    · exact hP D
    · exact (h i s rfl).elim
  have h1 : component (degreePart K 2) 1 X = ArrowAlgebra.of K (StrandDiagram.arrow 0 1) := by
    refine injective_placeMap_strands K true ?_
    rw [← fill_frame_parallel, strandsPlace_arrow]
    exact (congrFun hX 1).symm.trans (hZ.crossing_low hP).2
  have hpos : (fun m => (Z _ (wTFo.gen (Sum.inl true)).2 m).1) =
      fillSeries K true (parallel false 2).frame (crossingSeries K true) := by
    rw [hX, eq_crossingSeries_of_hasValue hop (fun _ _ h => h) (X := X)
      (hX ▸ hasValue_gen (Sum.inl true)) hgl h0 h1
      (hC ▸ hasValue_gen (Sum.inr (Sum.inr ()))) hr hr0]
  cases b
  · obtain ⟨Y, hY, -, -⟩ := exists_series_of_isGroupLike K true (n := 2)
      (s := (wTFo.gen (Sum.inl false)).1)
      (Quot.sound (Cong.of _ _ (Or.inr ⟨by decide, rfl⟩))).symm (hg (Sum.inl false))
    rw [hY, eq_crossingSeries_false_of_hasValue hop (fun _ _ h => h) (Y := Y)
      (hpos ▸ hasValue_gen (Sum.inl true)) (hY ▸ hasValue_gen (Sum.inl false))]
  · exact hpos

/-- **The values on the crossings**: a group-like homomorphic expansion of w-tangled foams has
`e^{±a}` on the crossings. -/
theorem IsHomomorphicExpansion.crossing_value {K : Type*} [Field K] [CharZero K]
    {Z : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace K false α m}
    (hZ : IsHomomorphicExpansion K Z)
    (hg : ∀ g, ArrowSpace.IsGroupLike K false (Z (wTF.gen g).1 (wTF.gen g).2)) (b : Bool) :
    (fun m => (Z _ (wTF.gen (Sum.inl (Sum.inl b))).2 m).1) =
      fillSeries K false (parallel false 2).frame (crossingSeries K b) := by
  obtain ⟨X, hX, h0, hgl⟩ := exists_series_of_isGroupLike K false (n := 2)
    (s := (wTF.gen (Sum.inl (Sum.inl true))).1)
    (Quot.sound (Cong.of _ _ (Or.inr ⟨by decide, rfl⟩))).symm (hg (Sum.inl (Sum.inl true)))
  obtain ⟨C, r, hr0, hC, hr⟩ := exists_capSeries_of_isGroupLike K false
    (part_cap_le_map_capPlace_wen K) (hg (Sum.inl (Sum.inr (Sum.inr ()))))
  have h1 : component (degreePart K 2) 1 X = ArrowAlgebra.of K (StrandDiagram.arrow 0 1) := by
    refine injective_placeMap_strands K false ?_
    rw [← fill_frame_parallel, strandsPlace_arrow]
    exact (congrFun hX 1).symm.trans hZ.crossing_low.2
  have hpos : (fun m => (Z _ (wTF.gen (Sum.inl (Sum.inl true))).2 m).1) =
      fillSeries K false (parallel false 2).frame (crossingSeries K true) := by
    rw [hX, eq_crossingSeries_of_hasValue (isOpCompatible_wTF hZ.2.1)
      (fun a b h => Or.inl h) (X := X)
      (hX ▸ hasValue_gen (Sum.inl (Sum.inl true))) hgl h0 h1
      (hC ▸ hasValue_gen (Sum.inl (Sum.inr (Sum.inr ())))) hr hr0]
  cases b
  · obtain ⟨Y, hY, -, -⟩ := exists_series_of_isGroupLike K false (n := 2)
      (s := (wTF.gen (Sum.inl (Sum.inl false))).1)
      (Quot.sound (Cong.of _ _ (Or.inr ⟨by decide, rfl⟩))).symm (hg (Sum.inl (Sum.inl false)))
    rw [hY, eq_crossingSeries_false_of_hasValue (isOpCompatible_wTF hZ.2.1)
      (fun a b h => Or.inl h) (Y := Y)
      (hpos ▸ hasValue_gen (Sum.inl (Sum.inl true))) (hY ▸ hasValue_gen (Sum.inl (Sum.inl false)))]
  · exact hpos

end WFoamB
