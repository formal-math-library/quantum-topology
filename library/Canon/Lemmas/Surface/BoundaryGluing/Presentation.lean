/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.ArcChainSubdivide
import Canon.Lemmas.Surface.BoundaryGluing.DiscBandsDisc
import Canon.Lemmas.Surface.BoundaryGluing.LetterWord
import Canon.Lemmas.Surface.BoundaryGluing.Model
import Canon.Lemmas.Surface.BoundaryGluing.ModelLetters
import Canon.Lemmas.Surface.TypeCircle

/-!
# The fundamental group of a surface with glued boundary circles

Let `P` be a compact orientable surface of genus `g` with `a + 2 * b + d` boundary circles, and
let `q` be a map of `P` onto a Hausdorff space `X` which folds `a` of the circles, glues `2 * b`
of them in pairs and is injective elsewhere (`Surface.IsCircleGluing`).  The fundamental group of
`X` has a presentation with one relator, the product `Surface.gluingWord` of the words of `g`
handles, `a` folded circles, `b` tubes and `d` free circles.

## Main results

* `Surface.IsCircleGluing.exists_mulEquiv_presentedGroup`: the presentation.

## Implementation notes

When `P` is not a sphere, `X` is the image of the disc with `2 * g + (a + 2 * b + d)` bands, the
bands of the folded circles and of the tubes being glued in their middle thirds, together with
a closing disc (`Surface.IsCircleGluing.exists_isBandGluing`).  Cut into thirds, the image of the
disc with bands is a disc with bands (`Surface.IsBandGluing.thirdsCore`,
`Surface.IsBandGluing.cutBand`), on which the thirds of the arcs of the boundary circle of the
closing disc read the letters `Surface.gluingLetters`
(`Surface.forall₂_isBandLetter_gluingLetters`).  The group is then the one-relator group of
these letters (`Surface.nonempty_fundamentalGroup_mulEquiv_presentedGroup_of_disc_bands`), and
their product is the word of the blocks (`Surface.prod_reverse_gluingLetters`).  When `P` is a
sphere nothing is glued, and both groups are trivial.
-/

open Set Function Metric Topology

noncomputable section

namespace Surface

open BandModel

variable {X : Type*} [TopologicalSpace X]

/-! ### Arcs pushed forward -/

/-- An arc of a subspace `A`, followed by a map `p` defined on `A`; the constant arc at `x₀`
when the arc does not lie in `A`. -/
def mapArc {Y : Type*} [TopologicalSpace Y] {A : Set Y} (p : C(↥A, X)) (x₀ : X)
    (c : C(unitInterval, Y)) : C(unitInterval, X) :=
  open Classical in
  if h : range c ⊆ A then p.comp ⟨fun t => ⟨c t, h ⟨t, rfl⟩⟩, c.continuous.subtype_mk _⟩
  else ContinuousMap.const _ x₀

/-- The arc pushed forward is the image of the arc, when the arc lies in the subspace. -/
theorem mapArc_apply {Y : Type*} [TopologicalSpace Y] {A : Set Y} (p : C(↥A, X)) (x₀ : X)
    {c : C(unitInterval, Y)} (h : range c ⊆ A) (t : unitInterval) (ht : c t ∈ A) :
    mapArc p x₀ c t = p ⟨c t, ht⟩ := by
  simp [mapArc, dif_pos h]

/-! ### The model -/

/-- Every arc of the large boundary circle of the disc with lone bands starts on the disc. -/
theorem BandModel.outerChain_apply_zero_mem {g n : ℕ} (c : C(unitInterval, ℂ × ℝ))
    (hc : c ∈ outerChain g n) : c 0 ∈ range disc := by
  have hchain : ∀ (i : Fin (g + n)), ∀ c ∈ handleChain (g + n) i, c 0 ∈ range disc :=
    fun i c hc => chain_apply_zero_mem c (List.mem_flatMap.2 ⟨i, List.mem_finRange i, hc⟩)
  rcases List.mem_append.1 hc with hc | hc
  · obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 hc
    exact hchain _ c hj
  · obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 hc
    simp only [loneChain, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · exact hchain (Fin.natAdd g j) _ (by simp [handleChain])
    · exact range_arc_subset _ 5 ⟨0, rfl⟩
    · exact range_arc_subset _ 6 ⟨0, rfl⟩
    · exact range_arc_subset _ 7 ⟨0, rfl⟩

/-- The image of the model of a surface with glued boundary circles is the image of its disc
together with the images of its bands. -/
theorem range_eq_image_disc_union_iUnion_range {g a b d : ℕ} {sg : Fin b → Bool}
    {p : C(↥(loneCarrier g (a + 2 * b + d)), X)}
    {bX : (Fin g ⊕ Fin g) ⊕ GluingIndex a b d → C(unitInterval × unitInterval, X)}
    (hbX : ∀ j z (hz : gluedBand g sg j z ∈ loneCarrier g (a + 2 * b + d)),
      bX j z = p ⟨gluedBand g sg j z, hz⟩) :
    range p = p '' {x | (x : ℂ × ℝ) ∈ range disc} ∪ ⋃ j, range (bX j) := by
  apply Subset.antisymm
  · rintro _ ⟨⟨y, hy⟩, rfl⟩
    rcases hy with hy | hy
    · exact Or.inl ⟨⟨y, Or.inl hy⟩, hy, rfl⟩
    · obtain ⟨k, z, rfl⟩ := mem_iUnion.1 hy
      -- the lone band `k` is a band of the model, up to the reflection of the square
      obtain ⟨j, hj⟩ : ∃ j : (Fin g ⊕ Fin g) ⊕ GluingIndex a b d,
          Sum.map id (GluingIndex.equivFin a b d) j = k :=
        (Sum.map_surjective.2 ⟨surjective_id, (GluingIndex.equivFin a b d).surjective⟩) k
      obtain ⟨φ, hφ, hjφ⟩ := exists_gluedBand_eq g sg j
      obtain ⟨z', hz'⟩ : ∃ z', φ z' = z := by
        rcases hφ with rfl | rfl
        · exact ⟨z, rfl⟩
        · exact ⟨flipSquare z, by ext <;> simp [flipSquare]⟩
      refine Or.inr (mem_iUnion.2 ⟨j, z', ?_⟩)
      rw [hbX j z' (gluedBand_mem_loneCarrier g sg j z')]
      refine congrArg p (Subtype.ext ?_)
      show gluedBand g sg j z' = loneBand g (a + 2 * b + d) k z
      rw [hjφ, hj, hz']
  · rintro _ (⟨y, -, rfl⟩ | hy)
    · exact ⟨y, rfl⟩
    · obtain ⟨j, z, rfl⟩ := mem_iUnion.1 hy
      exact ⟨_, (hbX j z (gluedBand_mem_loneCarrier g sg j z)).symm⟩

/-! ### The presentation -/

/-- **The fundamental group of a surface with glued boundary circles**, when the surface is not
a sphere: the image of the model is a disc with bands, and the closing disc is attached along a
circle which reads the letters `Surface.gluingLetters`. -/
theorem IsCircleGluing.exists_mulEquiv_presentedGroup_of_pos {P X : Type*} [TopologicalSpace P]
    [TopologicalSpace X] [T2Space X] {g a b d : ℕ} {γfold : Fin a → Circle → P}
    {γtube : Fin b → Bool → Circle → P} {γfree : Fin d → Circle → P} {q : P → X}
    (hG : 0 < g + (a + 2 * b + d)) (hP : IsOfType P g (a + 2 * b + d) 0)
    (h : IsCircleGluing γfold γtube γfree q) (hq : Surjective q) (x : X) :
    ∃ sg : Fin b → Bool, Nonempty (FundamentalGroup X x ≃*
      PresentedGroup {gluingWord (gluingBlocks g a sg d)}) := by
  classical
  obtain ⟨p, D, sg, hD, hrange, hpD, bX, hbX, hBG⟩ := h.exists_isBandGluing hG hP hq
  refine ⟨sg, ?_⟩
  have hM := isMarked_loneCarrier_outerChain (g := g) (n := a + 2 * b + d) hG
  have hNpos : 0 < (outerChain g (a + 2 * b + d)).length := by
    have := hM.isClosedChain.two_le
    omega
  -- the image of the large boundary circle of the model, and its letters
  have harcs : List.Forall₂ (fun (c : C(unitInterval, X)) (e : C(unitInterval, ℂ × ℝ)) =>
      ∀ s (hs : e s ∈ loneCarrier g (a + 2 * b + d)), c s = p ⟨e s, hs⟩)
      ((outerChain g (a + 2 * b + d)).map (mapArc p x)) (outerChain g (a + 2 * b + d)) :=
    List.forall₂_map_left_iff.2 (List.forall₂_same.2 fun e he s hs =>
      mapArc_apply p x (hM.subset e he) s hs)
  have hF := forall₂_isBandLetter_gluingLetters p hbX hBG harcs
  have hlen : (gluingLetters g a sg d).length =
      3 * ((outerChain g (a + 2 * b + d)).map (mapArc p x)).length := by
    rw [← hF.length_eq, length_flatMap_subdivideArc]
  -- the image of the large boundary circle runs once around the closing disc
  have harcsD : ∀ (i : ℕ) (hi : i < ((outerChain g (a + 2 * b + d)).map (mapArc p x)).length)
      (s : unitInterval), ((outerChain g (a + 2 * b + d)).map (mapArc p x))[i] s =
        (D ∘ circlePlane) (Circle.exp (2 * Real.pi * ((i : ℝ) + s) /
          ((outerChain g (a + 2 * b + d)).map (mapArc p x)).length)) := by
    intro i hi s
    have hi' : i < (outerChain g (a + 2 * b + d)).length := by simpa using hi
    have hs : (outerChain g (a + 2 * b + d))[i] s ∈ loneCarrier g (a + 2 * b + d) :=
      hM.subset _ (List.getElem_mem hi') ⟨s, rfl⟩
    rw [List.getElem_map, mapArc_apply p x (hM.subset _ (List.getElem_mem hi')) s hs,
      hpD i hi' s hs, List.length_map]
    rfl
  obtain ⟨hl_len, hl_snd, hlD⟩ := zip_flatMap_subdivideArc (by norm_num : 0 < 3)
    ((outerChain g (a + 2 * b + d)).map (mapArc p x)) (D ∘ circlePlane) harcsD
    (gluingLetters g a sg d) hlen
  have hl_ne : (((outerChain g (a + 2 * b + d)).map (mapArc p x)).flatMap (subdivideArc 3)).zip
      (gluingLetters g a sg d) ≠ [] := by
    intro hl
    rw [hl, List.length_nil, List.length_map] at hl_len
    omega
  -- the disc with flaps and the cut bands fill the complement of the closing disc
  have hcover : IsBandGluing.thirdsCore (p '' {x | (x : ℂ × ℝ) ∈ range disc}) bX
      (Sum.inr '' GluingIndex.glued) ∪ ⋃ i, range (hBG.cutBand i) = (D '' ball 0 1)ᶜ := by
    rw [hBG.thirdsCore_union_iUnion_range_cutBand, ← hrange,
      range_eq_image_disc_union_iUnion_range hbX]
  -- the base point lies on the disc
  have hbase : (((((outerChain g (a + 2 * b + d)).map (mapArc p x)).flatMap
      (subdivideArc 3)).zip (gluingLetters g a sg d))[0]'(List.length_pos_iff.2 hl_ne)).1 0 ∈
      IsBandGluing.thirdsCore (p '' {x | (x : ℂ × ℝ) ∈ range disc}) bX
        (Sum.inr '' GluingIndex.glued) := by
    have hs : (outerChain g (a + 2 * b + d))[0] 0 ∈ loneCarrier g (a + 2 * b + d) :=
      hM.subset _ (List.getElem_mem hNpos) ⟨0, rfl⟩
    have h2 : (((((outerChain g (a + 2 * b + d)).map (mapArc p x)).flatMap
        (subdivideArc 3)).zip (gluingLetters g a sg d))[0]'(List.length_pos_iff.2 hl_ne)).1 0 =
        p ⟨(outerChain g (a + 2 * b + d))[0] 0, hs⟩ := by
      rw [hlD 0 (List.length_pos_iff.2 hl_ne) 0, hpD 0 hNpos 0 hs]
      simp
    rw [h2]
    exact IsBandGluing.subset_thirdsCore
      ⟨_, outerChain_apply_zero_mem _ (List.getElem_mem hNpos), rfl⟩
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulEquiv_presentedGroup_of_disc_bands
    hBG.isCompact_thirdsCore hBG.isSimplyConnected_thirdsCore hBG.cutBand hBG.injective_cutBand
    (fun _ _ hjj' => hBG.disjoint_range_cutBand hjj') hBG.range_cutBand_inter_thirdsCore hD
    hcover _ hl_ne hlD (IsBandLetter.forall_mem_zip hF) hbase x
  rw [hl_snd, prod_reverse_gluingLetters] at e
  exact ⟨e⟩

/-- **The fundamental group of a surface with glued boundary circles.**  Let `P` be a compact
orientable surface of genus `g` with `a + 2 b + d` boundary circles and `q` a map of `P` onto a
Hausdorff space which folds `a` of the circles, glues `2 b` of them in pairs and is injective
elsewhere.  The fundamental group of the image is presented by one relator, the product of the
words of `g` handles, `a` folded circles, `b` tubes and `d` free circles. -/
theorem IsCircleGluing.exists_mulEquiv_presentedGroup {P X : Type*} [TopologicalSpace P]
    [TopologicalSpace X] [T2Space X] {g a b d : ℕ} {γfold : Fin a → Circle → P}
    {γtube : Fin b → Bool → Circle → P} {γfree : Fin d → Circle → P} {q : P → X}
    (hP : IsOfType P g (a + 2 * b + d) 0) (h : IsCircleGluing γfold γtube γfree q)
    (hq : Surjective q) (x : X) :
    ∃ sg : Fin b → Bool, Nonempty (FundamentalGroup X x ≃*
      PresentedGroup {gluingWord (gluingBlocks g a sg d)}) := by
  rcases Nat.eq_zero_or_pos (g + (a + 2 * b + d)) with h0 | hG
  swap
  · exact h.exists_mulEquiv_presentedGroup_of_pos hG hP hq x
  -- the sphere: nothing is glued, and both groups are trivial
  obtain ⟨rfl, rfl, rfl, rfl⟩ : g = 0 ∧ a = 0 ∧ b = 0 ∧ d = 0 := by omega
  refine ⟨fun _ => false, ?_⟩
  have hqinj : Injective q := fun y y' hyy' => by
    rcases (h.eq_iff y y').1 hyy' with h1 | ⟨i, -⟩ | ⟨i, -⟩
    · exact h1
    · exact i.elim0
    · exact i.elim0
  obtain ⟨D, S, -, -, -, hS, ⟨e⟩⟩ := hP
  obtain rfl : S = ∅ := Finset.card_eq_zero.1 hS
  have hempty : IsEmpty (Fin (0 + 2 * 0 + 0)) := Fin.isEmpty
  have hset : ((⋃ j : Fin (0 + 2 * 0 + 0), D j '' ball 0 1) ∪
      ((∅ : Finset (standard 0)) : Set (standard 0)))ᶜ = univ := by
    simp
  let eS : P ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    e.trans ((Homeomorph.setCongr hset).trans
      ((Homeomorph.Set.univ (standard 0)).trans (Homeomorph.setCongr standard_zero_eq_sphere)))
  have : CompactSpace P := eS.symm.compactSpace
  let eq : P ≃ₜ X := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective q ⟨hqinj, hq⟩)
    h.continuous
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have h1 : SimplyConnectedSpace X := (eq.symm.trans eS).toHomotopyEquiv.simplyConnectedSpace
  have h2 : Subsingleton (FundamentalGroup X x) := by
    refine ⟨fun β β' => ?_⟩
    induction β using Quotient.inductionOn with | _ l =>
    induction β' using Quotient.inductionOn with | _ l' =>
    exact Quotient.sound (SimplyConnectedSpace.paths_homotopic l l')
  have h3 : Subsingleton
      (PresentedGroup {gluingWord (gluingBlocks 0 0 (fun _ : Fin 0 => false) 0)}) :=
    (PresentedGroup.mk_surjective _).subsingleton
  have : Unique (FundamentalGroup X x) := uniqueOfSubsingleton 1
  have : Unique (PresentedGroup {gluingWord (gluingBlocks 0 0 (fun _ : Fin 0 => false) 0)}) :=
    uniqueOfSubsingleton 1
  exact ⟨MulEquiv.ofUnique⟩

end Surface
