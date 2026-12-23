import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.SeamLabels
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.PairCut

/-!
# The cylinder of a colouring of circles

Between a family of circles and its coloured copy the cylinder has, on each circle coloured true,
one seam, fringed towards the uncoloured copy. It is coloured, has Euler characteristic zero and
joins each circle to its copy alone. Colours, labels and spanning also pass to a surface upside
down.

## Main definitions

* `ClarkMorrisonWalker.DisorientedSurface.colourCylinder`.

## Main results

* `ClarkMorrisonWalker.DisorientedSurface.isColouredBy_colourCylinder`,
  `ClarkMorrisonWalker.DisorientedSurface.isLabelledBy_colourCylinder_iff`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker.DisorientedSurface

open BarNatan Sum

variable {S T : DisorientedSmoothing}

/-- Colours pass to a surface upside down. -/
theorem IsColouredBy.reverse {f : DisorientedSurface S T} {cS : S.Circle ⊕ S.Mark × Bool → Bool}
    {cT : T.Circle ⊕ T.Mark × Bool → Bool} (h : f.IsColouredBy cS cT) :
    f.reverse.IsColouredBy cT cS := by
  obtain ⟨c, hc, hS, hT⟩ := h
  have key : ∀ x, atomColour cT cS c (swapAtom x) = atomColour cS cT c x := by
    rintro (x | x | x) <;> rfl
  refine ⟨c, fun R hR x hx y hy => ?_, hT, hS⟩
  obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.1 hR
  obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨y, hy', rfl⟩ := Finset.mem_image.1 hy
  exact ((key x).trans (hc Q hQ x hx' y hy')).trans (key y).symm

/-- Labels of a surface upside down are its labels exchanged. -/
theorem isLabelledBy_reverse_iff {f : DisorientedSurface S T} {a : S.Circle ⊕ S.Mark → Bool}
    {b : T.Circle ⊕ T.Mark → Bool} : f.reverse.IsLabelledBy b a ↔ f.IsLabelledBy a b := by
  have key : ∀ (c : f.Seam → Bool) x, atomLabel b a c (swapAtom x) = atomLabel a b c x := by
    rintro c (x | x | x) <;> rfl
  constructor
  · rintro ⟨c, hc, hb, ha⟩
    refine ⟨c, fun R hR x hx y hy => ?_, ha, hb⟩
    rw [← key c, ← key c]
    exact hc _ (Multiset.mem_map_of_mem _ hR) _ (Finset.mem_image_of_mem _ hx) _
      (Finset.mem_image_of_mem _ hy)
  · rintro ⟨c, hc, ha, hb⟩
    refine ⟨c, fun R hR x hx y hy => ?_, hb, ha⟩
    obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.1 hR
    obtain ⟨x, hx', rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨y, hy', rfl⟩ := Finset.mem_image.1 hy
    exact ((key c x).trans (hc Q hQ x hx' y hy')).trans (key c y).symm

/-- A spanned surface is spanned upside down. -/
theorem Spans.reverse {f : DisorientedSurface S T} (h : f.Spans) : f.reverse.Spans := by
  refine ⟨fun R hR => ?_, fun c hc hm => h.eq_false c (fun R hR x hx y hy => ?_) fun m => ?_⟩
  · obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.1 hR
    exact (h.nonempty Q hQ).image _
  · have key : ∀ x, atomLabel (S := T) (T := S) (fun _ => false) (fun _ => false) c (swapAtom x) =
        atomLabel (fun _ => false) (fun _ => false) c x := by
      rintro (x | x | x) <;> rfl
    exact ((key x).symm.trans (hc _ (Multiset.mem_map_of_mem _ hR) _
      (Finset.mem_image_of_mem _ hx) _ (Finset.mem_image_of_mem _ hy))).trans (key y)
  · have := hm m.swap
    change c (f.seamOf m.swap.swap) = false at this
    rwa [Sum.swap_swap] at this

/-- Atoms of one region of a surface made of pieces are of one piece. -/
theorem piece_eq_of_mem_regions {Z Q : Type} [Fintype Z] [DecidableEq Z] [DecidableEq Q]
    {o : S.Mark ⊕ T.Mark → Z} {piece : SurfaceAtom S T Z → Q} {h₁ h₂ h₃}
    {R : ComponentData (SurfaceAtom S T Z)} (hR : R ∈ (ofPieces o h₁ h₂ piece h₃).regions)
    {u v : SurfaceAtom S T Z} (hu : u ∈ R.boundary) (hv : v ∈ R.boundary) :
    piece u = piece v := by
  obtain ⟨q, -, rfl⟩ := Multiset.mem_map.1 hR
  exact ((@Finset.mem_filter _ _ (_) _ _).1 hu).2.trans
    ((@Finset.mem_filter _ _ (_) _ _).1 hv).2.symm

variable [IsEmpty S.Mark] {X : Type} [Fintype X] [DecidableEq X] (e : S.Circle ≃ X)
  (c : S.Circle → Bool)

/-- The piece of an atom of the cylinder: its circle, and whether it is beyond the seam. -/
def cylinderPiece :
    SurfaceAtom (DisorientedSmoothing.ofCircles X) S {s : S.Circle // c s = true} →
      S.Circle × Bool :=
  Sum.elim (fun x => (e.symm x, false))
    (Sum.elim (fun s => (s, c s)) fun z => (z.1.1, !z.2))

/-- Cylinders, with one seam on each circle coloured true, fringed towards the family of circles. -/
def colourCylinder : DisorientedSurface (DisorientedSmoothing.ofCircles X) S :=
  ofPieces (Z := {s : S.Circle // c s = true})
    (Sum.elim (fun m => m.elim) fun m => isEmptyElim m)
    (fun _ => by simp [Finset.univ_eq_empty]) (fun _ => by simp [Finset.univ_eq_empty])
    (cylinderPiece e c) fun x => isEmptyElim x

theorem isUndotted_colourCylinder : (colourCylinder e c).IsUndotted :=
  isUndotted_of_pieces _ _ _

/-- The cylinder is coloured by false and the colouring. -/
theorem isColouredBy_colourCylinder :
    (colourCylinder e c).IsColouredBy (fun _ => false) (Sum.elim c fun x => isEmptyElim x) := by
  refine ⟨fun _ => false, fun R hR a ha b hb => ?_, fun m => m.elim, fun m => isEmptyElim m⟩
  have key : ∀ a, atomColour (S := DisorientedSmoothing.ofCircles X) (T := S) (fun _ => false)
      (Sum.elim c fun x => isEmptyElim x) (fun _ : {s : S.Circle // c s = true} => false) a =
        (cylinderPiece e c a).2 := by
    rintro (x | s | ⟨z, t⟩) <;> rfl
  exact (key a).trans ((congrArg Prod.snd (piece_eq_of_mem_regions (piece := cylinderPiece e c) hR
      ha hb)).trans (key b).symm)

/-- The cylinder joins each circle to its copy. -/
theorem isLabelledBy_colourCylinder_iff {a : X ⊕ Empty → Bool}
    {b : S.Circle ⊕ S.Mark → Bool} :
    (colourCylinder e c).IsLabelledBy a b ↔ ∀ s, b (inl s) = a (inl (e s)) := by
  constructor
  · rintro ⟨l, hl, -, -⟩ s
    have same : ∀ {u v}, cylinderPiece e c u = cylinderPiece e c v →
        atomLabel a b l u = atomLabel a b l v := fun h => by
      obtain ⟨R, hR, hu, hv⟩ := exists_mem_regions_ofPieces _ _ _ h
      exact hl R hR _ hu _ hv
    by_cases hs : c s = true
    · refine (same (u := inr (inl s)) (v := inr (inr (⟨s, hs⟩, false))) ?_).trans
        (same (u := inr (inr (⟨s, hs⟩, true))) (v := inl (e s)) ?_)
      · simp [cylinderPiece, hs]
      · simp [cylinderPiece]
    · exact same (u := inr (inl s)) (v := inl (e s))
        (by simp [cylinderPiece, Bool.eq_false_iff.2 hs])
  · intro h
    refine ⟨fun z => b (inl z.1), fun R hR u hu v hv => ?_, fun m => m.elim,
      fun m => isEmptyElim m⟩
    have key : ∀ u, atomLabel a b (fun z : {s : S.Circle // c s = true} => b (inl z.1)) u =
        b (inl (cylinderPiece e c u).1) := by
      rintro (x | s | z) <;> [skip; rfl; rfl]
      simp [atomLabel, cylinderPiece, h]
    exact (key u).trans ((congrArg (fun q => b (inl q.1))
      (piece_eq_of_mem_regions (piece := cylinderPiece e c) hR hu hv)).trans (key v).symm)

theorem spans_colourCylinder : (colourCylinder e c).Spans := by
  refine ⟨nonempty_boundary_ofPieces _ _ _, fun l hl _ z => ?_⟩
  obtain ⟨R, hR, hu, hv⟩ : ∃ R ∈ (colourCylinder e c).regions,
      inr (inr (z, true)) ∈ R.boundary ∧ inl (e z.1) ∈ R.boundary :=
    exists_mem_regions_ofPieces _ _ _ (Prod.ext (e.symm_apply_apply z.1).symm rfl)
  exact hl R hR _ hu _ hv

/-- The cylinder has Euler characteristic zero. -/
theorem eulerChar_colourCylinder : (colourCylinder e c).eulerChar = 0 := by
  have h4 : 4 * (colourCylinder e c).eulerChar = _ := four_mul_eulerChar_ofPieces _ _ _
  have : IsEmpty (BoundarySide (DisorientedSmoothing.ofCircles X) S) := inferInstance
  rw [Finset.sum_eq_zero fun q hq => ?_] at h4
  · omega
  obtain ⟨s, t⟩ := q
  have hcurve : Function.Injective (boundaryCurve (S := DisorientedSmoothing.ofCircles X) (T := S)
      (Sum.elim (fun m => m.elim) (fun m => isEmptyElim m) : _ → {s : S.Circle // c s = true})) :=
    fun u v h => by
      rw [boundaryCurve_eq_singleton_of_forall fun x => isEmptyElim x,
        boundaryCurve_eq_singleton_of_forall fun x => isEmptyElim x] at h
      exact Finset.singleton_inj.1 h
  rw [pieceDegree, Finset.card_image_of_injective _ hcurve,
    show ∀ F : Finset (BoundarySide (DisorientedSmoothing.ofCircles X) S), F.card = 0 from
      fun F => by simp [Finset.eq_empty_of_isEmpty F]]
  obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hq
  have two : (Finset.univ.filter fun a => cylinderPiece e c a = (s, t)).card = 2 := by
    cases hs : c s
    · obtain rfl : t = false := by
        rcases a with x | s' | ⟨⟨s', hs'⟩, b⟩ <;> simp [cylinderPiece] at ha
        · exact ha.2
        · rw [← ha.2, ha.1, hs]
        · rw [ha.1, hs] at hs'; exact absurd hs' (by simp)
      rw [show (Finset.univ.filter fun a => cylinderPiece e c a = (s, false)) =
          {inl (e s), inr (inl s)} by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        rcases u with x | s' | ⟨⟨s', hs'⟩, b⟩ <;> simp [cylinderPiece, Equiv.symm_apply_eq]
        · rintro rfl; exact hs
        · rintro rfl; rw [hs] at hs'; exact absurd hs' (by simp)]
      exact Finset.card_pair (by simp)
    · cases t
      · rw [show (Finset.univ.filter fun a => cylinderPiece e c a = (s, false)) =
            {inl (e s), inr (inr (⟨s, hs⟩, true))} by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          rcases u with x | s' | ⟨⟨s', hs'⟩, b⟩ <;> simp [cylinderPiece, Equiv.symm_apply_eq]
          rintro rfl
          simp [hs]]
        exact Finset.card_pair (by simp)
      · rw [show (Finset.univ.filter fun a => cylinderPiece e c a = (s, true)) =
            {inr (inl s), inr (inr (⟨s, hs⟩, false))} by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          rcases u with x | s' | ⟨⟨s', hs'⟩, b⟩ <;> simp [cylinderPiece]
          rintro rfl
          exact hs]
        exact Finset.card_pair (by simp)
  rw [two]
  simp

end Canon.ClarkMorrisonWalker.DisorientedSurface

end
