import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.ColouredIso
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.ColouredReduction
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.ColouredStack
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.JoinedCircles
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.FormalComparison

/-!
# Coloured surfaces read as the formal ones

Let the comparison be given, up to units, by surfaces that forget the marks. Then a coloured
surface without dots between two states that is spanned, joins the circles as links of points do
and has the Euler characteristic of their spanned cobordism is a unit times what the comparison
makes of that cobordism: with the marks forgotten it is markless, where the reduction applies.

## Main results

* `ClarkMorrisonWalker.exists_unit_ofSurface_eq_map`;
* `ClarkMorrisonWalker.FormalComparison.exists_unit_ofSurface_eq_entry`.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker

open CategoryTheory BarNatan LinkHomology Function Sum DisorientedSurface
open UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram)

section sandwich

variable {S T : DisorientedSmoothing} {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X']
  [DecidableEq X'] {π : S.Circle ⊕ S.Mark → X} {π' : T.Circle ⊕ T.Mark → X'}
  {c : S.Circle ⊕ S.Mark × Bool → Bool} {c' : T.Circle ⊕ T.Mark × Bool → Bool}
  {P : DisorientedSurface (DisorientedSmoothing.ofCircles X) S}
  {Q : DisorientedSurface S (DisorientedSmoothing.ofCircles X)}
  {P' : DisorientedSurface (DisorientedSmoothing.ofCircles X') T}
  {Q' : DisorientedSurface T (DisorientedSmoothing.ofCircles X')}

/-- Between surfaces that forget marks a surface stays spanned and joined as it is. -/
theorem IsColouredIso.shape_stack_stack (hP : IsColouredIso π c P Q)
    (hP' : IsColouredIso π' c' P' Q') {Y : DisorientedSurface S T} (hu : Y.IsUndotted)
    (hsp : Y.Spans) :
    ((P.stack Y).stack Q').IsUndotted ∧ ((P.stack Y).stack Q').Spans ∧
      ((P.stack Y).stack Q').eulerChar = Y.eulerChar ∧
      ∀ a d, ((P.stack Y).stack Q').IsLabelledBy a d ↔
        Y.IsLabelledBy (fun x => a (inl (π x))) (fun x => d (inl (π' x))) := by
  refine ⟨(hP.isUndotted_hom.stack hu).stack hP'.isUndotted_inv, ?_, ?_, fun a d => ?_⟩
  · refine (spans_stack_iff ((spans_stack_iff hP.spans_hom hsp).2 fun b hb _ => funext ?_)
      hP'.spans_inv).2 fun b _ hb => funext ?_
    exacts [(hP.isLabelledBy_hom_iff _ b).1 hb, (hP'.isLabelledBy_inv_iff _ b).1 hb]
  · rw [eulerChar_stack, eulerChar_stack, hP.eulerChar_hom, hP'.eulerChar_inv, zero_add, add_zero]
  · constructor
    · intro h
      obtain ⟨b', h', hQ⟩ := isLabelledBy_stack_iff.1 h
      obtain ⟨b, hb, hY⟩ := isLabelledBy_stack_iff.1 h'
      obtain rfl : b = fun x => a (inl (π x)) := funext ((hP.isLabelledBy_hom_iff a b).1 hb)
      obtain rfl : b' = fun x => d (inl (π' x)) := funext ((hP'.isLabelledBy_inv_iff d b').1 hQ)
      exact hY
    · exact fun hY => isLabelledBy_stack_iff.2 ⟨_, isLabelledBy_stack_iff.2
        ⟨_, (hP.isLabelledBy_hom_iff _ _).2 fun _ => rfl, hY⟩,
        (hP'.isLabelledBy_inv_iff _ _).2 fun _ => rfl⟩

/-- Between surfaces that forget marks a coloured surface becomes one coloured false, spanned and
joined as it is. -/
theorem IsColouredIso.stack_stack (hP : IsColouredIso π c P Q) (hP' : IsColouredIso π' c' P' Q')
    {Y : DisorientedSurface S T} (hu : Y.IsUndotted) (hsp : Y.Spans) (hc : Y.IsColouredBy c c') :
    ((P.stack Y).stack Q').IsUndotted ∧ ((P.stack Y).stack Q').Spans ∧
      ((P.stack Y).stack Q').IsColouredBy (fun _ => false) (fun _ => false) ∧
      ((P.stack Y).stack Q').eulerChar = Y.eulerChar ∧
      ∀ a d, ((P.stack Y).stack Q').IsLabelledBy a d ↔
        Y.IsLabelledBy (fun x => a (inl (π x))) (fun x => d (inl (π' x))) := by
  obtain ⟨hu', hsp', hχ, hl⟩ := hP.shape_stack_stack hP' hu hsp
  exact ⟨hu', hsp', (hP.isColouredBy_hom.stack hc).stack hP'.isColouredBy_inv, hχ, hl⟩

end sandwich

variable {D D' : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar}
  {hD' : (ofLinkDiagram D').IsPlanar} {B : Finset (Fin D.numCrossings)}
  {B' : Finset (Fin D'.numCrossings)}

variable (hD B) in
/-- The circle of a state through a circle or a mark of its disoriented smoothing. -/
abbrev markCircle (x : (disorientedSmoothing D B).Circle ⊕ StateMark D B) :
    (stateSmoothing hD B).Circle :=
  stateCircle hD (x.map id fun m => (m, true))

/-- Either side of a mark gives the circle of the mark. -/
theorem markCircle_map_fst (x : (disorientedSmoothing D B).Circle ⊕ StateMark D B × Bool) :
    markCircle hD B (x.map id Prod.fst) = stateCircle hD x := by
  rcases x with x | ⟨m, _ | _⟩
  · rfl
  · exact (stateCircle_mark_not m true).symm.trans rfl
  · rfl

/-- Every circle of either state is the circle of a cell. -/
theorem cellCircle_surjective : Surjective (cellCircle hD hD' (B := B) (B' := B')) := by
  rintro (C | C | x)
  · obtain ⟨P, rfl⟩ := closedCircleOf_surjective hD C
    obtain ⟨c, hc⟩ := exists_liesOn B P
    exact ⟨inl c, cellCircle_eq (z := inl P) hc⟩
  · obtain ⟨P, rfl⟩ := closedCircleOf_surjective hD' C
    obtain ⟨c, hc⟩ := exists_liesOn B' P
    exact ⟨inr c, cellCircle_eq (z := inr P) hc⟩
  · exact x.elim0

section map

variable {R : Type} [CommRing R] {ω : Rˣ} {k : PointColouring D} {k' : PointColouring D'}

/-- A surface is a unit times the image of a formal morphism between isomorphisms that forget
marks if between the circles of the two states it is a unit times this image. -/
theorem exists_unit_ofSurface_eq_of_sandwich
    {P : DisorientedSurface (DisorientedSmoothing.ofCircles (stateSmoothing hD B).Circle)
      (disorientedSmoothing D B)}
    {Q' : DisorientedSurface (disorientedSmoothing D' B')
      (DisorientedSmoothing.ofCircles (stateSmoothing hD' B').Circle)}
    (hPu : P.IsUndotted) (hQu : Q'.IsUndotted)
    (e : (plainFunctor R ω).obj ⟨stateSmoothing hD B⟩ ≅
      (⟨disorientedSmoothing D B, stateShift D B⟩ : UndottedDisorientedCob R ω))
    (e' : (plainFunctor R ω).obj ⟨stateSmoothing hD' B'⟩ ≅
      (⟨disorientedSmoothing D' B', stateShift D' B'⟩ : UndottedDisorientedCob R ω))
    (hhom : ∃ w : Rˣ, e.hom = (w : R) •
      UndottedDisorientedCob.ofSurface (X := (plainFunctor R ω).obj ⟨stateSmoothing hD B⟩)
        (Y := ⟨disorientedSmoothing D B, stateShift D B⟩) P hPu)
    (hinv : ∃ w : Rˣ, e'.inv = (w : R) •
      UndottedDisorientedCob.ofSurface (X := ⟨disorientedSmoothing D' B', stateShift D' B'⟩)
        (Y := (plainFunctor R ω).obj ⟨stateSmoothing hD' B'⟩) Q' hQu)
    {Y : DisorientedSurface (disorientedSmoothing D B) (disorientedSmoothing D' B')}
    (hu : Y.IsUndotted) {x : LinkHomology.StateHom R hD hD' B B'} {v : Rˣ}
    (hZ : UndottedDisorientedCob.ofSurface (ω := ω)
      (X := (plainFunctor R ω).obj ⟨stateSmoothing hD B⟩)
      (Y := (plainFunctor R ω).obj ⟨stateSmoothing hD' B'⟩) ((P.stack Y).stack Q')
      ((hPu.stack hu).stack hQu) = (v : R) • (plainFunctor R ω).map x) :
    ∃ u : Rˣ, UndottedDisorientedCob.ofSurface (ω := ω)
        (X := ⟨disorientedSmoothing D B, stateShift D B⟩)
        (Y := ⟨disorientedSmoothing D' B', stateShift D' B'⟩) Y hu =
      (u : R) • (e.inv ≫ (plainFunctor R ω).map x ≫ e'.hom) := by
  obtain ⟨w, hw⟩ := hhom
  obtain ⟨w', hw'⟩ := hinv
  have hcomp : UndottedDisorientedCob.ofSurface (ω := ω)
      (X := (plainFunctor R ω).obj ⟨stateSmoothing hD B⟩)
      (Y := (plainFunctor R ω).obj ⟨stateSmoothing hD' B'⟩) ((P.stack Y).stack Q')
      ((hPu.stack hu).stack hQu) =
      (UndottedDisorientedCob.ofSurface (Y := ⟨disorientedSmoothing D B, stateShift D B⟩) P
          hPu ≫
        UndottedDisorientedCob.ofSurface (Y := ⟨disorientedSmoothing D' B', stateShift D' B'⟩) Y
          hu) ≫
      UndottedDisorientedCob.ofSurface Q' hQu :=
    Subtype.ext ((DisorientedLocalCob.ofSurface_comp _ _).symm.trans
      (congrArg (· ≫ _) (DisorientedLocalCob.ofSurface_comp _ _).symm))
  have hP₀ : UndottedDisorientedCob.ofSurface (Y := ⟨disorientedSmoothing D B, stateShift D B⟩) P
      hPu = ((w⁻¹ : Rˣ) : R) • e.hom := by
    rw [hw, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  have hQ₀ : UndottedDisorientedCob.ofSurface (X := ⟨disorientedSmoothing D' B', stateShift D' B'⟩)
      Q' hQu = ((w'⁻¹ : Rˣ) : R) • e'.inv := by
    rw [hw', smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  refine ⟨w * w' * v, ?_⟩
  rw [show ((w * w' * v : Rˣ) : R) = (w * w' : Rˣ) * (v : R) from Units.val_mul _ _,
    ← smul_smul]
  have key := hcomp.symm.trans hZ
  rw [hP₀, hQ₀] at key
  simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, ← Units.val_mul] at key
  rw [show (v : R) • (e.inv ≫ (plainFunctor R ω).map x ≫
      e'.hom) = e.inv ≫ ((v : R) •
        (plainFunctor R ω).map x) ≫ e'.hom by
      simp only [Linear.smul_comp, Linear.comp_smul],
    ← key]
  simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, ← Units.val_mul, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [show w * w' * (w'⁻¹ * w⁻¹) = (1 : Rˣ) by group, Units.val_one, one_smul]

/-- A coloured surface that joins circles as links of points do and has the Euler characteristic
of their cobordism is a unit times this cobordism between isomorphisms that forget the marks. -/
theorem exists_unit_ofSurface_eq_map (hω : (ω : R) ^ 2 = -1)
    {P : DisorientedSurface (DisorientedSmoothing.ofCircles (stateSmoothing hD B).Circle)
      (disorientedSmoothing D B)}
    {Q : DisorientedSurface (disorientedSmoothing D B)
      (DisorientedSmoothing.ofCircles (stateSmoothing hD B).Circle)}
    {P' : DisorientedSurface (DisorientedSmoothing.ofCircles (stateSmoothing hD' B').Circle)
      (disorientedSmoothing D' B')}
    {Q' : DisorientedSurface (disorientedSmoothing D' B')
      (DisorientedSmoothing.ofCircles (stateSmoothing hD' B').Circle)}
    (hP : IsColouredIso (markCircle hD B) (stateColour k B) P Q)
    (hP' : IsColouredIso (markCircle hD' B') (stateColour k' B') P' Q')
    (e : (plainFunctor R ω).obj ⟨stateSmoothing hD B⟩ ≅
      (⟨disorientedSmoothing D B, stateShift D B⟩ : UndottedDisorientedCob R ω))
    (e' : (plainFunctor R ω).obj ⟨stateSmoothing hD' B'⟩ ≅
      (⟨disorientedSmoothing D' B', stateShift D' B'⟩ : UndottedDisorientedCob R ω))
    (hhom : ∃ w : Rˣ, e.hom = (w : R) •
      UndottedDisorientedCob.ofSurface (X := (plainFunctor R ω).obj ⟨stateSmoothing hD B⟩)
        (Y := ⟨disorientedSmoothing D B, stateShift D B⟩) P hP.isUndotted_hom)
    (hinv : ∃ w : Rˣ, e'.inv = (w : R) •
      UndottedDisorientedCob.ofSurface (X := ⟨disorientedSmoothing D' B', stateShift D' B'⟩)
        (Y := (plainFunctor R ω).obj ⟨stateSmoothing hD' B'⟩) Q' hP'.isUndotted_inv)
    {Y : DisorientedSurface (disorientedSmoothing D B) (disorientedSmoothing D' B')}
    (hu : Y.IsUndotted) (hsp : Y.Spans)
    (hc : Y.IsColouredBy (stateColour k B) (stateColour k' B'))
    (L : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram → Prop)
    (hlab : ∀ a b, Y.IsLabelledBy a b ↔ ∀ x y,
      Cobordism.linkClass (fun C C' => ∃ p q, L p q ∧ closedCircleOf hD B p = C ∧
          closedCircleOf hD' B' q = C') (cellCircle hD hD' (B := B) (B' := B') x) =
        Cobordism.linkClass (fun C C' => ∃ p q, L p q ∧ closedCircleOf hD B p = C ∧
          closedCircleOf hD' B' q = C') (cellCircle hD hD' y) →
      Sum.elim (a ∘ Sum.map id Prod.fst) (b ∘ Sum.map id Prod.fst) x =
        Sum.elim (a ∘ Sum.map id Prod.fst) (b ∘ Sum.map id Prod.fst) y)
    (hχ : Y.eulerChar = (Cobordism.spanned (S := stateSmoothing hD B) (T := stateSmoothing hD' B')
      (fun C C' => ∃ p q, L p q ∧ closedCircleOf hD B p = C ∧ closedCircleOf hD' B' q = C')
      fun _ => 0).degree) :
    ∃ u : Rˣ, UndottedDisorientedCob.ofSurface (ω := ω)
        (X := ⟨disorientedSmoothing D B, stateShift D B⟩)
        (Y := ⟨disorientedSmoothing D' B', stateShift D' B'⟩) Y hu =
      (u : R) • (e.inv ≫ (plainFunctor R ω).map (pointSurface R hD hD' B B' L) ≫ e'.hom) := by
  classical
  obtain ⟨hZu, hZsp, hZc, hZχ, hZl⟩ := hP.stack_stack hP' hu hsp hc
  set rel := fun C C' => ∃ p q, L p q ∧ closedCircleOf hD B p = C ∧ closedCircleOf hD' B' q = C'
    with hrel
  set g := Cobordism.spanned (S := stateSmoothing hD B) (T := stateSmoothing hD' B') rel fun _ => 0
    with hgdef
  have hg : ∀ p ∈ (circlesCobordism g).components,
      p.boundary.Nonempty ∧ p.dots = 0 ∧ p.degree = 2 - (p.boundary.card : ℤ) := fun p hp => by
    obtain ⟨K, hK, rfl⟩ := Multiset.mem_map.1 hp
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hK
    exact ⟨⟨a, by simp [Cobordism.linkClass, Relation.EqvGen.refl]⟩, rfl, by simp⟩
  have hval : ∀ a d x, Sum.elim ((fun y => a (inl (markCircle hD B y))) ∘ Sum.map id Prod.fst)
      ((fun y => d (inl (markCircle hD' B' y))) ∘ Sum.map id Prod.fst) x =
        componentLabel (S := DisorientedSmoothing.ofCircles (stateSmoothing hD B).Circle)
          (T := DisorientedSmoothing.ofCircles (stateSmoothing hD' B').Circle) a d
          (cellCircle hD hD' x) := fun a d x => by
    rcases x with x | x <;>
      simp [componentLabel, cellCircle, markCircle_map_fst]
  have hlabZ : ∀ a d, ((P.stack Y).stack Q').IsLabelledBy a d ↔
      ∀ p ∈ (circlesCobordism g).components, ∀ x ∈ p.boundary, ∀ y ∈ p.boundary,
        componentLabel (S := DisorientedSmoothing.ofCircles (stateSmoothing hD B).Circle)
            (T := DisorientedSmoothing.ofCircles (stateSmoothing hD' B').Circle) a d x =
          componentLabel (S := DisorientedSmoothing.ofCircles (stateSmoothing hD B).Circle)
            (T := DisorientedSmoothing.ofCircles (stateSmoothing hD' B').Circle) a d y := by
    intro a d
    rw [hZl, hlab]
    constructor
    · intro h p hp x hx y hy
      obtain ⟨K, hK, rfl⟩ := Multiset.mem_map.1 hp
      obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hK
      obtain ⟨x', rfl⟩ := cellCircle_surjective (hD := hD) (hD' := hD') x
      obtain ⟨y', rfl⟩ := cellCircle_surjective (hD := hD) (hD' := hD') y
      refine (hval a d x').symm.trans (Eq.trans ?_ (hval a d y'))
      exact h x' y' (((Cobordism.linkClass_eq_iff _).2 hx).symm.trans
        ((Cobordism.linkClass_eq_iff _).2 hy))
    · intro h x y hxy
      refine (hval a d x).trans (Eq.trans ?_ (hval a d y).symm)
      exact h _ (Multiset.mem_map_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ
        (cellCircle hD hD' x)))) _ ((Cobordism.linkClass_eq_iff _).1 rfl) _
        ((Cobordism.linkClass_eq_iff _).1 hxy)
  obtain ⟨v, hv⟩ := exists_unit_ofSurface_eq_plainSurface (rels := dottedNeckRelations R ω)
    (S := DisorientedSmoothing.ofCircles (stateSmoothing hD B).Circle)
    (T := DisorientedSmoothing.ofCircles (stateSmoothing hD' B').Circle) hω subset_rfl hZu hZsp
    hZc hg hlabZ (hZχ.trans hχ)
  -- the sandwich is a unit times the image of the formal cobordism
  have hZ : UndottedDisorientedCob.ofSurface (ω := ω)
      (X := (plainFunctor R ω).obj ⟨stateSmoothing hD B⟩)
      (Y := (plainFunctor R ω).obj ⟨stateSmoothing hD' B'⟩) ((P.stack Y).stack Q') hZu =
      (v : R) • (plainFunctor R ω).map (pointSurface R hD hD' B B' L) := by
    rw [show pointSurface R hD hD' B B' L = BarNatan.UndottedCob.ofCobordism g
      (Cobordism.isUndotted_spanned _ _) from ?_]
    · exact (Subtype.ext hv).trans (congrArg ((v : R) • ·) (plainFunctor_map_ofCobordism g _).symm)
    · simp only [pointSurface, hgdef, hrel]
      congr 2
      funext a
      rcases a with a | a | a <;> simp
      exact Finset.eq_empty_of_forall_notMem fun q hq =>
        absurd (Finset.mem_filter.1 hq).1 (Finset.notMem_empty _)
  exact exists_unit_ofSurface_eq_of_sandwich hP.isUndotted_hom hP'.isUndotted_inv e e' hhom hinv
    hu hZ

end map

namespace FormalComparison

variable {R : Type} [CommRing R] {ω : Rˣ} (κ : FormalComparison (plainFunctor R ω) hD)
  (κ' : FormalComparison (plainFunctor R ω) hD') {k : PointColouring D} {k' : PointColouring D'}

/-- A coloured surface that joins circles as links of points do and has the Euler characteristic
of their cobordism is a unit times its entry. -/
theorem exists_unit_ofSurface_eq_entry (hω : (ω : R) ^ 2 = -1)
    {P : DisorientedSurface (DisorientedSmoothing.ofCircles (stateSmoothing hD B).Circle)
      (disorientedSmoothing D B)}
    {Q : DisorientedSurface (disorientedSmoothing D B)
      (DisorientedSmoothing.ofCircles (stateSmoothing hD B).Circle)}
    {P' : DisorientedSurface (DisorientedSmoothing.ofCircles (stateSmoothing hD' B').Circle)
      (disorientedSmoothing D' B')}
    {Q' : DisorientedSurface (disorientedSmoothing D' B')
      (DisorientedSmoothing.ofCircles (stateSmoothing hD' B').Circle)}
    (hP : IsColouredIso (markCircle hD B) (stateColour k B) P Q)
    (hP' : IsColouredIso (markCircle hD' B') (stateColour k' B') P' Q')
    (hhom : ∃ w : Rˣ, (κ.iso B).hom = (w : R) •
      UndottedDisorientedCob.ofSurface (X := (plainFunctor R ω).obj ⟨stateSmoothing hD B⟩)
        (Y := ⟨disorientedSmoothing D B, stateShift D B⟩) P hP.isUndotted_hom)
    (hinv : ∃ w : Rˣ, (κ'.iso B').inv = (w : R) •
      UndottedDisorientedCob.ofSurface (X := ⟨disorientedSmoothing D' B', stateShift D' B'⟩)
        (Y := (plainFunctor R ω).obj ⟨stateSmoothing hD' B'⟩) Q' hP'.isUndotted_inv)
    {Y : DisorientedSurface (disorientedSmoothing D B) (disorientedSmoothing D' B')}
    (hu : Y.IsUndotted) (hsp : Y.Spans)
    (hc : Y.IsColouredBy (stateColour k B) (stateColour k' B'))
    (L : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram → Prop)
    (hlab : ∀ a b, Y.IsLabelledBy a b ↔ ∀ x y,
      Cobordism.linkClass (fun C C' => ∃ p q, L p q ∧ closedCircleOf hD B p = C ∧
          closedCircleOf hD' B' q = C') (cellCircle hD hD' (B := B) (B' := B') x) =
        Cobordism.linkClass (fun C C' => ∃ p q, L p q ∧ closedCircleOf hD B p = C ∧
          closedCircleOf hD' B' q = C') (cellCircle hD hD' y) →
      Sum.elim (a ∘ Sum.map id Prod.fst) (b ∘ Sum.map id Prod.fst) x =
        Sum.elim (a ∘ Sum.map id Prod.fst) (b ∘ Sum.map id Prod.fst) y)
    (hχ : Y.eulerChar = (Cobordism.spanned (S := stateSmoothing hD B) (T := stateSmoothing hD' B')
      (fun C C' => ∃ p q, L p q ∧ closedCircleOf hD B p = C ∧ closedCircleOf hD' B' q = C')
      fun _ => 0).degree) :
    ∃ u : Rˣ, UndottedDisorientedCob.ofSurface (ω := ω)
        (X := ⟨disorientedSmoothing D B, stateShift D B⟩)
        (Y := ⟨disorientedSmoothing D' B', stateShift D' B'⟩) Y hu =
      (u : R) • κ.entry κ' (pointSurface R hD hD' B B' L) :=
  exists_unit_ofSurface_eq_map hω hP hP' (κ.iso B) (κ'.iso B') hhom hinv hu hsp hc L hlab hχ

end FormalComparison

end Canon.ClarkMorrisonWalker

end
