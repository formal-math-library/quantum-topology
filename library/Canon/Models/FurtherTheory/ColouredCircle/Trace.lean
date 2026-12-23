/-
The closed projector on two strands as a complex of circles.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.TwoStrandTrace
import Canon.Lemmas.FurtherTheory.ColouredCircle.OneSlot
import Canon.Lemmas.FurtherTheory.ColouredCircle.SequenceHomology

/-!
# The closed projector on two strands

Closed up, the projector `1 → e{1} → e{3} → ⋯` on two strands is the complex
`○○ → ○{1} → ○{3} → ⋯`, whose first map merges the two circles and whose further maps are
alternately zero and twice the dot on the circle.
-/

open CategoryTheory Limits BarNatan BarNatan.TwoStrand Diagram Diagram.PD

noncomputable section

namespace FurtherTheory.ColouredCircle

attribute [local instance] additive_mapMat

/-- A smoothing in the box of the circle of colour two. -/
def inBox (O : Smoothing (2 + 2)) :
    ∀ i : TraceHole, Smoothing (ArcDiagram.cutSizes (fun _ => 4) colourTwo i)
  | Sum.inl v => (Fin.cast numCrossings_doubleCircle v).elim0
  | Sum.inr _ => O

/-- A cobordism in the box. -/
def inBoxCob {O O' : Smoothing (2 + 2)} (C : DottedCobordism O O') :
    ∀ i : TraceHole, DottedCobordism (inBox O i) (inBox O' i)
  | Sum.inl v => (Fin.cast numCrossings_doubleCircle v).elim0
  | Sum.inr _ => C

/-- The circles of the closure. -/
abbrev closed (O : Smoothing (2 + 2)) : Smoothing 0 := traceDiagram.smoothing (inBox O)

/-- The cobordism of the closures. -/
abbrev closedCob {O O' : Smoothing (2 + 2)} (C : DottedCobordism O O') :
    DottedCobordism (closed O) (closed O') :=
  traceDiagram.dotMap (inBoxCob C)

variable (R : Type) [CommRing R]

/-- Closing up what is in the box. -/
def closeBox : ShiftedDotted R (2 + 2) ⥤ ShiftedDotted R 0 :=
  slotFunctor (C := fun i : TraceHole =>
      ShiftedDotted R (ArcDiagram.cutSizes (fun _ => 4) colourTwo i))
    (traceDiagram.shiftedDotOp (R := R) (isDrawable_cutCable _ _ _ _)) (toLex (Sum.inr 0))
    fun i => ShiftedDotted.of R (inBox turn i) 0

instance : (closeBox R).Additive :=
  (ArcDiagram.isSlotAdditive_shiftedDotOp R traceDiagram _).additive_slotFunctor _ _

/-- The shifted smoothings in the holes. -/
theorem update_inBox (O : Smoothing (2 + 2)) (m : ℤ) (i : TraceHole) :
    Function.update (β := fun i : TraceHole =>
        ShiftedDotted R (ArcDiagram.cutSizes (fun _ => 4) colourTwo i))
      (fun i => ShiftedDotted.of R (inBox turn i) 0) (toLex (Sum.inr 0))
      (ShiftedDotted.of R O m) i = ShiftedDotted.of R (inBox O i) m := by
  obtain rfl := eq_box i
  exact Function.update_self _ _ _

/-- The closure of a shifted smoothing. -/
theorem closeBox_obj (O : Smoothing (2 + 2)) (m : ℤ) :
    (closeBox R).obj (ShiftedDotted.of R O m) = ShiftedDotted.of R (closed O) m := by
  refine (congrArg (traceDiagram.shiftedDotOp (R := R) (isDrawable_cutCable _ _ _ _)).obj
    (funext (update_inBox R O m))).trans (ShiftedDotted.eq_of_obj_eq rfl ?_)
  exact Fintype.sum_eq_single (f := fun _ : TraceHole => m) (toLex (Sum.inr 0))
    fun i hi => absurd (eq_box i) hi

/-- The closure of a cobordism in the box, without the shifts. -/
theorem closeBox_map_hom {O O' : Smoothing (2 + 2)} {m m' : ℤ} (C : DottedCobordism O O')
    (hC : Cob3Dotl.homMk R C ∈
      Cob3Dotl.shiftedHom R ⟨Cob3Dotl.of R O, m⟩ ⟨Cob3Dotl.of R O', m'⟩) :
    HEq ((closeBox R).map (ShiftedDotted.homMk R (X := ShiftedDotted.of R O m)
        (Y := ShiftedDotted.of R O' m') (Cob3Dotl.homMk R C) hC)).hom
      (Cob3Dotl.homMk R (closedCob C)) := by
  rw [closedCob, ← ArcDiagram.dotlMap_homMk R traceDiagram (isDrawable_cutCable _ _ _ _)
    (inBoxCob C)]
  have key : ∀ (A A' B B' : ∀ i : TraceHole,
        Cob3Dotl R (ArcDiagram.cutSizes (fun _ => 4) colourTwo i)) (_ : A = A') (_ : B = B')
      (f : ∀ i, A i ⟶ B i) (g : ∀ i, A' i ⟶ B' i) (_ : ∀ i, HEq (f i) (g i)),
      HEq (traceDiagram.dotlMap R (isDrawable_cutCable _ _ _ _) f)
        (traceDiagram.dotlMap R (isDrawable_cutCable _ _ _ _) g) := by
    rintro A A' B B' rfl rfl f g hfg
    rw [show f = g from funext fun i => eq_of_heq (hfg i)]
  refine key _ _ _ _ (funext fun i => congrArg (fun X => X.obj.obj) (update_inBox R O m i))
    (funext fun i => congrArg (fun X => X.obj.obj) (update_inBox R O' m' i)) _ _ fun i => ?_
  obtain rfl := eq_box i
  have conj : ∀ {A A' B B' : ShiftedDotted R (2 + 2)} (a : A = A') (b : B' = B) (v : A' ⟶ B'),
      HEq (eqToHom a ≫ v ≫ eqToHom b).hom v.hom := by
    rintro A _ B _ rfl rfl v
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (heq_of_eq (congrArg (fun v => InducedWideCategory.Hom.hom v)
    (slotUpdateHom_self _ _ _))).trans (conj _ _ _)

/-- The closure of a cobordism in the box. -/
theorem closeBox_map {O O' : Smoothing (2 + 2)} {m m' : ℤ} (C : DottedCobordism O O')
    (hC : Cob3Dotl.homMk R C ∈
      Cob3Dotl.shiftedHom R ⟨Cob3Dotl.of R O, m⟩ ⟨Cob3Dotl.of R O', m'⟩)
    (f : ShiftedDotted.of R (closed O) m ⟶ ShiftedDotted.of R (closed O') m')
    (hf : f.hom = Cob3Dotl.homMk R (closedCob C)) :
    (closeBox R).map (ShiftedDotted.homMk R (X := ShiftedDotted.of R O m)
        (Y := ShiftedDotted.of R O' m') (Cob3Dotl.homMk R C) hC) ≫ eqToHom (closeBox_obj R O' m') =
      eqToHom (closeBox_obj R O m) ≫ f :=
  ShiftedDotted.eqToHom_square (closeBox_obj R O m) (closeBox_obj R O' m') _ f
    ((closeBox_map_hom R C hC).trans (heq_of_eq hf.symm))

/-- The circles of the closure in the degree `-k`. -/
def loopObj : ℕ → ShiftedDotted R 0
  | 0 => ShiftedDotted.of R (closed strands) 0
  | k + 1 => ShiftedDotted.of R (closed turn) (2 * k + 1)

/-- They are the closures of the summands of the projector. -/
theorem closeBox_obj_eq : ∀ k, (closeBox R).obj (obj R k) = loopObj R k
  | 0 => closeBox_obj R strands 0
  | k + 1 => closeBox_obj R turn (2 * k + 1)

/-- Two circles merge. -/
def loopMerge : loopObj R 0 ⟶ loopObj R 1 :=
  ShiftedDotted.homMk R (Cob3Dotl.homMk R (closedCob saddle))
    (homMk_mem_shiftedHom R _ (by
      rw [show (closedCob saddle).deg = -1 by decide +kernel]; norm_num))

/-- A dot on the circle. -/
def loopDot (k : ℕ) : loopObj R (k + 1) ⟶ loopObj R (k + 2) :=
  ShiftedDotted.homMk R (Cob3Dotl.homMk R (closedCob dotUpper))
    (homMk_mem_shiftedHom R _ (by
      rw [show (closedCob dotUpper).deg = -2 by decide +kernel]; push_cast; ring))

/-- The maps between the circles: the merging, then alternately zero and twice the dot. -/
def loopDiff : ∀ k, loopObj R k ⟶ loopObj R (k + 1)
  | 0 => loopMerge R
  | k + 1 => if Even k then 0 else loopDot R k + loopDot R k

/-- They are the closures of the maps of the projector. -/
theorem closeBox_diff (k : ℕ) :
    (closeBox R).map (diff R k) ≫ eqToHom (closeBox_obj_eq R (k + 1)) =
      eqToHom (closeBox_obj_eq R k) ≫ loopDiff R k := by
  cases k with
  | zero => exact closeBox_map R saddle _ (loopMerge R) rfl
  | succ k =>
    have hu : (closeBox R).map (upper R k) ≫ eqToHom (closeBox_obj_eq R (k + 2)) =
        eqToHom (closeBox_obj_eq R (k + 1)) ≫ loopDot R k :=
      closeBox_map R dotUpper _ (loopDot R k) rfl
    have hl : (closeBox R).map (lower R k) ≫ eqToHom (closeBox_obj_eq R (k + 2)) =
        eqToHom (closeBox_obj_eq R (k + 1)) ≫ loopDot R k :=
      closeBox_map R dotLower _ (loopDot R k) (congrArg (Cob3Dotl.homMk R)
        (show closedCob dotUpper = closedCob dotLower by decide +kernel))
    by_cases hk : Even k
    · have e₁ : diff R (k + 1) = upper R k - lower R k := if_pos hk
      have e₂ : loopDiff R (k + 1) = 0 := if_pos hk
      rw [e₁, e₂, Functor.map_sub, Preadditive.sub_comp, hu, hl, sub_self, comp_zero]
    · have e₁ : diff R (k + 1) = upper R k + lower R k := if_neg hk
      have e₂ : loopDiff R (k + 1) = loopDot R k + loopDot R k := if_neg hk
      rw [e₁, e₂, Functor.map_add, Preadditive.add_comp, hu, hl, Preadditive.comp_add]

/-- Neighbouring maps compose to zero. -/
theorem loopDiff_comp (k : ℕ) : loopDiff R k ≫ loopDiff R (k + 1) = 0 := by
  have h : eqToHom (closeBox_obj_eq R k) ≫ loopDiff R k ≫ loopDiff R (k + 1) = 0 := by
    rw [← Category.assoc, ← closeBox_diff, Category.assoc, ← closeBox_diff, ← Category.assoc,
      ← Functor.map_comp, diff_comp, Functor.map_zero, zero_comp]
  rwa [← cancel_epi (eqToHom (closeBox_obj_eq R k)), comp_zero]

/-- **The closure of the projector on two strands** is `○○ → ○{1} → ○{3} → ⋯`. -/
theorem nonempty_traceComplex_iso :
    Nonempty (traceComplex R ≅
      Mat_.sequenceComplex (loopObj R) (loopDiff R) (loopDiff_comp R)) := by
  have hb : ∀ i, boundedAbove (traceHoles R i) :=
    boundedAbove_cableHoles R _ _ _ fun _ => ⟨0, fun _ => isZero_twoStrandProjector R⟩
  obtain ⟨φ⟩ := nonempty_iso_slotFunctor (C := fun i : TraceHole =>
      ShiftedDotted R (ArcDiagram.cutSizes (fun _ => 4) colourTwo i))
    (ArcDiagram.isSlotAdditive_shiftedDotOp R traceDiagram (isDrawable_cutCable _ _ _ _))
    (Or.inr rfl : StepsByOne (ComplexShape.down ℤ)) (toLex (Sum.inr 0)) eq_box
    (fun i => ShiftedDotted.of R (inBox turn i) 0) (traceHoles R) hb
  obtain ⟨ψ⟩ := nonempty_map_sequenceComplex_iso (obj R) (diff R) (closeBox R) (diff_comp R)
    (loopObj R) (loopDiff R) (loopDiff_comp R) (fun k => eqToIso (closeBox_obj_eq R k))
    fun k => by
      rw [eqToIso.hom, eqToIso.hom]
      exact closeBox_diff R k
  exact ⟨φ ≪≫ ψ⟩

end FurtherTheory.ColouredCircle
