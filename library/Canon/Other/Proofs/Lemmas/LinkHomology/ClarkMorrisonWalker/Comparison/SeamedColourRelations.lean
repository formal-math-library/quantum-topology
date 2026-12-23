import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.CollarPictures
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.SeamedColour
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.SurfaceDescent
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.Bracket

/-!
# The colour value respects the dotted relations

At `ω = i` the colour value of surfaces with closed seams vanishes on the sphere, the dotted sphere,
neck cutting, the fringe relations and the slide of a dot, glued anywhere between two diagrams
without marks.

## Main definitions

* `ClarkMorrisonWalker.localColour`: the value of a morphism.

## Main results

* `ClarkMorrisonWalker.localColour_comp`, `ClarkMorrisonWalker.localColour_ofSurface`.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker

open CategoryTheory BarNatan ComponentData Sum LocalPictures DisorientedSurface

/-- The unit `i` goes to the imaginary unit. -/
theorem toComplex_gaussianI : GaussianInt.toComplex (gaussianI : GaussianInt) = Complex.I := by
  simp [gaussianI, GaussianInt.toComplex_def]

/-- The unit `ω = i` goes to the imaginary unit. -/
theorem toComplex_gaussianUnitI :
    GaussianInt.toComplex (gaussianUnitI : GaussianInt) = Complex.I := by
  simp [gaussianUnitI, GaussianInt.toComplex_def]

/-- The inverse of `ω = i` goes to `-i`. -/
theorem toComplex_gaussianUnitI_inv :
    GaussianInt.toComplex ((gaussianUnitI⁻¹ : GaussianIntˣ) : GaussianInt) = -Complex.I := by
  rw [map_units_inv, toComplex_gaussianUnitI, Complex.inv_I]

/-- The weight of a degree in a colour among the complex numbers. -/
theorem toComplex_colourWeight (b : Bool) (e : ℤ) :
    GaussianInt.toComplex (colourWeight b e) = if b then Complex.I ^ e else 1 := by
  cases b
  · simp [colourWeight]
  · simp only [colourWeight, if_true]
    rw [← MonoidHom.coe_coe, ← Units.coe_map, map_zpow, Units.val_zpow_eq_zpow_val]
    exact congrArg (· ^ e) toComplex_gaussianI

/-- The value of the piece `q` with `n` dots. -/
def pieceColour {A P : Type} [Fintype A] [DecidableEq P] (κ : A → Bool) (piece : A → P) (q : P)
    (n : ℕ) : ℂ :=
  ∑ b : Bool, if ∀ a, piece a = q → κ a = b then
    (if b then Complex.I ^ (2 - ((Finset.univ.filter fun a => piece a = q).card : ℤ) - 2 * n)
      else 1) *
      (2⁻¹ : ℂ) ^ n else 0

/-- The value of pieces of genus zero with dots. -/
theorem dottedColourValue_pieces {A P : Type} [Fintype A] [DecidableEq P]
    (κ : A → Bool) (piece : A → P) (d : Finset A → ℕ) :
    dottedColourValue κ ((Finset.univ.image piece).val.map fun q : P =>
      ({ boundary := Finset.univ.filter fun a => piece a = q
         degree := 2 - ((Finset.univ.filter fun a => piece a = q).card : ℤ)
         dots := d (Finset.univ.filter fun a => piece a = q) } : ComponentData A)) =
      ∏ q ∈ Finset.univ.image piece,
        pieceColour κ piece q (d (Finset.univ.filter fun a => piece a = q)) := by
  classical
  simp only [dottedColourValue, colourValue, Multiset.map_map, Finset.prod_map_val,
    ← Finset.sum_eq_multiset_sum, _root_.map_prod, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib, Function.comp_apply]
  refine Finset.prod_congr rfl fun q _ => ?_
  simp only [componentColourValue, pieceColour, dropDots, _root_.map_sum, Finset.sum_mul,
    apply_ite GaussianInt.toComplex, _root_.map_zero, toComplex_colourWeight, ite_mul, zero_mul,
    Finset.mem_filter, Finset.mem_univ, true_and]

variable {S T U M : DisorientedSmoothing}

/-- The value of a surface built from dotted pieces of genus zero. -/
theorem seamedColour_withDots_ofPieces [IsEmpty M.Mark] {Z P : Type} [Fintype Z] [DecidableEq Z]
    [DecidableEq P] (o : M.Mark ⊕ DisorientedSmoothing.empty.Mark → Z) (h₁ h₂)
    (piece : SurfaceAtom M DisorientedSmoothing.empty Z → P) (h₃)
    (d : Finset (SurfaceAtom M DisorientedSmoothing.empty Z) → ℕ) (d' : P → ℕ)
    (hd : ∀ q, d (Finset.univ.filter fun a => piece a = q) = d' q) (x : M.Circle → Bool)
    (y : DisorientedSmoothing.empty.Circle → Bool) :
    (withDots (ofPieces o h₁ h₂ piece h₃) d).seamedColour x y =
      ∑ c : Z → Bool, seamSign c * ∏ q ∈ Finset.univ.image piece,
        pieceColour (sideColour x y c) piece q (d' q) := by
  have hreg : (withDots (ofPieces o h₁ h₂ piece h₃) d).seamRegions =
      (Finset.univ.image piece).val.map fun q : P =>
        ({ boundary := Finset.univ.filter fun a => piece a = q
           degree := 2 - ((Finset.univ.filter fun a => piece a = q).card : ℤ)
           dots := d (Finset.univ.filter fun a => piece a = q) } :
          ComponentData (SurfaceAtom M DisorientedSmoothing.empty Z)) := by
    refine (seamRegions_withDots (ofPieces o h₁ h₂ piece h₃) d).trans ?_
    refine (congrArg (Multiset.map _) (seamRegions_ofPieces o h₁ h₂ piece h₃)).trans ?_
    exact Multiset.map_map _ _ _
  unfold seamedColour
  rw [hreg]
  exact Finset.sum_congr rfl fun c _ =>
    congrArg (seamSign c * ·) ((dottedColourValue_pieces _ piece d).trans
      (Finset.prod_congr rfl fun q _ => congrArg _ (hd q)))

/-- The value of a surface built from pieces of genus zero. -/
theorem seamedColour_ofPieces [IsEmpty S.Mark] [IsEmpty T.Mark] {Z P : Type} [Fintype Z]
    [DecidableEq Z] [DecidableEq P] (o : S.Mark ⊕ T.Mark → Z) (h₁ h₂)
    (piece : SurfaceAtom S T Z → P) (h₃) (x : S.Circle → Bool) (y : T.Circle → Bool) :
    (ofPieces o h₁ h₂ piece h₃).seamedColour x y =
      ∑ c : Z → Bool, seamSign c * ∏ q ∈ Finset.univ.image piece,
        pieceColour (sideColour x y c) piece q 0 := by
  refine Finset.sum_congr rfl fun c _ => congrArg (seamSign c * ·) ?_
  refine (congrArg (dottedColourValue _) (seamRegions_ofPieces o h₁ h₂ piece h₃)).trans ?_
  exact dottedColourValue_pieces _ piece fun _ => 0

/-- A sum over the colourings of no seam. -/
theorem sum_empty_fun (F : (Empty → Bool) → ℂ) : ∑ c, F c = F Empty.elim :=
  Fintype.sum_subsingleton F _

/-- A closed region counts in both colours. -/
theorem seamedColour_closedRegion (g : ℕ) (d : ℕ)
    (x y : DisorientedSmoothing.empty.Circle → Bool) :
    (withDots (closedRegion g) fun _ => d).seamedColour x y =
      (1 + Complex.I ^ (2 - 2 * (g : ℤ) - 2 * d)) * (2⁻¹ : ℂ) ^ d := by
  classical
  have hreg : (withDots (closedRegion g) fun _ => d).seamRegions =
      {⟨∅, 2 - 2 * (g : ℤ), d⟩} := by
    simp only [seamRegions, withDots, closedRegion, Multiset.map_singleton]
    exact congrArg _ (ComponentData.ext rfl
      (by show (8 - 8 * (g : ℤ)) / 4 = 2 - 2 * (g : ℤ); omega) rfl)
  rw [seamedColour]
  erw [sum_empty_fun]
  rw [hreg]
  simp [dottedColourValue, colourValue, componentColourValue, dropDots, seamSign,
    toComplex_colourWeight, add_comm, add_mul]

/-- The two discs or the tube on two circles, with dots. -/
theorem seamedColour_twoCircles (x : (DisorientedSmoothing.ofCircles Bool).Circle → Bool)
    (y : DisorientedSmoothing.empty.Circle → Bool) :
    (twoCircles true).seamedColour x y =
      (withDots (twoCircles false) fun s => if inl true ∈ s then 1 else 0).seamedColour x y +
      (withDots (twoCircles false) fun s => if inl false ∈ s then 1 else 0).seamedColour x y := by
  have h₁ : Finset.univ.image (Sum.elim (fun c => true || c)
      (Sum.elim Fin.elim0 fun x => x.1.elim) : Bool ⊕ (Fin 0 ⊕ Empty × Bool) → Bool) = {true} := by
    decide
  have h₂ : Finset.univ.image (Sum.elim (fun c => false || c)
      (Sum.elim Fin.elim0 fun x => x.1.elim) : Bool ⊕ (Fin 0 ⊕ Empty × Bool) → Bool) =
        {true, false} := by
    decide
  have hc₁ : (Finset.univ.filter fun a : Bool ⊕ (Fin 0 ⊕ Empty × Bool) =>
      Sum.elim (fun c => true || c) (Sum.elim Fin.elim0 fun x => x.1.elim) a = true).card = 2 := by
    decide
  have hc₂ : ∀ q, (Finset.univ.filter fun a : Bool ⊕ (Fin 0 ⊕ Empty × Bool) =>
      Sum.elim (fun c => false || c) (Sum.elim Fin.elim0 fun x => x.1.elim) a = q).card = 1 := by
    decide
  refine (seamedColour_ofPieces _ _ _ _ _ x y).trans
    (Eq.trans ?_ (congrArg₂ (· + ·)
      (seamedColour_withDots_ofPieces _ _ _ _ _ _ (fun q => bif q then 1 else 0) (by decide) x y)
      (seamedColour_withDots_ofPieces _ _ _ _ _ _ (fun q => bif q then 0 else 1) (by decide)
        x y)).symm)
  simp only [sum_empty_fun]
  erw [h₁, h₂]
  simp only [Finset.prod_singleton, Finset.prod_pair Bool.false_ne_true.symm]
  simp only [pieceColour]
  erw [hc₁]
  repeat erw [hc₂]
  obtain ⟨a, b, rfl⟩ : ∃ a b, x = fun c => bif c then a else b :=
    ⟨x true, x false, by funext c; cases c <;> rfl⟩
  cases a <;> cases b <;>
    simp [seamSign, sideColour, Sum.forall] <;>
    ring_nf
  simp

/-- Discs and dotted discs with a small seam. -/
theorem seamedColour_seamDisc (x : (DisorientedSmoothing.ofCircles Unit).Circle → Bool)
    (y : DisorientedSmoothing.empty.Circle → Bool) :
    (seamDisc true).seamedColour x y = Complex.I * disc.seamedColour x y ∧
      (seamDisc false).seamedColour x y = -Complex.I * disc.seamedColour x y ∧
      (withDots (seamDisc true) fun s => if inl () ∈ s then 0 else 1).seamedColour x y =
        -(withDots (seamDisc true) fun s => if inl () ∈ s then 1 else 0).seamedColour x y ∧
      (withDots (seamDisc false) fun s => if inl () ∈ s then 1 else 0).seamedColour x y =
        -(withDots (seamDisc false) fun s => if inl () ∈ s then 0 else 1).seamedColour x y := by
  have h₁ : ∀ i, Finset.univ.image (Sum.elim (fun _ => !i) (Sum.elim Fin.elim0 Prod.snd) :
      Unit ⊕ (Fin 0 ⊕ Unit × Bool) → Bool) = {true, false} := by decide
  have h₂ : Finset.univ.image (fun _ => () : Unit ⊕ (Fin 0 ⊕ Empty × Bool) → Unit) = {()} := by
    decide
  have hc₁ : ∀ i q, (Finset.univ.filter fun a : Unit ⊕ (Fin 0 ⊕ Unit × Bool) =>
      Sum.elim (fun _ => !i) (Sum.elim Fin.elim0 Prod.snd) a = q).card =
        if q = !i then 2 else 1 := by
    decide
  have e : ∀ i, (seamDisc i).seamedColour x y = _ := fun i =>
    seamedColour_ofPieces _ _ _ _ _ x y
  have e' : ∀ i, (withDots (seamDisc i) fun s => if inl () ∈ s then 1 else 0).seamedColour x y =
      _ := fun i => seamedColour_withDots_ofPieces _ _ _ _ _ _
    (fun q => if q = !i then 1 else 0) (by cases i <;> decide) x y
  have e'' : ∀ i, (withDots (seamDisc i) fun s => if inl () ∈ s then 0 else 1).seamedColour x y =
      _ := fun i => seamedColour_withDots_ofPieces _ _ _ _ _ _
    (fun q => if q = !i then 0 else 1) (by cases i <;> decide) x y
  have e₀ : disc.seamedColour x y = _ := seamedColour_ofPieces _ _ _ _ _ x y
  rw [e, e, e'', e', e', e'', e₀]
  simp only [sum_empty_fun, FourMarks.sum_unit_fun]
  repeat erw [h₁]
  erw [h₂]
  simp only [Finset.prod_singleton, Finset.prod_pair Bool.false_ne_true.symm]
  simp only [pieceColour]
  repeat erw [hc₁]
  cases h : x () <;> simp [seamSign, sideColour, Sum.forall, h]
  ring_nf

set_option maxHeartbeats 800000 in
-- sixteen boundary colourings, each a sum over the colourings of the seams
/-- The facing seams under the collar are worth `-i` times the turned ones. -/
theorem seamedColour_closed (p : Bool)
    (x : (DisorientedSmoothing.ofCircles (Fin 3)).Circle → Bool)
    (y : DisorientedSmoothing.empty.Circle → Bool) :
    cond p ((FourMarks.closedOne p).seamedColour x y) ((FourMarks.closedTwo p).seamedColour x y) =
      -Complex.I *
        cond p ((FourMarks.closedTwo p).seamedColour x y)
          ((FourMarks.closedOne p).seamedColour x y) := by
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c, x = ![a, b, c] :=
    ⟨x 0, x 1, x 2, by funext i; fin_cases i <;> rfl⟩
  have h₁ : ∀ p, Finset.univ.image (Sum.elim (fun c : Fin 3 => decide (c = 2))
      (Sum.elim Fin.elim0 fun x : Unit × Bool => decide (x.2 ≠ p)) : _ ⊕ (Fin 0 ⊕ _) → Bool) =
        Finset.univ := by decide
  have h₂ : ∀ p, Finset.univ.image (Sum.elim id (Sum.elim Fin.elim0 (FourMarks.curveOf p)) :
      Fin 3 ⊕ (Fin 0 ⊕ Bool × Bool) → Fin 3) = Finset.univ := by decide
  have hc₁ : ∀ p q, (Finset.univ.filter fun a : Fin 3 ⊕ (Fin 0 ⊕ Unit × Bool) =>
      Sum.elim (fun c => decide (c = 2)) (Sum.elim Fin.elim0 fun x => decide (x.2 ≠ p)) a =
        q).card = if q = true then 2 else 3 := by
    decide
  have hc₂ : ∀ p q, (Finset.univ.filter fun a : Fin 3 ⊕ (Fin 0 ⊕ Bool × Bool) =>
      Sum.elim id (Sum.elim Fin.elim0 (FourMarks.curveOf p)) a = q).card =
        if q = 2 then 3 else 2 := by
    decide
  cases p <;>
    simp only [cond_true, cond_false, FourMarks.closedOne, FourMarks.closedTwo,
      seamedColour_ofPieces] <;>
    erw [FourMarks.sum_unit_fun, FourMarks.sum_bool_fun] <;> erw [h₁, h₂] <;>
    simp only [pieceColour] <;> erw [Fintype.prod_bool, Fintype.prod_bool, Fin.prod_univ_three,
      Fin.prod_univ_three, Fin.prod_univ_three, Fin.prod_univ_three] <;>
    (repeat erw [hc₁]) <;> (repeat erw [hc₂]) <;>
    cases a <;> cases b <;> cases c <;>
    simp [Fin.forall_fin_succ, Sum.forall, Prod.forall, seamSign, sideColour,
      FourMarks.curveOf]

/-- A picture beside a product has the value of the picture where the colours pass through. -/
theorem seamedColour_insertPicture (U : DisorientedSmoothing) [IsEmpty U.Mark]
    (Q : DisorientedSurface M DisorientedSmoothing.empty)
    (x : (DisorientedSmoothing.disjointUnion U M).Circle → Bool) (y : U.Circle → Bool) :
    (insertPicture U Q).seamedColour x y =
      if x ∘ inl = y then Q.seamedColour (x ∘ inr) Fin.elim0 else 0 := by
  classical
  rw [insertPicture_eq_relabel, seamedColour_relabel, seamedColour_sideBySide, seamedColour_refl,
    ite_mul, one_mul, zero_mul]
  exact if_congr Iff.rfl (congrArg (Q.seamedColour _) (funext fun e => e.elim0)) rfl

/-- A surface over an inserted picture sums over the colours of the picture. -/
theorem seamedColour_stack_insertPicture [IsEmpty S.Mark] [IsEmpty U.Mark] [IsEmpty M.Mark]
    (W : DisorientedSurface S (DisorientedSmoothing.disjointUnion U M))
    (Q : DisorientedSurface M DisorientedSmoothing.empty) (x : S.Circle → Bool)
    (y : U.Circle → Bool) :
    (W.stack (insertPicture U Q)).seamedColour x y =
      ∑ z, W.seamedColour x (Sum.elim y z) * Q.seamedColour z Fin.elim0 := by
  classical
  refine (seamedColour_stack W _ x y).trans ?_
  simp only [seamedColour_insertPicture, mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun w => w ∘ inr) (fun z => Sum.elim y z) (fun w _ => Finset.mem_univ _)
    (fun z _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩) (fun w hw => ?_) (fun z _ => rfl)
    fun w hw => ?_
  · funext a
    rcases a with a | a
    exacts [(congrFun (Finset.mem_filter.1 hw).2 a).symm, rfl]
  · congr 2
    funext a
    rcases a with a | a
    exacts [congrFun (Finset.mem_filter.1 hw).2 a, rfl]

/-- The dotted relations, glued under any surface between markless diagrams, have value zero. -/
theorem seamedColour_relation {r : DisorientedPicture GaussianInt}
    (hr : r ∈ dottedNeckRelations GaussianInt gaussianUnitI) [IsEmpty S.Mark] [IsEmpty U.Mark]
    (W : DisorientedSurface S (DisorientedSmoothing.disjointUnion U r.1)) (x : S.Circle → Bool)
    (y : U.Circle → Bool) :
    (r.2.sum fun Q a =>
      GaussianInt.toComplex a * (W.stack (insertPicture U Q)).seamedColour x y) = 0 := by
  classical
  change (Finsupp.liftAddHom fun Q => (AddMonoidHom.mulRight
    ((W.stack (insertPicture U Q)).seamedColour x y)).comp GaussianInt.toComplex.toAddMonoidHom)
      r.2 = 0
  simp only [dottedNeckRelations, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [_root_.map_sub, Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_comp,
      AddMonoidHom.coe_mulRight, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe,
      Function.comp_apply, _root_.map_one, _root_.map_pow, one_mul,
      toComplex_gaussianUnitI, toComplex_gaussianUnitI_inv]
  · simp only [seamedColour_stack_insertPicture]
    refine Finset.sum_eq_zero fun z _ => mul_eq_zero_of_right _ ?_
    have : (withDots (closedRegion 0) fun _ => 0) = closedRegion 0 := by
      simp [withDots, closedRegion]
    rw [← this, seamedColour_closedRegion]
    norm_num
  · simp only [seamedColour_stack_insertPicture, ← Finset.sum_sub_distrib, ← mul_sub]
    refine Finset.sum_eq_zero fun z _ => mul_eq_zero_of_right _ ?_
    rw [seamedColour_closedRegion, seamedColour_refl, if_pos (Subsingleton.elim _ _)]
    norm_num
  · simp only [seamedColour_stack_insertPicture, ← Finset.sum_sub_distrib, ← mul_sub]
    refine Finset.sum_eq_zero fun z _ => mul_eq_zero_of_right _ ?_
    rw [seamedColour_twoCircles, sub_sub, sub_self]
  · simp only [seamedColour_stack_insertPicture, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [(seamedColour_seamDisc z _).1]
    ring
  · simp only [seamedColour_stack_insertPicture, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [(seamedColour_seamDisc z _).2.1]
    ring
  · obtain ⟨p, hp⟩ := FourMarks.exists_paired W
    have key : ∀ Q : DisorientedSurface fourMarks DisorientedSmoothing.empty,
        (W.stack (insertPicture U Q)).seamedColour x y =
          ∑ z, (FourMarks.cut W p hp).seamedColour x (Sum.elim y z) *
            ((FourMarks.collar p).stack Q).seamedColour z Fin.elim0 := fun Q => by
      rw [(isHomeomorphic_stack_insertPicture_cut hp Q).seamedColour_eq]
      exact seamedColour_stack_insertPicture _ _ x y
    simp only [key, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun z _ => ?_
    obtain ⟨h₁, h₂⟩ := FourMarks.isHomeomorphic_collar_stack p
    have h := seamedColour_closed p z Fin.elim0
    rw [← FourMarks.picture_eq.1, ← FourMarks.picture_eq.2]
    cases p
    · rw [h₁.seamedColour_eq]
      erw [h₂.seamedColour_eq]
      rw [cond_false, cond_false] at h
      rw [h]
      ring
    · rw [h₁.seamedColour_eq]
      erw [h₂.seamedColour_eq]
      rw [cond_true, cond_true] at h
      rw [h]
      ring
  · simp only [seamedColour_stack_insertPicture, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [(seamedColour_seamDisc z _).2.2.1, neg_sq, Complex.I_sq]
    ring
  · simp only [seamedColour_stack_insertPicture, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [(seamedColour_seamDisc z _).2.2.2, neg_sq, Complex.I_sq]
    ring

/-- The value of a morphism between markless diagrams under colours of their circles. -/
def localColour [IsEmpty S.Mark] [IsEmpty T.Mark] (x : S.Circle → Bool) (y : T.Circle → Bool) :
    ((DisorientedLocalCob.of S :
        DisorientedLocalCob (dottedNeckRelations GaussianInt gaussianUnitI)) ⟶
      DisorientedLocalCob.of T) →+ ℂ :=
  localValue GaussianInt.toComplex (fun f : DisorientedSurface S T => f.seamedColour x y)
    (fun _ _ h => congrFun (congrFun h.seamedColour_eq x) y)
    fun _ hr W => seamedColour_relation hr W x y

/-- The value of the class of a surface. -/
theorem localColour_ofSurface [IsEmpty S.Mark] [IsEmpty T.Mark] (x : S.Circle → Bool)
    (y : T.Circle → Bool) (f : DisorientedSurface S T) :
    localColour x y (DisorientedLocalCob.ofSurface f) = f.seamedColour x y :=
  localValue_ofSurface ..

/-- The value of a composite is the sum over the colours in the middle. -/
theorem localColour_comp [IsEmpty S.Mark] [IsEmpty T.Mark] [IsEmpty U.Mark]
    (f : (DisorientedLocalCob.of S :
        DisorientedLocalCob (dottedNeckRelations GaussianInt gaussianUnitI)) ⟶
      DisorientedLocalCob.of T)
    (g : (DisorientedLocalCob.of T :
        DisorientedLocalCob (dottedNeckRelations GaussianInt gaussianUnitI)) ⟶
      DisorientedLocalCob.of U) (x : S.Circle → Bool) (z : U.Circle → Bool) :
    localColour x z (f ≫ g) = ∑ y, localColour x y f * localColour y z g :=
  localValue_comp (v₁ := fun y f => f.seamedColour x y) (v₂ := fun y g => g.seamedColour y z)
    GaussianInt.toComplex (fun f g => seamedColour_stack f g x z) f g

/-- Scalars come out through `i ↦ i`. -/
theorem localColour_smul [IsEmpty S.Mark] [IsEmpty T.Mark] (x : S.Circle → Bool)
    (y : T.Circle → Bool) (c : GaussianInt)
    (f : (DisorientedLocalCob.of S :
        DisorientedLocalCob (dottedNeckRelations GaussianInt gaussianUnitI)) ⟶
      DisorientedLocalCob.of T) :
    localColour x y (c • f) = GaussianInt.toComplex c * localColour x y f :=
  localValue_smul ..

end Canon.ClarkMorrisonWalker

end
