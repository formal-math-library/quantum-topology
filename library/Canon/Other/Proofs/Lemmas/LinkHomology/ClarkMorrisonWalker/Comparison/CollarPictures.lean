import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.FourMarksCut
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.SeamAnnulus

/-!
# Facing and turned seams under the collar

Closed off by two seams joining its marks as the collar does, the collar has two closed seams;
closed off the other way, one. As surfaces on three circles the facing seams so closed are worth
`ω⁻¹` times the turned ones.

## Main results

* `ClarkMorrisonWalker.FourMarks.seamedCoeff_collar_stack`.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker.FourMarks

open BarNatan ComponentData Sum DisorientedSurface LocalPictures LinkHomology

/-- The piece of the picture at a side of one of its seams. -/
def pictureSide (q : Bool) : SurfaceAtom fourMarks DisorientedSmoothing.empty Bool → Option Bool :=
  Sum.elim Empty.elim (Sum.elim Fin.elim0 fun x =>
    cond q (if x.2 then some x.1 else none) (if x.2 then none else some x.1))

/-- The picture whose seams join marks of one row (`q`: the turned seams) or of one column (the
facing seams). -/
def picture (q : Bool) : DisorientedSurface fourMarks DisorientedSmoothing.empty :=
  ofPieces (Z := Bool) (Sum.elim (seamIndex q) Empty.elim) (by cases q <;> decide)
    (by cases q <;> decide) (pictureSide q) (by cases q <;> decide)

/-- The two pictures are the facing and the turned seams. -/
theorem picture_eq : picture false = facingSeams ∧ picture true = turnedSeams :=
  ⟨rfl, rfl⟩

/-- Two strips and the disc between them. -/
theorem regions_picture (q : Bool) :
    (picture q).regions = (Finset.univ : Finset (Option Bool)).val.map fun v =>
        (⟨Finset.univ.filter fun a => pictureSide q a = v, if v = none then 0 else 2, 0⟩ :
          ComponentData (SurfaceAtom fourMarks DisorientedSmoothing.empty Bool)) := by
  have himg : Finset.univ.image (pictureSide q) = Finset.univ := by cases q <;> decide
  unfold picture ofPieces
  dsimp only
  rw [himg]
  refine Multiset.map_congr rfl fun v _ => ComponentData.ext rfl ?_ rfl
  show 4 * (2 - _) - _ = (if v = none then 0 else 2 : ℤ)
  rw [funext (boundaryCurve_eq_filter (Sum.elim (seamIndex q) Empty.elim) (pictureSide q)
    (by cases q <;> decide) (by cases q <;> decide))]
  revert q v
  decide +kernel

/-- The collar closed by two seams. -/
def closedTwo (p : Bool) :
    DisorientedSurface (DisorientedSmoothing.ofCircles (Fin 3)) DisorientedSmoothing.empty :=
  ofPieces (Z := Bool) (fun m => m.elim Empty.elim Empty.elim) (fun z => by simp) (fun z => by simp)
    (Sum.elim id (Sum.elim Fin.elim0 (curveOf p))) fun x => x.1.elim Empty.elim Empty.elim

/-- The collar closed by one seam. -/
def closedOne (p : Bool) :
    DisorientedSurface (DisorientedSmoothing.ofCircles (Fin 3)) DisorientedSmoothing.empty :=
  ofPieces (Z := Unit) (fun m => m.elim Empty.elim Empty.elim) (fun z => by simp) (fun z => by simp)
    (Sum.elim (fun c => decide (c = 2)) (Sum.elim Fin.elim0 fun x => decide (x.2 ≠ p)))
    fun x => x.1.elim Empty.elim Empty.elim

variable {R : Type} [CommRing R]

/-- The value of genus zero pieces: one if each has total weight one, counting its dots. -/
theorem stateValue_map_pieces {A P : Type} [Fintype A] [DecidableEq P]
    (piece : A → P) (w : A → ℕ) (d : Finset A → ℕ) :
    stateValue R w ((Finset.univ.image piece).val.map fun q : P =>
      ({ boundary := Finset.univ.filter fun a => piece a = q
         degree := 2 - ((Finset.univ.filter fun a => piece a = q).card : ℤ)
         dots := d (Finset.univ.filter fun a => piece a = q) } : ComponentData A)) =
      ∏ q ∈ Finset.univ.image piece,
        if d (Finset.univ.filter fun a => piece a = q) + (∑ a, if piece a = q then w a else 0) = 1
        then 1 else 0 := by
  rw [stateValue, Multiset.map_map, Finset.prod_map_val]
  refine Finset.prod_congr rfl fun q _ => ?_
  simp [componentValue, ComponentData.genus, Finset.sum_filter]

/-- A sum over colourings of one seam. -/
theorem sum_unit_fun (F : (Unit → Bool) → R) :
    ∑ σ, F σ = F (fun _ => true) + F fun _ => false := by
  have h : (Finset.univ : Finset (Unit → Bool)) = {fun _ => true, fun _ => false} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_singleton]

/-- A sum over colourings of two seams. -/
theorem sum_bool_fun (F : (Bool → Bool) → R) :
    ∑ σ, F σ = F (fun _ => true) + F id + F not + F fun _ => false := by
  have h : (Finset.univ : Finset (Bool → Bool)) = {fun _ => true, id, not, fun _ => false} := by
    decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- The value of a surface built from pieces of genus zero. -/
theorem seamedCoeff_ofPieces {S T : DisorientedSmoothing} [IsEmpty S.Mark] [IsEmpty T.Mark]
    {Z P : Type} [Fintype Z] [DecidableEq Z] [DecidableEq P] (o : S.Mark ⊕ T.Mark → Z) (h₁ h₂)
    (piece : SurfaceAtom S T Z → P) (h₃) (ω : Rˣ) (x : S.Circle → KhovanovLabel)
    (y : T.Circle → KhovanovLabel) :
    (ofPieces o h₁ h₂ piece h₃).seamedCoeff ω x y =
      ∑ σ : Z → Bool, (∏ z, if σ z = true then (ω : R) else ((ω⁻¹ : Rˣ) : R)) *
        ∏ q ∈ Finset.univ.image piece, if (∑ a, if piece a = q then
          endWeight x (Sum.elim y (seamLabel σ)) a else 0) = 1 then 1 else 0 := by
  refine Finset.sum_congr rfl fun σ _ => congrArg _ ?_
  rw [seamRegions_ofPieces]
  exact (stateValue_map_pieces piece _ fun _ => 0).trans
    (Finset.prod_congr rfl fun q _ => if_congr (iff_of_eq (congrArg (· = 1) (zero_add _))) rfl rfl)

/-- The facing seams under the collar are worth `ω⁻¹` times the turned ones. -/
theorem seamedCoeff_closed (ω : Rˣ) (p : Bool)
    (x : (DisorientedSmoothing.ofCircles (Fin 3)).Circle → KhovanovLabel)
    (y : DisorientedSmoothing.empty.Circle → KhovanovLabel) :
    cond p ((closedOne p).seamedCoeff ω x y) ((closedTwo p).seamedCoeff ω x y) =
      ((ω⁻¹ : Rˣ) : R) *
        cond p ((closedTwo p).seamedCoeff ω x y) ((closedOne p).seamedCoeff ω x y) := by
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c, x = ![a, b, c] :=
    ⟨x 0, x 1, x 2, by funext i; fin_cases i <;> rfl⟩
  have h₁ : ∀ p, Finset.univ.image (Sum.elim (fun c : Fin 3 => decide (c = 2))
      (Sum.elim Fin.elim0 fun x : Unit × Bool => decide (x.2 ≠ p)) : _ ⊕ (Fin 0 ⊕ _) → Bool) =
        Finset.univ := by decide
  have h₂ : ∀ p, Finset.univ.image (Sum.elim id (Sum.elim Fin.elim0 (curveOf p)) :
      Fin 3 ⊕ (Fin 0 ⊕ Bool × Bool) → Fin 3) = Finset.univ := by decide
  cases p <;>
    simp only [cond_true, cond_false, closedOne, closedTwo, seamedCoeff_ofPieces] <;>
    erw [sum_unit_fun, sum_bool_fun] <;> erw [h₁, h₂] <;>
    cases a <;> cases b <;> cases c <;>
    simp [Fin.prod_univ_three, Fin.sum_univ_three, Fintype.sum_prod_type, endWeight, seamLabel,
      curveOf, Finset.filter_insert, Finset.filter_singleton, pow_two]

/-- The seams of a stack under a naming that is compatible and connected. -/
theorem exists_seamEquiv {S T U : DisorientedSmoothing} (f : DisorientedSurface S T)
    (g : DisorientedSurface T U) {Z : Type} (k : f.Seam ⊕ g.Seam → Z) (sect : Z → f.Seam ⊕ g.Seam)
    (hk : ∀ m, k (inl (f.seamOf (inr m))) = k (inr (g.seamOf (inl m))))
    (hsect : ∀ z, k (sect z) = z)
    (hconn : ∀ a, (Quot.mk _ a : f.StackedSeam g) = Quot.mk _ (sect (k a))) :
    ∃ e : f.StackedSeam g ≃ Z, ∀ a, e (Quot.mk _ a) = k a :=
  ⟨{ toFun := Quot.lift k fun _ _ ⟨m, ha, hb⟩ => by subst ha hb; exact hk m
     invFun := fun z => Quot.mk _ (sect z)
     left_inv := Quot.ind fun a => (hconn a).symm
     right_inv := hsect }, fun _ => rfl⟩

/-- The atoms of the collar under a picture, with their seams named. -/
abbrev CollarAtom (Z : Type) : Type :=
  Fin 3 ⊕ (Empty ⊕ (Fin 0 ⊕ Z × Bool))

/-- The atoms of the collar among them. -/
def collarLower {Z : Type} (k : Bool ⊕ Bool → Z) :
    SurfaceAtom (DisorientedSmoothing.ofCircles (Fin 3)) fourMarks Bool → CollarAtom Z :=
  Sum.map id (Sum.map id fun x => inr (k (inl x.1), x.2))

/-- The atoms of the picture among them. -/
def collarUpper {Z : Type} (k : Bool ⊕ Bool → Z) :
    SurfaceAtom fourMarks DisorientedSmoothing.empty Bool → CollarAtom Z :=
  inr ∘ Sum.map id (Sum.map id fun x => (k (inr x.1), x.2))

/-- The glued regions of the collar under a picture. -/
def collarGlued {Z : Type} [Fintype Z] [DecidableEq Z] (k : Bool ⊕ Bool → Z) (p q : Bool) :
    Multiset (ComponentData (SurfaceAtom (DisorientedSmoothing.ofCircles (Fin 3))
      DisorientedSmoothing.empty Z)) :=
  (amalgamate ((collar p).regions.map (ComponentData.map (collarLower k)) +
    (picture q).regions.map (ComponentData.map (collarUpper k)))).map (comap (Sum.map id inr))

/-- Components can be compared by their three data. -/
local instance {A : Type} [DecidableEq A] : DecidableEq (ComponentData A) := fun p q =>
  decidable_of_iff (p.boundary = q.boundary ∧ p.degree = q.degree ∧ p.dots = q.dots)
    ComponentData.ext_iff.symm

/-- A stack is homeomorphic to a surface with the seams and regions of the stack. -/
theorem isHomeomorphic_stack_of_regions {S T U : DisorientedSmoothing}
    (f : DisorientedSurface S T) (g : DisorientedSurface T U) (h : DisorientedSurface S U)
    (e : f.StackedSeam g ≃ h.Seam) (he : ∀ m, e (stackedSeamOf f g m) = h.seamOf m)
    (H : ((amalgamate (stackPieces f g)).map (comap (outerAtom f g))).map
      (ComponentData.map (renameSeams e)) = h.regions) : (f.stack g).IsHomeomorphic h :=
  ⟨e, he, H⟩

/-- A stack of collar and picture whose seams are named is a surface with the glued regions. -/
theorem isHomeomorphic_of_collarGlued {Z : Type} [Fintype Z] [DecidableEq Z] (p q : Bool)
    (k : Bool ⊕ Bool → Z) (e : (collar p).StackedSeam (picture q) ≃ Z)
    (he : ∀ a, e (Quot.mk _ a) = k a)
    (h : DisorientedSurface (DisorientedSmoothing.ofCircles (Fin 3)) DisorientedSmoothing.empty)
    (e' : Z ≃ h.Seam)
    (H : (collarGlued k p q).map (ComponentData.map (renameSeams e')) = h.regions) :
    ((collar p).stack (picture q)).IsHomeomorphic h := by
  refine isHomeomorphic_stack_of_regions _ _ h (e.trans e')
    (fun m => m.elim Empty.elim Empty.elim) ?_
  let Φ : (collar p).StackAtom (picture q) → CollarAtom Z :=
    Sum.map id (Sum.map id (Sum.map id (Prod.map e id)))
  have hΦ : Function.Injective Φ := Function.injective_id.sumMap (Function.injective_id.sumMap
    (Function.injective_id.sumMap (e.injective.prodMap Function.injective_id)))
  have hl : Φ ∘ lowerAtom (collar p) (picture q) = collarLower k := by
    funext a; rcases a with a | a | ⟨z, b⟩
    · rfl
    · exact a.elim
    · exact congrArg (fun w => inr (inr (inr (w, b)))) (he (inl z))
  have hu : Φ ∘ upperAtom (collar p) (picture q) = collarUpper k := by
    funext a; rcases a with a | a | ⟨z, b⟩
    · exact a.elim
    · exact a.elim0
    · exact congrArg (fun w => inr (inr (inr (w, b)))) (he (inr z))
  have key : (amalgamate (stackPieces (collar p) (picture q))).map (ComponentData.map Φ) =
      amalgamate (((collar p).regions.map (ComponentData.map (collarLower k))) +
        (picture q).regions.map (ComponentData.map (collarUpper k))) := by
    refine Eq.trans (amalgamate_map hΦ (X := stackPieces (collar p) (picture q))).symm ?_
    refine congrArg amalgamate ((Multiset.map_add _ _ _).trans (congrArg₂ (· + ·) ?_ ?_))
    · refine (Multiset.map_map _ _ _).trans (Multiset.map_congr rfl fun r _ => ?_)
      exact (ComponentData.map_map _ _ r).trans (congrArg (fun k => ComponentData.map k r) hl)
    · refine (Multiset.map_map _ _ _).trans (Multiset.map_congr rfl fun r _ => ?_)
      exact (ComponentData.map_map _ _ r).trans (congrArg (fun k => ComponentData.map k r) hu)
  have hglued : collarGlued k p q = ((amalgamate (stackPieces (collar p) (picture q))).map
      (ComponentData.map Φ)).map (comap (Sum.map id inr)) :=
    congrArg (Multiset.map (comap (Sum.map id inr))) key.symm
  refine Eq.trans ?_ ((congrArg (fun M => M.map (ComponentData.map (renameSeams e')))
    hglued).symm.trans H)
  refine (Multiset.map_map _ _ _).trans (Eq.trans ?_ ((Multiset.map_map _ _ _).trans
    (Multiset.map_map _ _ _)).symm)
  refine Multiset.map_congr rfl fun r _ => ?_
  refine ComponentData.ext (Finset.ext fun a => ?_) rfl rfl
  simp only [Function.comp_apply]
  simp only [map_boundary, Finset.mem_image, mem_comap_boundary]
  constructor
  · rintro ⟨b, hb, rfl⟩
    refine ⟨renameSeams e b, ⟨outerAtom _ _ b, hb, ?_⟩, ?_⟩ <;>
      rcases b with b | b | ⟨w, i⟩ <;> rfl
  · rintro ⟨b, ⟨c, hc, hcb⟩, rfl⟩
    refine ⟨renameSeams e.symm b, ?_, ?_⟩
    · obtain rfl : c = outerAtom _ _ (renameSeams e.symm b) := hΦ (hcb.trans (by
        rcases b with b | b | ⟨w, i⟩ <;> simp [Φ, outerAtom, renameSeams]))
      exact hc
    · rcases b with b | b | ⟨w, i⟩ <;> simp [renameSeams]

/-- The collar under the picture with seams along its own pairing has two closed seams, under
the other one. -/
theorem isHomeomorphic_collar_stack (p : Bool) :
    ((collar p).stack (picture p)).IsHomeomorphic (closedTwo p) ∧
    ((collar p).stack (picture (!p))).IsHomeomorphic (closedOne p) := by
  constructor
  · obtain ⟨e, he⟩ := exists_seamEquiv (collar p) (picture p) (Sum.elim id id) inl (fun _ => rfl)
      (fun _ => rfl) (by
        rintro (i | i)
        · rfl
        · refine (Quot.sound ⟨seamMark p i, congrArg inl ?_, congrArg inr ?_⟩).symm <;>
            cases p <;> cases i <;> rfl)
    refine isHomeomorphic_of_collarGlued p p _ e he _ (Equiv.refl Bool) ?_
    unfold collarGlued
    rw [regions_collar, regions_picture, ← map_scale_seamRegions (closedTwo p)]
    erw [seamRegions_ofPieces (S := DisorientedSmoothing.ofCircles (Fin 3))
      (T := DisorientedSmoothing.empty)]
    cases p <;> exact @of_decide_eq_true _ (Multiset.decidableEq _ _) (by decide +kernel)
  · obtain ⟨e, he⟩ := exists_seamEquiv (collar p) (picture (!p)) (fun _ => ()) (fun _ => inl false)
      (fun _ => rfl) (fun _ => rfl) (by
        have hm : ∀ i j, ∃ m : fourMarks.Mark, seamIndex p m = i ∧ seamIndex (!p) m = j := by
          cases p <;> decide
        have cross : ∀ i j, (Quot.mk _ (inl i) : (collar p).StackedSeam (picture (!p))) =
            Quot.mk _ (inr j) := fun i j => by
          obtain ⟨m, h₁, h₂⟩ := hm i j
          exact Quot.sound ⟨m, congrArg inl h₁.symm, congrArg inr h₂.symm⟩
        rintro (i | i)
        · exact (cross i false).trans (cross false false).symm
        · exact (cross false i).symm)
    refine isHomeomorphic_of_collarGlued p (!p) _ e he _ (Equiv.refl Unit) ?_
    unfold collarGlued
    rw [regions_collar, regions_picture, ← map_scale_seamRegions (closedOne p)]
    erw [seamRegions_ofPieces (S := DisorientedSmoothing.ofCircles (Fin 3))
      (T := DisorientedSmoothing.empty)]
    cases p <;> exact @of_decide_eq_true _ (Multiset.decidableEq _ _) (by decide +kernel)

/-- Under either collar the facing seams are worth `ω⁻¹` times the turned ones. -/
theorem seamedCoeff_collar_stack (ω : Rˣ) (p : Bool)
    (x : (DisorientedSmoothing.ofCircles (Fin 3)).Circle → KhovanovLabel)
    (y : DisorientedSmoothing.empty.Circle → KhovanovLabel) :
    ((collar p).stack facingSeams).seamedCoeff ω x y =
      ((ω⁻¹ : Rˣ) : R) * ((collar p).stack turnedSeams).seamedCoeff ω x y := by
  have h := seamedCoeff_closed (R := R) ω p x y
  obtain ⟨h₁, h₂⟩ := isHomeomorphic_collar_stack p
  rw [← picture_eq.1, ← picture_eq.2]
  cases p
  · rw [h₁.seamedCoeff_eq ω]
    erw [h₂.seamedCoeff_eq ω]
    exact h
  · rw [h₁.seamedCoeff_eq ω]
    erw [h₂.seamedCoeff_eq ω]
    exact h

end Canon.ClarkMorrisonWalker.FourMarks

end
