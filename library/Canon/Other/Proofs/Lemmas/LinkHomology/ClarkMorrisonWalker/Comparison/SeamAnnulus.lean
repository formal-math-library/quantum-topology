import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.OpenSeam
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.PlainFunctor

/-!
# A seamed annulus as dotted discs

Modulo the dotted relations an annulus with a seam as its core is `ω` times the two discs with a
dot on the fringed one plus `ω⁻¹` times those with a dot on the other: cut the neck on one side of
the seam, slide the dot and remove the seam.

## Main results

* `ClarkMorrisonWalker.ofSurface_insertPicture_seamAnnulus`.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker

open CategoryTheory BarNatan ComponentData Sum DisorientedSurface LocalPictures DottedDescent

variable {S T U M M' : DisorientedSmoothing}

namespace DisorientedSurface

/-- A surface with other numbers of dots on its regions, told apart by their boundaries. -/
def dotRegions (Y : DisorientedSurface S T) (d : Finset (SurfaceAtom S T Y.Seam) → ℕ) :
    DisorientedSurface S T where
  Seam := Y.Seam
  seamOf := Y.seamOf
  card_ends_le := Y.card_ends_le
  card_entries_eq := Y.card_entries_eq
  regions := Y.regions.map fun p => ⟨p.boundary, p.degree, d p.boundary⟩
  countP_eq_one a := by
    rw [Multiset.countP_map, ← Multiset.countP_eq_card_filter]
    exact Y.countP_eq_one a
  isRegion p hp := by
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
    exact Y.isRegion q hq

variable [IsEmpty S.Mark] [IsEmpty T.Mark]

/-- The Euler characteristics of the pieces of a surface built from pieces. -/
theorem seamRegions_ofPieces {Z P : Type} [Fintype Z] [DecidableEq Z] [DecidableEq P]
    (o : S.Mark ⊕ T.Mark → Z) (h₁ h₂) (piece : SurfaceAtom S T Z → P) (h₃) :
    (ofPieces o h₁ h₂ piece h₃).seamRegions = (Finset.univ.image piece).val.map fun q : P =>
      ({ boundary := Finset.univ.filter fun a => piece a = q
         degree := 2 - ((Finset.univ.filter fun a => piece a = q).card : ℤ)
         dots := 0 } : ComponentData (SurfaceAtom S T Z)) := by
  refine (Multiset.map_map _ _ _).trans (Multiset.map_congr rfl fun q _ => ?_)
  refine ComponentData.ext rfl ?_ rfl
  show (4 * (2 - _) - _) / 4 = (_ : ℤ)
  rw [funext (boundaryCurve_of_markless o),
    Finset.card_image_of_injective _ Finset.singleton_injective,
    Finset.eq_empty_of_isEmpty (Finset.univ.filter _ : Finset (BoundarySide S T))]
  simp

omit [IsEmpty S.Mark] [IsEmpty T.Mark] in
/-- Dots do not change Euler characteristics. -/
theorem seamRegions_dotRegions (Y : DisorientedSurface S T)
    (d : Finset (SurfaceAtom S T Y.Seam) → ℕ) :
    (Y.dotRegions d).seamRegions =
      Y.seamRegions.map fun p => ⟨p.boundary, p.degree, d p.boundary⟩ :=
  by simp only [seamRegions, dotRegions, Multiset.map_map]; rfl

/-- Dots on a picture do not change Euler characteristics. -/
theorem seamRegions_withDots (Y : DisorientedSurface M DisorientedSmoothing.empty)
    (d : Finset (SurfaceAtom M DisorientedSmoothing.empty Y.Seam) → ℕ) :
    (withDots Y d).seamRegions =
      Y.seamRegions.map fun p => ⟨p.boundary, p.degree, d p.boundary⟩ :=
  by simp only [seamRegions, withDots, Multiset.map_map]; rfl

variable [IsEmpty U.Mark]

/-- The atoms of a stack as those of a surface with the seams of both layers. -/
def stackRename {Z Z' Z'' : Type} (e : Z ⊕ Z' → Z'') :
    (S.Circle ⊕ Z × Bool) ⊕ (U.Circle ⊕ Z' × Bool) → SurfaceAtom S U Z'' :=
  Sum.elim (Sum.elim inl fun z => inr (inr (e (inl z.1), z.2)))
    (Sum.elim (inr ∘ inl) fun z => inr (inr (e (inr z.1), z.2)))

/-- A stack is homeomorphic to a surface whose regions are its glued regions. -/
theorem isHomeomorphic_stack_of_gluedFamily (f : DisorientedSurface S T)
    (g : DisorientedSurface T U) (h : DisorientedSurface S U) (e : f.Seam ⊕ g.Seam ≃ h.Seam)
    (H : (gluedFamily (f.seamRegions.map (ComponentData.map lowerSplit)) g.seamRegions).map
      (ComponentData.map (stackRename e)) = h.seamRegions) :
    (f.stack g).IsHomeomorphic h := by
  refine ⟨(stackedSeamEquiv f g).symm.trans e, fun m => isEmptyElim m, ?_⟩
  rw [← map_scale_seamRegions (f.stack g), seamRegions_stack, ← map_scale_seamRegions h, ← H]
  refine (Multiset.map_map _ _ _).trans ((Multiset.map_map _ _ _).trans
    (((Multiset.map_congr rfl fun p _ => ?_)).trans (Multiset.map_map _ _ _).symm))
  refine ComponentData.ext ?_ rfl rfl
  show (p.boundary.image (stackSplit f g)).image _ = p.boundary.image (stackRename e)
  refine Finset.image_image.trans (Finset.image_congr fun a _ => ?_)
  rcases a with (a | a) | (a | a) <;> rfl

/-- Two stacks with the same glued regions are homeomorphic. -/
theorem isHomeomorphic_stack_stack {T' : DisorientedSmoothing} [IsEmpty T'.Mark] {Z : Type}
    [DecidableEq Z] (f : DisorientedSurface S T) (g : DisorientedSurface T U)
    (f' : DisorientedSurface S T') (g' : DisorientedSurface T' U) (e : f.Seam ⊕ g.Seam ≃ Z)
    (e' : f'.Seam ⊕ g'.Seam ≃ Z)
    (H : (gluedFamily (f.seamRegions.map (ComponentData.map lowerSplit)) g.seamRegions).map
        (ComponentData.map (stackRename e)) =
      (gluedFamily (f'.seamRegions.map (ComponentData.map lowerSplit)) g'.seamRegions).map
        (ComponentData.map (stackRename e'))) : (f.stack g).IsHomeomorphic (f'.stack g') := by
  let k := e'.symm.trans (stackedSeamEquiv f' g')
  refine isHomeomorphic_stack_of_gluedFamily f g (f'.stack g') (e.trans k) ?_
  rw [seamRegions_stack]
  have h := congrArg (Multiset.map (ComponentData.map (renameSeams (S := S) (T := U) k))) H
  rw [Multiset.map_map, Multiset.map_map] at h
  refine Eq.trans (Multiset.map_congr rfl fun p _ => ?_) (h.trans
    (Multiset.map_congr rfl fun p _ => ?_))
  · refine ComponentData.ext ?_ rfl rfl
    refine Eq.trans ?_ Finset.image_image.symm
    refine Finset.image_congr fun a _ => ?_
    rcases a with (a | a) | (a | a) <;> rfl
  · refine ComponentData.ext ?_ rfl rfl
    refine Finset.image_image.trans ?_
    refine Finset.image_congr fun a _ => ?_
    rcases a with (a | ⟨a, i⟩) | (a | ⟨a, i⟩) <;> simp [k, stackRename, renameSeams, stackSplit]
    all_goals rfl

end DisorientedSurface

namespace SeamCut

/-- A cylinder on the circle `true` of two beside a seamed cylinder on the other, its fringe
upwards. -/
def seamedPair : DisorientedSurface pairOf pairOf :=
  ofPieces (Z := Unit) (fun m => m.elim Empty.elim Empty.elim) (fun z => by simp) (fun z => by simp)
    (Sum.elim (fun c => cond c (0 : Fin 3) 1)
      (Sum.elim (fun u => cond u 0 2) fun x => cond x.2 2 1))
    fun x => x.1.elim Empty.elim Empty.elim

/-- A disc on the circle `true` of two beside a cylinder on the other. -/
def keepOne : DisorientedSurface pairOf (DisorientedSmoothing.ofCircles Unit) :=
  ofPieces (Z := Empty) (fun m => m.elim Empty.elim Empty.elim) (fun z => z.elim) (fun z => z.elim)
    (Sum.elim id (Sum.elim (fun _ => false) fun x => x.1.elim))
    fun x => x.1.elim Empty.elim Empty.elim

/-- The same with a dot on the piece at the circle `b`. -/
abbrev keepOneDot (b : Bool) : DisorientedSurface pairOf (DisorientedSmoothing.ofCircles Unit) :=
  keepOne.dotRegions fun s => if inl b ∈ s then 1 else 0

/-- The seamed disc with a dot on the small disc, or on the other piece. -/
abbrev dottedSeamDisc (inside : Bool) :
    DisorientedSurface (DisorientedSmoothing.ofCircles Unit) DisorientedSmoothing.empty :=
  withDots (seamDisc true) fun s => if inl () ∈ s then (cond inside 0 1) else cond inside 1 0

/-- Components can be compared by their three data. -/
local instance {A : Type} [DecidableEq A] : DecidableEq (ComponentData A) := fun p q =>
  decidable_of_iff (p.boundary = q.boundary ∧ p.degree = q.degree ∧ p.dots = q.dots)
    ComponentData.ext_iff.symm

/-- The regions of the stacks in the cut. -/
theorem stack_seamRegions :
    ((gluedFamily (seamedPair.seamRegions.map (ComponentData.map lowerSplit))
        (twoCircles true).seamRegions).map
      (ComponentData.map (stackRename (Equiv.sumEmpty Unit Empty))) = seamAnnulus.seamRegions) ∧
    ((gluedFamily (seamedPair.seamRegions.map (ComponentData.map lowerSplit))
        (dottedPair true).seamRegions).map
      (ComponentData.map (stackRename (Equiv.sumEmpty Unit Empty))) =
      (gluedFamily ((keepOneDot true).seamRegions.map (ComponentData.map lowerSplit))
        (seamDisc true).seamRegions).map
      (ComponentData.map (stackRename (Equiv.emptySum Empty Unit)))) ∧
    ((gluedFamily (seamedPair.seamRegions.map (ComponentData.map lowerSplit))
        (dottedPair false).seamRegions).map
      (ComponentData.map (stackRename (Equiv.sumEmpty Unit Empty))) =
      (gluedFamily (keepOne.seamRegions.map (ComponentData.map lowerSplit))
        (dottedSeamDisc true).seamRegions).map
      (ComponentData.map (stackRename (Equiv.emptySum Empty Unit)))) ∧
    ((gluedFamily (keepOne.seamRegions.map (ComponentData.map lowerSplit))
        (dottedSeamDisc false).seamRegions).map
      (ComponentData.map (stackRename (Equiv.emptySum Empty Unit))) =
      (gluedFamily ((keepOneDot false).seamRegions.map (ComponentData.map lowerSplit))
        (seamDisc true).seamRegions).map
      (ComponentData.map (stackRename (Equiv.emptySum Empty Unit)))) ∧
    ∀ b, ((gluedFamily ((keepOneDot b).seamRegions.map (ComponentData.map lowerSplit))
        disc.seamRegions).map
      (ComponentData.map (stackRename (Z'' := (dottedPair b).Seam)
        (Equiv.sumEmpty Empty Empty)))) =
      (dottedPair b).seamRegions := by
  simp only [seamRegions_dotRegions, seamRegions_withDots, seamedPair, keepOne, seamAnnulus,
    twoCircles, seamDisc, disc, seamRegions_ofPieces]
  refine ⟨?_, ?_, ?_, ?_, fun b => ?_⟩
  iterate 4 decide +kernel
  cases b <;> exact @of_decide_eq_true _ (Multiset.decidableEq _ _) (by decide +kernel)

end SeamCut

open SeamCut

variable {R : Type} [CommRing R] {ω : Rˣ} {rels : Set (DisorientedPicture R)}

/-- A picture under a surface glues as the surface beside a product under the glued picture. -/
theorem ofSurface_insertPicture_stack (T : DisorientedSmoothing) (W : DisorientedSurface M M')
    (P : DisorientedSurface M' DisorientedSmoothing.empty) :
    (DisorientedLocalCob.ofSurface ((DisorientedSurface.refl T).sideBySide W) :
      (DisorientedLocalCob.of _ : DisorientedLocalCob rels) ⟶
        DisorientedLocalCob.of (DisorientedSmoothing.disjointUnion T M')) ≫
      DisorientedLocalCob.ofSurface (insertPicture T P) =
      DisorientedLocalCob.ofSurface (insertPicture T (W.stack P)) :=
  ((CategoryTheory.Quotient.functor _).map_comp _ _).symm.trans
    (congrArg _ (glued_stack (R := R) T W P))

/-- Homeomorphic pictures glue to one class. -/
theorem ofSurface_insertPicture_congr (T : DisorientedSmoothing)
    {P Q : DisorientedSurface M DisorientedSmoothing.empty} (h : P.IsHomeomorphic Q) :
    (DisorientedLocalCob.ofSurface (insertPicture T P) :
      (DisorientedLocalCob.of _ : DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of T) =
      DisorientedLocalCob.ofSurface (insertPicture T Q) :=
  ofSurface_congr (by
    simp only [insertPicture_eq_relabel]
    exact ((isHomeomorphic_refl _).sideBySide h).relabel _ _)

/-- The glued pictures of a relation with two pictures are proportional. -/
theorem ofSurface_insertPicture_eq_smul (T : DisorientedSmoothing)
    {Q Q' : DisorientedSurface M DisorientedSmoothing.empty} {c : R}
    (hr : (⟨M, Finsupp.single Q 1 - Finsupp.single Q' c⟩ : DisorientedPicture R) ∈
      rels) :
    (DisorientedLocalCob.ofSurface (insertPicture T Q) :
      (DisorientedLocalCob.of _ : DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of T) =
      c • DisorientedLocalCob.ofSurface (insertPicture T Q') := by
  refine ((one_smul R _).symm.trans (ofCombination_glueRelation_single T Q 1).symm).trans
    (Eq.trans ?_ (ofCombination_glueRelation_single T Q' c))
  exact sub_eq_zero.1
    ((ofCombination_glueRelation_sub T _ _).symm.trans (ofCombination_glueRelation hr T))

variable (R ω) in
/-- A seamed annulus beside a product: `ω` times the discs with a dot on the fringed one, plus
`ω⁻¹` times those with a dot on the other. -/
theorem ofSurface_insertPicture_seamAnnulus (hrels : dottedNeckRelations R ω ⊆ rels)
    (T : DisorientedSmoothing) :
    (DisorientedLocalCob.ofSurface (insertPicture T seamAnnulus) :
      (DisorientedLocalCob.of _ : DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of T) =
      (ω : R) • DisorientedLocalCob.ofSurface (insertPicture T (dottedPair true)) +
        ((ω⁻¹ : Rˣ) : R) • DisorientedLocalCob.ofSurface (insertPicture T (dottedPair false)) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := stack_seamRegions
  let W := DisorientedLocalCob.ofSurface (rels := rels)
    ((DisorientedSurface.refl T).sideBySide seamedPair)
  have hdisc : (DisorientedLocalCob.ofSurface (insertPicture T (seamDisc true)) :
      (DisorientedLocalCob.of _ : DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of T) =
      (ω : R) • DisorientedLocalCob.ofSurface (insertPicture T disc) :=
    ofSurface_insertPicture_eq_smul T (hrels (by simp [dottedNeckRelations]))
  have hslide : (DisorientedLocalCob.ofSurface (insertPicture T (dottedSeamDisc true)) :
      (DisorientedLocalCob.of _ : DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of T) =
      ((ω⁻¹ : Rˣ) : R) ^ 2 •
        DisorientedLocalCob.ofSurface (insertPicture T (dottedSeamDisc false)) :=
    ofSurface_insertPicture_eq_smul T (hrels (by simp [dottedNeckRelations, dottedSeamDisc]))
  have htube := sub_eq_zero.1 ((sub_sub _ _ _).symm.trans
    (ofSurface_insertPicture_sub_sub_eq_zero (rels := rels) T
      (Q := twoCircles true) (Q' := dottedPair true) (Q'' := dottedPair false)
      (hrels (by simp [dottedNeckRelations]))))
  have hone : ∀ b : Bool,
      (DisorientedLocalCob.ofSurface (insertPicture T ((keepOneDot b).stack (seamDisc true))) :
        (DisorientedLocalCob.of _ : DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of T) =
      (ω : R) • DisorientedLocalCob.ofSurface (insertPicture T (dottedPair b)) := fun b => by
    rw [← ofSurface_insertPicture_stack, hdisc, Linear.comp_smul, ofSurface_insertPicture_stack,
      ofSurface_insertPicture_congr T (isHomeomorphic_stack_of_gluedFamily (S := pairOf)
        (T := DisorientedSmoothing.ofCircles Unit) (U := DisorientedSmoothing.empty)
        _ _ _ _ (h₅ b))]
  have hfalse : (DisorientedLocalCob.ofSurface
      (insertPicture T (keepOne.stack (dottedSeamDisc true))) :
        (DisorientedLocalCob.of _ : DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of T) =
      ((ω⁻¹ : Rˣ) : R) • DisorientedLocalCob.ofSurface (insertPicture T (dottedPair false)) := by
    rw [← ofSurface_insertPicture_stack, hslide, Linear.comp_smul, ofSurface_insertPicture_stack,
      ofSurface_insertPicture_congr T (isHomeomorphic_stack_stack (S := pairOf)
        (T := DisorientedSmoothing.ofCircles Unit) (T' := DisorientedSmoothing.ofCircles Unit)
        (U := DisorientedSmoothing.empty) _ _ _ _ _ _ h₄), hone false, smul_smul]
    congr 1
    rw [pow_two, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
  calc (DisorientedLocalCob.ofSurface (insertPicture T seamAnnulus) :
        (DisorientedLocalCob.of _ : DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of T)
      = W ≫ DisorientedLocalCob.ofSurface (insertPicture T (twoCircles true)) := by
        rw [ofSurface_insertPicture_stack]
        exact (ofSurface_insertPicture_congr T
          (isHomeomorphic_stack_of_gluedFamily (S := pairOf) (T := pairOf)
            (U := DisorientedSmoothing.empty) _ _ _ _ h₁)).symm
    _ = _ := by
        rw [htube, Preadditive.comp_add, ofSurface_insertPicture_stack,
          ofSurface_insertPicture_stack,
          ofSurface_insertPicture_congr T (isHomeomorphic_stack_stack (S := pairOf) (T := pairOf)
            (T' := DisorientedSmoothing.ofCircles Unit) (U := DisorientedSmoothing.empty)
            _ _ _ _ _ _ h₂), hone true,
          ofSurface_insertPicture_congr T (isHomeomorphic_stack_stack (S := pairOf) (T := pairOf)
            (T' := DisorientedSmoothing.ofCircles Unit) (U := DisorientedSmoothing.empty)
            _ _ _ _ _ _ h₃), hfalse]

end Canon.ClarkMorrisonWalker

end
