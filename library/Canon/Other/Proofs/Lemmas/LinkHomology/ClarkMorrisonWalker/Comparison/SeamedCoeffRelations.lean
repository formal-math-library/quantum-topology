import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.CollarPictures
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.SurfaceDescent

/-!
# The value of closed seams respects the dotted relations

The value of surfaces with closed seams between two diagrams without marks vanishes on the sphere,
the dotted sphere, neck cutting, the fringe relations, the slide of a dot and two dots on a sheet,
glued anywhere; so it is defined on morphisms modulo the dotted relations, for any unit `ω`.

## Main definitions

* `ClarkMorrisonWalker.localCoeff`: the matrix entries of a morphism.

## Main results

* `ClarkMorrisonWalker.localCoeff_ofSurface`, `ClarkMorrisonWalker.localCoeff_smul`.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker

open CategoryTheory BarNatan ComponentData LinkHomology Sum LocalPictures DisorientedSurface

variable {S T U M S' T' : DisorientedSmoothing} {R : Type} [CommRing R] (ω : Rˣ)

namespace DisorientedSurface

/-- Relabelled surfaces have the values of the pulled back labels. -/
theorem seamedCoeff_relabel (f : DisorientedSurface S T) (α : Relabelling S S')
    (β : Relabelling T T') (x : S'.Circle → KhovanovLabel) (y : T'.Circle → KhovanovLabel) :
    (f.relabel α β).seamedCoeff ω x y = f.seamedCoeff ω (x ∘ α.circle) (y ∘ β.circle) := by
  classical
  have hsr : (f.relabel α β).seamRegions =
      f.seamRegions.map (ComponentData.map (Sum.map α.circle (Sum.map β.circle id))) := by
    simp only [seamRegions, relabel, Multiset.map_map]
    rfl
  refine Finset.sum_congr rfl fun σ _ => congrArg (_ * ·) ?_
  rw [hsr]
  refine (stateValue_map (α.circle.injective.sumMap
    (β.circle.injective.sumMap Function.injective_id)) _ _).trans ?_
  refine stateValue_congr fun p _ a _ => ?_
  rcases a with a | a | a <;> rfl

/-- Surfaces side by side multiply. -/
theorem seamedCoeff_sideBySide (f : DisorientedSurface S T) (g : DisorientedSurface S' T')
    (x : (DisorientedSmoothing.disjointUnion S S').Circle → KhovanovLabel)
    (y : (DisorientedSmoothing.disjointUnion T T').Circle → KhovanovLabel) :
    (f.sideBySide g).seamedCoeff ω x y =
      f.seamedCoeff ω (x ∘ inl) (y ∘ inl) * g.seamedCoeff ω (x ∘ inr) (y ∘ inr) := by
  classical
  have hl : Function.Injective (leftAtom (S := S) (T := T) (S' := S') (T' := T')
      (Z := f.Seam) (Z' := g.Seam)) :=
    inl_injective.sumMap (inl_injective.sumMap (inl_injective.prodMap Function.injective_id))
  have hr : Function.Injective (rightAtom (S := S) (T := T) (S' := S') (T' := T')
      (Z := f.Seam) (Z' := g.Seam)) :=
    inr_injective.sumMap (inr_injective.sumMap (inr_injective.prodMap Function.injective_id))
  have hsr : (f.sideBySide g).seamRegions =
      f.seamRegions.map (ComponentData.map leftAtom) +
        g.seamRegions.map (ComponentData.map rightAtom) := by
    simp only [seamRegions, sideBySide, Multiset.map_add, Multiset.map_map]
    rfl
  rw [seamedCoeff, seamedCoeff, seamedCoeff, Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow f.Seam g.Seam Bool) _ _ fun σ => ?_
  have hprod : (∏ z : f.Seam ⊕ g.Seam, if σ z = true then (ω : R) else ((ω⁻¹ : Rˣ) : R)) =
      (∏ z, if σ (inl z) = true then (ω : R) else ((ω⁻¹ : Rˣ) : R)) *
        ∏ z, if σ (inr z) = true then (ω : R) else ((ω⁻¹ : Rˣ) : R) := Fintype.prod_sum_type _
  have hfl : stateValue R (endWeight x (Sum.elim y (seamLabel σ)) ∘
      leftAtom (S := S) (T := T) (S' := S') (T' := T') (Z := f.Seam) (Z' := g.Seam))
        f.seamRegions = stateValue R
      (endWeight (x ∘ inl) (Sum.elim (y ∘ inl) (seamLabel fun z => σ (inl z)))) f.seamRegions :=
    stateValue_congr fun p _ a _ => by rcases a with a | a | a <;> rfl
  have hgr : stateValue R (endWeight x (Sum.elim y (seamLabel σ)) ∘
      rightAtom (S := S) (T := T) (S' := S') (T' := T') (Z := f.Seam) (Z' := g.Seam))
        g.seamRegions = stateValue R
      (endWeight (x ∘ inr) (Sum.elim (y ∘ inr) (seamLabel fun z => σ (inr z)))) g.seamRegions :=
    stateValue_congr fun p _ a _ => by rcases a with a | a | a <;> rfl
  have hadd : ∀ (F G : Multiset (ComponentData (SurfaceAtom
      (DisorientedSmoothing.disjointUnion S S') (DisorientedSmoothing.disjointUnion T T')
      (f.Seam ⊕ g.Seam)))) (w),
      stateValue R w (F + G) = stateValue R w F * stateValue R w G := fun F G w => by
    rw [stateValue, stateValue, stateValue, Multiset.map_add, Multiset.prod_add]
  rw [hsr]
  erw [hprod, hadd, stateValue_map hl, stateValue_map hr, hfl, hgr]
  exact mul_mul_mul_comm _ _ _ _

/-- The value of the product surface is that of the identity. -/
theorem seamedCoeff_refl [IsEmpty S.Mark] (x y : S.Circle → KhovanovLabel) :
    (DisorientedSurface.refl S).seamedCoeff ω x y = if x = y then 1 else 0 := by
  classical
  have h := congrFun (congrFun ((isHomeomorphic_plainSurface_id S).seamedCoeff_eq ω) x) y
  have h' := seamedCoeff_plainSurface ω
    (Cobordism.id (Smoothing.ofCircles S.Circle)) x y
  exact h.symm.trans (h'.trans ((cobordismCoeff_id (k := R)
    (S := Smoothing.ofCircles S.Circle) x y).trans (if_congr Iff.rfl rfl rfl)))

variable [IsEmpty S.Mark] [IsEmpty M.Mark]

/-- A surface over an inserted picture sums over the labels of the picture. -/
theorem seamedCoeff_stack_insertPicture [IsEmpty U.Mark]
    (W : DisorientedSurface S (DisorientedSmoothing.disjointUnion U M))
    (Q : DisorientedSurface M DisorientedSmoothing.empty) (x : S.Circle → KhovanovLabel)
    (y : U.Circle → KhovanovLabel) :
    (W.stack (insertPicture U Q)).seamedCoeff ω x y =
      ∑ z, W.seamedCoeff ω x (Sum.elim y z) * Q.seamedCoeff ω z Fin.elim0 := by
  classical
  have hins : ∀ w : (DisorientedSmoothing.disjointUnion U M).Circle → KhovanovLabel,
      (insertPicture U Q).seamedCoeff ω w y =
        if w ∘ inl = y then Q.seamedCoeff ω (w ∘ inr) Fin.elim0 else 0 := fun w => by
    rw [insertPicture_eq_relabel, seamedCoeff_relabel, seamedCoeff_sideBySide,
        seamedCoeff_refl, ite_mul,
      one_mul, zero_mul]
    exact if_congr Iff.rfl (congrArg (Q.seamedCoeff ω _) (funext fun e => e.elim0)) rfl
  refine (seamedCoeff_stack W _ ω x y).trans ?_
  simp only [hins, mul_ite, mul_zero]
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

/-- The value of a picture built from dotted pieces of genus zero. -/
theorem seamedCoeff_withDots_ofPieces {Z P : Type} [Fintype Z] [DecidableEq Z] [DecidableEq P]
    (o : M.Mark ⊕ DisorientedSmoothing.empty.Mark → Z) (h₁ h₂)
    (piece : SurfaceAtom M DisorientedSmoothing.empty Z → P) (h₃)
    (d : Finset (SurfaceAtom M DisorientedSmoothing.empty Z) → ℕ) (d' : P → ℕ)
    (hd : ∀ q, d (Finset.univ.filter fun a => piece a = q) = d' q) (x : M.Circle → KhovanovLabel)
    (y : DisorientedSmoothing.empty.Circle → KhovanovLabel) :
    (withDots (ofPieces o h₁ h₂ piece h₃) d).seamedCoeff ω x y =
      ∑ σ : Z → Bool, (∏ z, if σ z = true then (ω : R) else ((ω⁻¹ : Rˣ) : R)) *
        ∏ q ∈ Finset.univ.image piece, if d' q +
          (∑ a, if piece a = q then endWeight x (Sum.elim y (seamLabel σ)) a else 0) = 1
          then 1 else 0 := by
  refine Finset.sum_congr rfl fun σ _ => congrArg _ ?_
  refine (congrArg (stateValue R _) ((seamRegions_withDots (ofPieces o h₁ h₂ piece h₃) d).trans
    ((congrArg (Multiset.map _) (seamRegions_ofPieces o h₁ h₂ piece h₃)).trans
      (Multiset.map_map _ _ _)))).trans ?_
  exact (FourMarks.stateValue_map_pieces piece _ d).trans
    (Finset.prod_congr rfl fun q _ => if_congr (iff_of_eq (congrArg (fun n => n + _ = 1) (hd q)))
      rfl rfl)

/-- A closed region has no seam to label. -/
theorem seamedCoeff_closedRegion (g d : ℕ)
    (x y : DisorientedSmoothing.empty.Circle → KhovanovLabel) :
    (withDots (closedRegion g) fun _ => d).seamedCoeff ω x y =
      if d + g = 1 then (2 : R) ^ g else 0 := by
  classical
  have hreg : (withDots (closedRegion g) fun _ => d).seamRegions =
      {⟨∅, 2 - 2 * (g : ℤ), d⟩} := by
    simp only [seamRegions, withDots, closedRegion, Multiset.map_singleton]
    exact congrArg _ (ComponentData.ext rfl
      (by show (8 - 8 * (g : ℤ)) / 4 = 2 - 2 * (g : ℤ); omega) rfl)
  have : IsEmpty (withDots (closedRegion g) fun _ => d).Seam := inferInstanceAs (IsEmpty Empty)
  rw [seamedCoeff, Fintype.sum_unique, Finset.univ_eq_empty, Finset.prod_empty, one_mul, hreg]
  rw [stateValue, Multiset.map_singleton, Multiset.prod_singleton, componentValue]
  have hg : (⟨∅, 2 - 2 * (g : ℤ), d⟩ :
      ComponentData (SurfaceAtom DisorientedSmoothing.empty DisorientedSmoothing.empty Empty)).genus
        = g := genus_eq (by simp)
  erw [hg]
  simp

/-- The tube on two circles is the sum of the two discs with either one dotted. -/
theorem seamedCoeff_twoCircles (x : (DisorientedSmoothing.ofCircles Bool).Circle → KhovanovLabel)
    (y : DisorientedSmoothing.empty.Circle → KhovanovLabel) :
    (twoCircles true).seamedCoeff ω x y =
      (withDots (twoCircles false) fun s => if inl true ∈ s then 1 else 0).seamedCoeff ω x y +
      (withDots (twoCircles false) fun s => if inl false ∈ s then 1 else 0).seamedCoeff ω x y := by
  have h₁ : Finset.univ.image (Sum.elim (fun c => true || c)
      (Sum.elim Fin.elim0 fun x => x.1.elim) : Bool ⊕ (Fin 0 ⊕ Empty × Bool) → Bool) = {true} := by
    decide
  have h₂ : Finset.univ.image (Sum.elim (fun c => false || c)
      (Sum.elim Fin.elim0 fun x => x.1.elim) : Bool ⊕ (Fin 0 ⊕ Empty × Bool) → Bool) =
        {true, false} := by
    decide
  have hs₁ : ∀ w : Bool ⊕ (Fin 0 ⊕ Empty × Bool) → ℕ, (∑ a, if Sum.elim (fun c => true || c)
      (Sum.elim Fin.elim0 fun x => x.1.elim) a = true then w a else 0) =
        w (inl true) + w (inl false) := fun w => by
    simp [Fintype.sum_sum_type]
  have hs₂ : ∀ (w : Bool ⊕ (Fin 0 ⊕ Empty × Bool) → ℕ) (q : Bool), (∑ a, if Sum.elim
      (fun c => false || c) (Sum.elim Fin.elim0 fun x => x.1.elim) a = q then w a else 0) =
        w (inl q) := fun w q => by
    cases q <;> simp [Fintype.sum_sum_type]
  refine (FourMarks.seamedCoeff_ofPieces _ _ _ _ _ ω x y).trans
    (Eq.trans ?_ (congrArg₂ (· + ·)
      (seamedCoeff_withDots_ofPieces ω _ _ _ _ _ _ (fun q => bif q then 1 else 0) (by decide) x y)
      (seamedCoeff_withDots_ofPieces ω _ _ _ _ _ _ (fun q => bif q then 0 else 1) (by decide)
        x y)).symm)
  simp only [Fintype.sum_unique]
  erw [h₁, h₂]
  simp only [Finset.prod_singleton, Finset.prod_pair Bool.false_ne_true.symm]
  erw [hs₁]
  repeat erw [hs₂]
  cases ha : x true <;> cases hb : x false <;> simp [endWeight, ha, hb]

/-- Discs with a small seam, dotted or not. -/
theorem seamedCoeff_seamDisc (x : (DisorientedSmoothing.ofCircles Unit).Circle → KhovanovLabel)
    (y : DisorientedSmoothing.empty.Circle → KhovanovLabel) :
    (seamDisc true).seamedCoeff ω x y = (ω : R) * disc.seamedCoeff ω x y ∧
      (seamDisc false).seamedCoeff ω x y = ((ω⁻¹ : Rˣ) : R) * disc.seamedCoeff ω x y ∧
      (withDots (seamDisc true) fun s => if inl () ∈ s then 0 else 1).seamedCoeff ω x y =
        ((ω⁻¹ : Rˣ) : R) ^ 2 *
          (withDots (seamDisc true) fun s => if inl () ∈ s then 1 else 0).seamedCoeff ω x y ∧
      (withDots (seamDisc false) fun s => if inl () ∈ s then 1 else 0).seamedCoeff ω x y =
        ((ω⁻¹ : Rˣ) : R) ^ 2 *
          (withDots (seamDisc false) fun s => if inl () ∈ s then 0 else 1).seamedCoeff ω x y := by
  have h₁ : ∀ i, Finset.univ.image (Sum.elim (fun _ => !i) (Sum.elim Fin.elim0 Prod.snd) :
      Unit ⊕ (Fin 0 ⊕ Unit × Bool) → Bool) = {true, false} := by decide
  have h₂ : Finset.univ.image (fun _ => () : Unit ⊕ (Fin 0 ⊕ Empty × Bool) → Unit) = {()} := by
    decide
  have hs₁ : ∀ (i : Bool) (w : Unit ⊕ (Fin 0 ⊕ Unit × Bool) → ℕ) (q : Bool),
      (∑ a, if Sum.elim (fun _ => !i) (Sum.elim Fin.elim0 Prod.snd) a = q then w a else 0) =
        (if q = !i then w (inl ()) else 0) + w (inr (inr ((), q))) := fun i w q => by
    cases i <;> cases q <;> simp [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hs₂ : ∀ w : Unit ⊕ (Fin 0 ⊕ Empty × Bool) → ℕ, (∑ a, if (fun _ => ()) a = () then w a
      else 0) = w (inl ()) := fun w => by
    simp [Fintype.sum_sum_type]
  have e : ∀ i, (seamDisc i).seamedCoeff ω x y = _ := fun i =>
    FourMarks.seamedCoeff_ofPieces _ _ _ _ _ ω x y
  have e' : ∀ i, (withDots (seamDisc i) fun s => if inl () ∈ s then 1 else 0).seamedCoeff ω x y =
      _ := fun i => seamedCoeff_withDots_ofPieces ω _ _ _ _ _ _
    (fun q => if q = !i then 1 else 0) (by cases i <;> decide) x y
  have e'' : ∀ i, (withDots (seamDisc i) fun s => if inl () ∈ s then 0 else 1).seamedCoeff ω x y =
      _ := fun i => seamedCoeff_withDots_ofPieces ω _ _ _ _ _ _
    (fun q => if q = !i then 0 else 1) (by cases i <;> decide) x y
  have e₀ : disc.seamedCoeff ω x y = _ := FourMarks.seamedCoeff_ofPieces _ _ _ _ _ ω x y
  rw [e, e, e'', e', e', e'', e₀]
  simp only [Fintype.sum_unique, FourMarks.sum_unit_fun]
  repeat erw [h₁]
  erw [h₂]
  simp only [Finset.prod_singleton, Finset.prod_pair Bool.false_ne_true.symm]
  erw [hs₂]
  repeat erw [hs₁]
  cases h : x () <;> simp [endWeight, seamLabel, h, pow_two]

/-- Two dots kill a disc. -/
theorem seamedCoeff_disc_dots (x : (DisorientedSmoothing.ofCircles Unit).Circle → KhovanovLabel)
    (y : DisorientedSmoothing.empty.Circle → KhovanovLabel) :
    (withDots disc fun _ => 2).seamedCoeff ω x y = 0 := by
  have h₂ : Finset.univ.image (fun _ => () : Unit ⊕ (Fin 0 ⊕ Empty × Bool) → Unit) = {()} := by
    decide
  refine (seamedCoeff_withDots_ofPieces ω _ _ _ _ _ _ (fun _ => 2) (fun _ => rfl) x y).trans ?_
  simp only [Fintype.sum_unique]
  erw [h₂]
  simp only [Finset.prod_singleton]
  rw [if_neg (by omega), mul_zero]

end DisorientedSurface

/-- The dotted relations, glued under any surface between markless diagrams, have value zero. -/
theorem seamedCoeff_relation [IsEmpty S.Mark] [IsEmpty U.Mark] {r : DisorientedPicture R}
    (hr : r ∈ dottedDisorientedRelations R ω)
    (W : DisorientedSurface S (DisorientedSmoothing.disjointUnion U r.1))
    (x : S.Circle → KhovanovLabel) (y : U.Circle → KhovanovLabel) :
    (r.2.sum fun Q a => a * (W.stack (insertPicture U Q)).seamedCoeff ω x y) = 0 := by
  classical
  change (Finsupp.liftAddHom fun Q => AddMonoidHom.mulRight
    ((W.stack (insertPicture U Q)).seamedCoeff ω x y)) r.2 = 0
  simp only [dottedDisorientedRelations, dottedNeckRelations, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [_root_.map_sub, Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mulRight,
      one_mul]
  · simp only [seamedCoeff_stack_insertPicture]
    exact Finset.sum_eq_zero fun z _ => mul_eq_zero_of_right _ (seamedCoeff_disc_dots ω z _)
  · simp only [seamedCoeff_stack_insertPicture]
    refine Finset.sum_eq_zero fun z _ => mul_eq_zero_of_right _ ?_
    have : (withDots (closedRegion 0) fun _ => 0) = closedRegion 0 := by
      simp [withDots, closedRegion]
    rw [← this, seamedCoeff_closedRegion]
    simp
  · simp only [seamedCoeff_stack_insertPicture, ← Finset.sum_sub_distrib, ← mul_sub]
    refine Finset.sum_eq_zero fun z _ => mul_eq_zero_of_right _ ?_
    rw [seamedCoeff_closedRegion, seamedCoeff_refl, if_pos (funext fun e => e.elim0)]
    simp
  · simp only [seamedCoeff_stack_insertPicture, ← Finset.sum_sub_distrib, ← mul_sub]
    refine Finset.sum_eq_zero fun z _ => mul_eq_zero_of_right _ ?_
    rw [seamedCoeff_twoCircles, sub_sub, sub_self]
  · simp only [seamedCoeff_stack_insertPicture, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [(seamedCoeff_seamDisc ω z _).1]
    ring
  · simp only [seamedCoeff_stack_insertPicture, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [(seamedCoeff_seamDisc ω z _).2.1]
    ring
  · obtain ⟨p, hp⟩ := FourMarks.exists_paired W
    have key : ∀ Q : DisorientedSurface fourMarks DisorientedSmoothing.empty,
        (W.stack (insertPicture U Q)).seamedCoeff ω x y =
          ∑ z, (FourMarks.cut W p hp).seamedCoeff ω x (Sum.elim y z) *
            ((FourMarks.collar p).stack Q).seamedCoeff ω z Fin.elim0 := fun Q => by
      rw [(isHomeomorphic_stack_insertPicture_cut hp Q).seamedCoeff_eq ω]
      exact seamedCoeff_stack_insertPicture ω _ _ x y
    simp only [key, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [FourMarks.seamedCoeff_collar_stack]
    ring
  · simp only [seamedCoeff_stack_insertPicture, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [(seamedCoeff_seamDisc ω z _).2.2.1]
    ring
  · simp only [seamedCoeff_stack_insertPicture, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [(seamedCoeff_seamDisc ω z _).2.2.2]
    ring

variable {rels : Set (DisorientedPicture R)}

/-- The matrix entries of a morphism modulo some of the dotted relations. -/
def localCoeff [IsEmpty S.Mark] [IsEmpty T.Mark] (hrels : rels ⊆ dottedDisorientedRelations R ω)
    (x : S.Circle → KhovanovLabel) (y : T.Circle → KhovanovLabel) :
    ((DisorientedLocalCob.of S : DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of T) →+ R :=
  localValue (RingHom.id R) (fun f : DisorientedSurface S T => f.seamedCoeff ω x y)
    (fun _ _ h => congrFun (congrFun (h.seamedCoeff_eq ω) x) y)
    fun _ hr W => seamedCoeff_relation ω (hrels hr) W x y

/-- The entries of the class of a surface are those of the surface. -/
theorem localCoeff_ofSurface [IsEmpty S.Mark] [IsEmpty T.Mark]
    (hrels : rels ⊆ dottedDisorientedRelations R ω) (x : S.Circle → KhovanovLabel)
    (y : T.Circle → KhovanovLabel) (f : DisorientedSurface S T) :
    localCoeff ω hrels x y (DisorientedLocalCob.ofSurface f) = f.seamedCoeff ω x y :=
  localValue_ofSurface ..

/-- Scalars come out. -/
theorem localCoeff_smul [IsEmpty S.Mark] [IsEmpty T.Mark]
    (hrels : rels ⊆ dottedDisorientedRelations R ω) (x : S.Circle → KhovanovLabel)
    (y : T.Circle → KhovanovLabel) (c : R)
    (f : (DisorientedLocalCob.of S : DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of T) :
    localCoeff ω hrels x y (c • f) = c * localCoeff ω hrels x y f :=
  localValue_smul ..

end Canon.ClarkMorrisonWalker

end
